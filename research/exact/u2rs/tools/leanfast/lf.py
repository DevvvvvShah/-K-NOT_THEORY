#!/usr/bin/env python3
"""Per-declaration and fast whole-file checking of the u2rs Lean proofs.  One capped lean process per check; up to LF_SLOTS (3) at once.

  lf.py ls FILE                    declarations: line, name
  lf.py file FILE [-g] [--max N]   fast whole-file lean check via overlay (no lake replay spam; shows source lines)
  lf.py check FILE NAME... [-g]    check one or more declarations, everything before each stubbed (-g: full messages)
  lf.py checkall FILE [FROM]       check every proof of FILE in turn (from declaration FROM on)
  lf.py isolate FILE NAME [--from LINE] [-d N]
                                   find what blows up: each branch alone with its siblings `sorry`, down to the
                                   line; --from starts at the branch on LINE, -d stops after N levels
  lf.py verify [--one] FILE...     real `lake build` of the module: errors, sorries, non-standard axioms
  lf.py reset                      delete all stubs and rebuild them
  lf.py sweep [FILE...] [--max N]  every error in the tree (or below FILEs) in one pass: check, stub, go on
  lf.py health                     files never built, sorries, assumption bundles (static, instant)
Options: --mem MB (default 9000; isolate 1500, so that a blow-up is cut short)  --timeout S (default 900)  --root DIR (the lean/ directory)
FILE is relative to lean/ (U2rs/Proofs/X.lean), or just X or WalkDfs/X.
A check is OK only if lean exits 0, the marker after the declaration was reached, and it has no sorry.
Every other end (ERROR SORRY MEMORY TIMEOUT CRASH) prints the reason and exits 1.
OK still trusts the earlier declarations and the imports: finish a file with `verify`.
"""
import tempfile
import atexit, hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, time
try:
    import fcntl
except ImportError:
    fcntl = None

IS_WIN = os.name == 'nt'
EXE = '.exe' if IS_WIN else ''
S = pathlib.Path(__file__).resolve().parent
R = pathlib.Path(os.environ.get('LF_ROOT', S.parents[1]/'lean'))
TOOLCHAIN = (S.parents[1]/'lean/lean-toolchain').read_text(encoding='utf-8').strip().replace('/', '--').replace(':', '---')
BIN = pathlib.Path(os.path.expanduser(f'~/.elan/toolchains/{TOOLCHAIN}/bin'))
MEM, TMO = 7000, 900
DONE = 'LF_REACHED_END'
STD = 'propext Classical.choice Quot.sound'.split()

def bin_exe(name): return str(BIN / (name + EXE))
def work(): return S/'work'/hashlib.md5(str(R).encode()).hexdigest()[:6]
def ov(): return work()/'ov'
def built(rel): return R/'.lake/build/lib/lean'/(rel[:-5] + '.olean')
def rel_of(f):
    f = f.replace('\\', '/')
    f = f[:-5] if f.endswith('.lean') else f
    for c in (f, 'U2rs/Proofs/' + f):
        if (R/(c + '.lean')).exists(): return c + '.lean'
    sys.exit(f'no such file: {f}')

# ---------------------------------------------------------------- running lean
# Several checks may run at once (one per agent): LF_SLOTS slots shared by every copy of this script on the
# machine, and a check starts only when LF_NEED MB of memory is available.  `verify` (lake) takes all slots.
SLOTS = int(os.environ.get('LF_SLOTS', 3))
NEED = int(os.environ.get('LF_NEED', 4000))
LOCKDIR = pathlib.Path('/tmp/leanfast-slots')

def mem_available():
    try:
        for l in pathlib.Path('/proc/meminfo').read_text().splitlines():
            if l.startswith('MemAvailable:'): return int(l.split()[1]) // 1024
    except OSError: pass
    return 1 << 30

def slot_try(i):
    f = open(LOCKDIR/str(i), 'a')
    try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); return f
    except OSError: f.close(); return None

_held = []
_tmp = []      # scratch files of this process, removed at exit
atexit.register(lambda: [f.unlink(missing_ok=True) for f in _tmp])
def lock(exclusive=False):
    if fcntl is None: return
    want = SLOTS if exclusive else 1
    if len(_held) >= want: return
    LOCKDIR.mkdir(exist_ok=True)
    told = False
    while True:
        for i in range(SLOTS):
            if len(_held) < want and (f := slot_try(i)): _held.append(f)
        if len(_held) == want and (mem_available() >= NEED): return
        for f in _held: f.close()          # never wait while holding a slot: two `verify`s would deadlock
        _held.clear()
        if not told: print(f'waiting for a lean slot ({mem_available()} MB available) ...', flush=True); told = True
        time.sleep(1 + os.getpid() % 3 / 2)

def tree_rss(root):
    """anonymous memory (MB) of the process tree; mapped .olean files are not counted"""
    if IS_WIN or not pathlib.Path('/proc').exists():
        return 0
    kids = {}
    for p in pathlib.Path('/proc').iterdir():
        if p.name.isdigit():
            try: kids.setdefault(int((p/'stat').read_text().rsplit(')', 1)[1].split()[1]), []).append(int(p.name))
            except OSError: pass
    tot = 0; todo = [root]
    while todo:
        x = todo.pop(); todo += kids.get(x, [])
        try: tot += int(re.search(r'RssAnon:\s+(\d+)', pathlib.Path(f'/proc/{x}/status').read_text())[1])
        except (OSError, TypeError): pass
    return tot // 1024

def run(cmd, cwd, env, mem, tmo):
    """(status, exit code, output, seconds, peak MB); status is '' MEMORY or TIMEOUT"""
    lock(); t = time.time(); peak = 0; status = ''
    log = work()/f'out{os.getpid()}.txt'
    popen_kw = {} if IS_WIN else {'start_new_session': True}
    with open(log, 'wb') as f:
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT, **popen_kw)
        try:
            while p.poll() is None:
                peak = max(peak, tree_rss(p.pid))
                if peak > mem: status = 'MEMORY'
                elif time.time() - t > tmo: status = 'TIMEOUT'
                if status: break
                time.sleep(.1)
        finally:
            if p.poll() is None:
                try:
                    if IS_WIN: p.kill()
                    else: os.killpg(p.pid, signal.SIGKILL)
                except OSError: pass
            p.wait()
    out = log.read_bytes().decode('utf-8', 'replace'); log.unlink(missing_ok=True)
    return status, p.returncode, out, time.time() - t, peak

def env():
    pf = work()/'leanpath'
    if not pf.exists():
        r = subprocess.run([bin_exe('lake'), 'env', sys.executable, '-c', 'import os; print(os.environ.get("LEAN_PATH", ""))'], cwd=R, capture_output=True, text=True)
        if r.returncode: sys.exit('lake env failed: ' + r.stderr[-500:])
        pf.write_text(r.stdout.strip(), encoding='utf-8')
    own = str((R/'.lake/build').resolve()).lower() if IS_WIN else str(R/'.lake/build')
    parts = [x for x in pf.read_text(encoding='utf-8').split(os.pathsep) if x]
    kept = [x for x in parts if not (str(pathlib.Path(x).resolve()).lower().startswith(own) if IS_WIN else x.startswith(own))]
    # the package's other library (`U2drv`, the translated driver) is filtered out with the rest of .lake/build;
    # it is generated code that no check stubs, so the overlay gets the built files as they are
    drv, to = R/'.lake/build/lib/lean/U2drv', ov()/'U2drv'
    if drv.is_dir() and not to.exists():
        to.parent.mkdir(parents=True, exist_ok=True)
        try:
            if IS_WIN: shutil.copytree(drv, to)
            else: to.symlink_to(drv, target_is_directory=True)
        except FileExistsError: pass
    return dict(os.environ, LEAN_PATH=os.pathsep.join([str(ov())] + kept))

def lean(args, mem, tmo):
    st, rc, out, s, peak = run([bin_exe('lean'), '--json', f'-M{mem + 6000}'] + args, work()/'src', env(), mem, tmo)
    msgs, junk = [], []
    for l in out.splitlines():
        try: msgs.append(json.loads(l)) if l.startswith('{') else l.strip() and junk.append(l)
        except ValueError: junk.append(l)
    txt = ' '.join(junk + [m['data'] for m in msgs if m['severity'] == 'error'])
    if not st and 'excessive memory consumption' in txt: st = 'MEMORY'
    if not st and rc not in (0, 1): st = 'CRASH'
    return st, rc, msgs, junk, s, peak

# ---------------------------------------------------------------- sources
KW = r'(?:(?:private|protected|noncomputable|scoped|local|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|example)\b'
def chunks(text):
    """[[first line, name or None, text]]: the top-level commands"""
    L = text.splitlines(); out = []; cur = []; start = 1; depth = 0; pend = False
    for i, l in enumerate(L, 1):
        top = depth == 0 and l[:1] not in ('', ' ', '\t', '|', ')', '}', ']') and not l.startswith('--') \
            and not re.match(r'(termination_by|decreasing_by|where|deriving)\b', l)
        if top and not pend:
            if cur: out.append([start, None, '\n'.join(cur)])
            cur = []; start = i
        cur.append(l); depth += l.count('/-') - l.count('-/')
        if top or pend:
            s = '\n'.join(cur); s2 = re.sub(r'/-.*?-/', '', s, flags=re.S)
            pend = depth > 0 or '/-!' not in s and bool(re.fullmatch(r'\s*(@\[[^\]]*\]|set_option [^\n]* in|\s)*\s*', s2))
    if cur: out.append([start, None, '\n'.join(cur)])
    for c in out:
        m = re.match(r'\s*(?:@\[[^\]]*\]\s*|set_option [^\n]* in\s*)*' + KW + r'\s+([^\s({\[:]+)', re.sub(r'/-.*?-/', '', c[2], flags=re.S))
        c[1] = m.group(1) if m else None
    return out

def imports(rel): return [m.replace('.', '/') + '.lean' for m in re.findall(r'^(?:public )?(?:meta )?import (?:all )?(U2rs\S*)', (R/rel).read_text(encoding='utf-8'), re.M)]

# ---------------------------------------------------------------- freshness
# A built .olean counts only if Lake, which compares content hashes, agrees it is up to date. File times do not
# count: an .olean copied from another worktree can be newer than a source it was not built from.
def mod_of(rel): return rel[:-5].replace('/', '.')

def closure(rels):
    """the U2rs files `rels` and everything they import, dependencies first"""
    order, seen = [], set()
    def visit(rel):
        if rel in seen or not (R/rel).exists(): return
        seen.add(rel)
        for d in imports(rel): visit(d)
        order.append(rel)
    for r in rels: visit(r)
    return order

def digest(paths):
    h = hashlib.md5()
    for f in paths:
        h.update(str(f).encode())
        try: h.update(f.read_bytes())
        except OSError: h.update(b'?')
    return h.hexdigest()

def project_files():
    """what every module may depend on besides the U2rs proofs: build configuration and other libraries"""
    out = [R/n for n in ('lean-toolchain', 'lakefile.lean', 'lakefile.toml', 'lake-manifest.json')]
    out += [f for f in sorted(R.rglob('*.lean')) if '.lake' not in f.parts and 'Proofs' not in f.relative_to(R).as_posix()]
    l44 = R.parents[1]/'lean44/ci'
    if (l44.parent/'L42').is_dir():
        out += sorted((l44.parent/'L42').rglob('*.lean'))
    return [f for f in out if f.exists()]

_stale = {}          # rel -> bool, for this process
if os.environ.get('LF_STALE'):        # a child of `sweep`: use the parent's answer (the parent reports later edits)
    try: _stale.update(json.loads(pathlib.Path(os.environ['LF_STALE']).read_text(encoding='utf-8')))
    except (OSError, ValueError): pass
def stale(rels):
    """the files among closure(rels) that are not up to date, or import one that is not"""
    mods = closure(rels)
    if any(m not in _stale for m in mods):
        def stamp(m):
            t = built(m).with_suffix('.trace')
            return f'{built(m).stat().st_mtime_ns}:{t.stat().st_mtime_ns}' if built(m).exists() and t.exists() else 'unbuilt'
        key = digest(project_files() + [R/m for m in mods]) + hashlib.md5('|'.join(map(stamp, mods)).encode()).hexdigest()
        memo = work()/'stale.json'
        try: table = json.loads(memo.read_text(encoding='utf-8'))
        except (OSError, ValueError): table = {}
        bad = table.get(key)
        if bad is None:
            r = subprocess.run([bin_exe('lake'), 'build', '--no-build'] + [mod_of(m) for m in mods], cwd=R, capture_output=True, text=True)
            if r.returncode == 0: bad = []
            else:
                named = set(re.findall(r'^- (\S+)$', r.stdout + r.stderr, re.M))
                bad = [m for m in mods if mod_of(m) in named]
                # a failure we cannot attribute to one of our files: trust nothing
                if not bad or any(n.startswith('U2rs') and n not in {mod_of(m) for m in mods} for n in named): bad = mods
            table = dict(list(table.items())[-200:]); table[key] = bad
            tmp = work()/f'stale{os.getpid()}.json'; tmp.write_text(json.dumps(table), encoding='utf-8'); os.replace(tmp, memo)
        bad = set(bad)
        for m in mods:                                 # dependencies come first
            _stale[m] = m in bad or any(_stale.get(d, True) for d in imports(m))
    return {m for m in mods if _stale[m]}

# ---------------------------------------------------------------- stubs
def link(rel):
    for f in built(rel).parent.glob(built(rel).stem + '.*'):
        if '.olean' in f.name or f.suffix == '.ir':
            d = ov()/f.relative_to(R/'.lake/build/lib/lean'); d.parent.mkdir(parents=True, exist_ok=True)
            if d.is_symlink() or d.exists(): d.unlink()
            try:
                if IS_WIN: os.link(f, d)
                else: d.symlink_to(f)
            except OSError:
                shutil.copy2(f, d)

_key = {}
def ready_all(rels):
    """`ready` under a lock: several checks may run in one worktree, but only one of them builds stubs."""
    with open(work()/'stublock', 'a') as f:
        if fcntl: fcntl.flock(f, fcntl.LOCK_EX)
        stale(rels)
        for r in rels: ready(r)

def ready(rel):
    """Make the import `rel` available in the overlay: the real olean if it is newer than its source, else a stub."""
    if rel in _key: return _key[rel]
    stale([rel])        # one Lake query for the whole import tree
    deps = [ready(d) for d in imports(rel)]
    src = R/rel; b = built(rel); o = ov()/(rel[:-5] + '.olean'); kf = ov()/(rel[:-5] + '.key')
    old = rel in stale([rel])
    if old and 'Proofs' not in rel: sys.exit(f'{rel} is not built or out of date: run  lake build {mod_of(rel)}  first')
    if not old and not any(d.startswith('stub') for d in deps):
        if not b.exists(): sys.exit(f'{b} missing: build it with lake first')
        k = f'real {b.stat().st_mtime_ns}'
        if not (kf.exists() and kf.read_text(encoding='utf-8') == k and o.exists()): link(rel); kf.write_text(k, encoding='utf-8')
    else:
        text = src.read_text(encoding='utf-8'); k = 'stub ' + hashlib.md5((text + '|'.join(deps)).encode()).hexdigest()
        if not (kf.exists() and kf.read_text(encoding='utf-8') == k and o.exists()):
            c = work()/'src'/rel; c.parent.mkdir(parents=True, exist_ok=True); c.write_text(text, encoding='utf-8', newline='\n')
            tmp = work()/f'stub{os.getpid()}.olean'; tmp.unlink(missing_ok=True); kf.unlink(missing_ok=True)
            st, rc, msgs, junk, s, peak = lean(['-R', str(work()/'src'), '-Ddebug.byAsSorry=true', '-o', str(tmp), str(c)], 9000, 600)
            errs = [m for m in msgs if m['severity'] == 'error']
            if st or rc or not tmp.exists():
                print(f'FAIL cannot stub {rel}: {st or "ERROR"} (fix these syntax/statement errors first)')
                for m in errs[:10]: print(f"-- {rel}:{m['pos']['line']}: {m['data'][:300]}")
                for l in junk[-3:]: print('--', l[:300])
                sys.exit(1)
            if o.is_symlink() or o.exists(): o.unlink()
            o.parent.mkdir(parents=True, exist_ok=True); os.replace(tmp, o); kf.write_text(k, encoding='utf-8')
            print(f'stub {rel} {s:.0f}s {peak} MB', flush=True)
    _key[rel] = k
    return k

def reset():
    shutil.rmtree(work(), ignore_errors=True); init(); t = time.time()
    bad = []
    for f in sorted((R/'U2rs/Proofs').rglob('*.lean')):
        rel = f.relative_to(R).as_posix()
        try: ready(rel)
        except SystemExit: bad.append(rel)
    print(f'ready: {len(_key)} modules, {sum(k.startswith("stub") for k in _key.values())} stubs, {time.time()-t:.0f}s' + (f'; NOT ready: {bad}' if bad else ''))
    return not bad

def init():
    for d in ('ov', 'src'): (work()/d).mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------- peaks, unlock, pass cache
HEAVY = 2000        # MB: a file that needed more than this last time runs alone
def record_peak(rel, mb):
    d = work()/'peaks'; d.mkdir(parents=True, exist_ok=True)
    (d/hashlib.md5(rel.encode()).hexdigest()).write_text(str(mb), encoding='utf-8')
def last_peak(rel):
    try: return int((work()/'peaks'/hashlib.md5(rel.encode()).hexdigest()).read_text(encoding='utf-8'))
    except (OSError, ValueError): return 0

def unlock():
    for f in _held: f.close()
    _held.clear()

# `stop` (skip the rest of a proof) is also a common variable name, so it counts only where a tactic can stand.
# The other words count anywhere: a false alarm is harmless, a miss is not.
CHEAT = re.compile(r'\b(?:sorry|sorryAx|admit)\b|(?:^|\bby\b|\bdo\b|=>|<;>|;|·|\||\()[ \t]*stop\b(?![ \t]*[:⟩,)=])', re.M)
def cheats(text): return bool(CHEAT.search(re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)))

def has_sorry(rel):
    return cheats((R/rel).read_text(encoding='utf-8'))

def pass_key(rel, base):
    """everything a pass depends on: project configuration and other libraries, this tool, and the FULL text of the
    file and of every transitive import (a change low down rechecks everything above it)"""
    return base + digest([pathlib.Path(__file__)] + [R/m for m in closure([rel])])

# ---------------------------------------------------------------- check
def attempt(rel, name, body=None, mem=None, tmo=None):
    """dict(status, errs, secs, peak, junk); body replaces the text of the declaration"""
    ready_all(imports(rel))
    cs = chunks((R/rel).read_text(encoding='utf-8')); k = next((i for i, c in enumerate(cs) if c[1] == name), None)
    if k is None: sys.exit(f'no declaration {name} in {rel}; see: lf.py ls {rel}')
    pre = '\n'.join(c[2] for c in cs[:k]); imp = re.findall(r'^import .*$', pre, re.M)
    pre = re.sub(r'^import .*$', '', pre, flags=re.M)
    # options sit on one line with the first command so that line numbers stay those of FILE
    head = '\n'.join(imp) + ('\n' + 'set_option debug.byAsSorry true' + pre[len(imp) - 1:] if imp else pre)
    head = head + '\nset_option debug.byAsSorry false\n'
    f = work()/'src'/f'Check{os.getpid()}.lean'; _tmp.append(f)
    f.write_text(head + (body or cs[k][2]) + f'\n#print "{DONE}"\n', encoding='utf-8', newline='\n')
    first = head.count('\n') + 1; off = cs[k][0] - first
    st, rc, msgs, junk, s, peak = lean([str(f)], mem or MEM, tmo or TMO)
    errs = [m for m in msgs if m['severity'] == 'error']
    if not st:
        if errs: st = 'ERROR'
        elif rc or not any(m['data'].strip() == DONE for m in msgs): st = 'CRASH'      # never a pass without the marker
        # the declaration's own text: lean's warning also fires for sorries inherited from stubbed statements
        elif cheats(body or cs[k][2]): st = 'SORRY'
        else: st = 'OK'
    E = [(m['pos']['line'] + off if m['pos']['line'] >= first else f"PREFIX {m['pos']['line']}", m['pos']['column'], m['data']) for m in errs]
    return dict(status=st, errs=E, secs=s, peak=peak, junk=junk, rc=rc)

def line(name, r): return f"{r['status']:8}{name}  {len(r['errs'])} errors  {r['secs']:.1f}s  {r['peak']} MB"

def check(rel, name, full=False, brief=False):
    r = attempt(rel, name); print(line(name, r), flush=True)
    if r['status'] in ('CRASH', 'MEMORY', 'TIMEOUT'): print(f"-- NOT CHECKED: {r['status']}, lean exit code {r['rc']}", *r['junk'][-3:], sep='\n-- ')
    if not brief:
        src_lines = (R/rel).read_text(encoding='utf-8').splitlines()
        for l, c, d in r['errs']:
            ctx = f"  | {src_lines[l-1].rstrip()}" if isinstance(l, int) and 1 <= l <= len(src_lines) else ''
            print(f'-- line {l}:{c}:{ctx}\n   ' + (d if full else d[:700]))
    return r['status'] == 'OK'

def check_file(rel, full=False, max_errs=25):
    """Fast whole-file lean check via the overlay (no lake replay spam, shows source line per error)."""
    ready_all(imports(rel))
    src = (R/rel).read_text(encoding='utf-8')
    src_lines = src.splitlines()
    # not work/src: stubs are written there, and checks may now run beside them
    root = work()/'check'/str(os.getpid())
    f = root/rel
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(src + f'\n#print "{DONE}"\n', encoding='utf-8', newline='\n')
    _tmp.append(f)
    st, rc, msgs, junk, s, peak = lean(['-R', str(root), str(f)], MEM, TMO)
    record_peak(rel, peak)
    errs = [m for m in msgs if m['severity'] == 'error']
    if not st:
        if errs: st = 'ERROR'
        elif rc or not any(m['data'].strip() == DONE for m in msgs): st = 'CRASH'
        elif cheats(src): st = 'SORRY'
        else: st = 'OK'
    print(f"{st:8}{rel}  {len(errs)} errors  {s:.1f}s  {peak} MB", flush=True)
    if st in ('CRASH', 'MEMORY', 'TIMEOUT'):
        print(f"-- NOT CHECKED: {st}, lean exit code {rc}", *junk[-3:], sep='\n-- ')
    for m in errs[:max_errs]:
        l, c, d = m['pos']['line'], m['pos']['column'], m['data']
        ctx = f"  | {src_lines[l-1].rstrip()}" if 1 <= l <= len(src_lines) else ''
        print(f'-- {rel}:{l}:{c}:{ctx}\n   ' + (d if full else d[:500]))
    if len(errs) > max_errs:
        print(f'-- ... ({len(errs) - max_errs} more errors suppressed; pass --max N to show more)')
    return st == 'OK'

# ---------------------------------------------------------------- isolate
def arms(L, lo, hi):
    """outermost branches in lines [lo, hi): (first, last+1, kind, column). A branch is a `·`, `| p =>` or `.. by` block."""
    out = []; i = lo
    while i < hi:
        l = L[i]; ind = len(l) - len(l.lstrip()); m = re.match(r'\s*(·|\|)\s', l)
        k = '·' if m and m[1] == '·' else '|' if m and '=>' in l else 'by' if re.search(r'(:= by|\bfrom by)$', l) else None
        j = i + 1
        while j < hi and (not L[j].strip() or len(L[j]) - len(L[j].lstrip()) > ind): j += 1
        if k and sum(bool(x.strip()) for x in L[i:j]) >= 4: out.append((i, j, k)); i = j
        else: i += 1
    return out

def stubbed(L, a):
    i, j, k = a; l = L[i]
    h = l[:l.index('·') + 1] if k == '·' else l[:l.index('=>') + 2] if k == '|' else l
    return [h + ' sorry'] + [''] * (j - i - 1)

def isolate(rel, name, depth, at=None):
    c = next((c for c in chunks((R/rel).read_text(encoding='utf-8')) if c[1] == name), None)
    if not c: sys.exit(f'no declaration {name}')
    L = c[2].splitlines(); off = c[0]
    p0 = next((i for i, l in enumerate(L) if re.search(r':= by\s*$', l) and not re.match(r'\s*(have|obtain|let|suffices)\b', l)), 0)
    def cut(lo, hi, base, ind):
        """no branches left: bisect for the first tactic whose prefix `t1 .. ti; sorry` blows up"""
        T = [i for i in range(lo, hi) if L[i].strip()]
        col = min(len(L[i]) - len(L[i].lstrip()) for i in T); T = [i for i in T if len(L[i]) - len(L[i].lstrip()) == col]
        def bad(n):                      # keep the first n tactics
            e = T[n] if n < len(T) else hi
            r = attempt(rel, name, '\n'.join(base[:e] + ([' ' * col + 'sorry'] if n < len(T) else []) + [''] * (hi - e) + base[hi:]))
            print(f"{ind}{r['status']:8}{r['secs']:6.1f}s {r['peak']:6} MB  first {n} of {len(T)} tactics (to line {e+off-1})", flush=True)
            return r['status'] in ('MEMORY', 'TIMEOUT', 'CRASH')
        if not bad(len(T)): print(ind + 'no blow-up here'); return
        a, b = 0, len(T)
        while b - a > 1:
            m = (a + b) // 2
            if bad(m): b = m
            else: a = m
        print(f'{ind}-> blow-up starts with line {T[b-1]+off}: {L[T[b-1]].strip()[:100]}')
    def go(lo, hi, d, base):
        A = arms(L, lo, hi)
        if not A: return cut(lo, hi, base, '   ' * (depth - d))
        ind = '   ' * (depth - d); res = []
        def live(keep):
            M = list(base)
            for a in A:
                if a != keep: M[a[0]:a[1]] = stubbed(L, a)
            return M
        r = attempt(rel, name, '\n'.join(live(None)))
        print(f"{ind}{r['status']:8}{r['secs']:6.1f}s {r['peak']:6} MB  all {len(A)} branches in {lo+off}-{hi+off-1} stubbed", flush=True)
        if r['status'] in ('MEMORY', 'TIMEOUT', 'CRASH'):       # blows up without any branch: look at the plain lines
            return cut(lo, hi, live(None), ind)
        for a in sorted(A, key=lambda a: a[1] - a[0]):
            if d > 1 and len(res) == len(A) - 1 and not any(x[0] for x in res):   # the rest are fine: blame the last, unrun
                res.append((True, 0, 0, a)); break
            r = attempt(rel, name, '\n'.join(live(a))); res.append((r['status'] in ('MEMORY', 'TIMEOUT', 'CRASH'), r['peak'], r['secs'], a))
            print(f"{ind}{r['status']:8}{r['secs']:6.1f}s {r['peak']:6} MB  only {a[0]+off}-{a[1]+off-1}: {L[a[0]].strip()[:70]}", flush=True)
            if r['status'] == 'ERROR': print(f"{ind}        line {r['errs'][0][0]}: {r['errs'][0][2][:120]!r}")
        if d > 1:
            w = max(res)[3]; M = live(w); print(f'{ind}-> next: {w[0]+off}-{w[1]+off-1}: {L[w[0]].strip()[:70]}', flush=True)
            go(w[0] + 1, w[1], d - 1, M)
    lo, hi, base = p0 + 1, len(L), list(L)
    while at:                               # --from LINE: go down to the innermost branch that starts at or before LINE
        A = arms(L, lo, hi); w = next((a for a in A if a[0] <= at - off < a[1]), None)
        if not w: break
        for a in A:
            if a != w: base[a[0]:a[1]] = stubbed(L, a)
        lo, hi = w[0] + 1, w[1]
        if w[0] == at - off: break
    go(lo, hi, depth, base)

# ---------------------------------------------------------------- health
def health():
    """Static check, no Lean: files no root imports (a build never checks them), sorries, hypothesis bundles."""
    seen, todo = set(), ['U2rs.lean']
    while todo:
        rel = todo.pop()
        if rel not in seen and (R/rel).exists(): seen.add(rel); todo += imports(rel)
    files = sorted(p.relative_to(R).as_posix() for p in (R/'U2rs').rglob('*.lean') if not p.name.endswith('_Template.lean'))
    bare = lambda t: re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', lambda m: '\n' * m[0].count('\n'), t, flags=re.S))
    orphans = [f for f in files if f not in seen]
    print(f'{len(files)} files, {len(orphans)} not imported by U2rs.lean (never built):', *orphans, sep='\n  ')
    for f in files:
        L = bare((R/f).read_text(encoding='utf-8')).split('\n')
        for i, l in enumerate(L, 1):
            if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\s', l): print(f'UNPROVED {f}:{i}: {l.strip()[:100]}')
            m = re.match(r'\s*structure\s+(\w*(Hyps|Helpers|Bridge))\b', l)
            if m: print(f'ASSUMPTION BUNDLE {f}:{i}: {m[1]}')
    return not orphans

# ---------------------------------------------------------------- sweep
def sweep(roots, full=False, max_errs=25, jobs=1, cache=False, everything=False):
    """Every error in the tree in one pass.  Files are taken in dependency order; a file that is not up to date is
    stubbed (every `by` proof becomes sorry) so that the files importing it can be checked, and checked in full,
    `jobs` at a time.  Only an error that survives stubbing (a broken statement or definition) hides its importers.
    `cache`: do not recheck a file that passed with exactly the same inputs.  `everything`: recheck current files too."""
    t0 = time.time()
    files = [f.relative_to(R).as_posix() for f in sorted((R/'U2rs/Proofs').rglob('*.lean'))]
    order = [m for m in closure(roots or files) if 'Proofs' in m]
    old = stale(order)
    base = digest(project_files()) if cache else ''
    pf = work()/'passed.json'
    try: passed = json.loads(pf.read_text(encoding='utf-8'))
    except (OSError, ValueError): passed = {}
    if not isinstance(passed, dict): passed = {}
    before = digest([R/m for m in closure(order)])
    failed, blocked, todo, cached = [], {}, [], 0
    # phase 1: stubs, serial
    for rel in order:
        cause = next((blocked[d] for d in imports(rel) if d in blocked), None)
        if cause: blocked[rel] = cause; continue
        try:
            ready_all(imports(rel))
            need = everything or rel in old or has_sorry(rel) or any(_key.get(d, '').startswith('stub') for d in imports(rel))
        except SystemExit as e:
            if isinstance(e.code, str): print(f'-- {rel}: {e.code}')
            blocked[rel] = rel; failed.append(rel); continue
        if not need: continue
        if cache and passed.get(rel) == pass_key(rel, base): cached += 1; print(f'CACHED  {rel}', flush=True)
        else: todo.append(rel)
        try: ready_all([rel])
        except SystemExit as e:          # its statements do not elaborate: check it anyway, hide its importers
            if isinstance(e.code, str): print(f'-- {rel}: {e.code}')
            blocked[rel] = rel
            if rel not in todo: todo.append(rel)
    unlock()                             # the parent must not hold a slot while its children wait for one

    # phase 2: checks, each in its own process (the slot list is per process, so threads would share one slot)
    snap = work()/f'snapshot{os.getpid()}.json'; _tmp.append(snap)
    snap.write_text(json.dumps(_stale), encoding='utf-8')
    child_env = dict(os.environ, LF_STALE=str(snap))
    def start(rel):
        cmd = [sys.executable, str(pathlib.Path(__file__).resolve()), 'file', rel, '--root', str(R), '--mem', str(MEM), '--timeout', str(TMO), '--max', str(max_errs)] + (['-g'] if full else [])
        log = tempfile.TemporaryFile(mode='w+b')
        return subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, env=child_env), log
    def finish(rel, proc, log):
        log.seek(0); out = log.read().decode('utf-8', 'replace'); log.close()
        res = re.search(r'^(OK|ERROR|SORRY|CRASH|MEMORY|TIMEOUT)\s+' + re.escape(rel) + r'\s', out, re.M)
        status = res[1] if res else 'CRASH'               # no result line: not a pass
        if proc.returncode != 0 and status == 'OK': status = 'CRASH'
        return status, out
    light = [r for r in todo if last_peak(r) <= HEAVY] if jobs > 1 else []
    alone = [r for r in todo if r not in light]
    results, running, done, retried = {}, {}, 0, set()
    try:
        while light or alone or running:
            while light and len(running) < jobs: r = light.pop(0); running[r] = start(r)
            if not light and not running and alone: r = alone.pop(0); running[r] = start(r)
            for rel, (proc, log) in list(running.items()):
                if proc.poll() is None: continue
                del running[rel]
                status, out = finish(rel, proc, log)
                if status in ('CRASH', 'MEMORY', 'TIMEOUT') and rel not in retried:
                    retried.add(rel); alone.append(rel); print(f'RETRY   {rel} ({status}), alone', flush=True); continue
                done += 1; results[rel] = status
                lines = [l for l in out.splitlines() if not l.startswith(('stub ', 'waiting for a lean slot'))]
                if not any(l.startswith(status) for l in lines): lines.insert(0, f'{status:8}{rel}  no result from the check')
                print(f'[{done}/{len(todo)} {time.time()-t0:.0f}s] ' + '\n'.join(lines), flush=True)
            time.sleep(.1)
    finally:
        for proc, log in running.values(): proc.terminate()
    for rel in todo:
        if results.get(rel) != 'OK' and rel not in failed: failed.append(rel)
    changed = digest([R/m for m in closure(order)]) != before
    if cache and not changed:
        for rel in todo:
            if results.get(rel) == 'OK': passed[rel] = pass_key(rel, base)
        for rel in failed: passed.pop(rel, None)
        tmp = work()/f'passed{os.getpid()}.json'; tmp.write_text(json.dumps(passed), encoding='utf-8'); os.replace(tmp, pf)

    causes = sorted(set(blocked.values()))
    print(f'\nSWEEP: {len(order)} modules, {len(todo)} checked, {cached} cached, {len(failed)} with problems, {len(blocked) - len(causes)} not checked, {time.time()-t0:.0f}s')
    for f in failed: print(('  STATEMENT/DEFINITION ERROR (blocks its importers) ' if f in causes else '  proof errors ') + f)
    for f, c in blocked.items():
        if f != c: print(f'  not checked {f}  (blocked by {c})')
    if changed: print('  SOURCES CHANGED DURING THE SWEEP: run it again')
    return not failed and not blocked and not changed

# ---------------------------------------------------------------- verify
def verify(rels, one=False):
    """one: build one module at a time in one slot, next to the checks of other agents"""
    ok = True
    for rel in rels:
        old = [m for m in stale([rel]) if m != rel]
        if old: print(f'note: {len(old)} imports of {rel} are out of date; verify builds them first, which can take long', flush=True)
    lock(exclusive=not one)
    for rel in rels:
        mod = rel[:-5].replace('/', '.')
        st, rc, out, s, peak = run([bin_exe('lake'), 'build', mod], R, dict(os.environ, LEAN_NUM_THREADS='1' if one else '2'), MEM, max(TMO, 3600))
        bad = re.findall(r'^error: .*(?:\n(?!error|warning|info|⚠|✖|✔|ℹ).*){0,6}', out, re.M)
        done = not st and rc == 0 and built(rel).exists() and built(rel).stat().st_mtime >= (R/rel).stat().st_mtime
        ax = ''
        if done:
            f = work()/'src'/'Ax.lean'
            f.write_text(f'import {mod}\nimport Lean.Elab.Command\nopen Lean in\nrun_cmd do\n  let env ← getEnv\n  let some m := env.getModuleIdx? `{mod} | throwError "no module"\n  let mut n : Nat := 0\n'
                '  for c in (env.header.moduleData[m.toNat]!).constNames do\n    if let some (.thmInfo _) := env.find? c then\n      n := n + 1\n'
                f'      let bad := (← Elab.Command.liftCoreM (collectAxioms c)).filter (fun a => a ∉ [{", ".join("`" + a for a in STD)}])\n'
                '      if bad.size > 0 then logError m!"{c} uses {bad.toList}"\n' f'  logInfo m!"{DONE} {{n}}"\n', encoding='utf-8', newline='\n')
            p = (work()/'leanpath'); e = env(); e['LEAN_PATH'] = p.read_text(encoding='utf-8')
            st2, rc2, o2, s2, pk = run([bin_exe('lean'), '--json', str(f)], R, e, MEM, 600)
            m = [json.loads(l) for l in o2.splitlines() if l.startswith('{')]
            bad = [x['data'] for x in m if x['severity'] == 'error']; n = [x['data'] for x in m if DONE in x['data']]
            if st2 or not n: done = False; bad.append(f'axiom check did not finish: {st2} {rc2} {o2[-300:]}')
            else: ax = f"  {n[0].split()[-1]} theorems, axioms standard" if not bad else ''
        good = done and not bad; ok &= good
        print(f"{'VERIFIED' if good else 'FAILED'} {mod}  {s:.0f}s  peak {peak} MB{ax}" + ('' if good else f'  {st or "exit code " + str(rc)}'), flush=True)
        for b in bad[:20]: print('-- ' + b[:900])
        if not good and not bad: print(out[-800:])
    return ok

def main():
    global MEM, TMO, R
    a = sys.argv[1:]; full = '-g' in a; a = [x for x in a if x != '-g']; d = 2
    def opt(n, f):
        nonlocal a
        if n in a: i = a.index(n); v = f(a[i + 1]); a = a[:i] + a[i + 2:]; return v
    MEM = opt('--mem', int) or (1500 if a[:1] == ['isolate'] else MEM); TMO = opt('--timeout', int) or TMO; R = opt('--root', pathlib.Path) or R; d = opt('-d', int) or 99; at = opt('--from', int); max_errs = opt('--max', int) or 25
    jobs = opt('-j', int) or 1; cache = '--cache' in a; everything = '--all' in a; a = [x for x in a if x not in ('--cache', '--all')]
    if not a or a[0] not in ('ls', 'file', 'check', 'checkall', 'isolate', 'verify', 'reset', 'health', 'sweep'): print(__doc__); return 2
    if a[0] == 'health': return 0 if health() else 1
    init(); op = a[0]
    if op == 'reset': return 0 if reset() else 1
    if op == 'sweep': return 0 if sweep([rel_of(f) for f in a[1:]], full, max_errs, jobs, cache, everything) else 1
    if op == 'verify': return 0 if verify([rel_of(f) for f in a[1:] if f != '--one'], '--one' in a) else 1
    rel = rel_of(a[1])
    if op == 'file': return 0 if check_file(rel, full, max_errs) else 1
    cs = chunks((R/rel).read_text(encoding='utf-8'))
    if op == 'ls': [print(l, n) for l, n, t in cs if n]; return 0
    if op == 'check':
        ok = True
        for name in a[2:]: ok &= check(rel, name, full)
        return 0 if ok else 1
    if op == 'isolate': isolate(rel, a[2], d, at); return 0
    names = [n for n, l, t in [(c[1], c[0], c[2]) for c in cs] if n and re.search(r'^[^/\n]*\b(theorem|lemma)\b', re.sub(r'/-.*?-/', '', t, flags=re.S), re.M) and 'by' in t]
    if len(a) > 2: names = names[names.index(a[2]):]
    bad = [n for n in names if not check(rel, n, full, brief=not full)]
    print(f'{len(names)} checked, {len(names)-len(bad)} OK, {len(bad)} not OK' + (': ' + ' '.join(bad) if bad else '')); return 1 if bad else 0

if __name__ == '__main__':
    signal.signal(signal.SIGTERM, lambda *a: sys.exit(143))   # so that `run` kills its lean process
    sys.exit(main())

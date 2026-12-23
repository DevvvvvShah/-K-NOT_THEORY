#!/usr/bin/env python3
"""Tests of lf.py on a tiny Lean project (no Mathlib).  Usage: test_lf.py [lf.py]   (needs elan and the toolchain)

The property under test: the tool never reports OK, or skips a file, when `lake build` would fail."""
import os, pathlib, shutil, signal, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
TOOL = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else HERE/'lf.py').resolve()
LAKE = os.path.expanduser('~/.elan/bin/lake')
FILES = {
    'lakefile.toml': 'name = "u2rs"\ndefaultTargets = ["U2rs"]\n[[lean_lib]]\nname = "U2rs"\n',
    'U2rs.lean': 'import U2rs.Proofs.C\nimport U2rs.Proofs.D\n',
    'U2rs/Defs.lean': 'def base : Nat := 2\n',
    'U2rs/Proofs/A.lean': 'import U2rs.Defs\ntheorem a_pos : 0 < base := by decide\n',
    'U2rs/Proofs/B.lean': 'import U2rs.Proofs.A\ntheorem b_two : base = 2 := by rfl\n',
    'U2rs/Proofs/C.lean': 'import U2rs.Proofs.B\ntheorem c_two : base + 0 = 2 := by exact b_two\n',
    'U2rs/Proofs/D.lean': 'import U2rs.Defs\ntheorem d_refl : base = base := by rfl\n',
}
results = []

class Project:
    def __init__(self, build=True):
        self.dir = pathlib.Path(tempfile.mkdtemp(prefix='lftest'))
        shutil.copy(HERE.parents[1]/'lean/lean-toolchain', self.dir)
        for n, t in FILES.items(): self.write(n, t)
        if build: assert self.lake().returncode == 0
    def write(self, n, t):
        f = self.dir/n; f.parent.mkdir(parents=True, exist_ok=True); f.write_text(t)
    def edit(self, n, a, b):
        t = (self.dir/n).read_text(); assert a in t, (n, a); self.write(n, t.replace(a, b))
    def lake(self): return subprocess.run([LAKE, 'build'], cwd=self.dir, capture_output=True, text=True)
    def lf(self, *a, **kw):
        r = subprocess.run([sys.executable, str(TOOL), *a, '--root', str(self.dir)], capture_output=True, text=True, timeout=600, **kw)
        return r.returncode, r.stdout + r.stderr
    def close(self):
        shutil.rmtree(self.dir, ignore_errors=True)

def ok_line(out, f): return any(l.split()[:2] == ['OK', f'U2rs/Proofs/{f}.lean'] or (l.startswith('[') and f'OK      U2rs/Proofs/{f}.lean' in l) for l in out.splitlines())

def test(fn):
    p = Project()
    t = time.time()
    try: fn(p); results.append((fn.__name__, True, ''))
    except Exception as e: results.append((fn.__name__, False, f'{type(e).__name__}: {e}'[:600]))
    finally: p.close()
    n, good, why = results[-1]
    print(f"{'pass' if good else 'FAIL'}  {n}  ({time.time()-t:.0f}s)" + ('' if good else f'\n      {why}'), flush=True)

def expect(cond, out): 
    if not cond: raise AssertionError(out[-700:])

JOBS = ([], ['-j', '3'])
NEW = 'def sweep(roots, full=False, max_errs=25, jobs' in TOOL.read_text()
MODES = JOBS if NEW else JOBS[:1]

def t00_clean(p):
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 0, out)

def t01_broken_proof(p):
    p.edit('U2rs/Proofs/B.lean', 'by rfl', 'by exact Nat.zero_add 5')
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 1 and 'proof errors U2rs/Proofs/B.lean' in out and not ok_line(out, 'B'), out)

def t02_broken_statement(p):
    p.edit('U2rs/Proofs/A.lean', '0 < base', '0 < base.nosuchfield')
    for j in MODES:
        rc, out = p.lf('sweep', *j)
        expect(rc == 1 and 'not checked U2rs/Proofs/B.lean' in out and 'not checked U2rs/Proofs/C.lean' in out and not ok_line(out, 'B'), out)

def t03_sorry(p):
    for word in ('sorry', 'admit'):
        p.write('U2rs/Proofs/D.lean', f'import U2rs.Defs\ntheorem d_refl : base = base := by {word}\n')
        for j in MODES:
            rc, out = p.lf('sweep', *j); expect(rc == 1 and not ok_line(out, 'D'), out)
    p.lake()                                     # lake accepts `sorry`: an up-to-date file with one must still fail
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 1, out)

def t03a_stop_is_also_a_name(p):
    p.write('U2rs/Proofs/D.lean', 'import U2rs.Defs\ntheorem d_refl : base = base := by\n  have stop : base = base := rfl\n  exact stop\n')
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 0, out)
    for body in ('by\n  stop\n  rfl', 'by stop rfl', 'by\n  have h : True := by stop trivial\n  rfl', 'by (stop rfl)', 'by\n  · stop\n    rfl'):
        p.write('U2rs/Proofs/D.lean', f'import U2rs.Defs\ntheorem d_refl : base = base := {body}\n')
        rc, out = p.lf('file', 'D'); expect(rc == 1 and not ok_line(out, 'D'), body + '\n' + out)

def t03b_native_decide(p):
    p.write('U2rs/Proofs/D.lean', 'import U2rs.Defs\ntheorem d_refl : base = 2 := by native_decide\n')
    rc, out = p.lf('verify', 'D'); expect(rc == 1 and 'FAILED' in out, out)

def t04_timeout_and_memory(p):
    p.edit('U2rs/Proofs/B.lean', 'by rfl', 'by (run_tac (IO.sleep 60000)); rfl')
    p.write('U2rs/Proofs/B.lean', 'import U2rs.Proofs.A\nimport Lean.Elab.Command\nrun_cmd (IO.sleep 60000 : IO Unit)\ntheorem b_two : base = 2 := by rfl\n')
    rc, out = p.lf('file', 'B', '--timeout', '8'); expect(rc == 1 and 'TIMEOUT' in out, out)
    rc, out = p.lf('file', 'D', '--mem', '1'); expect(rc == 1 and not ok_line(out, 'D'), out)

def t05_stale_translation(p):
    p.edit('U2rs/Defs.lean', ':= 2', ':= 3')        # B and C are now false, nothing rebuilt
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 1 and not ok_line(out, 'B'), out)
    rc, out = p.lf('check', 'B', 'b_two'); expect(rc != 0 and 'OK ' not in out, out)
    rc, out = p.lf('file', 'B'); expect(rc != 0 and not ok_line(out, 'B'), out)

def t06_copied_newer_build(p):
    time.sleep(1.1)
    p.edit('U2rs/Proofs/B.lean', 'base = 2', 'base = 7')                # B is now false
    now = time.time() + 30
    for f in (p.dir/'.lake').rglob('*'):
        if f.is_file(): os.utime(f, (now, now))                            # build files newer than the source
    for j in MODES:
        rc, out = p.lf('sweep', *j); expect(rc == 1 and 'B.lean' in out and not ok_line(out, 'B'), out)

def t07_cache(p):
    if not NEW: raise AssertionError('no cache in this version')
    def run(): return p.lf('sweep', '--all', '--cache')
    rc, out = run(); expect(rc == 0 and 'CACHED' not in out, out)
    rc, out = run(); expect(rc == 0 and ' 0 checked, 4 cached' in out, out)
    p.edit('U2rs/Proofs/C.lean', 'exact b_two', 'exact (b_two)')          # a leaf of the chain
    rc, out = run(); expect(rc == 0 and ' 1 checked, 3 cached' in out, out)
    p.edit('U2rs/Proofs/A.lean', 'by decide', 'by  decide')                # low in the chain: A, B, C again
    rc, out = run(); expect(rc == 0 and ' 3 checked, 1 cached' in out, out)
    p.edit('U2rs/Defs.lean', ':= 2', ':= 2\ndef extra : Nat := 1'); p.lake()
    rc, out = run(); expect(rc == 0 and ' 4 checked, 0 cached' in out, out)
    p.edit('U2rs/Proofs/C.lean', 'exact (b_two)', 'exact b_nothing')
    for _ in range(2):
        rc, out = run(); expect(rc == 1 and '1 checked' in out and not ok_line(out, 'C'), out)   # a failure is never cached
    for f in (HERE/'work').glob('*/passed.json'):
        if f.stat().st_mtime > time.time() - 600: f.write_text('{broken')
    rc, out = run(); expect(rc == 1 and ' 0 cached' in out, out)

def t08_parallel_matches_serial(p):
    if not NEW: raise AssertionError('no -j in this version')
    import random
    random.seed(1)
    for i in range(12):
        for n, t in FILES.items(): p.write(n, t)
        p.lake()
        for f in random.sample('ABCD', random.randint(1, 2)):
            p.edit(f'U2rs/Proofs/{f}.lean', 'by ', 'by fail; ')
        a = p.lf('sweep', '--all'); b = p.lf('sweep', '--all', '-j', '3')
        verdict = lambda o: sorted(l.strip() for l in o.splitlines() if l.startswith('  '))
        expect(a[0] == b[0] == 1 and verdict(a[1]) == verdict(b[1]), a[1] + '\n=== -j 3 ===\n' + b[1])

def t09_two_sweeps_and_verify(p):
    if not NEW: raise AssertionError('no -j in this version')
    cmd = lambda *a: subprocess.Popen([sys.executable, str(TOOL), *a, '--root', str(p.dir)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    ps = [cmd('sweep', '--all', '-j', '3'), cmd('sweep', '--all', '-j', '3'), cmd('verify', '--one', 'D')]
    peak = 0; end = time.time() + 600
    while any(q.poll() is None for q in ps):
        n = subprocess.run("ps -eo args | grep -c '[b]in/lean --json.*lftest'", shell=True, capture_output=True, text=True).stdout.strip()
        peak = max(peak, int(n or 0)); time.sleep(.2)
        expect(time.time() < end, 'deadlock')
    outs = [q.communicate()[0] for q in ps]
    expect(all(q.returncode == 0 for q in ps), '\n'.join(outs))
    expect(peak <= int(os.environ.get('LF_SLOTS', 3)), f'{peak} lean processes at once')

def t10_agrees_with_lake(p):
    muts = [('U2rs/Defs.lean', ':= 2', ':= 3'), ('U2rs/Proofs/A.lean', 'by decide', 'by rfl'), ('U2rs/Proofs/A.lean', 'a_pos', 'a_pos2'),
            ('U2rs/Proofs/B.lean', 'b_two :', 'b_renamed :'), ('U2rs/Proofs/C.lean', 'import U2rs.Proofs.B', 'import U2rs.Proofs.A'),
            ('U2rs/Proofs/D.lean', 'base = base', 'base = 5')]
    for n, a, b in muts:
        for k, t in FILES.items(): p.write(k, t)
        p.lake(); p.edit(n, a, b)
        swept = {j and 'par' or 'ser': p.lf('sweep', *j) for j in MODES}
        lake_ok = p.lake().returncode == 0
        for rc, out in swept.values(): expect(lake_ok or rc == 1, f'{n}: {b}: lake fails, sweep passes\n{out}')

for name, fn in sorted((k, v) for k, v in globals().items() if k.startswith('t') and k[1:3].isdigit() and callable(v)):
    test(fn)
bad = [n for n, good, _ in results if not good]
print(f'{len(results) - len(bad)}/{len(results)} passed with {TOOL.name}' + (f'; failed: {", ".join(bad)}' if bad else ''))
sys.exit(1 if bad else 0)

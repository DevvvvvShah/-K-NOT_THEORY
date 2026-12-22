#!/usr/bin/env python3
"""Mechanical rewrite of old-Aeneas proof idioms.   rules.py FILE...      show what would change
                                                 rules.py -w FILE...   edit in place
Run it once per file, on files not converted yet; then check with lf.py."""
import difflib, re, sys
MAC = '''
/-- `h : (something that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (have h' := ok.injEq.mp $h; subst h')
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | (simp; omega) | scalar_tac | simp_all))
'''
def rewrite(t):
    n = {}
    def sub(k, a, b):
        nonlocal t
        t, c = re.subn(a, b, t, flags=re.M); n[k] = n.get(k, 0) + c
    def keep(s): return [x.strip() for x in s.split(',') if x.strip() not in ('ok.injEq', 'Prod.mk.injEq', '')]
    # pairs:  simp only [.., ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    def pair(m):
        k = keep(m[2]); i = m[4]
        return m[1] + (f'try simp only [{", ".join(k)}] at {m[3]}\n{i}' if k else '') + \
            f'replace {m[3]} := Aeneas.Std.Result.ok_injective {m[3]}\n{i}rw [Prod.mk.injEq] at {m[3]}\n{i}obtain ⟨rfl, rfl⟩ := {m[3]}'
    sub('pair', r'^([ \t]*(?:· )?)simp only \[([^\]]*ok\.injEq[^\]]*)\] at (\w+)\n([ \t]*)rcases \3 with ⟨rfl, rfl⟩', pair)
    # single:  simp only [A, ok.injEq] at h; subst h      (A is kept, as `try`)
    def one(m):
        k = keep(m[1]); return (f'(try simp only [{", ".join(k)}] at {m[2]}); ' if k else '') + f'okinj {m[2]}'
    sub('okinj', r'simp only \[([^\]]*ok\.injEq)\] at (\w+)(?:;|\n)\s*subst \2\b', one)
    sub('cases', r'\bcases (hbody|hok|hrest|hinner|hy)\b(?! with)', r'okinj \1')
    sub('step', r':= by step$', ':= by stepd')
    sub('step', r'\(by step(?:; all_goals omega)? :', '(by stepd :')
    sub('stepgoals', r'\bstep; all_goals (?:simp only \[alloc\.vec\.Vec\.length\]; )?omega\b', 'stepd')
    # ok_of_spec: `( .. :)` elaborates it without the expected type, else P is inferred wrongly
    sub('lift', r'exact ok_of_spec (\w+) rfl$', r'(rw [lift] at \1; simpa [WP.spec_ok] using \1)')
    sub('spec', r'exact ok_of_spec (\w+) (\w+)\b(?! ?:\))', r'exact (ok_of_spec \1 \2 :)')
    sub('spec', r':= ok_of_spec (h\w*) (h\w+)$', r':= (ok_of_spec \1 \2 :)')
    sub('try', r'^(\s*)(simp only \[lift, bind_ok\] at \w+)$', r'\1try \2')
    sub('minus', r'^(\s*)-1 ≤ ', r'\1(-1 : Int) ≤ ')
    # fields of a structure update over several lines must be aligned with the first field
    L = t.split('\n'); n['align'] = 0
    for i, l in enumerate(L[:-1]):
        ms = list(re.finditer(r"\{ [\w.']+ with (?=\w)", l))
        if not ms or not l.rstrip().endswith(',') or l[ms[-1].start():].count('{') <= l[ms[-1].start():].count('}'): continue
        col = ms[-1].end(); j = i + 1
        while j < len(L) and re.match(r'\s*\w+ := ', L[j]):
            s = L[j].lstrip()
            if len(L[j]) - len(s) != col: L[j] = ' ' * col + s; n['align'] += 1
            if not s.rstrip().endswith(','): break
            j += 1
    t = '\n'.join(L)
    if re.search(r'\b(okinj \w|stepd\b)', t) and 'local macro "okinj' not in t:
        t = re.sub(r'^(namespace [^\n]*\n)', lambda m: m[1] + MAC, t, count=1, flags=re.M)
    return t, n
w = '-w' in sys.argv
for p in [a for a in sys.argv[1:] if a != '-w']:
    a = open(p, encoding='utf-8').read(); b, n = rewrite(a)
    if w: open(p, 'w', encoding='utf-8', newline='\n').write(b)
    else: print('\n'.join(difflib.unified_diff(a.split('\n'), b.split('\n'), p, p, lineterm='', n=0)))
    print(('changed ' if w else 'would change ') + p, {k: v for k, v in n.items() if v}, file=sys.stderr)

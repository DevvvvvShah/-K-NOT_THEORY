#!/usr/bin/env python3
"""Write the coverage certificate of a range campaign: Bridge/Cert/N<N>.lean.

    git show origin/vol/ledger:research/exact/volunteer/campaigns/ID/campaign.json > DIR/campaign.json
    git show origin/vol/ledger:research/exact/volunteer/ledger/ID/ranges.ndjson    > DIR/ranges.ndjson
    python3 -I gen_cert.py DIR/campaign.json DIR/ranges.ndjson Bridge/Cert/N50.lean

The Lean theorem says that the multiplier is coprime to the number of tasks and that the recorded ranges cover all
task indices.  It does not say that the ranges were run: that is the evidence of the campaign (plan/07_top.md §4 (b)).
Only rows of the pinned binary with `-perm affine-phi-v1` count.  The script refuses gaps.
"""
import argparse, collections, hashlib, json, math, pathlib, re, sys

TARGET_COMMIT = 'a5a24329028f73103119acd77e5cbaf616645354'
TARGET_PRESET = 'rcFast'
PERM = 'affine-phi-v1'


def die(msg):
    sys.exit('gen_cert: ' + msg)


def word(value, pattern, what):
    """only checked text goes into the Lean file"""
    if not isinstance(value, str) or not re.fullmatch(pattern, value):
        die(f'bad {what}: {value!r}')
    return value


def natural(value, what):
    if type(value) is not int or value < 0:
        die(f'bad {what}: {value!r}')
    return value


def multiplier(total):
    """`affine_multiplier` of driver.rs, with `floor(total / phi)` in integer arithmetic"""
    if total <= 1:
        return 0
    base = (math.isqrt(5 * total * total) - total) // 2
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    if base != math.floor(total / phi):
        die(f'the float of the driver differs from the integer value at T = {total}')

    def good(a):
        return 0 < a < total and math.gcd(a, total) == 1

    if good(base):
        return base
    for off in range(1, total + 1):
        for a in (base + off, base - off):
            if good(a):
                return a
    return 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('campaign', type=pathlib.Path)
    ap.add_argument('ranges', type=pathlib.Path)
    ap.add_argument('out', type=pathlib.Path)
    args = ap.parse_args()

    camp = json.loads(args.campaign.read_text(encoding='utf-8'))
    runner = camp['runner']
    cid = word(camp['id'], r'[A-Za-z0-9._-]+', 'id')
    n = natural(camp['N'], 'N')
    total = natural(camp['total_tasks'], 'total_tasks')
    commit = word(runner['source_commit'], r'[0-9a-f]{40}', 'source_commit')
    preset = word(runner['preset'], r'[A-Za-z0-9]+', 'preset')
    binary = word(runner['u2rs']['sha256'], r'[0-9a-f]{64}', 'u2rs sha256')
    if camp.get('mode') != 'range' or runner.get('perm') != PERM:
        die('not a range campaign with -perm ' + PERM)
    if total == 0:
        die('no tasks')

    data = args.ranges.read_bytes()
    ivs, dropped, commits, last = set(), collections.Counter(), collections.Counter(), ''
    for k, line in enumerate(data.decode('utf-8').splitlines(), 1):
        if not line.strip():
            continue
        row = json.loads(line)
        if row.get('u2rs_sha256') != binary:
            dropped['other binary'] += 1
            continue
        if row.get('perm') != PERM:
            dropped['other perm'] += 1
            continue
        lo, hi = natural(row.get('lo'), f'lo, line {k}'), natural(row.get('hi'), f'hi, line {k}')
        if not lo < hi <= total:
            die(f'line {k}: bad range [{lo}, {hi})')
        ivs.add((lo, hi))
        commits[word(row.get('source_commit'), r'[0-9a-f]{40}', 'row source_commit')] += 1
        last = max(last, word(row.get('time'), r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ', 'time'))
    ivs = sorted(ivs)

    pos, gaps = 0, []
    for lo, hi in ivs:
        if lo > pos:
            gaps.append((pos, lo))
        pos = max(pos, hi)
    if pos < total:
        gaps.append((pos, total))
    if gaps:
        die(f'{len(gaps)} gaps, {sum(b - a for a, b in gaps)} of {total} tasks missing, first {gaps[:5]}; '
            f'dropped rows: {dict(dropped)}')

    a = multiplier(total)
    target = commit == TARGET_COMMIT and preset == TARGET_PRESET
    note = (f'The binary is the target of the proof (source {TARGET_COMMIT[:8]}, preset {TARGET_PRESET}).' if target else
            f'**The binary is NOT the target of the proof** (source {TARGET_COMMIT[:8]}, preset {TARGET_PRESET}):\n'
            'this file tests the generator and is not evidence for any bound.')
    # one list literal per 300 ranges: the elaborator recurses on the length of a literal
    chunks = [ivs[i:i + 300] for i in range(0, len(ivs), 300)]
    lists = '\n\n'.join(
        f'def ivs{k} : List Interval := [\n' +
        ',\n'.join('  ' + ', '.join(f'⟨{lo}, {hi}⟩' for lo, hi in c[i:i + 6]) for i in range(0, len(c), 6)) + ']'
        for k, c in enumerate(chunks))
    names = [f'ivs{k}' for k in range(len(chunks))]
    joined = ' ++\n  '.join(' ++ '.join(names[i:i + 8]) for i in range(0, len(names), 8))
    text = f'''import U2rs.Proofs.RangeCover

/-! GENERATED by `gen_cert.py`; do not edit.  Coverage of the range campaign `{cid}`.

{note}

* N = {n}, tasks T = {total}, multiplier A = {a}, `-perm {PERM}`
* campaign source {commit}, preset {preset}
* u2rs binary sha256 {binary}
* ledger rows file sha256 {hashlib.sha256(data).hexdigest()}
* {len(ivs)} distinct ranges, latest row {last}
* rows by the checkout commit they record: {', '.join(f'{c[:8]}: {m}' for c, m in sorted(commits.items()))}
* rows dropped: {dict(dropped) or 'none'}

The theorem is arithmetic only.  That the ranges were run is the evidence of the campaign, not proved here. -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace U2rsBridge.Cert.N{n}
open U2rs.RangeCover

def T : Nat := {total}
def A : Nat := {a}

{lists}

def ivs : List Interval :=
  {joined}

theorem cover : (Nat.gcd A T == 1 && coversCheck T ivs) = true := by decide +kernel

end U2rsBridge.Cert.N{n}
'''
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(text, encoding='utf-8')
    print(f'{args.out}: N = {n}, T = {total}, A = {a}, {len(ivs)} ranges, {"target" if target else "NOT the target"} binary')


if __name__ == '__main__':
    main()

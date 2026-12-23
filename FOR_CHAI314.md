# Notes for chai314 `main`

## 1. The nightly range audit does not run the campaign's command (`vol-audit.yml`, range mode)

Seen by reading `.github/workflows/vol-audit.yml` on `main` (`bd1f4a1b`); not seen failing.

The range branch of the audit builds its own flags and never reads `runner.preset`:
`-mstonly -noreduce -notour -tau 0 ... -aot -aotm -walk 8 N/2+2 ...`, plus `-prime` when P = 1.
These are the `rcMain` flags. For an `rcFull` or `rcFast` campaign this means:

- it can report a false words mismatch on a correct chunk;
- a pass does not check the command that volunteers actually ran.

Suggested fix: build the audit command from the same source as `vol-run.yml` (preset, gwk and every other flag),
so the two cannot drift apart.

## 2. `source_commit` in the N48-prime ledger does not identify the binary

All 3222 rows of `ledger/N48-prime/ranges.ndjson` come from binary `dd09e397...`, but 3142 record
`source_commit` `483bc38e` and 80 record `a5a24329`. Trust `u2rs_sha256`, not `source_commit`.

## 3. What the Lean proof will and will not cover

The proof targets `a5a24329` with `--preset rcFast`. Results from other binaries, including the finished
N48-prime run, are not covered by it. The proof is not finished.

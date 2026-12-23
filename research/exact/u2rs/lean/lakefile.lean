import Lake
open Lake DSL System

/-! Lean project of the Rust search (Aeneas output) and its soundness proof against L42.

Dependencies:
* the Aeneas Lean library (it requires Mathlib v4.36.0 itself): a local checkout if
  `/opt/aeneas/aeneas-src` exists (cloud session), else the GitHub commit the Rust was translated with;
* L42, the verified Lean search (`../../lean44/ci`, the no-Mathlib build of `../../lean44/L42`).
-/

package u2rs

private def haveLocalAeneas : Bool := run_io
  return (← FilePath.pathExists "/opt/aeneas/aeneas-src/backends/lean")

meta if haveLocalAeneas then
  require aeneas from "/opt/aeneas/aeneas-src/backends/lean"
else
  require aeneas from git
    "https://github.com/AeneasVerif/aeneas" @ "bdd300bddcc9704c6c46273d38478ed30af1c5f3" / "backends" / "lean"

require l42ci from "../../lean44/ci"

/-- Aeneas output of the range driver's pure functions (`../drvcheck`). -/
lean_lib U2drv

@[default_target]
lean_lib U2rs

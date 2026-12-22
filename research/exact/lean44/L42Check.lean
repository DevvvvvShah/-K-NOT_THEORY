import L42.Targets
import L42.Batch
import L42.Split
open L42

/-- usage: check42 N R [P]
    With P = 1 the configuration is `rcPlane` (the DMON9 plane test on; bounds from these runs assume
    Lemma 3).  With P = 2 it is `rcAotp` (the per-plane travel test, no hypothesis), with P = 3 it is
    `rcPlaneAotp` (both; assumes Lemma 3).  Otherwise it is `rcMain`:
    runs part R of the search for length N with the configuration `rcMain` (that is, `runPart rcMain N R`),
    prints the returned words, and for every target t with N < t.L prints the value of
    `checkPart2 t rcMain N R` (= `(runPart rcMain N R).out.all (sepW t)`, by definition) as
      RESULT n=N r=R m=M target=K ok=B
    followed by a line with the node count.

    Two more modes let several threads share one part (see `L42/Split.lean`):

    `check42 enum N R P D`: walks part R down to depth D (2 <= D <= N - 2, D at least the split
    depth) and prints, one per line and in search order, the keys of the subtrees at depth D.  Then,
    on stderr, `ENUM n=N part=R/M d=D nodes=.. gwCalls=.. gwDead=.. gwStates=.. subs=.. targets=T1,T2,..`
    (the targets with N < L, in the order of `targets`).

    `check42 sub N R P D K1 K2 ...`: for each key K, prints `= K` and then the words of that subtree;
    on stderr, `SUB key=K nodes=.. words=.. gwCalls=.. gwDead=.. gwStates=.. ok=T1:B1,T2:B2,..`,
    where T1, T2, .. are the targets with N < L (in the order of `targets`) and Bi is `true` when
    every word of the subtree passes the separation test of Ti.  It fails (exit 1) on a key that part R does not reach at
    depth D.

    The output of `check42 N R P` is rebuilt from these: the words are the words of the subtrees in
    the order of `enum`; the counters are the sums (enum plus all subtrees); the RESULT of a target is
    the conjunction of its value over all subtrees. -/
def rcOf (p : Nat) : RunCfg × String :=
  match p with
  | 1 => (rcPlane, "rcPlane")
  | 2 => (rcAotp, "rcAotp")
  | 3 => (rcPlaneAotp, "rcPlaneAotp")
  | _ => (rcMain, "rcMain")

/-- `rcPlane` and `rcPlaneAotp` assume Lemma 3, which is about prime knots: no result for the others -/
def applies (P : Nat) (t : Target) : Bool := t.isPrime || (P != 1 && P != 3)

def cfgRc (rc : RunCfg) (n r : Nat) : Cfg :=
  SP.cfgOf n (rc.split n) (rc.parts n) r (rc.lo n) (rc.hi n) rc.lim (rc.plane n) (rc.aotp n) (rc.face n)

def wordStr (w : List Nat) : String := String.mk (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63))

def parseWord (s : String) : Option (List Nat) :=
  s.toList.mapM fun c =>
    match c with
    | 'e' => some 0
    | 'w' => some 1
    | 'n' => some 2
    | 's' => some 3
    | 'u' => some 4
    | 'd' => some 5
    | _ => none

def main (args0 : List String) : IO UInt32 := do
  match args0 with
  | "--sep-range" :: rest =>
    match rest.map String.toNat! with
    | [N, lo, hi, totalTasks, P, nodes, gwCalls, gwDead, gwStates] =>
      let (_rc, nm) := rcOf P
      let stdin ← IO.getStdin
      let raw ← stdin.readToEnd
      let lines := raw.splitOn "\n" |>.filter (fun s => !s.isEmpty)
      let mut words : List (List Nat) := []
      for line in lines do
        match parseWord line with
        | none =>
          IO.eprintln s!"sep-range: invalid word {line}"
          return 1
        | some w =>
          if w.length != N then
            IO.eprintln s!"sep-range: word length {w.length} != {N}: {line}"
            return 1
          words := w :: words
          IO.println line
      words := words.reverse
      IO.eprintln s!"CFG {nm}"
      for (t, ok) in sepBatch (targets.filter (fun t => N < t.L && applies P t)) words do
        IO.eprintln s!"RESULT n={N} lo={lo} hi={hi} total={totalTasks} target={t.name} ok={ok}"
      IO.eprintln s!"N={N} range={lo}..{hi}/{totalTasks} nodes={nodes} words={words.length} gwCalls={gwCalls} gwDead={gwDead} gwStates={gwStates}"
      return 0
    | _ =>
      IO.eprintln "usage: check42 --sep-range N lo hi totalTasks P nodes gwCalls gwDead gwStates"
      return 2
  | "--sep-stdin" :: rest =>
    match rest.map String.toNat! with
    | [N, R, P, nodes, gwCalls, gwDead, gwStates] =>
      let (rc, nm) := rcOf P
      let stdin ← IO.getStdin
      let raw ← stdin.readToEnd
      let lines := raw.splitOn "\n" |>.filter (fun s => !s.isEmpty)
      let mut words : List (List Nat) := []
      for line in lines do
        match parseWord line with
        | none =>
          IO.eprintln s!"sep-stdin: invalid word {line}"
          return 1
        | some w =>
          if w.length != N then
            IO.eprintln s!"sep-stdin: word length {w.length} != {N}: {line}"
            return 1
          words := w :: words
          IO.println line
      words := words.reverse
      IO.eprintln s!"CFG {nm}"
      for (t, ok) in sepBatch (targets.filter (fun t => N < t.L && applies P t)) words do
        IO.eprintln s!"RESULT n={N} r={R} m={rc.parts N} target={t.name} ok={ok}"
      IO.eprintln s!"N={N} part={R}/{rc.parts N} nodes={nodes} words={words.length} gwCalls={gwCalls} gwDead={gwDead} gwStates={gwStates}"
      return 0
    | _ =>
      IO.eprintln "usage: check42 --sep-stdin N R P nodes gwCalls gwDead gwStates"
      return 2
  | "enum" :: rest =>
    match rest.map String.toNat! with
    | [N, R, P, D] =>
      let (rc, nm) := rcOf P
      let cfg := cfgRc rc N R
      if D < 2 || D + 2 > N || D < cfg.split || R ≥ cfg.M then
        IO.eprintln "enum: need 2 <= D <= N - 2, D >= split depth, R < parts"; return 2
      IO.eprintln s!"CFG {nm}"
      let e := enumPart cfg D
      for k in e.keys do IO.println (toString k)
      IO.eprintln s!"ENUM n={N} part={R}/{cfg.M} d={D} nodes={e.acc.nodes} gwCalls={e.acc.gwCalls} gwDead={e.acc.gwDead} gwStates={e.acc.gwStates} subs={e.keys.length} targets={",".intercalate ((targets.filter (fun t => N < t.L && applies P t)).map (·.name))}"
      return 0
    | _ => IO.eprintln "usage: check42 enum N R P D"; return 2
  | "sub" :: rest =>
    match rest.map String.toNat! with
    | N :: R :: P :: D :: keys =>
      let (rc, nm) := rcOf P
      let cfg := cfgRc rc N R
      if R ≥ cfg.M then IO.eprintln "sub: R >= parts"; return 2
      IO.eprintln s!"CFG {nm}"
      for k in keys do
        match subRun cfg D k with
        | none => IO.eprintln s!"sub: part {R} has no subtree with key {k} at depth {D}"; return 1
        | some acc =>
          IO.println s!"= {k}"
          for w in acc.out.reverse do IO.println (wordStr w)
          let oks := (targets.filter (fun t => N < t.L && applies P t)).map fun t => s!"{t.name}:{acc.out.all (sepW t)}"
          IO.eprintln s!"SUB key={k} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates} ok={",".intercalate oks}"
      return 0
    | _ => IO.eprintln "usage: check42 sub N R P D K..."; return 2
  | _ => pure ()
  let args := args0.map String.toNat!
  let P := args.getD 2 0
  let (args, rc, nm) := match args with
    | [N, R, 1] => ([N, R], rcPlane, "rcPlane")
    | [N, R, 2] => ([N, R], rcAotp, "rcAotp")
    | [N, R, 3] => ([N, R], rcPlaneAotp, "rcPlaneAotp")
    | a => (a, rcMain, "rcMain")
  match args with
  | [N, R] =>
    IO.eprintln s!"CFG {nm}"
    let acc := runPart rc N R
    for w in acc.out.reverse do
      IO.println (String.mk (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63)))
    for t in targets do
      if N < t.L && applies P t then
        let ok := acc.out.all (sepW t)          -- = checkPart2 t rc N R
        IO.eprintln s!"RESULT n={N} r={R} m={rc.parts N} target={t.name} ok={ok}"
    IO.eprintln s!"N={N} part={R}/{rc.parts N} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates}"
    return 0
  | _ => IO.eprintln "usage: check42 N R [1|2|3]"; return 2

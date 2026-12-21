import L42.Targets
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

def cfgRc (rc : RunCfg) (n r : Nat) : Cfg :=
  SP.cfgOf n (rc.split n) (rc.parts n) r (rc.lo n) (rc.hi n) rc.lim (rc.plane n) (rc.aotp n) (rc.face n)

def wordStr (w : List Nat) : String := String.ofList (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63))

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

def lqEq (a b : L42.Col.LQ) : Bool :=
  a.p == b.p && a.k == b.k && a.T == b.T

def firstDiagram (w : List Nat) : Option (List L42.Col.Crossing) :=
  L42.Col.colDirs.findSome? fun D => L42.Col.diagram D w

/-- Evaluate `sepW` for a target using a shared pre-extracted diagram `csOpt` and per-word
    `countCert` cache; falls back to `sepW t w` if the first diagram does not separate,
    guaranteeing exact Boolean equivalence with `sepW t w`. -/
def sepWordCached (t : Target) (w : List Nat) (csOpt : Option (List L42.Col.Crossing))
    (cache : Array (L42.Col.LQ × Option Nat)) : Bool × Array (L42.Col.LQ × Option Nat) :=
  match csOpt with
  | none => (sepW t w, cache)
  | some cs =>
    let rec go : List (L42.Col.LQ × List Nat) → Array (L42.Col.LQ × Option Nat) → Bool × Array (L42.Col.LQ × Option Nat)
      | [], c => (sepW t w, c)
      | (q, allowed) :: rest, c =>
        if q.p == 0 then go rest c
        else
          let (res, c') :=
            match c.find? (fun p => lqEq p.1 q) with
            | some (_, v) => (v, c)
            | none =>
              let v := if cs.isEmpty then some (q.p ^ q.k) else L42.Col.countCert q cs
              (v, c.push (q, v))
          match res with
          | some cnt => if !allowed.contains cnt then (true, c') else go rest c'
          | none => go rest c'
    go t.qs cache

/-- Evaluate `words.all (sepW t)` for all active targets (`N < t.L`) in a single pass over `words`,
    hoisting `diagram D w` and sharing per-word `countCert` evaluations across targets. -/
def sepBatch (active : Array Target) (words : List (List Nat)) : Array Bool := Id.run do
  let mut oks : Array Bool := Array.replicate active.size true
  for w in words do
    let mut needAny := false
    for i in [0:active.size] do
      if oks.getD i false then
        needAny := true
    if !needAny then
      break
    let csOpt := firstDiagram w
    let mut cache : Array (L42.Col.LQ × Option Nat) := #[]
    for i in [0:active.size] do
      if oks.getD i false then
        if let some t := active[i]? then
          let (ok, cache') := sepWordCached t w csOpt cache
          cache := cache'
          if !ok then
            oks := oks.set! i false
  return oks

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
      let active := (targets.filter (fun t => N < t.L)).toArray
      let oks := sepBatch active words
      for i in [0:active.size] do
        if let some t := active[i]? then
          let ok := oks.getD i false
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
      let active := (targets.filter (fun t => N < t.L)).toArray
      let oks := sepBatch active words
      for i in [0:active.size] do
        if let some t := active[i]? then
          let ok := oks.getD i false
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
      IO.eprintln s!"ENUM n={N} part={R}/{cfg.M} d={D} nodes={e.acc.nodes} gwCalls={e.acc.gwCalls} gwDead={e.acc.gwDead} gwStates={e.acc.gwStates} subs={e.keys.length} targets={",".intercalate ((targets.filter (fun t => N < t.L)).map (·.name))}"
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
          let oks := (targets.filter (fun t => N < t.L)).map fun t => s!"{t.name}:{acc.out.all (sepW t)}"
          IO.eprintln s!"SUB key={k} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates} ok={",".intercalate oks}"
      return 0
    | _ => IO.eprintln "usage: check42 sub N R P D K..."; return 2
  | _ => pure ()
  let args := args0.map String.toNat!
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
      IO.println (String.ofList (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63)))
    for t in targets do
      if N < t.L then
        let ok := acc.out.all (sepW t)          -- = checkPart2 t rc N R
        IO.eprintln s!"RESULT n={N} r={R} m={rc.parts N} target={t.name} ok={ok}"
    IO.eprintln s!"N={N} part={R}/{rc.parts N} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates}"
    return 0
  | _ => IO.eprintln "usage: check42 N R [1|2|3]"; return 2

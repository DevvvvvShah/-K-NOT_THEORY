import U2rs.Proofs.Refine.WsGen

/-! The number of witness rows of `-hkw` never changes in the search. -/

open Aeneas Aeneas.Std Result
open u2rs

namespace U2rs.Ws

/-- `ws` keeps its length -/
def Len (s s' : Srch) : Prop := s'.ws.val.length = s.ws.val.length

theorem step_body_len {s x : Srch} {side d t r : Std.I32} (h : search.Search.step_body s side d t r = ok x) :
    Len s x := (mutual_k (cl_H s)).1 s side d t r (H.refl s) x h

theorem dfs_len {s x : Srch} (h : search.Search.dfs s = ok x) : Len s x := (mutual_k (cl_H s)).2.1 s (H.refl s) x h

theorem push_len {s : Srch} {side d t nx : Std.I32} {au : Std.Usize} {p : search.StepSave × Srch}
    (h : search.Search.step_push s side d t nx au = ok p) : Len s p.2 :=
  (step_push_k (cl_H s) s side d t nx au (H.refl s) p h).2

end U2rs.Ws

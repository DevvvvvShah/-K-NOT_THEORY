import Lake
open Lake DSL

/-! The bridge between the code proof (`../lean`, U2rs) and the maths (`../../lean44`, `L42.MathPath`):
one environment that holds both. The `lean44` sources are compiled here with the toolchain of U2rs
(Lean and Mathlib v4.36.0; `lean44` itself pins v4.25.2); nothing in them is edited. -/

package u2rsBridge where
  packagesDir := "../lean/.lake/packages"

require u2rs from "../lean"

/- A few `lean44` / `lean` modules whose proofs do not go through on v4.36.0. `port/` holds copies with those proof
steps repaired; every statement and definition is unchanged (checked with `diff`). -/
lean_lib PortLen where
  leanOptions := #[⟨`backward.do.legacy, true⟩]
  srcDir := "port/lean"
  globs := #[.one `Len52.NF.Sum, .one `Len52.SP.Walk, .one `Len52.NF.Words, .one `Len52.SP.Update, .one `Len52.SP.Leaf, .one `Len52.SP.Main]

lean_lib PortLean where
  leanOptions := #[⟨`backward.isDefEq.respectTransparency, false⟩, ⟨`backward.do.legacy, true⟩, ⟨`autoImplicit, false⟩]
  srcDir := "port/lean44"
  globs := #[.one `Lean42.SortedPos, .one `Lean42.Gauss, .one `Lean42.PolyGauss, .one `Lean42.ColSem, .one `Lean42.LemmaH, .one `Lean42.Surgery, .one `Lean42.FoxBridge, .one `Lean42.FanGen, .one `Lean42.Reverse, .one `Lean42.Open, .one `Lean42.FanState, .one `Lean42.FanA0, .one `Lean42.FanMergeFan, .one `Lean42.Match, .one `Lean42.Chain, .one `L42.MathPath.Colour, .one `Lean42.CertLink, .one `L42.MathPath.ColourBridge, .one `L42.MathPath.ColourCode]

lean_lib PortExtra where
  srcDir := "port/extra"
  roots := #[`PortDiag]

lean_lib Len52X where
  leanOptions := #[⟨`backward.do.legacy, true⟩]
  srcDir := "../../lean"
  globs := #[.one `Len52.SP.Code, .one `Len52, .one `Len52.Cert, .one `Len52.Coloring, .one `Len52.Diagram, .one `Len52.Figure, .one `Len52.Main, .one `Len52.NF.Basic, .one `Len52.NF.Canon, .one `Len52.NF.Moves, .one `Len52.NF.Potential, .one `Len52.NormalForm, .one `Len52.PD, .one `Len52.SP.Basic, .one `Len52.SP.Obl, .one `Len52.SP.Prefix, .one `Len52.Search, .one `Len52.SearchProof, .one `Len52.Spec, .one `Len52.Statement]

lean_lib Lean42X where
  leanOptions := #[⟨`backward.do.legacy, true⟩, ⟨`autoImplicit, false⟩]
  srcDir := "../../lean44"
  globs := #[.one `Lean42.Arc, .one `Lean42.Arc2, .one `Lean42.Arm, .one `Lean42.ArmCode, .one `Lean42.BadDir, .one `Lean42.Bisect, .one `Lean42.Certs, .one `Lean42.Certs0, .one `Lean42.Certs1, .one `Lean42.Certs2, .one `Lean42.Certs3, .one `Lean42.Certs4, .one `Lean42.Certs5, .one `Lean42.Certs6, .one `Lean42.Certs7, .one `Lean42.CertsCore, .one `Lean42.ChainCol, .one `Lean42.Chart, .one `Lean42.ClassTransfer, .one `Lean42.ColLower, .one `Lean42.Delta, .one `Lean42.Diagram, .one `Lean42.DiagramLoops, .one `Lean42.DiagramSpec, .one `Lean42.Dir, .one `Lean42.FXGeom, .one `Lean42.FXTools, .one `Lean42.FanA1, .one `Lean42.FanBd, .one `Lean42.FanCase, .one `Lean42.FanChoice, .one `Lean42.FanCtx, .one `Lean42.FanDelta, .one `Lean42.FanFirst, .one `Lean42.FanGeo, .one `Lean42.FanLast, .one `Lean42.FanLists, .one `Lean42.FanLoc, .one `Lean42.FanMerge, .one `Lean42.FanPath, .one `Lean42.FanRay, .one `Lean42.FanRec, .one `Lean42.FanRot, .one `Lean42.FanStep, .one `Lean42.FanTrans, .one `Lean42.FanTri, .one `Lean42.FanV, .one `Lean42.FanWalk, .one `Lean42.FanX, .one `Lean42.Flip, .one `Lean42.Frame, .one `Lean42.GenDef, .one `Lean42.Geom, .one `Lean42.Hairpin, .one `Lean42.Knot, .one `Lean42.Lat, .one `Lean42.ListBridge, .one `Lean42.Local, .one `Lean42.Main6, .one `Lean42.Meet, .one `Lean42.Moves, .one `Lean42.Ops, .one `Lean42.Order, .one `Lean42.Order2, .one `Lean42.PairBridge, .one `Lean42.Passive, .one `Lean42.Polygon, .one `Lean42.Prelude, .one `Lean42.Prof, .one `Lean42.R2Pairs, .one `Lean42.R3Wrap, .one `Lean42.RegBridge, .one `Lean42.Rm, .one `Lean42.Side, .one `Lean42.SideCount, .one `Lean42.SimpleRev, .one `Lean42.Square, .one `Lean42.Step, .one `Lean42.StepA0, .one `Lean42.StepA1r, .one `Lean42.StepA1s, .one `Lean42.StepBisect, .one `Lean42.StepCFirst, .one `Lean42.StepCLast, .one `Lean42.StepFBB, .one `Lean42.StepFBR, .one `Lean42.StepFRR, .one `Lean42.StepFX, .one `Lean42.StepFX2, .one `Lean42.Strand, .one `Lean42.StrandTwo, .one `Lean42.SymClass, .one `Lean42.TopHypProof, .one `Lean42.TripleDir, .one `Lean42.TripleIII, .one `Lean42.TripleRes, .one `Lean42.TwoCross, .one `Lean42.Words, .one `Lean42.Xing]

lean_lib MathPathX where
  leanOptions := #[⟨`backward.do.legacy, true⟩, ⟨`autoImplicit, false⟩]
  srcDir := "../../lean44"
  globs := #[.one `L42.LemmaM.Assembly, .one `L42.LemmaM.Defs, .one `L42.LemmaM.Geodesic, .one `L42.LemmaM.Main, .one `L42.LemmaM.Reduce, .one `L42.LemmaM.Rules, .one `L42.LemmaM.Runs, .one `L42.LemmaM.Sweep, .one `L42.LemmaM.Tauz, .one `L42.LemmaM.TiltEquiv, .one `L42.LemmaM.TiltSimple, .one `L42.MathPath.Capstone, .one `L42.MathPath.ColourDefs, .one `L42.MathPath.ColourMain, .one `L42.MathPath.Crank, .one `L42.MathPath.CrankDefs, .one `L42.MathPath.Cuts, .one `L42.MathPath.Defs, .one `L42.MathPath.Face2, .one `L42.MathPath.Joint, .one `L42.MathPath.Main, .one `L42.MathPath.NormalFormMain, .one `L42.MathPath.Prime, .one `L42.MathPath.Pruned, .one `L42.MathPath.RcFast, .one `L42.MathPath.StepTests, .one `L42.MathPath.Travel, .one `L42.MathPath.Walk]

@[default_target]
lean_lib Bridge where
  globs := #[.andSubmodules `Bridge]

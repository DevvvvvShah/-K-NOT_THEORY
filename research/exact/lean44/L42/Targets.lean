/-
  L42.Targets — the targets of the second paper and the run configuration of the search.

  Each target is a knot K, the bound L to be proved (every polygon of type K has at least L edges) and
  quandles with the colouring counts of K.  The quandle (Z/p)^k, T is written ⟨p, k, rows of T⟩; for
  k = 1 it is the Alexander quandle Z/p with x |> y = t x + (1-t) y.  Each list of counts is
  {c_K(T), c_K(T^-1)} (the two coincide for every quandle here), computed from a diagram of K
  (research/exact/lean42/L42/Col/Test.lean computes them with these definitions; the Python program
  tools/quandle_counts.py gives the same values).  The quandles of a target separate K, taken together
  (some quandle of the list, not necessarily each one), from every knot type with fewer than L edges: those types are the unknot, 3_1 (24 edges), 4_1 (30), 5_1 (34), 5_2 (36), 6_1, 6_2,
  6_3, 3_1#3_1, 3_1#-3_1 (40), 8_19 (42).  8_20 has the colouring counts of 3_1 for every quandle over a
  prime field with k = 1; it is separated from 3_1 by the module (Z/3)^3 with T the Jordan block of eigenvalue 2
  (243 = 3^5 colourings for 3_1, 729 = 3^6 for 8_20).
-/
import L42.Final

namespace L42
open L42.Col

def targets : List Target := [
  -- L <= 44 (proved / Paper 2; note 7_2, 7_5, 7_6 upgraded to their true SC length L = 46 below)
  ⟨"3_1", 24, [(⟨3, 1, [[2]]⟩, [9]), (⟨7, 1, [[3]]⟩, [49]), (⟨7, 1, [[5]]⟩, [49])], true⟩,
  ⟨"4_1", 30, [(⟨5, 1, [[4]]⟩, [25]), (⟨11, 1, [[5]]⟩, [121]), (⟨11, 1, [[9]]⟩, [121])], true⟩,
  ⟨"5_1", 34, [(⟨11, 1, [[2]]⟩, [121]), (⟨11, 1, [[6]]⟩, [121]), (⟨11, 1, [[7]]⟩, [121])], true⟩,
  ⟨"5_2", 36, [(⟨7, 1, [[6]]⟩, [49]), (⟨11, 1, [[3]]⟩, [121]), (⟨11, 1, [[4]]⟩, [121])], true⟩,
  ⟨"6_1", 40, [(⟨5, 1, [[2]]⟩, [25]), (⟨5, 1, [[3]]⟩, [25]), (⟨7, 1, [[2]]⟩, [49])], true⟩,
  ⟨"6_2", 40, [(⟨11, 1, [[10]]⟩, [121]), (⟨19, 1, [[3]]⟩, [361]), (⟨19, 1, [[13]]⟩, [361])], true⟩,
  ⟨"6_3", 40, [(⟨7, 1, [[2]]⟩, [49]), (⟨7, 1, [[4]]⟩, [49]), (⟨13, 1, [[12]]⟩, [169])], true⟩,
  ⟨"3_1#3_1", 40, [(⟨3, 1, [[2]]⟩, [27]), (⟨7, 1, [[3]]⟩, [343]), (⟨7, 1, [[5]]⟩, [343])], false⟩,
  ⟨"3_1#-3_1", 40, [(⟨3, 1, [[2]]⟩, [27]), (⟨7, 1, [[3]]⟩, [343]), (⟨7, 1, [[5]]⟩, [343])], false⟩,
  ⟨"8_19", 42, [(⟨13, 1, [[6]]⟩, [169]), (⟨13, 1, [[11]]⟩, [169])], true⟩,
  ⟨"7_1", 44, [(⟨29, 1, [[4]]⟩, [841]), (⟨29, 1, [[5]]⟩, [841]), (⟨29, 1, [[6]]⟩, [841])], true⟩,
  ⟨"7_3", 44, [(⟨17, 1, [[10]]⟩, [289]), (⟨17, 1, [[12]]⟩, [289]), (⟨19, 1, [[9]]⟩, [361])], true⟩,
  ⟨"7_4", 44, [(⟨17, 1, [[8]]⟩, [289]), (⟨17, 1, [[15]]⟩, [289]), (⟨23, 1, [[5]]⟩, [529])], true⟩,
  ⟨"7_7", 44, [(⟨13, 1, [[3]]⟩, [169]), (⟨13, 1, [[9]]⟩, [169]), (⟨19, 1, [[14]]⟩, [361])], true⟩,
  ⟨"8_20", 44, [(⟨3, 1, [[2]]⟩, [9]), (⟨3, 3, [[2, 1, 0], [0, 2, 1], [0, 0, 2]]⟩, [729])], true⟩,

  -- L = 46 (search N = 44; keep P = 0 or P = 2 for composite 3_1#4_1)
  ⟨"7_2", 46, [(⟨23, 1, [[7]]⟩, [529]), (⟨31, 1, [[4]]⟩, [961])], true⟩,
  ⟨"7_5", 46, [(⟨17, 1, [[16]]⟩, [289]), (⟨23, 1, [[4]]⟩, [529])], true⟩,
  ⟨"7_6", 46, [(⟨19, 1, [[18]]⟩, [361]), (⟨31, 1, [[22]]⟩, [961])], true⟩,
  ⟨"8_21", 46, [(⟨5, 1, [[4]]⟩, [25]), (⟨7, 1, [[3]]⟩, [49])], true⟩,
  ⟨"3_1#4_1", 46, [(⟨5, 1, [[4]]⟩, [25]), (⟨7, 1, [[3]]⟩, [49])], false⟩,

  -- L = 48 (search N = 46)
  ⟨"8_3", 48, [(⟨43, 1, [[25]]⟩, [1849]), (⟨47, 1, [[6]]⟩, [2209])], true⟩,
  ⟨"8_7", 48, [(⟨23, 1, [[22]]⟩, [529]), (⟨59, 1, [[19]]⟩, [3481])], true⟩,
  ⟨"9_42", 48, [(⟨17, 1, [[5]]⟩, [289]), (⟨23, 1, [[13]]⟩, [529])], true⟩,

  -- L = 50 (search N = 48; defensively separated from all 18 non-alt 9/10-crossing candidates)
  ⟨"8_1", 50, [(⟨43, 1, [[5]]⟩, [1849]), (⟨29, 1, [[14]]⟩, [841])], true⟩,
  ⟨"8_2", 50, [(⟨71, 1, [[16]]⟩, [5041]), (⟨73, 1, [[5]]⟩, [5329])], true⟩,
  ⟨"8_4", 50, [(⟨59, 1, [[3]]⟩, [3481]), (⟨67, 1, [[52]]⟩, [4489])], true⟩,
  ⟨"8_5", 50, [(⟨7, 1, [[3]]⟩, [49]), (⟨7, 1, [[6]]⟩, [49])], true⟩,
  ⟨"8_6", 50, [(⟨37, 1, [[12]]⟩, [1369]), (⟨47, 1, [[3]]⟩, [2209])], true⟩,
  ⟨"8_8", 50, [(⟨29, 1, [[18]]⟩, [841]), (⟨37, 1, [[7]]⟩, [1369])], true⟩,
  ⟨"8_9", 50, [(⟨5, 1, [[4]]⟩, [25]), (⟨11, 1, [[3]]⟩, [121])], true⟩,
  ⟨"8_10", 50, [(⟨3, 1, [[2]]⟩, [9]), (⟨7, 3, [[3, 1, 0], [0, 3, 1], [0, 0, 3]]⟩, [117649])], true⟩,
  ⟨"8_11", 50, [(⟨7, 1, [[3]]⟩, [49]), (⟨5, 1, [[2]]⟩, [25])], true⟩,
  ⟨"8_13", 50, [(⟨29, 1, [[28]]⟩, [841]), (⟨53, 1, [[3]]⟩, [2809])], true⟩,
  ⟨"8_14", 50, [(⟨31, 1, [[30]]⟩, [961]), (⟨71, 1, [[25]]⟩, [5041])], true⟩,
  ⟨"8_16", 50, [(⟨43, 1, [[5]]⟩, [1849]), (⟨59, 1, [[33]]⟩, [3481])], true⟩,
  ⟨"9_47", 50, [(⟨37, 1, [[22]]⟩, [1369]), (⟨43, 1, [[20]]⟩, [1849])], true⟩,
  ⟨"3_1#5_1", 50, [(⟨3, 1, [[2]]⟩, [9]), (⟨11, 1, [[7]]⟩, [121])], false⟩,
  ⟨"3_1#-5_1", 50, [(⟨3, 1, [[2]]⟩, [9]), (⟨11, 1, [[7]]⟩, [121])], false⟩,
  ⟨"3_1#-5_2", 50, [(⟨3, 1, [[2]]⟩, [9]), (⟨11, 1, [[3]]⟩, [121])], false⟩,

  -- L = 52 (search N = 50; 3_1#5_2 = 5_2^+ # 3_1^+ omitted at 52 because linear quandles
  -- cannot separate it from its L = 50 chiral twin 3_1#-5_2)
  ⟨"8_12", 52, [(⟨19, 1, [[7]]⟩, [361]), (⟨79, 1, [[9]]⟩, [6241])], true⟩,
  ⟨"8_15", 52, [(⟨3, 1, [[2]]⟩, [9]), (⟨11, 1, [[10]]⟩, [121])], true⟩,
  ⟨"8_17", 52, [(⟨37, 1, [[36]]⟩, [1369]), (⟨47, 1, [[4]]⟩, [2209])], true⟩,
  ⟨"8_18", 52, [(⟨3, 1, [[2]]⟩, [27]), (⟨5, 1, [[4]]⟩, [25])], true⟩,
  ⟨"4_1#4_1", 52, [(⟨11, 1, [[5]]⟩, [1331]), (⟨19, 1, [[6]]⟩, [6859])], false⟩

  /- Optional non-alternating 9/10-crossing candidates (verified via tools/verify_targets_52.py):
     uncomment with exact minimal SC length L once confirmed against Scharein (2009) / Rechnitzer SC seeds.
     (Note: 10_132 == 5_1 and 10_136 == 8_21 have identical cyclic Alexander modules over Z.)
  , ⟨"9_43",   <L>, [(⟨43, 1, [[21]]⟩, [1849]), (⟨67, 1, [[43]]⟩, [4489])]⟩
  , ⟨"9_44",   <L>, [(⟨29, 1, [[8]]⟩, [841]), (⟨37, 1, [[13]]⟩, [1369])]⟩
  , ⟨"9_45",   <L>, [(⟨47, 1, [[25]]⟩, [2209]), (⟨71, 1, [[5]]⟩, [5041])]⟩
  , ⟨"9_46",   <L>, [(⟨3, 1, [[2]]⟩, [27]), (⟨5, 1, [[2]]⟩, [25])]⟩
  , ⟨"9_48",   <L>, [(⟨43, 1, [[4]]⟩, [1849])]⟩
  , ⟨"9_49",   <L>, [(⟨43, 1, [[3]]⟩, [1849]), (⟨67, 1, [[16]]⟩, [4489])]⟩
  , ⟨"10_124", <L>, [(⟨61, 1, [[15]]⟩, [3721])]⟩
  , ⟨"10_125", <L>, [(⟨47, 1, [[17]]⟩, [2209]), (⟨67, 1, [[13]]⟩, [4489])]⟩
  , ⟨"10_128", <L>, [(⟨61, 1, [[43]]⟩, [3721]), (⟨67, 1, [[39]]⟩, [4489])]⟩
  , ⟨"10_139", <L>, [(⟨79, 1, [[13]]⟩, [6241]), (⟨89, 1, [[40]]⟩, [7921])]⟩
  , ⟨"10_140", <L>, [(⟨3, 1, [[2]]⟩, [9]), (⟨2, 2, [[0, 1], [1, 1]]⟩, [64]), (⟨3, 3, [[2, 1, 0], [0, 2, 1], [0, 0, 2]]⟩, [729])]⟩
  , ⟨"10_145", <L>, [(⟨41, 1, [[11]]⟩, [1681]), (⟨67, 1, [[23]]⟩, [4489])]⟩
  , ⟨"10_152", <L>, [(⟨79, 1, [[6]]⟩, [6241]), (⟨89, 1, [[16]]⟩, [7921])]⟩
  , ⟨"10_153", <L>, [(⟨37, 1, [[17]]⟩, [1369]), (⟨43, 1, [[30]]⟩, [1849])]⟩
  , ⟨"10_155", <L>, [(⟨5, 1, [[4]]⟩, [125]), (⟨7, 1, [[2]]⟩, [49])]⟩
  , ⟨"10_161", <L>, [(⟨47, 1, [[14]]⟩, [2209]), (⟨61, 1, [[5]]⟩, [3721])]⟩
  -/,

  -- L = 54 (search N = 52): Scharein et al. 2009, table A1.  Not included: 10_130, 10_133, 10_136, 10_141, 10_143,
  -- 10_147, which no linear quandle tells from 7_5, 7_6, 8_21, 8_5, 8_10, 8_11 (those have polygons of <= 52 edges).
  ⟨"9_1", 54, [(⟨37, 1, [[4]]⟩, [1369])], true⟩,
  ⟨"9_3", 54, [(⟨43, 1, [[12]]⟩, [1849])], true⟩,
  ⟨"9_4", 54, [(⟨41, 1, [[13]]⟩, [1681])], true⟩,
  ⟨"9_5", 54, [(⟨59, 1, [[25]]⟩, [3481])], true⟩,
  ⟨"9_14", 54, [(⟨23, 1, [[11]]⟩, [529])], true⟩,
  ⟨"9_19", 54, [(⟨13, 1, [[5]]⟩, [169])], true⟩,
  ⟨"9_26", 54, [(⟨37, 1, [[9]]⟩, [1369])], true⟩,
  ⟨"9_31", 54, [(⟨53, 1, [[15]]⟩, [2809])], true⟩,
  ⟨"9_40", 54, [(⟨11, 1, [[5]]⟩, [1331]), (⟨3, 1, [[2]]⟩, [9])], true⟩,
  ⟨"9_41", 54, [(⟨7, 1, [[6]]⟩, [343])], true⟩,
  ⟨"10_125", 54, [(⟨47, 1, [[17]]⟩, [2209])], true⟩,
  ⟨"10_126", 54, [(⟨23, 1, [[11]]⟩, [529])], true⟩,
  ⟨"10_128", 54, [(⟨61, 1, [[43]]⟩, [3721])], true⟩,
  ⟨"10_140", 54, [(⟨7, 1, [[3]]⟩, [49]), (⟨2, 2, [[0, 1], [1, 1]]⟩, [64]), (⟨3, 3, [[2, 1, 0], [0, 2, 1], [0, 0, 2]]⟩, [729])], true⟩,
  ⟨"10_142", 54, [(⟨59, 1, [[47]]⟩, [3481])], true⟩,
  ⟨"10_152", 54, [(⟨79, 1, [[6]]⟩, [6241])], true⟩,
  ⟨"10_153", 54, [(⟨37, 1, [[17]]⟩, [1369])], true⟩,
  ⟨"10_155", 54, [(⟨23, 1, [[9]]⟩, [529]), (⟨5, 1, [[4]]⟩, [125])], true⟩,
  ⟨"10_157", 54, [(⟨7, 1, [[6]]⟩, [343])], true⟩
]

/-- the run configuration: number of parts, split depth and GW3 window for each length -/
def rcMain : RunCfg where
  split n := if n ≤ 34 then 8 else if n = 36 then 9 else if n = 38 then 10 else if n = 40 then 11 else 12
  parts n := if n ≤ 28 then 1 else if n = 30 then 4 else if n = 32 then 16 else if n = 34 then 64
    else if n = 36 then 256 else if n = 38 then 1024 else if n = 40 then 4096 else 16384
  lo _ := 8
  hi n := n / 2 + 2
  lim := 100000

theorem rcMain_pos (n : Nat) : 0 < rcMain.parts n := by
  simp only [rcMain]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

/-- the same configuration with the DMON9 plane test at every length (bounds from it assume Lemma 3,
    `PlaneHyp T`, through `no_short3`) -/
def rcPlane : RunCfg := { rcMain with plane := fun _ => true }

theorem rcPlane_pos (n : Nat) : 0 < rcPlane.parts n := rcMain_pos n

/-- the per-plane travel test (`aotp`) at every length, no plane test: no hypothesis on the knot class -/
def rcAotp : RunCfg := { rcMain with aotp := fun _ => true }

/-- the per-plane travel test at every length, with the plane test (Lemma 3 as `PlaneHyp T`) -/
def rcPlaneAotp : RunCfg := { rcMain with plane := fun _ => true, aotp := fun _ => true }

theorem rcAotp_pos (n : Nat) : 0 < rcAotp.parts n := rcMain_pos n

theorem rcPlaneAotp_pos (n : Nat) : 0 < rcPlaneAotp.parts n := rcMain_pos n

theorem rcAotp_noplane (n : Nat) : rcAotp.plane n = false := rfl

theorem rcMain_noplane (n : Nat) : rcMain.plane n = false := rfl

end L42

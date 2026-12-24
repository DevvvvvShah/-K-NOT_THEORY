/-
  L42.TargetsTest — the counts in `targets` are the counts of the knots.

  For every target K the representative polygon of K below (the minimal-diagram seed polygons of
  research/data/seeds.json for 3_1 ... 7_7 and 8_20, the 40-edge polygons research/exact/out/witness40.txt
  for 3_1#3_1 and 3_1#-3_1, and the 42-edge polygon research/exact/out/witness42_8_19.txt for 8_19) is
  The other targets (L >= 46) use the seed polygons of the same file for the prime knots (the file is in
  original K-NOT_THEORY repository of srinjoysom11), and for 3_1#4_1, 3_1#5_1, 3_1#-5_1, 3_1#-5_2 and 4_1#4_1 two
  seed polygons joined by two unit edges ("-" mirrors the second; the counts do not check chirality).
  Each polygon is
  projected along each of the six directions of the test; for every quandle of the target the number of
  colourings, computed by `countCert` (hence exact, by `countCert_sound`), is one of the listed counts.
  The build fails if one of these checks fails.  That the representative has the stated knot type is a
  separate fact (research/data/seeds.json records its source; the witnesses were identified in the 5_2
  project); it is what the hypothesis `TopHypQ` relies on, together with Joyce's theorem.
-/
import L42.Targets

namespace L42
open L42.Col

def letterWord (s : String) : List Nat := s.toList.map fun c => "ewnsud".toList.idxOf c

def reps : List (String × String) := [
  ("3_1", "nnwwwwsussdseennnunndnwwwwsssseeeueede"),
  ("4_1", "nnnneeeesussdssussdseeeennnnnnwwwwwwsussdseeeennwuwwdwww"),
  ("5_1", "nnnunndnwwwwsssssussdseennnneueedennwwwwwuwwdwsssseeeueede"),
  ("5_2", "eeeesssssswwwuwwdwwwnneueedeeennwuwwdwsssussdseennnunndnnn"),
  ("6_1", "sussdseennnnnunndnwwwwsssussdssswwwwnnnnnneeeueedeeeeesssswuwwdwwuwwdwnneeee"),
  ("6_2", "wwnnnunndnnnwwsussdseeeueedesswwwuwwdwwwnnnneeeueedesssussds"),
  ("6_3", "nunndneesssussdssseeeennnunndnnnnnwwwwwwwwsssseeeueedesssseueedennwwwuwwdwww"),
  ("3_1#3_1", "uessddnndwwwuwsseennnwdwsseuueeeeddwwunu"),
  ("3_1#-3_1", "nneesssuuwnndddeeeuuesswdwnnneesswuwwwwd"),
  ("8_19", "dddwwwuueeseenddnnwwussseeennwwdwwussuueen"),
  ("7_1", "wwwwwwwwsssssussdseennnneesussdseeeueedennnnnnwwwwwwwwwuwwdwsssseeeueedeeesussdseennnnnnnunndn"),
  ("7_2", "eeeeeeeesssssssussdswwnnnnnnwwwwsussdseeeueedeeennnnnnwuwwdwwwwwwwwwsssseueedeeesussdswwwwnnnnnnnunndn"),
  ("7_3", "eesssssussdseeeennnunndnwwwuwwdwwwsssseueedeeeeueedennwwwwnunndnnnwwwwwwwwsssssssssseeeennnnnunndn"),
  ("7_4", "nnnunndnwwsssussdssswwnunndnnneueedeeesswuwwdwwuwwdwsseeeueede"),
  ("7_5", "sssswwnunndnnnwwsussdssswwnunndnnnnneeeeeeeesssssswuwwdwwuwwdwwwnneueedeeueede"),
  ("7_6", "wwsssussdswwwwnneueedeeueedeeesssswwwwwwwwnunndnnneueedeeesussdswwnnnunndn"),
  ("7_7", "sssssssseeeeeeeenunndnnnwuwwdwwwnunndneesssussdseeeueedesswwwwnunndnnnwuwwdwww"),
  ("8_20", "nnwwwuwwdwwuwwdwsssssseeeeeenunndnnnnnwwsussssdseeeennnunndnnnwwwwwwsssssseeeueeeede"),
  ("8_21", "eennnnnunndnnnwwwwsssssseueeeedennwwwuwwwwdwsssseeeeeueedeeennnnnnwwwuwwdwsssssussds"),
  ("8_3", "wuwwdwwwwuwwdwnneeeenunndnwwwwwwsssssssssseeeeeeeeeennnnnneueedennwwwwwuwwdwwwsussdssseeeenunndnnnnneeeesussdsss"),
  ("8_7", "nnnnwwwwwuwwdwwwsseueedeeesussdseennnnnunndnwwwwsssussdssswwwwwwnnnnnnnneeeesussdssseueedeeueede"),
  ("9_42", "wwwwsussssdseeeeeennnnwuwwdwwwwuwwdwsseeeeeesussssdswwwwnnnnnunndnnnwwwwsssssssseeeueedeeeeenunndnnnnn"),
  ("8_1", "sssswuwwdwwwwwwuwwdwsssseeeeeeeeeennnnnnnunndnwwsssswwnunndnwwwwsssussdssseenunndnwwwwnneueedeeeeueedeee"),
  ("8_2", "eeeeeeeesussdssssssswwnunndnnnwwwwsssussdseennnnwuwwdwwwnnnneueedeeeeeeeeesssssswuwwdwwuwwdwwwnunndnnnnn"),
  ("8_4", "nunndnnnwuwwdwwwsssussdssseenunndnnnnunndneesssseueedesswwwwwuwwdwwwsseueedeeeee"),
  ("8_5", "nnnnnunndneeeesssussdswwwuwwdwnnnneeeeeueedesssssussdswwwwnnnunndneeeueedesssswwwwwuwwdw"),
  ("8_6", "sswuwwdwwwsussdswwnnnnnunndnwwsssssseueedeeenunndnnneesussdssssssswwwwwwwwwwnnnnnnnneueedeeeeueedeee"),
  ("8_8", "nneeeeeueedesssswwnunndnnnnunndnwwsssswuwwdwwwsssssseeeennnunndnnneueedeeeeesssssswuwwdwwwwuwwdw"),
  ("8_9", "sssussdssseenunndnnnnnnnnnwwwwwwwwsssussdseennnneesussdssssseueedeeennwuwwdwwuwwdwwwwwnnnneeeueedeee"),
  ("8_10", "sssswwnunndnnunndneeeesssssussdssswwwwwwnnnnnunndneeeeeueedesssswwwuwwdwwuwwdwnneeeueede"),
  ("8_11", "wwsussdssssswwnunndnnnnnwuwwdwsseeeueedeeueedeeesssswwwwwuwwdwwwnnnunndnnneeeeeeeesssussdswwnnnn"),
  ("8_13", "sseeeueedeeenunndnwwsssussdswwwwnunndnnneesussdssussdseeeeeennnnnnwwwuwwdwwuwwdw"),
  ("8_14", "sussdswwnnnunndnwwwuwwdwwwsssssssssseeeennnnnnnunndnnneesussdssseueedeeesssswwwwwwwuwwdwnnnnnneeeueedeee"),
  ("8_16", "nnnunndneesssussdssussdswwwwwwnnnnnneeeueedeeueedesssswwwwwwwwnnnunndneeeueedesssswuwwdw"),
  ("9_47", "eeeeeesssssswwwuwwwwdwsseeeeeenunndnwwwuwwdwwwsssssseeeeeenunndnnunndnwwwwwwwwsssssssssseeeeeenunnnndnnnnunndn"),
  ("8_12", "wwsussdseeeesswuwwdwwwwwsseueedeeeeeeueedesssswwwwwwwwwwnnnnnunndnnneeeueedeeesssssssswwwwnunndnnunndnnn"),
  ("8_15", "eeeeeesswuwwdwwwwwsussdssswwnunndneeeueedesswwwuwwdwwwnnnnnnnneeeeeeeeeesussdssssssswwwwnunndnnunndn"),
  ("8_17", "eennnunndnnunndnwwwwsssssseueedeeennwuwwdwwuwwdwsssseeeeeueedeeennnnnnwwwwwwsussdssussds"),
  ("8_18", "wwwwsssussdseeeueedeeennnnwwwuwwdwsssussdseeeenunndnwwwuwwdwwwsssssseeeeeenunndnnunndnnn"),
  ("3_1#4_1", "nwwwwsussdseennnunndnwwwwsssseeeueedeessseeeendnnunndnnuneeeesssssswwwwwwndnnuneeeesswdwwuwwww"),
  ("3_1#5_1", "nwwwwsussdseennnunndnwwwwsssseeeueedeessseeeueedennnunndnwwwwsssssussdseennnneueedennwwwwwuwwdww"),
  ("3_1#-5_1", "nwwwwsussdseennnunndnwwwwsssseeeueedeessseeedeeuennndnnunwwwwsssssdssuseennnnedeeuennwwwwwdwwuww"),
  ("3_1#-5_2", "nwwwwsussdseennnunndnwwwwsssseeeueedeeseueedeeesswuwwdwnnnunndneesssussdssseeeennnnnnwwwuwwdwwww"),
  ("4_1#4_1", "nnnnnwwwwwwsussdseeeennwuwwdwwwnnnneeeesussdssussdseeeeessseeeendnnunndnnuneeeesssssswwwwwwndnnuneeeesswdwwuwwww"),
  ("9_1", "eenuussddeeddnndwwuunnwwsseuuseessddnneeddwwunnwwuuwss"),
  ("9_3", "eennddsssddennuussuunnuuwwdddeeeddswwwuueeeuuwwnnwwssd"),
  ("9_4", "uuenneessseenddnnwuwssswwnnwuueedddeeueesswwnuuwwdddww"),
  ("9_5", "eeeddnndwdssuunnnuusseuuwwdddddeeeuuwwssuunnneddwwuwss"),
  ("9_14", "nneeeeuusswdddnnddwssuunnnuusssseennwuwwddddeeeuuwwsww"),
  ("9_19", "nneeenndwwsseedesswwnnnuuussssddnnueuuwwdddddeeuusuwww"),
  ("9_26", "nneeseuuwwddddeeeesswuwnnennwwssssuunnneddddsesuuuwwww"),
  ("9_31", "nneeeuuuwsssddnnnnddssseuuuwwwnneeseuuwwddddddeeuuwsww"),
  ("9_40", "eeeeennwwwwusssseennnnnddssssuwuuunndddddeeuuusuwwwwdd"),
  ("9_41", "eeeuenndddwwusssuunnnndeeesswwuuwwddddeeunnnuussdwwwss"),
  ("10_125", "nnueesuuuswwdddeeeunnwwsssueeddwwddnnuuwuuesedssddnnww"),
  ("10_126", "nnneddeesssuunuuwwdddeeeuuswwnnwddwnneessddeeuuuwwssww"),
  ("10_128", "eeeunnnuussuwwddddeeeuuwwunueeddwwwdddsssuuennnnwdwsss"),
  ("10_140", "nnuueenndddsswuueseennwwwuussddddeeunuunnndwwdssesssww"),
  ("10_142", "uueenuuussddddeeeuuwwnwwnddssseeeunnuuwwwssedednnddwww"),
  ("10_152", "neeeuuuwwddsddnnenuussseddnnnuusuuwwdddeeenuuwwssswwdd"),
  ("10_153", "unneeessswwnndnnuuussdsseennnwwwuueesddddeseuuuwwdddww"),
  ("10_155", "nneeededsssuwwuuunwnddddeeuussswwnnenunnddssseeuuwwwwd"),
  ("10_157", "eeennnuuuswwsssddnnneeeesswwnunwnuussdddddeeuuuswwwwdd"),
  ("9_6", "ueeddddeeeuuwwssuunndnnddsssddnenuussuuwwwnneueeddwwwwus"),
  ("9_7", "uueeeuuwwsdddnnnddssseuunnnuusssuunnwdddeeddwwwddeesuuww"),
  ("9_9", "nneenddsssddnnueeuuwwwnuusesddsswuunnddddeednnuussusuwww"),
  ("9_10", "eeeeddwwnnnuuussddswsuunnddddeeuusseennwnwwwnneesuswwwss"),
  ("9_11", "uueseeunnwddddeeuuesswwnnnwwsssdeennneesswuuwwussddnndww"),
  ("9_12", "eeueeeddwwdnnuussswwunnneeseuuwwddddeedssuunnnuuwsswwwdd"),
  ("9_13", "uuenneeeusswwwnwddessseennnuunnddswsuuussddddeenuuwwddww"),
  ("9_16", "nnueeeeddwwswuuunendddddeeuuwnnuussdssddnnneuuwwwssessww"),
  ("9_17", "nnenuussdddddeeuuuunwwwnddesdesseuennwwsssuunndneesswwww"),
  ("9_20", "uueedeeuuwwndddddeeuuwnnuusssswdddennneuuwwwssssedennwww"),
  ("9_21", "uueenuussdddddeeuuuunwwwnddssseeesuunwndneesswwsddnnnwww"),
  ("9_22", "eeunuuussddddeeennwwwwussseennnndedssuuuuwwwssedennwwwdd"),
  ("9_24", "eeeesswwunneenndwwwsussuunendddddeeuuwunnddssssuuuwnwwdd"),
  ("9_27", "eeeunuwwddddeeeennwwwuuussssddnnnwnneessssdednnuuuwwwwss"),
  ("9_28", "uueedeesswwnwnnneeseuuwwdddddeeuunuuwsssdddnnneessuwwwww"),
  ("9_29", "nneeednnuusssuwwddddeesuuuwnnueedddssswwnnnnueeesswwwsww"),
  ("9_30", "eeunuussdddddeeuuwnnwwusssedeeeunnnwwssssddnnneuuuwwwwdd"),
  ("9_32", "nneeeunnddssddssuunuuuwwddddeeennwwussssuunnnndeessswwww"),
  ("9_33", "uuneeeeddwwdwwuuesseennnnnddsssswuuuunndddddeeunuwwwsssw"),
  ("9_34", "nneeedddssuunuuuwwddddeeeeuuwnndwwssssuunnneeeddwssuwwww"),
  ("9_35", "nnueesseennnwwwuussddddeenuuueseddwwuuswwwnneennddssssww"),
  ("9_36", "eennneesswuuwwdddeeesswuunueeddwwddnnuuuesssuwwdnnnwwdss"),
  ("9_37", "eeesseennwdwsssuuunndneesswwwwnnnuussedddddeeuuuunwwwwdd"),
  ("10_127", "eeesseeennwwsuuuwwddddeeeuunwwsswuwnunnddsssseuennnwwwdd"),
  ("10_134", "nneedseennnuuusswddddeneuuuwwwssseenndnwdwwssuuueeddswww"),
  ("10_137", "eeennenddsssuwwwnuneuesssdddnnueuuuwwdddddeeneuuwwwwwuss"),
  ("10_138", "eeeunnnddssueuuwwwdddseeeednnwwsssuwuunnddddeeuunuwwwwss"),
  ("10_146", "ueedeeuuwwwsddnnuuneeseuuwwddddednnuussssuunnnedddwwwwss"),
  ("10_148", "eeuueseennwwuswwwnddessseennnwuuussddddeenuuunnwwdwsswdd"),
  ("10_149", "nndeeesuuuwwdddddeeeuunuwwsdssuunnnndddsssdednnuussuuwww"),
  ("10_150", "uueeednnwwwddeeunuuussddddeeuuuwnwwsdssddnnunndeesusswww"),
  ("10_151", "nneeesuuuwwdddddeeuesswwnnnnuuussssddnnuneedddsswuuuwwwd"),
  ("10_154", "eendnnuuuwssddddeeeunnwuuussdddndeeuuuwwwwnneeesdswwwwss"),
  ("10_158", "uuueenddddeeuuunwwwwddeeessswwunnnnuussdseendneesswwwdww"),
  ("10_159", "eeuesussddnnnnuuussswwnnnddssseeeuuuwwndddddeeuuunwwwwdd"),
  ("10_160", "uueeesdddwnnuuuwwddddeeeuuuswsuunnnddwsssddnnnueeesswwww"),
  ("10_162", "eeeenuuuwwwsseddddnnuuuwssseennnneedsswwnnwwsseuuuwwdddd"),
  ("10_163", "uueseesdddnnnnuussswsuunndddddeeuuuuwnwdwssdeeeennwwwwsw"),
  ("10_164", "nneeeesddwwsswuueunnnnddsssseenennwwsuuuwwdddddeesuuuwww"),
  ("10_165", "eesddnnnueeesswwwwsuunennndddessuuuuwwdddddeeeuuunwwwwss"),
  ("9_18", "nneesuuseeddwnnuwwsddddeeuuneesswwwwsuueennedddnwwsssuunww"),
  ("9_23", "uueeeseennwwusswddddeenuuuunnddwsssswwnnnddeesuseennwwwsww"),
  ("9_25", "nddeeessssuunnnnuusswdddddeeuuwswwnnnuuseeeddwwddnnuususww"),
  ("9_38", "nneeesddennwwwuuussddddeenuuesswwsuunnddnnnddssussseuunwww"),
  ("9_39", "eeeueeddwwddnnuusuuuwwddddeeessuwuuwnnndeessssdwwnnnnwwsus"),
  ("10_3", "nnueesseeddwwwddeednnuusssuunnuuwwdddeeeddwwdssuunnnuussww"),
  ("10_5", "nneeseuuwwddddeeddssuuunnnuuwsssddnnnddsseesswwnuneeuuwwww"),
  ("10_17", "eeneeuuwwwddddeednnuusssuunnuwussddnnnddsssddnnueeuuwwwwss"),
  ("10_135", "nneenneesssddnnwuuuwwddessseeennwwdwsswsuuunnddddeeuuuswww"),
  ("10_144", "nneeesdsdwdssuunnnnedddsssuuwwuuunnddddeeennwuwsseeusuwwww")]

/-- every regular diagram of the representative, along the test directions, has an allowed count for
    every quandle of the target, and at least one direction is regular -/
def repOk (t : Target) : Bool :=
  match reps.find? (·.1 == t.name) with
  | none => false
  | some (_, s) =>
    let w := letterWord s
    (colDirs.any fun D => (diagram D w).isSome) &&
    t.qs.all fun qa => colDirs.all fun D =>
      match diagram D w with
      | none => true
      | some cs => match countCert qa.1 cs with
        | none => false
        | some v => qa.2.contains v

#guard targets.all repOk

-- the square part of `CompCert2`: every 4-letter polygon passes the separation test of every target
#guard targets.all squareCheck

theorem all_targets_squareCheck : targets.all squareCheck = true := by decide +kernel

end L42

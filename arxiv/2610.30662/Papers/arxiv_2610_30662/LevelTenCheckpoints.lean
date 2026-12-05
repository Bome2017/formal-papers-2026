module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30662.LevelTenKernel

/-!
# Level-10 Recursion Step-8 Checkpoint and Moment Summary

This module provides the second four-step checkpoint (`binStep_4_8`) and evaluates the exact
level-10 moments and sums (`binLevelTenSummary_eq`) for Section 5
(`\ref{thm:aleshin-nonramanujan}`) of Kharlampovich and Vdovina (`arXiv:2610.30662`).
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_0_q0 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-13282)) (lf 13282)) (nd (lf (-2618)) (lf 2618)))
              (nd (nd (lf 310) (lf (-310))) (nd (lf 546) (lf (-546)))))
            (nd
              (nd (nd (lf (-1482)) (lf 1482)) (nd (lf 2726) (lf (-2726))))
              (nd (nd (lf 2494) (lf (-2494))) (nd (lf 1726) (lf (-1726))))))
          (nd
            (nd
              (nd (nd (lf (-1794)) (lf 1794)) (nd (lf 7922) (lf (-7922))))
              (nd (nd (lf (-662)) (lf 662)) (nd (lf (-1830)) (lf 1830))))
            (nd
              (nd (nd (lf 6262) (lf (-6262))) (nd (lf (-6010)) (lf 6010)))
              (nd (nd (lf (-982)) (lf 982)) (nd (lf 4630) (lf (-4630)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1794)) (lf 1794)) (nd (lf 7274) (lf (-7274))))
              (nd (nd (lf (-430)) (lf 430)) (nd (lf (-3566)) (lf 3566))))
            (nd
              (nd (nd (lf 3622) (lf (-3622))) (nd (lf (-4418)) (lf 4418)))
              (nd (nd (lf 10) (lf (-10))) (nd (lf (-4786)) (lf 4786)))))
          (nd
            (nd
              (nd (nd (lf 6122) (lf (-6122))) (nd (lf (-9434)) (lf 9434)))
              (nd (nd (lf 186) (lf (-186))) (nd (lf 3582) (lf (-3582)))))
            (nd
              (nd (nd (lf (-1690)) (lf 1690)) (nd (lf 1522) (lf (-1522))))
              (nd (nd (lf (-4470)) (lf 4470)) (nd (lf 1726) (lf (-1726))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1482)) (lf 1482)) (nd (lf (-194)) (lf 194)))
              (nd (nd (lf (-5786)) (lf 5786)) (nd (lf (-1094)) (lf 1094))))
            (nd
              (nd (nd (lf (-6830)) (lf 6830)) (nd (lf 8226) (lf (-8226))))
              (nd (nd (lf (-338)) (lf 338)) (nd (lf 3582) (lf (-3582))))))
          (nd
            (nd
              (nd (nd (lf 3622) (lf (-3622))) (nd (lf (-2382)) (lf 2382)))
              (nd (nd (lf 822) (lf (-822))) (nd (lf 6638) (lf (-6638)))))
            (nd
              (nd (nd (lf 4502) (lf (-4502))) (nd (lf (-4230)) (lf 4230)))
              (nd (nd (lf 1370) (lf (-1370))) (nd (lf (-1830)) (lf 1830))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 6262) (lf (-6262))) (nd (lf (-4762)) (lf 4762)))
              (nd (nd (lf (-2430)) (lf 2430)) (nd (lf (-4866)) (lf 4866))))
            (nd
              (nd (nd (lf 4502) (lf (-4502))) (nd (lf (-1442)) (lf 1442)))
              (nd (nd (lf 1014) (lf (-1014))) (nd (lf (-3566)) (lf 3566)))))
          (nd
            (nd
              (nd (nd (lf (-1690)) (lf 1690)) (nd (lf 1690) (lf (-1690))))
              (nd (nd (lf 134) (lf (-134))) (nd (lf (-1094)) (lf 1094))))
            (nd
              (nd (nd (lf (-2790)) (lf 2790)) (nd (lf (-10094)) (lf 10094)))
              (nd (nd (lf (-1918)) (lf 1918)) (nd (lf 546) (lf (-546)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 310) (lf (-310))) (nd (lf (-1474)) (lf 1474)))
              (nd (nd (lf 2642) (lf (-2642))) (nd (lf (-10094)) (lf 10094))))
            (nd
              (nd (nd (lf (-5786)) (lf 5786)) (nd (lf 1682) (lf (-1682))))
              (nd (nd (lf 3858) (lf (-3858))) (nd (lf 1522) (lf (-1522))))))
          (nd
            (nd
              (nd (nd (lf (-430)) (lf 430)) (nd (lf (-4446)) (lf 4446)))
              (nd (nd (lf (-5502)) (lf 5502)) (nd (lf (-4230)) (lf 4230))))
            (nd
              (nd (nd (lf (-2430)) (lf 2430)) (nd (lf (-5250)) (lf 5250)))
              (nd (nd (lf (-7394)) (lf 7394)) (nd (lf (-6010)) (lf 6010))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-662)) (lf 662)) (nd (lf (-3698)) (lf 3698)))
              (nd (nd (lf (-5502)) (lf 5502)) (nd (lf (-1442)) (lf 1442))))
            (nd
              (nd (nd (lf 822) (lf (-822))) (nd (lf 10894) (lf (-10894))))
              (nd (nd (lf (-2490)) (lf 2490)) (nd (lf (-4418)) (lf 4418)))))
          (nd
            (nd
              (nd (nd (lf 186) (lf (-186))) (nd (lf (-1482)) (lf 1482)))
              (nd (nd (lf 8322) (lf (-8322))) (nd (lf 8226) (lf (-8226)))))
            (nd
              (nd (nd (lf 134) (lf (-134))) (nd (lf 1682) (lf (-1682))))
              (nd (nd (lf 3738) (lf (-3738))) (nd (lf 2726) (lf (-2726))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 2494) (lf (-2494))) (nd (lf (-1002)) (lf 1002)))
              (nd (nd (lf 3858) (lf (-3858))) (nd (lf 1690) (lf (-1690)))))
            (nd
              (nd (nd (lf (-338)) (lf 338)) (nd (lf (-1482)) (lf 1482)))
              (nd (nd (lf (-3210)) (lf 3210)) (nd (lf (-9434)) (lf 9434)))))
          (nd
            (nd
              (nd (nd (lf 10) (lf (-10))) (nd (lf (-7722)) (lf 7722)))
              (nd (nd (lf (-2490)) (lf 2490)) (nd (lf (-2382)) (lf 2382))))
            (nd
              (nd (nd (lf 1014) (lf (-1014))) (nd (lf (-4446)) (lf 4446)))
              (nd (nd (lf 1358) (lf (-1358))) (nd (lf 7922) (lf (-7922)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-982)) (lf 982)) (nd (lf 5910) (lf (-5910))))
              (nd (nd (lf (-7394)) (lf 7394)) (nd (lf (-4762)) (lf 4762))))
            (nd
              (nd (nd (lf 1370) (lf (-1370))) (nd (lf (-3698)) (lf 3698)))
              (nd (nd (lf 1358) (lf (-1358))) (nd (lf 7274) (lf (-7274))))))
          (nd
            (nd
              (nd (nd (lf (-4470)) (lf 4470)) (nd (lf (-1002)) (lf 1002)))
              (nd (nd (lf 3738) (lf (-3738))) (nd (lf (-194)) (lf 194))))
            (nd
              (nd (nd (lf (-1918)) (lf 1918)) (nd (lf (-1474)) (lf 1474)))
              (nd (nd (lf 10270) (lf (-10270))) (nd (lf (-2618)) (lf 2618)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_0_q1 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-2618)) (lf 2618)) (nd (lf 10270) (lf (-10270))))
              (nd (nd (lf (-1474)) (lf 1474)) (nd (lf (-1918)) (lf 1918))))
            (nd
              (nd (nd (lf (-194)) (lf 194)) (nd (lf 3738) (lf (-3738))))
              (nd (nd (lf (-1002)) (lf 1002)) (nd (lf (-4470)) (lf 4470)))))
          (nd
            (nd
              (nd (nd (lf 7274) (lf (-7274))) (nd (lf 1358) (lf (-1358))))
              (nd (nd (lf (-3698)) (lf 3698)) (nd (lf 1370) (lf (-1370)))))
            (nd
              (nd (nd (lf (-4762)) (lf 4762)) (nd (lf (-7394)) (lf 7394)))
              (nd (nd (lf 5910) (lf (-5910))) (nd (lf (-982)) (lf 982))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 7922) (lf (-7922))) (nd (lf 1358) (lf (-1358))))
              (nd (nd (lf (-4446)) (lf 4446)) (nd (lf 1014) (lf (-1014)))))
            (nd
              (nd (nd (lf (-2382)) (lf 2382)) (nd (lf (-2490)) (lf 2490)))
              (nd (nd (lf (-7722)) (lf 7722)) (nd (lf 10) (lf (-10))))))
          (nd
            (nd
              (nd (nd (lf (-9434)) (lf 9434)) (nd (lf (-3210)) (lf 3210)))
              (nd (nd (lf (-1482)) (lf 1482)) (nd (lf (-338)) (lf 338))))
            (nd
              (nd (nd (lf 1690) (lf (-1690))) (nd (lf 3858) (lf (-3858))))
              (nd (nd (lf (-1002)) (lf 1002)) (nd (lf 2494) (lf (-2494))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 2726) (lf (-2726))) (nd (lf 3738) (lf (-3738))))
              (nd (nd (lf 1682) (lf (-1682))) (nd (lf 134) (lf (-134)))))
            (nd
              (nd (nd (lf 8226) (lf (-8226))) (nd (lf 8322) (lf (-8322))))
              (nd (nd (lf (-1482)) (lf 1482)) (nd (lf 186) (lf (-186))))))
          (nd
            (nd
              (nd (nd (lf (-4418)) (lf 4418)) (nd (lf (-2490)) (lf 2490)))
              (nd (nd (lf 10894) (lf (-10894))) (nd (lf 822) (lf (-822)))))
            (nd
              (nd (nd (lf (-1442)) (lf 1442)) (nd (lf (-5502)) (lf 5502)))
              (nd (nd (lf (-3698)) (lf 3698)) (nd (lf (-662)) (lf 662))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-6010)) (lf 6010)) (nd (lf (-7394)) (lf 7394)))
              (nd (nd (lf (-5250)) (lf 5250)) (nd (lf (-2430)) (lf 2430))))
            (nd
              (nd (nd (lf (-4230)) (lf 4230)) (nd (lf (-5502)) (lf 5502)))
              (nd (nd (lf (-4446)) (lf 4446)) (nd (lf (-430)) (lf 430)))))
          (nd
            (nd
              (nd (nd (lf 1522) (lf (-1522))) (nd (lf 3858) (lf (-3858))))
              (nd (nd (lf 1682) (lf (-1682))) (nd (lf (-5786)) (lf 5786))))
            (nd
              (nd (nd (lf (-10094)) (lf 10094)) (nd (lf 2642) (lf (-2642))))
              (nd (nd (lf (-1474)) (lf 1474)) (nd (lf 310) (lf (-310)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 546) (lf (-546))) (nd (lf (-1918)) (lf 1918)))
              (nd (nd (lf (-10094)) (lf 10094)) (nd (lf (-2790)) (lf 2790))))
            (nd
              (nd (nd (lf (-1094)) (lf 1094)) (nd (lf 134) (lf (-134))))
              (nd (nd (lf 1690) (lf (-1690))) (nd (lf (-1690)) (lf 1690)))))
          (nd
            (nd
              (nd (nd (lf (-3566)) (lf 3566)) (nd (lf 1014) (lf (-1014))))
              (nd (nd (lf (-1442)) (lf 1442)) (nd (lf 4502) (lf (-4502)))))
            (nd
              (nd (nd (lf (-4866)) (lf 4866)) (nd (lf (-2430)) (lf 2430)))
              (nd (nd (lf (-4762)) (lf 4762)) (nd (lf 6262) (lf (-6262)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1830)) (lf 1830)) (nd (lf 1370) (lf (-1370))))
              (nd (nd (lf (-4230)) (lf 4230)) (nd (lf 4502) (lf (-4502)))))
            (nd
              (nd (nd (lf 6638) (lf (-6638))) (nd (lf 822) (lf (-822))))
              (nd (nd (lf (-2382)) (lf 2382)) (nd (lf 3622) (lf (-3622))))))
          (nd
            (nd
              (nd (nd (lf 3582) (lf (-3582))) (nd (lf (-338)) (lf 338)))
              (nd (nd (lf 8226) (lf (-8226))) (nd (lf (-6830)) (lf 6830))))
            (nd
              (nd (nd (lf (-1094)) (lf 1094)) (nd (lf (-5786)) (lf 5786)))
              (nd (nd (lf (-194)) (lf 194)) (nd (lf (-1482)) (lf 1482)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1726) (lf (-1726))) (nd (lf (-4470)) (lf 4470)))
              (nd (nd (lf 1522) (lf (-1522))) (nd (lf (-1690)) (lf 1690))))
            (nd
              (nd (nd (lf 3582) (lf (-3582))) (nd (lf 186) (lf (-186))))
              (nd (nd (lf (-9434)) (lf 9434)) (nd (lf 6122) (lf (-6122))))))
          (nd
            (nd
              (nd (nd (lf (-4786)) (lf 4786)) (nd (lf 10) (lf (-10))))
              (nd (nd (lf (-4418)) (lf 4418)) (nd (lf 3622) (lf (-3622)))))
            (nd
              (nd (nd (lf (-3566)) (lf 3566)) (nd (lf (-430)) (lf 430)))
              (nd (nd (lf 7274) (lf (-7274))) (nd (lf (-1794)) (lf 1794))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 4630) (lf (-4630))) (nd (lf (-982)) (lf 982)))
              (nd (nd (lf (-6010)) (lf 6010)) (nd (lf 6262) (lf (-6262)))))
            (nd
              (nd (nd (lf (-1830)) (lf 1830)) (nd (lf (-662)) (lf 662)))
              (nd (nd (lf 7922) (lf (-7922))) (nd (lf (-1794)) (lf 1794)))))
          (nd
            (nd
              (nd (nd (lf 1726) (lf (-1726))) (nd (lf 2494) (lf (-2494))))
              (nd (nd (lf 2726) (lf (-2726))) (nd (lf (-1482)) (lf 1482))))
            (nd
              (nd (nd (lf 546) (lf (-546))) (nd (lf 310) (lf (-310))))
              (nd (nd (lf (-2618)) (lf 2618)) (nd (lf (-13282)) (lf 13282)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_0_q2 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 13282) (lf (-13282))) (nd (lf 2618) (lf (-2618))))
              (nd (nd (lf (-310)) (lf 310)) (nd (lf (-546)) (lf 546))))
            (nd
              (nd (nd (lf 1482) (lf (-1482))) (nd (lf (-2726)) (lf 2726)))
              (nd (nd (lf (-2494)) (lf 2494)) (nd (lf (-1726)) (lf 1726)))))
          (nd
            (nd
              (nd (nd (lf 1794) (lf (-1794))) (nd (lf (-7922)) (lf 7922)))
              (nd (nd (lf 662) (lf (-662))) (nd (lf 1830) (lf (-1830)))))
            (nd
              (nd (nd (lf (-6262)) (lf 6262)) (nd (lf 6010) (lf (-6010))))
              (nd (nd (lf 982) (lf (-982))) (nd (lf (-4630)) (lf 4630))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1794) (lf (-1794))) (nd (lf (-7274)) (lf 7274)))
              (nd (nd (lf 430) (lf (-430))) (nd (lf 3566) (lf (-3566)))))
            (nd
              (nd (nd (lf (-3622)) (lf 3622)) (nd (lf 4418) (lf (-4418))))
              (nd (nd (lf (-10)) (lf 10)) (nd (lf 4786) (lf (-4786))))))
          (nd
            (nd
              (nd (nd (lf (-6122)) (lf 6122)) (nd (lf 9434) (lf (-9434))))
              (nd (nd (lf (-186)) (lf 186)) (nd (lf (-3582)) (lf 3582))))
            (nd
              (nd (nd (lf 1690) (lf (-1690))) (nd (lf (-1522)) (lf 1522)))
              (nd (nd (lf 4470) (lf (-4470))) (nd (lf (-1726)) (lf 1726)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1482) (lf (-1482))) (nd (lf 194) (lf (-194))))
              (nd (nd (lf 5786) (lf (-5786))) (nd (lf 1094) (lf (-1094)))))
            (nd
              (nd (nd (lf 6830) (lf (-6830))) (nd (lf (-8226)) (lf 8226)))
              (nd (nd (lf 338) (lf (-338))) (nd (lf (-3582)) (lf 3582)))))
          (nd
            (nd
              (nd (nd (lf (-3622)) (lf 3622)) (nd (lf 2382) (lf (-2382))))
              (nd (nd (lf (-822)) (lf 822)) (nd (lf (-6638)) (lf 6638))))
            (nd
              (nd (nd (lf (-4502)) (lf 4502)) (nd (lf 4230) (lf (-4230))))
              (nd (nd (lf (-1370)) (lf 1370)) (nd (lf 1830) (lf (-1830)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-6262)) (lf 6262)) (nd (lf 4762) (lf (-4762))))
              (nd (nd (lf 2430) (lf (-2430))) (nd (lf 4866) (lf (-4866)))))
            (nd
              (nd (nd (lf (-4502)) (lf 4502)) (nd (lf 1442) (lf (-1442))))
              (nd (nd (lf (-1014)) (lf 1014)) (nd (lf 3566) (lf (-3566))))))
          (nd
            (nd
              (nd (nd (lf 1690) (lf (-1690))) (nd (lf (-1690)) (lf 1690)))
              (nd (nd (lf (-134)) (lf 134)) (nd (lf 1094) (lf (-1094)))))
            (nd
              (nd (nd (lf 2790) (lf (-2790))) (nd (lf 10094) (lf (-10094))))
              (nd (nd (lf 1918) (lf (-1918))) (nd (lf (-546)) (lf 546))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-310)) (lf 310)) (nd (lf 1474) (lf (-1474))))
              (nd (nd (lf (-2642)) (lf 2642)) (nd (lf 10094) (lf (-10094)))))
            (nd
              (nd (nd (lf 5786) (lf (-5786))) (nd (lf (-1682)) (lf 1682)))
              (nd (nd (lf (-3858)) (lf 3858)) (nd (lf (-1522)) (lf 1522)))))
          (nd
            (nd
              (nd (nd (lf 430) (lf (-430))) (nd (lf 4446) (lf (-4446))))
              (nd (nd (lf 5502) (lf (-5502))) (nd (lf 4230) (lf (-4230)))))
            (nd
              (nd (nd (lf 2430) (lf (-2430))) (nd (lf 5250) (lf (-5250))))
              (nd (nd (lf 7394) (lf (-7394))) (nd (lf 6010) (lf (-6010)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 662) (lf (-662))) (nd (lf 3698) (lf (-3698))))
              (nd (nd (lf 5502) (lf (-5502))) (nd (lf 1442) (lf (-1442)))))
            (nd
              (nd (nd (lf (-822)) (lf 822)) (nd (lf (-10894)) (lf 10894)))
              (nd (nd (lf 2490) (lf (-2490))) (nd (lf 4418) (lf (-4418))))))
          (nd
            (nd
              (nd (nd (lf (-186)) (lf 186)) (nd (lf 1482) (lf (-1482))))
              (nd (nd (lf (-8322)) (lf 8322)) (nd (lf (-8226)) (lf 8226))))
            (nd
              (nd (nd (lf (-134)) (lf 134)) (nd (lf (-1682)) (lf 1682)))
              (nd (nd (lf (-3738)) (lf 3738)) (nd (lf (-2726)) (lf 2726)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-2494)) (lf 2494)) (nd (lf 1002) (lf (-1002))))
              (nd (nd (lf (-3858)) (lf 3858)) (nd (lf (-1690)) (lf 1690))))
            (nd
              (nd (nd (lf 338) (lf (-338))) (nd (lf 1482) (lf (-1482))))
              (nd (nd (lf 3210) (lf (-3210))) (nd (lf 9434) (lf (-9434))))))
          (nd
            (nd
              (nd (nd (lf (-10)) (lf 10)) (nd (lf 7722) (lf (-7722))))
              (nd (nd (lf 2490) (lf (-2490))) (nd (lf 2382) (lf (-2382)))))
            (nd
              (nd (nd (lf (-1014)) (lf 1014)) (nd (lf 4446) (lf (-4446))))
              (nd (nd (lf (-1358)) (lf 1358)) (nd (lf (-7922)) (lf 7922))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 982) (lf (-982))) (nd (lf (-5910)) (lf 5910)))
              (nd (nd (lf 7394) (lf (-7394))) (nd (lf 4762) (lf (-4762)))))
            (nd
              (nd (nd (lf (-1370)) (lf 1370)) (nd (lf 3698) (lf (-3698))))
              (nd (nd (lf (-1358)) (lf 1358)) (nd (lf (-7274)) (lf 7274)))))
          (nd
            (nd
              (nd (nd (lf 4470) (lf (-4470))) (nd (lf 1002) (lf (-1002))))
              (nd (nd (lf (-3738)) (lf 3738)) (nd (lf 194) (lf (-194)))))
            (nd
              (nd (nd (lf 1918) (lf (-1918))) (nd (lf 1474) (lf (-1474))))
              (nd (nd (lf (-10270)) (lf 10270)) (nd (lf 2618) (lf (-2618))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_0_q3 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 2618) (lf (-2618))) (nd (lf (-10270)) (lf 10270)))
              (nd (nd (lf 1474) (lf (-1474))) (nd (lf 1918) (lf (-1918)))))
            (nd
              (nd (nd (lf 194) (lf (-194))) (nd (lf (-3738)) (lf 3738)))
              (nd (nd (lf 1002) (lf (-1002))) (nd (lf 4470) (lf (-4470))))))
          (nd
            (nd
              (nd (nd (lf (-7274)) (lf 7274)) (nd (lf (-1358)) (lf 1358)))
              (nd (nd (lf 3698) (lf (-3698))) (nd (lf (-1370)) (lf 1370))))
            (nd
              (nd (nd (lf 4762) (lf (-4762))) (nd (lf 7394) (lf (-7394))))
              (nd (nd (lf (-5910)) (lf 5910)) (nd (lf 982) (lf (-982)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-7922)) (lf 7922)) (nd (lf (-1358)) (lf 1358)))
              (nd (nd (lf 4446) (lf (-4446))) (nd (lf (-1014)) (lf 1014))))
            (nd
              (nd (nd (lf 2382) (lf (-2382))) (nd (lf 2490) (lf (-2490))))
              (nd (nd (lf 7722) (lf (-7722))) (nd (lf (-10)) (lf 10)))))
          (nd
            (nd
              (nd (nd (lf 9434) (lf (-9434))) (nd (lf 3210) (lf (-3210))))
              (nd (nd (lf 1482) (lf (-1482))) (nd (lf 338) (lf (-338)))))
            (nd
              (nd (nd (lf (-1690)) (lf 1690)) (nd (lf (-3858)) (lf 3858)))
              (nd (nd (lf 1002) (lf (-1002))) (nd (lf (-2494)) (lf 2494)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-2726)) (lf 2726)) (nd (lf (-3738)) (lf 3738)))
              (nd (nd (lf (-1682)) (lf 1682)) (nd (lf (-134)) (lf 134))))
            (nd
              (nd (nd (lf (-8226)) (lf 8226)) (nd (lf (-8322)) (lf 8322)))
              (nd (nd (lf 1482) (lf (-1482))) (nd (lf (-186)) (lf 186)))))
          (nd
            (nd
              (nd (nd (lf 4418) (lf (-4418))) (nd (lf 2490) (lf (-2490))))
              (nd (nd (lf (-10894)) (lf 10894)) (nd (lf (-822)) (lf 822))))
            (nd
              (nd (nd (lf 1442) (lf (-1442))) (nd (lf 5502) (lf (-5502))))
              (nd (nd (lf 3698) (lf (-3698))) (nd (lf 662) (lf (-662)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 6010) (lf (-6010))) (nd (lf 7394) (lf (-7394))))
              (nd (nd (lf 5250) (lf (-5250))) (nd (lf 2430) (lf (-2430)))))
            (nd
              (nd (nd (lf 4230) (lf (-4230))) (nd (lf 5502) (lf (-5502))))
              (nd (nd (lf 4446) (lf (-4446))) (nd (lf 430) (lf (-430))))))
          (nd
            (nd
              (nd (nd (lf (-1522)) (lf 1522)) (nd (lf (-3858)) (lf 3858)))
              (nd (nd (lf (-1682)) (lf 1682)) (nd (lf 5786) (lf (-5786)))))
            (nd
              (nd (nd (lf 10094) (lf (-10094))) (nd (lf (-2642)) (lf 2642)))
              (nd (nd (lf 1474) (lf (-1474))) (nd (lf (-310)) (lf 310))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-546)) (lf 546)) (nd (lf 1918) (lf (-1918))))
              (nd (nd (lf 10094) (lf (-10094))) (nd (lf 2790) (lf (-2790)))))
            (nd
              (nd (nd (lf 1094) (lf (-1094))) (nd (lf (-134)) (lf 134)))
              (nd (nd (lf (-1690)) (lf 1690)) (nd (lf 1690) (lf (-1690))))))
          (nd
            (nd
              (nd (nd (lf 3566) (lf (-3566))) (nd (lf (-1014)) (lf 1014)))
              (nd (nd (lf 1442) (lf (-1442))) (nd (lf (-4502)) (lf 4502))))
            (nd
              (nd (nd (lf 4866) (lf (-4866))) (nd (lf 2430) (lf (-2430))))
              (nd (nd (lf 4762) (lf (-4762))) (nd (lf (-6262)) (lf 6262))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1830) (lf (-1830))) (nd (lf (-1370)) (lf 1370)))
              (nd (nd (lf 4230) (lf (-4230))) (nd (lf (-4502)) (lf 4502))))
            (nd
              (nd (nd (lf (-6638)) (lf 6638)) (nd (lf (-822)) (lf 822)))
              (nd (nd (lf 2382) (lf (-2382))) (nd (lf (-3622)) (lf 3622)))))
          (nd
            (nd
              (nd (nd (lf (-3582)) (lf 3582)) (nd (lf 338) (lf (-338))))
              (nd (nd (lf (-8226)) (lf 8226)) (nd (lf 6830) (lf (-6830)))))
            (nd
              (nd (nd (lf 1094) (lf (-1094))) (nd (lf 5786) (lf (-5786))))
              (nd (nd (lf 194) (lf (-194))) (nd (lf 1482) (lf (-1482))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1726)) (lf 1726)) (nd (lf 4470) (lf (-4470))))
              (nd (nd (lf (-1522)) (lf 1522)) (nd (lf 1690) (lf (-1690)))))
            (nd
              (nd (nd (lf (-3582)) (lf 3582)) (nd (lf (-186)) (lf 186)))
              (nd (nd (lf 9434) (lf (-9434))) (nd (lf (-6122)) (lf 6122)))))
          (nd
            (nd
              (nd (nd (lf 4786) (lf (-4786))) (nd (lf (-10)) (lf 10)))
              (nd (nd (lf 4418) (lf (-4418))) (nd (lf (-3622)) (lf 3622))))
            (nd
              (nd (nd (lf 3566) (lf (-3566))) (nd (lf 430) (lf (-430))))
              (nd (nd (lf (-7274)) (lf 7274)) (nd (lf 1794) (lf (-1794)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-4630)) (lf 4630)) (nd (lf 982) (lf (-982))))
              (nd (nd (lf 6010) (lf (-6010))) (nd (lf (-6262)) (lf 6262))))
            (nd
              (nd (nd (lf 1830) (lf (-1830))) (nd (lf 662) (lf (-662))))
              (nd (nd (lf (-7922)) (lf 7922)) (nd (lf 1794) (lf (-1794))))))
          (nd
            (nd
              (nd (nd (lf (-1726)) (lf 1726)) (nd (lf (-2494)) (lf 2494)))
              (nd (nd (lf (-2726)) (lf 2726)) (nd (lf 1482) (lf (-1482)))))
            (nd
              (nd (nd (lf (-546)) (lf 546)) (nd (lf (-310)) (lf 310)))
              (nd (nd (lf 2618) (lf (-2618))) (nd (lf 13282) (lf (-13282))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_0 : BinTree :=
  nd (nd binVec8_0_q0 binVec8_0_q1) (nd binVec8_0_q2 binVec8_0_q3)

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_1_q0 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-4699)) (lf 4699)) (nd (lf (-957)) (lf 957)))
              (nd (nd (lf 1123) (lf (-1123))) (nd (lf (-1707)) (lf 1707))))
            (nd
              (nd (nd (lf (-765)) (lf 765)) (nd (lf 1209) (lf (-1209))))
              (nd (nd (lf 821) (lf (-821))) (nd (lf 459) (lf (-459))))))
          (nd
            (nd
              (nd (nd (lf (-1457)) (lf 1457)) (nd (lf 1401) (lf (-1401))))
              (nd (nd (lf (-1271)) (lf 1271)) (nd (lf (-1801)) (lf 1801))))
            (nd
              (nd (nd (lf 3057) (lf (-3057))) (nd (lf (-2089)) (lf 2089)))
              (nd (nd (lf (-1221)) (lf 1221)) (nd (lf 985) (lf (-985)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1457)) (lf 1457)) (nd (lf 2897) (lf (-2897))))
              (nd (nd (lf (-2043)) (lf 2043)) (nd (lf (-1741)) (lf 1741))))
            (nd
              (nd (nd (lf 977) (lf (-977))) (nd (lf 651) (lf (-651))))
              (nd (nd (lf 367) (lf (-367))) (nd (lf (-4447)) (lf 4447)))))
          (nd
            (nd
              (nd (nd (lf 2549) (lf (-2549))) (nd (lf (-3653)) (lf 3653)))
              (nd (nd (lf (-489)) (lf 489)) (nd (lf 2081) (lf (-2081)))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 1165) (lf (-1165))))
              (nd (nd (lf (-599)) (lf 599)) (nd (lf 459) (lf (-459))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-765)) (lf 765)) (nd (lf (-315)) (lf 315)))
              (nd (nd (lf (-1711)) (lf 1711)) (nd (lf (-969)) (lf 969))))
            (nd
              (nd (nd (lf (-1831)) (lf 1831)) (nd (lf 2219) (lf (-2219))))
              (nd (nd (lf (-633)) (lf 633)) (nd (lf 2081) (lf (-2081))))))
          (nd
            (nd
              (nd (nd (lf 977) (lf (-977))) (nd (lf (-325)) (lf 325)))
              (nd (nd (lf 139) (lf (-139))) (nd (lf 2969) (lf (-2969)))))
            (nd
              (nd (nd (lf 1183) (lf (-1183))) (nd (lf (-795)) (lf 795)))
              (nd (nd (lf 857) (lf (-857))) (nd (lf (-1801)) (lf 1801))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 3057) (lf (-3057))) (nd (lf (-1881)) (lf 1881)))
              (nd (nd (lf (-617)) (lf 617)) (nd (lf (-1031)) (lf 1031))))
            (nd
              (nd (nd (lf 1183) (lf (-1183))) (nd (lf (-739)) (lf 739)))
              (nd (nd (lf 613) (lf (-613))) (nd (lf (-1741)) (lf 1741)))))
          (nd
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 1305) (lf (-1305))))
              (nd (nd (lf 1205) (lf (-1205))) (nd (lf (-969)) (lf 969))))
            (nd
              (nd (nd (lf (-495)) (lf 495)) (nd (lf (-3597)) (lf 3597)))
              (nd (nd (lf (-1933)) (lf 1933)) (nd (lf (-1707)) (lf 1707))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1123) (lf (-1123))) (nd (lf (-19)) (lf 19)))
              (nd (nd (lf 477) (lf (-477))) (nd (lf (-3597)) (lf 3597))))
            (nd
              (nd (nd (lf (-1711)) (lf 1711)) (nd (lf (-109)) (lf 109)))
              (nd (nd (lf 1363) (lf (-1363))) (nd (lf 1165) (lf (-1165))))))
          (nd
            (nd
              (nd (nd (lf (-2043)) (lf 2043)) (nd (lf (-2429)) (lf 2429)))
              (nd (nd (lf (-1717)) (lf 1717)) (nd (lf (-795)) (lf 795))))
            (nd
              (nd (nd (lf (-617)) (lf 617)) (nd (lf (-263)) (lf 263)))
              (nd (nd (lf (-3571)) (lf 3571)) (nd (lf (-2089)) (lf 2089))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1271)) (lf 1271)) (nd (lf (-1705)) (lf 1705)))
              (nd (nd (lf (-1717)) (lf 1717)) (nd (lf (-739)) (lf 739))))
            (nd
              (nd (nd (lf 139) (lf (-139))) (nd (lf 3537) (lf (-3537))))
              (nd (nd (lf (-491)) (lf 491)) (nd (lf 651) (lf (-651))))))
          (nd
            (nd
              (nd (nd (lf (-489)) (lf 489)) (nd (lf 1665) (lf (-1665))))
              (nd (nd (lf 1557) (lf (-1557))) (nd (lf 2219) (lf (-2219)))))
            (nd
              (nd (nd (lf 1205) (lf (-1205))) (nd (lf (-109)) (lf 109)))
              (nd (nd (lf 2251) (lf (-2251))) (nd (lf 1209) (lf (-1209))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 821) (lf (-821))) (nd (lf (-377)) (lf 377)))
              (nd (nd (lf 1363) (lf (-1363))) (nd (lf 1305) (lf (-1305)))))
            (nd
              (nd (nd (lf (-633)) (lf 633)) (nd (lf 1665) (lf (-1665))))
              (nd (nd (lf (-2359)) (lf 2359)) (nd (lf (-3653)) (lf 3653)))))
          (nd
            (nd
              (nd (nd (lf 367) (lf (-367))) (nd (lf (-3431)) (lf 3431)))
              (nd (nd (lf (-491)) (lf 491)) (nd (lf (-325)) (lf 325))))
            (nd
              (nd (nd (lf 613) (lf (-613))) (nd (lf (-2429)) (lf 2429)))
              (nd (nd (lf 355) (lf (-355))) (nd (lf 1401) (lf (-1401)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1221)) (lf 1221)) (nd (lf 2105) (lf (-2105))))
              (nd (nd (lf (-3571)) (lf 3571)) (nd (lf (-1881)) (lf 1881))))
            (nd
              (nd (nd (lf 857) (lf (-857))) (nd (lf (-1705)) (lf 1705)))
              (nd (nd (lf 355) (lf (-355))) (nd (lf 2897) (lf (-2897))))))
          (nd
            (nd
              (nd (nd (lf (-599)) (lf 599)) (nd (lf (-377)) (lf 377)))
              (nd (nd (lf 2251) (lf (-2251))) (nd (lf (-315)) (lf 315))))
            (nd
              (nd (nd (lf (-1933)) (lf 1933)) (nd (lf (-19)) (lf 19)))
              (nd (nd (lf 3833) (lf (-3833))) (nd (lf (-957)) (lf 957)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_1_q1 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-957)) (lf 957)) (nd (lf 3833) (lf (-3833))))
              (nd (nd (lf (-19)) (lf 19)) (nd (lf (-1933)) (lf 1933))))
            (nd
              (nd (nd (lf (-315)) (lf 315)) (nd (lf 2251) (lf (-2251))))
              (nd (nd (lf (-377)) (lf 377)) (nd (lf (-599)) (lf 599)))))
          (nd
            (nd
              (nd (nd (lf 2897) (lf (-2897))) (nd (lf 355) (lf (-355))))
              (nd (nd (lf (-1705)) (lf 1705)) (nd (lf 857) (lf (-857)))))
            (nd
              (nd (nd (lf (-1881)) (lf 1881)) (nd (lf (-3571)) (lf 3571)))
              (nd (nd (lf 2105) (lf (-2105))) (nd (lf (-1221)) (lf 1221))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1401) (lf (-1401))) (nd (lf 355) (lf (-355))))
              (nd (nd (lf (-2429)) (lf 2429)) (nd (lf 613) (lf (-613)))))
            (nd
              (nd (nd (lf (-325)) (lf 325)) (nd (lf (-491)) (lf 491)))
              (nd (nd (lf (-3431)) (lf 3431)) (nd (lf 367) (lf (-367))))))
          (nd
            (nd
              (nd (nd (lf (-3653)) (lf 3653)) (nd (lf (-2359)) (lf 2359)))
              (nd (nd (lf 1665) (lf (-1665))) (nd (lf (-633)) (lf 633))))
            (nd
              (nd (nd (lf 1305) (lf (-1305))) (nd (lf 1363) (lf (-1363))))
              (nd (nd (lf (-377)) (lf 377)) (nd (lf 821) (lf (-821))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1209) (lf (-1209))) (nd (lf 2251) (lf (-2251))))
              (nd (nd (lf (-109)) (lf 109)) (nd (lf 1205) (lf (-1205)))))
            (nd
              (nd (nd (lf 2219) (lf (-2219))) (nd (lf 1557) (lf (-1557))))
              (nd (nd (lf 1665) (lf (-1665))) (nd (lf (-489)) (lf 489)))))
          (nd
            (nd
              (nd (nd (lf 651) (lf (-651))) (nd (lf (-491)) (lf 491)))
              (nd (nd (lf 3537) (lf (-3537))) (nd (lf 139) (lf (-139)))))
            (nd
              (nd (nd (lf (-739)) (lf 739)) (nd (lf (-1717)) (lf 1717)))
              (nd (nd (lf (-1705)) (lf 1705)) (nd (lf (-1271)) (lf 1271))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-2089)) (lf 2089)) (nd (lf (-3571)) (lf 3571)))
              (nd (nd (lf (-263)) (lf 263)) (nd (lf (-617)) (lf 617))))
            (nd
              (nd (nd (lf (-795)) (lf 795)) (nd (lf (-1717)) (lf 1717)))
              (nd (nd (lf (-2429)) (lf 2429)) (nd (lf (-2043)) (lf 2043)))))
          (nd
            (nd
              (nd (nd (lf 1165) (lf (-1165))) (nd (lf 1363) (lf (-1363))))
              (nd (nd (lf (-109)) (lf 109)) (nd (lf (-1711)) (lf 1711))))
            (nd
              (nd (nd (lf (-3597)) (lf 3597)) (nd (lf 477) (lf (-477))))
              (nd (nd (lf (-19)) (lf 19)) (nd (lf 1123) (lf (-1123)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1707)) (lf 1707)) (nd (lf (-1933)) (lf 1933)))
              (nd (nd (lf (-3597)) (lf 3597)) (nd (lf (-495)) (lf 495))))
            (nd
              (nd (nd (lf (-969)) (lf 969)) (nd (lf 1205) (lf (-1205))))
              (nd (nd (lf 1305) (lf (-1305))) (nd (lf (-21)) (lf 21)))))
          (nd
            (nd
              (nd (nd (lf (-1741)) (lf 1741)) (nd (lf 613) (lf (-613))))
              (nd (nd (lf (-739)) (lf 739)) (nd (lf 1183) (lf (-1183)))))
            (nd
              (nd (nd (lf (-1031)) (lf 1031)) (nd (lf (-617)) (lf 617)))
              (nd (nd (lf (-1881)) (lf 1881)) (nd (lf 3057) (lf (-3057)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1801)) (lf 1801)) (nd (lf 857) (lf (-857))))
              (nd (nd (lf (-795)) (lf 795)) (nd (lf 1183) (lf (-1183)))))
            (nd
              (nd (nd (lf 2969) (lf (-2969))) (nd (lf 139) (lf (-139))))
              (nd (nd (lf (-325)) (lf 325)) (nd (lf 977) (lf (-977))))))
          (nd
            (nd
              (nd (nd (lf 2081) (lf (-2081))) (nd (lf (-633)) (lf 633)))
              (nd (nd (lf 2219) (lf (-2219))) (nd (lf (-1831)) (lf 1831))))
            (nd
              (nd (nd (lf (-969)) (lf 969)) (nd (lf (-1711)) (lf 1711)))
              (nd (nd (lf (-315)) (lf 315)) (nd (lf (-765)) (lf 765)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 459) (lf (-459))) (nd (lf (-599)) (lf 599)))
              (nd (nd (lf 1165) (lf (-1165))) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf 2081) (lf (-2081))) (nd (lf (-489)) (lf 489)))
              (nd (nd (lf (-3653)) (lf 3653)) (nd (lf 2549) (lf (-2549))))))
          (nd
            (nd
              (nd (nd (lf (-4447)) (lf 4447)) (nd (lf 367) (lf (-367))))
              (nd (nd (lf 651) (lf (-651))) (nd (lf 977) (lf (-977)))))
            (nd
              (nd (nd (lf (-1741)) (lf 1741)) (nd (lf (-2043)) (lf 2043)))
              (nd (nd (lf 2897) (lf (-2897))) (nd (lf (-1457)) (lf 1457))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 985) (lf (-985))) (nd (lf (-1221)) (lf 1221)))
              (nd (nd (lf (-2089)) (lf 2089)) (nd (lf 3057) (lf (-3057)))))
            (nd
              (nd (nd (lf (-1801)) (lf 1801)) (nd (lf (-1271)) (lf 1271)))
              (nd (nd (lf 1401) (lf (-1401))) (nd (lf (-1457)) (lf 1457)))))
          (nd
            (nd
              (nd (nd (lf 459) (lf (-459))) (nd (lf 821) (lf (-821))))
              (nd (nd (lf 1209) (lf (-1209))) (nd (lf (-765)) (lf 765))))
            (nd
              (nd (nd (lf (-1707)) (lf 1707)) (nd (lf 1123) (lf (-1123))))
              (nd (nd (lf (-957)) (lf 957)) (nd (lf (-4699)) (lf 4699)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_1_q2 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 4699) (lf (-4699))) (nd (lf 957) (lf (-957))))
              (nd (nd (lf (-1123)) (lf 1123)) (nd (lf 1707) (lf (-1707)))))
            (nd
              (nd (nd (lf 765) (lf (-765))) (nd (lf (-1209)) (lf 1209)))
              (nd (nd (lf (-821)) (lf 821)) (nd (lf (-459)) (lf 459)))))
          (nd
            (nd
              (nd (nd (lf 1457) (lf (-1457))) (nd (lf (-1401)) (lf 1401)))
              (nd (nd (lf 1271) (lf (-1271))) (nd (lf 1801) (lf (-1801)))))
            (nd
              (nd (nd (lf (-3057)) (lf 3057)) (nd (lf 2089) (lf (-2089))))
              (nd (nd (lf 1221) (lf (-1221))) (nd (lf (-985)) (lf 985))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1457) (lf (-1457))) (nd (lf (-2897)) (lf 2897)))
              (nd (nd (lf 2043) (lf (-2043))) (nd (lf 1741) (lf (-1741)))))
            (nd
              (nd (nd (lf (-977)) (lf 977)) (nd (lf (-651)) (lf 651)))
              (nd (nd (lf (-367)) (lf 367)) (nd (lf 4447) (lf (-4447))))))
          (nd
            (nd
              (nd (nd (lf (-2549)) (lf 2549)) (nd (lf 3653) (lf (-3653))))
              (nd (nd (lf 489) (lf (-489))) (nd (lf (-2081)) (lf 2081))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-1165)) (lf 1165)))
              (nd (nd (lf 599) (lf (-599))) (nd (lf (-459)) (lf 459)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 765) (lf (-765))) (nd (lf 315) (lf (-315))))
              (nd (nd (lf 1711) (lf (-1711))) (nd (lf 969) (lf (-969)))))
            (nd
              (nd (nd (lf 1831) (lf (-1831))) (nd (lf (-2219)) (lf 2219)))
              (nd (nd (lf 633) (lf (-633))) (nd (lf (-2081)) (lf 2081)))))
          (nd
            (nd
              (nd (nd (lf (-977)) (lf 977)) (nd (lf 325) (lf (-325))))
              (nd (nd (lf (-139)) (lf 139)) (nd (lf (-2969)) (lf 2969))))
            (nd
              (nd (nd (lf (-1183)) (lf 1183)) (nd (lf 795) (lf (-795))))
              (nd (nd (lf (-857)) (lf 857)) (nd (lf 1801) (lf (-1801)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-3057)) (lf 3057)) (nd (lf 1881) (lf (-1881))))
              (nd (nd (lf 617) (lf (-617))) (nd (lf 1031) (lf (-1031)))))
            (nd
              (nd (nd (lf (-1183)) (lf 1183)) (nd (lf 739) (lf (-739))))
              (nd (nd (lf (-613)) (lf 613)) (nd (lf 1741) (lf (-1741))))))
          (nd
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-1305)) (lf 1305)))
              (nd (nd (lf (-1205)) (lf 1205)) (nd (lf 969) (lf (-969)))))
            (nd
              (nd (nd (lf 495) (lf (-495))) (nd (lf 3597) (lf (-3597))))
              (nd (nd (lf 1933) (lf (-1933))) (nd (lf 1707) (lf (-1707)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1123)) (lf 1123)) (nd (lf 19) (lf (-19))))
              (nd (nd (lf (-477)) (lf 477)) (nd (lf 3597) (lf (-3597)))))
            (nd
              (nd (nd (lf 1711) (lf (-1711))) (nd (lf 109) (lf (-109))))
              (nd (nd (lf (-1363)) (lf 1363)) (nd (lf (-1165)) (lf 1165)))))
          (nd
            (nd
              (nd (nd (lf 2043) (lf (-2043))) (nd (lf 2429) (lf (-2429))))
              (nd (nd (lf 1717) (lf (-1717))) (nd (lf 795) (lf (-795)))))
            (nd
              (nd (nd (lf 617) (lf (-617))) (nd (lf 263) (lf (-263))))
              (nd (nd (lf 3571) (lf (-3571))) (nd (lf 2089) (lf (-2089)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1271) (lf (-1271))) (nd (lf 1705) (lf (-1705))))
              (nd (nd (lf 1717) (lf (-1717))) (nd (lf 739) (lf (-739)))))
            (nd
              (nd (nd (lf (-139)) (lf 139)) (nd (lf (-3537)) (lf 3537)))
              (nd (nd (lf 491) (lf (-491))) (nd (lf (-651)) (lf 651)))))
          (nd
            (nd
              (nd (nd (lf 489) (lf (-489))) (nd (lf (-1665)) (lf 1665)))
              (nd (nd (lf (-1557)) (lf 1557)) (nd (lf (-2219)) (lf 2219))))
            (nd
              (nd (nd (lf (-1205)) (lf 1205)) (nd (lf 109) (lf (-109))))
              (nd (nd (lf (-2251)) (lf 2251)) (nd (lf (-1209)) (lf 1209)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-821)) (lf 821)) (nd (lf 377) (lf (-377))))
              (nd (nd (lf (-1363)) (lf 1363)) (nd (lf (-1305)) (lf 1305))))
            (nd
              (nd (nd (lf 633) (lf (-633))) (nd (lf (-1665)) (lf 1665)))
              (nd (nd (lf 2359) (lf (-2359))) (nd (lf 3653) (lf (-3653))))))
          (nd
            (nd
              (nd (nd (lf (-367)) (lf 367)) (nd (lf 3431) (lf (-3431))))
              (nd (nd (lf 491) (lf (-491))) (nd (lf 325) (lf (-325)))))
            (nd
              (nd (nd (lf (-613)) (lf 613)) (nd (lf 2429) (lf (-2429))))
              (nd (nd (lf (-355)) (lf 355)) (nd (lf (-1401)) (lf 1401))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1221) (lf (-1221))) (nd (lf (-2105)) (lf 2105)))
              (nd (nd (lf 3571) (lf (-3571))) (nd (lf 1881) (lf (-1881)))))
            (nd
              (nd (nd (lf (-857)) (lf 857)) (nd (lf 1705) (lf (-1705))))
              (nd (nd (lf (-355)) (lf 355)) (nd (lf (-2897)) (lf 2897)))))
          (nd
            (nd
              (nd (nd (lf 599) (lf (-599))) (nd (lf 377) (lf (-377))))
              (nd (nd (lf (-2251)) (lf 2251)) (nd (lf 315) (lf (-315)))))
            (nd
              (nd (nd (lf 1933) (lf (-1933))) (nd (lf 19) (lf (-19))))
              (nd (nd (lf (-3833)) (lf 3833)) (nd (lf 957) (lf (-957))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_1_q3 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 957) (lf (-957))) (nd (lf (-3833)) (lf 3833)))
              (nd (nd (lf 19) (lf (-19))) (nd (lf 1933) (lf (-1933)))))
            (nd
              (nd (nd (lf 315) (lf (-315))) (nd (lf (-2251)) (lf 2251)))
              (nd (nd (lf 377) (lf (-377))) (nd (lf 599) (lf (-599))))))
          (nd
            (nd
              (nd (nd (lf (-2897)) (lf 2897)) (nd (lf (-355)) (lf 355)))
              (nd (nd (lf 1705) (lf (-1705))) (nd (lf (-857)) (lf 857))))
            (nd
              (nd (nd (lf 1881) (lf (-1881))) (nd (lf 3571) (lf (-3571))))
              (nd (nd (lf (-2105)) (lf 2105)) (nd (lf 1221) (lf (-1221)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-1401)) (lf 1401)) (nd (lf (-355)) (lf 355)))
              (nd (nd (lf 2429) (lf (-2429))) (nd (lf (-613)) (lf 613))))
            (nd
              (nd (nd (lf 325) (lf (-325))) (nd (lf 491) (lf (-491))))
              (nd (nd (lf 3431) (lf (-3431))) (nd (lf (-367)) (lf 367)))))
          (nd
            (nd
              (nd (nd (lf 3653) (lf (-3653))) (nd (lf 2359) (lf (-2359))))
              (nd (nd (lf (-1665)) (lf 1665)) (nd (lf 633) (lf (-633)))))
            (nd
              (nd (nd (lf (-1305)) (lf 1305)) (nd (lf (-1363)) (lf 1363)))
              (nd (nd (lf 377) (lf (-377))) (nd (lf (-821)) (lf 821)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1209)) (lf 1209)) (nd (lf (-2251)) (lf 2251)))
              (nd (nd (lf 109) (lf (-109))) (nd (lf (-1205)) (lf 1205))))
            (nd
              (nd (nd (lf (-2219)) (lf 2219)) (nd (lf (-1557)) (lf 1557)))
              (nd (nd (lf (-1665)) (lf 1665)) (nd (lf 489) (lf (-489))))))
          (nd
            (nd
              (nd (nd (lf (-651)) (lf 651)) (nd (lf 491) (lf (-491))))
              (nd (nd (lf (-3537)) (lf 3537)) (nd (lf (-139)) (lf 139))))
            (nd
              (nd (nd (lf 739) (lf (-739))) (nd (lf 1717) (lf (-1717))))
              (nd (nd (lf 1705) (lf (-1705))) (nd (lf 1271) (lf (-1271)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 2089) (lf (-2089))) (nd (lf 3571) (lf (-3571))))
              (nd (nd (lf 263) (lf (-263))) (nd (lf 617) (lf (-617)))))
            (nd
              (nd (nd (lf 795) (lf (-795))) (nd (lf 1717) (lf (-1717))))
              (nd (nd (lf 2429) (lf (-2429))) (nd (lf 2043) (lf (-2043))))))
          (nd
            (nd
              (nd (nd (lf (-1165)) (lf 1165)) (nd (lf (-1363)) (lf 1363)))
              (nd (nd (lf 109) (lf (-109))) (nd (lf 1711) (lf (-1711)))))
            (nd
              (nd (nd (lf 3597) (lf (-3597))) (nd (lf (-477)) (lf 477)))
              (nd (nd (lf 19) (lf (-19))) (nd (lf (-1123)) (lf 1123))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1707) (lf (-1707))) (nd (lf 1933) (lf (-1933))))
              (nd (nd (lf 3597) (lf (-3597))) (nd (lf 495) (lf (-495)))))
            (nd
              (nd (nd (lf 969) (lf (-969))) (nd (lf (-1205)) (lf 1205)))
              (nd (nd (lf (-1305)) (lf 1305)) (nd (lf 21) (lf (-21))))))
          (nd
            (nd
              (nd (nd (lf 1741) (lf (-1741))) (nd (lf (-613)) (lf 613)))
              (nd (nd (lf 739) (lf (-739))) (nd (lf (-1183)) (lf 1183))))
            (nd
              (nd (nd (lf 1031) (lf (-1031))) (nd (lf 617) (lf (-617))))
              (nd (nd (lf 1881) (lf (-1881))) (nd (lf (-3057)) (lf 3057))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 1801) (lf (-1801))) (nd (lf (-857)) (lf 857)))
              (nd (nd (lf 795) (lf (-795))) (nd (lf (-1183)) (lf 1183))))
            (nd
              (nd (nd (lf (-2969)) (lf 2969)) (nd (lf (-139)) (lf 139)))
              (nd (nd (lf 325) (lf (-325))) (nd (lf (-977)) (lf 977)))))
          (nd
            (nd
              (nd (nd (lf (-2081)) (lf 2081)) (nd (lf 633) (lf (-633))))
              (nd (nd (lf (-2219)) (lf 2219)) (nd (lf 1831) (lf (-1831)))))
            (nd
              (nd (nd (lf 969) (lf (-969))) (nd (lf 1711) (lf (-1711))))
              (nd (nd (lf 315) (lf (-315))) (nd (lf 765) (lf (-765))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-459)) (lf 459)) (nd (lf 599) (lf (-599))))
              (nd (nd (lf (-1165)) (lf 1165)) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf (-2081)) (lf 2081)) (nd (lf 489) (lf (-489))))
              (nd (nd (lf 3653) (lf (-3653))) (nd (lf (-2549)) (lf 2549)))))
          (nd
            (nd
              (nd (nd (lf 4447) (lf (-4447))) (nd (lf (-367)) (lf 367)))
              (nd (nd (lf (-651)) (lf 651)) (nd (lf (-977)) (lf 977))))
            (nd
              (nd (nd (lf 1741) (lf (-1741))) (nd (lf 2043) (lf (-2043))))
              (nd (nd (lf (-2897)) (lf 2897)) (nd (lf 1457) (lf (-1457)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-985)) (lf 985)) (nd (lf 1221) (lf (-1221))))
              (nd (nd (lf 2089) (lf (-2089))) (nd (lf (-3057)) (lf 3057))))
            (nd
              (nd (nd (lf 1801) (lf (-1801))) (nd (lf 1271) (lf (-1271))))
              (nd (nd (lf (-1401)) (lf 1401)) (nd (lf 1457) (lf (-1457))))))
          (nd
            (nd
              (nd (nd (lf (-459)) (lf 459)) (nd (lf (-821)) (lf 821)))
              (nd (nd (lf (-1209)) (lf 1209)) (nd (lf 765) (lf (-765)))))
            (nd
              (nd (nd (lf 1707) (lf (-1707))) (nd (lf (-1123)) (lf 1123)))
              (nd (nd (lf 957) (lf (-957))) (nd (lf 4699) (lf (-4699))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec8_1 : BinTree :=
  nd (nd binVec8_1_q0 binVec8_1_q1) (nd binVec8_1_q2 binVec8_1_q3)

/-- Step-8 checkpoint pair $(u_9, u_8)$ as `BinTree`s. -/
def binPair8 : BinTree × BinTree := (binVec8_0, binVec8_1)

theorem binStep_4_8 : binIter 4 binPair4 = binPair8 := rfl

theorem binIter_12 : binIter 12 binPair0 = binIter 4 binPair8 := by
  rw [show (12 : ℕ) = 4 + (4 + 4) from rfl, binIter_add, binIter_add, binStep_0_4, binStep_4_8]

end Papers.arxiv_2610_30662

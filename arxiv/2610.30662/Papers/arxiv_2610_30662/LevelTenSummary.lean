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

public import Papers.arxiv_2610_30662.LevelTenCheckpoints

/-!
# Level-10 Vector $u_{13}$ and Exact Moment Summary

This module verifies `binVec13` as the step-12 output of the level-10 recursion and evaluates the
exact moments and sums (`binLevelTenSummary_eq`) for Section 5 (`\ref{thm:aleshin-nonramanujan}`)
of Kharlampovich and Vdovina (`arXiv:2610.30662`).
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

/-- Level-10 recursion checkpoint subtree. -/
def binVec13_q0 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-473766)) (lf 473766)) (nd (lf (-53786)) (lf 53786)))
              (nd (nd (lf 29014) (lf (-29014))) (nd (lf (-28682)) (lf 28682))))
            (nd
              (nd (nd (lf (-118722)) (lf 118722)) (nd (lf 86698) (lf (-86698))))
              (nd (nd (lf 148134) (lf (-148134))) (nd (lf 10242) (lf (-10242))))))
          (nd
            (nd
              (nd (nd (lf (-103170)) (lf 103170)) (nd (lf 230062) (lf (-230062))))
              (nd (nd (lf (-93174)) (lf 93174)) (nd (lf (-144954)) (lf 144954))))
            (nd
              (nd (nd (lf 213738) (lf (-213738))) (nd (lf (-219838)) (lf 219838)))
              (nd (nd (lf 23542) (lf (-23542))) (nd (lf 93258) (lf (-93258)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-103170)) (lf 103170)) (nd (lf 283438) (lf (-283438))))
              (nd (nd (lf (-57614)) (lf 57614)) (nd (lf (-106698)) (lf 106698))))
            (nd
              (nd (nd (lf 149602) (lf (-149602))) (nd (lf (-146170)) (lf 146170)))
              (nd (nd (lf (-15902)) (lf 15902)) (nd (lf (-300910)) (lf 300910)))))
          (nd
            (nd
              (nd (nd (lf 207502) (lf (-207502))) (nd (lf (-363854)) (lf 363854)))
              (nd (nd (lf 16034) (lf (-16034))) (nd (lf 58862) (lf (-58862)))))
            (nd
              (nd (nd (lf (-102758)) (lf 102758)) (nd (lf 66150) (lf (-66150))))
              (nd (nd (lf (-139074)) (lf 139074)) (nd (lf 10242) (lf (-10242))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-118722)) (lf 118722)) (nd (lf 149498) (lf (-149498))))
              (nd (nd (lf (-135710)) (lf 135710)) (nd (lf 45282) (lf (-45282)))))
            (nd
              (nd (nd (lf (-397302)) (lf 397302)) (nd (lf 238246) (lf (-238246))))
              (nd (nd (lf (-30630)) (lf 30630)) (nd (lf 58862) (lf (-58862))))))
          (nd
            (nd
              (nd (nd (lf 149602) (lf (-149602))) (nd (lf (-118726)) (lf 118726)))
              (nd (nd (lf (-21810)) (lf 21810)) (nd (lf 308042) (lf (-308042)))))
            (nd
              (nd (nd (lf 266310) (lf (-266310))) (nd (lf (-49658)) (lf 49658)))
              (nd (nd (lf 86938) (lf (-86938))) (nd (lf (-144954)) (lf 144954))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 213738) (lf (-213738))) (nd (lf (-233886)) (lf 233886)))
              (nd (nd (lf 16518) (lf (-16518))) (nd (lf (-279758)) (lf 279758))))
            (nd
              (nd (nd (lf 266310) (lf (-266310))) (nd (lf (-102710)) (lf 102710)))
              (nd (nd (lf 49294) (lf (-49294))) (nd (lf (-106698)) (lf 106698)))))
          (nd
            (nd
              (nd (nd (lf (-102758)) (lf 102758)) (nd (lf 104246) (lf (-104246))))
              (nd (nd (lf 179430) (lf (-179430))) (nd (lf 45282) (lf (-45282)))))
            (nd
              (nd (nd (lf (-60906)) (lf 60906)) (nd (lf (-385638)) (lf 385638)))
              (nd (nd (lf (-45590)) (lf 45590)) (nd (lf (-28682)) (lf 28682))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 29014) (lf (-29014))) (nd (lf (-19190)) (lf 19190)))
              (nd (nd (lf 80502) (lf (-80502))) (nd (lf (-385638)) (lf 385638))))
            (nd
              (nd (nd (lf (-135710)) (lf 135710)) (nd (lf (-8890)) (lf 8890)))
              (nd (nd (lf 51286) (lf (-51286))) (nd (lf 66150) (lf (-66150))))))
          (nd
            (nd
              (nd (nd (lf (-57614)) (lf 57614)) (nd (lf (-176218)) (lf 176218)))
              (nd (nd (lf (-261542)) (lf 261542)) (nd (lf (-49658)) (lf 49658))))
            (nd
              (nd (nd (lf 16518) (lf (-16518))) (nd (lf (-219294)) (lf 219294)))
              (nd (nd (lf (-145974)) (lf 145974)) (nd (lf (-219838)) (lf 219838))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-93174)) (lf 93174)) (nd (lf (-115822)) (lf 115822)))
              (nd (nd (lf (-261542)) (lf 261542)) (nd (lf (-102710)) (lf 102710))))
            (nd
              (nd (nd (lf (-21810)) (lf 21810)) (nd (lf 367634) (lf (-367634))))
              (nd (nd (lf (-131710)) (lf 131710)) (nd (lf (-146170)) (lf 146170)))))
          (nd
            (nd
              (nd (nd (lf 16034) (lf (-16034))) (nd (lf 47946) (lf (-47946))))
              (nd (nd (lf 296866) (lf (-296866))) (nd (lf 238246) (lf (-238246)))))
            (nd
              (nd (nd (lf 179430) (lf (-179430))) (nd (lf (-8890)) (lf 8890)))
              (nd (nd (lf 106050) (lf (-106050))) (nd (lf 86698) (lf (-86698))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 148134) (lf (-148134))) (nd (lf (-9002)) (lf 9002)))
              (nd (nd (lf 51286) (lf (-51286))) (nd (lf 104246) (lf (-104246)))))
            (nd
              (nd (nd (lf (-30630)) (lf 30630)) (nd (lf 47946) (lf (-47946))))
              (nd (nd (lf (-257246)) (lf 257246)) (nd (lf (-363854)) (lf 363854)))))
          (nd
            (nd
              (nd (nd (lf (-15902)) (lf 15902)) (nd (lf (-300846)) (lf 300846)))
              (nd (nd (lf (-131710)) (lf 131710)) (nd (lf (-118726)) (lf 118726))))
            (nd
              (nd (nd (lf 49294) (lf (-49294))) (nd (lf (-176218)) (lf 176218)))
              (nd (nd (lf 150942) (lf (-150942))) (nd (lf 230062) (lf (-230062)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 23542) (lf (-23542))) (nd (lf 192186) (lf (-192186))))
              (nd (nd (lf (-145974)) (lf 145974)) (nd (lf (-233886)) (lf 233886))))
            (nd
              (nd (nd (lf 86938) (lf (-86938))) (nd (lf (-115822)) (lf 115822)))
              (nd (nd (lf 150942) (lf (-150942))) (nd (lf 283438) (lf (-283438))))))
          (nd
            (nd
              (nd (nd (lf (-139074)) (lf 139074)) (nd (lf (-9002)) (lf 9002)))
              (nd (nd (lf 106050) (lf (-106050))) (nd (lf 149498) (lf (-149498)))))
            (nd
              (nd (nd (lf (-45590)) (lf 45590)) (nd (lf (-19190)) (lf 19190)))
              (nd (nd (lf 387858) (lf (-387858))) (nd (lf (-53786)) (lf 53786)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec13_q1 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-53786)) (lf 53786)) (nd (lf 387858) (lf (-387858))))
              (nd (nd (lf (-19190)) (lf 19190)) (nd (lf (-45590)) (lf 45590))))
            (nd
              (nd (nd (lf 149498) (lf (-149498))) (nd (lf 106050) (lf (-106050))))
              (nd (nd (lf (-9002)) (lf 9002)) (nd (lf (-139074)) (lf 139074)))))
          (nd
            (nd
              (nd (nd (lf 283438) (lf (-283438))) (nd (lf 150942) (lf (-150942))))
              (nd (nd (lf (-115822)) (lf 115822)) (nd (lf 86938) (lf (-86938)))))
            (nd
              (nd (nd (lf (-233886)) (lf 233886)) (nd (lf (-145974)) (lf 145974)))
              (nd (nd (lf 192186) (lf (-192186))) (nd (lf 23542) (lf (-23542)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 230062) (lf (-230062))) (nd (lf 150942) (lf (-150942))))
              (nd (nd (lf (-176218)) (lf 176218)) (nd (lf 49294) (lf (-49294)))))
            (nd
              (nd (nd (lf (-118726)) (lf 118726)) (nd (lf (-131710)) (lf 131710)))
              (nd (nd (lf (-300846)) (lf 300846)) (nd (lf (-15902)) (lf 15902)))))
          (nd
            (nd
              (nd (nd (lf (-363854)) (lf 363854)) (nd (lf (-257246)) (lf 257246)))
              (nd (nd (lf 47946) (lf (-47946))) (nd (lf (-30630)) (lf 30630))))
            (nd
              (nd (nd (lf 104246) (lf (-104246))) (nd (lf 51286) (lf (-51286))))
              (nd (nd (lf (-9002)) (lf 9002)) (nd (lf 148134) (lf (-148134))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 86698) (lf (-86698))) (nd (lf 106050) (lf (-106050))))
              (nd (nd (lf (-8890)) (lf 8890)) (nd (lf 179430) (lf (-179430)))))
            (nd
              (nd (nd (lf 238246) (lf (-238246))) (nd (lf 296866) (lf (-296866))))
              (nd (nd (lf 47946) (lf (-47946))) (nd (lf 16034) (lf (-16034))))))
          (nd
            (nd
              (nd (nd (lf (-146170)) (lf 146170)) (nd (lf (-131710)) (lf 131710)))
              (nd (nd (lf 367634) (lf (-367634))) (nd (lf (-21810)) (lf 21810))))
            (nd
              (nd (nd (lf (-102710)) (lf 102710)) (nd (lf (-261542)) (lf 261542)))
              (nd (nd (lf (-115822)) (lf 115822)) (nd (lf (-93174)) (lf 93174))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-219838)) (lf 219838)) (nd (lf (-145974)) (lf 145974)))
              (nd (nd (lf (-219294)) (lf 219294)) (nd (lf 16518) (lf (-16518)))))
            (nd
              (nd (nd (lf (-49658)) (lf 49658)) (nd (lf (-261542)) (lf 261542)))
              (nd (nd (lf (-176218)) (lf 176218)) (nd (lf (-57614)) (lf 57614)))))
          (nd
            (nd
              (nd (nd (lf 66150) (lf (-66150))) (nd (lf 51286) (lf (-51286))))
              (nd (nd (lf (-8890)) (lf 8890)) (nd (lf (-135710)) (lf 135710))))
            (nd
              (nd (nd (lf (-385638)) (lf 385638)) (nd (lf 80502) (lf (-80502))))
              (nd (nd (lf (-19190)) (lf 19190)) (nd (lf 29014) (lf (-29014)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-28682)) (lf 28682)) (nd (lf (-45590)) (lf 45590)))
              (nd (nd (lf (-385638)) (lf 385638)) (nd (lf (-60906)) (lf 60906))))
            (nd
              (nd (nd (lf 45282) (lf (-45282))) (nd (lf 179430) (lf (-179430))))
              (nd (nd (lf 104246) (lf (-104246))) (nd (lf (-102758)) (lf 102758)))))
          (nd
            (nd
              (nd (nd (lf (-106698)) (lf 106698)) (nd (lf 49294) (lf (-49294))))
              (nd (nd (lf (-102710)) (lf 102710)) (nd (lf 266310) (lf (-266310)))))
            (nd
              (nd (nd (lf (-279758)) (lf 279758)) (nd (lf 16518) (lf (-16518))))
              (nd (nd (lf (-233886)) (lf 233886)) (nd (lf 213738) (lf (-213738)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-144954)) (lf 144954)) (nd (lf 86938) (lf (-86938))))
              (nd (nd (lf (-49658)) (lf 49658)) (nd (lf 266310) (lf (-266310)))))
            (nd
              (nd (nd (lf 308042) (lf (-308042))) (nd (lf (-21810)) (lf 21810)))
              (nd (nd (lf (-118726)) (lf 118726)) (nd (lf 149602) (lf (-149602))))))
          (nd
            (nd
              (nd (nd (lf 58862) (lf (-58862))) (nd (lf (-30630)) (lf 30630)))
              (nd (nd (lf 238246) (lf (-238246))) (nd (lf (-397302)) (lf 397302))))
            (nd
              (nd (nd (lf 45282) (lf (-45282))) (nd (lf (-135710)) (lf 135710)))
              (nd (nd (lf 149498) (lf (-149498))) (nd (lf (-118722)) (lf 118722)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 10242) (lf (-10242))) (nd (lf (-139074)) (lf 139074)))
              (nd (nd (lf 66150) (lf (-66150))) (nd (lf (-102758)) (lf 102758))))
            (nd
              (nd (nd (lf 58862) (lf (-58862))) (nd (lf 16034) (lf (-16034))))
              (nd (nd (lf (-363854)) (lf 363854)) (nd (lf 207502) (lf (-207502))))))
          (nd
            (nd
              (nd (nd (lf (-300910)) (lf 300910)) (nd (lf (-15902)) (lf 15902)))
              (nd (nd (lf (-146170)) (lf 146170)) (nd (lf 149602) (lf (-149602)))))
            (nd
              (nd (nd (lf (-106698)) (lf 106698)) (nd (lf (-57614)) (lf 57614)))
              (nd (nd (lf 283438) (lf (-283438))) (nd (lf (-103170)) (lf 103170))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 93258) (lf (-93258))) (nd (lf 23542) (lf (-23542))))
              (nd (nd (lf (-219838)) (lf 219838)) (nd (lf 213738) (lf (-213738)))))
            (nd
              (nd (nd (lf (-144954)) (lf 144954)) (nd (lf (-93174)) (lf 93174)))
              (nd (nd (lf 230062) (lf (-230062))) (nd (lf (-103170)) (lf 103170)))))
          (nd
            (nd
              (nd (nd (lf 10242) (lf (-10242))) (nd (lf 148134) (lf (-148134))))
              (nd (nd (lf 86698) (lf (-86698))) (nd (lf (-118722)) (lf 118722))))
            (nd
              (nd (nd (lf (-28682)) (lf 28682)) (nd (lf 29014) (lf (-29014))))
              (nd (nd (lf (-53786)) (lf 53786)) (nd (lf (-473766)) (lf 473766)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec13_q2 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 473766) (lf (-473766))) (nd (lf 53786) (lf (-53786))))
              (nd (nd (lf (-29014)) (lf 29014)) (nd (lf 28682) (lf (-28682)))))
            (nd
              (nd (nd (lf 118722) (lf (-118722))) (nd (lf (-86698)) (lf 86698)))
              (nd (nd (lf (-148134)) (lf 148134)) (nd (lf (-10242)) (lf 10242)))))
          (nd
            (nd
              (nd (nd (lf 103170) (lf (-103170))) (nd (lf (-230062)) (lf 230062)))
              (nd (nd (lf 93174) (lf (-93174))) (nd (lf 144954) (lf (-144954)))))
            (nd
              (nd (nd (lf (-213738)) (lf 213738)) (nd (lf 219838) (lf (-219838))))
              (nd (nd (lf (-23542)) (lf 23542)) (nd (lf (-93258)) (lf 93258))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 103170) (lf (-103170))) (nd (lf (-283438)) (lf 283438)))
              (nd (nd (lf 57614) (lf (-57614))) (nd (lf 106698) (lf (-106698)))))
            (nd
              (nd (nd (lf (-149602)) (lf 149602)) (nd (lf 146170) (lf (-146170))))
              (nd (nd (lf 15902) (lf (-15902))) (nd (lf 300910) (lf (-300910))))))
          (nd
            (nd
              (nd (nd (lf (-207502)) (lf 207502)) (nd (lf 363854) (lf (-363854))))
              (nd (nd (lf (-16034)) (lf 16034)) (nd (lf (-58862)) (lf 58862))))
            (nd
              (nd (nd (lf 102758) (lf (-102758))) (nd (lf (-66150)) (lf 66150)))
              (nd (nd (lf 139074) (lf (-139074))) (nd (lf (-10242)) (lf 10242)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 118722) (lf (-118722))) (nd (lf (-149498)) (lf 149498)))
              (nd (nd (lf 135710) (lf (-135710))) (nd (lf (-45282)) (lf 45282))))
            (nd
              (nd (nd (lf 397302) (lf (-397302))) (nd (lf (-238246)) (lf 238246)))
              (nd (nd (lf 30630) (lf (-30630))) (nd (lf (-58862)) (lf 58862)))))
          (nd
            (nd
              (nd (nd (lf (-149602)) (lf 149602)) (nd (lf 118726) (lf (-118726))))
              (nd (nd (lf 21810) (lf (-21810))) (nd (lf (-308042)) (lf 308042))))
            (nd
              (nd (nd (lf (-266310)) (lf 266310)) (nd (lf 49658) (lf (-49658))))
              (nd (nd (lf (-86938)) (lf 86938)) (nd (lf 144954) (lf (-144954)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-213738)) (lf 213738)) (nd (lf 233886) (lf (-233886))))
              (nd (nd (lf (-16518)) (lf 16518)) (nd (lf 279758) (lf (-279758)))))
            (nd
              (nd (nd (lf (-266310)) (lf 266310)) (nd (lf 102710) (lf (-102710))))
              (nd (nd (lf (-49294)) (lf 49294)) (nd (lf 106698) (lf (-106698))))))
          (nd
            (nd
              (nd (nd (lf 102758) (lf (-102758))) (nd (lf (-104246)) (lf 104246)))
              (nd (nd (lf (-179430)) (lf 179430)) (nd (lf (-45282)) (lf 45282))))
            (nd
              (nd (nd (lf 60906) (lf (-60906))) (nd (lf 385638) (lf (-385638))))
              (nd (nd (lf 45590) (lf (-45590))) (nd (lf 28682) (lf (-28682)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-29014)) (lf 29014)) (nd (lf 19190) (lf (-19190))))
              (nd (nd (lf (-80502)) (lf 80502)) (nd (lf 385638) (lf (-385638)))))
            (nd
              (nd (nd (lf 135710) (lf (-135710))) (nd (lf 8890) (lf (-8890))))
              (nd (nd (lf (-51286)) (lf 51286)) (nd (lf (-66150)) (lf 66150)))))
          (nd
            (nd
              (nd (nd (lf 57614) (lf (-57614))) (nd (lf 176218) (lf (-176218))))
              (nd (nd (lf 261542) (lf (-261542))) (nd (lf 49658) (lf (-49658)))))
            (nd
              (nd (nd (lf (-16518)) (lf 16518)) (nd (lf 219294) (lf (-219294))))
              (nd (nd (lf 145974) (lf (-145974))) (nd (lf 219838) (lf (-219838)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 93174) (lf (-93174))) (nd (lf 115822) (lf (-115822))))
              (nd (nd (lf 261542) (lf (-261542))) (nd (lf 102710) (lf (-102710)))))
            (nd
              (nd (nd (lf 21810) (lf (-21810))) (nd (lf (-367634)) (lf 367634)))
              (nd (nd (lf 131710) (lf (-131710))) (nd (lf 146170) (lf (-146170))))))
          (nd
            (nd
              (nd (nd (lf (-16034)) (lf 16034)) (nd (lf (-47946)) (lf 47946)))
              (nd (nd (lf (-296866)) (lf 296866)) (nd (lf (-238246)) (lf 238246))))
            (nd
              (nd (nd (lf (-179430)) (lf 179430)) (nd (lf 8890) (lf (-8890))))
              (nd (nd (lf (-106050)) (lf 106050)) (nd (lf (-86698)) (lf 86698)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-148134)) (lf 148134)) (nd (lf 9002) (lf (-9002))))
              (nd (nd (lf (-51286)) (lf 51286)) (nd (lf (-104246)) (lf 104246))))
            (nd
              (nd (nd (lf 30630) (lf (-30630))) (nd (lf (-47946)) (lf 47946)))
              (nd (nd (lf 257246) (lf (-257246))) (nd (lf 363854) (lf (-363854))))))
          (nd
            (nd
              (nd (nd (lf 15902) (lf (-15902))) (nd (lf 300846) (lf (-300846))))
              (nd (nd (lf 131710) (lf (-131710))) (nd (lf 118726) (lf (-118726)))))
            (nd
              (nd (nd (lf (-49294)) (lf 49294)) (nd (lf 176218) (lf (-176218))))
              (nd (nd (lf (-150942)) (lf 150942)) (nd (lf (-230062)) (lf 230062))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-23542)) (lf 23542)) (nd (lf (-192186)) (lf 192186)))
              (nd (nd (lf 145974) (lf (-145974))) (nd (lf 233886) (lf (-233886)))))
            (nd
              (nd (nd (lf (-86938)) (lf 86938)) (nd (lf 115822) (lf (-115822))))
              (nd (nd (lf (-150942)) (lf 150942)) (nd (lf (-283438)) (lf 283438)))))
          (nd
            (nd
              (nd (nd (lf 139074) (lf (-139074))) (nd (lf 9002) (lf (-9002))))
              (nd (nd (lf (-106050)) (lf 106050)) (nd (lf (-149498)) (lf 149498))))
            (nd
              (nd (nd (lf 45590) (lf (-45590))) (nd (lf 19190) (lf (-19190))))
              (nd (nd (lf (-387858)) (lf 387858)) (nd (lf 53786) (lf (-53786))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec13_q3 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 53786) (lf (-53786))) (nd (lf (-387858)) (lf 387858)))
              (nd (nd (lf 19190) (lf (-19190))) (nd (lf 45590) (lf (-45590)))))
            (nd
              (nd (nd (lf (-149498)) (lf 149498)) (nd (lf (-106050)) (lf 106050)))
              (nd (nd (lf 9002) (lf (-9002))) (nd (lf 139074) (lf (-139074))))))
          (nd
            (nd
              (nd (nd (lf (-283438)) (lf 283438)) (nd (lf (-150942)) (lf 150942)))
              (nd (nd (lf 115822) (lf (-115822))) (nd (lf (-86938)) (lf 86938))))
            (nd
              (nd (nd (lf 233886) (lf (-233886))) (nd (lf 145974) (lf (-145974))))
              (nd (nd (lf (-192186)) (lf 192186)) (nd (lf (-23542)) (lf 23542))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-230062)) (lf 230062)) (nd (lf (-150942)) (lf 150942)))
              (nd (nd (lf 176218) (lf (-176218))) (nd (lf (-49294)) (lf 49294))))
            (nd
              (nd (nd (lf 118726) (lf (-118726))) (nd (lf 131710) (lf (-131710))))
              (nd (nd (lf 300846) (lf (-300846))) (nd (lf 15902) (lf (-15902))))))
          (nd
            (nd
              (nd (nd (lf 363854) (lf (-363854))) (nd (lf 257246) (lf (-257246))))
              (nd (nd (lf (-47946)) (lf 47946)) (nd (lf 30630) (lf (-30630)))))
            (nd
              (nd (nd (lf (-104246)) (lf 104246)) (nd (lf (-51286)) (lf 51286)))
              (nd (nd (lf 9002) (lf (-9002))) (nd (lf (-148134)) (lf 148134)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-86698)) (lf 86698)) (nd (lf (-106050)) (lf 106050)))
              (nd (nd (lf 8890) (lf (-8890))) (nd (lf (-179430)) (lf 179430))))
            (nd
              (nd (nd (lf (-238246)) (lf 238246)) (nd (lf (-296866)) (lf 296866)))
              (nd (nd (lf (-47946)) (lf 47946)) (nd (lf (-16034)) (lf 16034)))))
          (nd
            (nd
              (nd (nd (lf 146170) (lf (-146170))) (nd (lf 131710) (lf (-131710))))
              (nd (nd (lf (-367634)) (lf 367634)) (nd (lf 21810) (lf (-21810)))))
            (nd
              (nd (nd (lf 102710) (lf (-102710))) (nd (lf 261542) (lf (-261542))))
              (nd (nd (lf 115822) (lf (-115822))) (nd (lf 93174) (lf (-93174)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 219838) (lf (-219838))) (nd (lf 145974) (lf (-145974))))
              (nd (nd (lf 219294) (lf (-219294))) (nd (lf (-16518)) (lf 16518))))
            (nd
              (nd (nd (lf 49658) (lf (-49658))) (nd (lf 261542) (lf (-261542))))
              (nd (nd (lf 176218) (lf (-176218))) (nd (lf 57614) (lf (-57614))))))
          (nd
            (nd
              (nd (nd (lf (-66150)) (lf 66150)) (nd (lf (-51286)) (lf 51286)))
              (nd (nd (lf 8890) (lf (-8890))) (nd (lf 135710) (lf (-135710)))))
            (nd
              (nd (nd (lf 385638) (lf (-385638))) (nd (lf (-80502)) (lf 80502)))
              (nd (nd (lf 19190) (lf (-19190))) (nd (lf (-29014)) (lf 29014))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 28682) (lf (-28682))) (nd (lf 45590) (lf (-45590))))
              (nd (nd (lf 385638) (lf (-385638))) (nd (lf 60906) (lf (-60906)))))
            (nd
              (nd (nd (lf (-45282)) (lf 45282)) (nd (lf (-179430)) (lf 179430)))
              (nd (nd (lf (-104246)) (lf 104246)) (nd (lf 102758) (lf (-102758))))))
          (nd
            (nd
              (nd (nd (lf 106698) (lf (-106698))) (nd (lf (-49294)) (lf 49294)))
              (nd (nd (lf 102710) (lf (-102710))) (nd (lf (-266310)) (lf 266310))))
            (nd
              (nd (nd (lf 279758) (lf (-279758))) (nd (lf (-16518)) (lf 16518)))
              (nd (nd (lf 233886) (lf (-233886))) (nd (lf (-213738)) (lf 213738))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 144954) (lf (-144954))) (nd (lf (-86938)) (lf 86938)))
              (nd (nd (lf 49658) (lf (-49658))) (nd (lf (-266310)) (lf 266310))))
            (nd
              (nd (nd (lf (-308042)) (lf 308042)) (nd (lf 21810) (lf (-21810))))
              (nd (nd (lf 118726) (lf (-118726))) (nd (lf (-149602)) (lf 149602)))))
          (nd
            (nd
              (nd (nd (lf (-58862)) (lf 58862)) (nd (lf 30630) (lf (-30630))))
              (nd (nd (lf (-238246)) (lf 238246)) (nd (lf 397302) (lf (-397302)))))
            (nd
              (nd (nd (lf (-45282)) (lf 45282)) (nd (lf 135710) (lf (-135710))))
              (nd (nd (lf (-149498)) (lf 149498)) (nd (lf 118722) (lf (-118722))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-10242)) (lf 10242)) (nd (lf 139074) (lf (-139074))))
              (nd (nd (lf (-66150)) (lf 66150)) (nd (lf 102758) (lf (-102758)))))
            (nd
              (nd (nd (lf (-58862)) (lf 58862)) (nd (lf (-16034)) (lf 16034)))
              (nd (nd (lf 363854) (lf (-363854))) (nd (lf (-207502)) (lf 207502)))))
          (nd
            (nd
              (nd (nd (lf 300910) (lf (-300910))) (nd (lf 15902) (lf (-15902))))
              (nd (nd (lf 146170) (lf (-146170))) (nd (lf (-149602)) (lf 149602))))
            (nd
              (nd (nd (lf 106698) (lf (-106698))) (nd (lf 57614) (lf (-57614))))
              (nd (nd (lf (-283438)) (lf 283438)) (nd (lf 103170) (lf (-103170)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-93258)) (lf 93258)) (nd (lf (-23542)) (lf 23542)))
              (nd (nd (lf 219838) (lf (-219838))) (nd (lf (-213738)) (lf 213738))))
            (nd
              (nd (nd (lf 144954) (lf (-144954))) (nd (lf 93174) (lf (-93174))))
              (nd (nd (lf (-230062)) (lf 230062)) (nd (lf 103170) (lf (-103170))))))
          (nd
            (nd
              (nd (nd (lf (-10242)) (lf 10242)) (nd (lf (-148134)) (lf 148134)))
              (nd (nd (lf (-86698)) (lf 86698)) (nd (lf 118722) (lf (-118722)))))
            (nd
              (nd (nd (lf 28682) (lf (-28682))) (nd (lf (-29014)) (lf 29014)))
              (nd (nd (lf 53786) (lf (-53786))) (nd (lf 473766) (lf (-473766))))))))))

/-- Level-10 vector $u_{13}$ as a `BinTree`. -/
def binVec13 : BinTree :=
  nd (nd binVec13_q0 binVec13_q1) (nd binVec13_q2 binVec13_q3)

theorem binIter_4_pair8_fst : (binIter 4 binPair8).1 = binVec13 := rfl

/-- Combined tuple of moments and sums evaluated via non-indexed `BinTree` reduction. -/
def binLevelTenSummary : Int × Int × Int × Int × Int × Int :=
  let u13 := binVec13.force
  let ku13 := u13.applyK.force
  let k2u13 := ku13.applyK.force
  (u13.dot u13,
   u13.dot ku13,
   ku13.dot ku13,
   ku13.dot k2u13,
   u13.sum,
   ku13.sum)

theorem binLevelTenSummary_def :
    binLevelTenSummary =
      let u13 := binVec13.force
      let ku13 := u13.applyK.force
      let k2u13 := ku13.applyK.force
      (u13.dot u13,
       u13.dot ku13,
       ku13.dot ku13,
       ku13.dot k2u13,
       u13.sum,
       ku13.sum) := rfl

theorem binLevelTenSummary_eq :
    binLevelTenSummary =
      (29696431560960, 122512824426880, 590091378026240, 2475085119410944, 0, 0) := rfl

end Papers.arxiv_2610_30662

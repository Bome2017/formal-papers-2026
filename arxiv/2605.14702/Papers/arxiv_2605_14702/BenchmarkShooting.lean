module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.BenchmarkExpBase
public import Papers.arxiv_2605_14702.LinearBVP

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stepped Matrix-Exponential Shooting Certificates for the Benchmark Hopf Mode

This module proves shooting invertibility ($S_{1,0}(i\omega_c) \neq 0$ and $\det S(3i\omega_c) \neq
0$) uniformly over the Brouwer enclosure box around $(\tilde{\mathcal{F}}_c, \omega_c)$ using
verified stepped scaling-and-squaring $4 \times 4$ matrix-exponential ball arithmetic under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.benchmark_shooting_certified`: kernel-certified shooting matrix
  conditions $S_{1,0}(i\omega_c) \neq 0$ and $\det S(3i\omega_c) \neq 0$ on the Brouwer box.

## Source correspondence

* Sections III–V (`eq:tiplinear`, `eq:stuart_landau`), Appendix B.3–B.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Stepped Matrix-Exponential Shooting Certificates -/

private def mkMat4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : CBall) : Mat4Ball
  | ⟨0, _⟩, ⟨0, _⟩ => a00 | ⟨0, _⟩, ⟨1, _⟩ => a01
  | ⟨0, _⟩, ⟨2, _⟩ => a02 | ⟨0, _⟩, ⟨3, _⟩ => a03
  | ⟨1, _⟩, ⟨0, _⟩ => a10 | ⟨1, _⟩, ⟨1, _⟩ => a11
  | ⟨1, _⟩, ⟨2, _⟩ => a12 | ⟨1, _⟩, ⟨3, _⟩ => a13
  | ⟨2, _⟩, ⟨0, _⟩ => a20 | ⟨2, _⟩, ⟨1, _⟩ => a21
  | ⟨2, _⟩, ⟨2, _⟩ => a22 | ⟨2, _⟩, ⟨3, _⟩ => a23
  | ⟨3, _⟩, ⟨0, _⟩ => a30 | ⟨3, _⟩, ⟨1, _⟩ => a31
  | ⟨3, _⟩, ⟨2, _⟩ => a32 | ⟨3, _⟩, ⟨3, _⟩ => a33

private def mat4Beq (A B : Mat4Ball) : Bool :=
  (A 0 0 == B 0 0) && (A 0 1 == B 0 1) && (A 0 2 == B 0 2) && (A 0 3 == B 0 3) &&
  (A 1 0 == B 1 0) && (A 1 1 == B 1 1) && (A 1 2 == B 1 2) && (A 1 3 == B 1 3) &&
  (A 2 0 == B 2 0) && (A 2 1 == B 2 1) && (A 2 2 == B 2 2) && (A 2 3 == B 2 3) &&
  (A 3 0 == B 3 0) && (A 3 1 == B 3 1) && (A 3 2 == B 3 2) && (A 3 3 == B 3 3)

private theorem mat4Eq_of_beq {A B : Mat4Ball} (h : mat4Beq A B = true) : A = B := by
  funext i j
  simp only [mat4Beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩
  fin_cases i <;> fin_cases j <;> assumption

private def shootMatBall (m : ℕ) : Mat4Ball :=
  let muB := (wcBall.scaleNat m).mulI
  let r10 := muB.divNat 20
  let r32 := (nuBall.scaleNat 20).add (muB.divNat 20)
  fun i j ↦ match i.1, j.1 with
    | 0, 1 => CBall.one
    | 1, 0 => r10
    | 1, 3 => CBall.one
    | 2, 3 => CBall.one
    | 3, 1 => CBall.ofInt (-20)
    | 3, 2 => r32
    | _, _ => CBall.zero

private def s1B : Mat4Ball := mkMat4
  ⟨0, 0, 1⟩ ⟨2147483648, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨0, 0, 1⟩
  ⟨0, 7542304924, 109⟩ ⟨0, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨2147483648, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨0, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨2147483648, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨-42949672960, 0, 1⟩
  ⟨4413125927, 7542304924, 2256⟩ ⟨0, 0, 1⟩
private def s1P2 : Mat4Ball := mkMat4
  ⟨0, 14731064, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨4194304, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-83886080, 14731064, 8⟩
  ⟨8619387, 14731064, 12⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-83886080, 0, 8⟩
  ⟨8619387, 14731064, 12⟩ ⟨0, 0, 8⟩
  ⟨0, -294621286, 12⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-75266693, 14731064, 12⟩
private def s1P3 : Mat4Ball := mkMat4
  ⟨0, 0, 8⟩ ⟨-163840, 28772, 8⟩
  ⟨16835, 28772, 8⟩ ⟨0, 0, 8⟩
  ⟨-101050, -575432, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-147005, 57544, 8⟩
  ⟨0, -575432, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-147005, 28772, 8⟩
  ⟨0, 0, 8⟩ ⟨2940105, -1150864, 8⟩
  ⟨-403150, -457180, 8⟩ ⟨0, 0, 8⟩
private def s1P4 : Mat4Ball := mkMat4
  ⟨-197, -1124, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-287, 112, 8⟩
  ⟨0, 0, 8⟩ ⟨5545, -3372, 8⟩
  ⟨-985, -777, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨5742, -2248, 8⟩
  ⟨-788, -893, 8⟩ ⟨0, 0, 8⟩
  ⟨7894, 20168, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨4955, -3141, 8⟩
private def s1P5 : Mat4Ball := mkMat4
  ⟨0, 0, 8⟩ ⟨11, -6, 8⟩
  ⟨-2, -2, 8⟩ ⟨0, 0, 8⟩
  ⟨23, 38, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨9, -9, 8⟩
  ⟨15, 39, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨9, -6, 8⟩
  ⟨0, 0, 8⟩ ⟨-179, 162, 8⟩
  ⟨41, 21, 8⟩ ⟨0, 0, 8⟩
private def s1M0 : Mat4Ball := mkMat4
  ⟨1099511627768, 7365485, 51⟩ ⟨2147456341, 4795, 51⟩
  ⟨2806, 4795, 51⟩ ⟨2097140, 5, 51⟩
  ⟨-16842, 7542209019, 159⟩ ⟨1099469684967, 7365392, 51⟩
  ⟨4309653, 7365500, 53⟩ ⟨2147459147, 9591, 51⟩
  ⟨0, -95905, 51⟩ ⟨-41942801, -94, 51⟩
  ⟨1099515937437, 7365495, 53⟩ ⟨2147459147, 4795, 51⟩
  ⟨329, -147309803, 53⟩ ⟨-42949182943, -191810, 51⟩
  ⟨4413058735, 7542228727, 2306⟩ ⟨1099473994636, 7365401, 53⟩
private def s1M1 : Mat4Ball := mkMat4
  ⟨1099511627645, 29461379, 110⟩ ⟨4294748844, 38360, 111⟩
  ⟨22446, 38362, 110⟩ ⟨8388416, 75, 109⟩
  ⟨-134728, 15083842616, 326⟩ ⟨1099343859313, 29459882, 111⟩
  ⟨17238118, 29461611, 117⟩ ⟨4294771291, 76724, 110⟩
  ⟨4, -767232, 110⟩ ⟨-167768332, -1499, 112⟩
  ⟨1099528866026, 29461534, 118⟩ ⟨4294771291, 38360, 110⟩
  ⟨5264, -589229127, 120⟩ ⟨-85895425825, -1534444, 113⟩
  ⟨8825714331, 15084000280, 4622⟩ ⟨1099361097693, 29460035, 119⟩
private def s1M2 : Mat4Ball := mkMat4
  ⟨1099511625672, 117836526, 230⟩ ⟨8588187055, 306840, 238⟩
  ⟨179554, 306885, 229⟩ ⟨33551369, 1200, 225⟩
  ⟨-1077674, 30163082079, 662⟩ ⟨1098840598282, 117812555, 240⟩
  ⟨68944592, 117840223, 262⟩ ⟨8588366611, 613730, 229⟩
  ⟨132, -6137606, 229⟩ ⟨-671027390, -23975, 241⟩
  ⟨1099580574474, 117838992, 264⟩ ⟨8588366618, 306843, 228⟩
  ⟨84205, -2356755169, 276⟩ ⟨-171767332234, -12274506, 253⟩
  ⟨17648203798, 30164343294, 9264⟩ ⟨1098909547081, 117815016, 274⟩
private def s1M3 : Mat4Ball := mkMat4
  ⟨1099511594111, 471202273, 479⟩ ⟨17165891123, 2453378, 521⟩
  ⟨1436038, 2454764, 476⟩ ⟨134168732, 19178, 461⟩
  ⟨-8616659, 60289346234, 1346⟩ ⟨1096828219459, 470818773, 535⟩
  ⟨275652343, 471261385, 617⟩ ⟨17167327164, 4908152, 477⟩
  ⟨4210, -49092790, 475⟩ ⟨-2683374651, -383507, 528⟩
  ⟨1099787313801, 471241684, 616⟩ ⟨17167327376, 2453499, 470⟩
  ⟨1346939, -9424439562, 678⟩ ⟨-343346543334, -98162850, 609⟩
  ⟨35270616631, 60299432566, 18591⟩ ⟨1097103939143, 470858174, 672⟩
private def s1M4 : Mat4Ball := mkMat4
  ⟨1099511089897, 1882508988, 1019⟩ ⟨34247984856, 19583913, 1209⟩
  ⟨11475716, 19628156, 1003⟩ ⟨536087288, 306535, 951⟩
  ⟨-68781835, 120284382674, 2766⟩ ⟨1088789344114, 1876378426, 1283⟩
  ⟨1100594553, 1883453948, 1590⟩ ⟨34259460577, 39212090, 1012⟩
  ⟨134620, -392484300, 1004⟩ ⟨-10721745783, -6130572, 1228⟩
  ⟨1100612761029, 1883138921, 1564⟩ ⟨34259467311, 19587847, 975⟩
  ⟨21531550, -37656480460, 1859⟩ ⟨-685189211652, -784241415, 1696⟩
  ⟨70335159938, 120364964321, 37449⟩ ⟨1089891015233, 1877008339, 1834⟩
private def s1M5 : Mat4Ball := mkMat4
  ⟨1099503072036, 7493312052, 2298⟩ ⟨67827716162, 155295157, 3089⟩
  ⟨91403519, 156707148, 2219⟩ ⟨2134965118, 4886808, 2004⟩
  ⟨-545421380, 238221752344, 5862⟩ ⟨1056803769645, 7395576168, 3470⟩
  ⟨4370236894, 7508380332, 4601⟩ ⟨67919119691, 312002350, 2267⟩
  ⟨4296709, -3131628777, 2271⟩ ⟨-42699302394, -97735888, 3173⟩
  ⟨1103890472138, 7503354542, 4464⟩ ⟨67919334533, 155420854, 2105⟩
  ⟨343264041, -149966757165, 5875⟩ ⟨-1358382394051, -6240046223, 5951⟩
  ⟨139029857019, 238862923892, 76188⟩ ⟨1061191169720, 7405618617, 5668⟩
private def s1M6 : Mat4Ball := mkMat4
  ⟨1099377935294, 29390625291, 5942⟩ ⟨130377066087, 1198789177, 9021⟩
  ⟨718465916, 1243512683, 5491⟩ ⟨8390878119, 77066183, 4442⟩
  ⟨-4210338818, 457905040976, 13500⟩ ⟨931560372820, 27849302177, 11114⟩
  ⟨16972769712, 29628474295, 14984⟩ ⟨131095532022, 2442301962, 5704⟩
  ⟨136083588, -24790628709, 6159⟩ ⟨-167817562487, -1541323051, 9696⟩
  ⟨1116621373648, 29548997963, 14516⟩ ⟨131102336218, 1202770416, 5087⟩
  ⟨5413372380, -589402033056, 22082⟩ ⟨-2621910640921, -48846037757, 27462⟩
  ⟨265193850470, 462924024775, 159442⟩ ⟨948803811125, 28007674769, 19749⟩
private def s1M7 : Mat4Ball := mkMat4
  ⟨1097570878911, 108552970182, 20125⟩ ⟨220647176881, 8254326730, 30694⟩
  ⟨5353015620, 9627880198, 16976⟩ ⟨31253184596, 1163184903, 11025⟩
  ⟨-28990511813, 774948061023, 38711⟩ ⟨472507186663, 85289273057, 44170⟩
  ⟨60140688222, 112156537113, 53791⟩ ⟨226000192525, 17882207160, 17553⟩
  ⟨4177928477, -190113029172, 24557⟩ ⟨-625063692309, -23263696747, 38721⟩
  ⟨1161796857808, 110943340577, 54500⟩ ⟨226209088999, 8376555510, 15989⟩
  ⟨81705812102, -2195323335448, 106474⟩ ⟨-4520003851578, -357644140715, 159138⟩
  ⟨435444833148, 811696387988, 362253⟩ ⟨536733165505, 87679643308, 76042⟩
private def s1M8 : Mat4Ball := mkMat4
  ⟨1079610794105, 308815927034, 100871⟩ ⟨182683608124, 30152471670, 121673⟩
  ⟨31823335793, 67344383889, 73197⟩ ⟨92493703379, 14613564129, 34046⟩
  ⟨-105900288700, 641613955029, 175891⟩ ⟨-770263274498, 16544645254, 216523⟩
  ⟨138751419395, 354883826025, 203985⟩ ⟨214506943877, 97496855986, 65561⟩
  ⟨112949695434, -1280798963261, 171011⟩ ⟨-1849874068952, -292271280456, 230215⟩
  ⟨1269687380202, 338847121278, 250958⟩ ⟨220154428806, 33456907654, 74581⟩
  ⟨1026503332137, -6497052637861, 729362⟩ ⟨-4290138879899, -1949937117748, 1002543⟩
  ⟨334916178423, 841972128967, 1000738⟩ ⟨-580186688240, 46575839329, 305713⟩
private def s1M9 : Mat4Ball := mkMat4
  ⟨1192564868470, 147095177649, 720174⟩ ⟨-328145088722, -280274585710, 684147⟩
  ⟨58631890263, 300687526974, 410333⟩ ⟨74578646953, 73068562030, 156149⟩
  ⟨984369025723, -1152497866374, 1429175⟩ ⟨-299008070940, -1314276064535, 1428252⟩
  ⟨-103367686057, 412089592612, 951167⟩ ⟨-269513198547, 20412941310, 317649⟩
  ⟨1747745726906, -4991115940284, 1941063⟩ ⟨-1491572940770, -1461371241187, 2064854⟩
  ⟨1345825620470, 297252672752, 1502131⟩ ⟨-182125912158, -229142855374, 489556⟩
  ⟨5132568771194, -5238641953154, 6660942⟩ ⟨5390263970958, -408258830164, 6695913⟩
  ⟨430513500003, -1110548824193, 4255725⟩ ⟨-145747318036, -1164118569098, 1456922⟩
private def s3B : Mat4Ball := mkMat4
  ⟨0, 0, 1⟩ ⟨1073741824, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨0, 0, 1⟩
  ⟨0, 11313457385, 163⟩ ⟨0, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨1073741824, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨0, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨1073741824, 0, 1⟩
  ⟨0, 0, 1⟩ ⟨-21474836480, 0, 1⟩
  ⟨2206562963, 11313457385, 1236⟩ ⟨0, 0, 1⟩
private def s3P2 : Mat4Ball := mkMat4
  ⟨0, 11048298, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨1048576, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-20971520, 11048298, 8⟩
  ⟨2154847, 11048298, 9⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-20971520, 0, 8⟩
  ⟨2154847, 11048298, 9⟩ ⟨0, 0, 8⟩
  ⟨0, -220965965, 11⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-18816673, 11048298, 9⟩
private def s3P3 : Mat4Ball := mkMat4
  ⟨0, 0, 8⟩ ⟨-20480, 10789, 8⟩
  ⟨2104, 10789, 8⟩ ⟨0, 0, 8⟩
  ⟨-113682, -215787, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-18376, 21578, 8⟩
  ⟨0, -215787, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-18376, 10789, 8⟩
  ⟨0, 0, 8⟩ ⟨367513, -431574, 8⟩
  ⟨-151444, -171442, 8⟩ ⟨0, 0, 8⟩
private def s3P4 : Mat4Ball := mkMat4
  ⟨-111, -211, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨-18, 22, 8⟩
  ⟨0, 0, 8⟩ ⟨248, -632, 8⟩
  ⟨-259, -146, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨359, -422, 8⟩
  ⟨-148, -168, 8⟩ ⟨0, 0, 8⟩
  ⟨4440, 3782, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨211, -589, 8⟩
private def s3P5 : Mat4Ball := mkMat4
  ⟨0, 0, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨0, 0, 8⟩
  ⟨7, 3, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨0, -1, 8⟩
  ⟨4, 4, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨0, 0, 8⟩
  ⟨0, 0, 8⟩ ⟨0, 16, 8⟩
  ⟨6, 1, 8⟩ ⟨0, 0, 8⟩
private def s3M0 : Mat4Ball := mkMat4
  ⟨1099511627771, 5524140, 16⟩ ⟨1073738411, 1798, 16⟩
  ⟨351, 1798, 16⟩ ⟨524287, 1, 16⟩
  ⟨-18947, 11313421421, 178⟩ ⟨1099501142026, 5524123, 16⟩
  ⟨1077413, 5524143, 17⟩ ⟨1073738761, 3596, 16⟩
  ⟨0, -35964, 16⟩ ⟨-10485745, -18, 16⟩
  ⟨1099512705194, 5524142, 17⟩ ⟨1073738761, 1798, 16⟩
  ⟨185, -110482824, 18⟩ ⟨-21474775228, -71929, 16⟩
  ⟨2206537722, 11313428811, 1251⟩ ⟨1099502219449, 5524124, 17⟩
private def s3M1 : Mat4Ball := mkMat4
  ⟨1099511627701, 22096455, 40⟩ ⟨2147456342, 14386, 40⟩
  ⟨2806, 14386, 40⟩ ⟨2097140, 15, 39⟩
  ⟨-151574, 22626627056, 364⟩ ⟨1099469684901, 22096176, 39⟩
  ⟨4309521, 22096500, 42⟩ ⟨2147459146, 28772, 40⟩
  ⟨0, -287714, 40⟩ ⟨-41942800, -282, 40⟩
  ⟨1099515937372, 22096484, 43⟩ ⟨2147459146, 14386, 40⟩
  ⟨2960, -441929407, 47⟩ ⟨-42949182943, -575428, 40⟩
  ⟨4412924002, 22626686180, 2510⟩ ⟨1099473994572, 22096202, 42⟩
private def s3M2 : Mat4Ball := mkMat4
  ⟨1099511626590, 88384136, 89⟩ ⟨4294748846, 115081, 89⟩
  ⟨22446, 115086, 88⟩ ⟨8388416, 226, 85⟩
  ⟨-1212550, 45251527835, 736⟩ ⟨1099343858260, 88379644, 87⟩
  ⟨17236013, 88384833, 96⟩ ⟨4294771287, 230168, 88⟩
  ⟨36, -2301695, 88⟩ ⟨-167768330, -4498, 89⟩
  ⟨1099528864975, 88384598, 99⟩ ⟨4294771288, 115082, 88⟩
  ⟨47365, -1767687378, 117⟩ ⟨-85895425779, -4603327, 90⟩
  ⟨8824636503, 45252000829, 5030⟩ ⟨1099361096644, 88380100, 97⟩
private def s3M3 : Mat4Ball := mkMat4
  ⟨1099511608827, 353509576, 192⟩ ⟨8588187034, 920522, 192⟩
  ⟨179506, 920654, 187⟩ ⟨33551369, 3599, 177⟩
  ⟨-9699070, 90489245950, 1486⟩ ⟨1098840581443, 353437659, 194⟩
  ⟨68910910, 353520669, 225⟩ ⟨8588366529, 1841178, 187⟩
  ⟨1182, -18412818, 187⟩ ⟨-671027385, -71929, 193⟩
  ⟨1099580557636, 353516966, 229⟩ ⟨8588366586, 920534, 184⟩
  ⟨757818, -7070265479, 306⟩ ⟨-171767330662, -36823510, 205⟩
  ⟨17639582239, 90493029600, 10082⟩ ⟨1098909530252, 353445037, 231⟩
private def s3M4 : Mat4Ball := mkMat4
  ⟨1099511324763, 1413606792, 420⟩ ⟨17165890292, 7360136, 421⟩
  ⟨1434364, 7364291, 399⟩ ⟨134168725, 57531, 364⟩
  ⟨-77549939, 180868029814, 3014⟩ ⟨1096827950252, 1412456286, 452⟩
  ⟨275113554, 1413784091, 567⟩ ⟨17167324634, 14724432, 399⟩
  ⟨37882, -147278366, 401⟩ ⟨-2683374513, -1150529, 425⟩
  ⟨1099787044454, 1413725007, 561⟩ ⟨17167326524, 7360506, 379⟩
  ⟨12122407, -28273317288, 888⟩ ⟨-343346492841, -294488526, 510⟩
  ⟨35201678164, 180898288822, 20246⟩ ⟨1097103669942, 1412574477, 595⟩
private def s3M5 : Mat4Ball := mkMat4
  ⟨1099506786803, 5647525481, 973⟩ ⟨34247958005, 58751737, 975⟩
  ⟨11421884, 58884447, 883⟩ ⟨536086866, 919595, 753⟩
  ⟨-619036463, 360852864844, 6199⟩ ⟨1088785049451, 5629133795, 1159⟩
  ⟨1091981070, 5650357423, 1595⟩ ⟨34259379845, 117636194, 889⟩
  ⟨1211559, -1177452501, 910⟩ ⟨-10721737355, -18391729, 991⟩
  ⟨1100608457099, 5649415242, 1516⟩ ⟨34259440415, 58763554, 790⟩
  ⟨193783832, -112969352725, 2908⟩ ⟨-685187597225, -2352723664, 1503⟩
  ⟨69784739433, 361094609757, 40882⟩ ⟨1089886719745, 5631023508, 1721⟩
private def s3M6 : Mat4Ball := mkMat4
  ⟨1099434626060, 22479842297, 2549⟩ ⟨67826863506, 465884648, 2497⟩
  ⟨89684383, 470118915, 2125⟩ ⟨2134938286, 14660377, 1597⟩
  ⟨-4908783644, 714656272506, 13265⟩ ⟨1056735860298, 22186635197, 3444⟩
  ⟨4232876417, 22524858277, 5093⟩ ⟨67916547800, 936003585, 2167⟩
  ⟨38670297, -9394835785, 2392⟩ ⟨-42698765761, -293207176, 2581⟩
  ⟨1103821971080, 22509969625, 4630⟩ ⟨67918481304, 466261765, 1726⟩
  ⟨3089370623, -449894617683, 10823⟩ ⟨-1358330956724, -18720071280, 5736⟩
  ⟨134661209552, 716579780298, 83923⟩ ⟨1061123205317, 22216762431, 5666⟩
private def s3M7 : Mat4Ball := mkMat4
  ⟨1098308412369, 88166020031, 8301⟩ ⟨130350692376, 3596264073, 7407⟩
  ⟨663971090, 3730217756, 5985⟩ ⟨8389183441, 231191852, 3615⟩
  ⟨-37891958832, 1373437235829, 31857⟩ ⟨930524743517, 83542183864, 12454⟩
  ⟨14804008208, 88867553337, 18455⟩ ⟨131014663294, 7326481884, 6212⟩
  ⟨1224732707, -74365484003, 8490⟩ ⟨-167783668831, -4623836275, 8116⟩
  ⟨1115548368221, 88641124164, 16106⟩ ⟨131075899926, 3608207616, 4341⟩
  ⟨48718949699, -1767848980609, 47531⟩ ⟨-2620293267528, -146529636921, 29308⟩
  ⟨231346043760, 1388493316433, 181640⟩ ⟨947764699379, 84017287823, 21218⟩
private def s3M8 : Mat4Ball := mkMat4
  ⟨1082048832047, 325321556488, 37164⟩ ⟨219915726592, 24751451640, 26784⟩
  ⟨3674654490, 28844223737, 21846⟩ ⟨31150330512, 3487935368, 9638⟩
  ⟨-260793134163, 2317137271077, 105509⟩ ⟨459042221806, 255562850646, 57614⟩
  ⟨27264056916, 335382563928, 76739⟩ ⟨223590380774, 53595675497, 22650⟩
  ⟨37591761408, -569552621176, 47475⟩ ⟨-623006610151, -69758705852, 35865⟩
  ⟨1146063443694, 332489339531, 65882⟩ ⟨225469968922, 25118044282, 15272⟩
  ⟨735011087252, -6564295608518, 279452⟩ ⟨-4471807619455, -1071913508994, 191784⟩
  ⟨198689996136, 2427277557786, 463897⟩ ⟨523056833568, 262730633452, 91165⟩
private def s3M9 : Mat4Ball := mkMat4
  ⟨920998585759, 913335159451, 248199⟩ ⟨171617746609, 89744880750, 128352⟩
  ⟨-13977879008, 197742008831, 114427⟩ ⟨87217784295, 43503905249, 36532⟩
  ⟨-945594990704, 1808246653331, 649304⟩ ⟨-823357100466, 43257056135, 347552⟩
  ⟨-279143494498, 1008369766319, 381018⟩ ⟨157639867185, 287486889678, 105527⟩
  ⟨1012393225825, -3757384226857, 465298⟩ ⟨-1744355686380, -870078102521, 271285⟩
  ⟨1100233043016, 1002736636153, 363108⟩ ⟨208259528972, 99617678073, 89619⟩
  ⟨9167559017660, -18379365776450, 2556517⟩ ⟨-3152797352259, -5749737795694, 1482014⟩
  ⟨-621641606291, 2399038507583, 1746591⟩ ⟨-644122642566, 132658533187, 460006⟩
private def s3M10 : Mat4Ball := mkMat4
  ⟨1834892361185, 869800422194, 2562796⟩ ⟨93220651985, -726211433429, 1044390⟩
  ⟨-640400836770, 639463192608, 896051⟩ ⟨-38846890975, 187855106643, 246657⟩
  ⟨7651710973196, 982217364790, 7567411⟩ ⟨2611830181688, -2887301710166, 3163668⟩
  ⟨-2059162457540, -23263065595, 2790051⟩ ⟨-547180184959, -86748240736, 741468⟩
  ⟨14741645130139, -9914071313726, 7952807⟩ ⟨776937816141, -3757102132415, 3546603⟩
  ⟨1755061151401, 1255846778550, 3257490⟩ ⟨189902072470, -582451805830, 868976⟩
  ⟨39586624946565, 8186188434717, 34966421⟩ ⟨10943603697217, 1734964805606, 14791977⟩
  ⟨6527243724275, 803947838203, 12653254⟩ ⟨2531998970931, -2501255350304, 3438505⟩

private theorem s1_ok :
    mat4Beq (Mat4Ball.matDivNat (shootMatBall 1) (2 ^ 9)) s1B = true ∧
    mat4Beq (Mat4Ball.matMul s1B s1B) s1P2 = true ∧
    mat4Beq (Mat4Ball.matMul s1P2 s1B) s1P3 = true ∧
    mat4Beq (Mat4Ball.matMul s1P2 s1P2) s1P4 = true ∧
    mat4Beq (Mat4Ball.matMul s1P4 s1B) s1P5 = true ∧
    mat4Beq (fun i j ↦
      let T := Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd
        (Mat4Ball.matAdd Mat4Ball.matId s1B) (Mat4Ball.matDivNat s1P2 2))
        (Mat4Ball.matDivNat s1P3 6)) (Mat4Ball.matDivNat s1P4 24))
        (Mat4Ball.matDivNat s1P5 120)
      ⟨(T i j).re, (T i j).im, (T i j).rad + CBall.tailBound6 s1B.opNormUb⟩) s1M0 = true ∧
    mat4Beq (Mat4Ball.matMul s1M0 s1M0) s1M1 = true ∧
    mat4Beq (Mat4Ball.matMul s1M1 s1M1) s1M2 = true ∧
    mat4Beq (Mat4Ball.matMul s1M2 s1M2) s1M3 = true ∧
    mat4Beq (Mat4Ball.matMul s1M3 s1M3) s1M4 = true ∧
    mat4Beq (Mat4Ball.matMul s1M4 s1M4) s1M5 = true ∧
    mat4Beq (Mat4Ball.matMul s1M5 s1M5) s1M6 = true ∧
    mat4Beq (Mat4Ball.matMul s1M6 s1M6) s1M7 = true ∧
    mat4Beq (Mat4Ball.matMul s1M7 s1M7) s1M8 = true ∧
    mat4Beq (Mat4Ball.matMul s1M8 s1M8) s1M9 = true := by
  decide

private theorem s3_ok :
    mat4Beq (Mat4Ball.matDivNat (shootMatBall 3) (2 ^ 10)) s3B = true ∧
    mat4Beq (Mat4Ball.matMul s3B s3B) s3P2 = true ∧
    mat4Beq (Mat4Ball.matMul s3P2 s3B) s3P3 = true ∧
    mat4Beq (Mat4Ball.matMul s3P2 s3P2) s3P4 = true ∧
    mat4Beq (Mat4Ball.matMul s3P4 s3B) s3P5 = true ∧
    mat4Beq (fun i j ↦
      let T := Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd
        (Mat4Ball.matAdd Mat4Ball.matId s3B) (Mat4Ball.matDivNat s3P2 2))
        (Mat4Ball.matDivNat s3P3 6)) (Mat4Ball.matDivNat s3P4 24))
        (Mat4Ball.matDivNat s3P5 120)
      ⟨(T i j).re, (T i j).im, (T i j).rad + CBall.tailBound6 s3B.opNormUb⟩) s3M0 = true ∧
    mat4Beq (Mat4Ball.matMul s3M0 s3M0) s3M1 = true ∧
    mat4Beq (Mat4Ball.matMul s3M1 s3M1) s3M2 = true ∧
    mat4Beq (Mat4Ball.matMul s3M2 s3M2) s3M3 = true ∧
    mat4Beq (Mat4Ball.matMul s3M3 s3M3) s3M4 = true ∧
    mat4Beq (Mat4Ball.matMul s3M4 s3M4) s3M5 = true ∧
    mat4Beq (Mat4Ball.matMul s3M5 s3M5) s3M6 = true ∧
    mat4Beq (Mat4Ball.matMul s3M6 s3M6) s3M7 = true ∧
    mat4Beq (Mat4Ball.matMul s3M7 s3M7) s3M8 = true ∧
    mat4Beq (Mat4Ball.matMul s3M8 s3M8) s3M9 = true ∧
    mat4Beq (Mat4Ball.matMul s3M9 s3M9) s3M10 = true := by
  decide

private theorem matExpBase_eq_of_steps {k : ℕ} {A B P2 P3 P4 P5 M0 : Mat4Ball}
    (hB : mat4Beq (Mat4Ball.matDivNat A (2 ^ k)) B = true)
    (hP2 : mat4Beq (Mat4Ball.matMul B B) P2 = true)
    (hP3 : mat4Beq (Mat4Ball.matMul P2 B) P3 = true)
    (hP4 : mat4Beq (Mat4Ball.matMul P2 P2) P4 = true)
    (hP5 : mat4Beq (Mat4Ball.matMul P4 B) P5 = true)
    (hM0 : mat4Beq (fun i j ↦
      let T := Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd
        (Mat4Ball.matAdd Mat4Ball.matId B) (Mat4Ball.matDivNat P2 2))
        (Mat4Ball.matDivNat P3 6)) (Mat4Ball.matDivNat P4 24))
        (Mat4Ball.matDivNat P5 120)
      ⟨(T i j).re, (T i j).im, (T i j).rad + CBall.tailBound6 B.opNormUb⟩) M0 = true) :
    Mat4Ball.matExpBase k A = M0 := by
  have eB := mat4Eq_of_beq hB
  have eP2 := mat4Eq_of_beq hP2
  have eP3 := mat4Eq_of_beq hP3
  have eP4 := mat4Eq_of_beq hP4
  have eP5 := mat4Eq_of_beq hP5
  have eM0 := mat4Eq_of_beq hM0
  have hdef : Mat4Ball.matExpBase k A =
      let B' := Mat4Ball.matDivNat A (2 ^ k)
      let P2' := Mat4Ball.matMul B' B'
      let P3' := Mat4Ball.matMul P2' B'
      let P4' := Mat4Ball.matMul P2' P2'
      let P5' := Mat4Ball.matMul P4' B'
      let T := Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd (Mat4Ball.matAdd
        (Mat4Ball.matAdd Mat4Ball.matId B') (Mat4Ball.matDivNat P2' 2))
        (Mat4Ball.matDivNat P3' 6)) (Mat4Ball.matDivNat P4' 24))
        (Mat4Ball.matDivNat P5' 120)
      fun i j ↦ ⟨(T i j).re, (T i j).im, (T i j).rad + CBall.tailBound6 B'.opNormUb⟩ := rfl
  rw [hdef]
  dsimp only
  rw [eB, eP2, eP3, eP4, eP5]
  exact eM0

private theorem matExpPow2_eq_def (k : ℕ) (A : Mat4Ball) :
    Mat4Ball.matExpPow2 k A =
      Nat.iterate (fun X ↦ Mat4Ball.matMul X X) k (Mat4Ball.matExpBase k A) := rfl

private theorem iterate_succ_matMul (n : ℕ) (M : Mat4Ball) :
    Nat.iterate (fun X ↦ Mat4Ball.matMul X X) (n + 1) M =
      Nat.iterate (fun X ↦ Mat4Ball.matMul X X) n (Mat4Ball.matMul M M) := by
  simp [Function.iterate_succ_apply]

private theorem s1M9_eq : Mat4Ball.matExpPow2 9 (shootMatBall 1) = s1M9 := by
  rcases s1_ok with ⟨hB, hP2, hP3, hP4, hP5, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [matExpPow2_eq_def, matExpBase_eq_of_steps hB hP2 hP3 hP4 hP5 hM0]
  rw [iterate_succ_matMul, mat4Eq_of_beq h1]
  rw [iterate_succ_matMul, mat4Eq_of_beq h2]
  rw [iterate_succ_matMul, mat4Eq_of_beq h3]
  rw [iterate_succ_matMul, mat4Eq_of_beq h4]
  rw [iterate_succ_matMul, mat4Eq_of_beq h5]
  rw [iterate_succ_matMul, mat4Eq_of_beq h6]
  rw [iterate_succ_matMul, mat4Eq_of_beq h7]
  rw [iterate_succ_matMul, mat4Eq_of_beq h8]
  rw [iterate_succ_matMul, mat4Eq_of_beq h9]
  rfl

private theorem s3M10_eq : Mat4Ball.matExpPow2 10 (shootMatBall 3) = s3M10 := by
  rcases s3_ok with ⟨hB, hP2, hP3, hP4, hP5, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rw [matExpPow2_eq_def, matExpBase_eq_of_steps hB hP2 hP3 hP4 hP5 hM0]
  rw [iterate_succ_matMul, mat4Eq_of_beq h1]
  rw [iterate_succ_matMul, mat4Eq_of_beq h2]
  rw [iterate_succ_matMul, mat4Eq_of_beq h3]
  rw [iterate_succ_matMul, mat4Eq_of_beq h4]
  rw [iterate_succ_matMul, mat4Eq_of_beq h5]
  rw [iterate_succ_matMul, mat4Eq_of_beq h6]
  rw [iterate_succ_matMul, mat4Eq_of_beq h7]
  rw [iterate_succ_matMul, mat4Eq_of_beq h8]
  rw [iterate_succ_matMul, mat4Eq_of_beq h9]
  rw [iterate_succ_matMul, mat4Eq_of_beq h10]
  rfl

private theorem shoot_guards_lit :
    2 * s1B.opNormUb ≤ cballScale ∧
    2 * s3B.opNormUb ≤ cballScale ∧
    (s1M9 3 1).neZero = true ∧
    ((((s3M10 1 1).sub (nuLit.mul (s3M10 2 1))).mul (s3M10 3 3)).sub
      (((s3M10 1 3).sub (nuLit.mul (s3M10 2 3))).mul (s3M10 3 1))).neZero = true := by
  decide

private theorem shoot_guards :
    2 * (Mat4Ball.matDivNat (shootMatBall 1) (2 ^ 9)).opNormUb ≤ cballScale ∧
    2 * (Mat4Ball.matDivNat (shootMatBall 3) (2 ^ 10)).opNormUb ≤ cballScale ∧
    ((Mat4Ball.matExpPow2 9 (shootMatBall 1)) 3 1).neZero = true ∧
    (let B := Mat4Ball.matExpPow2 10 (shootMatBall 3)
     (((B 1 1).sub (nuBall.mul (B 2 1))).mul (B 3 3)).sub
       (((B 1 3).sub (nuBall.mul (B 2 3))).mul (B 3 1))).neZero = true := by
  rw [mat4Eq_of_beq s1_ok.1, mat4Eq_of_beq s3_ok.1, s1M9_eq, s3M10_eq, nuBall_eq]
  exact shoot_guards_lit

private theorem fcBall_eq : fcBall = ⟨19730712081136, 0, 1099513⟩ := rfl
private theorem wcBall_eq : wcBall = ⟨77233202417860, 0, 1099513⟩ := rfl
private theorem nuBall_def_eq : nuBall = CBall.one.sub (fcBall.divNat 20) := rfl
private theorem cballScale_eq : cballScale = 1099511627776 := rfl

private theorem fcBall_contains {Fc : ℝ} (h : |Fc - hopfFcCenter| < hopfBallRho) :
    fcBall.contains (Fc : ℂ) := by
  rw [CBall.contains_def, fcBall_eq, CBall.center_def, CBall.radius_def]
  have hsub : (Fc : ℂ) - (((19730712081136 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) /
      (cballScale : ℂ) = ((Fc - (19730712081136 : ℝ) / (cballScale : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have herr : |hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ)| + hopfBallRho ≤
      ((1099513 : ℕ) : ℝ) / (cballScale : ℝ) := by
    rw [hopfFcCenter_def, hopfBallRho_def, cballScale_eq]; norm_num
  have htri : |Fc - (19730712081136 : ℝ) / (cballScale : ℝ)| ≤
      |Fc - hopfFcCenter| + |hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Fc - hopfFcCenter) (hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ))
  linarith

private theorem wcBall_contains {ωc : ℝ} (h : |ωc - hopfWcCenter| < hopfBallRho) :
    wcBall.contains (ωc : ℂ) := by
  rw [CBall.contains_def, wcBall_eq, CBall.center_def, CBall.radius_def]
  have hsub : (ωc : ℂ) - (((77233202417860 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) /
      (cballScale : ℂ) = ((ωc - (77233202417860 : ℝ) / (cballScale : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have herr : |hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ)| + hopfBallRho ≤
      ((1099513 : ℕ) : ℝ) / (cballScale : ℝ) := by
    rw [hopfWcCenter_def, hopfBallRho_def, cballScale_eq]; norm_num
  have htri : |ωc - (77233202417860 : ℝ) / (cballScale : ℝ)| ≤
      |ωc - hopfWcCenter| + |hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (ωc - hopfWcCenter) (hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ))
  linarith

/-- Certified shooting invertibility $S_{1,0}(i\omega_c) \neq 0$ and $\det S(3i\omega_c) \neq 0$
on the Brouwer benchmark enclosure box ($\kappa = 20$, $\tilde{\gamma}_3 = 1/20$, $\tilde{\gamma}_1
= 1$). -/
theorem benchmark_shooting_certified {Fc ωc : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho) :
    let nu := 1 - Fc / 20
    shootingMatrix 20 (1 / 20) nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0 ∧
      (shootingMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0 := by
  intro nu
  obtain ⟨hg_hub1, hg_hub3, hg_nz1, hg_nz3⟩ := shoot_guards
  have hFcb := fcBall_contains hFcB
  have hWcb := wcBall_contains hωcB
  have hnub : nuBall.contains (nu : ℂ) := by
    rw [nuBall_def_eq, show (nu : ℂ) = 1 - (Fc : ℂ) / ((20 : ℕ) : ℂ) by
      simp only [nu]; push_cast; rfl]
    exact CBall.sub_contains CBall.one_contains
      (CBall.divNat_contains (d := 20) (by decide) hFcb)
  have hmu : anisoMu 20 nu Fc = 20 := by rw [anisoMu_def]; simp only [nu]; ring
  have hM : ∀ (m : ℕ), (shootMatBall m).contains
      (transverseMatrix 20 (1 / 20) nu Fc ((m : ℂ) * Complex.I * (ωc : ℂ))) := fun m ↦ by
    rw [Mat4Ball.contains_def]; intro i j
    have hmw : ((wcBall.scaleNat m).mulI).contains (Complex.I * ((m : ℂ) * (ωc : ℂ))) :=
      CBall.mulI_contains (CBall.scaleNat_contains m hWcb)
    have hr10 : (((wcBall.scaleNat m).mulI).divNat 20).contains
        (((m : ℂ) * Complex.I * (ωc : ℂ)) / (20 : ℂ)) := by
      rw [show (((m : ℂ) * Complex.I * (ωc : ℂ)) / (20 : ℂ)) =
          (Complex.I * ((m : ℂ) * (ωc : ℂ))) / ((20 : ℕ) : ℂ) by norm_num; ring]
      exact CBall.divNat_contains (d := 20) (by decide) hmw
    have hr32 : ((nuBall.scaleNat 20).add (((wcBall.scaleNat m).mulI).divNat 20)).contains
        ((20 : ℂ) * (nu : ℂ) + ((1 / 20 : ℝ) : ℂ) * ((m : ℂ) * Complex.I * (ωc : ℂ))) := by
      rw [show (20 : ℂ) * (nu : ℂ) + ((1 / 20 : ℝ) : ℂ) * ((m : ℂ) * Complex.I * (ωc : ℂ)) =
          ((20 : ℕ) : ℂ) * (nu : ℂ) + (Complex.I * ((m : ℂ) * (ωc : ℂ))) / ((20 : ℕ) : ℂ) by
        push_cast; ring]
      exact CBall.add_contains (CBall.scaleNat_contains 20 hnub)
        (CBall.divNat_contains (d := 20) (by decide) hmw)
    have hm20 : (CBall.ofInt (-20)).contains (-(20 : ℂ)) := by
      rw [show -(20 : ℂ) = ((-20 : ℤ) : ℂ) by norm_num]
      exact CBall.ofInt_contains (-20)
    rw [transverseMatrix_def, hmu]
    dsimp only [shootMatBall]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact CBall.zero_contains
    · exact CBall.one_contains
    · exact CBall.zero_contains
    · exact CBall.zero_contains
    · exact hr10
    · exact CBall.zero_contains
    · exact CBall.zero_contains
    · rw [show ((20 : ℝ) : ℂ) / ((20 : ℝ) : ℂ) = 1 by norm_num]; exact CBall.one_contains
    · exact CBall.zero_contains
    · exact CBall.zero_contains
    · exact CBall.zero_contains
    · exact CBall.one_contains
    · exact CBall.zero_contains
    · exact hm20
    · exact hr32
    · exact CBall.zero_contains
  have hE1 : (Mat4Ball.matExpPow2 9 (shootMatBall 1)).contains
      (NormedSpace.exp (transverseMatrix 20 (1 / 20) nu Fc (Complex.I * (ωc : ℂ)))) := by
    have h := Mat4Ball.matExpPow2_contains 9 hg_hub1 (hM 1)
    rwa [Nat.cast_one, one_mul] at h
  have hE3 : (Mat4Ball.matExpPow2 10 (shootMatBall 3)).contains
      (NormedSpace.exp (transverseMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ)))) := by
    have h := Mat4Ball.matExpPow2_contains 10 hg_hub3 (hM 3)
    rwa [Nat.cast_ofNat] at h
  rw [Mat4Ball.contains_def] at hE1 hE3
  constructor
  · have h31 : ((Mat4Ball.matExpPow2 9 (shootMatBall 1)) 3 1).contains
        (shootingMatrix 20 (1 / 20) nu Fc (Complex.I * (ωc : ℂ)) 1 0) := by
      rw [shootingMatrix_def]
      exact hE1 3 1
    exact CBall.neZero_spec hg_nz1 h31
  · have hdet_eq : (shootingMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ))).det =
        let E := NormedSpace.exp (transverseMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ)))
        (E 1 1 - (nu : ℂ) * E 2 1) * E 3 3 - (E 1 3 - (nu : ℂ) * E 2 3) * E 3 1 := by
      simp [shootingMatrix_def, Matrix.det_fin_two]
    have hdet_c :
        (let B := Mat4Ball.matExpPow2 10 (shootMatBall 3)
         (((B 1 1).sub (nuBall.mul (B 2 1))).mul (B 3 3)).sub
           (((B 1 3).sub (nuBall.mul (B 2 3))).mul (B 3 1))).contains
        (shootingMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ))).det := by
      rw [hdet_eq]
      exact CBall.sub_contains
        (CBall.mul_contains (CBall.sub_contains (hE3 1 1) (CBall.mul_contains hnub (hE3 2 1)))
          (hE3 3 3))
        (CBall.mul_contains (CBall.sub_contains (hE3 1 3) (CBall.mul_contains hnub (hE3 2 3)))
          (hE3 3 1))
    exact CBall.neZero_spec hg_nz3 hdet_c

end Papers.arxiv_2605_14702

end

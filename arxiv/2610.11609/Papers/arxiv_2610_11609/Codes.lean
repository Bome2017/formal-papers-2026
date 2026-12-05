module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Ota, Takayuki Osa, Tatsuya Harada,
   "Three Improved Lower Bounds for Binary Error-Correcting Codes", arXiv:2610.11609 (v1),
   https://arxiv.org/abs/2610.11609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11609.Verifier

/-!
# Explicit $(22, 84, 9)$, $(24, 196, 9)$, and $(25, 65, 11)$ Binary Codes

This module records the three explicit binary error-correcting codes from Section 4 of Kazuki
Ota, Takayuki Osa, and Tatsuya Harada,
*Three Improved Lower Bounds for Binary Error-Correcting Codes* (`arXiv:2610.11609v1`), and
verifies via Lean's kernel decision procedure (`decide`) that each word list satisfies the
required cardinality, bit-length, distinctness, and pairwise minimum Hamming distance bounds.

## Main declarations

* `Papers.arxiv_2610_11609.codeWords22_84_9`, `Papers.arxiv_2610_11609.explicitCode22_84_9`,
  `Papers.arxiv_2610_11609.verifyWordList_codeWords22_84_9`,
  `Papers.arxiv_2610_11609.isBinaryCode_explicitCode22_84_9`.
* `Papers.arxiv_2610_11609.codeWords24_196_9`, `Papers.arxiv_2610_11609.explicitCode24_196_9`,
  `Papers.arxiv_2610_11609.isBinaryCode_explicitCode24_196_9`.
* `Papers.arxiv_2610_11609.codeWords25_65_11`, `Papers.arxiv_2610_11609.explicitCode25_65_11`,
  `Papers.arxiv_2610_11609.verifyWordList_codeWords25_65_11`,
  `Papers.arxiv_2610_11609.isBinaryCode_explicitCode25_65_11`.

## Source correspondence

* `code_arxiv.tex` (`arXiv:2610.11609v1`, Section 4):
  * $(22, 84, 9)$ code (lines 224–237): `codeWords22_84_9`, `explicitCode22_84_9`,
    `verifyWordList_codeWords22_84_9`, `isBinaryCode_explicitCode22_84_9`.
  * $(24, 196, 9)$ code (lines 239–263): `codeWords24_196_9`, `explicitCode24_196_9`,
    `isBinaryCode_explicitCode24_196_9`.
  * $(25, 65, 11)$ code (lines 266–277): `codeWords25_65_11`, `explicitCode25_65_11`,
    `verifyWordList_codeWords25_65_11`, `isBinaryCode_explicitCode25_65_11`.
-/

public section

namespace Papers.arxiv_2610_11609

/-! ### 1. Explicit $(22, 84, 9)$ binary code -/

/-- The 84 decimal-encoded 22-bit codewords of the $(22, 84, 9)$ binary code from Section 4 of
`arXiv:2610.11609v1`. -/
@[expose] def codeWords22_84_9 : List ℕ :=
  [       0,   178141,   190058,   204400,   221583,   297724,   324867,   408135,
     411064,   497962,   601801,   610614,   665964,   677523,   755620,   784475,
     814110,   953681,   974054,   988173,  1010674,  1086962,  1108493,  1117358,
    1137945,  1306081,  1312347,  1341860,  1419411,  1431404,  1486646,  1495241,
    1579221,  1686456,  1688647,  1772291,  1799420,  1875855,  1892464,  1914402,
    1927061,  2064895,  2134127,  2158480,  2177474,  2189429,  2330143,  2365237,
    2471000,  2476967,  2557155,  2587420,  2623931,  2651716,  2729843,  2742412,
    2793686,  2809641,  2923026,  2942445,  2949966,  2970361,  3138049,  3171326,
    3310257,  3330822,  3349485,  3367954,  3481897,  3497686,  3548812,  3561843,
    3639364,  3667899,  3704092,  3734243,  3814823,  3820120,  3905226,  3936224,
    4110397,  4123018,  4133264,  4157039]

/-- The explicit $(22, 84, 9)$ binary code as a finite subset of `{0, 1}^{22}`. -/
def explicitCode22_84_9 : Finset (Fin 22 → Fin 2) :=
  (codeWords22_84_9.map (wordToBits 22)).toFinset

/-- Kernel-checked verification that `codeWords22_84_9` consists of 84 distinct 22-bit integers
with pairwise Hamming distance at least 9. -/
theorem verifyWordList_codeWords22_84_9 : verifyWordList 22 84 9 codeWords22_84_9 = true := by
  decide

/-- The set `explicitCode22_84_9` is a binary $(22, 84, 9)$ code. -/
theorem isBinaryCode_explicitCode22_84_9 : IsBinaryCode 22 84 9 explicitCode22_84_9 :=
  (verifyWordList_sound (by omega) (by omega) verifyWordList_codeWords22_84_9).1

/-! ### 2. Explicit $(24, 196, 9)$ binary code -/

private def codeWords24_196_9_part1 : List ℕ :=
  [       0,    19421,   118546,   355397,   363118,   444713,   570249,   603974,
     621723,   782447,   790750,   849653,  1029554,  1160280,  1242911,  1326646,
    1340907,  1437988,  1458295,  1584872,  1624259,  1805188,  1871295,  1902960,
    1917613,  2210677,  2235929,  2291762,  2538830,  2570625,  2585180,  2672622,
    2843266,  2852009,  2916915,  3018439,  3032346,  3129813,  3224107,  3310456,
    3344311,  3361898,  3507523,  3589636,  3813617,  3832620,  3932131,  3996120,
    4152500]

private def codeWords24_196_9_part2 : List ℕ :=
  [ 4176543,  4303288,  4331755,  4430884,  4446201,  4529872,  4597758,  4611479,
    4893538,  4940912,  5005899,  5185804,  5228327,  5316838,  5399457,  5408138,
    5743122,  5761487,  5790845,  5956316,  5971770,  6027537,  6198612,  6217353,
    6249030,  6369227,  6378914,  6450316,  6596005,  6614648,  6646455,  6740964,
    6837072,  6862203,  7016471,  7083564,  7199038,  7379859,  7393358,  7672317,
    7731158,  7754426,  7874586,  7974101,  7989000,  8154470,  8162125,  8228992,
    8334881]

private def codeWords24_196_9_part3 : List ℕ :=
  [ 8410746,  8556883,  8575630,  8590748,  8655783,  8868064,  8894155,  9070855,
    9152021,  9170376,  9269052,  9317499,  9357904,  9448849,  9662166,  9668861,
    9875301,  9888952,  9907114, 10047754, 10097229, 10348130, 10377009, 10459171,
   10474494, 10494652, 10536087, 10707451, 10774464, 10856658, 10871567, 10953766,
   11099687, 11122700, 11148640, 11313044, 11326537, 11344731, 11557366, 11638500,
   11656505, 11803786, 11860641, 12017613, 12100002, 12118655, 12133741, 12227646,
   12410897]

private def codeWords24_196_9_part4 : List ℕ :=
  [12460886, 12632677, 12651895, 12869938, 12879641, 13091934, 13122097, 13136364,
   13221630, 13242285, 13468139, 13499266, 13547717, 13655812, 13678895, 13714633,
   13892200, 13958227, 13972289, 13990044, 14230431, 14271924, 14321395, 14418951,
   14438362, 14726658, 14881646, 14939461, 15105835, 15183929, 15321753, 15370718,
   15397815, 15564273, 15649954, 15664048, 15681645, 15862464, 15876381, 15961615,
   16025652, 16135829, 16199000, 16239475, 16465286, 16479835, 16643247, 16667075,
   16693224]

/-- The 196 decimal-encoded 24-bit codewords of the $(24, 196, 9)$ binary code from Section 4 of
`arXiv:2610.11609v1`. -/
def codeWords24_196_9 : List ℕ :=
  (codeWords24_196_9_part1 ++ codeWords24_196_9_part2) ++
    (codeWords24_196_9_part3 ++ codeWords24_196_9_part4)

/-- The explicit $(24, 196, 9)$ binary code as a finite subset of `{0, 1}^{24}`. -/
def explicitCode24_196_9 : Finset (Fin 24 → Fin 2) :=
  (codeWords24_196_9.map (wordToBits 24)).toFinset

private lemma check_part1 : checkAllPairsDistFuel 9 8 codeWords24_196_9_part1 = true := by
  decide

private lemma check_part2 : checkAllPairsDistFuel 9 8 codeWords24_196_9_part2 = true := by
  decide

private lemma check_part3 : checkAllPairsDistFuel 9 8 codeWords24_196_9_part3 = true := by
  decide

private lemma check_part4 : checkAllPairsDistFuel 9 8 codeWords24_196_9_part4 = true := by
  decide

private lemma check_cross_12 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part1 codeWords24_196_9_part2 = true := by
  decide

private lemma check_cross_13 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part1 codeWords24_196_9_part3 = true := by
  decide

private lemma check_cross_14 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part1 codeWords24_196_9_part4 = true := by
  decide

private lemma check_cross_23 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part2 codeWords24_196_9_part3 = true := by
  decide

private lemma check_cross_24 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part2 codeWords24_196_9_part4 = true := by
  decide

private lemma check_cross_34 :
    checkCrossDistFuel 9 8 codeWords24_196_9_part3 codeWords24_196_9_part4 = true := by
  decide

private lemma check_length_24_part1 : codeWords24_196_9_part1.length = 49 := by decide
private lemma check_length_24_part2 : codeWords24_196_9_part2.length = 49 := by decide
private lemma check_length_24_part3 : codeWords24_196_9_part3.length = 49 := by decide
private lemma check_length_24_part4 : codeWords24_196_9_part4.length = 49 := by decide

private lemma check_length_24 : codeWords24_196_9.length = 196 := by
  simp only [codeWords24_196_9, List.length_append, check_length_24_part1,
    check_length_24_part2, check_length_24_part3, check_length_24_part4]

private lemma check_bound_24_part1 :
    treeAllFuel (fun w ↦ decide (w < 2 ^ 24)) 8 codeWords24_196_9_part1 = true := by
  decide

private lemma check_bound_24_part2 :
    treeAllFuel (fun w ↦ decide (w < 2 ^ 24)) 8 codeWords24_196_9_part2 = true := by
  decide

private lemma check_bound_24_part3 :
    treeAllFuel (fun w ↦ decide (w < 2 ^ 24)) 8 codeWords24_196_9_part3 = true := by
  decide

private lemma check_bound_24_part4 :
    treeAllFuel (fun w ↦ decide (w < 2 ^ 24)) 8 codeWords24_196_9_part4 = true := by
  decide

private lemma pairwise_codeWords24_196_9 :
    codeWords24_196_9.Pairwise (fun x y ↦ 9 ≤ fastPopcount28 (x ^^^ y)) := by
  have hp12 := pairwise_append_of_cross (checkAllPairsDistFuel_sound _ check_part1)
    (checkAllPairsDistFuel_sound _ check_part2) (checkCrossDistFuel_sound check_cross_12)
  have hp34 := pairwise_append_of_cross (checkAllPairsDistFuel_sound _ check_part3)
    (checkAllPairsDistFuel_sound _ check_part4) (checkCrossDistFuel_sound check_cross_34)
  refine pairwise_append_of_cross hp12 hp34 fun a ha b hb ↦ ?_
  rw [List.mem_append] at ha hb
  rcases ha with ha1 | ha2 <;> rcases hb with hb3 | hb4
  · exact checkCrossDistFuel_sound check_cross_13 a ha1 b hb3
  · exact checkCrossDistFuel_sound check_cross_14 a ha1 b hb4
  · exact checkCrossDistFuel_sound check_cross_23 a ha2 b hb3
  · exact checkCrossDistFuel_sound check_cross_24 a ha2 b hb4

/-- The set `explicitCode24_196_9` is a binary $(24, 196, 9)$ code. -/
theorem isBinaryCode_explicitCode24_196_9 : IsBinaryCode 24 196 9 explicitCode24_196_9 := by
  have hb1 : ∀ w ∈ codeWords24_196_9_part1, w < 2 ^ 24 := by
    have h := check_bound_24_part1
    rw [treeAllFuel_eq_all, List.all_eq_true] at h
    exact fun w hw ↦ decide_eq_true_eq.mp (h w hw)
  have hb2 : ∀ w ∈ codeWords24_196_9_part2, w < 2 ^ 24 := by
    have h := check_bound_24_part2
    rw [treeAllFuel_eq_all, List.all_eq_true] at h
    exact fun w hw ↦ decide_eq_true_eq.mp (h w hw)
  have hb3 : ∀ w ∈ codeWords24_196_9_part3, w < 2 ^ 24 := by
    have h := check_bound_24_part3
    rw [treeAllFuel_eq_all, List.all_eq_true] at h
    exact fun w hw ↦ decide_eq_true_eq.mp (h w hw)
  have hb4 : ∀ w ∈ codeWords24_196_9_part4, w < 2 ^ 24 := by
    have h := check_bound_24_part4
    rw [treeAllFuel_eq_all, List.all_eq_true] at h
    exact fun w hw ↦ decide_eq_true_eq.mp (h w hw)
  have hb : ∀ w ∈ codeWords24_196_9, w < 2 ^ 24 := by
    intro w hw
    simp only [codeWords24_196_9, List.mem_append] at hw
    rcases hw with (h | h) | (h | h)
    · exact hb1 w h
    · exact hb2 w h
    · exact hb3 w h
    · exact hb4 w h
  exact (verifyWordList_of_pairwise (by omega) (by omega) check_length_24 hb
    pairwise_codeWords24_196_9).1

/-! ### 3. Explicit $(25, 65, 11)$ binary code -/

/-- The 65 decimal-encoded 25-bit codewords of the $(25, 65, 11)$ binary code from Section 4 of
`arXiv:2610.11609v1`. -/
@[expose] def codeWords25_65_11 : List ℕ :=
  [       0,   129055,   131040,   932067,  1592955,  2867445,  3299692,  3475174,
    3957135,  4037008,  4326367,  5549386,  5592405,  5936553,  5991862,  6017602,
    6747174,  6753337,  6894810,  7797465,  7944741,  9872229, 10788351, 11154709,
   11250554, 12448873, 13390138, 13479637, 15163840, 15255372, 15845546, 16648278,
   17671475, 17996470, 19387307, 19442860, 20865584, 21905276, 21940485, 22111881,
   23351186, 24355100, 24942111, 25323961, 25325126, 25400921, 25974437, 26556620,
   26935343, 28325674, 28332243, 28430133, 29233097, 29358038, 29463942, 30319242,
   30852348, 30882579, 30997487, 30997520, 30999536, 31758944, 31810175, 32201372,
   32202083]

/-- The explicit $(25, 65, 11)$ binary code as a finite subset of `{0, 1}^{25}`. -/
def explicitCode25_65_11 : Finset (Fin 25 → Fin 2) :=
  (codeWords25_65_11.map (wordToBits 25)).toFinset

/-- Kernel-checked verification that `codeWords25_65_11` consists of 65 distinct 25-bit integers
with pairwise Hamming distance at least 11. -/
theorem verifyWordList_codeWords25_65_11 : verifyWordList 25 65 11 codeWords25_65_11 = true := by
  decide

/-- The set `explicitCode25_65_11` is a binary $(25, 65, 11)$ code. -/
theorem isBinaryCode_explicitCode25_65_11 : IsBinaryCode 25 65 11 explicitCode25_65_11 :=
  (verifyWordList_sound (by omega) (by omega) verifyWordList_codeWords25_65_11).1

end Papers.arxiv_2610_11609

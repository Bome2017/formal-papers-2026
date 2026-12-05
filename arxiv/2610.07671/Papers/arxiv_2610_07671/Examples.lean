module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07671.Defs

/-!
# Explicit Small-Parameter Examples for $(sn, n)$-Dyck Paths

This module formalizes the explicit enumerations and area calculations for $(3, 3)$-Dyck paths
($s = 1, n = 3$) and $(4, 2)$-Dyck paths ($s = 2, n = 2$) in Evan Conway and James Harbour,
*The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`, Section 2).

## Main declarations

- `Papers.arxiv_2610_07671.mkSquare3`, `Papers.arxiv_2610_07671.squareDyckPathThreeOne`,
  `Papers.arxiv_2610_07671.squareDyckPathThreeTwo`,
  `Papers.arxiv_2610_07671.squareDyckPathThreeThree`,
  `Papers.arxiv_2610_07671.squareDyckPathThreeFour`,
  `Papers.arxiv_2610_07671.squareDyckPathThreeFive`: the five $(3, 3)$-Dyck paths.
- `Papers.arxiv_2610_07671.area_squareDyckPath_three_examples`,
  `Papers.arxiv_2610_07671.card_squareDyckPath_three`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_one_three`: individual areas
  $3/2, 5/2, 5/2, 7/2, 9/2$, total count $5$, and total area $29/2$ for $(s, n) = (1, 3)$.
- `Papers.arxiv_2610_07671.mkFuss22`, `Papers.arxiv_2610_07671.fussDyckPathTwoTwoOne`,
  `Papers.arxiv_2610_07671.fussDyckPathTwoTwoTwo`,
  `Papers.arxiv_2610_07671.fussDyckPathTwoTwoThree`: the three $(4, 2)$-Dyck paths.
- `Papers.arxiv_2610_07671.area_fussDyckPath_two_two_examples`,
  `Papers.arxiv_2610_07671.card_fussDyckPath_two_two`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_two_two`: individual areas $2, 3, 4$, total count
  $3$, and total area $9$ for $(s, n) = (2, 2)$.

## Source correspondence

- Section 2.1 ($n = 3$ Dyck path examples and areas):
  `Papers.arxiv_2610_07671.area_squareDyckPath_three_examples`,
  `Papers.arxiv_2610_07671.card_squareDyckPath_three`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_one_three`.
- Section 2.2 ($s = 2, n = 2$ $(sn, n)$-Dyck path examples and areas):
  `Papers.arxiv_2610_07671.area_fussDyckPath_two_two_examples`,
  `Papers.arxiv_2610_07671.card_fussDyckPath_two_two`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_two_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

section Benchmarks

/-- Construct a `SquareDyckPath 3` from vertical-step abscissas `1 ≤ a ≤ b ≤ c = 3`. -/
def mkSquare3 (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc1 : 3 ≤ c) (hc2 : c ≤ 3) : SquareDyckPath 3 :=
  FussDyckPath.ofVertX ![a, b, c]
    (fun i j hij ↦ by have hac := le_trans hab hbc; fin_cases i <;> fin_cases j <;> simp_all)
    (fun r ↦ by fin_cases r <;> simp <;> omega)
    (fun r ↦ by fin_cases r <;> simp <;> omega)

@[simp]
private lemma vertX_mkSquare3 (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc1 : 3 ≤ c) (hc2 : c ≤ 3) (r : Fin 3) :
    (mkSquare3 a b c hab hbc ha hb hc1 hc2).vertX r = (![a, b, c] : Fin 3 → ℕ) r :=
  FussDyckPath.vertX_ofVertX _ _ _ _ r

/-- First `(3, 3)`-Dyck path, with vertical steps at `x = 1, 2, 3`. -/
def squareDyckPathThreeOne : SquareDyckPath 3 :=
  mkSquare3 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- Second `(3, 3)`-Dyck path, with vertical steps at `x = 1, 3, 3`. -/
def squareDyckPathThreeTwo : SquareDyckPath 3 :=
  mkSquare3 1 3 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- Third `(3, 3)`-Dyck path, with vertical steps at `x = 2, 2, 3`. -/
def squareDyckPathThreeThree : SquareDyckPath 3 :=
  mkSquare3 2 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- Fourth `(3, 3)`-Dyck path, with vertical steps at `x = 2, 3, 3`. -/
def squareDyckPathThreeFour : SquareDyckPath 3 :=
  mkSquare3 2 3 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- Fifth `(3, 3)`-Dyck path, with vertical steps at `x = 3, 3, 3`. -/
def squareDyckPathThreeFive : SquareDyckPath 3 :=
  mkSquare3 3 3 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Areas `3 / 2, 5 / 2, 5 / 2, 7 / 2, 9 / 2` of the five `(3, 3)`-Dyck paths. -/
theorem area_squareDyckPath_three_examples :
    squareDyckPathThreeOne.area = 3 / 2 ∧ squareDyckPathThreeTwo.area = 5 / 2 ∧
      squareDyckPathThreeThree.area = 5 / 2 ∧ squareDyckPathThreeFour.area = 7 / 2 ∧
      squareDyckPathThreeFive.area = 9 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [squareDyckPathThreeOne, squareDyckPathThreeTwo, squareDyckPathThreeThree,
      squareDyckPathThreeFour, squareDyckPathThreeFive, FussDyckPath.area_eq_sum_vertX,
      Fin.sum_univ_three] <;>
    norm_num

private lemma nodup_squareDyckPath3_list :
    ([squareDyckPathThreeOne, squareDyckPathThreeTwo, squareDyckPathThreeThree,
      squareDyckPathThreeFour, squareDyckPathThreeFive] : List (SquareDyckPath 3)).Nodup := by
  have hinj : ∀ {P Q : SquareDyckPath 3}, P = Q →
      (P.vertX 0, P.vertX 1) = (Q.vertX 0, Q.vertX 1) := fun h ↦ by rw [h]
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h) <;> have hp := hinj h <;>
      simp [squareDyckPathThreeOne, squareDyckPathThreeTwo, squareDyckPathThreeThree,
        squareDyckPathThreeFour, squareDyckPathThreeFive] at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;> have hp := hinj h <;>
      simp [squareDyckPathThreeTwo, squareDyckPathThreeThree, squareDyckPathThreeFour,
        squareDyckPathThreeFive] at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h) <;> have hp := hinj h <;>
      simp [squareDyckPathThreeThree, squareDyckPathThreeFour, squareDyckPathThreeFive] at hp
  · simp only [List.mem_singleton]
    intro h; have hp := hinj h
    simp [squareDyckPathThreeFour, squareDyckPathThreeFive] at hp

private lemma univ_squareDyckPath3 :
    (Finset.univ : Finset (SquareDyckPath 3)) =
      ([squareDyckPathThreeOne, squareDyckPathThreeTwo, squareDyckPathThreeThree,
        squareDyckPathThreeFour, squareDyckPathThreeFive] : List (SquareDyckPath 3)).toFinset := by
  ext P
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    true_iff]
  have h0_low : 1 ≤ P.vertX 0 := by simpa using P.mul_succ_le_vertX 0
  have h1_low : 2 ≤ P.vertX 1 := by simpa using P.mul_succ_le_vertX 1
  have h2_low : 3 ≤ P.vertX 2 := by simpa using P.mul_succ_le_vertX 2
  have h2_high : P.vertX 2 ≤ 3 := by simpa using P.vertX_le 2
  have h01 : P.vertX 0 ≤ P.vertX 1 := P.vertX_mono (by decide)
  have h12 : P.vertX 1 ≤ P.vertX 2 := P.vertX_mono (by decide)
  have hcases :
      (P.vertX 0 = 1 ∧ P.vertX 1 = 2 ∧ P.vertX 2 = 3) ∨
      (P.vertX 0 = 1 ∧ P.vertX 1 = 3 ∧ P.vertX 2 = 3) ∨
      (P.vertX 0 = 2 ∧ P.vertX 1 = 2 ∧ P.vertX 2 = 3) ∨
      (P.vertX 0 = 2 ∧ P.vertX 1 = 3 ∧ P.vertX 2 = 3) ∨
      (P.vertX 0 = 3 ∧ P.vertX 1 = 3 ∧ P.vertX 2 = 3) := by omega
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [squareDyckPathThreeOne, ha, hb, hc]
  · right; left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [squareDyckPathThreeTwo, ha, hb, hc]
  · right; right; left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [squareDyckPathThreeThree, ha, hb, hc]
  · right; right; right; left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [squareDyckPathThreeFour, ha, hb, hc]
  · right; right; right; right; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [squareDyckPathThreeFive, ha, hb, hc]

/-- There are exactly `5` Dyck paths of order `n = 3`. -/
theorem card_squareDyckPath_three : Fintype.card (SquareDyckPath 3) = 5 := by
  rw [← Finset.card_univ, univ_squareDyckPath3,
    List.toFinset_card_of_nodup nodup_squareDyckPath3_list]; rfl

/-- The total area over the five `(3, 3)`-Dyck paths equals `29 / 2` (`14.5`). -/
theorem fussDyckTotalArea_one_three : fussDyckTotalArea 1 3 = 29 / 2 := by
  rcases area_squareDyckPath_three_examples with ⟨h1, h2, h3, h4, h5⟩
  change ∑ P : SquareDyckPath 3, P.area = 29 / 2
  rw [univ_squareDyckPath3, List.sum_toFinset _ nodup_squareDyckPath3_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2, h3, h4, h5]
  norm_num

/-- Construct a `FussDyckPath 2 2` from vertical-step abscissas `2 ≤ a ≤ b = 4`. -/
def mkFuss22 (a b : ℕ) (hab : a ≤ b) (ha : 2 ≤ a) (hb1 : 4 ≤ b) (hb2 : b ≤ 4) : FussDyckPath 2 2 :=
  FussDyckPath.ofVertX ![a, b]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun r ↦ by fin_cases r <;> simp <;> omega) (fun r ↦ by fin_cases r <;> simp <;> omega)

@[simp] private lemma vertX_mkFuss22 (a b : ℕ) (hab : a ≤ b) (ha : 2 ≤ a) (hb1 : 4 ≤ b)
    (hb2 : b ≤ 4) (r : Fin 2) :
    (mkFuss22 a b hab ha hb1 hb2).vertX r = (![a, b] : Fin 2 → ℕ) r :=
  FussDyckPath.vertX_ofVertX _ _ _ _ r

/-- First `(4, 2)`-Dyck path (`s = 2, n = 2`), with vertical steps at `x = 2, 4`. -/
def fussDyckPathTwoTwoOne : FussDyckPath 2 2 :=
  mkFuss22 2 4 (by omega) (by omega) (by omega) (by omega)
/-- Second `(4, 2)`-Dyck path (`s = 2, n = 2`), with vertical steps at `x = 3, 4`. -/
def fussDyckPathTwoTwoTwo : FussDyckPath 2 2 :=
  mkFuss22 3 4 (by omega) (by omega) (by omega) (by omega)
/-- Third `(4, 2)`-Dyck path (`s = 2, n = 2`), with vertical steps at `x = 4, 4`. -/
def fussDyckPathTwoTwoThree : FussDyckPath 2 2 :=
  mkFuss22 4 4 (by omega) (by omega) (by omega) (by omega)

/-- The three `(4, 2)`-Dyck paths (`s = 2, n = 2`) have individual areas `2`, `3`, and `4`. -/
theorem area_fussDyckPath_two_two_examples :
    fussDyckPathTwoTwoOne.area = 2 ∧ fussDyckPathTwoTwoTwo.area = 3 ∧
      fussDyckPathTwoTwoThree.area = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [fussDyckPathTwoTwoOne, fussDyckPathTwoTwoTwo,
    fussDyckPathTwoTwoThree, FussDyckPath.area_eq_sum_vertX, Fin.sum_univ_two] <;> norm_num

private lemma nodup_fussDyckPath22_list :
    ([fussDyckPathTwoTwoOne, fussDyckPathTwoTwoTwo,
      fussDyckPathTwoTwoThree] : List (FussDyckPath 2 2)).Nodup := by
  have hinj : ∀ {P Q : FussDyckPath 2 2}, P = Q → P.vertX 0 = Q.vertX 0 := fun h ↦ by rw [h]
  rw [List.nodup_cons, List.nodup_cons]; refine ⟨?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h) <;> have hp := hinj h <;>
      simp [fussDyckPathTwoTwoOne, fussDyckPathTwoTwoTwo, fussDyckPathTwoTwoThree] at hp
  · simp only [List.mem_singleton]; intro h; have hp := hinj h
    simp [fussDyckPathTwoTwoTwo, fussDyckPathTwoTwoThree] at hp

private lemma univ_fussDyckPath22 :
    (Finset.univ : Finset (FussDyckPath 2 2)) =
      ([fussDyckPathTwoTwoOne, fussDyckPathTwoTwoTwo, fussDyckPathTwoTwoThree] :
        List (FussDyckPath 2 2)).toFinset := by
  ext P
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    true_iff]
  have h0_low : 2 ≤ P.vertX 0 := by simpa using P.mul_succ_le_vertX 0
  have h1_low : 4 ≤ P.vertX 1 := by simpa using P.mul_succ_le_vertX 1
  have h1_high : P.vertX 1 ≤ 4 := by simpa using P.vertX_le 1
  have h01 : P.vertX 0 ≤ P.vertX 1 := P.vertX_mono (by decide)
  have hcases : (P.vertX 0 = 2 ∧ P.vertX 1 = 4) ∨ (P.vertX 0 = 3 ∧ P.vertX 1 = 4) ∨
      (P.vertX 0 = 4 ∧ P.vertX 1 = 4) := by omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [fussDyckPathTwoTwoOne, ha, hb]
  · right; left; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [fussDyckPathTwoTwoTwo, ha, hb]
  · right; right; refine FussDyckPath.ext_vertX fun r ↦ ?_; fin_cases r <;>
      simp [fussDyckPathTwoTwoThree, ha, hb]

/-- For `s = 2, n = 2`, there are `3` `(4, 2)`-Dyck paths. -/
theorem card_fussDyckPath_two_two : Fintype.card (FussDyckPath 2 2) = 3 := by
  rw [← Finset.card_univ, univ_fussDyckPath22,
    List.toFinset_card_of_nodup nodup_fussDyckPath22_list]; rfl

/-- For `s = 2, n = 2`, the total area over the three `(4, 2)`-Dyck paths equals `9`. -/
theorem fussDyckTotalArea_two_two : fussDyckTotalArea 2 2 = 9 := by
  rcases area_fussDyckPath_two_two_examples with ⟨h1, h2, h3⟩
  rw [fussDyckTotalArea_def, univ_fussDyckPath22, List.sum_toFinset _ nodup_fussDyckPath22_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2, h3]
  norm_num

end Benchmarks

end Papers.arxiv_2610_07671

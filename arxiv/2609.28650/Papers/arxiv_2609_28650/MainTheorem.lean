module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "A parking
   function analog of the Schröder numbers", arXiv:2609.28650 (2026-09-23),
   https://arxiv.org/abs/2609.28650. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_28650.MainCasesA
public import Papers.arxiv_2609_28650.MainCasesB

/-!
# Main Recurrence Theorem and Verified Evaluator for `{1234, 2134}`-Avoiding Parking Functions

Formalization of the Main Theorem in Section 4.2 (`\label{sec:mainresult}`, lines 482–526) of
Lucy Martinez and Doron Zeilberger, *A parking function analog of the Schröder numbers*
(`arXiv:2609.28650`):

1. **Initial conditions (`n = 1, 2, 3`)**: `pk2_one_eq`, `pk1_one_eq`, `pk_one`, `pk2_two_eq`,
   `pk1_two_eq`, `pk_two`, `pk2_three_eq`, `pk1_three_eq`, and `pk_three`, verified directly
   against the pattern-avoiding parking definitions `pk2`, `pk1`, and `pk`.
2. **Unified main recurrence theorem**: `pk2_rec_nat`, `pk2_rec_rat`,
   `pk2_rec_rat_of_mem_biSuffixSet1`, and `main_theorem_pk`, assembling the initial conditions,
   decompositions `pk(n) = ∑ i, pk(n, i)` and `pk(n, i) = ∑ r, pk(n, i, r)`, and all 6 branches
   of the bi-suffix recurrence.
3. **Verified polynomial-time dynamic programming evaluator**: `dpStepEntry`, `dpNextLevel`,
   `pkDPTable`, `pkDP`, `pk1DP`, `pk2DP`, equivalence theorems `pk2DP_eq_pk2`, `pk1DP_eq_pk1`,
   `pkDP_eq_pk`, and exact verification of `pk_eval_first_terms` (`pk 0` through `pk 10`:
   `1, 1, 3, 16, 89, 534, 3394, 22447, 152901, 1065508, 7560824`).
4. **Intended-domain non-vacuity witnesses**: `witness_pk_fin4_and_fin5`, witnessing concrete
   `{1234, 2134}`-avoiding parking functions and interior bi-suffixes at `n = 4` (`(3, 2)`) and
   `n = 5` (`(4, 3)`).

## Main declarations

* `Papers.arxiv_2609_28650.pk2_one_eq`, `pk1_one_eq`, `pk_one`, `pk2_two_eq`, `pk1_two_eq`,
  `pk_two`, `pk2_three_eq`, `pk1_three_eq`, `pk_three`.
* `Papers.arxiv_2609_28650.pk2_rec_nat`, `pk2_rec_rat`,
  `pk2_rec_rat_of_mem_biSuffixSet1`, `main_theorem_pk`.
* `Papers.arxiv_2609_28650.dpStepEntry`, `dpStepEntry_def`, `dpNextLevel`,
  `dpNextLevel_def`, `pkDPTable`, `pkDPTable_zero`, `pkDPTable_succ`, `pkDP`, `pk1DP`, `pk2DP`,
  `pk2DP_eq_pk2`, `pk1DP_eq_pk1`, `pkDP_eq_pk`, `pk_eval_first_terms`.
* `Papers.arxiv_2609_28650.perm15324`, `witness_pk_fin4_and_fin5`.

## Source correspondence

Corresponds to Section 4.2 (`\label{sec:mainresult}`, lines 482–526) of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

/-! ### 1. Initial conditions (`n = 1, 2, 3`) -/

section InitialConditions

private lemma A1234_eq_univ_of_lt_four {n : ℕ} (hn : n < 4) : A1234 n = Finset.univ := by
  ext π
  simp only [A1234_def, mem_avPerm_pair, Finset.mem_univ, iff_true]
  exact ⟨Equiv.Perm.avoidsPattern_of_lt π hn, Equiv.Perm.avoidsPattern_of_lt π hn⟩

private lemma pk1_eq_zero_of_zero_n {i : ℕ} : pk1 0 i = 0 := by
  rw [pk1_def, dite_eq_right (Nat.lt_irrefl 0)]

private lemma pk1_eq_zero_of_lt_one_i {n : ℕ} : pk1 n 0 = 0 := by
  rw [pk1_eq_sum_avPerm]
  refine Finset.sum_eq_zero fun π hπ ↦ False.elim ?_
  have hlast := (mem_A1234Last.mp hπ).2.2
  omega

private lemma pk1_eq_zero_of_n_lt_i {n i : ℕ} (hin : n < i) : pk1 n i = 0 := by
  rw [pk1_eq_sum_avPerm]
  refine Finset.sum_eq_zero fun π hπ ↦ False.elim ?_
  obtain ⟨hn, _, hlast⟩ := mem_A1234Last.mp hπ
  have hlt := (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).isLt
  omega

/-- Initial condition for `pk2` at `n = 1`: `pk2 1 i r = 1` if `(i, r) = (1, 1)` and `0`
otherwise. -/
theorem pk2_one_eq (i r : ℕ) : pk2 1 i r = if i = 1 ∧ r = 1 then 1 else 0 := by
  rw [pk2_eq_sum_avPerm Nat.one_pos, A1234_eq_univ_of_lt_four (by decide)]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext π; simp [Subsingleton.elim π 1]
  have hbi : biSuffix1 Nat.one_pos (1 : Equiv.Perm (Fin 1)) = (1, 1) := by decide
  have hprod : (∏ j : Fin 1, parkingTable (1 : Equiv.Perm (Fin 1)) j) = 1 := by decide
  rw [huniv, Finset.sum_filter, Finset.sum_singleton, hbi, hprod]
  by_cases hir : i = 1 ∧ r = 1
  · rw [ite_eq_left hir, ite_eq_left (Prod.ext hir.1.symm hir.2.symm)]
  · rw [ite_eq_right hir,
      ite_eq_right (fun h ↦ hir ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩)]

/-- Initial condition for `pk1` at `n = 1`: `pk1 1 i = 1` if `i = 1` and `0` otherwise. -/
theorem pk1_one_eq (i : ℕ) : pk1 1 i = if i = 1 then 1 else 0 := by
  by_cases hi : i = 1
  · subst hi; rw [ite_eq_left rfl, pk1_eq_sum_pk2 le_rfl le_rfl, Finset.Icc_self,
      Finset.sum_singleton, pk2_one_eq]; decide
  · rw [ite_eq_right hi]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact pk1_eq_zero_of_lt_one_i
    · exact pk1_eq_zero_of_n_lt_i (by omega)

/-- Initial condition for `pk` at `n = 1`: `pk 1 = 1`. -/
theorem pk_one : pk 1 = 1 := by
  rw [pk_eq_sum_pk1 le_rfl, Finset.Icc_self, Finset.sum_singleton, pk1_one_eq]; decide

private def p2_12 : Equiv.Perm (Fin 2) := 1

private def p2_21 : Equiv.Perm (Fin 2) where
  toFun := ![1, 0]
  invFun := ![1, 0]
  left_inv := by decide
  right_inv := by decide

private lemma univ_perm_fin2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {p2_12, p2_21} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [Finset.card_pair (by decide), Fintype.card_perm, Fintype.card_fin]; decide

/-- Initial condition for `pk2` at `n = 2`: `pk2 2 1 1 = 1`, `pk2 2 2 2 = 2`, and `0` otherwise.
-/
theorem pk2_two_eq (i r : ℕ) :
    pk2 2 i r = if i = 1 ∧ r = 1 then 1 else if i = 2 ∧ r = 2 then 2 else 0 := by
  rw [pk2_eq_sum_avPerm (by decide), A1234_eq_univ_of_lt_four (by decide), univ_perm_fin2,
    Finset.sum_filter, Finset.sum_pair (by decide)]
  have h12_bi : biSuffix1 (by decide : 0 < 2) p2_12 = (2, 2) := by decide
  have h12_pr : (∏ j : Fin 2, parkingTable p2_12 j) = 2 := by decide
  have h21_bi : biSuffix1 (by decide : 0 < 2) p2_21 = (1, 1) := by decide
  have h21_pr : (∏ j : Fin 2, parkingTable p2_21 j) = 1 := by decide
  rw [h12_bi, h12_pr, h21_bi, h21_pr]
  by_cases h1 : i = 1 ∧ r = 1
  · rw [ite_eq_left h1, ite_eq_right (by intro h; have := Prod.mk.inj h; omega),
      ite_eq_left (Prod.ext h1.1.symm h1.2.symm), zero_add]
  · rw [ite_eq_right h1,
      ite_eq_right (fun h ↦ h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩)]
    by_cases h2 : i = 2 ∧ r = 2
    · rw [ite_eq_left h2, ite_eq_left (Prod.ext h2.1.symm h2.2.symm), add_zero]
    · rw [ite_eq_right h2,
        ite_eq_right (fun h ↦ h2 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩), add_zero]

/-- Initial condition for `pk1` at `n = 2`: `pk1 2 1 = 1`, `pk1 2 2 = 2`, and `0` otherwise. -/
theorem pk1_two_eq (i : ℕ) : pk1 2 i = if i = 1 then 1 else if i = 2 then 2 else 0 := by
  by_cases h1 : i = 1
  · subst h1; rw [ite_eq_left rfl, pk1_eq_sum_pk2 le_rfl (by decide), Finset.Icc_self,
      Finset.sum_singleton, pk2_two_eq]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : i = 2
    · subst h2; rw [ite_eq_left rfl, pk1_eq_sum_pk2 (by decide) le_rfl,
        show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide), pk2_two_eq,
        pk2_two_eq]; decide
    · rw [ite_eq_right h2]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact pk1_eq_zero_of_lt_one_i
      · exact pk1_eq_zero_of_n_lt_i (by omega)

/-- Initial condition for `pk` at `n = 2`: `pk 2 = 3`. -/
theorem pk_two : pk 2 = 3 := by
  rw [pk_eq_sum_pk1 (by decide), show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide), pk1_two_eq, pk1_two_eq]; decide

private def mkPerm3 (f g : Fin 3 → Fin 3) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 3) := ⟨f, g, h1, h2⟩

private def p3_123 := mkPerm3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)
private def p3_213 := mkPerm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
private def p3_132 := mkPerm3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
private def p3_312 := mkPerm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)
private def p3_231 := mkPerm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)
private def p3_321 := mkPerm3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)

private lemma univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {p3_123, p3_213, p3_132, p3_312, p3_231, p3_321} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  have hcard : ({p3_123, p3_213, p3_132, p3_312, p3_231, p3_321} :
      Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
  rw [hcard, Fintype.card_perm, Fintype.card_fin]; decide

/-- Initial condition for `pk2` at `n = 3`: `pk2 3 1 1 = 3`, `pk2 3 2 1 = pk2 3 2 2 = 2`,
`pk2 3 3 3 = 9`, and `0` otherwise. -/
theorem pk2_three_eq (i r : ℕ) :
    pk2 3 i r =
      if i = 1 ∧ r = 1 then 3
      else if i = 2 ∧ (r = 1 ∨ r = 2) then 2
      else if i = 3 ∧ r = 3 then 9
      else 0 := by
  rw [pk2_eq_sum_avPerm (by decide), A1234_eq_univ_of_lt_four (by decide), univ_perm_fin3,
    Finset.sum_filter,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h123_bi : biSuffix1 (by decide : 0 < 3) p3_123 = (3, 3) := by decide
  have h123_pr : (∏ j : Fin 3, parkingTable p3_123 j) = 6 := by decide
  have h213_bi : biSuffix1 (by decide : 0 < 3) p3_213 = (3, 3) := by decide
  have h213_pr : (∏ j : Fin 3, parkingTable p3_213 j) = 3 := by decide
  have h132_bi : biSuffix1 (by decide : 0 < 3) p3_132 = (2, 1) := by decide
  have h132_pr : (∏ j : Fin 3, parkingTable p3_132 j) = 2 := by decide
  have h312_bi : biSuffix1 (by decide : 0 < 3) p3_312 = (2, 2) := by decide
  have h312_pr : (∏ j : Fin 3, parkingTable p3_312 j) = 2 := by decide
  have h231_bi : biSuffix1 (by decide : 0 < 3) p3_231 = (1, 1) := by decide
  have h231_pr : (∏ j : Fin 3, parkingTable p3_231 j) = 2 := by decide
  have h321_bi : biSuffix1 (by decide : 0 < 3) p3_321 = (1, 1) := by decide
  have h321_pr : (∏ j : Fin 3, parkingTable p3_321 j) = 1 := by decide
  rw [h123_bi, h123_pr, h213_bi, h213_pr, h132_bi, h132_pr, h312_bi, h312_pr,
    h231_bi, h231_pr, h321_bi, h321_pr]
  simp only [Prod.mk.injEq]
  by_cases h11 : i = 1 ∧ r = 1
  · obtain ⟨rfl, rfl⟩ := h11; simp
  · by_cases h21 : i = 2 ∧ r = 1
    · obtain ⟨rfl, rfl⟩ := h21; simp
    · by_cases h22 : i = 2 ∧ r = 2
      · obtain ⟨rfl, rfl⟩ := h22; simp
      · by_cases h33 : i = 3 ∧ r = 3
        · obtain ⟨rfl, rfl⟩ := h33; simp
        · have h11' : ¬ (1 = i ∧ 1 = r) := fun ⟨a, b⟩ ↦ h11 ⟨a.symm, b.symm⟩
          have h21' : ¬ (2 = i ∧ 1 = r) := fun ⟨a, b⟩ ↦ h21 ⟨a.symm, b.symm⟩
          have h22' : ¬ (2 = i ∧ 2 = r) := fun ⟨a, b⟩ ↦ h22 ⟨a.symm, b.symm⟩
          have h33' : ¬ (3 = i ∧ 3 = r) := fun ⟨a, b⟩ ↦ h33 ⟨a.symm, b.symm⟩
          have h2or : ¬ (i = 2 ∧ (r = 1 ∨ r = 2)) :=
            fun ⟨a, b⟩ ↦ b.elim (fun hr ↦ h21 ⟨a, hr⟩) (fun hr ↦ h22 ⟨a, hr⟩)
          simp [h11, h11', h21', h22', h33, h33', h2or]

/-- Initial condition for `pk1` at `n = 3`: `pk1 3 1 = 3`, `pk1 3 2 = 4`, `pk1 3 3 = 9`, and `0`
otherwise. -/
theorem pk1_three_eq (i : ℕ) :
    pk1 3 i = if i = 1 then 3 else if i = 2 then 4 else if i = 3 then 9 else 0 := by
  by_cases h1 : i = 1
  · subst h1; rw [ite_eq_left rfl, pk1_eq_sum_pk2 le_rfl (by decide), Finset.Icc_self,
      Finset.sum_singleton, pk2_three_eq]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : i = 2
    · subst h2; rw [ite_eq_left rfl, pk1_eq_sum_pk2 (by decide) (by decide),
        show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide), pk2_three_eq,
        pk2_three_eq]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : i = 3
      · subst h3; rw [ite_eq_left rfl, pk1_last_eq_pk2_self (by decide), pk2_three_eq]; decide
      · rw [ite_eq_right h3]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact pk1_eq_zero_of_lt_one_i
        · exact pk1_eq_zero_of_n_lt_i (by omega)

/-- Initial condition for `pk` at `n = 3`: `pk 3 = 16`. -/
theorem pk_three : pk 3 = 16 := by
  rw [pk_eq_sum_pk1 (by decide), show Finset.Icc 1 3 = {1, 2, 3} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    pk1_three_eq, pk1_three_eq, pk1_three_eq]; decide

end InitialConditions

/-! ### 2. Unified main recurrence theorem -/

section MainRecurrence

/-- Exact natural-number 6-branch recurrence for `pk2 n i r` when `4 ≤ n` and `1 ≤ r ≤ i ≤ n`
(with exact integer divisions guaranteed by `dvd_mul_pk2_pred` and `dvd_two_mul_pk2_sub`). -/
theorem pk2_rec_nat {n i r : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    pk2 n i r =
      if r = 1 then
        ∑ j ∈ Finset.Icc i (n - 1), pk1 (n - 1) j
      else if r = 2 ∧ i = 2 then
        2 * pk (n - 2)
      else if r = 2 ∧ i ≠ 2 then
        4 * pk2 (n - 1) (i - 1) 1
      else if i = r ∧ i < n then
        pk (n - r) * pk1 r r
      else if i = r ∧ i = n then
        n * pk2 (n - 1) (n - 1) (n - 1) / (n - 1) +
          ∑ r1 ∈ Finset.Icc 2 (n - 1),
            2 * n * pk2 (n - r1) (n - r1) (n - r1) / (n - r1)
      else
        r * pk2 (n - 1) (i - 1) (r - 1) / (r - 1) +
          r * pk2 (n - r + 1) (i - r + 1) 1 +
          ∑ r1 ∈ Finset.Icc 2 (r - 1),
            2 * r * pk2 (n - r1) (i - r1) (r - r1) / (r - r1) := by
  by_cases h1 : r = 1
  · subst h1; rw [ite_eq_left rfl]; exact pk2_rec_r_one (by omega) (by omega)
  · rw [ite_eq_right h1]
    by_cases h22 : r = 2 ∧ i = 2
    · rw [ite_eq_left h22, h22.1, h22.2]; exact pk2_rec_r_two_i_two (by omega)
    · rw [ite_eq_right h22]
      by_cases h2n : r = 2 ∧ i ≠ 2
      · rw [ite_eq_left h2n, h2n.1]; exact pk2_rec_r_two_i_ne_two h2n.2
      · rw [ite_eq_right h2n]
        have hr3 : 3 ≤ r := by omega
        by_cases hirn : i = r ∧ i < n
        · rw [ite_eq_left hirn, hirn.1]; exact pk2_rec_i_eq_r_lt_n_pk1 (by omega)
        · rw [ite_eq_right hirn]
          by_cases hirn' : i = r ∧ i = n
          · have hrn : r = n := hirn'.1.symm.trans hirn'.2
            rw [ite_eq_left hirn', hirn'.1, hrn]
            exact pk2_rec_i_eq_r_eq_n_nat hn
          · rw [ite_eq_right hirn']
            have hlt : r < i := by omega
            exact pk2_rec_otherwise_nat hn hr3 hlt hin

/-- Unified 6-branch recurrence over `ℚ` for `pk2 n i r` when `4 ≤ n` and `1 ≤ r ≤ i ≤ n`. -/
theorem pk2_rec_rat {n i r : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    (pk2 n i r : ℚ) =
      if r = 1 then
        ∑ j ∈ Finset.Icc i (n - 1), (pk1 (n - 1) j : ℚ)
      else if r = 2 ∧ i = 2 then
        2 * (pk (n - 2) : ℚ)
      else if r = 2 ∧ i ≠ 2 then
        4 * (pk2 (n - 1) (i - 1) 1 : ℚ)
      else if i = r ∧ i < n then
        (pk (n - r) : ℚ) * (pk1 r r : ℚ)
      else if i = r ∧ i = n then
        (n : ℚ) / (n - 1 : ℚ) * (pk2 (n - 1) (n - 1) (n - 1) : ℚ) +
          ∑ r1 ∈ Finset.Icc 2 (n - 1),
            (2 * n : ℚ) / (n - r1 : ℚ) * (pk2 (n - r1) (n - r1) (n - r1) : ℚ)
      else
        (r : ℚ) / (r - 1 : ℚ) * (pk2 (n - 1) (i - 1) (r - 1) : ℚ) +
          (r : ℚ) * (pk2 (n - r + 1) (i - r + 1) 1 : ℚ) +
          ∑ r1 ∈ Finset.Icc 2 (r - 1),
            (2 * r : ℚ) / (r - r1 : ℚ) * (pk2 (n - r1) (i - r1) (r - r1) : ℚ) := by
  by_cases h1 : r = 1
  · subst h1; rw [ite_eq_left rfl, pk2_rec_r_one (by omega) (by omega), Nat.cast_sum]
  · rw [ite_eq_right h1]
    by_cases h22 : r = 2 ∧ i = 2
    · rw [ite_eq_left h22, h22.1, h22.2, pk2_rec_r_two_i_two (by omega)]; push_cast; rfl
    · rw [ite_eq_right h22]
      by_cases h2n : r = 2 ∧ i ≠ 2
      · rw [ite_eq_left h2n, h2n.1, pk2_rec_r_two_i_ne_two h2n.2]; push_cast; rfl
      · rw [ite_eq_right h2n]
        have hr3 : 3 ≤ r := by omega
        by_cases hirn : i = r ∧ i < n
        · rw [ite_eq_left hirn, hirn.1, pk2_rec_i_eq_r_lt_n_pk1 (by omega), Nat.cast_mul]
        · rw [ite_eq_right hirn]
          by_cases hirn' : i = r ∧ i = n
          · have hrn : r = n := hirn'.1.symm.trans hirn'.2
            rw [ite_eq_left hirn', hirn'.1, hrn]
            exact pk2_rec_i_eq_r_eq_n hn
          · rw [ite_eq_right hirn']
            have hlt : r < i := by omega
            exact pk2_rec_otherwise hn hr3 hlt hin

/-- Bi-suffix form of `pk2_rec_rat` for every `(i, r) ∈ B_n^{(1)}(1234, 2134)` (`4 ≤ n`). -/
theorem pk2_rec_rat_of_mem_biSuffixSet1 {n i r : ℕ} (hn : 4 ≤ n)
    (hir : (i, r) ∈ biSuffixSet1 n {PatternPerm.perm1234, PatternPerm.perm2134}) :
    (pk2 n i r : ℚ) =
      if r = 1 then
        ∑ j ∈ Finset.Icc i (n - 1), (pk1 (n - 1) j : ℚ)
      else if r = 2 ∧ i = 2 then
        2 * (pk (n - 2) : ℚ)
      else if r = 2 ∧ i ≠ 2 then
        4 * (pk2 (n - 1) (i - 1) 1 : ℚ)
      else if i = r ∧ i < n then
        (pk (n - r) : ℚ) * (pk1 r r : ℚ)
      else if i = r ∧ i = n then
        (n : ℚ) / (n - 1 : ℚ) * (pk2 (n - 1) (n - 1) (n - 1) : ℚ) +
          ∑ r1 ∈ Finset.Icc 2 (n - 1),
            (2 * n : ℚ) / (n - r1 : ℚ) * (pk2 (n - r1) (n - r1) (n - r1) : ℚ)
      else
        (r : ℚ) / (r - 1 : ℚ) * (pk2 (n - 1) (i - 1) (r - 1) : ℚ) +
          (r : ℚ) * (pk2 (n - r + 1) (i - r + 1) 1 : ℚ) +
          ∑ r1 ∈ Finset.Icc 2 (r - 1),
            (2 * r : ℚ) / (r - r1 : ℚ) * (pk2 (n - r1) (i - r1) (r - r1) : ℚ) := by
  have hb := biSuffixSet1_schroder (by omega) hir
  rcases hb with ⟨hr, hri, hin1⟩ | hnn
  · exact pk2_rec_rat hn hr hri (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnn
    exact pk2_rec_rat hn (by omega) le_rfl le_rfl

/-- Unified enumeration of `{1234, 2134}`-avoiding parking functions via `pk`, `pk1`, and the
six-branch recurrence for `pk2` at `4 ≤ n` and `1 ≤ r ≤ i ≤ n`, together with `pk 0 = 1` and the
exact `pk2` values at `n = 1, 2, 3`. -/
theorem main_theorem_pk :
    pk 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → pk n = ∑ i ∈ Finset.Icc 1 n, pk1 n i) ∧
      (∀ n i : ℕ, 1 ≤ i → i ≤ n → pk1 n i = ∑ r ∈ Finset.Icc 1 i, pk2 n i r) ∧
      (∀ n i r : ℕ, 4 ≤ n → 1 ≤ r → r ≤ i → i ≤ n →
        (pk2 n i r : ℚ) =
          if r = 1 then
            ∑ j ∈ Finset.Icc i (n - 1), (pk1 (n - 1) j : ℚ)
          else if r = 2 ∧ i = 2 then
            2 * (pk (n - 2) : ℚ)
          else if r = 2 ∧ i ≠ 2 then
            4 * (pk2 (n - 1) (i - 1) 1 : ℚ)
          else if i = r ∧ i < n then
            (pk (n - r) : ℚ) * (pk1 r r : ℚ)
          else if i = r ∧ i = n then
            (n : ℚ) / (n - 1 : ℚ) * (pk2 (n - 1) (n - 1) (n - 1) : ℚ) +
              ∑ r1 ∈ Finset.Icc 2 (n - 1),
                (2 * n : ℚ) / (n - r1 : ℚ) * (pk2 (n - r1) (n - r1) (n - r1) : ℚ)
          else
            (r : ℚ) / (r - 1 : ℚ) * (pk2 (n - 1) (i - 1) (r - 1) : ℚ) +
              (r : ℚ) * (pk2 (n - r + 1) (i - r + 1) 1 : ℚ) +
              ∑ r1 ∈ Finset.Icc 2 (r - 1),
                (2 * r : ℚ) / (r - r1 : ℚ) * (pk2 (n - r1) (i - r1) (r - r1) : ℚ)) ∧
      (∀ i r : ℕ, pk2 1 i r = if i = 1 ∧ r = 1 then 1 else 0) ∧
      (∀ i r : ℕ, pk2 2 i r = if i = 1 ∧ r = 1 then 1 else if i = 2 ∧ r = 2 then 2 else 0) ∧
      (∀ i r : ℕ, pk2 3 i r =
        if i = 1 ∧ r = 1 then 3
        else if i = 2 ∧ (r = 1 ∨ r = 2) then 2
        else if i = 3 ∧ r = 3 then 9
        else 0) :=
  ⟨pk_zero, fun _ hn ↦ pk_eq_sum_pk1 hn, fun _ _ hi hin ↦ pk1_eq_sum_pk2 hi hin,
    fun _ _ _ hn hr hri hin ↦ pk2_rec_rat hn hr hri hin,
    pk2_one_eq, pk2_two_eq, pk2_three_eq⟩

end MainRecurrence

/-! ### 3. Verified polynomial-time DP evaluator and first 10 terms -/

section DynamicProgramming

/-- Compute the single DP entry `pk2 n i r` from a previously filled table `tbl` of length `n`
containing `(pk m, pk1Row m, pk2Grid m)` for `0 ≤ m < n`. -/
def dpStepEntry (tbl : List (ℕ × List ℕ × List (List ℕ))) (n i r : ℕ) : ℕ :=
  let get0 (m : ℕ) : ℕ := (tbl.getD m (0, [], [])).1
  let get1 (m a : ℕ) : ℕ := ((tbl.getD m (0, [], [])).2.1).getD a 0
  let get2 (m a b : ℕ) : ℕ := (((tbl.getD m (0, [], [])).2.2).getD a []).getD b 0
  if n = 0 then 0
  else if n = 1 then if i = 1 ∧ r = 1 then 1 else 0
  else if n = 2 then if i = 1 ∧ r = 1 then 1 else if i = 2 ∧ r = 2 then 2 else 0
  else if n = 3 then
    if i = 1 ∧ r = 1 then 3
    else if i = 2 ∧ (r = 1 ∨ r = 2) then 2
    else if i = 3 ∧ r = 3 then 9
    else 0
  else if r = 0 ∨ i < r ∨ n < i then 0
  else if r = 1 then
    ((List.range (n - i)).map fun k ↦ get1 (n - 1) (i + k)).sum
  else if r = 2 ∧ i = 2 then
    2 * get0 (n - 2)
  else if r = 2 ∧ i ≠ 2 then
    4 * get2 (n - 1) (i - 1) 1
  else if i = r ∧ i < n then
    get0 (n - r) * get1 r r
  else if i = r ∧ i = n then
    n * get2 (n - 1) (n - 1) (n - 1) / (n - 1) +
      ((List.range (n - 2)).map fun k ↦
        2 * n * get2 (n - (k + 2)) (n - (k + 2)) (n - (k + 2)) / (n - (k + 2))).sum
  else
    r * get2 (n - 1) (i - 1) (r - 1) / (r - 1) +
      r * get2 (n - r + 1) (i - r + 1) 1 +
      ((List.range (r - 2)).map fun k ↦
        2 * r * get2 (n - (k + 2)) (i - (k + 2)) (r - (k + 2)) / (r - (k + 2))).sum

/-- Definitional unfolding of `Papers.arxiv_2609_28650.dpStepEntry`. -/
theorem dpStepEntry_def (tbl : List (ℕ × List ℕ × List (List ℕ))) (n i r : ℕ) :
    dpStepEntry tbl n i r =
      let get0 (m : ℕ) : ℕ := (tbl.getD m (0, [], [])).1
      let get1 (m a : ℕ) : ℕ := ((tbl.getD m (0, [], [])).2.1).getD a 0
      let get2 (m a b : ℕ) : ℕ := (((tbl.getD m (0, [], [])).2.2).getD a []).getD b 0
      if n = 0 then 0
      else if n = 1 then if i = 1 ∧ r = 1 then 1 else 0
      else if n = 2 then if i = 1 ∧ r = 1 then 1 else if i = 2 ∧ r = 2 then 2 else 0
      else if n = 3 then
        if i = 1 ∧ r = 1 then 3
        else if i = 2 ∧ (r = 1 ∨ r = 2) then 2
        else if i = 3 ∧ r = 3 then 9
        else 0
      else if r = 0 ∨ i < r ∨ n < i then 0
      else if r = 1 then
        ((List.range (n - i)).map fun k ↦ get1 (n - 1) (i + k)).sum
      else if r = 2 ∧ i = 2 then
        2 * get0 (n - 2)
      else if r = 2 ∧ i ≠ 2 then
        4 * get2 (n - 1) (i - 1) 1
      else if i = r ∧ i < n then
        get0 (n - r) * get1 r r
      else if i = r ∧ i = n then
        n * get2 (n - 1) (n - 1) (n - 1) / (n - 1) +
          ((List.range (n - 2)).map fun k ↦
            2 * n * get2 (n - (k + 2)) (n - (k + 2)) (n - (k + 2)) / (n - (k + 2))).sum
      else
        r * get2 (n - 1) (i - 1) (r - 1) / (r - 1) +
          r * get2 (n - r + 1) (i - r + 1) 1 +
          ((List.range (r - 2)).map fun k ↦
            2 * r * get2 (n - (k + 2)) (i - (k + 2)) (r - (k + 2)) / (r - (k + 2))).sum := rfl

/-- Build the DP level `(pk n, pk1Row n, pk2Grid n)` for `n = tbl.length` from `tbl`. -/
def dpNextLevel (tbl : List (ℕ × List ℕ × List (List ℕ))) : ℕ × List ℕ × List (List ℕ) :=
  let n := tbl.length
  let grid : List (List ℕ) :=
    (List.range (n + 1)).map fun i ↦ (List.range (i + 1)).map fun r ↦ dpStepEntry tbl n i r
  let row1 : List ℕ := grid.map List.sum
  let val0 : ℕ := if n = 0 then 1 else row1.sum
  (val0, row1, grid)

/-- Definitional unfolding of `Papers.arxiv_2609_28650.dpNextLevel`. -/
theorem dpNextLevel_def (tbl : List (ℕ × List ℕ × List (List ℕ))) :
    dpNextLevel tbl =
      let n := tbl.length
      let grid : List (List ℕ) :=
        (List.range (n + 1)).map fun i ↦ (List.range (i + 1)).map fun r ↦ dpStepEntry tbl n i r
      let row1 : List ℕ := grid.map List.sum
      let val0 : ℕ := if n = 0 then 1 else row1.sum
      (val0, row1, grid) := rfl

/-- Bottom-up DP table of levels `0, 1, ..., n` (length `n + 1`). -/
def pkDPTable : ℕ → List (ℕ × List ℕ × List (List ℕ))
  | 0 => [dpNextLevel []]
  | n + 1 =>
    let tbl := pkDPTable n
    tbl ++ [dpNextLevel tbl]

/-- Base case of `pkDPTable` at `0`. -/
@[simp, grind =] theorem pkDPTable_zero : pkDPTable 0 = [dpNextLevel []] := rfl

/-- Recursive step of `pkDPTable` at `n + 1`. -/
@[simp, grind =] theorem pkDPTable_succ (n : ℕ) :
    pkDPTable (n + 1) = pkDPTable n ++ [dpNextLevel (pkDPTable n)] := rfl

/-- DP-evaluated total count `pk(n)`. -/
def pkDP (n : ℕ) : ℕ := ((pkDPTable n).getD n (0, [], [])).1

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pkDP`. -/
theorem pkDP_def (n : ℕ) : pkDP n = ((pkDPTable n).getD n (0, [], [])).1 := rfl

/-- DP-evaluated final-value count `pk(n, i)`. -/
def pk1DP (n i : ℕ) : ℕ := (((pkDPTable n).getD n (0, [], [])).2.1).getD i 0

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk1DP`. -/
theorem pk1DP_def (n i : ℕ) : pk1DP n i = (((pkDPTable n).getD n (0, [], [])).2.1).getD i 0 := rfl

/-- DP-evaluated length-1 bi-suffix count `pk(n, i, r)`. -/
def pk2DP (n i r : ℕ) : ℕ := ((((pkDPTable n).getD n (0, [], [])).2.2).getD i []).getD r 0

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk2DP`. -/
theorem pk2DP_def (n i r : ℕ) :
    pk2DP n i r = ((((pkDPTable n).getD n (0, [], [])).2.2).getD i []).getD r 0 := rfl

private lemma list_sum_map_range (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma sum_range_shift_eq_sum_Icc (a b : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (b + 1 - a), f (a + k) = ∑ j ∈ Finset.Icc a b, f j := by
  by_cases hab : a ≤ b + 1
  · refine Finset.sum_bij (fun k _ ↦ a + k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right a k,
        by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun j hj ↦ ⟨j - a, Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp hj; omega), by
        have := Finset.mem_Icc.mp hj; omega⟩)
      fun _ _ ↦ rfl
  · rw [show b + 1 - a = 0 by omega, Finset.range_zero, Finset.sum_empty,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma pkDPTable_length (n : ℕ) : (pkDPTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pkDPTable, ih]

private lemma pkDPTable_getD_of_le {m n : ℕ} (hm : m ≤ n) :
    (pkDPTable n).getD m (0, [], []) = (pkDPTable m).getD m (0, [], []) := by
  induction n with
  | zero => obtain rfl : m = 0 := (by omega); rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hlen : m < (pkDPTable n).length := by rw [pkDPTable_length]; omega
      rw [pkDPTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
        ← List.getD_eq_getElem?_getD, ih (by omega)]

private def dpPrevTable : ℕ → List (ℕ × List ℕ × List (List ℕ))
  | 0 => []
  | n + 1 => pkDPTable n

private lemma dpPrevTable_length (n : ℕ) : (dpPrevTable n).length = n := by
  cases n with
  | zero => rfl
  | succ n => exact pkDPTable_length n

private lemma pkDPTable_getD_self (n : ℕ) :
    (pkDPTable n).getD n (0, [], []) = dpNextLevel (dpPrevTable n) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [pkDPTable, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [pkDPTable_length]),
      pkDPTable_length, Nat.sub_self]
    rfl

private lemma get_dpPrevTable_of_lt {m n : ℕ} (hm : m < n) :
    ((dpPrevTable n).getD m (0, [], [])).1 = pkDP m ∧
    (∀ a, (((dpPrevTable n).getD m (0, [], [])).2.1).getD a 0 = pk1DP m a) ∧
    (∀ a b, ((((dpPrevTable n).getD m (0, [], [])).2.2).getD a []).getD b 0 = pk2DP m a b) := by
  cases n with
  | zero => omega
  | succ k =>
    have h := pkDPTable_getD_of_le (Nat.lt_succ_iff.mp hm)
    change (pkDPTable k).getD m (0, [], []) = (pkDPTable m).getD m (0, [], []) at h
    exact ⟨congrArg Prod.fst h,
      fun a ↦ congrArg (fun p ↦ p.2.1.getD a 0) h,
      fun a b ↦ congrArg (fun p ↦ (p.2.2.getD a []).getD b 0) h⟩

private lemma getD_map_range {α : Type*} (k i : ℕ) (f : ℕ → α) (d : α) :
    ((List.range k).map f).getD i d = if i < k then f i else d := by
  have hlen : ((List.range k).map f).length = k := by simp
  by_cases hi : i < k
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_map, List.getElem_range, ite_eq_left hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      ite_eq_right hi]

private lemma pk2DP_eq_dpStepEntry {n i r : ℕ} (hri : r ≤ i) (hin : i ≤ n) :
    pk2DP n i r = dpStepEntry (dpPrevTable n) n i r := by
  change ((((pkDPTable n).getD n (0, [], [])).2.2).getD i []).getD r 0 = _
  rw [pkDPTable_getD_self n, dpNextLevel, dpPrevTable_length]
  dsimp only
  rw [getD_map_range (n + 1) i _ [], ite_eq_left (by omega),
    getD_map_range (i + 1) r _ 0, ite_eq_left (by omega)]

private lemma pk2DP_eq_zero_of_not_bounds {n i r : ℕ} (h : ¬ (r ≤ i ∧ i ≤ n)) :
    pk2DP n i r = 0 := by
  change ((((pkDPTable n).getD n (0, [], [])).2.2).getD i []).getD r 0 = 0
  rw [pkDPTable_getD_self n, dpNextLevel, dpPrevTable_length]
  dsimp only
  rw [getD_map_range (n + 1) i _ []]
  by_cases hin : i ≤ n
  · rw [ite_eq_left (by omega), getD_map_range (i + 1) r _ 0, ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]; rfl

private lemma pk1DP_eq_sum_pk2DP (n i : ℕ) :
    pk1DP n i = if i ≤ n then ∑ r ∈ Finset.range (i + 1), pk2DP n i r else 0 := by
  change (((pkDPTable n).getD n (0, [], [])).2.1).getD i 0 = _
  rw [pkDPTable_getD_self n, dpNextLevel, dpPrevTable_length]
  dsimp only
  rw [List.map_map, getD_map_range (n + 1) i _ 0]
  by_cases hin : i ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left hin]
    have hcongr : (List.range (i + 1)).map (fun r ↦ dpStepEntry (dpPrevTable n) n i r) =
        (List.range (i + 1)).map (fun r ↦ pk2DP n i r) :=
      List.map_congr_left fun r hr ↦
        (pk2DP_eq_dpStepEntry (Nat.lt_succ_iff.mp (List.mem_range.mp hr)) hin).symm
    change ((List.range (i + 1)).map (fun r ↦ dpStepEntry (dpPrevTable n) n i r)).sum = _
    rw [hcongr, list_sum_map_range]
  · rw [ite_eq_right (by omega), ite_eq_right hin]

private lemma pkDP_eq_sum_pk1DP (n : ℕ) :
    pkDP n = if n = 0 then 1 else ∑ i ∈ Finset.range (n + 1), pk1DP n i := by
  change ((pkDPTable n).getD n (0, [], [])).1 = _
  rw [pkDPTable_getD_self n, dpNextLevel, dpPrevTable_length]
  dsimp only
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn, List.map_map]
    have hcongr : (List.range (n + 1)).map
          (List.sum ∘ fun i ↦ (List.range (i + 1)).map (dpStepEntry (dpPrevTable n) n i)) =
        (List.range (n + 1)).map (pk1DP n) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      rw [pk1DP_eq_sum_pk2DP, ite_eq_left hin]
      dsimp only [Function.comp_def]
      rw [list_sum_map_range]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      exact (pk2DP_eq_dpStepEntry (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hin).symm
    rw [hcongr, list_sum_map_range]

private lemma pk2DP_eq_pk2_step {n : ℕ}
    (ih : ∀ m < n, (∀ i r : ℕ, pk2DP m i r = pk2 m i r) ∧
      (∀ i : ℕ, pk1DP m i = pk1 m i) ∧ pkDP m = pk m)
    (i r : ℕ) : pk2DP n i r = pk2 n i r := by
  by_cases hbounds : r ≤ i ∧ i ≤ n
  · rw [pk2DP_eq_dpStepEntry hbounds.1 hbounds.2, dpStepEntry]
    by_cases hn0 : n = 0
    · subst hn0; rw [ite_eq_left rfl, pk2_def, dite_eq_right (Nat.lt_irrefl 0)]
    · rw [ite_eq_right hn0]
      by_cases hn1 : n = 1
      · subst hn1; rw [ite_eq_left rfl, pk2_one_eq]
      · rw [ite_eq_right hn1]
        by_cases hn2 : n = 2
        · subst hn2; rw [ite_eq_left rfl, pk2_two_eq]
        · rw [ite_eq_right hn2]
          by_cases hn3 : n = 3
          · subst hn3; rw [ite_eq_left rfl, pk2_three_eq]
          · rw [ite_eq_right hn3]
            have hn4 : 4 ≤ n := by omega
            by_cases hr0 : r = 0
            · subst hr0; rw [ite_eq_left (Or.inl rfl), pk2_eq_zero_of_lt_one_r Nat.one_pos]
            · rw [ite_eq_right (by omega : ¬ (r = 0 ∨ i < r ∨ n < i))]
              have hr1 : 1 ≤ r := by omega
              rw [pk2_rec_nat hn4 hr1 hbounds.1 hbounds.2]
              dsimp only
              have hprev := fun m (hm : m < n) ↦ get_dpPrevTable_of_lt hm
              by_cases hreq1 : r = 1
              · subst hreq1; rw [ite_eq_left rfl, ite_eq_left rfl, list_sum_map_range]
                have hsub_eq : ∑ k ∈ Finset.range (n - i),
                    ((dpPrevTable n).getD (n - 1) (0, [], [])).2.1.getD (i + k) 0 =
                    ∑ k ∈ Finset.range (n - 1 + 1 - i), pk1 (n - 1) (i + k) := by
                  rw [show n - 1 + 1 - i = n - i by omega]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [(hprev (n - 1) (by omega)).2.1 (i + k), (ih (n - 1) (by omega)).2.1]
                rw [hsub_eq, sum_range_shift_eq_sum_Icc]
              · rw [ite_eq_right hreq1, ite_eq_right hreq1]
                by_cases h22 : r = 2 ∧ i = 2
                · rw [ite_eq_left h22, ite_eq_left h22,
                    (hprev (n - 2) (by omega)).1, (ih (n - 2) (by omega)).2.2]
                · rw [ite_eq_right h22, ite_eq_right h22]
                  by_cases h2n : r = 2 ∧ i ≠ 2
                  · rw [ite_eq_left h2n, ite_eq_left h2n,
                      (hprev (n - 1) (by omega)).2.2 (i - 1) 1, (ih (n - 1) (by omega)).1]
                  · rw [ite_eq_right h2n, ite_eq_right h2n]
                    have hr3 : 3 ≤ r := by omega
                    by_cases hirn : i = r ∧ i < n
                    · rw [ite_eq_left hirn, ite_eq_left hirn,
                        (hprev (n - r) (by omega)).1, (ih (n - r) (by omega)).2.2,
                        (hprev r (by omega)).2.1 r, (ih r (by omega)).2.1 r]
                    · rw [ite_eq_right hirn, ite_eq_right hirn]
                      by_cases hirn' : i = r ∧ i = n
                      · rw [ite_eq_left hirn', ite_eq_left hirn',
                          (hprev (n - 1) (by omega)).2.2 (n - 1) (n - 1),
                          (ih (n - 1) (by omega)).1, list_sum_map_range]
                        congr 1
                        have hsum : ∑ k ∈ Finset.range (n - 2),
                            2 * n * ((((dpPrevTable n).getD (n - (k + 2))
                              (0, [], [])).2.2).getD (n - (k + 2)) []).getD (n - (k + 2)) 0 /
                              (n - (k + 2)) =
                            ∑ k ∈ Finset.range (n - 1 + 1 - 2),
                              2 * n * pk2 (n - (2 + k)) (n - (2 + k)) (n - (2 + k)) /
                                (n - (2 + k)) := by
                          rw [show n - 1 + 1 - 2 = n - 2 by omega]
                          refine Finset.sum_congr rfl fun k hk ↦ ?_
                          have hk_lt : k < n - 2 := Finset.mem_range.mp hk
                          rw [(hprev (n - (k + 2)) (by omega)).2.2,
                            (ih (n - (k + 2)) (by omega)).1, add_comm k 2]
                        rw [hsum]
                        exact sum_range_shift_eq_sum_Icc 2 (n - 1) fun r1 ↦
                          2 * n * pk2 (n - r1) (n - r1) (n - r1) / (n - r1)
                      · rw [ite_eq_right hirn', ite_eq_right hirn']
                        rw [(hprev (n - 1) (by omega)).2.2 (i - 1) (r - 1),
                          (ih (n - 1) (by omega)).1,
                          (hprev (n - r + 1) (by omega)).2.2 (i - r + 1) 1,
                          (ih (n - r + 1) (by omega)).1, list_sum_map_range]
                        congr 1
                        have hsum : ∑ k ∈ Finset.range (r - 2),
                            2 * r * ((((dpPrevTable n).getD (n - (k + 2))
                              (0, [], [])).2.2).getD (i - (k + 2)) []).getD (r - (k + 2)) 0 /
                              (r - (k + 2)) =
                            ∑ k ∈ Finset.range (r - 1 + 1 - 2),
                              2 * r * pk2 (n - (2 + k)) (i - (2 + k)) (r - (2 + k)) /
                                (r - (2 + k)) := by
                          rw [show r - 1 + 1 - 2 = r - 2 by omega]
                          refine Finset.sum_congr rfl fun k hk ↦ ?_
                          have hk_lt : k < r - 2 := Finset.mem_range.mp hk
                          rw [(hprev (n - (k + 2)) (by omega)).2.2,
                            (ih (n - (k + 2)) (by omega)).1, add_comm k 2]
                        rw [hsum]
                        exact sum_range_shift_eq_sum_Icc 2 (r - 1) fun r1 ↦
                          2 * r * pk2 (n - r1) (i - r1) (r - r1) / (r - r1)
  · rw [pk2DP_eq_zero_of_not_bounds hbounds]
    by_cases hin : i ≤ n
    · exact (pk2_eq_zero_of_i_lt_r (by omega)).symm
    · exact (pk2_eq_zero_of_n_lt_i (by omega)).symm

private lemma pkDP_spec_strong (n : ℕ) :
    (∀ i r : ℕ, pk2DP n i r = pk2 n i r) ∧
    (∀ i : ℕ, pk1DP n i = pk1 n i) ∧
    pkDP n = pk n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h2 : ∀ i r : ℕ, pk2DP n i r = pk2 n i r := pk2DP_eq_pk2_step ih
    have h1 : ∀ i : ℕ, pk1DP n i = pk1 n i := fun i ↦ by
      rw [pk1DP_eq_sum_pk2DP]
      by_cases hn0 : n = 0
      · subst hn0; rw [pk1_eq_zero_of_zero_n]
        split_ifs with hi0
        · obtain rfl : i = 0 := by omega
          simp [h2 0 0, pk2_def]
        · rfl
      · by_cases hi0 : i = 0
        · subst hi0; rw [ite_eq_left (Nat.zero_le n), Finset.range_one, Finset.sum_singleton,
            h2 0 0, pk2_eq_zero_of_lt_one_r Nat.one_pos, pk1_eq_zero_of_lt_one_i]
        · by_cases hin : i ≤ n
          · rw [ite_eq_left hin, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos i),
              Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, h2 i 0,
              pk2_eq_zero_of_lt_one_r Nat.one_pos, zero_add, pk1_eq_sum_pk2 (by omega) hin]
            exact Finset.sum_congr rfl fun r _ ↦ h2 i r
          · rw [ite_eq_right hin, pk1_eq_zero_of_n_lt_i (by omega)]
    have h0 : pkDP n = pk n := by
      rw [pkDP_eq_sum_pk1DP]
      by_cases hn0 : n = 0
      · subst hn0; rw [ite_eq_left rfl, pk_zero]
      · rw [ite_eq_right hn0, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
          Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, h1 0, pk1_eq_zero_of_lt_one_i,
          zero_add, pk_eq_sum_pk1 (by omega)]
        exact Finset.sum_congr rfl fun i _ ↦ h1 i
    exact ⟨h2, h1, h0⟩

/-- Equivalence between `pk2DP n i r` and `pk2 n i r` for all `n, i, r : ℕ`. -/
theorem pk2DP_eq_pk2 (n i r : ℕ) : pk2DP n i r = pk2 n i r := (pkDP_spec_strong n).1 i r

/-- Equivalence between `pk1DP n i` and `pk1 n i` for all `n, i : ℕ`. -/
theorem pk1DP_eq_pk1 (n i : ℕ) : pk1DP n i = pk1 n i := (pkDP_spec_strong n).2.1 i

/-- Equivalence between `pkDP n` and `pk n` for all `n : ℕ`. -/
theorem pkDP_eq_pk (n : ℕ) : pkDP n = pk n := (pkDP_spec_strong n).2.2

private lemma pkDP_eq_get0_of_le {m n : ℕ} (hm : m ≤ n) :
    pk m = ((pkDPTable n).getD m (0, [], [])).1 := by
  rw [← pkDP_eq_pk m, pkDP, pkDPTable_getD_of_le hm]

/-- Exact evaluation of `pk n` for `0 ≤ n ≤ 10`:
`[pk 0, pk 1, ..., pk 10] = [1, 1, 3, 16, 89, 534, 3394, 22447, 152901, 1065508, 7560824]`. -/
theorem pk_eval_first_terms :
    [pk 0, pk 1, pk 2, pk 3, pk 4, pk 5, pk 6, pk 7, pk 8, pk 9, pk 10] =
      [1, 1, 3, 16, 89, 534, 3394, 22447, 152901, 1065508, 7560824] := by
  let tbl := pkDPTable 10
  have h : ∀ m ≤ 10, pk m = (tbl.getD m (0, [], [])).1 := fun m hm ↦ pkDP_eq_get0_of_le hm
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide)]
  decide

end DynamicProgramming

/-! ### 4. Intended-domain non-vacuity witnesses -/

section NonVacuityWitness

/-- The `{1234, 2134}`-avoiding permutation `15324` on `Fin 5` (`0 ↦ 0, 1 ↦ 4, 2 ↦ 2, 3 ↦ 1,
4 ↦ 3`). -/
def perm15324 : Equiv.Perm (Fin 5) where
  toFun := ![0, 4, 2, 1, 3]
  invFun := ![0, 3, 2, 4, 1]
  left_inv := by decide
  right_inv := by decide

/-- Definitional unfolding of `Papers.arxiv_2609_28650.perm15324`. -/
theorem perm15324_def :
    perm15324 =
      ({ toFun := ![0, 4, 2, 1, 3]
         invFun := ![0, 3, 2, 4, 1]
         left_inv := by decide
         right_inv := by decide } : Equiv.Perm (Fin 5)) := rfl

private lemma perm2413_mem_A1234 : perm2413 ∈ A1234 4 := by
  rw [mem_A1234_iff]
  intro i j k l hij hjk hkl ⟨hik, hjk', hkl'⟩
  have hij_v : i.val < j.val := hij
  have hjk_v : j.val < k.val := hjk
  have hkl_v : k.val < l.val := hkl
  have hl_lt : l.val < 4 := l.isLt
  have hi : i = 0 := Fin.ext (by dsimp; omega)
  have hj : j = 1 := Fin.ext (by dsimp; omega)
  have hk : k = 2 := Fin.ext (by dsimp; omega)
  have hl : l = 3 := Fin.ext (by dsimp; omega)
  subst hi hj hk hl
  exact absurd hik (by decide)

private lemma perm15324_mem_A1234 : perm15324 ∈ A1234 5 := by
  rw [mem_A1234_iff]
  intro i j k l hij hjk hkl ⟨hik, hjk', hkl'⟩
  have hij_v : i.val < j.val := hij
  have hjk_v : j.val < k.val := hjk
  have hkl_v : k.val < l.val := hkl
  have hl_lt : l.val < 5 := l.isLt
  have hk_ge : 2 ≤ k.val := by omega
  rcases Nat.eq_or_lt_of_le hk_ge with hk2 | hk3
  · have hi0 : i = 0 := Fin.ext (by dsimp; omega)
    have hj1 : j = 1 := Fin.ext (by dsimp; omega)
    have hk2' : k = 2 := Fin.ext hk2.symm
    subst hi0 hj1 hk2'
    exact absurd hjk' (by decide)
  · have hk3' : k = 3 := Fin.ext (by omega)
    subst hk3'
    have hpi : (perm15324 i).val < 1 := hik
    have hpj : (perm15324 j).val < 1 := hjk'
    have hij_ne : i ≠ j := hij.ne
    exact hij_ne (perm15324.injective (Fin.ext (by omega)))

/-- Intended-domain non-vacuity witness at `n = 4` and `n = 5`:
- `perm2413 ∈ A1234 4`, the non-permutation parking function `![2, 0, 2, 0]` belongs to
  `pkFunctions 4 {perm1234, perm2134}`, `(3, 2) ∈ biSuffixSet1 4 {perm1234, perm2134}`,
  `pk2 4 3 2 = 8`, `pk2 4 4 4 = 28`, and `pk 4 = 89`.
- `perm15324 ∈ A1234 5`, `![0, 3, 2, 2, 0] ∈ pkFunctions 5 {perm1234, perm2134}`,
  `(4, 3) ∈ biSuffixSet1 5 {perm1234, perm2134}`, and `pk2 5 4 3 = 30`. -/
theorem witness_pk_fin4_and_fin5 :
    perm2413 ∈ A1234 4 ∧
      (![2, 0, 2, 0] : Fin 4 → Fin 4) ∈
        pkFunctions 4 {PatternPerm.perm1234, PatternPerm.perm2134} ∧
      (3, 2) ∈ biSuffixSet1 4 {PatternPerm.perm1234, PatternPerm.perm2134} ∧
      pk2 4 3 2 = 8 ∧ pk2 4 4 4 = 28 ∧ pk 4 = 89 ∧
      perm15324 ∈ A1234 5 ∧
      (![0, 3, 2, 2, 0] : Fin 5 → Fin 5) ∈
        pkFunctions 5 {PatternPerm.perm1234, PatternPerm.perm2134} ∧
      (4, 3) ∈ biSuffixSet1 5 {PatternPerm.perm1234, PatternPerm.perm2134} ∧
      pk2 5 4 3 = 30 := by
  have hx4 : (![2, 0, 2, 0] : Fin 4 → Fin 4) ∈
      pkFunctions 4 {PatternPerm.perm1234, PatternPerm.perm2134} :=
    mem_pkFunctions_iff_parkPerm?.mpr
      ⟨perm2413, A1234_def 4 ▸ perm2413_mem_A1234, by decide⟩
  have hbs4 : (3, 2) ∈ biSuffixSet1 4 {PatternPerm.perm1234, PatternPerm.perm2134} :=
    mem_biSuffixSet1.mpr ⟨by decide, perm2413, A1234_def 4 ▸ perm2413_mem_A1234, by decide⟩
  have hx5 : (![0, 3, 2, 2, 0] : Fin 5 → Fin 5) ∈
      pkFunctions 5 {PatternPerm.perm1234, PatternPerm.perm2134} :=
    mem_pkFunctions_iff_parkPerm?.mpr
      ⟨perm15324, A1234_def 5 ▸ perm15324_mem_A1234, by decide⟩
  have hbs5 : (4, 3) ∈ biSuffixSet1 5 {PatternPerm.perm1234, PatternPerm.perm2134} :=
    mem_biSuffixSet1.mpr ⟨by decide, perm15324, A1234_def 5 ▸ perm15324_mem_A1234, by decide⟩
  let tbl := pkDPTable 5
  have h432 : pk2 4 3 2 = ((((tbl.getD 4 (0, [], [])).2.2).getD 3 []).getD 2 0) := by
    rw [← pk2DP_eq_pk2, pk2DP, pkDPTable_getD_of_le (m := 4) (n := 5) (by decide)]
  have h444 : pk2 4 4 4 = ((((tbl.getD 4 (0, [], [])).2.2).getD 4 []).getD 4 0) := by
    rw [← pk2DP_eq_pk2, pk2DP, pkDPTable_getD_of_le (m := 4) (n := 5) (by decide)]
  have h4 : pk 4 = (tbl.getD 4 (0, [], [])).1 := pkDP_eq_get0_of_le (by decide)
  have h543 : pk2 5 4 3 = ((((tbl.getD 5 (0, [], [])).2.2).getD 4 []).getD 3 0) :=
    (pk2DP_eq_pk2 5 4 3).symm
  refine ⟨perm2413_mem_A1234, hx4, hbs4, ?_, ?_, ?_, perm15324_mem_A1234, hx5, hbs5, ?_⟩
  · rw [h432]; decide
  · rw [h444]; decide
  · rw [h4]; decide
  · rw [h543]; decide

end NonVacuityWitness

end Papers.arxiv_2609_28650

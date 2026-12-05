module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Jarnik
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Papers.arxiv_2604_00587.SparseSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Symbolic Seed Map and H\"older Continuity

This module formalizes the symbolic cylinder pieces $F(\ell_1, \dots, \ell_L)$, the digit-deletion
seed map $f : F \to \widetilde{X}_M$, index compression and expansion between full and non-inserted
digit positions, two-sided `evalSeq` cylinder separation bounds, exponential growth of inserted
digits, continuant omission sensitivity bounds, and the $(1 - \varepsilon)$-H\"older continuity of
the seed map from Andreas Rusu and Gabriela Ileana Sebe, "Hausdorff Dimension of Growth Rate Level
Sets in $\theta$-expansions" (`arXiv:2604.00587v1`).

## Main declarations

* `insertedCount`, `deletedIdx`, `expandIdx`: counting, compression, and order-preserving
  expansion of non-inserted digit indices outside $\{n_k\}_{k \ge N_0}$.
* `sparseSeq_add_two_le_succ`, `not_isInsertedIndex_succ_of_isInsertedIndex`: minimum gap `2`
  between consecutive sparse insertion indices for `k ≥ 2`.
* `cylinderPiece`, `seedDigit`, `seedMap`, `seedMap_mem_unrestrictedBoundedDigitsSet`,
  `natDigit_seedMap`, `seedMap_injOn`: symbolic cylinder pieces, seed digit sequences, and the
  injective seed map into the bounded-digit set.
* `evalSeq_eq_mobiusEval`, `evalSeq_dist_bounds`: M\"obius tail decomposition and two-sided
  distance bounds between canonical sequence codings.
* `inserted_digit_le_exp_bound`, `convDen_deleted_le_and_mul_bound`: exponential upper bounds on
  inserted digits and two-sided continuant comparison under sparse digit deletion.
* `seedMap_holder_on_rawConstructedSubset`, `seedMap_holder_on_constructedSubset`,
  `lem_holder_continuity`: $(1 - \varepsilon)$-H\"older continuity of `seedMap θ N₀` on
  `rawConstructedSubset`, `constructedSubset`, and `cylinderPiece θ m M N₀ L α a` for every
  $\varepsilon > 0$.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 3.3.1, Definition 3.8: `cylinderPiece`, `seedDigit`, `seedMap`.
  - Section 3.3.1, Lemma 3.9:
    `seedMap_holder_on_rawConstructedSubset`, `seedMap_holder_on_constructedSubset`,
    `lem_holder_continuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00587

/-! ### Index Compression and Expansion -/

/-- Number of sparse insertion positions `sparseSeq k` with `N₀ ≤ k` and `sparseSeq k ≤ n`. -/
noncomputable def insertedCount (N₀ n : ℕ) : ℕ :=
  ((Finset.Icc N₀ n).filter fun k ↦ sparseSeq k ≤ n).card

/-- Definitional unfolding of `insertedCount`. -/
theorem insertedCount_def (N₀ n : ℕ) :
    insertedCount N₀ n = ((Finset.Icc N₀ n).filter fun k ↦ sparseSeq k ≤ n).card := by rfl

private lemma mem_insertedFilter_iff {N₀ n k : ℕ} :
    k ∈ (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n) ↔ N₀ ≤ k ∧ sparseSeq k ≤ n := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
    fun h ↦ ⟨⟨h.1, le_trans (Nat.le_succ k) (le_trans (succ_le_sparseSeq k) h.2)⟩, h.2⟩⟩

/-- At `n = 0`, `insertedCount N₀ 0` equals `0`. -/
@[simp] theorem insertedCount_zero (N₀ : ℕ) : insertedCount N₀ 0 = 0 := by
  rw [insertedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk; rw [mem_insertedFilter_iff] at hk; have := sparseSeq_pos k; omega

/-- `insertedCount N₀` is monotone in `n`. -/
theorem insertedCount_mono (N₀ : ℕ) : Monotone (insertedCount N₀) := by
  intro a b hab; rw [insertedCount_def, insertedCount_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_insertedFilter_iff] at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩

/-- When `n + 1` is an inserted index, `insertedCount N₀ (n + 1) = insertedCount N₀ n + 1`. -/
theorem insertedCount_succ_of_inserted {N₀ n : ℕ} (h : IsInsertedIndex N₀ (n + 1)) :
    insertedCount N₀ (n + 1) = insertedCount N₀ n + 1 := by
  rw [isInsertedIndex_def] at h; obtain ⟨k₀, hk₀N, hk₀_eq⟩ := h
  rw [insertedCount_def, insertedCount_def]
  have hk₀_not : k₀ ∉ (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n) := by
    rw [mem_insertedFilter_iff]; omega
  have hset : (Finset.Icc N₀ (n + 1)).filter (fun k ↦ sparseSeq k ≤ n + 1) =
      insert k₀ ((Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n)) := by
    ext k; rw [Finset.mem_insert, mem_insertedFilter_iff, mem_insertedFilter_iff]
    refine ⟨fun ⟨hkN, hsp⟩ ↦ ?_, fun h' ↦ ?_⟩
    · rcases eq_or_lt_of_le hsp with heq | hlt
      · exact Or.inl (strictMono_sparseSeq.injective (heq.trans hk₀_eq.symm))
      · exact Or.inr ⟨hkN, Nat.lt_succ_iff.mp hlt⟩
    · rcases h' with rfl | ⟨hkN, hsp⟩
      · exact ⟨hk₀N, hk₀_eq.le⟩
      · exact ⟨hkN, Nat.le_succ_of_le hsp⟩
  rw [hset, Finset.card_insert_of_notMem hk₀_not]

/-- When `n + 1` is not an inserted index, `insertedCount N₀ (n + 1) = insertedCount N₀ n`. -/
theorem insertedCount_succ_of_not_inserted {N₀ n : ℕ} (h : ¬ IsInsertedIndex N₀ (n + 1)) :
    insertedCount N₀ (n + 1) = insertedCount N₀ n := by
  rw [insertedCount_def, insertedCount_def]; congr 1; ext k
  rw [mem_insertedFilter_iff, mem_insertedFilter_iff]
  refine and_congr_right fun hkN ↦ ⟨fun hle ↦ ?_, Nat.le_succ_of_le⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact absurd ⟨k, hkN, heq⟩ h
  · exact Nat.lt_succ_iff.mp hlt

/-- Upper bound `insertedCount N₀ n ≤ n - N₀`. -/
theorem insertedCount_le_sub (N₀ n : ℕ) : insertedCount N₀ n ≤ n - N₀ := by
  rw [insertedCount_def, ← Nat.card_Ico N₀ n]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_insertedFilter_iff] at hk
  exact Finset.mem_Ico.mpr ⟨hk.1, lt_of_lt_of_le (Nat.lt_succ_self k)
    (le_trans (succ_le_sparseSeq k) hk.2)⟩

private lemma rpow_fourth_four {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_fourth_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 3 = x ^ ((3 : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_fourths_sub_ge {k : ℕ} (hk : 1 ≤ k) :
    3 / (4 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
      ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (k : ℝ) ^ ((3 : ℝ) / 4) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  set a : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4)
  set b : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hk_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hk1_pos _
  have hb4_sub : b ^ 4 - a ^ 4 = 1 := by
    rw [rpow_fourth_four hk1_pos.le, rpow_fourth_four hk_pos.le]; push_cast; ring
  rw [← rpow_fourth_three hk_pos.le, ← rpow_fourth_three hk1_pos.le, div_le_iff₀ (by positivity)]
  have hid : 4 * b * (b ^ 3 - a ^ 3) =
      3 * (b ^ 4 - a ^ 4) + (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by ring
  linarith [show 0 ≤ (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) by positivity]

/-- For `k ≥ 2`, consecutive values of `sparseSeq` differ by at least `2`. -/
theorem sparseSeq_add_two_le_succ {k : ℕ} (hk : 2 ≤ k) :
    sparseSeq k + 2 ≤ sparseSeq (k + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  set w : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4); set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  set v : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
  have hw_ge1 : 1 ≤ w := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
  have hw4_ge2 : 2 ≤ w ^ 4 := by rw [rpow_fourth_four hk_pos.le]; exact_mod_cast hk
  have hu_eq : u = w ^ 3 := (rpow_fourth_three hk_pos.le).symm
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  have hexp_ge : (11 / 3 : ℝ) * w ≤ Real.exp u := by
    rw [hu_eq] at hsum ⊢
    have h1 : 2 * w ≤ 1 + w ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw_ge1) (show 0 ≤ w ^ 2 + w - 1 by nlinarith)]
    have h2 : w ≤ w ^ 6 / 2 := by
      have hmul := mul_le_mul hw4_ge2 (show w ≤ w ^ 2 by nlinarith) (by positivity) (by positivity)
      linarith [show w ^ 6 = w ^ 4 * w ^ 2 by ring]
    have h3 : (2 / 3 : ℝ) * w ≤ w ^ 9 / 6 := by
      have hmul := mul_le_mul_of_nonneg_right (show 4 ≤ w ^ 4 * w ^ 4 by nlinarith)
        (by positivity : 0 ≤ w)
      linarith [show w ^ 9 = w ^ 4 * w ^ 4 * w by ring]
    linarith [show 0 ≤ (w ^ 3) ^ 4 / 24 by positivity,
      show (w ^ 3) ^ 2 = w ^ 6 by ring, show (w ^ 3) ^ 3 = w ^ 9 by ring]
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((5 / 4 : ℝ) * w) ^ 4 := by
    rw [mul_pow, rpow_fourth_four hk_pos.le]
    have h23 : (2 : ℝ) * k + 2 ≤ 3 * k := by exact_mod_cast (by omega : 2 * k + 2 ≤ 3 * k)
    push_cast; nlinarith
  have hb_le : ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (5 / 4 : ℝ) * w :=
    (Real.rpow_le_rpow (by positivity) hk1_le (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hdiff_ge : 3 / (5 * w) ≤ v - u := by
    have h2 : 3 / (5 * w) ≤ 3 / (4 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h2.trans (rpow_three_fourths_sub_ge hk1)
  have huv_prod : (2 : ℝ) ≤ Real.exp u * (v - u) := by
    have hw_ne : w ≠ 0 := by positivity
    exact (by norm_num : (2 : ℝ) ≤ 11 / 5).trans
      ((by field_simp : (11 / 5 : ℝ) = ((11 / 3 : ℝ) * w) * (3 / (5 * w))).trans_le
        (mul_le_mul hexp_ge hdiff_ge (by positivity) (by positivity)))
  have hexp_diff : 2 ≤ Real.exp v - Real.exp u :=
    huv_prod.trans ((mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (v - u)] : v - u ≤ Real.exp (v - u) - 1)
      (Real.exp_pos u).le).trans_eq (by rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]))
  rw [sparseSeq_def, sparseSeq_def]; refine Nat.le_floor ?_
  rw [Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.floor_le (Real.exp_pos u).le]

/-- When `2 ≤ N₀`, no two consecutive indices `i` and `i + 1` can both be inserted indices. -/
theorem not_isInsertedIndex_succ_of_isInsertedIndex {N₀ i : ℕ} (hN₀ : 2 ≤ N₀)
    (hi : IsInsertedIndex N₀ i) : ¬ IsInsertedIndex N₀ (i + 1) := by
  rw [isInsertedIndex_def] at hi ⊢; rintro ⟨k', _, hk'_eq⟩; obtain ⟨k, hkN, hk_eq⟩ := hi
  have hk_lt : k < k' := strictMono_sparseSeq.lt_iff_lt.mp (by omega)
  have h2 := sparseSeq_add_two_le_succ (hN₀.trans hkN)
  have hmono := strictMono_sparseSeq.monotone (by omega : k + 1 ≤ k')
  omega

/-- Compressed index `deletedIdx N₀ i = i - insertedCount N₀ i` counting non-inserted positions
up to `i`. -/
noncomputable def deletedIdx (N₀ i : ℕ) : ℕ :=
  i - insertedCount N₀ i

/-- Definitional unfolding of `deletedIdx`. -/
theorem deletedIdx_def (N₀ i : ℕ) : deletedIdx N₀ i = i - insertedCount N₀ i := by rfl

private lemma deletedIdx_succ_of_inserted {N₀ i : ℕ} (h : IsInsertedIndex N₀ (i + 1)) :
    deletedIdx N₀ (i + 1) = deletedIdx N₀ i := by
  rw [deletedIdx_def, deletedIdx_def, insertedCount_succ_of_inserted h]; omega

private lemma deletedIdx_succ_of_not_inserted {N₀ i : ℕ} (h : ¬ IsInsertedIndex N₀ (i + 1)) :
    deletedIdx N₀ (i + 1) = deletedIdx N₀ i + 1 := by
  have hle : insertedCount N₀ i ≤ i := (insertedCount_le_sub N₀ i).trans (Nat.sub_le i N₀)
  rw [deletedIdx_def, deletedIdx_def, insertedCount_succ_of_not_inserted h]; omega

private lemma monotone_deletedIdx (N₀ : ℕ) : Monotone (deletedIdx N₀) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases h : IsInsertedIndex N₀ (i + 1)
  · rw [deletedIdx_succ_of_inserted h]
  · rw [deletedIdx_succ_of_not_inserted h]; omega

private lemma two_mul_add_three_le_sparseSeq : ∀ d : ℕ, 2 * d + 3 ≤ sparseSeq (2 + d)
  | 0 => three_le_sparseSeq le_rfl
  | d + 1 => by
    have ih := two_mul_add_three_le_sparseSeq d
    have h2 := sparseSeq_add_two_le_succ (by omega : 2 ≤ 2 + d)
    rw [Nat.add_assoc] at h2; omega

private lemma exists_le_deletedIdx (N₀ j : ℕ) : ∃ i : ℕ, j ≤ deletedIdx N₀ i := by
  refine ⟨2 * j + 5, ?_⟩
  have hcard : insertedCount N₀ (2 * j + 5) ≤ j + 5 := by
    rw [insertedCount_def]
    have hsub : (Finset.Icc N₀ (2 * j + 5)).filter (fun k ↦ sparseSeq k ≤ 2 * j + 5) ⊆
        Finset.range (j + 5) := fun k hk ↦ by
      rw [mem_insertedFilter_iff] at hk; rw [Finset.mem_range]
      by_cases hk2 : k < 2
      · omega
      · have h := two_mul_add_three_le_sparseSeq (k - 2)
        rw [show 2 + (k - 2) = k by omega] at h; omega
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (j + 5))
  rw [deletedIdx_def]; omega

/-- At `i = 0`, `deletedIdx N₀ 0` equals `0`. -/
@[simp] theorem deletedIdx_zero (N₀ : ℕ) : deletedIdx N₀ 0 = 0 := by simp [deletedIdx_def]

/-- Order-preserving inverse bijection from `{j | 1 ≤ j}` onto
`{i | 1 ≤ i ∧ ¬ IsInsertedIndex N₀ i}`, mapping `0 ↦ 0` by convention. -/
noncomputable def expandIdx (N₀ j : ℕ) : ℕ :=
  if j = 0 then 0 else Nat.find (exists_le_deletedIdx N₀ j)

/-- At `j = 0`, `expandIdx N₀ 0` equals `0`. -/
@[simp] theorem expandIdx_zero (N₀ : ℕ) : expandIdx N₀ 0 = 0 := by simp [expandIdx]

private lemma expandIdx_eq_find {N₀ j : ℕ} (hj : 1 ≤ j) :
    expandIdx N₀ j = Nat.find (exists_le_deletedIdx N₀ j) := by
  rw [expandIdx, ite_eq_right_iff.mpr (by omega)]

private lemma expandIdx_spec_aux {N₀ j : ℕ} (hj : 1 ≤ j) :
    1 ≤ expandIdx N₀ j ∧ ¬ IsInsertedIndex N₀ (expandIdx N₀ j) ∧
      deletedIdx N₀ (expandIdx N₀ j) = j := by
  classical
  rw [expandIdx_eq_find hj]
  set i₀ := Nat.find (exists_le_deletedIdx N₀ j)
  have hi₀_ge : j ≤ deletedIdx N₀ i₀ := Nat.find_spec (exists_le_deletedIdx N₀ j)
  have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ by simp [h0, deletedIdx_def] at hi₀_ge; omega
  obtain ⟨m, hm⟩ : ∃ m, i₀ = m + 1 :=
    ⟨i₀ - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi₀_ne)).symm⟩
  have hm_lt : deletedIdx N₀ m < j := by
    by_contra hge; push Not at hge
    exact Nat.find_min (exists_le_deletedIdx N₀ j) (by omega : m < i₀) hge
  have hnot_ins : ¬ IsInsertedIndex N₀ (m + 1) := fun hins ↦ by
    rw [hm, deletedIdx_succ_of_inserted hins] at hi₀_ge; omega
  have hsucc := deletedIdx_succ_of_not_inserted hnot_ins
  rw [hm] at hi₀_ge ⊢; exact ⟨Nat.succ_pos m, hnot_ins, by omega⟩

/-- For `1 ≤ j`, `expandIdx N₀ j` is strictly positive. -/
theorem expandIdx_pos {N₀ j : ℕ} (hj : 1 ≤ j) : 0 < expandIdx N₀ j := (expandIdx_spec_aux hj).1

/-- For every `j : ℕ`, `expandIdx N₀ j` is not an inserted index. -/
theorem not_isInsertedIndex_expandIdx (N₀ j : ℕ) : ¬ IsInsertedIndex N₀ (expandIdx N₀ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [expandIdx_zero, isInsertedIndex_def]; rintro ⟨k, _, hk⟩; have := sparseSeq_pos k; omega
  · exact (expandIdx_spec_aux hj).2.1

/-- Left inverse identity: `deletedIdx N₀ (expandIdx N₀ j) = j` for all `j : ℕ`. -/
@[simp] theorem deletedIdx_expandIdx (N₀ j : ℕ) : deletedIdx N₀ (expandIdx N₀ j) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (expandIdx_spec_aux hj).2.2

/-- Right inverse identity: `expandIdx N₀ (deletedIdx N₀ i) = i` whenever
`¬ IsInsertedIndex N₀ i`. -/
theorem expandIdx_deletedIdx {N₀ i : ℕ} (hi : ¬ IsInsertedIndex N₀ i) :
    expandIdx N₀ (deletedIdx N₀ i) = i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
    have hsucc := deletedIdx_succ_of_not_inserted hi
    rw [expandIdx_eq_find (by omega : 1 ≤ deletedIdx N₀ (m + 1))]
    refine le_antisymm (Nat.find_min' (exists_le_deletedIdx N₀ _) le_rfl) ?_
    by_contra hlt; push Not at hlt
    have hmono := monotone_deletedIdx N₀ (by omega : Nat.find (exists_le_deletedIdx N₀ _) ≤ m)
    have hspec := Nat.find_spec (exists_le_deletedIdx N₀ (deletedIdx N₀ (m + 1)))
    omega

/-- `expandIdx N₀` is strictly increasing on `ℕ`. -/
theorem strictMono_expandIdx (N₀ : ℕ) : StrictMono (expandIdx N₀) := by
  intro j₁ j₂ hj; by_contra hle; push Not at hle
  have hmono := monotone_deletedIdx N₀ hle
  rw [deletedIdx_expandIdx, deletedIdx_expandIdx] at hmono; omega

/-- Upper bound `expandIdx N₀ j ≤ j + insertedCount N₀ (expandIdx N₀ j)`. -/
theorem expandIdx_le_add_insertedCount (N₀ j : ℕ) :
    expandIdx N₀ j ≤ j + insertedCount N₀ (expandIdx N₀ j) := by
  have h := deletedIdx_expandIdx N₀ j; rw [deletedIdx_def] at h; omega

private lemma expandIdx_le_of_le_deletedIdx {N₀ n j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ deletedIdx N₀ n) : expandIdx N₀ j ≤ n := by
  by_contra hlt; push Not at hlt
  obtain ⟨m, hm⟩ : ∃ m, expandIdx N₀ j = m + 1 :=
    ⟨expandIdx N₀ j - 1, (Nat.sub_add_cancel (expandIdx_pos hj)).symm⟩
  have hnot_ins := not_isInsertedIndex_expandIdx N₀ j; rw [hm] at hnot_ins
  have hsucc := deletedIdx_succ_of_not_inserted hnot_ins
  have hdel := deletedIdx_expandIdx N₀ j; rw [hm] at hdel
  have hmono := monotone_deletedIdx N₀ (by omega : n ≤ m)
  omega

/-! ### Symbolic Cylinder Pieces and Seed Map -/

/-- Symbolic cylinder piece $F(\ell_1, \dots, \ell_L) = E_{M,\theta}(\alpha) \cap I_L(a)$
obtained by intersecting the constructed subset with an order-`L` irrational cylinder. -/
def cylinderPiece (θ : ℝ) (m M N₀ L : ℕ) (α : ℝ) (a : ℕ → ℕ) : Set ℝ :=
  constructedSubset θ m M N₀ α ∩ ThetaExpansion.cylinder θ L a

/-- Definitional unfolding of `cylinderPiece`. -/
theorem cylinderPiece_def (θ : ℝ) (m M N₀ L : ℕ) (α : ℝ) (a : ℕ → ℕ) :
    cylinderPiece θ m M N₀ L α a =
      constructedSubset θ m M N₀ α ∩ ThetaExpansion.cylinder θ L a := by rfl

/-- Membership characterization for `cylinderPiece`. -/
@[simp] theorem mem_cylinderPiece_iff {θ : ℝ} {m M N₀ L : ℕ} {α : ℝ} {a : ℕ → ℕ} {x : ℝ} :
    x ∈ cylinderPiece θ m M N₀ L α a ↔
      x ∈ constructedSubset θ m M N₀ α ∧ x ∈ ThetaExpansion.cylinder θ L a := by rfl

/-- Digit sequence obtained by deleting the sparse insertion indices `{sparseSeq k}_{k ≥ N₀}`
from the $\theta$-expansion of `y`. -/
noncomputable def seedDigit (θ : ℝ) (N₀ : ℕ) (y : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else ThetaExpansion.natDigit θ y (expandIdx N₀ j)

/-- Definitional unfolding of `seedDigit`. -/
theorem seedDigit_def (θ : ℝ) (N₀ : ℕ) (y : ℝ) (j : ℕ) :
    seedDigit θ N₀ y j =
      if j = 0 then 0 else ThetaExpansion.natDigit θ y (expandIdx N₀ j) := by rfl

/-- The `0`-th seed digit is `0` by convention. -/
@[simp] theorem seedDigit_zero (θ : ℝ) (N₀ : ℕ) (y : ℝ) :
    seedDigit θ N₀ y 0 = 0 := by rfl

/-- Successor formula for `seedDigit`. -/
theorem seedDigit_succ (θ : ℝ) (N₀ : ℕ) (y : ℝ) (j : ℕ) :
    seedDigit θ N₀ y (j + 1) = ThetaExpansion.natDigit θ y (expandIdx N₀ (j + 1)) := by rfl

/-- Symbolic seed map $f(y)$ sending `y` to the real number coded by deleting its sparse
inserted digits. -/
noncomputable def seedMap (θ : ℝ) (N₀ : ℕ) (y : ℝ) : ℝ :=
  ThetaExpansion.evalSeq θ (seedDigit θ N₀ y)

/-- Definitional unfolding of `seedMap`. -/
theorem seedMap_def (θ : ℝ) (N₀ : ℕ) (y : ℝ) :
    seedMap θ N₀ y = ThetaExpansion.evalSeq θ (seedDigit θ N₀ y) := by rfl

private lemma seedDigit_bounds {θ : ℝ} {m M N₀ : ℕ} {α y : ℝ}
    (hy : y ∈ rawConstructedSubset θ m M N₀ α) {j : ℕ} (hj : 1 ≤ j) :
    m ≤ seedDigit θ N₀ y j ∧ seedDigit θ N₀ y j ≤ M := by
  rw [rawConstructedSubset_def] at hy
  obtain ⟨m', rfl⟩ : ∃ m', j = m' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  rw [seedDigit_succ]
  exact hy.2.2.2 (expandIdx N₀ (m' + 1)) (expandIdx_pos hj) (not_isInsertedIndex_expandIdx N₀ _)

/-- For `y ∈ rawConstructedSubset θ m M N₀ α` and `1 ≤ j`, the `j`-th $\theta$-digit of
`seedMap θ N₀ y` equals `seedDigit θ N₀ y j`. -/
theorem natDigit_seedMap {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {α y : ℝ}
    (hy : y ∈ rawConstructedSubset θ m M N₀ α) {j : ℕ} (hj : 1 ≤ j) :
    ThetaExpansion.natDigit θ (seedMap θ N₀ y) j = seedDigit θ N₀ y j := by
  rw [seedMap_def]
  exact ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm (fun k hk ↦ (seedDigit_bounds hy hk).1) hj

/-- The image of `rawConstructedSubset θ m M N₀ α` under `seedMap θ N₀` lies in
`ThetaExpansion.unrestrictedBoundedDigitsSet θ m M`. -/
theorem seedMap_mem_unrestrictedBoundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ}
    (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {α y : ℝ}
    (hy : y ∈ rawConstructedSubset θ m M N₀ α) :
    seedMap θ N₀ y ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M := by
  have hge : ∀ j, 1 ≤ j → m ≤ seedDigit θ N₀ y j := fun j hj ↦ (seedDigit_bounds hy hj).1
  have hle : ∀ j, 1 ≤ j → seedDigit θ N₀ y j ≤ M := fun j hj ↦ (seedDigit_bounds hy hj).2
  have hioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hge
  rw [ThetaExpansion.mem_unrestrictedBoundedDigitsSet_iff, seedMap_def]
  refine ⟨hioo.1.le, hioo.2.le, fun j hj ↦ ?_⟩
  rw [ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hge hj, Nat.cast_le, Nat.cast_le]
  exact ⟨hge j hj, hle j hj⟩

/-- `seedMap θ N₀` is injective on `rawConstructedSubset θ m M N₀ α`. -/
theorem seedMap_injOn {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (α : ℝ) :
    Set.InjOn (seedMap θ N₀) (rawConstructedSubset θ m M N₀ α) := by
  intro y₁ hy₁ y₂ hy₂ heq; rw [rawConstructedSubset_def] at hy₁ hy₂
  rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₁.1 hy₁.2.1,
    ← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₂.1 hy₂.2.1]
  refine ThetaExpansion.evalSeq_congr fun i hi ↦ ?_
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hins : IsInsertedIndex N₀ i
    · rw [isInsertedIndex_def] at hins; obtain ⟨k, hkN, rfl⟩ := hins
      rw [hy₁.2.2.1 k hkN, hy₂.2.2.1 k hkN, insertedFormula_def, insertedFormula_def]
      have hsum : sumDigits θ y₁ (sparseSeq k - 1) = sumDigits θ y₂ (sparseSeq k - 1) := by
        rw [sumDigits_def, sumDigits_def]
        exact Finset.sum_congr rfl fun r hr ↦
          ih (r + 1) (by have := Finset.mem_range.mp hr; omega) (Nat.succ_pos r)
      rw [hsum]
    · obtain ⟨m', hm'⟩ : ∃ m', i = m' + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
      have hsucc := deletedIdx_succ_of_not_inserted (hm' ▸ hins)
      have hj_pos : 1 ≤ deletedIdx N₀ i := by rw [hm']; omega
      have hdig := congrArg (fun z ↦ ThetaExpansion.natDigit θ z (deletedIdx N₀ i)) heq
      rw [natDigit_seedMap hθ0 hm0 hθm hy₁ hj_pos, natDigit_seedMap hθ0 hm0 hθm hy₂ hj_pos] at hdig
      obtain ⟨j', hj'⟩ : ∃ j', deletedIdx N₀ i = j' + 1 :=
        ⟨deletedIdx N₀ i - 1, (Nat.sub_add_cancel hj_pos).symm⟩
      rwa [hj', seedDigit_succ, seedDigit_succ, ← hj', expandIdx_deletedIdx hins] at hdig

private lemma seedDigit_eq_of_natDigit_eq {θ : ℝ} {N₀ n : ℕ} {y₁ y₂ : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ n → ThetaExpansion.natDigit θ y₁ i = ThetaExpansion.natDigit θ y₂ i) :
    ∀ j, 1 ≤ j → j ≤ deletedIdx N₀ n → seedDigit θ N₀ y₁ j = seedDigit θ N₀ y₂ j := by
  intro j hj1 hjn
  obtain ⟨m', rfl⟩ : ∃ m', j = m' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  rw [seedDigit_succ, seedDigit_succ]
  exact h _ (expandIdx_pos hj1) (expandIdx_le_of_le_deletedIdx hj1 hjn)

/-! ### Unified `evalSeq` Decomposition and Separation Bounds -/

private lemma evalSeq_succ {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ i → m ≤ w i) :
    ThetaExpansion.evalSeq θ w =
      1 / ((w 1 : ℝ) * θ + ThetaExpansion.evalSeq θ (fun k ↦ w (k + 1))) := by
  set x := ThetaExpansion.evalSeq θ w
  have hx_icc := Set.Ioo_subset_Icc_self (ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw)
  have hx_inf := ThetaExpansion.infiniteExpansion_evalSeq hθ0 hm0 hθm hw
  have hrec := ThetaExpansion.iterate_gaussMap_eq_inv_add hθ0 hx_icc hx_inf 0
  rw [Function.iterate_zero_apply, Function.iterate_one,
    ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw le_rfl] at hrec
  have hy_icc : ThetaExpansion.gaussMap θ x ∈ Set.Icc 0 θ :=
    ⟨ThetaExpansion.gaussMap_nonneg hθ0 x, (ThetaExpansion.gaussMap_lt hθ0 x).le⟩
  have hy_inf := ThetaExpansion.infiniteExpansion_gaussMap hx_inf
  have hy_eq : ThetaExpansion.evalSeq θ (fun k ↦ w (k + 1)) = ThetaExpansion.gaussMap θ x := by
    rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy_icc hy_inf]
    refine ThetaExpansion.evalSeq_congr fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [← Nat.cast_inj (R := ℕ∞), ThetaExpansion.coe_natDigit_eq_digit hy_inf hk,
      ← ThetaExpansion.digit_succ_succ, ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw (by omega)]
  rwa [hy_eq]

/-- M\"obius tail decomposition `evalSeq θ w = mobiusEval θ w n (evalSeq θ (fun k ↦ w (n + k)))`. -/
theorem evalSeq_eq_mobiusEval {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → m ≤ w i) (n : ℕ) :
    ThetaExpansion.evalSeq θ w =
      ThetaExpansion.mobiusEval θ w n (ThetaExpansion.evalSeq θ (fun k ↦ w (n + k))) := by
  induction n with
  | zero =>
    rw [ThetaExpansion.mobiusEval_zero]; exact ThetaExpansion.evalSeq_congr fun k _ ↦ by simp
  | succ n ih =>
    have hsucc := evalSeq_succ hθ0 hm0 hθm (fun i hi ↦ hw (n + i) (by omega))
    rw [show (fun k ↦ w (n + (k + 1))) = fun k ↦ w (n + 1 + k) by ext k; ring_nf] at hsucc
    have hwn1_pos : (0 : ℝ) < w (n + 1) :=
      Nat.cast_pos.mpr (hm0.trans_le (hw (n + 1) (Nat.succ_pos n)))
    have htail_ioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm
      (fun k hk ↦ hw (n + 1 + k) (by omega))
    have hden_pos : 0 < (w (n + 1) : ℝ) * θ + ThetaExpansion.evalSeq θ (fun k ↦ w (n + 1 + k)) := by
      have := htail_ioo.1.le; positivity
    rwa [ThetaExpansion.mobiusEval_succ θ w n hden_pos, ← hsucc]

private lemma evalSeq_dist_le {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w₁ w₂ : ℕ → ℕ}
    (hw₁ : ∀ i, 1 ≤ i → m ≤ w₁ i) (hw₂ : ∀ i, 1 ≤ i → m ≤ w₂ i)
    {n : ℕ} (h_agree : ∀ i, 1 ≤ i → i ≤ n → w₁ i = w₂ i) :
    |ThetaExpansion.evalSeq θ w₁ - ThetaExpansion.evalSeq θ w₂| ≤
      θ / ThetaExpansion.convDen θ w₂ n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ThetaExpansion.convDen_zero, one_pow, div_one, abs_sub_le_iff]
    have h1 := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₁
    have h2 := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₂
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hc₁ : ThetaExpansion.evalSeq θ w₁ ∈ ThetaExpansion.fullCylinder θ n w₂ := by
      rw [← ThetaExpansion.fullCylinder_congr θ h_agree]
      exact ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₁ n
    exact ThetaExpansion.dist_le_of_mem_fullCylinder hθ0 hm0 hθm hn (fun i hi _ ↦ hw₂ i hi) hc₁
      (ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₂ n)

/-- Two-sided cylinder distance bounds between `evalSeq θ w₁` and `evalSeq θ w₂` when `w₁` and `w₂`
agree on `1..n` and satisfy `w₁ (n + 1) < w₂ (n + 1)`. -/
theorem evalSeq_dist_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w₁ w₂ : ℕ → ℕ}
    (hw₁ : ∀ i, 1 ≤ i → m ≤ w₁ i) (hw₂ : ∀ i, 1 ≤ i → m ≤ w₂ i)
    {n : ℕ} (h_agree : ∀ i, 1 ≤ i → i ≤ n → w₁ i = w₂ i) (h_lt : w₁ (n + 1) < w₂ (n + 1)) :
    1 / ((1 + θ ^ 2) ^ 2 * θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
        ((w₂ (n + 2) : ℝ) + 1) * ThetaExpansion.convDen θ w₂ n ^ 2) ≤
      |ThetaExpansion.evalSeq θ w₁ - ThetaExpansion.evalSeq θ w₂| ∧
    |ThetaExpansion.evalSeq θ w₁ - ThetaExpansion.evalSeq θ w₂| ≤
      θ / ThetaExpansion.convDen θ w₂ n ^ 2 := by
  refine ⟨?_, evalSeq_dist_le hθ0 hm0 hθm hw₁ hw₂ h_agree⟩
  set u₁ := ThetaExpansion.evalSeq θ (fun k ↦ w₁ (n + k))
  set u₂ := ThetaExpansion.evalSeq θ (fun k ↦ w₂ (n + k))
  have hu₁_ioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm (fun k hk ↦ hw₁ (n + k) (by omega))
  have hu₂_ioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm (fun k hk ↦ hw₂ (n + k) (by omega))
  have hev₁ : ThetaExpansion.evalSeq θ w₁ = ThetaExpansion.mobiusEval θ w₂ n u₁ := by
    rw [evalSeq_eq_mobiusEval hθ0 hm0 hθm w₁ hw₁ n]
    exact ThetaExpansion.mobiusEval_congr θ u₁ h_agree
  have hw₂_1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w₂ i := fun i hi _ ↦ hm0.trans_le (hw₂ i hi)
  rw [hev₁, evalSeq_eq_mobiusEval hθ0 hm0 hθm w₂ hw₂ n,
    ThetaExpansion.abs_mobiusEval_sub hθ0 hw₂_1 hu₁_ioo.1.le hu₂_ioo.1.le]
  set Q := ThetaExpansion.convDen θ w₂ n
  set Qp := ThetaExpansion.convDenPrev θ w₂ n
  have hQ_pos : 0 < Q := ThetaExpansion.convDen_pos hθ0 hw₂_1
  have hQp_nn : 0 ≤ Qp := ThetaExpansion.convDenPrev_nonneg hθ0 hw₂_1
  have hQp_le : Qp ≤ θ * Q :=
    ThetaExpansion.convDenPrev_le_mul_convDen hθ0 hm0 hθm (fun i hi _ ↦ hw₂ i hi)
  have hu₁_nn : 0 ≤ u₁ := hu₁_ioo.1.le
  have hu₂_nn : 0 ≤ u₂ := hu₂_ioo.1.le
  have hden_le : (Q + u₁ * Qp) * (Q + u₂ * Qp) ≤ (1 + θ ^ 2) ^ 2 * Q ^ 2 := by
    have h1 : Q + u₁ * Qp ≤ (1 + θ ^ 2) * Q :=
      (by gcongr; exact hu₁_ioo.2.le : Q + u₁ * Qp ≤ Q + θ * (θ * Q)).trans_eq (by ring)
    have h2 : Q + u₂ * Qp ≤ (1 + θ ^ 2) * Q :=
      (by gcongr; exact hu₂_ioo.2.le : Q + u₂ * Qp ≤ Q + θ * (θ * Q)).trans_eq (by ring)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  set v₁ := ThetaExpansion.evalSeq θ (fun k ↦ w₁ (n + 1 + k))
  have hv₁_ioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm
    (fun k hk ↦ hw₁ (n + 1 + k) (by omega))
  have hu₁_eq : u₁ = 1 / ((w₁ (n + 1) : ℝ) * θ + v₁) := by
    have h := evalSeq_succ hθ0 hm0 hθm (fun k hk ↦ hw₁ (n + k) (by omega))
    rwa [funext fun k ↦ congrArg w₁ (by omega : n + (k + 1) = n + 1 + k)] at h
  set v₂ := ThetaExpansion.evalSeq θ (fun k ↦ w₂ (n + 1 + k))
  have hu₂_eq : u₂ = 1 / ((w₂ (n + 1) : ℝ) * θ + v₂) := by
    have h := evalSeq_succ hθ0 hm0 hθm (fun k hk ↦ hw₂ (n + k) (by omega))
    rwa [funext fun k ↦ congrArg w₂ (by omega : n + (k + 1) = n + 1 + k)] at h
  set z₂ := ThetaExpansion.evalSeq θ (fun k ↦ w₂ (n + 2 + k))
  have hz₂_ioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm
    (fun k hk ↦ hw₂ (n + 2 + k) (by omega))
  have hv₂_eq : v₂ = 1 / ((w₂ (n + 2) : ℝ) * θ + z₂) := by
    have h := evalSeq_succ hθ0 hm0 hθm (fun k hk ↦ hw₂ (n + 1 + k) (by omega))
    rwa [funext fun k ↦ congrArg w₂ (by omega : n + 1 + (k + 1) = n + 2 + k)] at h
  set A : ℝ := ((w₁ (n + 1) : ℝ) + 1) * θ
  set δ : ℝ := 1 / (((w₂ (n + 2) : ℝ) + 1) * θ)
  have hA_pos : 0 < A := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_θ : δ < θ := by
    have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by
      rw [hθm, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm0.ne')]
    have hm_lt : (m : ℝ) < (w₂ (n + 2) : ℝ) + 1 := by
      exact_mod_cast (by have := hw₂ (n + 2) (by omega); omega : m < w₂ (n + 2) + 1)
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hθ0]
  have hv₁_pos : 0 < v₁ := hv₁_ioo.1
  have hz₂_pos : 0 < z₂ := hz₂_ioo.1
  have hu₁_gt : 1 / A < u₁ := by
    rw [hu₁_eq]; refine one_div_lt_one_div_of_lt (by positivity) ?_
    dsimp only [A]; linarith [hv₁_ioo.2]
  have hv₂_gt : δ < v₂ := by
    dsimp only [δ]; rw [hv₂_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [hz₂_ioo.2])
  have hu₂_lt : u₂ < 1 / (A + δ) := by
    rw [hu₂_eq]; refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hw_le : ((w₁ (n + 1) : ℝ) + 1) ≤ (w₂ (n + 1) : ℝ) := by exact_mod_cast h_lt
    have hmul : A ≤ (w₂ (n + 1) : ℝ) * θ := by dsimp only [A]; gcongr
    linarith
  have hu_diff : 1 / (θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
      ((w₂ (n + 2) : ℝ) + 1)) ≤ |u₁ - u₂| := by
    have hsub_eq : 1 / A - 1 / (A + δ) = δ / (A * (A + δ)) := by
      have hA0 : A ≠ 0 := hA_pos.ne'
      have hAd0 : A + δ ≠ 0 := (by positivity : 0 < A + δ).ne'
      field_simp; ring
    have hAd_lt : A + δ < ((w₁ (n + 1) : ℝ) + 2) * θ := by
      linarith [show A + θ = ((w₁ (n + 1) : ℝ) + 2) * θ by dsimp only [A]; ring]
    have hθ3_le : θ ^ 3 ≤ θ := by nlinarith [sq_nonneg θ]
    have hprod_le : A * (A + δ) * (((w₂ (n + 2) : ℝ) + 1) * θ) ≤
        θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) * ((w₂ (n + 2) : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hAd_lt.le hA_pos.le
      calc A * (A + δ) * (((w₂ (n + 2) : ℝ) + 1) * θ)
          ≤ ((((w₁ (n + 1) : ℝ) + 1) * θ) * (((w₁ (n + 1) : ℝ) + 2) * θ)) *
              (((w₂ (n + 2) : ℝ) + 1) * θ) := by gcongr
        _ = θ ^ 3 * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
              ((w₂ (n + 2) : ℝ) + 1) := by ring
        _ ≤ θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
              ((w₂ (n + 2) : ℝ) + 1) := by gcongr
    have h1 : 1 / (θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
        ((w₂ (n + 2) : ℝ) + 1)) ≤ δ / (A * (A + δ)) := by
      rw [show δ / (A * (A + δ)) = 1 / (A * (A + δ) * (((w₂ (n + 2) : ℝ) + 1) * θ)) by
        dsimp only [δ]; field_simp]
      exact one_div_le_one_div_of_le (by positivity) hprod_le
    have h2 : δ / (A * (A + δ)) < |u₁ - u₂| :=
      hsub_eq ▸ lt_of_lt_of_le (by linarith : 1 / A - 1 / (A + δ) < u₁ - u₂) (le_abs_self _)
    exact h1.trans h2.le
  calc 1 / ((1 + θ ^ 2) ^ 2 * θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
        ((w₂ (n + 2) : ℝ) + 1) * Q ^ 2)
      = (1 / (θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
          ((w₂ (n + 2) : ℝ) + 1))) / ((1 + θ ^ 2) ^ 2 * Q ^ 2) := by field_simp
    _ ≤ |u₁ - u₂| / ((Q + u₁ * Qp) * (Q + u₂ * Qp)) :=
        div_le_div₀ (by positivity) hu_diff (by positivity) hden_le

/-! ### Exponential Growth of Inserted Digits and Continuant Sensitivity -/

private noncomputable def logMulLogLogThree : ℝ := Real.log 3 * Real.log (Real.log 3)

private lemma logMulLogLogThree_pos : 0 < logMulLogLogThree := by
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact mul_pos (by positivity) (Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3))

private lemma logMulLogLogThree_le_sparseSeq {k : ℕ} (hk : 2 ≤ k) :
    logMulLogLogThree ≤ Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by
  have hlog3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog_le : Real.log 3 ≤ Real.log (sparseSeq k) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast three_le_sparseSeq hk)
  exact mul_le_mul hlog_le (Real.log_le_log (by positivity) hlog_le)
    (Real.log_pos hlog3).le (by positivity)

private lemma sparseSeq_le_two_pow_two_mul (j : ℕ) :
    (sparseSeq j : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [sparseSeq_def]; norm_num
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hrpow : (j : ℝ) ^ ((3 : ℝ) / 4) ≤ j := by
      simpa using Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
    have hexp_le : Real.exp ((j : ℝ) ^ ((3 : ℝ) / 4)) ≤ (4 : ℝ) ^ j := by
      calc Real.exp ((j : ℝ) ^ ((3 : ℝ) / 4))
          ≤ Real.exp (j : ℝ) := Real.exp_le_exp.mpr hrpow
        _ = (Real.exp 1) ^ j := by rw [← Real.exp_nat_mul]; simp
        _ ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_pos 1).le
            (lt_trans Real.exp_one_lt_d9 (by norm_num)).le j
    have hfl : (sparseSeq j : ℝ) ≤ Real.exp ((j : ℝ) ^ ((3 : ℝ) / 4)) := by
      rw [sparseSeq_def]; exact Nat.floor_le (Real.exp_pos _).le
    exact hfl.trans (hexp_le.trans_eq (by rw [pow_mul]; norm_num))

private lemma geom_sum_le_two_div {B : ℝ} (hB : 2 ≤ B) :
    ∀ j : ℕ, ∑ k ∈ Finset.range j, B ^ k ≤ 2 * B ^ j / B
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | j + 1 => by
    have ih := geom_sum_le_two_div hB j
    have hB_pos : 0 < B := by positivity
    rw [Finset.sum_range_succ]
    have hstep : 2 * B ^ j / B + B ^ j ≤ 2 * B ^ (j + 1) / B := by
      rw [le_div_iff₀ hB_pos, add_mul, div_mul_cancel₀ _ hB_pos.ne', pow_succ]
      nlinarith [pow_nonneg hB_pos.le j]
    linarith

private lemma sumDigits_sparseSeq_pred_le {θ : ℝ} {m M N₀ : ℕ}
    {α y : ℝ} (hy : y ∈ rawConstructedSubset θ m M N₀ α) (j : ℕ) :
    (sumDigits θ y (sparseSeq j - 1) : ℝ) ≤
      (M : ℝ) * (2 : ℝ) ^ (2 * j) +
        ∑ k ∈ Finset.Ico N₀ j, (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) := by
  rw [rawConstructedSubset_def] at hy; rw [sumDigits_def, Nat.cast_sum]
  have hpoint : ∀ r ∈ Finset.range (sparseSeq j - 1),
      (ThetaExpansion.natDigit θ y (r + 1) : ℝ) ≤
        (M : ℝ) + ∑ k ∈ Finset.Ico N₀ j,
          if r + 1 = sparseSeq k then (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) else 0 := by
    intro r hr; rw [Finset.mem_range] at hr
    by_cases hins : IsInsertedIndex N₀ (r + 1)
    · rw [isInsertedIndex_def] at hins; obtain ⟨k, hkN, hk_eq⟩ := hins
      have hpos := sparseSeq_pos j
      have hk_mem : k ∈ Finset.Ico N₀ j :=
        Finset.mem_Ico.mpr ⟨hkN, strictMono_sparseSeq.lt_iff_lt.mp (by omega)⟩
      have h1 := Finset.single_le_sum
        (f := fun k' ↦ if r + 1 = sparseSeq k' then
          (ThetaExpansion.natDigit θ y (sparseSeq k') : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) hk_mem
      have hle_sum : (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) ≤
          ∑ k' ∈ Finset.Ico N₀ j, if r + 1 = sparseSeq k' then
            (ThetaExpansion.natDigit θ y (sparseSeq k') : ℝ) else 0 := by simpa [hk_eq] using h1
      have hdig_eq : (ThetaExpansion.natDigit θ y (r + 1) : ℝ) =
          ThetaExpansion.natDigit θ y (sparseSeq k) := by rw [hk_eq]
      linarith [Nat.cast_nonneg (α := ℝ) M]
    · have hle_M : (ThetaExpansion.natDigit θ y (r + 1) : ℝ) ≤ M := by
        exact_mod_cast (hy.2.2.2 (r + 1) (Nat.succ_pos r) hins).2
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico N₀ j,
          if r + 1 = sparseSeq k then (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_comm] at hsum_le
  have hfirst : ((sparseSeq j - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (2 * j) := by
    have hsp : ((sparseSeq j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * j) :=
      (by exact_mod_cast Nat.sub_le (sparseSeq j) 1 :
        ((sparseSeq j - 1 : ℕ) : ℝ) ≤ sparseSeq j).trans (sparseSeq_le_two_pow_two_mul j)
    rw [mul_comm]; gcongr
  have hsecond : (∑ k ∈ Finset.Ico N₀ j, ∑ r ∈ Finset.range (sparseSeq j - 1),
      if r + 1 = sparseSeq k then (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) else 0) ≤
      ∑ k ∈ Finset.Ico N₀ j, (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsub : (Finset.range (sparseSeq j - 1)).filter (fun r ↦ r + 1 = sparseSeq k) ⊆
        {sparseSeq k - 1} := fun r hr ↦ by
      rw [Finset.mem_filter] at hr; rw [Finset.mem_singleton]; omega
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (((Finset.range (sparseSeq j - 1)).filter
        (fun r ↦ r + 1 = sparseSeq k)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith [show (0 : ℝ) ≤ ThetaExpansion.natDigit θ y (sparseSeq k) by positivity]
  linarith

private lemma natDigit_sparseSeq_le_div {θ : ℝ} {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : y ∈ rawConstructedSubset θ m M N₀ α)
    {j : ℕ} (hj : N₀ ≤ j) :
    (ThetaExpansion.natDigit θ y (sparseSeq j) : ℝ) ≤
      α * (sumDigits θ y (sparseSeq j - 1) : ℝ) /
        (Real.log (sparseSeq j) * Real.log (Real.log (sparseSeq j))) := by
  rw [rawConstructedSubset_def] at hy; rw [hy.2.2.1 j hj, insertedFormula_def]
  have hD_pos : 0 < Real.log (sparseSeq j) * Real.log (Real.log (sparseSeq j)) :=
    lt_of_lt_of_le logMulLogLogThree_pos (logMulLogLogThree_le_sparseSeq (hN₀.trans hj))
  exact Nat.floor_le (by positivity)

private noncomputable def digitExpConst (M : ℕ) (α : ℝ) : ℝ :=
  let D₂ := logMulLogLogThree
  let C₁ := 2 * (α * M / D₂) + 1
  let B := max 4 (4 * (α / D₂ + 1))
  let J₀ := max 16 (Nat.ceil ((4 * α) ^ 2) + 1)
  max (max (M : ℝ) 1) (C₁ * B ^ J₀)

private lemma one_le_digitExpConst (M : ℕ) (α : ℝ) : 1 ≤ digitExpConst M α := by
  rw [digitExpConst]; exact le_trans (le_max_right _ _) (le_max_left _ _)

private lemma M_le_digitExpConst (M : ℕ) (α : ℝ) : (M : ℝ) ≤ digitExpConst M α := by
  rw [digitExpConst]; exact le_trans (le_max_left _ _) (le_max_left _ _)

private lemma half_sqrt_le_log_mul_log_log_aux {k : ℕ} (hk : 16 ≤ k) :
    (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by
  have hk16 : (16 : ℝ) ≤ k := by norm_cast
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hu_ge8 : (8 : ℝ) ≤ u :=
    (by norm_num : (8 : ℝ) = (16 : ℝ) ^ ((3 : ℝ) / 4)).trans_le
      (Real.rpow_le_rpow (by norm_num) hk16 (by norm_num))
  have hexp_ge : 2 * Real.exp (u - 1) ≤ Real.exp u := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc 2 * Real.exp (u - 1) ≤ Real.exp 1 * Real.exp (u - 1) := by gcongr
      _ = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hfl : Real.exp u - 1 < (sparseSeq k : ℝ) := by
    rw [sparseSeq_def]; linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hnk_ge : Real.exp (u - 1) ≤ (sparseSeq k : ℝ) := by linarith [Real.add_one_le_exp u]
  have hlog_nk : u - 1 ≤ Real.log (sparseSeq k) := by
    rw [← Real.log_exp (u - 1)]; exact Real.log_le_log (Real.exp_pos _) hnk_ge
  have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (sparseSeq k)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hhalf_le_u : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ u :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 2 : ℝ) * u := by gcongr
    _ ≤ Real.log (sparseSeq k) * 1 := by linarith
    _ ≤ Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by gcongr

private lemma natDigit_sparseSeq_le_digitExpConst {θ : ℝ} {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : y ∈ rawConstructedSubset θ m M N₀ α)
    {j : ℕ} (hj : N₀ ≤ j) :
    (ThetaExpansion.natDigit θ y (sparseSeq j) : ℝ) ≤ digitExpConst M α * (2 : ℝ) ^ (2 * j) := by
  set D₂ := logMulLogLogThree
  set C₁ := 2 * (α * M / D₂) + 1
  set B := max 4 (4 * (α / D₂ + 1))
  set J₀ := max 16 (Nat.ceil ((4 * α) ^ 2) + 1)
  have hD₂_pos : 0 < D₂ := logMulLogLogThree_pos
  have hB4 : 4 ≤ B := le_max_left _ _
  have hB2 : 2 ≤ B := by linarith
  have hC₁_pos : 0 < C₁ := by positivity
  have hstage1 : ∀ k : ℕ, N₀ ≤ k →
      (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ) ≤ C₁ * B ^ k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hdiv := natDigit_sparseSeq_le_div hN₀ hα hy hk
      have hD_ge := logMulLogLogThree_le_sparseSeq (hN₀.trans hk)
      have hsum_le := sumDigits_sparseSeq_pred_le hy k
      have hpow_le : (2 : ℝ) ^ (2 * k) ≤ B ^ k := by
        rw [show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) hB4 k
      have hico_le : (∑ r ∈ Finset.Ico N₀ k, (ThetaExpansion.natDigit θ y (sparseSeq r) : ℝ)) ≤
          C₁ * (2 * B ^ k / B) := by
        have h1 := Finset.sum_le_sum fun r (hr : r ∈ Finset.Ico N₀ k) ↦
          ih r (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hr).1
        have h2 : (∑ r ∈ Finset.Ico N₀ k, C₁ * B ^ r) ≤ ∑ r ∈ Finset.range k, C₁ * B ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ by positivity
        rw [← Finset.mul_sum] at h1; rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (geom_sum_le_two_div hB2 k) hC₁_pos.le))
      have hrat_le : α * (sumDigits θ y (sparseSeq k - 1) : ℝ) /
          (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) ≤
          (α / D₂) * ((M : ℝ) * B ^ k + C₁ * (2 * B ^ k / B)) := by
        have hdiv1 := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ α * (sumDigits θ y (sparseSeq k - 1) : ℝ)) hD₂_pos hD_ge
        have hsum2 : (sumDigits θ y (sparseSeq k - 1) : ℝ) ≤
            (M : ℝ) * B ^ k + C₁ * (2 * B ^ k / B) := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
        calc α * (sumDigits θ y (sparseSeq k - 1) : ℝ) /
              (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))
            ≤ (α / D₂) * (sumDigits θ y (sparseSeq k - 1) : ℝ) :=
              hdiv1.trans_eq (by ring)
          _ ≤ (α / D₂) * ((M : ℝ) * B ^ k + C₁ * (2 * B ^ k / B)) := by gcongr
      have hB_ge_alpha : 4 * (α / D₂) ≤ B :=
        (by linarith : 4 * (α / D₂) ≤ 4 * (α / D₂ + 1)).trans (le_max_right _ _)
      have hterm1 : (α / D₂) * (M : ℝ) ≤ C₁ / 2 := by
        dsimp only [C₁]; linarith [show (α / D₂) * (M : ℝ) = α * (M : ℝ) / D₂ by ring]
      have hterm2 : (α / D₂) * (2 / B) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (ThetaExpansion.natDigit θ y (sparseSeq k) : ℝ)
          ≤ ((α / D₂) * (M : ℝ) + C₁ * ((α / D₂) * (2 / B))) * B ^ k :=
            (hdiv.trans hrat_le).trans_eq (by ring)
        _ ≤ (C₁ / 2 + C₁ * (1 / 2)) * B ^ k := by gcongr
        _ = C₁ * B ^ k := by ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj_lt : j < J₀
    · have hpow_le : B ^ j ≤ B ^ J₀ := pow_le_pow_right₀ (by linarith) hj_lt.le
      have hC₀_ge : C₁ * B ^ J₀ ≤ digitExpConst M α := by rw [digitExpConst]; exact le_max_right _ _
      have hpow2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
        exact_mod_cast Nat.one_le_pow (2 * j) 2 (by norm_num)
      exact (hstage1 j hj).trans ((mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le).trans
        (hC₀_ge.trans (le_mul_of_one_le_right
          (le_trans zero_le_one (one_le_digitExpConst M α)) hpow2_ge1)))
    · push Not at hj_lt
      have hD_half := half_sqrt_le_log_mul_log_log_aux (le_trans (le_max_left _ _) hj_lt)
      have hJ₀_sq : (4 * α) ^ 2 ≤ (j : ℝ) := by
        have hJ_r : (Nat.ceil ((4 * α) ^ 2) : ℝ) + 1 ≤ J₀ := by exact_mod_cast le_max_right _ _
        exact (by linarith [Nat.le_ceil ((4 * α) ^ 2)] : (4 * α) ^ 2 ≤ J₀).trans
          (by exact_mod_cast hj_lt)
      have hsqrt_ge : 4 * α ≤ (j : ℝ) ^ ((1 : ℝ) / 2) := by
        calc 4 * α = ((4 * α) ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (j : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hJ₀_sq (by norm_num)
      have hdiv := natDigit_sparseSeq_le_div hN₀ hα hy hj
      have hsum_le := sumDigits_sparseSeq_pred_le hy j
      have hC₀_pos : 0 < digitExpConst M α := lt_of_lt_of_le zero_lt_one (one_le_digitExpConst M α)
      have hico_le : (∑ r ∈ Finset.Ico N₀ j, (ThetaExpansion.natDigit θ y (sparseSeq r) : ℝ)) ≤
          digitExpConst M α * (2 * (4 : ℝ) ^ j / 4) := by
        have h1 : (∑ r ∈ Finset.Ico N₀ j, (ThetaExpansion.natDigit θ y (sparseSeq r) : ℝ)) ≤
            ∑ r ∈ Finset.Ico N₀ j, digitExpConst M α * (4 : ℝ) ^ r :=
          Finset.sum_le_sum fun r hr ↦ by
            have ihr := ih r (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hr).1
            rwa [show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num] at ihr
        have h2 : (∑ r ∈ Finset.Ico N₀ j, digitExpConst M α * (4 : ℝ) ^ r) ≤
            ∑ r ∈ Finset.range j, digitExpConst M α * (4 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ by positivity
        rw [← Finset.mul_sum] at h1; rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
          (geom_sum_le_two_div (by norm_num : (2 : ℝ) ≤ 4) j) hC₀_pos.le))
      have hsum_nn : 0 ≤ (sumDigits θ y (sparseSeq j - 1) : ℝ) := Nat.cast_nonneg _
      have hD_pos : 0 < Real.log (sparseSeq j) * Real.log (Real.log (sparseSeq j)) := by linarith
      have hrat_le : α * (sumDigits θ y (sparseSeq j - 1) : ℝ) /
          (Real.log (sparseSeq j) * Real.log (Real.log (sparseSeq j))) ≤
          (1 / 2 : ℝ) * (sumDigits θ y (sparseSeq j - 1) : ℝ) := by
        rw [div_le_iff₀ hD_pos]; nlinarith
      have hM_le : (M : ℝ) ≤ digitExpConst M α := M_le_digitExpConst M α
      have hpow_eq : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [pow_mul]; norm_num
      have hpow_nn : 0 ≤ (4 : ℝ) ^ j := by positivity
      rw [← hpow_eq] at hsum_le ⊢; nlinarith

/-- Exponential upper bound on inserted digits: for `y ∈ rawConstructedSubset θ m M N₀ α`
with `2 ≤ N₀` and `0 < α`, there exists `C₀ ≥ 1` such that for all `j ≥ N₀`,
`(ThetaExpansion.natDigit θ y (sparseSeq j) : ℝ) ≤ C₀ * 2 ^ (2 * j)`. -/
theorem inserted_digit_le_exp_bound {θ : ℝ} {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : y ∈ rawConstructedSubset θ m M N₀ α) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ j : ℕ, N₀ ≤ j → (ThetaExpansion.natDigit θ y (sparseSeq j) : ℝ) ≤ C₀ * 2 ^ (2 * j) :=
  ⟨digitExpConst M α, one_le_digitExpConst M α,
    fun _ hj ↦ natDigit_sparseSeq_le_digitExpConst hN₀ hα hy hj⟩

private def omitList : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], a => a
  | k :: ks, a => omitList ks (ThetaExpansion.omitIndex a k)

private lemma omitList_apply : ∀ (ks : List ℕ) (a : ℕ → ℕ),
    ks.Pairwise (· > ·) → (∀ x ∈ ks, 1 ≤ x) → ∀ i : ℕ, 1 ≤ i → i ∉ ks →
    omitList ks a (i - ks.countP (fun x ↦ decide (x < i))) = a i
  | [], a, _, _, i, _, _ => by simp [omitList]
  | k :: ks, a, hpair, hpos, i, hi1, hin => by
    have hk_gt : ∀ x ∈ ks, k > x := (List.pairwise_cons.mp hpair).1
    have hpair' : ks.Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    have hpos' : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
    have hk1 : 1 ≤ k := hpos k (by simp); have hi_ne : i ≠ k := fun h ↦ hin (by simp [h])
    have hi_not' : i ∉ ks := fun h ↦ hin (by simp [h])
    rcases lt_or_gt_of_ne hi_ne with hik | hki
    · have hcp : (k :: ks).countP (fun x ↦ decide (x < i)) =
          ks.countP (fun x ↦ decide (x < i)) := by
        rw [List.countP_cons, decide_eq_false (by omega)]; rfl
      rw [omitList, hcp, omitList_apply ks _ hpair' hpos' i hi1 hi_not',
        ThetaExpansion.omitIndex_lt hik]
    · have hcp1 : ks.countP (fun x ↦ decide (x < i)) = ks.length :=
        List.countP_eq_length.mpr fun x hx ↦ decide_eq_true (by have := hk_gt x hx; omega)
      have hcp2 : ks.countP (fun x ↦ decide (x < i - 1)) = ks.length :=
        List.countP_eq_length.mpr fun x hx ↦ decide_eq_true (by have := hk_gt x hx; omega)
      have hcp_cons : (k :: ks).countP (fun x ↦ decide (x < i)) = ks.length + 1 := by
        rw [List.countP_cons, decide_eq_true hki, hcp1]; rfl
      have hi1_not' : i - 1 ∉ ks := fun h ↦ by have := hk_gt (i - 1) h; omega
      have hsub_eq : i - (k :: ks).countP (fun x ↦ decide (x < i)) =
          (i - 1) - ks.countP (fun x ↦ decide (x < i - 1)) := by omega
      rw [omitList, hsub_eq, omitList_apply ks _ hpair' hpos' (i - 1) (by omega) hi1_not',
        ThetaExpansion.omitIndex_ge (by omega : k ≤ i - 1)]
      congr 1; omega

private lemma convDen_omitList_bounds {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm2 : 2 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∀ (ks : List ℕ) (n : ℕ) (a : ℕ → ℕ),
      ks.Pairwise (· > ·) → (∀ x ∈ ks, 1 ≤ x ∧ x ≤ n) →
      (∀ i, 1 ≤ i → i ≤ n → m ≤ a i) →
      ThetaExpansion.convDen θ (omitList ks a) (n - ks.length) ≤ ThetaExpansion.convDen θ a n ∧
      ThetaExpansion.convDen θ a n ≤
        ThetaExpansion.convDen θ (omitList ks a) (n - ks.length) *
          (ks.map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod
  | [], n, a, _, _, _ => by simp [omitList]
  | k :: ks, n, a, hpair, hbnd, ha => by
    have hk_gt : ∀ x ∈ ks, k > x := (List.pairwise_cons.mp hpair).1
    have hpair' : ks.Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    have hk1 : 1 ≤ k := (hbnd k (by simp)).1
    have hkn : k ≤ n := (hbnd k (by simp)).2
    have hbnd' : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ n - 1 := fun x hx ↦
      ⟨(hbnd x (by simp [hx])).1, by have := hk_gt x hx; omega⟩
    let b := ThetaExpansion.omitIndex a k
    have hb : ∀ i, 1 ≤ i → i ≤ n - 1 → m ≤ b i := fun i hi1 hin1 ↦ by
      by_cases hik : i < k
      · rw [show b i = a i from ThetaExpansion.omitIndex_lt hik]; exact ha i hi1 (by omega)
      · push Not at hik; rw [show b i = a (i + 1) from ThetaExpansion.omitIndex_ge hik]
        exact ha (i + 1) (by omega) (by omega)
    obtain ⟨ih_le, ih_mul⟩ := convDen_omitList_bounds hθ0 hm2 hθm ks (n - 1) b hpair' hbnd' hb
    have hsub_len : (n - 1) - ks.length = n - (k :: ks).length := by rw [List.length_cons]; omega
    rw [hsub_len] at ih_le ih_mul
    have homit := ThetaExpansion.convDen_omit_bounds hθ0 hm2 hθm hk1 hkn ha
    have hQb_pos : 0 < ThetaExpansion.convDen θ b (n - 1) :=
      ThetaExpansion.convDen_pos hθ0 fun i hi1 hin ↦ by have := hb i hi1 hin; omega
    have hmθ_ge1 : 1 ≤ (m : ℝ) * θ := by
      have hm_sq : ((m : ℝ) * θ) ^ 2 = m := by rw [mul_pow, hθm]; field_simp
      nlinarith [show (1 : ℝ) ≤ m from by exact_mod_cast (by omega : 1 ≤ m),
        show 0 ≤ (m : ℝ) * θ by positivity]
    have hfac_ge1 : 1 ≤ ((a k + m : ℕ) : ℝ) * θ / 2 := by
      have hak_m : (m : ℝ) ≤ a k := by exact_mod_cast ha k hk1 hkn
      have hsum_ge : 2 * (m : ℝ) ≤ ((a k + m : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hQb_le_Qa : ThetaExpansion.convDen θ b (n - 1) ≤ ThetaExpansion.convDen θ a n := by
      have h1 := hfac_ge1.trans homit.1; rwa [le_div_iff₀ hQb_pos, one_mul] at h1
    have hQa_le_Qb : ThetaExpansion.convDen θ a n ≤
        ThetaExpansion.convDen θ b (n - 1) * (((a k + m : ℕ) : ℝ) * θ) := by
      have h2 := homit.2; rwa [div_le_iff₀ hQb_pos, mul_comm] at h2
    have hprod_eq : (ks.map fun x ↦ ((b x + m : ℕ) : ℝ) * θ).prod =
        (ks.map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod := by
      congr 1; refine List.map_congr_left fun x hx ↦ ?_
      rw [show b x = a x from ThetaExpansion.omitIndex_lt (hk_gt x hx)]
    rw [hprod_eq] at ih_mul
    refine ⟨ih_le.trans hQb_le_Qa, ?_⟩
    rw [omitList, List.map_cons, List.prod_cons]
    calc ThetaExpansion.convDen θ a n
        ≤ ThetaExpansion.convDen θ b (n - 1) * (((a k + m : ℕ) : ℝ) * θ) := hQa_le_Qb
      _ ≤ (ThetaExpansion.convDen θ (omitList ks b) (n - (k :: ks).length) *
            (ks.map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod) *
            (((a k + m : ℕ) : ℝ) * θ) := by gcongr
      _ = ThetaExpansion.convDen θ (omitList ks b) (n - (k :: ks).length) *
            (((a k + m : ℕ) : ℝ) * θ *
              (ks.map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod) := by ring

private lemma insertedFilter_eq_Ico (N₀ n : ℕ) :
    (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n) =
      Finset.Ico N₀ (N₀ + insertedCount N₀ n) := by
  set S := (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n)
  refine (Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_).symm
  · rw [Finset.mem_Ico] at hk; by_contra hnot
    have hgt : n < sparseSeq k := by
      by_contra hle; push Not at hle; exact hnot (mem_insertedFilter_iff.mpr ⟨hk.1, hle⟩)
    have hsub : S ⊆ Finset.Ico N₀ k := fun r hr ↦ by
      rw [mem_insertedFilter_iff] at hr
      exact Finset.mem_Ico.mpr ⟨hr.1, strictMono_sparseSeq.lt_iff_lt.mp (by omega)⟩
    have hle_card := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico N₀ k)
    have hcard : S.card = insertedCount N₀ n := rfl; omega
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]; rfl

private noncomputable def insertedDescList (N₀ t : ℕ) : List ℕ :=
  (List.range t).reverse.map fun r ↦ sparseSeq (N₀ + r)

private lemma insertedDescList_succ (N₀ t : ℕ) :
    insertedDescList N₀ (t + 1) = sparseSeq (N₀ + t) :: insertedDescList N₀ t := by
  simp [insertedDescList, List.range_succ]

private lemma insertedDescList_length (N₀ t : ℕ) :
    (insertedDescList N₀ t).length = t := by simp [insertedDescList]

private lemma insertedDescList_pairwise (N₀ : ℕ) :
    ∀ t : ℕ, (insertedDescList N₀ t).Pairwise (· > ·)
  | 0 => by simp [insertedDescList]
  | t + 1 => by
    rw [insertedDescList_succ, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, insertedDescList_pairwise N₀ t⟩
    simp only [insertedDescList, List.mem_map, List.mem_reverse, List.mem_range] at hx
    obtain ⟨r, hr, rfl⟩ := hx; exact strictMono_sparseSeq (by omega)

private lemma insertedDescList_countP_lt (N₀ i : ℕ) :
    ∀ t : ℕ, (insertedDescList N₀ t).countP (fun x ↦ decide (x < i)) =
      ((Finset.range t).filter fun r ↦ sparseSeq (N₀ + r) < i).card
  | 0 => by simp [insertedDescList]
  | t + 1 => by
    rw [insertedDescList_succ, List.countP_cons, insertedDescList_countP_lt N₀ i t,
      Finset.range_add_one, Finset.filter_insert]
    simp only [decide_eq_true_eq]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

private lemma insertedDescList_prod_le {θ : ℝ} (hθ0 : 0 < θ) {m N₀ K₃ : ℕ}
    {a : ℕ → ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hK : (C₀ + (m : ℝ)) * θ * (2 : ℝ) ^ (2 * N₀) ≤ (2 : ℝ) ^ K₃)
    (ha : ∀ r : ℕ, (a (sparseSeq (N₀ + r)) : ℝ) ≤ C₀ * (2 : ℝ) ^ (2 * (N₀ + r))) :
    ∀ t : ℕ, ((insertedDescList N₀ t).map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod ≤
      (2 : ℝ) ^ (t ^ 2 + K₃ * t)
  | 0 => by simp [insertedDescList]
  | t + 1 => by
    have ih := insertedDescList_prod_le hθ0 hC₀ hK ha t
    rw [insertedDescList_succ, List.map_cons, List.prod_cons]
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (N₀ + t)) := by
      exact_mod_cast Nat.one_le_pow (2 * (N₀ + t)) 2 (by norm_num)
    have hsum_le : ((a (sparseSeq (N₀ + t)) + m : ℕ) : ℝ) ≤
        (C₀ + (m : ℝ)) * (2 : ℝ) ^ (2 * (N₀ + t)) := by push_cast; nlinarith [ha t]
    have hterm_le : ((a (sparseSeq (N₀ + t)) + m : ℕ) : ℝ) * θ ≤ (2 : ℝ) ^ (K₃ + 2 * t) := by
      calc ((a (sparseSeq (N₀ + t)) + m : ℕ) : ℝ) * θ
          ≤ ((C₀ + (m : ℝ)) * (2 : ℝ) ^ (2 * (N₀ + t))) * θ := by gcongr
        _ = ((C₀ + (m : ℝ)) * θ * (2 : ℝ) ^ (2 * N₀)) * (2 : ℝ) ^ (2 * t) := by
            rw [show 2 * (N₀ + t) = 2 * N₀ + 2 * t by ring, pow_add]; ring
        _ ≤ (2 : ℝ) ^ K₃ * (2 : ℝ) ^ (2 * t) := by gcongr
        _ = (2 : ℝ) ^ (K₃ + 2 * t) := (pow_add 2 K₃ (2 * t)).symm
    have hprod_nn : 0 ≤ ((insertedDescList N₀ t).map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod := by
      refine List.prod_nonneg fun z hz ↦ ?_; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz; positivity
    calc ((a (sparseSeq (N₀ + t)) + m : ℕ) : ℝ) * θ *
          ((insertedDescList N₀ t).map fun x ↦ ((a x + m : ℕ) : ℝ) * θ).prod
        ≤ (2 : ℝ) ^ (K₃ + 2 * t) * (2 : ℝ) ^ (t ^ 2 + K₃ * t) :=
          mul_le_mul hterm_le ih hprod_nn (by positivity)
      _ = (2 : ℝ) ^ ((K₃ + 2 * t) + (t ^ 2 + K₃ * t)) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ ((t + 1) ^ 2 + K₃ * (t + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by ring_nf; omega)

/-- Two-sided comparison between the continuants `convDen θ (seedDigit θ N₀ y) (deletedIdx N₀ n)`
and `convDen θ (natDigit θ y) n`. -/
theorem convDen_deleted_le_and_mul_bound {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm2 : 2 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ} (hα : 0 < α) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
      ∀ y ∈ rawConstructedSubset θ m M N₀ α, ∀ n : ℕ,
        ThetaExpansion.convDen θ (seedDigit θ N₀ y) (deletedIdx N₀ n) ≤
          ThetaExpansion.convDen θ (ThetaExpansion.natDigit θ y) n ∧
        ThetaExpansion.convDen θ (ThetaExpansion.natDigit θ y) n ≤
          ThetaExpansion.convDen θ (seedDigit θ N₀ y) (deletedIdx N₀ n) * C₂ *
            (2 : ℝ) ^ ((insertedCount N₀ n : ℝ) ^ 2 + C₃ * (insertedCount N₀ n : ℝ)) := by
  set C₀ := digitExpConst M α
  have hC₀_ge1 : 1 ≤ C₀ := one_le_digitExpConst M α
  set K_base : ℝ := (C₀ + (m : ℝ)) * θ * (2 : ℝ) ^ (2 * N₀)
  set K₃ : ℕ := Nat.ceil K_base + 1
  have hK_le_pow : K_base ≤ (2 : ℝ) ^ K₃ := by
    have hpow : ((Nat.ceil K_base + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil K_base + 1) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    push_cast at hpow; linarith [Nat.le_ceil K_base]
  refine ⟨1, (K₃ : ℝ), one_pos, by positivity, fun y hy n ↦ ?_⟩
  have hm0 : 0 < m := by omega
  have hy_raw := hy; rw [rawConstructedSubset_def] at hy
  set a := ThetaExpansion.natDigit θ y
  have ha_ge : ∀ i, 1 ≤ i → m ≤ a i := fun i hi ↦
    ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hy.1 hy.2.1 hi
  set t := insertedCount N₀ n
  set ks := insertedDescList N₀ t
  have hks_pair : ks.Pairwise (· > ·) := insertedDescList_pairwise N₀ t
  have hks_mem_iff : ∀ x, x ∈ ks ↔ ∃ r < t, sparseSeq (N₀ + r) = x := fun x ↦ by
    simp [ks, insertedDescList]
  have hks_bnd : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ n := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := (hks_mem_iff x).mp hx
    have hmem : N₀ + r ∈ (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n) := by
      rw [insertedFilter_eq_Ico N₀ n, Finset.mem_Ico]; omega
    exact ⟨sparseSeq_pos _, (mem_insertedFilter_iff.mp hmem).2⟩
  obtain ⟨h_omit_le, h_omit_mul⟩ :=
    convDen_omitList_bounds hθ0 hm2 hθm ks n a hks_pair hks_bnd (fun i hi _ ↦ ha_ge i hi)
  have hsub_eq : n - ks.length = deletedIdx N₀ n := by
    rw [insertedDescList_length N₀ t, deletedIdx_def]
  rw [hsub_eq] at h_omit_le h_omit_mul
  have hcongr : ThetaExpansion.convDen θ (omitList ks a) (deletedIdx N₀ n) =
      ThetaExpansion.convDen θ (seedDigit θ N₀ y) (deletedIdx N₀ n) := by
    refine ThetaExpansion.convDen_congr θ fun j hj1 hjn ↦ ?_
    set i := expandIdx N₀ j
    have hi1 : 1 ≤ i := expandIdx_pos hj1
    have hin : i ≤ n := expandIdx_le_of_le_deletedIdx hj1 hjn
    have hi_not_ins : ¬ IsInsertedIndex N₀ i := not_isInsertedIndex_expandIdx N₀ j
    have hi_not_ks : i ∉ ks := fun h ↦ by
      obtain ⟨r, _, hr_eq⟩ := (hks_mem_iff i).mp h
      exact hi_not_ins ⟨N₀ + r, Nat.le_add_right N₀ r, hr_eq⟩
    have hcp_eq : ks.countP (fun x ↦ decide (x < i)) = insertedCount N₀ i := by
      rw [insertedDescList_countP_lt N₀ i t, insertedCount_def]
      refine Finset.card_bij (fun r _ ↦ N₀ + r) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by omega)
        (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact mem_insertedFilter_iff.mpr ⟨Nat.le_add_right N₀ r, hr.2.le⟩
      · rw [mem_insertedFilter_iff] at hk
        have hkn : N₀ + (k - N₀) ∈ (Finset.Icc N₀ n).filter (fun k' ↦ sparseSeq k' ≤ n) := by
          rw [Nat.add_sub_cancel' hk.1]; exact mem_insertedFilter_iff.mpr ⟨hk.1, hk.2.trans hin⟩
        rw [insertedFilter_eq_Ico N₀ n, Finset.mem_Ico] at hkn
        refine ⟨k - N₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
          Nat.add_sub_cancel' hk.1⟩
        rw [Nat.add_sub_cancel' hk.1]
        exact lt_of_le_of_ne hk.2 (fun heq ↦ hi_not_ins ⟨k, hk.1, heq⟩)
    have hidx_eq : i - ks.countP (fun x ↦ decide (x < i)) = j := by
      rw [hcp_eq, ← deletedIdx_def, deletedIdx_expandIdx]
    have happ := omitList_apply ks a hks_pair (fun x hx ↦ (hks_bnd x hx).1) i hi1 hi_not_ks
    obtain ⟨m', rfl⟩ : ∃ m', j = m' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
    rw [hidx_eq] at happ; rw [happ, seedDigit_succ]
  rw [hcongr] at h_omit_le h_omit_mul
  refine ⟨h_omit_le, ?_⟩
  have hprod_le := insertedDescList_prod_le hθ0 (by positivity) hK_le_pow
    (fun r ↦ natDigit_sparseSeq_le_digitExpConst hN₀ hα hy_raw (Nat.le_add_right N₀ r)) t
  have hrpow_eq : ((2 : ℝ) ^ (t ^ 2 + K₃ * t)) =
      (2 : ℝ) ^ ((t : ℝ) ^ 2 + (K₃ : ℝ) * (t : ℝ)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [mul_one, ← hrpow_eq]
  have hconv_nn : 0 ≤ ThetaExpansion.convDen θ (seedDigit θ N₀ y) (deletedIdx N₀ n) :=
    (ThetaExpansion.convDen_pos hθ0 fun j hj _ ↦ hm0.trans_le (seedDigit_bounds hy_raw hj).1).le
  exact h_omit_mul.trans (mul_le_mul_of_nonneg_left hprod_le hconv_nn)

/-! ### `(1 - ε)`-H\"older Continuity of the Seed Map -/

private noncomputable def logRpowBound (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 3)) ^ ((4 : ℝ) / 3)

private lemma le_log_add_one_rpow_of_sparseSeq_le {k i : ℕ} (h : sparseSeq k ≤ i) :
    (k : ℝ) ≤ (Real.log ((i : ℝ) + 1)) ^ ((4 : ℝ) / 3) := by
  have h1 := Nat.lt_floor_add_one (Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4))); rw [← sparseSeq_def] at h1
  have hfl : Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4)) ≤ (i : ℝ) + 1 := by
    linarith [show (sparseSeq k : ℝ) ≤ i from Nat.cast_le.mpr h]
  have hlog : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ Real.log ((i : ℝ) + 1) := by
    rw [← Real.log_exp ((k : ℝ) ^ ((3 : ℝ) / 4))]; exact Real.log_le_log (Real.exp_pos _) hfl
  exact (by rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num :
    (k : ℝ) = ((k : ℝ) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 3)).trans_le
      (Real.rpow_le_rpow (by positivity) hlog (by norm_num))

private lemma insertedCount_le_logRpowBound (N₀ n : ℕ) :
    (insertedCount N₀ n : ℝ) ≤ logRpowBound n + 1 := by
  set t := insertedCount N₀ n
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero, logRpowBound]
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 3)
    positivity
  · have hmem : N₀ + (t - 1) ∈ (Finset.Icc N₀ n).filter (fun k ↦ sparseSeq k ≤ n) := by
      rw [insertedFilter_eq_Ico N₀ n, Finset.mem_Ico]; omega
    have hle := le_log_add_one_rpow_of_sparseSeq_le
      ((mem_insertedFilter_iff.mp hmem).2.trans (Nat.le_add_right n 2))
    rw [show (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 by push_cast; ring, ← logRpowBound] at hle
    linarith [show (t : ℝ) ≤ ((N₀ + (t - 1) : ℕ) : ℝ) + 1 by exact_mod_cast (by omega)]

private lemma natDigit_le_exp_logRpowBound {θ : ℝ} {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : y ∈ rawConstructedSubset θ m M N₀ α)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 2) :
    (ThetaExpansion.natDigit θ y i : ℝ) ≤ digitExpConst M α * (2 : ℝ) ^ (2 * logRpowBound n) := by
  have hL_nn : 0 ≤ logRpowBound n :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
  have hC₀_pos : 0 < digitExpConst M α := lt_of_lt_of_le zero_lt_one (one_le_digitExpConst M α)
  by_cases hins : IsInsertedIndex N₀ i
  · rw [isInsertedIndex_def] at hins; obtain ⟨j, hjN, rfl⟩ := hins
    have hj_le := le_log_add_one_rpow_of_sparseSeq_le hin
    rw [show (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 by push_cast; ring, ← logRpowBound] at hj_le
    have hpow_le : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * logRpowBound n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    exact (natDigit_sparseSeq_le_digitExpConst hN₀ hα hy hjN).trans
      (mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le)
  · rw [rawConstructedSubset_def] at hy
    exact ((Nat.cast_le.mpr (hy.2.2.2 i hi1 hins).2).trans (M_le_digitExpConst M α)).trans
      (le_mul_of_one_le_right hC₀_pos.le (Real.one_le_rpow (by norm_num) (by positivity)))

private lemma log_le_eight_rpow_one_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have hu : 0 < x ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hx _
  have hpow : (x ^ ((1 : ℝ) / 8)) ^ 8 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hlog : Real.log x = 8 * Real.log (x ^ ((1 : ℝ) / 8)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma holder_seq_bound {C₀ C₂ C₃ ε : ℝ} (hC₀ : 1 ≤ C₀) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      48 * C₀ ^ 3 * C₂ ^ 2 *
        (2 : ℝ) ^ (2 * ((logRpowBound n + 1) ^ 2 + C₃ * (logRpowBound n + 1)) +
          6 * logRpowBound n) /
        (3 : ℝ) ^ (ε * ((n : ℝ) - 1)) ≤ c := by
  have hlog3 : 0 < Real.log 3 := lt_trans zero_lt_one
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  set δ : ℝ := Real.log 3 * ε; have hδ_pos : 0 < δ := mul_pos hlog3 hε
  set K : ℝ := Real.log 2 * (674 + 34 * C₃); set M_exp : ℝ := 4 * δ + K ^ 2 / (4 * δ)
  refine ⟨48 * C₀ ^ 3 * C₂ ^ 2 * Real.exp M_exp, by positivity, fun n ↦ ?_⟩
  set x : ℝ := (n : ℝ) + 3
  have hx1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : 0 < x := by positivity
  set u : ℝ := x ^ ((1 : ℝ) / 6); set z : ℝ := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 (by norm_num)
  have hu2_eq : u ^ 2 = z := by
    dsimp only [u, z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hu_le_z : u ≤ z := by nlinarith
  have hz3_eq : z ^ 3 = x := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hz2_le : z ^ 2 ≤ x := by
    linarith [hz3_eq, show z ^ 3 - z ^ 2 = z ^ 2 * (z - 1) by ring,
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz1)]
  have hL_nn : 0 ≤ logRpowBound n := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hL_le : logRpowBound n ≤ 16 * u := by
    rw [logRpowBound]
    have h8 : (8 : ℝ) ^ ((4 : ℝ) / 3) = 16 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hx6 : (x ^ ((1 : ℝ) / 8)) ^ ((4 : ℝ) / 3) = u := by
      dsimp only [u]; rw [← Real.rpow_mul hx0.le]; norm_num
    exact (Real.rpow_le_rpow (Real.log_nonneg hx1)
      (log_le_eight_rpow_one_eighth hx0) (by norm_num)).trans_eq
        ((Real.mul_rpow (by norm_num) (by positivity)).trans (by rw [h8, hx6]))
  have hL2_le : (logRpowBound n) ^ 2 ≤ 256 * z := by
    linarith [pow_le_pow_left₀ hL_nn hL_le 2, show (16 * u) ^ 2 = 256 * u ^ 2 by ring, hu2_eq]
  set E := 2 * ((logRpowBound n + 1) ^ 2 + C₃ * (logRpowBound n + 1)) + 6 * logRpowBound n
  have hE_le : E ≤ (674 + 34 * C₃) * z := by
    have h1 : (logRpowBound n + 1) ^ 2 = (logRpowBound n) ^ 2 + 2 * logRpowBound n + 1 := by ring
    linarith [mul_le_mul_of_nonneg_left (by linarith : logRpowBound n + 1 ≤ 17 * z) hC₃.le]
  have h2_eq : (2 : ℝ) ^ E = Real.exp (Real.log 2 * E) := Real.rpow_def_of_pos (by norm_num) E
  have h3_eq : (3 : ℝ) ^ (ε * ((n : ℝ) - 1)) = Real.exp (δ * ((n : ℝ) - 1)) := by
    dsimp only [δ]; rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [mul_div_assoc, h2_eq, h3_eq, ← Real.exp_sub]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hKE : Real.log 2 * E ≤ K * z :=
    (mul_le_mul_of_nonneg_left hE_le (Real.log_nonneg (by norm_num))).trans_eq (by ring)
  have hnx : δ * (z ^ 2 - 4) ≤ δ * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by dsimp only [x] at hz2_le; linarith) hδ_pos.le
  have hquad : K * z - δ * z ^ 2 ≤ K ^ 2 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * δ * z - K)]
  dsimp only [M_exp]; linarith

private lemma seedMap_holder_on_rawConstructedSubset_of_lt_one {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y₁ ∈ rawConstructedSubset θ m M N₀ α, ∀ y₂ ∈ rawConstructedSubset θ m M N₀ α,
        |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ c * |y₁ - y₂| ^ (1 - ε) := by
  have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_sq_eq_inv hθ0 hθ1 hθm
  obtain ⟨C₂, C₃, hC₂, hC₃, hconv⟩ := convDen_deleted_le_and_mul_bound hθ0 hm2 hθm hN₀ hα
  set C₀ := digitExpConst M α; have hC₀ : 1 ≤ C₀ := one_le_digitExpConst M α
  obtain ⟨c, hc_pos, hc_bnd⟩ := holder_seq_bound hC₀ hC₂ hC₃ hε0
  suffices h_ord : ∀ y₁ ∈ rawConstructedSubset θ m M N₀ α,
      ∀ y₂ ∈ rawConstructedSubset θ m M N₀ α, ∀ n : ℕ,
        (∀ i, 1 ≤ i → i ≤ n →
          ThetaExpansion.natDigit θ y₁ i = ThetaExpansion.natDigit θ y₂ i) →
        ThetaExpansion.natDigit θ y₁ (n + 1) < ThetaExpansion.natDigit θ y₂ (n + 1) →
        |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ c * |y₁ - y₂| ^ (1 - ε) by
    refine ⟨c, hc_pos, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    by_cases heq : y₁ = y₂
    · subst heq; simp only [sub_self, abs_zero]
      exact mul_nonneg hc_pos.le (Real.rpow_nonneg le_rfl _)
    have hdiff : ∃ k : ℕ,
        ThetaExpansion.natDigit θ y₁ (k + 1) ≠ ThetaExpansion.natDigit θ y₂ (k + 1) := by
      by_contra hall; push Not at hall; apply heq
      rw [rawConstructedSubset_def] at hy₁ hy₂
      rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₁.1 hy₁.2.1,
        ← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₂.1 hy₂.2.1]
      refine ThetaExpansion.evalSeq_congr fun i hi ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩; exact hall k
    classical
    set n := Nat.find hdiff
    have hagree : ∀ i, 1 ≤ i → i ≤ n →
        ThetaExpansion.natDigit θ y₁ i = ThetaExpansion.natDigit θ y₂ i := fun i hi1 hin ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      exact Decidable.not_not.mp (Nat.find_min hdiff (by omega : k < n))
    rcases lt_or_gt_of_ne (Nat.find_spec hdiff) with hlt | hgt
    · exact h_ord y₁ hy₁ y₂ hy₂ n hagree hlt
    · rw [abs_sub_comm (seedMap θ N₀ y₁), abs_sub_comm y₁]
      exact h_ord y₂ hy₂ y₁ hy₁ n (fun i hi1 hin ↦ (hagree i hi1 hin).symm) hgt
  intro y₁ hy₁ y₂ hy₂ n hagree hlt
  set w₁ := ThetaExpansion.natDigit θ y₁; set w₂ := ThetaExpansion.natDigit θ y₂
  have hy₁_raw := hy₁; have hy₂_raw := hy₂; rw [rawConstructedSubset_def] at hy₁ hy₂
  have hw₁ : ∀ i, 1 ≤ i → m ≤ w₁ i := fun i hi ↦
    ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hy₁.1 hy₁.2.1 hi
  have hw₂ : ∀ i, 1 ≤ i → m ≤ w₂ i := fun i hi ↦
    ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hy₂.1 hy₂.2.1 hi
  have hev₁ := ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₁.1 hy₁.2.1
  have hev₂ := ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₂.1 hy₂.2.1
  set L := logRpowBound n; set Q := ThetaExpansion.convDen θ w₂ n
  set Qs := ThetaExpansion.convDen θ (seedDigit θ N₀ y₂) (deletedIdx N₀ n)
  have hQ_pos : 0 < Q := ThetaExpansion.convDen_pos hθ0 fun i hi _ ↦ hm0.trans_le (hw₂ i hi)
  have hQs_pos : 0 < Qs :=
    ThetaExpansion.convDen_pos hθ0 fun j hj _ ↦ hm0.trans_le (seedDigit_bounds hy₂_raw hj).1
  have hL_nn : 0 ≤ L :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
  set W := C₀ * (2 : ℝ) ^ (2 * L); set D := 48 * C₀ ^ 3 * (2 : ℝ) ^ (6 * L)
  have hW_ge1 : 1 ≤ W := by
    nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ 2 * L)]
  have hD_ge1 : 1 ≤ D := by
    have hpow : 1 ≤ (2 : ℝ) ^ (6 * L) := Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [D]; nlinarith [one_le_pow₀ hC₀ (n := 3)]
  have hd₁ : (w₁ (n + 1) : ℝ) ≤ W :=
    natDigit_le_exp_logRpowBound hN₀ hα hy₁_raw (Nat.succ_pos n) (by omega)
  have hd₂ : (w₂ (n + 2) : ℝ) ≤ W :=
    natDigit_le_exp_logRpowBound hN₀ hα hy₂_raw (by omega) le_rfl
  have hfac_le : (1 + θ ^ 2) ^ 2 * θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
      ((w₂ (n + 2) : ℝ) + 1) ≤ D := by
    have hθ_fac : (1 + θ ^ 2) ^ 2 * θ ≤ 4 := by
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
      nlinarith [show (1 + θ ^ 2) ^ 2 ≤ 4 by nlinarith]
    have hp : ((2 : ℝ) ^ (2 * L)) ^ 3 = (2 : ℝ) ^ (6 * L) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    exact (by gcongr <;> linarith :
      (1 + θ ^ 2) ^ 2 * θ * ((w₁ (n + 1) : ℝ) + 1) * ((w₁ (n + 1) : ℝ) + 2) *
        ((w₂ (n + 2) : ℝ) + 1) ≤ 4 * (2 * W) * (3 * W) * (2 * W)).trans_eq
      (by dsimp only [W, D]; rw [← hp]; ring)
  have hdist := (evalSeq_dist_bounds hθ0 hθ1 hm0 hθm hw₁ hw₂ hagree hlt).1; rw [hev₁, hev₂] at hdist
  have hy_dist_ge : 1 / (D * Q ^ 2) ≤ |y₁ - y₂| :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hfac_le (by positivity))).trans hdist
  set A := C₂ ^ 2 * (2 : ℝ) ^ (2 * ((L + 1) ^ 2 + C₃ * (L + 1)))
  have hseed_dist : |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ θ / Qs ^ 2 :=
    evalSeq_dist_le hθ0 hm0 hθm (fun j hj ↦ (seedDigit_bounds hy₁_raw hj).1)
      (fun j hj ↦ (seedDigit_bounds hy₂_raw hj).1) (seedDigit_eq_of_natDigit_eq hagree)
  have hQ_le_Qs : Q ^ 2 ≤ Qs ^ 2 * A := by
    set t : ℝ := (insertedCount N₀ n : ℝ)
    have ht_le : t ≤ L + 1 := insertedCount_le_logRpowBound N₀ n
    have hexp_t : t ^ 2 + C₃ * t ≤ (L + 1) ^ 2 + C₃ * (L + 1) := by
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2,
        mul_le_mul_of_nonneg_left ht_le hC₃.le]
    have hpow_t : (2 : ℝ) ^ (t ^ 2 + C₃ * t) ≤ (2 : ℝ) ^ ((L + 1) ^ 2 + C₃ * (L + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_t
    have hQ_le : Q ≤ Qs * C₂ * (2 : ℝ) ^ ((L + 1) ^ 2 + C₃ * (L + 1)) :=
      (hconv y₂ hy₂_raw n).2.trans (mul_le_mul_of_nonneg_left hpow_t (by positivity))
    have hp : ((2 : ℝ) ^ ((L + 1) ^ 2 + C₃ * (L + 1))) ^ 2 =
        (2 : ℝ) ^ (2 * ((L + 1) ^ 2 + C₃ * (L + 1))) := by
      rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
    exact (pow_le_pow_left₀ hQ_pos.le hQ_le 2).trans_eq (by dsimp only [A]; rw [← hp]; ring)
  have hf_le : |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ A / Q ^ 2 := by
    have h1 := hseed_dist.trans (div_le_div_of_nonneg_right hθ1.le (by positivity))
    exact h1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  have hQ_rpow : (3 : ℝ) ^ (ε * ((n : ℝ) - 1)) ≤ Q ^ (2 * ε) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Q, ThetaExpansion.convDen_zero, Real.one_rpow, Nat.cast_zero]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith : ε * ((0 : ℝ) - 1) ≤ 0)
    · have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
      have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
      have hexp_Q := (Real.rpow_le_rpow (by norm_num) hm3 hexp_nn).trans
        (ThetaExpansion.exponential_growth hθ0 hm0 hθm hn fun i hi _ ↦ hw₂ i hi)
      exact (by rw [← Real.rpow_mul (by norm_num)]; ring_nf :
        (3 : ℝ) ^ (ε * ((n : ℝ) - 1)) = ((3 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ (2 * ε)).trans_le
        (Real.rpow_le_rpow (by positivity) hexp_Q (by positivity))
  have hrpow_y : (1 / (D * Q ^ 2)) ^ (1 - ε) ≤ |y₁ - y₂| ^ (1 - ε) :=
    Real.rpow_le_rpow (by positivity) hy_dist_ge (by linarith)
  have hDQ_inv : (D * Q ^ 2) ^ (1 - ε) * (1 / (D * Q ^ 2)) ^ (1 - ε) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity),
      Real.one_rpow]
  have hDQ_le : (D * Q ^ 2) ^ (1 - ε) ≤ D * Q ^ (2 - 2 * ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hD1 : D ^ (1 - ε) ≤ D := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith : 1 - ε ≤ 1)
    have hQ1 : (Q ^ 2) ^ (1 - ε) = Q ^ (2 - 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; ring_nf
    rw [hQ1]; exact mul_le_mul_of_nonneg_right hD1 (by positivity)
  have hQ2_split : Q ^ 2 = Q ^ (2 - 2 * ε) * Q ^ (2 * ε) := by
    rw [← Real.rpow_add hQ_pos, show 2 - 2 * ε + 2 * ε = (2 : ℝ) by ring, Real.rpow_two]
  have hAD_eq : A * D =
      48 * C₀ ^ 3 * C₂ ^ 2 * (2 : ℝ) ^ (2 * ((L + 1) ^ 2 + C₃ * (L + 1)) + 6 * L) := by
    dsimp only [A, D]; rw [Real.rpow_add (by norm_num)]; ring
  have h1 : A * (D * Q ^ 2) ^ (1 - ε) / Q ^ 2 ≤ c := by
    calc A * (D * Q ^ 2) ^ (1 - ε) / Q ^ 2
        ≤ A * (D * Q ^ (2 - 2 * ε)) / (Q ^ (2 - 2 * ε) * Q ^ (2 * ε)) := by
          rw [← hQ2_split]; gcongr
      _ = (A * D) / Q ^ (2 * ε) := by
          have hne : Q ^ (2 - 2 * ε) ≠ 0 := by positivity
          field_simp
      _ ≤ (A * D) / (3 : ℝ) ^ (ε * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_rpow
      _ ≤ c := by rw [hAD_eq]; exact hc_bnd n
  have hA_ratio : A / Q ^ 2 ≤ c * (1 / (D * Q ^ 2)) ^ (1 - ε) := by
    calc A / Q ^ 2
        = (A / Q ^ 2) * ((D * Q ^ 2) ^ (1 - ε) * (1 / (D * Q ^ 2)) ^ (1 - ε)) := by
          rw [hDQ_inv, mul_one]
      _ = (A * (D * Q ^ 2) ^ (1 - ε) / Q ^ 2) * (1 / (D * Q ^ 2)) ^ (1 - ε) := by ring
      _ ≤ c * (1 / (D * Q ^ 2)) ^ (1 - ε) := mul_le_mul_of_nonneg_right h1 (by positivity)
  exact hf_le.trans (hA_ratio.trans (mul_le_mul_of_nonneg_left hrpow_y hc_pos.le))

/-- For every `ε > 0`, the digit-deletion seed map `seedMap θ N₀` is `(1 - ε)`-H\"older continuous
on `rawConstructedSubset θ m M N₀ α`. -/
theorem seedMap_holder_on_rawConstructedSubset {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y₁ ∈ rawConstructedSubset θ m M N₀ α, ∀ y₂ ∈ rawConstructedSubset θ m M N₀ α,
        |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ c * |y₁ - y₂| ^ (1 - ε) := by
  set ε' : ℝ := min (ε / 2) (1 / 2); have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨c, hc_pos, hc⟩ :=
    seedMap_holder_on_rawConstructedSubset_of_lt_one hθ0 hθ1 hm0 hθm hN₀ hα hε'0 hε'1
  refine ⟨c, hc_pos, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  by_cases heq : y₁ = y₂
  · subst heq; simp only [sub_self, abs_zero]
    exact mul_nonneg hc_pos.le (Real.rpow_nonneg le_rfl _)
  · have hpos : 0 < |y₁ - y₂| := abs_sub_pos.mpr heq
    have hle1 : |y₁ - y₂| ≤ 1 := by
      rw [rawConstructedSubset_def] at hy₁ hy₂
      exact (abs_sub_le_iff.mpr ⟨by linarith [hy₁.1.1, hy₁.1.2, hy₂.1.1, hy₂.1.2],
        by linarith [hy₁.1.1, hy₁.1.2, hy₂.1.1, hy₂.1.2]⟩).trans hθ1.le
    exact (hc y₁ hy₁ y₂ hy₂).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)) hc_pos.le)

/-- For every `ε > 0`, the digit-deletion seed map `seedMap θ N₀` is `(1 - ε)`-H\"older continuous
on `constructedSubset θ m M N₀ α`. -/
theorem seedMap_holder_on_constructedSubset {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y₁ ∈ constructedSubset θ m M N₀ α, ∀ y₂ ∈ constructedSubset θ m M N₀ α,
        |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ c * |y₁ - y₂| ^ (1 - ε) := by
  obtain ⟨c, hc_pos, hc⟩ := seedMap_holder_on_rawConstructedSubset hθ0 hθ1 hm0 hθm hN₀ hα hε
  exact ⟨c, hc_pos, fun y₁ hy₁ y₂ hy₂ ↦
    hc y₁ (mem_constructedSubset_iff.mp hy₁).1 y₂ (mem_constructedSubset_iff.mp hy₂).1⟩

/-- For every `ε > 0`, the digit-deletion seed map `seedMap θ N₀` is `(1 - ε)`-H\"older continuous
on every symbolic cylinder piece `cylinderPiece θ m M N₀ L α a`. -/
theorem lem_holder_continuity {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M N₀ L : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hα : 0 < α) (a : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y₁ ∈ cylinderPiece θ m M N₀ L α a, ∀ y₂ ∈ cylinderPiece θ m M N₀ L α a,
        |seedMap θ N₀ y₁ - seedMap θ N₀ y₂| ≤ c * |y₁ - y₂| ^ (1 - ε) := by
  obtain ⟨c, hc_pos, hc⟩ := seedMap_holder_on_constructedSubset hθ0 hθ1 hm0 hθm hN₀ hα hε
  exact ⟨c, hc_pos, fun y₁ hy₁ y₂ hy₂ ↦
    hc y₁ (mem_cylinderPiece_iff.mp hy₁).1 y₂ (mem_cylinderPiece_iff.mp hy₂).1⟩

end Papers.arxiv_2604_00587

end

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Przemysław Rola,
"An equality condition for the Dobrushin bound on attention rollout and how
often it holds in trained transformers", arXiv:2610.05558 (v1),
https://arxiv.org/abs/2610.05558v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2610_05558/README.md. -/

public import Papers.arxiv_2610_05558.Setup

/-!
# Causal Attention Lower Bounds, Doeblin Entrywise Looseness, and Leave-One-Out Token Carriers

Formalization of the structural Dobrushin ergodicity bounds in Section 4 of Przemysław Rola,
*"An equality condition for the Dobrushin bound on attention rollout and how often it holds in
trained transformers"* (`arXiv:2610.05558v1`):

1. **Causal-masked decoder attention lower bound** (Section 4, lines 478–488): in a causally
   masked row-stochastic attention matrix (`A i k = 0` for `i < k`), the first token attends only
   to itself (`A ⊥ = e_⊥`), overlap with row `j` equals `A j ⊥`, and therefore
   `1 - min_j A j ⊥ ≤ dobrushinCoeff A`. More generally, row `i` overlaps row `j` only on
   positions `k ≤ i`, giving `1 - min_j (∑ k ≤ i, A j k) ≤ dobrushinCoeff A`.
2. **Classical Doeblin entrywise bound and averaging looseness** (Section 4.4): if every entry
of `A` is at least `ε`, then
   `dobrushinCoeff A ≤ 1 - N * ε` (`doeblinEntryBound A = 1 - N * minEntry A`). Under convex
   averaging across heads, inputs, or two-stage head-and-dataset averages, `minEntry` is
   super-extremal (averaging can fill in zero entries strictly) and `doeblinEntryBound` is
   sub-extremal, while `dobrushinCoeff A < dobrushinEntryBound A` can hold strictly on positive
   row-stochastic matrices.
3. **Tokenwise decomposition and leave-one-out carrier drops** (Section 4.5): `dobrushinCoeff A
= max_i c_i(A)` with
   `c_i(A) = max_j tvDist (A i) (A j)` (`tokenDobrushinMax`), leave-one-out coefficient
   `κ_{-i}(A) = max_{j, k ≠ i} tvDist (A j) (A k)` (`leaveOneOutDobrushinCoeff`, distinguished
   from `dobrushinCoeff (contentSubchain A (univ.erase i))`), carrier drop
   `Δ_i(A) = κ(A) - κ_{-i}(A)` (`dobrushinCarrierDrop`), characterization of `0 < Δ_i(A)` via
   membership in every `κ(A)`-attaining pair, and the theorem that at most two tokens have a
   strictly positive carrier drop (`card ≤ 2`), together with concrete `Fin 3` witnesses realizing
   cardinalities `0`, `1`, and `2`.

## Main declarations

* `Papers.arxiv_2610_05558.IsCausalMasked`,
  `Papers.arxiv_2610_05558.IsCausalMasked.bot_row_eq_ite`,
  `Papers.arxiv_2610_05558.IsCausalMasked.one_sub_apply_bot_le_dobrushinCoeff`,
  `Papers.arxiv_2610_05558.IsCausalMasked.dobrushinCoeff_ge_one_sub_inf'`,
  `Papers.arxiv_2610_05558.IsCausalMasked.sum_min_eq_sum_filter_le`,
  `Papers.arxiv_2610_05558.IsCausalMasked.one_sub_sum_filter_le_dobrushinCoeff`,
  `Papers.arxiv_2610_05558.IsCausalMasked.dobrushinCoeff_ge_one_sub_inf'_sum_filter`
* `Papers.arxiv_2610_05558.minEntry`,
  `Papers.arxiv_2610_05558.doeblinEntryBound`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_le_one_sub_card_mul_of_forall_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_le_doeblinEntryBound`,
  `Papers.arxiv_2610_05558.minEntry_sum_smul_ge`,
  `Papers.arxiv_2610_05558.minEntry_datasetAvg_ge`,
  `Papers.arxiv_2610_05558.minEntry_headAvgAttention_ge`,
  `Papers.arxiv_2610_05558.minEntry_datasetAvg_headAvgAttention_ge`,
  `Papers.arxiv_2610_05558.doeblinEntryBound_sum_smul_le`,
  `Papers.arxiv_2610_05558.doeblinEntryBound_datasetAvg_le`,
  `Papers.arxiv_2610_05558.doeblinEntryBound_datasetAvg_headAvgAttention_le`,
  `Papers.arxiv_2610_05558.exists_minEntry_datasetAvg_gt`,
  `Papers.arxiv_2610_05558.exists_dobrushinCoeff_lt_doeblinEntryBound`
* `Papers.arxiv_2610_05558.tokenDobrushinMax`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_eq_sup'_tokenDobrushinMax`,
  `Papers.arxiv_2610_05558.leaveOneOutDobrushinCoeff`,
  `Papers.arxiv_2610_05558.dobrushinCarrierDrop`,
  `Papers.arxiv_2610_05558.dobrushinCarrierDrop_pos_iff`,
  `Papers.arxiv_2610_05558.card_filter_dobrushinCarrierDrop_pos_le_two`,
  `Papers.arxiv_2610_05558.exists_leaveOneOutDobrushinCoeff_ne_dobrushinCoeff_contentSubchain`,
  `Papers.arxiv_2610_05558.exists_fin3_carrierDrop_card_zero`,
  `Papers.arxiv_2610_05558.exists_fin3_carrierDrop_card_one`,
  `Papers.arxiv_2610_05558.exists_fin3_carrierDrop_card_two`

## Source correspondence

`tau_residual.tex`:
* `\label{sec:emp}` (Section 4, lines 478–488): `IsCausalMasked`, `IsCausalMasked.bot_apply_bot`,
  `IsCausalMasked.bot_row_eq_ite`, `IsCausalMasked.sum_min_bot_row_eq`,
  `IsCausalMasked.one_sub_apply_bot_le_dobrushinCoeff`,
  `IsCausalMasked.dobrushinCoeff_ge_one_sub_inf'`, `IsCausalMasked.sum_min_eq_sum_filter_le`,
  `IsCausalMasked.one_sub_sum_filter_le_dobrushinCoeff`,
  `IsCausalMasked.dobrushinCoeff_ge_one_sub_inf'_sum_filter`.
* `\label{sec:entrywise}` (Section 4.4, lines 722–757): `minEntry`, `doeblinEntryBound`,
  `dobrushinCoeff_le_one_sub_card_mul_of_forall_le`, `dobrushinCoeff_le_doeblinEntryBound`,
  `minEntry_sum_smul_ge`, `minEntry_datasetAvg_ge`, `minEntry_headAvgAttention_ge`,
  `minEntry_datasetAvg_headAvgAttention_ge`, `doeblinEntryBound_sum_smul_le`,
  `doeblinEntryBound_datasetAvg_le`, `doeblinEntryBound_datasetAvg_headAvgAttention_le`,
  `exists_minEntry_datasetAvg_gt`, `exists_dobrushinCoeff_lt_doeblinEntryBound`.
* `\label{sec:carrier}` (Section 4.5, lines 759–819): `tokenDobrushinMax`,
  `dobrushinCoeff_eq_sup'_tokenDobrushinMax`, `leaveOneOutDobrushinCoeff`,
  `leaveOneOutDobrushinCoeff_eq_sup'_of_nontrivial`, `dobrushinCarrierDrop`,
  `dobrushinCarrierDrop_pos_iff`, `card_filter_dobrushinCarrierDrop_pos_le_two`,
  `exists_leaveOneOutDobrushinCoeff_ne_dobrushinCoeff_contentSubchain`,
  `exists_fin3_carrierDrop_card_zero`, `exists_fin3_carrierDrop_card_one`,
  `exists_fin3_carrierDrop_card_two`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_05558

open Matrix

/-! ### 1. Causal-masked decoder attention and prefix-mass Dobrushin lower bounds -/

section CausalMask

/-- A square matrix `A : Matrix ι ι ℝ` is *causally masked* with respect to `<` if every entry
`A i k` with `i < k` vanishes (`∀ i k : ι, i < k → A i k = 0`). -/
def IsCausalMasked {ι : Type*} [LT ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ i k : ι, i < k → A i k = 0

/-- Definitional equation for `Papers.arxiv_2610_05558.IsCausalMasked`. -/
theorem isCausalMasked_def {ι : Type*} [LT ι] (A : Matrix ι ι ℝ) :
    IsCausalMasked A = ∀ i k : ι, i < k → A i k = 0 := by
  rfl

/-- Characterization of `Papers.arxiv_2610_05558.IsCausalMasked`. -/
@[simp, grind =]
theorem isCausalMasked_iff {ι : Type*} [LT ι] (A : Matrix ι ι ℝ) :
    IsCausalMasked A ↔ ∀ i k : ι, i < k → A i k = 0 := by
  exact Iff.rfl

/-- In a causally masked matrix on a partial order with bottom element `⊥`, all off-bottom
entries of the bottom row `A ⊥` vanish. -/
theorem IsCausalMasked.bot_apply_of_ne {ι : Type*} [PartialOrder ι] [OrderBot ι]
    {A : Matrix ι ι ℝ} (hmask : IsCausalMasked A) {k : ι} (hk : k ≠ ⊥) :
    A ⊥ k = 0 :=
  hmask ⊥ k (bot_lt_iff_ne_bot.mpr hk)

/-- In a causally masked row-stochastic matrix on a finite partial order with bottom element `⊥`,
the bottom diagonal entry equals `1`: `A ⊥ ⊥ = 1`. -/
theorem IsCausalMasked.bot_apply_bot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [PartialOrder ι] [OrderBot ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) :
    A ⊥ ⊥ = 1 := by
  have hsum := sum_row_of_mem_rowStochastic hA (⊥ : ι)
  rw [Finset.sum_eq_single (⊥ : ι)
    (fun k _ hk ↦ hmask.bot_apply_of_ne hk)
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
  exact hsum

/-- In a causally masked row-stochastic matrix on a finite partial order with bottom element `⊥`,
the bottom row `A ⊥` is the standard basis vector concentrated at `⊥`. -/
theorem IsCausalMasked.bot_row_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    [PartialOrder ι] [OrderBot ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) (k : ι) :
    A ⊥ k = if k = ⊥ then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact hmask.bot_apply_bot hA
  · exact hmask.bot_apply_of_ne hk

private lemma entry_le_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i k : ι) :
    A i k ≤ 1 := by
  rw [← sum_row_of_mem_rowStochastic hA i]
  exact Finset.single_le_sum (f := A i) (fun _ _ ↦ nonneg_of_mem_rowStochastic hA)
    (Finset.mem_univ k)

/-- The overlap `∑ k, min (A ⊥ k) (A j k)` between the bottom row `A ⊥` of a causally masked
row-stochastic matrix on a finite partial order with bottom element `⊥` and any row `j` equals
`A j ⊥`. -/
theorem IsCausalMasked.sum_min_bot_row_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [PartialOrder ι] [OrderBot ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) (j : ι) :
    ∑ k : ι, min (A ⊥ k) (A j k) = A j ⊥ := by
  rw [Finset.sum_eq_single (⊥ : ι)]
  · rw [hmask.bot_apply_bot hA, min_eq_right (entry_le_one_of_mem_rowStochastic hA j ⊥)]
  · intro k _ hk
    rw [hmask.bot_apply_of_ne hk, min_eq_left (nonneg_of_mem_rowStochastic hA)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For any causally masked row-stochastic matrix `A` on a finite partial order with bottom
element `⊥` and any index `j : ι`, `1 - A j ⊥ ≤ dobrushinCoeff A`. -/
theorem IsCausalMasked.one_sub_apply_bot_le_dobrushinCoeff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [PartialOrder ι] [OrderBot ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) (j : ι) :
    1 - A j ⊥ ≤ dobrushinCoeff A := by
  rw [dobrushinCoeff_eq_sup', ← hmask.sum_min_bot_row_eq hA j]
  exact Finset.le_sup' (f := fun xy : ι × ι ↦ 1 - ∑ z : ι, min (A xy.1 z) (A xy.2 z))
    (Finset.mem_univ (⊥, j))

/-- **Causal-mask Dobrushin lower bound**: for any causally masked row-stochastic matrix `A` on a
finite partial order with bottom element `⊥`, `1 - min_j A j ⊥ ≤ dobrushinCoeff A`. -/
theorem IsCausalMasked.dobrushinCoeff_ge_one_sub_inf' {ι : Type*} [Fintype ι]
    [DecidableEq ι] [PartialOrder ι] [OrderBot ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) :
    1 - Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ A j ⊥) ≤ dobrushinCoeff A := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : ι ↦ A j ⊥)
  rw [hj₀]
  exact hmask.one_sub_apply_bot_le_dobrushinCoeff hA j₀

/-- In a causally masked row-stochastic matrix on a finite linear order, row `i` overlaps any
row `j` only on positions `k ≤ i`. -/
theorem IsCausalMasked.sum_min_eq_sum_filter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) (i j : ι) :
    ∑ k : ι, min (A i k) (A j k) =
      ∑ k ∈ Finset.univ.filter (· ≤ i), min (A i k) (A j k) := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_filter, not_and, not_le] at hk
  rw [hmask i k (hk (Finset.mem_univ k)), min_eq_left (nonneg_of_mem_rowStochastic hA)]

/-- **General-row causal-mask overlap lower bound**: for any rows `i` and `j` of a causally
masked row-stochastic matrix on a nonempty finite linear order,
`1 - ∑_{k ≤ i} A j k ≤ dobrushinCoeff A`. -/
theorem IsCausalMasked.one_sub_sum_filter_le_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [LinearOrder ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (hmask : IsCausalMasked A) (i j : ι) :
    1 - ∑ k ∈ Finset.univ.filter (· ≤ i), A j k ≤ dobrushinCoeff A := by
  have hle : ∑ k ∈ Finset.univ.filter (· ≤ i), min (A i k) (A j k) ≤
      ∑ k ∈ Finset.univ.filter (· ≤ i), A j k :=
    Finset.sum_le_sum fun k _ ↦ min_le_right _ _
  rw [← hmask.sum_min_eq_sum_filter_le hA i j] at hle
  calc 1 - ∑ k ∈ Finset.univ.filter (· ≤ i), A j k
    _ ≤ 1 - ∑ k : ι, min (A i k) (A j k) := sub_le_sub_left hle 1
    _ = tvDist (A i) (A j) := (tvDist_row_eq_one_sub_sum_min hA i j).symm
    _ ≤ dobrushinCoeff A := tvDist_row_le_dobrushinCoeff hA i j

/-- **General-row causal-mask Dobrushin lower bound**: for any row `i` of a causally masked
row-stochastic matrix on a nonempty finite linear order,
`1 - min_j (∑_{k ≤ i} A j k) ≤ dobrushinCoeff A`. -/
theorem IsCausalMasked.dobrushinCoeff_ge_one_sub_inf'_sum_filter {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [LinearOrder ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hmask : IsCausalMasked A) (i : ι) :
    1 - Finset.univ.inf' Finset.univ_nonempty
        (fun j : ι ↦ ∑ k ∈ Finset.univ.filter (· ≤ i), A j k) ≤ dobrushinCoeff A := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : ι ↦ ∑ k ∈ Finset.univ.filter (· ≤ i), A j k)
  rw [hj₀]
  exact hmask.one_sub_sum_filter_le_dobrushinCoeff hA i j₀

/-- Non-degenerate witness for `IsCausalMasked`: there exists a strictly lower-triangular
non-identity row-stochastic matrix `A` on `Fin 3` satisfying `IsCausalMasked A` and
`dobrushinCoeff A = 3 / 4` (attaining `1 - min_j A j 0 = 3 / 4`). -/
theorem exists_isCausalMasked_fin3_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧
      IsCausalMasked A ∧
      A ≠ 1 ∧
      dobrushinCoeff A = 3 / 4 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 0)
    else if i = 1 then (if k = 0 then 1 / 2 else if k = 1 then 1 / 2 else 0)
    else (if k = 0 then 1 / 4 else if k = 1 then 1 / 4 else 1 / 2)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have hmask : IsCausalMasked A := by
    rw [isCausalMasked_iff]
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | contradiction | norm_num [A]
  have hne1 : A ≠ 1 := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [A, Matrix.one_apply] at h10
  have htv02 : tvDist (A 0) (A 2) = 3 / 4 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdob : dobrushinCoeff A = 3 / 4 := by
    refine le_antisymm ?_ (htv02 ▸ tvDist_row_le_dobrushinCoeff hA 0 2)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hA]
    intro i j
    rw [tvDist_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [A]
  exact ⟨A, hA, hmask, hne1, hdob⟩

end CausalMask

/-! ### 2. Classical Doeblin entrywise bound and averaging looseness -/

section DoeblinEntrywise

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The smallest entry `min_{i, k} A i k` of a matrix `A : Matrix ι ι ℝ` on a nonempty finite
index type `ι`. -/
def minEntry (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun ik : ι × ι ↦ A ik.1 ik.2)

/-- Definitional equation for `Papers.arxiv_2610_05558.minEntry`. -/
theorem minEntry_def (A : Matrix ι ι ℝ) :
    minEntry A = Finset.univ.inf' Finset.univ_nonempty (fun ik : ι × ι ↦ A ik.1 ik.2) := by
  rfl

/-- `minEntry A` bounds every matrix entry `A i k` from below. -/
theorem minEntry_le (A : Matrix ι ι ℝ) (i k : ι) : minEntry A ≤ A i k :=
  Finset.inf'_le (f := fun ik : ι × ι ↦ A ik.1 ik.2) (Finset.mem_univ (i, k))

/-- `c ≤ minEntry A` if and only if `c ≤ A i k` for all `i, k`. -/
theorem le_minEntry_iff {A : Matrix ι ι ℝ} {c : ℝ} :
    c ≤ minEntry A ↔ ∀ i k : ι, c ≤ A i k := by
  rw [minEntry_def, Finset.le_inf'_iff]
  exact ⟨fun h i k ↦ h (i, k) (Finset.mem_univ (i, k)), fun h ik _ ↦ h ik.1 ik.2⟩

/-- The minimum entry of a row-stochastic matrix is nonnegative. -/
theorem minEntry_nonneg_of_mem_rowStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : 0 ≤ minEntry A :=
  le_minEntry_iff.mpr fun _ _ ↦ nonneg_of_mem_rowStochastic hA

/-- The Doeblin entrywise quantity `1 - |ι| * minEntry A` for a matrix `A : Matrix ι ι ℝ` on a
nonempty finite index type `ι`, giving an upper bound on `dobrushinCoeff A` when `A` is
row-stochastic. -/
def doeblinEntryBound (A : Matrix ι ι ℝ) : ℝ :=
  1 - (Fintype.card ι : ℝ) * minEntry A

/-- Definitional equation for `Papers.arxiv_2610_05558.doeblinEntryBound`. -/
theorem doeblinEntryBound_def (A : Matrix ι ι ℝ) :
    doeblinEntryBound A = 1 - (Fintype.card ι : ℝ) * minEntry A := by
  rfl

/-- For any row-stochastic matrix `A : Matrix ι ι ℝ` on a nonempty finite index type `ι`,
`dobrushinCoeff A ≤ doeblinEntryBound A`. -/
theorem dobrushinCoeff_le_doeblinEntryBound [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A ≤ doeblinEntryBound A := by
  rw [dobrushinCoeff_eq_sup'_tvDist hA, doeblinEntryBound_def]
  refine Finset.sup'_le _ _ fun ij _ ↦ ?_
  rw [tvDist_row_eq_one_sub_sum_min hA ij.1 ij.2]
  have hsum : (Fintype.card ι : ℝ) * minEntry A ≤ ∑ k : ι, min (A ij.1 k) (A ij.2 k) := by
    calc (Fintype.card ι : ℝ) * minEntry A
      _ = ∑ _k : ι, minEntry A := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : ι, min (A ij.1 k) (A ij.2 k) :=
          Finset.sum_le_sum fun k _ ↦ le_min (minEntry_le A ij.1 k) (minEntry_le A ij.2 k)
  linarith

/-- **Classical Doeblin entrywise bound**: if every entry of a row-stochastic matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι` is at least `ε`, then
`dobrushinCoeff A ≤ 1 - |ι| * ε`. -/
theorem dobrushinCoeff_le_one_sub_card_mul_of_forall_le [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) {ε : ℝ} (hε : ∀ i k : ι, ε ≤ A i k) :
    dobrushinCoeff A ≤ 1 - (Fintype.card ι : ℝ) * ε := by
  refine (dobrushinCoeff_le_doeblinEntryBound hA).trans ?_
  rw [doeblinEntryBound_def]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (le_minEntry_iff.mpr hε) (Nat.cast_nonneg _)) 1

/-- **Super-extremality of `minEntry` under convex matrix averaging**: for any nonempty finite set
`s : Finset η`, nonnegative weights `w : η → ℝ` summing to `1` over `s`, and matrices
`A : η → Matrix ι ι ℝ`, the smallest entry of `∑ h ∈ s, w h • A h` is at least
`min_{h ∈ s} minEntry (A h)`. -/
theorem minEntry_sum_smul_ge {η : Type*} {s : Finset η} (hs : s.Nonempty)
    {w : η → ℝ} (hw : ∀ h ∈ s, 0 ≤ w h) (hsum : ∑ h ∈ s, w h = 1) (A : η → Matrix ι ι ℝ) :
    s.inf' hs (fun h ↦ minEntry (A h)) ≤ minEntry (∑ h ∈ s, w h • A h) := by
  rw [le_minEntry_iff]
  intro i k
  set m := s.inf' hs (fun h ↦ minEntry (A h))
  calc m = (∑ h ∈ s, w h) * m := by rw [hsum, one_mul]
    _ = ∑ h ∈ s, w h * m := Finset.sum_mul s w m
    _ ≤ ∑ h ∈ s, w h * A h i k := Finset.sum_le_sum fun h hh ↦
        mul_le_mul_of_nonneg_left
          ((Finset.inf'_le (f := fun h ↦ minEntry (A h)) hh).trans (minEntry_le (A h) i k))
          (hw h hh)
    _ = (∑ h ∈ s, w h • A h) i k := by simp [Matrix.sum_apply, Matrix.smul_apply]

/-- For any family of matrices `M : χ → Matrix ι ι ℝ` on a nonempty finite index type `χ`, the
minimum entry of `datasetAvg M` is at least the minimum of `minEntry (M x)` over `x : χ`. -/
theorem minEntry_datasetAvg_ge {χ : Type*} [Fintype χ] [Nonempty χ] (M : χ → Matrix ι ι ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun x : χ ↦ minEntry (M x)) ≤
      minEntry (datasetAvg M) := by
  rw [datasetAvg_def, Finset.smul_sum]
  refine minEntry_sum_smul_ge Finset.univ_nonempty
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ M
  simp

/-- For any family of matrices `A : η → Matrix ι ι ℝ` on a nonempty finite index type `η`, the
minimum entry of `headAvgAttention A` is at least the minimum of `minEntry (A h)` over
`h : η`. -/
theorem minEntry_headAvgAttention_ge {η : Type*} [Fintype η] [Nonempty η]
    (A : η → Matrix ι ι ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun h : η ↦ minEntry (A h)) ≤
      minEntry (headAvgAttention A) := by
  rw [headAvgAttention_def, ← datasetAvg_def]
  exact minEntry_datasetAvg_ge A

/-- **Two-stage head-and-dataset averaging minimum-entry bound**: for any family of matrices
`A : χ → η → Matrix ι ι ℝ` over nonempty finite index types `χ` and `η`, the minimum entry of
`datasetAvg (fun x : χ ↦ headAvgAttention (A x))` is at least the minimum of `minEntry (A x h)`
over all `x : χ` and `h : η`. -/
theorem minEntry_datasetAvg_headAvgAttention_ge {χ η : Type*}
    [Fintype χ] [Nonempty χ] [Fintype η] [Nonempty η] (A : χ → η → Matrix ι ι ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun x : χ ↦ Finset.univ.inf' Finset.univ_nonempty (fun h : η ↦ minEntry (A x h))) ≤
      minEntry (datasetAvg (fun x : χ ↦ headAvgAttention (A x))) := by
  refine le_trans ?_ (minEntry_datasetAvg_ge (fun x : χ ↦ headAvgAttention (A x)))
  refine Finset.le_inf' _ _ fun x _ ↦ ?_
  exact (Finset.inf'_le (f := fun y : χ ↦
    Finset.univ.inf' Finset.univ_nonempty (fun h : η ↦ minEntry (A y h)))
    (Finset.mem_univ x)).trans (minEntry_headAvgAttention_ge (A x))

/-- **Sub-extremality of the Doeblin entrywise bound under convex matrix averaging**: for any
nonempty finite set `s : Finset η`, nonnegative weights `w : η → ℝ` summing to `1` over `s`, and
matrices `A : η → Matrix ι ι ℝ`,
`doeblinEntryBound (∑ h ∈ s, w h • A h) ≤ sup_{h ∈ s} doeblinEntryBound (A h)`. -/
theorem doeblinEntryBound_sum_smul_le {η : Type*} {s : Finset η} (hs : s.Nonempty)
    {w : η → ℝ} (hw : ∀ h ∈ s, 0 ≤ w h) (hsum : ∑ h ∈ s, w h = 1) (A : η → Matrix ι ι ℝ) :
    doeblinEntryBound (∑ h ∈ s, w h • A h) ≤ s.sup' hs (fun h ↦ doeblinEntryBound (A h)) := by
  obtain ⟨h₀, hh₀, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun h ↦ minEntry (A h))
  have hle : minEntry (A h₀) ≤ minEntry (∑ h ∈ s, w h • A h) :=
    hmin ▸ minEntry_sum_smul_ge hs hw hsum A
  refine (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card ι))) 1).trans ?_
  exact Finset.le_sup' (f := fun h ↦ doeblinEntryBound (A h)) hh₀

/-- For any family of matrices `M : χ → Matrix ι ι ℝ` on a nonempty finite index type `χ`,
`doeblinEntryBound (datasetAvg M)` is at most the maximum of `doeblinEntryBound (M x)` over
`x : χ`. -/
theorem doeblinEntryBound_datasetAvg_le {χ : Type*} [Fintype χ] [Nonempty χ]
    (M : χ → Matrix ι ι ℝ) :
    doeblinEntryBound (datasetAvg M) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x : χ ↦ doeblinEntryBound (M x)) := by
  rw [datasetAvg_def, Finset.smul_sum]
  refine doeblinEntryBound_sum_smul_le Finset.univ_nonempty
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ M
  simp

/-- **Two-stage head-and-dataset averaging Doeblin bound monotonicity**: for any family of
matrices `A : χ → η → Matrix ι ι ℝ` over nonempty finite index types `χ` and `η`,
`doeblinEntryBound (datasetAvg (fun x : χ ↦ headAvgAttention (A x)))` is at most the maximum
of `doeblinEntryBound (A x h)` over all `x : χ` and `h : η`. -/
theorem doeblinEntryBound_datasetAvg_headAvgAttention_le {χ η : Type*}
    [Fintype χ] [Nonempty χ] [Fintype η] [Nonempty η] (A : χ → η → Matrix ι ι ℝ) :
    doeblinEntryBound (datasetAvg (fun x : χ ↦ headAvgAttention (A x))) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : χ ↦
          Finset.univ.sup' Finset.univ_nonempty (fun h : η ↦ doeblinEntryBound (A x h))) := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : χ ↦ Finset.univ.inf' Finset.univ_nonempty (fun h : η ↦ minEntry (A x h)))
  obtain ⟨h₀, _, hh₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun h : η ↦ minEntry (A x₀ h))
  have hmin : minEntry (A x₀ h₀) ≤
      minEntry (datasetAvg (fun x : χ ↦ headAvgAttention (A x))) := by
    rw [← hh₀, ← hx₀]
    exact minEntry_datasetAvg_headAvgAttention_ge A
  rw [doeblinEntryBound_def]
  refine (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (Fintype.card ι))) 1).trans ?_
  rw [← doeblinEntryBound_def (A x₀ h₀)]
  refine (Finset.le_sup' (f := fun h : η ↦ doeblinEntryBound (A x₀ h))
    (Finset.mem_univ h₀)).trans ?_
  exact Finset.le_sup'
    (f := fun x : χ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun h : η ↦ doeblinEntryBound (A x h)))
    (Finset.mem_univ x₀)

/-- Averaging can fill in zero entries strictly: there exists a `Fin 2`-indexed family `M` of
`2 × 2` row-stochastic matrices whose individual minimum entries are all `0`, while
`0 < minEntry (datasetAvg M)`. -/
theorem exists_minEntry_datasetAvg_gt :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ x, M x ∈ rowStochastic ℝ (Fin 2)) ∧
      (∀ x, minEntry (M x) = 0) ∧
      0 < minEntry (datasetAvg M) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    if x = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else swapMatrixFinTwo
  have hM : ∀ x, M x ∈ rowStochastic ℝ (Fin 2) := fun x ↦ by
    fin_cases x
    · exact Submonoid.one_mem _
    · rw [mem_rowStochastic_iff_sum]
      refine ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [M, swapMatrixFinTwo_apply],
        fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [M, swapMatrixFinTwo_apply]⟩
  have hmin : ∀ x, minEntry (M x) = 0 := fun x ↦ by
    refine le_antisymm ?_ (minEntry_nonneg_of_mem_rowStochastic (hM x))
    fin_cases x
    · exact (minEntry_le (M 0) 0 1).trans_eq (by simp [M])
    · exact (minEntry_le (M 1) 0 0).trans_eq (by simp [M, swapMatrixFinTwo_apply])
  have havg : minEntry (datasetAvg M) = 1 / 2 := by
    refine le_antisymm ?_ (le_minEntry_iff.mpr fun i k ↦ ?_)
    · refine (minEntry_le (datasetAvg M) 0 0).trans_eq ?_
      rw [datasetAvg_apply, Fin.sum_univ_two]; norm_num [M, swapMatrixFinTwo_apply]
    · rw [datasetAvg_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;> norm_num [M, swapMatrixFinTwo_apply]
  exact ⟨M, hM, hmin, by rw [havg]; norm_num⟩

/-- Concrete witness on `Fin 3` demonstrating strict looseness of the Doeblin entrywise bound on a
strictly positive row-stochastic matrix (`0 < minEntry A` and
`dobrushinCoeff A < doeblinEntryBound A`). -/
theorem exists_dobrushinCoeff_lt_doeblinEntryBound :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧ 0 < minEntry A ∧
        dobrushinCoeff A < doeblinEntryBound A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun _ k ↦ if k = 0 then (3 / 5 : ℝ) else (1 / 5 : ℝ)
  have hA : A ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
       fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have hmin : minEntry A = 1 / 5 := by
    refine le_antisymm ?_ (le_minEntry_iff.mpr fun i k ↦ by
      fin_cases i <;> fin_cases k <;> norm_num [A])
    simpa [A] using minEntry_le A 0 1
  have hdob : dobrushinCoeff A = 0 := by
    refine le_antisymm ?_ (dobrushinCoeff_nonneg hA)
    rw [dobrushinCoeff_eq_sup']
    refine Finset.sup'_le _ _ fun ij _ ↦ ?_
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_three] <;> norm_num [A]
  refine ⟨A, hA, by rw [hmin]; norm_num, ?_⟩
  rw [hdob, doeblinEntryBound_def, hmin, Fintype.card_fin]
  norm_num

end DoeblinEntrywise

/-! ### 3. Tokenwise decomposition, leave-one-out coefficient, and at-most-two positive carriers -/

section TokenCarriers

/-- Tokenwise maximum row total-variation distance
`c_i(A) = max_j (1 / 2) ‖A_{i·} - A_{j·}‖₁ = max_j tvDist (A i) (A j)` for a matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι`. -/
noncomputable def tokenDobrushinMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ tvDist (A i) (A j))

/-- Definitional equation for `Papers.arxiv_2610_05558.tokenDobrushinMax`. -/
theorem tokenDobrushinMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    tokenDobrushinMax A = fun i : ι ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ tvDist (A i) (A j)) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.tokenDobrushinMax`. -/
@[simp, grind =]
theorem tokenDobrushinMax_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    tokenDobrushinMax A i =
      Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ tvDist (A i) (A j)) := by
  rfl

/-- `tvDist (A i) (A j)` is bounded above by `tokenDobrushinMax A i`. -/
theorem tvDist_le_tokenDobrushinMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    tvDist (A i) (A j) ≤ tokenDobrushinMax A i :=
  Finset.le_sup' (f := fun k : ι ↦ tvDist (A i) (A k)) (Finset.mem_univ j)

/-- `tokenDobrushinMax A i` is nonnegative. -/
theorem tokenDobrushinMax_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    0 ≤ tokenDobrushinMax A i :=
  (tvDist_nonneg (A i) (A i)).trans (tvDist_le_tokenDobrushinMax A i i)

/-- **Tokenwise decomposition of the Dobrushin coefficient**: for any row-stochastic matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι`,
`dobrushinCoeff A = max_i tokenDobrushinMax A i`. -/
theorem dobrushinCoeff_eq_sup'_tokenDobrushinMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A = Finset.univ.sup' Finset.univ_nonempty (tokenDobrushinMax A) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦
    Finset.sup'_le _ _ fun j _ ↦ tvDist_row_le_dobrushinCoeff hA i j)
  rw [dobrushinCoeff_eq_sup'_tvDist hA]
  refine Finset.sup'_le _ _ fun ij _ ↦
    (tvDist_le_tokenDobrushinMax A ij.1 ij.2).trans
      (Finset.le_sup' (f := tokenDobrushinMax A) (Finset.mem_univ ij.1))

/-- The leave-one-out Dobrushin coefficient `κ_{-i}(A)` of a matrix `A : Matrix ι ι ℝ` on a
finite index type `ι`, defined as the supremum of `0` and `tvDist (A j) (A k)` over pairs
`(j, k)` with `j ≠ i` and `k ≠ i` (rows unchanged). -/
noncomputable def leaveOneOutDobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (insert (0 : ℝ) (((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).image
    (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)))).sup'
    (Finset.insert_nonempty _ _) id

/-- Definitional equation for `Papers.arxiv_2610_05558.leaveOneOutDobrushinCoeff`. -/
theorem leaveOneOutDobrushinCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    leaveOneOutDobrushinCoeff A i =
      (insert (0 : ℝ) (((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).image
        (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)))).sup'
        (Finset.insert_nonempty _ _) id := by
  rfl

/-- `leaveOneOutDobrushinCoeff A i` is always nonnegative. -/
theorem leaveOneOutDobrushinCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    0 ≤ leaveOneOutDobrushinCoeff A i :=
  Finset.le_sup' (f := id) (Finset.mem_insert_self (0 : ℝ) _)

/-- For any tokens `j ≠ i` and `k ≠ i`,
`tvDist (A j) (A k) ≤ leaveOneOutDobrushinCoeff A i`. -/
theorem tvDist_le_leaveOneOutDobrushinCoeff_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {i j k : ι} (hj : j ≠ i) (hk : k ≠ i) :
    tvDist (A j) (A k) ≤ leaveOneOutDobrushinCoeff A i := by
  rw [leaveOneOutDobrushinCoeff_def]
  refine Finset.le_sup' (f := id) (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_product.mpr
    ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩,
     Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩, rfl⟩

/-- For `0 ≤ c`, `leaveOneOutDobrushinCoeff A i ≤ c` iff `tvDist (A j) (A k) ≤ c` for all
`j ≠ i` and `k ≠ i`. -/
theorem leaveOneOutDobrushinCoeff_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {i : ι} {c : ℝ} (hc : 0 ≤ c) :
    leaveOneOutDobrushinCoeff A i ≤ c ↔
      ∀ j ≠ i, ∀ k ≠ i, tvDist (A j) (A k) ≤ c := by
  refine ⟨fun h j hj k hk ↦ (tvDist_le_leaveOneOutDobrushinCoeff_of_ne A hj hk).trans h,
    fun h ↦ Finset.sup'_le _ _ fun x hx ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hc
  · obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at hjk
    exact h j hjk.1.1 k hjk.2.1

/-- On a finite index type `ι` with at least two elements (`[Nontrivial ι]`),
`leaveOneOutDobrushinCoeff A i` is the exact supremum of `tvDist (A j) (A k)` over
`(univ.erase i) ×ˢ (univ.erase i)`. -/
theorem leaveOneOutDobrushinCoeff_eq_sup'_of_nontrivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (A : Matrix ι ι ℝ) (i : ι) :
    leaveOneOutDobrushinCoeff A i =
      ((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).sup'
        (by obtain ⟨j, hj⟩ := exists_ne i; exact ⟨(j, j), by simp [hj]⟩)
        (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)) := by
  have hne : ((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i; exact ⟨(j, j), by simp [hj]⟩
  have ⟨jk₀, hjk₀⟩ := hne
  have hsup_nonneg :
      0 ≤ ((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).sup' hne
        (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)) :=
    (tvDist_nonneg (A jk₀.1) (A jk₀.2)).trans
      (Finset.le_sup' (f := fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)) hjk₀)
  refine le_antisymm
    ((leaveOneOutDobrushinCoeff_le_iff hsup_nonneg).mpr fun j hj k hk ↦
      Finset.le_sup' (f := fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2)) (b := (j, k))
        (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩,
           Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩))
    (Finset.sup'_le _ _ fun jk hjk ↦ ?_)
  rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at hjk
  exact tvDist_le_leaveOneOutDobrushinCoeff_of_ne A hjk.1.1 hjk.2.1

/-- On `[Nontrivial ι]`, some pair `(j, k)` avoiding `i` attains
`leaveOneOutDobrushinCoeff A i`. -/
theorem exists_ne_tvDist_eq_leaveOneOutDobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∃ j ≠ i, ∃ k ≠ i, tvDist (A j) (A k) = leaveOneOutDobrushinCoeff A i := by
  have hne : ((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i; exact ⟨(j, j), by simp [hj]⟩
  obtain ⟨⟨j, k⟩, hjk, heq⟩ := Finset.exists_mem_eq_sup' hne
    (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2))
  rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at hjk
  exact ⟨j, hjk.1.1, k, hjk.2.1,
    heq.symm.trans (leaveOneOutDobrushinCoeff_eq_sup'_of_nontrivial A i).symm⟩

/-- Leave-one-out monotonicity: for any row-stochastic matrix `A : Matrix ι ι ℝ` on a nonempty
finite index type `ι` and any `i : ι`, `leaveOneOutDobrushinCoeff A i ≤ dobrushinCoeff A`. -/
theorem leaveOneOutDobrushinCoeff_le_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i : ι) :
    leaveOneOutDobrushinCoeff A i ≤ dobrushinCoeff A :=
  (leaveOneOutDobrushinCoeff_le_iff (dobrushinCoeff_nonneg hA)).mpr fun j _ k _ ↦
    tvDist_row_le_dobrushinCoeff hA j k

/-- The leave-one-out Dobrushin carrier drop
`Δ_i(A) = κ(A) - κ_{-i}(A) = dobrushinCoeff A - leaveOneOutDobrushinCoeff A i` for a matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι`. -/
noncomputable def dobrushinCarrierDrop {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  dobrushinCoeff A - leaveOneOutDobrushinCoeff A i

/-- Definitional equation for `Papers.arxiv_2610_05558.dobrushinCarrierDrop`. -/
theorem dobrushinCarrierDrop_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    dobrushinCarrierDrop A = fun i : ι ↦ dobrushinCoeff A - leaveOneOutDobrushinCoeff A i := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.dobrushinCarrierDrop`. -/
@[simp, grind =]
theorem dobrushinCarrierDrop_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (i : ι) :
    dobrushinCarrierDrop A i = dobrushinCoeff A - leaveOneOutDobrushinCoeff A i := by
  rfl

/-- The carrier drop `dobrushinCarrierDrop A i` is nonnegative for row-stochastic `A`. -/
theorem dobrushinCarrierDrop_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i : ι) :
    0 ≤ dobrushinCarrierDrop A i :=
  sub_nonneg.mpr (leaveOneOutDobrushinCoeff_le_dobrushinCoeff hA i)

/-- For any matrix `A : Matrix ι ι ℝ` on a nonempty finite index type `ι` and any `i : ι`,
`dobrushinCarrierDrop A i ≤ dobrushinCoeff A`. -/
theorem dobrushinCarrierDrop_le_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (i : ι) :
    dobrushinCarrierDrop A i ≤ dobrushinCoeff A :=
  sub_le_self _ (leaveOneOutDobrushinCoeff_nonneg A i)

/-- **Characterization of positive carrier drop**: for a row-stochastic matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι`, `0 < dobrushinCarrierDrop A i` if and
only if `0 < dobrushinCoeff A` and token `i` belongs to every `dobrushinCoeff A`-attaining
pair. -/
theorem dobrushinCarrierDrop_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i : ι) :
    0 < dobrushinCarrierDrop A i ↔
      0 < dobrushinCoeff A ∧
        ∀ j k : ι, tvDist (A j) (A k) = dobrushinCoeff A → i = j ∨ i = k := by
  rw [dobrushinCarrierDrop_apply, sub_pos]
  constructor
  · intro hlt
    refine ⟨(leaveOneOutDobrushinCoeff_nonneg A i).trans_lt hlt, fun j k hjk ↦ ?_⟩
    by_contra hne
    push Not at hne
    have hle := tvDist_le_leaveOneOutDobrushinCoeff_of_ne A hne.1.symm hne.2.symm
    linarith
  · rintro ⟨hpos, hall⟩
    let S := ((Finset.univ.erase i) ×ˢ (Finset.univ.erase i)).image
      (fun jk : ι × ι ↦ tvDist (A jk.1) (A jk.2))
    obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (0 : ℝ) S) id
    change leaveOneOutDobrushinCoeff A i = x at hsup
    rw [hsup]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpos
    · obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_product, Finset.mem_erase, Finset.mem_erase] at hjk
      refine lt_of_le_of_ne (tvDist_row_le_dobrushinCoeff hA j k) fun heq ↦ ?_
      rcases hall j k heq with rfl | rfl
      · exact hjk.1.1 rfl
      · exact hjk.2.1 rfl

/-- **At-most-two positive Dobrushin carriers theorem**: for any row-stochastic matrix
`A : Matrix ι ι ℝ` on a nonempty finite index type `ι`, at most two tokens have a strictly
positive leave-one-out carrier drop. -/
theorem card_filter_dobrushinCarrierDrop_pos_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    (Finset.univ.filter (fun i : ι ↦ 0 < dobrushinCarrierDrop A i)).card ≤ 2 := by
  obtain ⟨j₀, k₀, hjk₀⟩ := exists_attainsDobrushin hA
  rw [attainsDobrushin_iff] at hjk₀
  have hsub : Finset.univ.filter (fun i : ι ↦ 0 < dobrushinCarrierDrop A i) ⊆ {j₀, k₀} := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases ((dobrushinCarrierDrop_pos_iff hA i).mp hi.2).2 j₀ k₀ hjk₀ with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Distinction between leave-one-out `κ_{-i}(A)` and deleted-and-renormalised
`contentSubchain`**: there exists `A ∈ rowStochastic ℝ (Fin 3)` and token `i : Fin 3` such that
every remaining token assigns positive mass to `univ.erase i`, yet
`leaveOneOutDobrushinCoeff A i ≠ dobrushinCoeff (contentSubchain A (Finset.univ.erase i))`. -/
theorem exists_leaveOneOutDobrushinCoeff_ne_dobrushinCoeff_contentSubchain :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (hC : Nonempty ↥(Finset.univ.erase i)),
      A ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ j : (Finset.univ.erase i : Finset (Fin 3)),
        0 < ∑ m : (Finset.univ.erase i : Finset (Fin 3)), A j.1 m.1) ∧
      leaveOneOutDobrushinCoeff A i ≠
        @dobrushinCoeff ↥(Finset.univ.erase i) _ hC
          (contentSubchain A (Finset.univ.erase i)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 2 then 1 / 2 else 1 / 4)
    else if i = 1 then (if k = 2 then 0 else 1 / 2)
    else (if k = 2 then 1 else 0)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  let C : Finset (Fin 3) := Finset.univ.erase (2 : Fin 3)
  have h0C : (0 : Fin 3) ∈ C := by simp [C]
  have h1C : (1 : Fin 3) ∈ C := by simp [C]
  have sum_C (f : C → ℝ) :
      ∑ m : C, f m = f ⟨0, h0C⟩ + f ⟨1, h1C⟩ := by
    have huniv : (Finset.univ : Finset C) = {⟨0, h0C⟩, ⟨1, h1C⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.mk.injEq]
      have hx2 : x ≠ 2 := (Finset.mem_erase.mp hx).1
      fin_cases x <;> simp_all
    rw [huniv, Finset.sum_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
  have eq_C (x : C) : x = ⟨0, h0C⟩ ∨ x = ⟨1, h1C⟩ := by
    rcases x with ⟨v, hv⟩
    have hv2 : v ≠ 2 := (Finset.mem_erase.mp hv).1
    fin_cases v <;> simp_all
  have hCpos : ∀ j : C, 0 < ∑ m : C, A j.1 m.1 := fun j ↦ by
    rw [sum_C]; rcases eq_C j with rfl | rfl <;> norm_num [A]
  have htv01 : tvDist (A 0) (A 1) = 1 / 2 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hloo : leaveOneOutDobrushinCoeff A 2 = 1 / 2 := by
    refine le_antisymm ?_ (htv01 ▸ tvDist_le_leaveOneOutDobrushinCoeff_of_ne A
      (by decide) (by decide))
    refine (leaveOneOutDobrushinCoeff_le_iff (by norm_num)).mpr fun j hj k hk ↦ ?_
    rw [tvDist_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> first | contradiction | norm_num [A]
  let S := contentSubchain A C
  have hS : S ∈ rowStochastic ℝ C :=
    contentSubchain_mem_rowStochastic (fun _ _ ↦ nonneg_of_mem_rowStochastic hA) hCpos
  have hS_rows : ∀ j k : C, S j = S k := fun j k ↦ by
    ext m
    dsimp [S]
    rw [contentSubchain_apply, contentSubchain_apply, sum_C, sum_C]
    rcases eq_C j with rfl | rfl <;> rcases eq_C k with rfl | rfl <;>
      rcases eq_C m with rfl | rfl <;> norm_num [A]
  have hCne : Nonempty C := ⟨⟨0, h0C⟩⟩
  have hdobS : @dobrushinCoeff C _ hCne S = 0 :=
    (@dobrushinCoeff_eq_zero_iff_rows_eq C _ _ hCne S hS).mpr hS_rows
  refine ⟨A, 2, hCne, hA, hCpos, ?_⟩
  rw [hloo, hdobS]
  norm_num

/-- Concrete `Fin 3` row-stochastic witness where `0` tokens have positive carrier drop. -/
theorem exists_fin3_carrierDrop_card_zero :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧
        (Finset.univ.filter (fun i : Fin 3 ↦ 0 < dobrushinCarrierDrop A i)).card = 0 := by
  refine ⟨1, Submonoid.one_mem _, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun i _ ↦ not_lt.mpr ?_)⟩
  rw [dobrushinCarrierDrop_apply, sub_nonpos]
  refine (dobrushinCoeff_le_one (Submonoid.one_mem _)).trans ?_
  fin_cases i
  · exact (show (1 : ℝ) ≤ tvDist ((1 : Matrix (Fin 3) (Fin 3) ℝ) 1)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) 2) by
      rw [tvDist_apply, Fin.sum_univ_three]; norm_num [Matrix.one_apply]).trans
      (tvDist_le_leaveOneOutDobrushinCoeff_of_ne 1 (by decide) (by decide))
  · exact (show (1 : ℝ) ≤ tvDist ((1 : Matrix (Fin 3) (Fin 3) ℝ) 0)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) 2) by
      rw [tvDist_apply, Fin.sum_univ_three]; norm_num [Matrix.one_apply]).trans
      (tvDist_le_leaveOneOutDobrushinCoeff_of_ne 1 (by decide) (by decide))
  · exact (show (1 : ℝ) ≤ tvDist ((1 : Matrix (Fin 3) (Fin 3) ℝ) 0)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) 1) by
      rw [tvDist_apply, Fin.sum_univ_three]; norm_num [Matrix.one_apply]).trans
      (tvDist_le_leaveOneOutDobrushinCoeff_of_ne 1 (by decide) (by decide))

/-- Concrete `Fin 3` row-stochastic witness where exactly `1` token has positive carrier
drop. -/
theorem exists_fin3_carrierDrop_card_one :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧
        (Finset.univ.filter (fun i : Fin 3 ↦ 0 < dobrushinCarrierDrop A i)).card = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i k ↦
      if i = 0 then (if k = 0 then 1 else 0)
      else if i = 1 then (if k = 1 then 1 else 0)
      else (if k = 0 then 0 else 1 / 2)
  have hA : A ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
       fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have htv01 : tvDist (A 0) (A 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have htv02 : tvDist (A 0) (A 2) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdob : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htv01 ▸ tvDist_row_le_dobrushinCoeff hA 0 1)
  have h0 : 0 < dobrushinCarrierDrop A 0 := by
    rw [dobrushinCarrierDrop_apply, hdob, sub_pos]
    refine lt_of_le_of_lt
      ((leaveOneOutDobrushinCoeff_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun j hj k hk ↦ ?_)
      (by norm_num)
    fin_cases j <;> fin_cases k <;>
      first | contradiction | (rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A])
  have h1 : ¬ (0 < dobrushinCarrierDrop A 1) := by
    rw [dobrushinCarrierDrop_pos_iff hA]; rintro ⟨_, hall⟩
    have := hall 0 2 (htv02.trans hdob.symm); revert this; decide
  have h2 : ¬ (0 < dobrushinCarrierDrop A 2) := by
    rw [dobrushinCarrierDrop_pos_iff hA]; rintro ⟨_, hall⟩
    have := hall 0 1 (htv01.trans hdob.symm); revert this; decide
  refine ⟨A, hA, ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < dobrushinCarrierDrop A i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true h0 rfl
    · exact iff_of_false h1 (by decide)
    · exact iff_of_false h2 (by decide)
  rw [hfilt, Finset.card_singleton]

/-- Concrete `Fin 3` row-stochastic witness where exactly `2` tokens have positive carrier
drop. -/
theorem exists_fin3_carrierDrop_card_two :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧
        (Finset.univ.filter (fun i : Fin 3 ↦ 0 < dobrushinCarrierDrop A i)).card = 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i k ↦
      if i = 0 then (if k = 0 then 1 else 0)
      else if i = 1 then (if k = 1 then 1 else 0)
      else (if k = 2 then 0 else 1 / 2)
  have hA : A ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
       fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have htv01 : tvDist (A 0) (A 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdob : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htv01 ▸ tvDist_row_le_dobrushinCoeff hA 0 1)
  have h0 : 0 < dobrushinCarrierDrop A 0 := by
    rw [dobrushinCarrierDrop_apply, hdob, sub_pos]
    refine lt_of_le_of_lt
      ((leaveOneOutDobrushinCoeff_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun j hj k hk ↦ ?_)
      (by norm_num)
    fin_cases j <;> fin_cases k <;>
      first | contradiction | (rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A])
  have h1 : 0 < dobrushinCarrierDrop A 1 := by
    rw [dobrushinCarrierDrop_apply, hdob, sub_pos]
    refine lt_of_le_of_lt
      ((leaveOneOutDobrushinCoeff_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun j hj k hk ↦ ?_)
      (by norm_num)
    fin_cases j <;> fin_cases k <;>
      first | contradiction | (rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A])
  have h2 : ¬ (0 < dobrushinCarrierDrop A 2) := by
    rw [dobrushinCarrierDrop_pos_iff hA]; rintro ⟨_, hall⟩
    have := hall 0 1 (htv01.trans hdob.symm); revert this; decide
  refine ⟨A, hA, ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < dobrushinCarrierDrop A i) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true h0 (Or.inl rfl)
    · exact iff_of_true h1 (Or.inr rfl)
    · exact iff_of_false h2 (by decide)
  rw [hfilt]; decide

end TokenCarriers

end Papers.arxiv_2610_05558

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, R. N. Mohapatra,
   Jen-Chih Yao, "The structure of optimal dual frames for probabilistic erasures under
   Hilbert--Schmidt norm", arXiv:2606.14002, https://arxiv.org/abs/2606.14002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankhadeep Mondal, R. N. Mohapatra, and Jen-Chih Yao, "The structure of optimal dual frames for
probabilistic erasures under Hilbert--Schmidt norm", arXiv:2606.14002 (v1),
https://arxiv.org/abs/2606.14002. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_14002/README.md.
-/

public import Papers.arxiv_2606_14002.OptimalDual

/-!
# Multiple-Erasure Bounds, Equiangular Tight Frames, and Counterexamples

Subset-sum averaging over fixed-cardinality subsets, sharp lower bounds and off-diagonal constant
formulas for multiple probabilistic erasures, equiangular tight frame consequences, and explicit
counterexamples documenting statement discrepancies in `\label{thm3point5}` and its corollary in
Section 3 (lines 554--653) of Mondal--Mohapatra--Yao (`arXiv:2606.14002v1`).

## Main declarations

* Subset-sum averaging: `Papers.arxiv_2606_14002.sum_powersetCard_sum`,
  `Papers.arxiv_2606_14002.sum_univ_powersetCard_sum`,
  `Papers.arxiv_2606_14002.le_sup'_sum_powersetCard`.
* Multiple-erasure bounds & equality:
  `Papers.arxiv_2606_14002.finrank_sub_sum_inv_sq_nonneg_of_norm_mul_eq_inv`,
  `Papers.arxiv_2606_14002.optDualSet_one_eq_singleton_of_norm_mul_eq_inv`,
  `Papers.arxiv_2606_14002.optDualSet_eq_singleton_of_norm_mul_eq_inv`,
  `Papers.arxiv_2606_14002.optProbErasureError_one_eq_one_of_exists_dual`,
  `Papers.arxiv_2606_14002.le_probErasureError_of_norm_mul_eq_inv`,
  `Papers.arxiv_2606_14002.le_optProbErasureError_of_exists_dual`,
  `Papers.arxiv_2606_14002.sqrt_choose_le_optProbErasureError_of_exists_dual`,
  `Papers.arxiv_2606_14002.probErasureError_eq_of_offDiag_const`,
  `Papers.arxiv_2606_14002.optProbErasureError_eq_of_offDiag_const`.
* Uniform equiangular tight frames:
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_isTight_weightSeq`,
  `Papers.arxiv_2606_14002.probErasureError_canonDual_of_isTight_equiangular`,
  `Papers.arxiv_2606_14002.optProbErasureError_of_isTight_equiangular`.
* Counterexamples to literal multiple-erasure statements:
  `Papers.arxiv_2606_14002.counterexampleThmThreeFiveFrame`,
  `Papers.arxiv_2606_14002.counterexampleThmThreeFiveProbs`,
  `Papers.arxiv_2606_14002.counterexampleThmThreeFiveWeights`,
  `Papers.arxiv_2606_14002.counterexampleThmThreeFiveAltDual`,
  `Papers.arxiv_2606_14002.isFrame_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.isProbErasureDist_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.isWeightSeq_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.canonDual_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.norm_mul_canonDual_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.sub_sum_inv_sq_pos_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.isDualFrame_counterexampleThmThreeFiveAltDual`,
  `Papers.arxiv_2606_14002.probErasureError_three_counterexampleThmThreeFiveAltDual`,
  `Papers.arxiv_2606_14002.globalInfProbErasureError_three_lt_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.tetrahedronFrame`, `Papers.arxiv_2606_14002.tetrahedronProbs`,
  `Papers.arxiv_2606_14002.tetrahedronWeights`,
  `Papers.arxiv_2606_14002.isTight_tetrahedronFrame`,
  `Papers.arxiv_2606_14002.isProbErasureDist_tetrahedronProbs`,
  `Papers.arxiv_2606_14002.isWeightSeq_tetrahedronWeights`,
  `Papers.arxiv_2606_14002.norm_mul_canonDual_tetrahedronFrame`,
  `Papers.arxiv_2606_14002.offDiag_const_tetrahedronFrame`,
  `Papers.arxiv_2606_14002.sub_sum_inv_sq_pos_tetrahedronWeights`,
  `Papers.arxiv_2606_14002.probErasureError_two_canonDual_tetrahedronFrame`,
  `Papers.arxiv_2606_14002.probErasureError_two_canonDual_tetrahedronFrame_ne`.

## Source correspondence

Corresponds to Section 3 (lines 554--653) of `arXiv:2606.14002v1`:
* `\label{lemma3point6}` (lines 556--567): `Papers.arxiv_2606_14002.sum_powersetCard_sum`,
  `Papers.arxiv_2606_14002.sum_univ_powersetCard_sum`,
  `Papers.arxiv_2606_14002.le_sup'_sum_powersetCard`.
* `\label{thm3point5}` (lines 572--632):
  `Papers.arxiv_2606_14002.optProbErasureError_one_eq_one_of_exists_dual`,
  `Papers.arxiv_2606_14002.le_probErasureError_of_norm_mul_eq_inv`,
  `Papers.arxiv_2606_14002.le_optProbErasureError_of_exists_dual`,
  `Papers.arxiv_2606_14002.sqrt_choose_le_optProbErasureError_of_exists_dual`,
  `Papers.arxiv_2606_14002.probErasureError_eq_of_offDiag_const`,
  `Papers.arxiv_2606_14002.globalInfProbErasureError_three_lt_counterexampleThmThreeFive`,
  `Papers.arxiv_2606_14002.probErasureError_two_canonDual_tetrahedronFrame_ne`.
* Unlabelled corollary (lines 639--653):
  `Papers.arxiv_2606_14002.isProbOptDual_canonDual_of_isTight_weightSeq`,
  `Papers.arxiv_2606_14002.probErasureError_canonDual_of_isTight_equiangular`,
  `Papers.arxiv_2606_14002.optProbErasureError_of_isTight_equiangular`.

## Formalization Notes

Two statement discrepancies in Section 3 (lines 572--650) of `arXiv:2606.14002v1` are
documented with counterexamples and sharp repaired theorems:
1. In `\label{thm3point5}` (lines 572--576), if `\mathcal{F}_q^{(m)}(F)` is read via Section 2's
   global infimum over all dual frames (line 210,
   `Papers.arxiv_2606_14002.globalInfProbErasureError`), the lower bound fails for
   `Papers.arxiv_2606_14002.counterexampleThmThreeFiveFrame` on `ℝ²` at `m = 3`
   (`Papers.arxiv_2606_14002.globalInfProbErasureError_three_lt_counterexampleThmThreeFive`).
   Under the hierarchical `m`-optimal error `Papers.arxiv_2606_14002.optProbErasureError`, the
   sharp bound with factor `2 * Nat.choose m 2` (and hence also the stated `Nat.choose m 2` bound)
   holds unconditionally (`Papers.arxiv_2606_14002.le_optProbErasureError_of_exists_dual`,
   `Papers.arxiv_2606_14002.sqrt_choose_le_optProbErasureError_of_exists_dual`).
2. In `\label{thm3point5}` (lines 579--581) and the corollary proof (line 650), the closed-form
   equality omits a factor of `2` multiplying `Nat.choose m 2` when summing over all `m * (m - 1)`
   ordered off-diagonal pairs in an `m`-element erasure set, as shown on `ℝ³` by the regular
   tetrahedron tight frame
   (`Papers.arxiv_2606_14002.probErasureError_two_canonDual_tetrahedronFrame_ne`). Including
   `2 * Nat.choose m 2` yields exact equality
   (`Papers.arxiv_2606_14002.probErasureError_eq_of_offDiag_const`).
-/

@[expose] public section

namespace Papers.arxiv_2606_14002

noncomputable section

open FiniteFrame Module
open scoped InnerProductSpace InnerProduct

/-! ### Subset-Sum Averaging over Fixed-Cardinality Subsets -/

section SubsetSumAveraging
private theorem sum_filter_mem_powersetCard {α : Type*} [DecidableEq α] (s : Finset α) {i : α}
    (hi : i ∈ s) {l : ℕ} (hl : 1 ≤ l) (g : Finset α → ℝ) :
    ∑ t ∈ (s.powersetCard l).filter (i ∈ ·), g (t.erase i) =
      ∑ u ∈ (s.erase i).powersetCard (l - 1), g u := by
  refine Finset.sum_nbij' (fun t ↦ t.erase i) (fun u ↦ insert i u) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase i ht.1.1, by rw [Finset.card_erase_of_mem ht.2, ht.1.2]⟩
  · intro u hu; rw [Finset.mem_powersetCard] at hu
    have hiu : i ∉ u := fun h ↦ (Finset.notMem_erase i s) (hu.1 h)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hu.1.trans (Finset.erase_subset i s)⟩, ?_⟩,
      Finset.mem_insert_self i u⟩
    rw [Finset.card_insert_of_notMem hiu, hu.2]; omega
  · exact fun t ht ↦ Finset.insert_erase (Finset.mem_filter.mp ht).2
  · exact fun u hu ↦ Finset.erase_insert fun h ↦
      (Finset.notMem_erase i s) ((Finset.mem_powersetCard.mp hu).1 h)
  · intro _ _; rfl
/-- Sum of `∑ i ∈ t, a i` over all `l`-element subsets `t` of a finite set `s`. -/
theorem sum_powersetCard_sum {α : Type*} (s : Finset α) (a : α → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ∑ t ∈ s.powersetCard l, ∑ i ∈ t, a i =
      (Nat.choose (s.card - 1) (l - 1) : ℝ) * ∑ i ∈ s, a i := by
  classical
  have hsub : ∀ t ∈ s.powersetCard l,
      ∑ i ∈ t, a i = ∑ i ∈ s, if i ∈ t then a i else 0 := fun t ht ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 := sum_filter_mem_powersetCard s hi hl (fun _ ↦ a i)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_erase_of_mem hi] at h1
  rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
/-- Double-counting average formula for `l`-element subset sums over `Finset.univ`. -/
theorem sum_univ_powersetCard_sum {α : Type*} [Fintype α] (a : α → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ∑ t ∈ (Finset.univ : Finset α).powersetCard l, ∑ i ∈ t, a i =
      (Nat.choose (Fintype.card α) l : ℝ) * (l : ℝ) / (Fintype.card α : ℝ) * ∑ i, a i := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have hempty : (Finset.univ : Finset α).powersetCard l = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, h0]; omega)
    rw [hempty, Finset.sum_empty, h0]; simp
  · have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have h1 := sum_powersetCard_sum (Finset.univ : Finset α) (fun _ ↦ (1 : ℝ)) hl
    have h1_lhs : ∑ t ∈ (Finset.univ : Finset α).powersetCard l, ∑ _i ∈ t, (1 : ℝ) =
        (Nat.choose (Fintype.card α) l : ℝ) * (l : ℝ) := by
      have hterm : ∀ t ∈ (Finset.univ : Finset α).powersetCard l,
          ∑ _i ∈ t, (1 : ℝ) = (l : ℝ) := fun t ht ↦ by simp [(Finset.mem_powersetCard.mp ht).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ]
    rw [h1_lhs, Finset.card_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [sum_powersetCard_sum Finset.univ a hl, Finset.card_univ,
      show (Nat.choose (Fintype.card α - 1) (l - 1) : ℝ) =
        (Nat.choose (Fintype.card α) l : ℝ) * (l : ℝ) / (Fintype.card α : ℝ) by
        rw [eq_div_iff hcard, h1]]
/-- Maximum of `∑ i ∈ s, a i` over `l`-element subsets is at least `(∑ i, a i) * l / card α`. -/
theorem le_sup'_sum_powersetCard {α : Type*} [Fintype α] (a : α → ℝ) {l : ℕ} (hl : 1 ≤ l)
    (hle : l ≤ Fintype.card α)
    (hne : ((Finset.univ : Finset α).powersetCard l).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hle)) :
    (∑ i, a i) * (l : ℝ) / (Fintype.card α : ℝ) ≤
      ((Finset.univ : Finset α).powersetCard l).sup' hne fun s ↦ ∑ i ∈ s, a i := by
  set M := ((Finset.univ : Finset α).powersetCard l).sup' hne fun s ↦ ∑ i ∈ s, a i
  have hc_pos : (0 : ℝ) < (Nat.choose (Fintype.card α) l : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hle)
  have hsum_le : ∑ t ∈ (Finset.univ : Finset α).powersetCard l, ∑ i ∈ t, a i ≤
      (Nat.choose (Fintype.card α) l : ℝ) * M := by
    have hle_M : ∀ t ∈ (Finset.univ : Finset α).powersetCard l, ∑ i ∈ t, a i ≤ M :=
      fun _ ht ↦ Finset.le_sup' (fun s ↦ ∑ i ∈ s, a i) ht
    simpa [Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hle_M
  rw [sum_univ_powersetCard_sum a hl] at hsum_le
  refine le_of_mul_le_mul_left ?_ hc_pos
  calc (Nat.choose (Fintype.card α) l : ℝ) * ((∑ i, a i) * (l : ℝ) / (Fintype.card α : ℝ))
      = (Nat.choose (Fintype.card α) l : ℝ) * (l : ℝ) / (Fintype.card α : ℝ) * ∑ i, a i := by ring
    _ ≤ (Nat.choose (Fintype.card α) l : ℝ) * M := hsum_le
private theorem sum_powersetCard_offDiag {α : Type*} [DecidableEq α] (s : Finset α)
    (b : α → α → ℝ) {m : ℕ} (hm : 1 < m) :
    ∑ Λ ∈ s.powersetCard m, ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j =
      (Nat.choose (s.card - 2) (m - 2) : ℝ) * ∑ i ∈ s, ∑ j ∈ s.erase i, b i j := by
  have hsub : ∀ Λ ∈ s.powersetCard m, ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j =
      ∑ i ∈ s, if i ∈ Λ then ∑ j ∈ Λ.erase i, b i j else 0 := fun Λ hΛ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hΛ).1]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter, sum_filter_mem_powersetCard s hi (by omega) (fun u ↦ ∑ j ∈ u, b i j),
    sum_powersetCard_sum (s.erase i) (b i) (by omega), Finset.card_erase_of_mem hi,
    show s.card - 1 - 1 = s.card - 2 by omega, show m - 1 - 1 = m - 2 by omega]
private theorem two_mul_choose_two (m : ℕ) (hm : 1 ≤ m) :
    2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, Nat.cast_add, mul_add,
      ih (Nat.succ_pos k)]
    push_cast; ring
private theorem le_sup'_sum_powersetCard_offDiag {α : Type*} [Fintype α] [DecidableEq α]
    (b : α → α → ℝ) {m : ℕ} (hm : 1 < m) (hle : m ≤ Fintype.card α)
    (hne : ((Finset.univ : Finset α).powersetCard m).Nonempty) :
    (∑ i : α, ∑ j ∈ Finset.univ.erase i, b i j) * ((m : ℝ) * ((m : ℝ) - 1)) /
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) ≤
      ((Finset.univ : Finset α).powersetCard m).sup' hne fun Λ ↦
        ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j := by
  set N := Fintype.card α
  have hN_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.trans_le hle
    nlinarith
  have hc_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
  have h1 := sum_powersetCard_offDiag (Finset.univ : Finset α) (fun _ _ ↦ (1 : ℝ)) hm
  have h1_lhs : ∑ Λ ∈ (Finset.univ : Finset α).powersetCard m,
      ∑ i ∈ Λ, ∑ _j ∈ Λ.erase i, (1 : ℝ) =
        (Nat.choose N m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
    have hterm : ∀ Λ ∈ (Finset.univ : Finset α).powersetCard m,
        ∑ i ∈ Λ, ∑ _j ∈ Λ.erase i, (1 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := fun Λ hΛ ↦ by
      have hcard := (Finset.mem_powersetCard.mp hΛ).2
      have hinner : ∀ i ∈ Λ, ∑ _j ∈ Λ.erase i, (1 : ℝ) = (m : ℝ) - 1 := fun i hi ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi, hcard,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ]
  have h1_rhs : ∑ i : α, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hinner : ∀ i : α, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) - 1 := fun i ↦ by
      have hN2 : 2 ≤ N := hm.trans_le hle
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  rw [h1_lhs, h1_rhs, Finset.card_univ] at h1
  set M := ((Finset.univ : Finset α).powersetCard m).sup' hne fun Λ ↦
    ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j
  have hsum_le : ∑ Λ ∈ (Finset.univ : Finset α).powersetCard m,
      ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j ≤ (Nat.choose N m : ℝ) * M := by
    have hle_M : ∀ Λ ∈ (Finset.univ : Finset α).powersetCard m,
        ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, b i j ≤ M :=
      fun _ hΛ ↦ Finset.le_sup' (fun s ↦ ∑ i ∈ s, ∑ j ∈ s.erase i, b i j) hΛ
    simpa [Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hle_M
  rw [sum_powersetCard_offDiag Finset.univ b hm, Finset.card_univ,
    show (Nat.choose (N - 2) (m - 2) : ℝ) =
      (Nat.choose N m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) by
      rw [eq_div_iff hN_pos.ne', h1]] at hsum_le
  refine le_of_mul_le_mul_left ?_ hc_pos
  calc (Nat.choose N m : ℝ) * ((∑ i : α, ∑ j ∈ Finset.univ.erase i, b i j) *
          ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)))
      = (Nat.choose N m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) *
          ∑ i : α, ∑ j ∈ Finset.univ.erase i, b i j := by ring
    _ ≤ (Nat.choose N m : ℝ) * M := hsum_le
private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * (f i * ∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show (f i - f j) ^ 2 =
        f i ^ 2 - 2 * (f i * f j) + f j ^ 2 by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
  linarith
end SubsetSumAveraging

/-! ### Sharp Multiple-Erasure Lower Bound, Off-Diagonal Constant Formula, and Tight Corollary -/

section MultipleErasureBounds
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
private theorem sq_frobenius_probErrorOp_eq_card_add [DecidableEq ι] {u F G : ι → E} {q : ι → ℝ}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hre : ∀ i j, q i * q j * RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) = ‖⟪u i, u j⟫_𝕜‖ ^ 2)
    (Λ : Finset ι) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) ^ 2 =
      (Λ.card : ℝ) + ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
  rw [sq_frobenius_probErrorOp]; simp_rw [hre]
  have hsplit : ∀ i ∈ Λ, ∑ j ∈ Λ, ‖⟪u i, u j⟫_𝕜‖ ^ 2 =
      1 + ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := fun i hi ↦ by
    rw [← Finset.add_sum_erase _ _ hi, @inner_self_eq_norm_sq_to_K 𝕜, hu_norm i]; simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
variable [Fintype ι]
private theorem norm_unit_inner_sq_identities {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) :
    ∃ u : ι → E, (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, ((q i * q j : ℝ) : 𝕜) * ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 =
        ((‖⟪u i, u j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ∧
      (∀ i j, q i * q j * RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) = ‖⟪u i, u j⟫_𝕜‖ ^ 2) := by
  have herr1 : probErasureError 𝕜 F G q 1 = 1 :=
    (probErasureError_one_eq_one_iff hdim hq hdual).mpr hnorm
  have hsmul := eq_smul_of_probErasureError_one_eq_one hdim hq hdual herr1
  set u : ι → E := fun i ↦ ((‖F i‖⁻¹ : ℝ) : 𝕜) • F i
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    have hpos : 0 < ‖F i‖ := norm_pos_iff.mpr (hsmul i).1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hprod : ∀ i j, ((q i * q j : ℝ) : 𝕜) * ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 =
      ((‖⟪u i, u j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun i j ↦ by
    have hFi : 0 < ‖F i‖ := norm_pos_iff.mpr (hsmul i).1
    have hFj : 0 < ‖F j‖ := norm_pos_iff.mpr (hsmul j).1
    have hqi : q i ≠ 0 := (hq.pos i).ne'; have hqj : q j ≠ 0 := (hq.pos j).ne'
    have hu_ij : ‖⟪u i, u j⟫_𝕜‖ ^ 2 = (‖F i‖⁻¹ * ‖F j‖⁻¹) ^ 2 * ‖⟪F i, F j⟫_𝕜‖ ^ 2 := by
      dsimp [u]; rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hFi),
        abs_of_pos (inv_pos.mpr hFj)]; ring
    rw [(hsmul i).2, (hsmul j).2, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hu_ij]
    have hconj : ⟪F i, F j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = ((‖⟪F i, F j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← inner_conj_symm (F j) (F i), RCLike.mul_conj, ← RCLike.ofReal_pow]
    calc ((q i * q j : ℝ) : 𝕜) * ((((q i * ‖F i‖ ^ 2)⁻¹ : ℝ) : 𝕜) *
            ((((q j * ‖F j‖ ^ 2)⁻¹ : ℝ) : 𝕜) * ⟪F i, F j⟫_𝕜)) * ⟪F j, F i⟫_𝕜
        = (((q i * q j * (q i * ‖F i‖ ^ 2)⁻¹ * (q j * ‖F j‖ ^ 2)⁻¹ : ℝ) : 𝕜)) *
            (⟪F i, F j⟫_𝕜 * ⟪F j, F i⟫_𝕜) := by push_cast; ring
      _ = (((q i * q j * (q i * ‖F i‖ ^ 2)⁻¹ * (q j * ‖F j‖ ^ 2)⁻¹ *
            ‖⟪F i, F j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by rw [hconj, ← RCLike.ofReal_mul]
      _ = ((((‖F i‖⁻¹ * ‖F j‖⁻¹) ^ 2 * ‖⟪F i, F j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
            congr 1; have := hFi.ne'; have := hFj.ne'; field_simp
  refine ⟨u, hu_norm, hprod, fun i j ↦ ?_⟩
  have hre := congrArg RCLike.re (hprod i j)
  rwa [mul_assoc, RCLike.re_ofReal_mul, RCLike.ofReal_re] at hre
private theorem finrank_sub_sum_inv_sq_eq {u F G : ι → E} {q : ι → ℝ}
    [DecidableEq ι] (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hre : ∀ i j, q i * q j * RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) = ‖⟪u i, u j⟫_𝕜‖ ^ 2) :
    (finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹ * ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
  have hterm : ∀ i j, RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) =
      (q i)⁻¹ * (q j)⁻¹ * ‖⟪u i, u j⟫_𝕜‖ ^ 2 := fun i j ↦ by
    have := (hq.pos i).ne'; have := (hq.pos j).ne'; rw [← hre i j]; field_simp
  have htr : ∑ i, ∑ j, RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) = (finrank 𝕜 E : ℝ) := by
    simpa only [map_sum, RCLike.natCast_re] using congrArg RCLike.re hdual.sum_inner_prod_eq_finrank
  rw [← htr]
  have hsplit : ∀ i, ∑ j, RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) =
      (q i)⁻¹ ^ 2 + ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹ * ‖⟪u i, u j⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm i i,
        @inner_self_eq_norm_sq_to_K 𝕜, hu_norm i]
      simp only [one_pow, RCLike.ofReal_one, norm_one]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm i j]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, add_sub_cancel_left]
private theorem offDiag_sum_inv_pos [DecidableEq ι] {n : ℕ} {q : ι → ℝ} (hq : IsWeightSeq n q)
    (hcard : 1 < Fintype.card ι) :
    0 < ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹ := by
  obtain ⟨i₀, j₀, hij⟩ := Fintype.exists_pair_of_one_lt_card hcard
  have hpos₀ : 0 < (q i₀)⁻¹ * (q j₀)⁻¹ :=
    mul_pos (inv_pos.mpr (hq.pos i₀)) (inv_pos.mpr (hq.pos j₀))
  have h1 : (q i₀)⁻¹ * (q j₀)⁻¹ ≤ ∑ j ∈ Finset.univ.erase i₀, (q i₀)⁻¹ * (q j)⁻¹ :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hq.pos i₀).le) (inv_nonneg.mpr (hq.pos j).le))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
  exact hpos₀.trans_le (h1.trans (Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (hq.pos i).le) (inv_nonneg.mpr (hq.pos j).le))
    (Finset.mem_univ i₀)))
/-- Automatic nonnegativity `0 ≤ finrank 𝕜 E - ∑ i, (q i)⁻¹ ^ 2` whenever `F` admits a dual `G`
satisfying `‖F i‖ * ‖G i‖ = (q i)⁻¹`. -/
theorem finrank_sub_sum_inv_sq_nonneg_of_norm_mul_eq_inv {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) :
    0 ≤ (finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2 := by
  classical
  obtain ⟨u, hu_norm, _, hre⟩ := norm_unit_inner_sq_identities hdim hq hdual hnorm
  rw [finrank_sub_sum_inv_sq_eq hq hdual hu_norm hre]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hq.pos i).le) (inv_nonneg.mpr (hq.pos j).le))
      (sq_nonneg _)
/-- Any dual `G` satisfying `‖F i‖ * ‖G i‖ = (q i)⁻¹` is the unique `1`-erasure optimal dual. -/
theorem optDualSet_one_eq_singleton_of_norm_mul_eq_inv {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) : optDualSet 𝕜 F q 1 = {G} := by
  have herrG := (probErasureError_one_eq_one_iff hdim hq hdual).mpr hnorm
  have hGopt : G ∈ optDualSet 𝕜 F q 1 := isProbOptDual_one_iff.mpr
    ⟨hdual, fun H hH ↦ herrG.trans_le (one_le_probErasureError_one hdim hq hH)⟩
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hGopt, fun H hH ↦ ?_⟩
  rw [← isProbOptDual_iff, isProbOptDual_one_iff] at hH
  have herrH := le_antisymm ((hH.2 G hdual).trans_eq herrG)
    (one_le_probErasureError_one hdim hq hH.1)
  funext i; rw [(eq_smul_of_probErasureError_one_eq_one hdim hq hH.1 herrH i).2,
    (eq_smul_of_probErasureError_one_eq_one hdim hq hdual herrG i).2]
/-- Any dual `G` with `‖F i‖ * ‖G i‖ = (q i)⁻¹` is the unique `m`-optimal dual (`m ≥ 1`). -/
theorem optDualSet_eq_singleton_of_norm_mul_eq_inv {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) {m : ℕ} (hm : 1 ≤ m) : optDualSet 𝕜 F q m = {G} :=
  optDualSet_eq_singleton_of_one (optDualSet_one_eq_singleton_of_norm_mul_eq_inv hdim hq hdual
    hnorm) hm
/-- If `F` has a dual `G` with `‖F i‖ * ‖G i‖ = (q i)⁻¹`, then `optProbErasureError 𝕜 F q 1 = 1`. -/
theorem optProbErasureError_one_eq_one_of_exists_dual {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q)
    (hex : ∃ G, IsDualFrame 𝕜 F G ∧ ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) :
    optProbErasureError 𝕜 F q 1 = 1 := by
  obtain ⟨G, hdual, hnorm⟩ := hex
  exact le_antisymm ((optProbErasureError_le (k := 0) hdual).trans_eq
    ((probErasureError_one_eq_one_iff hdim hq hdual).mpr hnorm))
    (one_le_optProbErasureError_one hdim hdual.isFrame_left hq)
private theorem welch_sum_inner_sq_unit (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ (finrank 𝕜 E : ℝ) * ∑ i : ι, ∑ j : ι, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
  set b := stdOrthonormalBasis 𝕜 E
  have hparseval : ∀ i j : ι, ⟪u i, u j⟫_𝕜 = ∑ a, ⟪b a, u j⟫_𝕜 * ⟪u i, b a⟫_𝕜 := fun i j ↦ by
    conv_lhs => rw [← b.sum_repr' (u j)]
    rw [inner_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_smul_right]
  have hnorm_sq : ∀ x : 𝕜, ‖x‖ ^ 2 = RCLike.re (x * starRingEnd 𝕜 x) := fun x ↦ by
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hgram : ∑ i : ι, ∑ j : ι, ‖⟪u i, u j⟫_𝕜‖ ^ 2 =
      ∑ a, ∑ c, ‖∑ i : ι, ⟪b c, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜‖ ^ 2 := by
    simp_rw [hnorm_sq]
    have h1 : ∀ i j : ι, ⟪u i, u j⟫_𝕜 * starRingEnd 𝕜 ⟪u i, u j⟫_𝕜 =
        ∑ a, ∑ c, (⟪b c, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜) * (⟪b a, u j⟫_𝕜 * ⟪u j, b c⟫_𝕜) := fun i j ↦ by
      rw [inner_conj_symm (u j) (u i), hparseval i j, hparseval j i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [h1, ← map_sum]; congr 1; rw [Finset.sum_comm]
    trans ∑ j : ι, ∑ a, ∑ c, ∑ i : ι,
        (⟪b c, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜) * (⟪b a, u j⟫_𝕜 * ⟪u j, b c⟫_𝕜)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_mul_sum, map_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
  have hdiag_le : ∑ a, (∑ i : ι, ‖⟪b a, u i⟫_𝕜‖ ^ 2) ^ 2 ≤
      ∑ a, ∑ c, ‖∑ i : ι, ⟪b c, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜‖ ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have heq : ∑ i : ι, ⟪b a, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜 =
        ((∑ i : ι, ‖⟪b a, u i⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← inner_conj_symm (u i) (b a), RCLike.mul_conj, ← RCLike.ofReal_pow]
    have hdiag : (∑ i : ι, ‖⟪b a, u i⟫_𝕜‖ ^ 2) ^ 2 =
        ‖∑ i : ι, ⟪b a, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜‖ ^ 2 := by
      rw [heq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hdiag]
    exact Finset.single_le_sum (f := fun c ↦ ‖∑ i : ι, ⟪b c, u i⟫_𝕜 * ⟪u i, b a⟫_𝕜‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hsum_unit : ∑ a, ∑ i : ι, ‖⟪b a, u i⟫_𝕜‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι, ∑ a, ‖⟪b a, u i⟫_𝕜‖ ^ 2 = 1 := fun i ↦ by
      rw [b.sum_sq_norm_inner_right, hu i, one_pow]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (finrank 𝕜 E)))
    fun a ↦ ∑ i : ι, ‖⟪b a, u i⟫_𝕜‖ ^ 2
  rw [Finset.card_univ, Fintype.card_fin, hsum_unit] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (hdiag_le.trans_eq hgram.symm) (Nat.cast_nonneg _))
/-- Sharp multiple-erasure lower bound (with factor `2 * Nat.choose m 2`) for any dual frame `G`
satisfying `‖F i‖ * ‖G i‖ = (q i)⁻¹` and `1 < m ≤ Fintype.card ι`. -/
theorem le_probErasureError_of_norm_mul_eq_inv [DecidableEq ι] {F G : ι → E} {q : ι → ℝ} {m : ℕ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹) (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) *
        ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
          ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) ≤
      probErasureError 𝕜 F G q m := by
  obtain ⟨u, hu_norm, _, hre⟩ := norm_unit_inner_sq_identities hdim hq hdual hnorm
  set n := finrank 𝕜 E; set N := Fintype.card ι; set S₂ := ∑ i : ι, (q i)⁻¹ ^ 2
  set β := (n : ℝ) - S₂; set denom := ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹
  have hN2 : 2 ≤ N := hm.trans_le hle
  have hne : ((Finset.univ : Finset ι).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hle)
  have hdenom_eq : denom = (n : ℝ) ^ 2 - S₂ := by
    rw [show (n : ℝ) ^ 2 = ∑ i : ι, ∑ j : ι, (q i)⁻¹ * (q j)⁻¹ by
      rw [← hq.sum_inv, sq, Finset.sum_mul_sum]]
    have hsplit : ∀ i : ι, ∑ j : ι, (q i)⁻¹ * (q j)⁻¹ =
        (q i)⁻¹ ^ 2 + ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹ := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]; dsimp [S₂, denom]; ring
  have hdenom_pos : 0 < denom := offDiag_sum_inv_pos hq (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdim
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
  have hcs_q : (n : ℝ) ^ 2 ≤ (N : ℝ) * S₂ := by
    simpa only [Finset.card_univ, hq.sum_inv, S₂] using
      sq_sum_le_card_mul_sum_sq (Finset.univ : Finset ι) fun i ↦ (q i)⁻¹
  have halg : (N : ℝ) * ((N : ℝ) - 1) * (n : ℝ) * β ≤ (N : ℝ) * ((N : ℝ) - (n : ℝ)) * denom := by
    have hident : (N : ℝ) * ((N : ℝ) - (n : ℝ)) * ((n : ℝ) ^ 2 - S₂) -
        (N : ℝ) * ((N : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - S₂) =
        (N : ℝ) * ((n : ℝ) - 1) * ((N : ℝ) * S₂ - (n : ℝ) ^ 2) := by ring
    have hnn : 0 ≤ (N : ℝ) * ((n : ℝ) - 1) * ((N : ℝ) * S₂ - (n : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith)) (by linarith)
    rw [hdenom_eq]; dsimp [β]; linarith
  have hwelch_off : (N : ℝ) * ((N : ℝ) - (n : ℝ)) ≤
      (n : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
    have hw := welch_sum_inner_sq_unit (𝕜 := 𝕜) u hu_norm
    have hsplit : ∀ i : ι, ∑ j : ι, ‖⟪u i, u j⟫_𝕜‖ ^ 2 =
        1 + ∑ j ∈ Finset.univ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), @inner_self_eq_norm_sq_to_K 𝕜, hu_norm i]
      simp
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hw
    dsimp [N, n] at hw ⊢; linarith
  have hsum_off_ge : (N : ℝ) * ((N : ℝ) - 1) * β / denom ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
    rw [div_le_iff₀ hdenom_pos]
    nlinarith [mul_le_mul_of_nonneg_right hwelch_off hdenom_pos.le]
  have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN_prod_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hm_prod_nonneg : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hsup_ge : 2 * (Nat.choose m 2 : ℝ) * β / denom ≤
      ((Finset.univ : Finset ι).powersetCard m).sup' hne fun Λ ↦
        ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 := by
    refine (?_ : _ ≤ (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2) *
      ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))).trans
      (le_sup'_sum_powersetCard_offDiag (fun i j ↦ ‖⟪u i, u j⟫_𝕜‖ ^ 2) hm hle hne)
    rw [two_mul_choose_two m (by omega), show (m : ℝ) * ((m : ℝ) - 1) * β / denom =
      ((N : ℝ) * ((N : ℝ) - 1) * β / denom) *
        (((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) by
      field_simp [hdenom_pos.ne', hN_ne, hN1_ne]]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hsum_off_ge
      (div_nonneg hm_prod_nonneg hN_prod_pos.le)
  obtain ⟨Λ₀, hΛ₀_mem, hΛ₀_eq⟩ := Finset.exists_mem_eq_sup' hne fun Λ ↦
    ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2
  have hΛ₀_card : Λ₀.card = m := (Finset.mem_powersetCard.mp hΛ₀_mem).2
  have hsq := sq_frobenius_probErrorOp_eq_card_add hu_norm hre Λ₀
  rw [hΛ₀_card] at hsq
  calc Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) * β / denom)
      ≤ Real.sqrt ((m : ℝ) + ∑ i ∈ Λ₀, ∑ j ∈ Λ₀.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hΛ₀_eq.symm ▸ hsup_ge])
    _ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ₀) := by
        rw [← hsq, Real.sqrt_sq (apply_nonneg _ _)]
    _ ≤ probErasureError 𝕜 F G q m := le_probErasureError (𝕜 := 𝕜) F G q hΛ₀_card
/-- Sharp lower bound (with factor `2 * Nat.choose m 2`) on the hierarchical optimal `m`-erasure
error `optProbErasureError 𝕜 F q m` whenever `F` admits a dual frame `G` satisfying
`‖F i‖ * ‖G i‖ = (q i)⁻¹`. -/
theorem le_optProbErasureError_of_exists_dual [DecidableEq ι] {F : ι → E} {q : ι → ℝ} {m : ℕ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q)
    (hex : ∃ G, IsDualFrame 𝕜 F G ∧ ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) *
        ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
          ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) ≤
      optProbErasureError 𝕜 F q m := by
  obtain ⟨G, hdual, hnorm⟩ := hex
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hprev := optDualSet_eq_singleton_of_norm_mul_eq_inv hdim hq hdual hnorm (m := k) (by omega)
  refine le_optProbErasureError ⟨G, hprev ▸ Set.mem_singleton G⟩ fun H hH ↦ ?_
  rw [isProbOptDual_iff, hprev, Set.mem_singleton_iff] at hH; rw [hH]
  exact le_probErasureError_of_norm_mul_eq_inv hdim hq hdual hnorm hm hle
/-- Corollary with factor `Nat.choose m 2`: under the same hypotheses, the weaker lower bound
without the factor `2` also holds for `optProbErasureError 𝕜 F q m`. -/
theorem sqrt_choose_le_optProbErasureError_of_exists_dual [DecidableEq ι] {F : ι → E}
    {q : ι → ℝ} {m : ℕ} (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q)
    (hex : ∃ G, IsDualFrame 𝕜 F G ∧ ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    Real.sqrt ((m : ℝ) + (Nat.choose m 2 : ℝ) *
        ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
          ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) ≤
      optProbErasureError 𝕜 F q m := by
  obtain ⟨G, hdual, hnorm⟩ := hex
  set β := (finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2
  set denom := ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹
  have hβ : 0 ≤ β := finrank_sub_sum_inv_sq_nonneg_of_norm_mul_eq_inv hdim hq hdual hnorm
  have hden : 0 ≤ denom := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (hq.pos i).le) (inv_nonneg.mpr (hq.pos j).le)
  have hnn : 0 ≤ (Nat.choose m 2 : ℝ) * β / denom :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ) hden
  refine (Real.sqrt_le_sqrt ?_).trans
    (le_optProbErasureError_of_exists_dual hdim hq ⟨G, hdual, hnorm⟩ hm hle)
  rw [show 2 * (Nat.choose m 2 : ℝ) * β / denom = 2 * ((Nat.choose m 2 : ℝ) * β / denom) by ring]
  linarith
/-- Repaired exact formula (with factor `2 * Nat.choose m 2`) for `probErasureError 𝕜 F G q m`
when `‖F i‖ * ‖G i‖ = (q i)⁻¹` and `q i * q j * ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜` is constant across
all `i ≠ j`. -/
theorem probErasureError_eq_of_offDiag_const [DecidableEq ι] {F G : ι → E} {q : ι → ℝ} {m : ℕ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹)
    (hconst : ∃ c : 𝕜, ∀ i j, i ≠ j →
      ((q i * q j : ℝ) : 𝕜) * ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = c)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    probErasureError 𝕜 F G q m =
      Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) *
        ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
          ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) := by
  obtain ⟨u, hu_norm, _, hre⟩ := norm_unit_inner_sq_identities hdim hq hdual hnorm
  obtain ⟨c, hc⟩ := hconst
  have hc_re : ∀ i j, i ≠ j → ‖⟪u i, u j⟫_𝕜‖ ^ 2 = RCLike.re c := fun i j hij ↦ by
    have h := congrArg RCLike.re (hc i j hij); rwa [mul_assoc, RCLike.re_ofReal_mul, hre i j] at h
  set denom := ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹
  have hdenom_pos : 0 < denom := offDiag_sum_inv_pos hq (by omega)
  have hβ_eq : (finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2 = denom * RCLike.re c := by
    rw [finrank_sub_sum_inv_sq_eq hq hdual hu_norm hre, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hc_re i j (Finset.ne_of_mem_erase hj).symm]
  have hc_val : RCLike.re c = ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) / denom := by
    rw [hβ_eq, mul_div_cancel_left₀ _ hdenom_pos.ne']
  have hΛ_eq : ∀ Λ : Finset ι, Λ.card = m →
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) =
        Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) *
          ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) / denom) := fun Λ hΛ ↦ by
    have hsq := sq_frobenius_probErrorOp_eq_card_add hu_norm hre Λ
    have hinner : ∀ i ∈ Λ, ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 =
        ((m : ℝ) - 1) * RCLike.re c := fun i hi ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦ hc_re i j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hΛ,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hoff : ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 =
        2 * (Nat.choose m 2 : ℝ) * ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) / denom := by
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hΛ,
        two_mul_choose_two m (by omega), hc_val]; ring
    rw [hΛ, hoff] at hsq; rw [← hsq, Real.sqrt_sq (apply_nonneg _ _)]
  refine le_antisymm (probErasureError_le F G q hle fun Λ hΛ ↦ (hΛ_eq Λ hΛ).le) ?_
  obtain ⟨Λ₀, hΛ₀⟩ := Finset.powersetCard_nonempty.mpr (by simpa using hle : m ≤ Finset.univ.card)
  exact (hΛ_eq Λ₀ (Finset.mem_powersetCard.mp hΛ₀).2).symm.trans_le
    (le_probErasureError F G q (Finset.mem_powersetCard.mp hΛ₀).2)
/-- Under the hypotheses of `probErasureError_eq_of_offDiag_const`, the optimal `m`-erasure error
`optProbErasureError 𝕜 F q m` equals the same closed-form expression. -/
theorem optProbErasureError_eq_of_offDiag_const [DecidableEq ι] {F G : ι → E} {q : ι → ℝ} {m : ℕ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (hnorm : ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹)
    (hconst : ∃ c : 𝕜, ∀ i j, i ≠ j →
      ((q i * q j : ℝ) : 𝕜) * ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = c)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    optProbErasureError 𝕜 F q m =
      Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) *
        ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
          ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) := by
  refine le_antisymm ?_ (le_optProbErasureError_of_exists_dual hdim hq ⟨G, hdual, hnorm⟩ hm hle)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hGopt : IsProbOptDual 𝕜 F q k G := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hdual
    · rw [isProbOptDual_iff, optDualSet_eq_singleton_of_norm_mul_eq_inv hdim hq hdual hnorm hkpos]
      exact Set.mem_singleton G
  exact (optProbErasureError_le hGopt).trans_eq
    (probErasureError_eq_of_offDiag_const hdim hq hdual hnorm hconst hm hle)
private theorem tight_weightSeq_const_eq {A : ℝ} {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsTight 𝕜 A F) (hq : IsWeightSeq (finrank 𝕜 E) q)
    {c : ℝ} (hc : ∀ i, q i * ‖F i‖ ^ 2 = c) :
    c = A ∧ ∀ i, ‖F i‖ * ‖canonDual 𝕜 F i‖ = (q i)⁻¹ := by
  have hsum : ∑ i : ι, ⟪canonDual 𝕜 F i, F i⟫_𝕜 = ((A⁻¹ * c * (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) := by
    have hterm : ∀ i : ι, ⟪canonDual 𝕜 F i, F i⟫_𝕜 = ((A⁻¹ * c * (q i)⁻¹ : ℝ) : 𝕜) := fun i ↦ by
      have := (hq.pos i).ne'
      rw [canonDual_apply_of_isTight hF i, inner_smul_left, RCLike.conj_ofReal,
        @inner_self_eq_norm_sq_to_K 𝕜, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      congr 1; rw [show ‖F i‖ ^ 2 = c * (q i)⁻¹ by rw [← hc i]; field_simp]; ring
    simp_rw [hterm, ← RCLike.ofReal_sum, ← Finset.mul_sum, hq.sum_inv]
  have htr : (finrank 𝕜 E : ℝ) = A⁻¹ * c * (finrank 𝕜 E : ℝ) := by
    simpa only [RCLike.natCast_re, RCLike.ofReal_re] using
      congrArg RCLike.re ((isDualFrame_canonDual hF.isFrame).sum_inner_eq_finrank.symm.trans hsum)
  have hAc : A⁻¹ * c = 1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hdim.ne') (by linarith)
  have hA : A ≠ 0 := hF.pos.ne'
  have hcA : c = A := by field_simp at hAc; linarith
  refine ⟨hcA, fun i ↦ ?_⟩
  have := (hq.pos i).ne'
  rw [canonDual_apply_of_isTight hF i, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hF.pos)]
  have hFi : ‖F i‖ ^ 2 = A * (q i)⁻¹ := by rw [← hcA, ← hc i]; field_simp
  calc ‖F i‖ * (A⁻¹ * ‖F i‖) = A⁻¹ * ‖F i‖ ^ 2 := by ring
    _ = A⁻¹ * (A * (q i)⁻¹) := by rw [hFi]
    _ = (q i)⁻¹ := by field_simp
/-- For an `A`-tight frame `F` with `q i * ‖F i‖ ^ 2` constant, `canonDual 𝕜 F` is `m`-optimal. -/
theorem isProbOptDual_canonDual_of_isTight_weightSeq {A : ℝ} {F : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hF : IsTight 𝕜 A F) (hq : IsWeightSeq (finrank 𝕜 E) q)
    (huni : ∃ c : ℝ, ∀ i, q i * ‖F i‖ ^ 2 = c) (m : ℕ) :
    IsProbOptDual 𝕜 F q m (canonDual 𝕜 F) := by
  obtain ⟨c, hc⟩ := huni; obtain ⟨rfl, _⟩ := tight_weightSeq_const_eq hdim hF hq hc
  exact isProbOptDual_canonDual_of_isTight hF ⟨c, hF.pos, hc⟩ m
/-- For a uniform `A`-tight frame with `√(q i * q j) * ‖⟪F j, F i⟫_𝕜‖` constant (`i ≠ j`),
`canonDual 𝕜 F` is `m`-optimal and satisfies the exact `2 * Nat.choose m 2` error formula. -/
theorem probErasureError_canonDual_of_isTight_equiangular [DecidableEq ι] {A : ℝ} {F : ι → E}
    {q : ι → ℝ} {m : ℕ} (hdim : 0 < finrank 𝕜 E) (hF : IsTight 𝕜 A F)
    (hq : IsWeightSeq (finrank 𝕜 E) q) (huni : ∃ c : ℝ, ∀ i, q i * ‖F i‖ ^ 2 = c)
    (hequi : ∃ d : ℝ, ∀ i j, i ≠ j → Real.sqrt (q i * q j) * ‖⟪F j, F i⟫_𝕜‖ = d)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    IsProbOptDual 𝕜 F q m (canonDual 𝕜 F) ∧ probErasureError 𝕜 F (canonDual 𝕜 F) q m =
      Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) * ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
        ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) := by
  refine ⟨isProbOptDual_canonDual_of_isTight_weightSeq hdim hF hq huni m, ?_⟩
  obtain ⟨c, hc⟩ := huni; obtain ⟨_, hnorm⟩ := tight_weightSeq_const_eq hdim hF hq hc
  obtain ⟨d, hd⟩ := hequi
  refine probErasureError_eq_of_offDiag_const hdim hq (isDualFrame_canonDual hF.isFrame) hnorm
    ⟨((A⁻¹ ^ 2 * d ^ 2 : ℝ) : 𝕜), fun i j hij ↦ ?_⟩ hm hle
  rw [canonDual_apply_of_isTight hF i, canonDual_apply_of_isTight hF j, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal]
  have hconj : ⟪F i, F j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = ((‖⟪F j, F i⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← inner_conj_symm (F i) (F j), mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hsq : q i * q j * ‖⟪F j, F i⟫_𝕜‖ ^ 2 = d ^ 2 := by
    rw [← Real.sq_sqrt (mul_nonneg (hq.pos i).le (hq.pos j).le), ← mul_pow, hd i j hij]
  calc ((q i * q j : ℝ) : 𝕜) * (((A⁻¹ : ℝ) : 𝕜) * (((A⁻¹ : ℝ) : 𝕜) * ⟪F i, F j⟫_𝕜)) * ⟪F j, F i⟫_𝕜
      = ((A⁻¹ ^ 2 : ℝ) : 𝕜) * (((q i * q j : ℝ) : 𝕜) * (⟪F i, F j⟫_𝕜 * ⟪F j, F i⟫_𝕜)) := by
          push_cast; ring
    _ = ((A⁻¹ ^ 2 : ℝ) : 𝕜) * (((q i * q j * ‖⟪F j, F i⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [hconj, ← RCLike.ofReal_mul]
    _ = ((A⁻¹ ^ 2 * d ^ 2 : ℝ) : 𝕜) := by rw [hsq, ← RCLike.ofReal_mul]
/-- Closed-form optimal `m`-erasure error for a uniform weighted-equiangular tight frame. -/
theorem optProbErasureError_of_isTight_equiangular [DecidableEq ι] {A : ℝ} {F : ι → E}
    {q : ι → ℝ} {m : ℕ} (hdim : 0 < finrank 𝕜 E) (hF : IsTight 𝕜 A F)
    (hq : IsWeightSeq (finrank 𝕜 E) q) (huni : ∃ c : ℝ, ∀ i, q i * ‖F i‖ ^ 2 = c)
    (hequi : ∃ d : ℝ, ∀ i j, i ≠ j → Real.sqrt (q i * q j) * ‖⟪F j, F i⟫_𝕜‖ = d)
    (hm : 1 < m) (hle : m ≤ Fintype.card ι) :
    optProbErasureError 𝕜 F q m =
      Real.sqrt ((m : ℝ) + 2 * (Nat.choose m 2 : ℝ) * ((finrank 𝕜 E : ℝ) - ∑ i, (q i)⁻¹ ^ 2) /
        ∑ i, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) := by
  obtain ⟨hopt, herr⟩ := probErasureError_canonDual_of_isTight_equiangular hdim hF hq huni hequi
    hm hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  exact ((isProbOptDual_succ_iff.mp hopt).2.symm).trans herr
end MultipleErasureBounds

/-! ### Counterexamples to Literal Multiple-Erasure Statements -/

section CounterexamplesThmThreeFive
private theorem norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
private theorem norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
/-- `3`-element frame `![(1, 0), (0, 2), (0, 1)]` in `EuclideanSpace ℝ (Fin 2)`. -/
def counterexampleThmThreeFiveFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 1]]
/-- Erasure probability vector `![0, 1 / 5, 4 / 5]` on `Fin 3`. -/
def counterexampleThmThreeFiveProbs : Fin 3 → ℝ := ![0, 1 / 5, 4 / 5]
/-- Associated weight sequence `probWeightSeq 2 counterexampleThmThreeFiveProbs` on `Fin 3`. -/
def counterexampleThmThreeFiveWeights : Fin 3 → ℝ := probWeightSeq 2 counterexampleThmThreeFiveProbs
private theorem counterexampleThmThreeFiveWeights_eq :
    counterexampleThmThreeFiveWeights = ![1, 5 / 4, 5] := by
  ext i; rw [counterexampleThmThreeFiveWeights, probWeightSeq_apply,
    counterexampleThmThreeFiveProbs, Fintype.card_fin]; fin_cases i <;> norm_num
/-- Non-canonical dual `![(1, 0), (0, 2 / 3), (0, -1 / 3)]` of `counterexampleThmThreeFiveFrame`. -/
def counterexampleThmThreeFiveAltDual : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2 / 3], WithLp.toLp 2 ![0, -1 / 3]]
/-- `counterexampleThmThreeFiveFrame` is a frame on `ℝ²` with bounds `(1, 5)`. -/
theorem isFrame_counterexampleThmThreeFive : IsFrame ℝ counterexampleThmThreeFiveFrame := by
  refine HasBounds.isFrame (A := 1) (B := 5) ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ i : Fin 3, ‖⟪counterexampleThmThreeFiveFrame i, x⟫_ℝ‖ ^ 2 =
      x 0 ^ 2 + 5 * x 1 ^ 2 := by
    rw [Fin.sum_univ_three, counterexampleThmThreeFiveFrame]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]; ring
  rw [hsum, norm_sq_finTwo]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
/-- `counterexampleThmThreeFiveProbs` is a probabilistic erasure distribution on `Fin 3`. -/
theorem isProbErasureDist_counterexampleThmThreeFive :
    IsProbErasureDist counterexampleThmThreeFiveProbs := by
  rw [isProbErasureDist_iff, Fin.sum_univ_three, counterexampleThmThreeFiveProbs]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
/-- `counterexampleThmThreeFiveWeights` is a weight number sequence for dimension `2`. -/
theorem isWeightSeq_counterexampleThmThreeFive : IsWeightSeq 2 counterexampleThmThreeFiveWeights :=
  isProbErasureDist_counterexampleThmThreeFive.isWeightSeq_probWeightSeq (by decide)
/-- Canonical dual `![(1, 0), (0, 2 / 5), (0, 1 / 5)]` of `counterexampleThmThreeFiveFrame`. -/
theorem canonDual_counterexampleThmThreeFive :
    canonDual ℝ counterexampleThmThreeFiveFrame =
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2 / 5], WithLp.toLp 2 ![0, 1 / 5]] := by
  set g : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2 / 5], WithLp.toLp 2 ![0, 1 / 5]]
  have hSg : ∀ i : Fin 3, TauCeti.frameOperator ℝ counterexampleThmThreeFiveFrame (g i) =
      counterexampleThmThreeFiveFrame i := fun i ↦ by
    ext k; rw [TauCeti.frameOperator_apply, Fin.sum_univ_three, counterexampleThmThreeFiveFrame]
    (fin_cases i <;> fin_cases k <;> simp [g, norm_sq_finTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]) <;> norm_num
  funext i; rw [canonDual_apply, ← hSg i]
  exact LinearMap.congr_fun (inverse_comp_frameOperator isFrame_counterexampleThmThreeFive) (g i)
/-- `‖F i‖ * ‖canonDual ℝ F i‖ = (q i)⁻¹` for `counterexampleThmThreeFiveFrame`. -/
theorem norm_mul_canonDual_counterexampleThmThreeFive (i : Fin 3) :
    ‖counterexampleThmThreeFiveFrame i‖ * ‖canonDual ℝ counterexampleThmThreeFiveFrame i‖ =
      (counterexampleThmThreeFiveWeights i)⁻¹ := by
  refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (inv_nonneg.mpr (isWeightSeq_counterexampleThmThreeFive.pos i).le)).mp ?_
  (fin_cases i <;>
    (rw [mul_pow, norm_sq_finTwo, norm_sq_finTwo, canonDual_counterexampleThmThreeFive,
      counterexampleThmThreeFiveFrame, counterexampleThmThreeFiveWeights_eq]; simp)); norm_num
/-- Identity `2 - ∑ i, (q i)⁻¹ ^ 2 = 8 / 25` for `counterexampleThmThreeFiveWeights`. -/
theorem sub_sum_inv_sq_pos_counterexampleThmThreeFive :
    (2 : ℝ) - ∑ i : Fin 3, (counterexampleThmThreeFiveWeights i)⁻¹ ^ 2 = 8 / 25 := by
  rw [Fin.sum_univ_three, counterexampleThmThreeFiveWeights_eq]; norm_num
/-- `counterexampleThmThreeFiveAltDual` is a dual frame of `counterexampleThmThreeFiveFrame`. -/
theorem isDualFrame_counterexampleThmThreeFiveAltDual :
    IsDualFrame ℝ counterexampleThmThreeFiveFrame counterexampleThmThreeFiveAltDual := by
  rw [isDualFrame_iff_synthesis_comp_analysis]
  refine ⟨isFrame_counterexampleThmThreeFive, LinearMap.ext fun x ↦ ?_⟩; ext k
  simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
    LinearMap.id_apply, Fin.sum_univ_three, counterexampleThmThreeFiveFrame,
    counterexampleThmThreeFiveAltDual, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  (fin_cases k <;> simp); ring
/-- At `m = 3`, `counterexampleThmThreeFiveAltDual` achieves `probErasureError = 1`. -/
theorem probErasureError_three_counterexampleThmThreeFiveAltDual :
    probErasureError ℝ counterexampleThmThreeFiveFrame counterexampleThmThreeFiveAltDual
      counterexampleThmThreeFiveWeights 3 = 1 := by
  set op := probErrorOp ℝ counterexampleThmThreeFiveFrame counterexampleThmThreeFiveAltDual
    counterexampleThmThreeFiveWeights Finset.univ
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) op = 1 := by
    refine (sq_eq_sq₀ (apply_nonneg _ _) zero_le_one).mp ?_
    dsimp [op]; rw [sq_frobenius_probErrorOp, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, counterexampleThmThreeFiveWeights_eq,
      counterexampleThmThreeFiveFrame, counterexampleThmThreeFiveAltDual,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      RCLike.re_to_real]; norm_num
  have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  refine le_antisymm (probErasureError_le _ _ _ (by simp) fun Λ hΛ ↦ ?_)
    (hfrob.symm.trans_le (le_probErasureError _ _ _ huniv))
  rw [Finset.eq_univ_of_card Λ (by simpa using hΛ), hfrob]
/-- Disproof of the literal global-infimum reading at `m = 3` (`≤ 1 < √(99 / 29)`). -/
theorem globalInfProbErasureError_three_lt_counterexampleThmThreeFive :
    globalInfProbErasureError ℝ counterexampleThmThreeFiveFrame
      counterexampleThmThreeFiveWeights 3 <
        Real.sqrt (3 + (Nat.choose 3 2 : ℝ) *
          ((2 : ℝ) - ∑ i : Fin 3, (counterexampleThmThreeFiveWeights i)⁻¹ ^ 2) /
            ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
              (counterexampleThmThreeFiveWeights i)⁻¹ *
                (counterexampleThmThreeFiveWeights j)⁻¹) := by
  set q := counterexampleThmThreeFiveWeights
  have hle : globalInfProbErasureError ℝ counterexampleThmThreeFiveFrame q 3 ≤ 1 := by
    rw [globalInfProbErasureError_def, ← probErasureError_three_counterexampleThmThreeFiveAltDual]
    refine csInf_le ⟨0, ?_⟩ ⟨counterexampleThmThreeFiveAltDual,
      isDualFrame_counterexampleThmThreeFiveAltDual, rfl⟩
    rintro _ ⟨H, _, rfl⟩; exact probErasureError_nonneg _ H _ 3
  have hden : ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹ = 58 / 25 := by
    simp only [q, Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      counterexampleThmThreeFiveWeights_eq]; norm_num
  have hrhs : Real.sqrt (3 + (Nat.choose 3 2 : ℝ) * ((2 : ℝ) - ∑ i : Fin 3, (q i)⁻¹ ^ 2) /
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, (q i)⁻¹ * (q j)⁻¹) = Real.sqrt (99 / 29) := by
    rw [sub_sum_inv_sq_pos_counterexampleThmThreeFive, hden]; congr 1; norm_num
  exact hle.trans_lt (hrhs ▸ ((Real.lt_sqrt zero_le_one).mpr (by norm_num)))
/-- Regular tetrahedron `4`-tight frame on `EuclideanSpace ℝ (Fin 3)`. -/
def tetrahedronFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
    WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]]
/-- Uniform erasure probabilities `1 / 4` on `Fin 4`. -/
def tetrahedronProbs : Fin 4 → ℝ := fun _ ↦ 1 / 4
/-- Associated uniform weight sequence `probWeightSeq 3 tetrahedronProbs` (`= 4 / 3`). -/
def tetrahedronWeights : Fin 4 → ℝ := probWeightSeq 3 tetrahedronProbs
private theorem tetrahedronWeights_apply (i : Fin 4) : tetrahedronWeights i = 4 / 3 := by
  rw [tetrahedronWeights, probWeightSeq_apply, tetrahedronProbs, Fintype.card_fin]; norm_num
/-- `tetrahedronFrame` is a `4`-tight frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isTight_tetrahedronFrame : IsTight ℝ 4 tetrahedronFrame := by
  rw [isTight_iff]; refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four, norm_sq_finThree, tetrahedronFrame]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]; ring
/-- `tetrahedronProbs` is a probabilistic erasure distribution on `Fin 4`. -/
theorem isProbErasureDist_tetrahedronProbs : IsProbErasureDist tetrahedronProbs := by
  simp only [isProbErasureDist_iff, Fin.sum_univ_four, tetrahedronProbs]
  exact ⟨fun _ ↦ by norm_num, by norm_num⟩
/-- `tetrahedronWeights` is a weight number sequence for dimension `3`. -/
theorem isWeightSeq_tetrahedronWeights : IsWeightSeq 3 tetrahedronWeights :=
  isProbErasureDist_tetrahedronProbs.isWeightSeq_probWeightSeq (by decide)
/-- Every `i : Fin 4` of `tetrahedronFrame` satisfies `‖F i‖ * ‖canonDual ℝ F i‖ = (q i)⁻¹`. -/
theorem norm_mul_canonDual_tetrahedronFrame (i : Fin 4) :
    ‖tetrahedronFrame i‖ * ‖canonDual ℝ tetrahedronFrame i‖ = (tetrahedronWeights i)⁻¹ := by
  have hdim : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hq : IsWeightSeq (finrank ℝ (EuclideanSpace ℝ (Fin 3))) tetrahedronWeights := by
    simpa using isWeightSeq_tetrahedronWeights
  have hc : ∀ j : Fin 4, tetrahedronWeights j * ‖tetrahedronFrame j‖ ^ 2 = 4 := fun j ↦ by
    rw [tetrahedronWeights_apply, norm_sq_finThree, tetrahedronFrame]
    fin_cases j <;> simp <;> norm_num
  exact (tight_weightSeq_const_eq hdim isTight_tetrahedronFrame hq hc).2 i
/-- Off-diagonal inner-product constancy (`= 1 / 9`) for `tetrahedronFrame` and `canonDual`. -/
theorem offDiag_const_tetrahedronFrame {i j : Fin 4} (hij : i ≠ j) :
    tetrahedronWeights i * tetrahedronWeights j *
      ⟪canonDual ℝ tetrahedronFrame i, canonDual ℝ tetrahedronFrame j⟫_ℝ *
        ⟪tetrahedronFrame j, tetrahedronFrame i⟫_ℝ = 1 / 9 := by
  rw [tetrahedronWeights_apply, tetrahedronWeights_apply,
    canonDual_apply_of_isTight isTight_tetrahedronFrame i,
    canonDual_apply_of_isTight isTight_tetrahedronFrame j,
    real_inner_smul_left, real_inner_smul_right, tetrahedronFrame]
  fin_cases i <;> fin_cases j <;> simp_all [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three] <;> norm_num
/-- Positivity `3 - ∑ i, (q i)⁻¹ ^ 2 = 3 / 4` for `tetrahedronWeights`. -/
theorem sub_sum_inv_sq_pos_tetrahedronWeights :
    (3 : ℝ) - ∑ i : Fin 4, (tetrahedronWeights i)⁻¹ ^ 2 = 3 / 4 := by
  simp only [Fin.sum_univ_four, tetrahedronWeights_apply]; norm_num
private theorem offDiag_sum_inv_tetrahedronWeights :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      (tetrahedronWeights i)⁻¹ * (tetrahedronWeights j)⁻¹ = 27 / 4 := by
  simp only [Fin.sum_univ_four, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    tetrahedronWeights_apply]; norm_num
/-- Exact `2`-erasure error `√(20 / 9)` of `tetrahedronFrame` and its canonical dual. -/
theorem probErasureError_two_canonDual_tetrahedronFrame :
    probErasureError ℝ tetrahedronFrame (canonDual ℝ tetrahedronFrame) tetrahedronWeights 2 =
      Real.sqrt (20 / 9) := by
  have hq : IsWeightSeq (finrank ℝ (EuclideanSpace ℝ (Fin 3))) tetrahedronWeights := by
    simpa using isWeightSeq_tetrahedronWeights
  have heq := probErasureError_eq_of_offDiag_const (by simp) hq
    (isDualFrame_canonDual isTight_tetrahedronFrame.isFrame) norm_mul_canonDual_tetrahedronFrame
    ⟨1 / 9, fun i j hij ↦ by simpa [mul_assoc] using offDiag_const_tetrahedronFrame hij⟩
    (by decide : 1 < 2) (by simp : 2 ≤ Fintype.card (Fin 4))
  rw [heq, finrank_euclideanSpace_fin]; push_cast
  rw [sub_sum_inv_sq_pos_tetrahedronWeights, offDiag_sum_inv_tetrahedronWeights]; congr 1; norm_num
/-- Disproof of the unscaled `Nat.choose m 2` equality at `m = 2` (`√(20 / 9) ≠ √(19 / 9)`). -/
theorem probErasureError_two_canonDual_tetrahedronFrame_ne :
    probErasureError ℝ tetrahedronFrame (canonDual ℝ tetrahedronFrame) tetrahedronWeights 2 ≠
      Real.sqrt (2 + (Nat.choose 2 2 : ℝ) *
        ((3 : ℝ) - ∑ i : Fin 4, (tetrahedronWeights i)⁻¹ ^ 2) /
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            (tetrahedronWeights i)⁻¹ * (tetrahedronWeights j)⁻¹) := by
  rw [probErasureError_two_canonDual_tetrahedronFrame, sub_sum_inv_sq_pos_tetrahedronWeights,
    offDiag_sum_inv_tetrahedronWeights,
    show Real.sqrt (2 + (Nat.choose 2 2 : ℝ) * (3 / 4) / (27 / 4)) = Real.sqrt (19 / 9) by
      congr 1; norm_num]
  exact ((Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (19 / 9 : ℝ) < 20 / 9))).ne'
end CounterexamplesThmThreeFive

end

end Papers.arxiv_2606_14002

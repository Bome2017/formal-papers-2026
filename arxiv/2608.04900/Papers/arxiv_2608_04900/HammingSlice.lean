

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongchan Lee, Ilmun Kim, "A Sharper
   Hoeffding Bound for Weighted Sums of Exchangeable Random Variables", arXiv:2608.04900,
   https://arxiv.org/abs/2608.04900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04900.GammaFactor
public import Papers.arxiv_2608_04900.HypergeometricMGF
public import TauCeti.Probability.Exchangeability.Family

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform Hamming-Slice Law, Hypergeometric Two-Level Identity, and Contrast Variance

This module formalizes the uniform `±1` Hamming-slice probability law on `Fin N → ℝ`, its finite
exchangeability, the two-level zero-sum Euclidean test vectors realizing centered hypergeometric
moment-generating functions on Hamming slices, the exact first- and second-order subset-membership
indicator and zero-sum linear contrast moments on Hamming slices, a general second-order MGF-to-
variance bound for bounded zero-mean random variables, and the parity maximization of the Hamming-
slice contrast variance factor.

## Main declarations

* **Uniform `±1` Hamming-slice law and exchangeability**:
  `Papers.arxiv_2608_04900.sliceSignVec`, `Papers.arxiv_2608_04900.sliceSignVec_def`,
  `Papers.arxiv_2608_04900.sliceSignVec_apply`, `Papers.arxiv_2608_04900.sliceSignVec_injective`,
  `Papers.arxiv_2608_04900.sliceSignVec_mem_Icc`, `Papers.arxiv_2608_04900.sum_sliceSignVec`,
  `Papers.arxiv_2608_04900.sampleMean_sliceSignVec`,
  `Papers.arxiv_2608_04900.sum_mul_sliceSignVec_of_sum_eq_zero`,
  `Papers.arxiv_2608_04900.hammingSliceFinset`, `Papers.arxiv_2608_04900.hammingSliceFinset_def`,
  `mem_hammingSliceFinset_iff`, `card_hammingSliceFinset`,
  `nonempty_hammingSliceFinset`, `hammingSliceMeasure`,
  `Papers.arxiv_2608_04900.hammingSliceMeasure_def`,
  `Papers.arxiv_2608_04900.isProbabilityMeasure_hammingSliceMeasure`,
  `Papers.arxiv_2608_04900.ae_mem_hammingSliceFinset`,
  `Papers.arxiv_2608_04900.ae_coord_mem_Icc_hammingSliceMeasure`,
  `Papers.arxiv_2608_04900.integrable_hammingSliceMeasure`,
  `Papers.arxiv_2608_04900.integral_hammingSliceMeasure_eq`,
  `Papers.arxiv_2608_04900.map_perm_hammingSliceMeasure`,
  `Papers.arxiv_2608_04900.exchangeableFamily_hammingSliceMeasure`.
* **Two-level zero-sum test vectors and hypergeometric MGF identity**:
  `Papers.arxiv_2608_04900.twoLevelZeroSumVec`, `Papers.arxiv_2608_04900.twoLevelZeroSumVec_def`,
  `Papers.arxiv_2608_04900.twoLevelZeroSumVec_ofLp`,
  `Papers.arxiv_2608_04900.sum_twoLevelZeroSumVec_eq_zero`,
  `Papers.arxiv_2608_04900.projOnesOrth_twoLevelZeroSumVec`,
  `Papers.arxiv_2608_04900.norm_twoLevelZeroSumVec_sq`,
  `Papers.arxiv_2608_04900.mgf_hammingSliceMeasure_twoLevelZeroSumVec`.
* **Hamming-slice indicator moments, covariances, and zero-sum contrast variance**:
  `Papers.arxiv_2608_04900.card_powersetCard_filter_mem_div_choose`,
  `Papers.arxiv_2608_04900.card_powersetCard_filter_mem_pair_div_choose`,
  `Papers.arxiv_2608_04900.hammingSlice_indicator_mean`,
  `Papers.arxiv_2608_04900.hammingSlice_indicator_var`,
  `Papers.arxiv_2608_04900.hammingSlice_indicator_cov`,
  `Papers.arxiv_2608_04900.integral_hammingSliceMeasure_linear_eq_zero`,
  `Papers.arxiv_2608_04900.integral_sq_hammingSliceMeasure_linear`.
* **Second-order MGF-to-variance lemma and parity maximization**:
  `Papers.arxiv_2608_04900.integral_sq_le_of_mgf_exp_le`,
  `Papers.arxiv_2608_04900.sliceVarFactor`, `Papers.arxiv_2608_04900.sliceVarFactor_def`,
  `Papers.arxiv_2608_04900.sliceVarFactor_le_div_two`,
  `Papers.arxiv_2608_04900.sliceVarFactor_div_two_of_even`,
  `Papers.arxiv_2608_04900.sliceVarFactor_div_two_of_odd`.

## Source correspondence

* `Revision1/Arxiv/Arxiv.tex`:
  - `\label{sec:proof-main}` (lines 249–266, Hamming-slice sign vectors and subset-sum reduction):
    `sliceSignVec`, `sum_mul_sliceSignVec_of_sum_eq_zero`, `hammingSliceFinset`,
    `hammingSliceMeasure`, `integral_hammingSliceMeasure_eq`.
  - `\label{remark}` and verification lines 425–439 (two-level zero-sum test vector attaining the
    centered hypergeometric MGF): `twoLevelZeroSumVec`, `sum_twoLevelZeroSumVec_eq_zero`,
    `projOnesOrth_twoLevelZeroSumVec`, `norm_twoLevelZeroSumVec_sq`,
    `mgf_hammingSliceMeasure_twoLevelZeroSumVec`.
  - `\label{prop:lower-bound}` and `\label{app:proof-lower}` (lines 171–185 and 627–657,
    exchangeable Hamming-slice admissibility, indicator variance/covariance formulas, contrast
    variance, second-order MGF lower bound, and `⌊N / 2⌋` maximization):
    `exchangeableFamily_hammingSliceMeasure`, `hammingSlice_indicator_mean`,
    `hammingSlice_indicator_var`, `hammingSlice_indicator_cov`,
    `integral_hammingSliceMeasure_linear_eq_zero`, `integral_sq_hammingSliceMeasure_linear`,
    `integral_sq_le_of_mgf_exp_le`, `sliceVarFactor`, `sliceVarFactor_le_div_two`,
    `sliceVarFactor_div_two_of_even`, `sliceVarFactor_div_two_of_odd`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2608_04900

/-! ### 1. Uniform `±1` Hamming-Slice Law on `Fin N → ℝ` and Exchangeability -/

/-- The `±1` sign vector on `Fin N` taking value `1` on `S` and `-1` outside `S`. -/
def sliceSignVec {N : ℕ} (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i ↦ if i ∈ S then 1 else -1

/-- Explicit definition of `sliceSignVec`. -/
theorem sliceSignVec_def {N : ℕ} (S : Finset (Fin N)) :
    sliceSignVec S = fun i ↦ if i ∈ S then 1 else -1 := rfl

/-- Coordinate evaluation of `sliceSignVec S` at `i : Fin N`. -/
@[simp, grind =]
theorem sliceSignVec_apply {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    sliceSignVec S i = if i ∈ S then 1 else -1 := rfl

/-- Distinct subsets of `Fin N` produce distinct `±1` sign vectors. -/
theorem sliceSignVec_injective {N : ℕ} :
    Function.Injective (sliceSignVec (N := N)) := by
  intro S T hST
  ext i
  have hi := congr_fun hST i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp [hS, hT]
  · simp only [sliceSignVec_apply, hS, hT, ↓reduceIte] at hi
    norm_num at hi
  · simp only [sliceSignVec_apply, hS, hT, ↓reduceIte] at hi
    norm_num at hi
  · simp [hS, hT]

/-- Every coordinate of `sliceSignVec S` lies in `Set.Icc (-1) 1`. -/
theorem sliceSignVec_mem_Icc {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    sliceSignVec S i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [sliceSignVec_apply]
  split_ifs <;> norm_num

/-- The sum of all coordinates of `sliceSignVec S` equals `2 * #S - N`. -/
theorem sum_sliceSignVec {N : ℕ} (S : Finset (Fin N)) :
    ∑ i : Fin N, sliceSignVec S i = 2 * (#S : ℝ) - (N : ℝ) := by
  have hterm : ∀ i : Fin N, sliceSignVec S i = (if i ∈ S then (2 : ℝ) else 0) - 1 := by
    intro i
    rw [sliceSignVec_apply]
    split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `1 ≤ N` and a subset `S ⊆ Fin N` of size `#S = k`, the empirical mean of `sliceSignVec S`
equals `(2 * k - N) / N`. -/
theorem sampleMean_sliceSignVec {N k : ℕ} (hN : 1 ≤ N) {S : Finset (Fin N)} (hS : #S = k) :
    sampleMean (sliceSignVec S) = (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleMean_def, sum_sliceSignVec, hS, eq_div_iff hN0]
  field_simp [hN0]

/-- For a zero-sum tuple `a : Fin N → ℝ`, its inner product with `sliceSignVec S` equals twice the
partial sum of `a` over `S`. -/
theorem sum_mul_sliceSignVec_of_sum_eq_zero {N : ℕ} {a : Fin N → ℝ}
    (ha : ∑ i : Fin N, a i = 0) (S : Finset (Fin N)) :
    ∑ i : Fin N, a i * sliceSignVec S i = 2 * ∑ i ∈ S, a i := by
  have hterm : ∀ i : Fin N, a i * sliceSignVec S i = (if i ∈ S then 2 * a i else 0) - a i := by
    intro i
    rw [sliceSignVec_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ha, sub_zero,
    ← Finset.mul_sum]

/-- The `k`-th `±1` Hamming slice in `Fin N → ℝ`, consisting of all `±1` vectors with exactly `k`
coordinates equal to `+1`. -/
def hammingSliceFinset (N k : ℕ) : Finset (Fin N → ℝ) :=
  ((Finset.univ : Finset (Fin N)).powersetCard k).map ⟨sliceSignVec, sliceSignVec_injective⟩

/-- Explicit definition of `hammingSliceFinset`. -/
theorem hammingSliceFinset_def (N k : ℕ) :
    hammingSliceFinset N k =
      ((Finset.univ : Finset (Fin N)).powersetCard k).map ⟨sliceSignVec, sliceSignVec_injective⟩ :=
  rfl

/-- Membership characterization for `hammingSliceFinset N k`. -/
@[simp, grind =]
theorem mem_hammingSliceFinset_iff {N k : ℕ} {x : Fin N → ℝ} :
    x ∈ hammingSliceFinset N k ↔ ∃ S : Finset (Fin N), #S = k ∧ sliceSignVec S = x := by
  rw [hammingSliceFinset_def, Finset.mem_map]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Function.Embedding.coeFn_mk]

/-- The cardinality of `hammingSliceFinset N k` is `N.choose k`. -/
@[simp]
theorem card_hammingSliceFinset (N k : ℕ) :
    #(hammingSliceFinset N k) = N.choose k := by
  rw [hammingSliceFinset_def, Finset.card_map, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Whenever `k ≤ N`, the `k`-th Hamming slice `hammingSliceFinset N k` is nonempty. -/
theorem nonempty_hammingSliceFinset {N k : ℕ} (hk : k ≤ N) :
    (hammingSliceFinset N k).Nonempty := by
  rw [← Finset.card_pos, card_hammingSliceFinset]
  exact Nat.choose_pos hk

/-- The uniform probability measure on the `k`-th `±1` Hamming slice in `Fin N → ℝ` (defaulting to
the zero measure when `N < k`). -/
def hammingSliceMeasure (N k : ℕ) : Measure (Fin N → ℝ) :=
  uniformOn (hammingSliceFinset N k : Set (Fin N → ℝ))

/-- Explicit definition of `hammingSliceMeasure`. -/
theorem hammingSliceMeasure_def (N k : ℕ) :
    hammingSliceMeasure N k = uniformOn (hammingSliceFinset N k : Set (Fin N → ℝ)) :=
  rfl

/-- For `k ≤ N`, `hammingSliceMeasure N k` is a probability measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_hammingSliceMeasure {N k : ℕ} (hk : k ≤ N) :
    IsProbabilityMeasure (hammingSliceMeasure N k) := by
  rw [hammingSliceMeasure_def]
  exact isProbabilityMeasure_uniformOn (hammingSliceFinset N k).finite_toSet
    (Finset.coe_nonempty.mpr (nonempty_hammingSliceFinset hk))

/-- For `k ≤ N`, a random vector drawn from `hammingSliceMeasure N k` almost surely belongs to
`hammingSliceFinset N k`. -/
theorem ae_mem_hammingSliceFinset {N k : ℕ} (hk : k ≤ N) :
    ∀ᵐ x ∂hammingSliceMeasure N k, x ∈ hammingSliceFinset N k := by
  let _ : IsProbabilityMeasure (hammingSliceMeasure N k) :=
    isProbabilityMeasure_hammingSliceMeasure hk
  rw [ae_iff]
  change hammingSliceMeasure N k (hammingSliceFinset N k : Set (Fin N → ℝ))ᶜ = 0
  rw [prob_compl_eq_zero_iff (hammingSliceFinset N k).measurableSet, hammingSliceMeasure_def,
    uniformOn_self (hammingSliceFinset N k).finite_toSet
      (Finset.coe_nonempty.mpr (nonempty_hammingSliceFinset hk))]

/-- For `k ≤ N`, every coordinate under `hammingSliceMeasure N k` takes values in `[-1, 1]` almost
surely. -/
theorem ae_coord_mem_Icc_hammingSliceMeasure {N k : ℕ} (hk : k ≤ N) (i : Fin N) :
    ∀ᵐ x ∂hammingSliceMeasure N k, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_mem_hammingSliceFinset hk] with x hx
  obtain ⟨S, _, rfl⟩ := mem_hammingSliceFinset_iff.mp hx
  exact sliceSignVec_mem_Icc S i

/-- Every real-valued function on `Fin N → ℝ` is integrable with respect to
`hammingSliceMeasure N k`. -/
theorem integrable_hammingSliceMeasure (N k : ℕ) (g : (Fin N → ℝ) → ℝ) :
    Integrable g (hammingSliceMeasure N k) := by
  rw [hammingSliceMeasure_def]
  exact Finset.integrable_uniformOn_finset (hammingSliceFinset N k) g

/-- Expectation under `hammingSliceMeasure N k` equals the normalized sum of `g (sliceSignVec S)`
over all `k`-element subsets `S` of `Fin N`. -/
theorem integral_hammingSliceMeasure_eq (N k : ℕ) (g : (Fin N → ℝ) → ℝ) :
    ∫ x, g x ∂hammingSliceMeasure N k =
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, g (sliceSignVec S)) /
        (N.choose k : ℝ) := by
  rw [hammingSliceMeasure_def, Finset.integral_uniformOn_finset, card_hammingSliceFinset,
    hammingSliceFinset_def, Finset.sum_map, smul_eq_mul, inv_mul_eq_div]
  rfl

private lemma mapsTo_perm_hammingSliceFinset (N k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Set.MapsTo (fun (x : Fin N → ℝ) (i : Fin N) ↦ x (σ i))
      (hammingSliceFinset N k : Set (Fin N → ℝ))
      (hammingSliceFinset N k : Set (Fin N → ℝ)) := by
  intro x hx
  rw [Finset.mem_coe, mem_hammingSliceFinset_iff] at hx ⊢
  obtain ⟨S, hS, rfl⟩ := hx
  refine ⟨S.map σ.symm.toEmbedding, by simp [hS], ?_⟩
  ext i
  simp only [sliceSignVec_apply, Finset.mem_map, Function.Embedding.coeFn_mk]
  have hmem : (∃ a ∈ S, σ.symm a = i) ↔ σ i ∈ S := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hi
      exact ⟨σ i, hi, σ.symm_apply_apply i⟩
  by_cases hi : σ i ∈ S <;> simp [hmem, hi]

/-- Reindexing coordinates by any permutation `σ : Equiv.Perm (Fin N)` preserves
`hammingSliceMeasure N k`. -/
theorem map_perm_hammingSliceMeasure (N k : ℕ) (σ : Equiv.Perm (Fin N)) :
    (hammingSliceMeasure N k).map (fun x i ↦ x (σ i)) = hammingSliceMeasure N k := by
  rw [hammingSliceMeasure_def]
  refine Set.BijOn.map_uniformOn ⟨mapsTo_perm_hammingSliceFinset N k σ, ?_, ?_⟩
  · intro x _ y _ hxy
    ext i
    have hi := congr_fun hxy (σ.symm i)
    simpa using hi
  · intro y hy
    refine ⟨fun i ↦ y (σ.symm i), mapsTo_perm_hammingSliceFinset N k σ.symm hy, ?_⟩
    ext i
    simp

/-- The coordinate family on `Fin N → ℝ` is exchangeable under `hammingSliceMeasure N k` for all
`N` and `k`. -/
theorem exchangeableFamily_hammingSliceMeasure (N k : ℕ) :
    TauCeti.Probability.ExchangeableFamily (hammingSliceMeasure N k)
      (fun i (x : Fin N → ℝ) ↦ x i) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m u v hu hv ↦ ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair v u hv hu
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  have hcomp : (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (u j)) =
      (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (v j)) ∘
        (fun (x : Fin N → ℝ) (i : Fin N) ↦ x (σ i)) := by
    ext x j
    simp [hσ j]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_perm_hammingSliceMeasure]

/-! ### 2. Two-Level Zero-Sum Test Vector and Hypergeometric MGF Identity -/

/-- The two-level zero-sum Euclidean vector associated with a subset `A ⊆ Fin N` and scale `t : ℝ`,
taking value `((N - #A) / (2 * N)) * t` on `A` and `-(#A / (2 * N)) * t` outside `A`. -/
def twoLevelZeroSumVec {N : ℕ} (A : Finset (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦
    if i ∈ A then (((N : ℝ) - (#A : ℝ)) / (2 * (N : ℝ))) * t
    else -((#A : ℝ) / (2 * (N : ℝ))) * t)

/-- Explicit definition of `twoLevelZeroSumVec`. -/
theorem twoLevelZeroSumVec_def {N : ℕ} (A : Finset (Fin N)) (t : ℝ) :
    twoLevelZeroSumVec A t =
      WithLp.toLp 2 (fun i : Fin N ↦
        if i ∈ A then (((N : ℝ) - (#A : ℝ)) / (2 * (N : ℝ))) * t
        else -((#A : ℝ) / (2 * (N : ℝ))) * t) := rfl

/-- Coordinate evaluation of `twoLevelZeroSumVec A t` at `i : Fin N`. -/
@[simp, grind =]
theorem twoLevelZeroSumVec_ofLp {N : ℕ} (A : Finset (Fin N)) (t : ℝ) (i : Fin N) :
    (twoLevelZeroSumVec A t).ofLp i =
      if i ∈ A then (((N : ℝ) - (#A : ℝ)) / (2 * (N : ℝ))) * t
      else -((#A : ℝ) / (2 * (N : ℝ))) * t := rfl

private lemma twoLevelZeroSumVec_ofLp_eq_sub {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin N)) (t : ℝ)
    (i : Fin N) :
    (twoLevelZeroSumVec A t).ofLp i =
      (if i ∈ A then t / 2 else 0) - ((#A : ℝ) / (2 * (N : ℝ))) * t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoLevelZeroSumVec_ofLp]
  split_ifs
  · field_simp [hN0]
  · ring

/-- For `1 ≤ N`, the coordinates of `twoLevelZeroSumVec A t` sum to zero. -/
theorem sum_twoLevelZeroSumVec_eq_zero {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin N)) (t : ℝ) :
    ∑ i : Fin N, (twoLevelZeroSumVec A t).ofLp i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [twoLevelZeroSumVec_ofLp_eq_sub hN A t, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- For `1 ≤ N`, `twoLevelZeroSumVec A t` is fixed by the centering orthogonal projection
`projOnesOrth`. -/
theorem projOnesOrth_twoLevelZeroSumVec {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin N)) (t : ℝ) :
    projOnesOrth (twoLevelZeroSumVec A t) = twoLevelZeroSumVec A t :=
  (projOnesOrth_eq_self_iff hN).mpr (sum_twoLevelZeroSumVec_eq_zero hN A t)

/-- For `1 ≤ N` and `#A ≤ N`, the squared Euclidean norm of `twoLevelZeroSumVec A t` equals
`(#A * (N - #A) / (4 * N)) * t ^ 2`. -/
theorem norm_twoLevelZeroSumVec_sq {N : ℕ} (hN : 1 ≤ N) {A : Finset (Fin N)} (hA : #A ≤ N)
    (t : ℝ) :
    ‖twoLevelZeroSumVec A t‖ ^ 2 =
      ((#A : ℝ) * ((N : ℝ) - (#A : ℝ)) / (4 * (N : ℝ))) * t ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_sdiff (Finset.subset_univ A)]
  have h1 : ∑ i ∈ (Finset.univ : Finset (Fin N)) \ A, ((twoLevelZeroSumVec A t).ofLp i) ^ 2 =
      ((N : ℝ) - (#A : ℝ)) * (-((#A : ℝ) / (2 * (N : ℝ))) * t) ^ 2 := by
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin N)) \ A,
        ((twoLevelZeroSumVec A t).ofLp i) ^ 2 = (-((#A : ℝ) / (2 * (N : ℝ))) * t) ^ 2 := by
      intro i hi
      simp [(Finset.mem_sdiff.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hA]
  have h2 : ∑ i ∈ A, ((twoLevelZeroSumVec A t).ofLp i) ^ 2 =
      (#A : ℝ) * ((((N : ℝ) - (#A : ℝ)) / (2 * (N : ℝ))) * t) ^ 2 := by
    have hcongr : ∀ i ∈ A,
        ((twoLevelZeroSumVec A t).ofLp i) ^ 2 =
          ((((N : ℝ) - (#A : ℝ)) / (2 * (N : ℝ))) * t) ^ 2 := by
      intro i hi
      simp [hi]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  field_simp [hN0]
  ring

/-- Under `hammingSliceMeasure N k` (`1 ≤ N`, `k ≤ N`), the moment-generating function of the
centered linear statistic with weights `twoLevelZeroSumVec A t` (`#A = m`) equals
`exp (hypergeomCenteredCGF N k m t)`. -/
theorem mgf_hammingSliceMeasure_twoLevelZeroSumVec
    {N k m : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) {A : Finset (Fin N)} (hA : #A = m) (t : ℝ) :
    ∫ x, Real.exp (∑ i : Fin N, (twoLevelZeroSumVec A t).ofLp i * (x i - sampleMean x))
        ∂hammingSliceMeasure N k =
      Real.exp (hypergeomCenteredCGF N k m t) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero := sum_twoLevelZeroSumVec_eq_zero hN A t
  rw [integral_hammingSliceMeasure_eq]
  have hcongr : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Real.exp (∑ i : Fin N,
          (twoLevelZeroSumVec A t).ofLp i * (sliceSignVec S i - sampleMean (sliceSignVec S))) =
        Real.exp (t * ((#(S ∩ A) : ℝ) - (k : ℝ) * (m : ℝ) / (N : ℝ))) := by
    intro S hS
    have hSk : #S = k := (Finset.mem_powersetCard.mp hS).2
    congr 1
    have hcenter : ∑ i : Fin N,
        (twoLevelZeroSumVec A t).ofLp i * (sliceSignVec S i - sampleMean (sliceSignVec S)) =
        ∑ i : Fin N, (twoLevelZeroSumVec A t).ofLp i * sliceSignVec S i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
    rw [hcenter, sum_mul_sliceSignVec_of_sum_eq_zero hzero S]
    simp_rw [twoLevelZeroSumVec_ofLp_eq_sub hN A t, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.sum_const, hSk, hA, nsmul_eq_mul]
    field_simp [hN0]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_powersetCard_inter_div_eq_exp_hypergeomCenteredCGF hk hA t

/-! ### 3. Hamming-Slice Indicator Moments, Covariances, and Zero-Sum Contrast Variance -/

private lemma card_filter_powersetCard_perm {N k : ℕ} (σ : Equiv.Perm (Fin N))
    (P Q : Finset (Fin N) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ S : Finset (Fin N), P S ↔ Q (S.map σ.toEmbedding)) :
    #(((Finset.univ : Finset (Fin N)).powersetCard k).filter P) =
      #(((Finset.univ : Finset (Fin N)).powersetCard k).filter Q) := by
  refine Finset.card_nbij' (fun S ↦ S.map σ.toEmbedding) (fun S ↦ S.map σ.symm.toEmbedding)
    ?_ ?_ (fun S _ ↦ by ext x; simp) (fun S _ ↦ by ext x; simp)
  · intro S hS
    obtain ⟨hSc, hPS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hSc).2]⟩, (hPQ S).mp hPS⟩
  · intro S hS
    obtain ⟨hSc, hQS⟩ := Finset.mem_filter.mp hS
    have hmap : (S.map σ.symm.toEmbedding).map σ.toEmbedding = S := by ext x; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hSc).2]⟩,
      (hPQ _).mpr (hmap.symm ▸ hQS)⟩

private lemma card_powersetCard_filter_mem_eq (N k : ℕ) (i j : Fin N) :
    #(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ i ∈ S)) =
      #(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ j ∈ S)) :=
  card_filter_powersetCard_perm (Equiv.swap i j) _ _ fun S ↦ by
    rw [Finset.mem_map_equiv]
    simp

/-- For `1 ≤ N`, `k ≤ N`, and any coordinate `i : Fin N`, the proportion of `k`-element subsets of
`Fin N` containing `i` equals `k / N`. -/
theorem card_powersetCard_filter_mem_div_choose
    {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (i : Fin N) :
    (#(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ i ∈ S)) : ℝ) /
        (N.choose k : ℝ) =
      (k : ℝ) / (N : ℝ) := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard k
  have hdouble : N * #(P.filter (fun S ↦ i ∈ S)) = N.choose k * k := by
    have hL : ∑ j : Fin N, ∑ S ∈ P, (if j ∈ S then 1 else 0) = N * #(P.filter (fun S ↦ i ∈ S)) := by
      have hterm : ∀ j : Fin N, (∑ S ∈ P, if j ∈ S then 1 else 0) =
          #(P.filter (fun S ↦ i ∈ S)) := fun j ↦ by
        rw [Finset.sum_boole, Nat.cast_id]; exact card_powersetCard_filter_mem_eq N k j i
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hR : ∑ S ∈ P, ∑ j : Fin N, (if j ∈ S then 1 else 0) = N.choose k * k := by
      have hterm : ∀ S ∈ P, (∑ j : Fin N, if j ∈ S then 1 else 0) = k := fun S hS ↦ by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
          (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hL, Finset.sum_comm, hR]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose0 : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [div_eq_div_iff hchoose0 hN0]
  have hcast : (N : ℝ) * (#(P.filter (fun S ↦ i ∈ S)) : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast hdouble
  linarith

private lemma card_powersetCard_filter_mem_pair_eq (N k : ℕ) {i j u v : Fin N}
    (hij : i ≠ j) (huv : u ≠ v) :
    #(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ i ∈ S ∧ j ∈ S)) =
      #(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ u ∈ S ∧ v ∈ S)) := by
  have hinj1 : Function.Injective ![i, j] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hinj2 : Function.Injective ![u, v] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![i, j] ![u, v] hinj1 hinj2
  have hσi : σ i = u := hσ 0
  have hσj : σ j = v := hσ 1
  refine card_filter_powersetCard_perm σ _ _ fun S ↦ ?_
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, σ.symm_apply_eq.mpr hσi.symm,
    σ.symm_apply_eq.mpr hσj.symm]

/-- For `2 ≤ N`, `k ≤ N`, and distinct coordinates `i ≠ j` in `Fin N`, the proportion of
`k`-element subsets of `Fin N` containing both `i` and `j` equals
`k * (k - 1) / (N * (N - 1))`. -/
theorem card_powersetCard_filter_mem_pair_div_choose
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (#(((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S ↦ i ∈ S ∧ j ∈ S)) : ℝ) /
        (N.choose k : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard k
  let OP := (Finset.univ : Finset (Fin N)).offDiag
  have hdouble : (N * N - N) * #(P.filter (fun S ↦ i ∈ S ∧ j ∈ S)) =
      N.choose k * (k * k - k) := by
    have hL : ∑ p ∈ OP, ∑ S ∈ P, (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
        (N * N - N) * #(P.filter (fun S ↦ i ∈ S ∧ j ∈ S)) := by
      have hterm : ∀ p ∈ OP, (∑ S ∈ P, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
          #(P.filter (fun S ↦ i ∈ S ∧ j ∈ S)) := fun p hp ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        exact (card_powersetCard_filter_mem_pair_eq N k hij (Finset.mem_offDiag.mp hp).2.2).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hR : ∑ S ∈ P, ∑ p ∈ OP, (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
        N.choose k * (k * k - k) := by
      have hterm : ∀ S ∈ P, (∑ p ∈ OP, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) = k * k - k := by
        intro S hS
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : OP.filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) = S.offDiag := by
          ext p; simp only [OP, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
          tauto
        rw [hfilt, Finset.offDiag_card, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hL, Finset.sum_comm, hR]
  have hNcast : ((N * N - N : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self N), Nat.cast_mul]; ring
  have hkcast : ((k * k - k : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul]; ring
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden0 : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hchoose0 : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [div_eq_div_iff hchoose0 hden0]
  have hcast : ((N * N - N : ℕ) : ℝ) * (#(P.filter (fun S ↦ i ∈ S ∧ j ∈ S)) : ℝ) =
      (N.choose k : ℝ) * ((k * k - k : ℕ) : ℝ) := by exact_mod_cast hdouble
  rw [hNcast, hkcast] at hcast
  linarith

private lemma sliceSignVec_indicator_eq {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    (sliceSignVec S i + 1) / 2 = if i ∈ S then 1 else 0 := by
  rw [sliceSignVec_apply]
  split_ifs <;> norm_num

/-- Under `hammingSliceMeasure N k` (`1 ≤ N`, `k ≤ N`), the `{0, 1}` membership indicator
`(x i + 1) / 2` has expectation `k / N`. -/
theorem hammingSlice_indicator_mean {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (i : Fin N) :
    ∫ x, (x i + 1) / 2 ∂hammingSliceMeasure N k = (k : ℝ) / (N : ℝ) := by
  rw [integral_hammingSliceMeasure_eq]
  simp_rw [sliceSignVec_indicator_eq, Finset.sum_boole]
  exact card_powersetCard_filter_mem_div_choose hN hk i

/-- Under `hammingSliceMeasure N k` (`1 ≤ N`, `k ≤ N`), the `{0, 1}` membership indicator
`(x i + 1) / 2` has variance `k * (N - k) / N ^ 2`. -/
theorem hammingSlice_indicator_var {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (i : Fin N) :
    ∫ x, ((x i + 1) / 2 - (k : ℝ) / (N : ℝ)) ^ 2 ∂hammingSliceMeasure N k =
      (k : ℝ) * ((N : ℝ) - (k : ℝ)) / (N : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose0 : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  set p : ℝ := (k : ℝ) / (N : ℝ)
  rw [integral_hammingSliceMeasure_eq]
  have hterm : ∀ S : Finset (Fin N), ((sliceSignVec S i + 1) / 2 - p) ^ 2 =
      (1 - 2 * p) * (if i ∈ S then (1 : ℝ) else 0) + p ^ 2 := fun S ↦ by
    rw [sliceSignVec_indicator_eq]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_assoc]
  rw [card_powersetCard_filter_mem_div_choose hN hk i, mul_div_cancel₀ _ hchoose0]
  dsimp [p]; field_simp [hN0]; ring

/-- Under `hammingSliceMeasure N k` (`2 ≤ N`, `k ≤ N`), distinct `{0, 1}` membership indicators
`(x i + 1) / 2` and `(x j + 1) / 2` (`i ≠ j`) have covariance
`-(k * (N - k)) / (N ^ 2 * (N - 1))`. -/
theorem hammingSlice_indicator_cov
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {i j : Fin N} (hij : i ≠ j) :
    ∫ x, ((x i + 1) / 2 - (k : ℝ) / (N : ℝ)) * ((x j + 1) / 2 - (k : ℝ) / (N : ℝ))
        ∂hammingSliceMeasure N k =
      -((k : ℝ) * ((N : ℝ) - (k : ℝ))) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hchoose0 : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  set p : ℝ := (k : ℝ) / (N : ℝ)
  rw [integral_hammingSliceMeasure_eq]
  have hterm : ∀ S : Finset (Fin N),
      ((sliceSignVec S i + 1) / 2 - p) * ((sliceSignVec S j + 1) / 2 - p) =
        (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) - p * (if i ∈ S then (1 : ℝ) else 0) -
          p * (if j ∈ S then (1 : ℝ) else 0) + p ^ 2 := fun S ↦ by
    rw [sliceSignVec_indicator_eq, sliceSignVec_indicator_eq]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, and_self, and_false,
      false_and, ↓reduceIte] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, sub_div, mul_div_assoc]
  rw [card_powersetCard_filter_mem_pair_div_choose hN hk hij,
    card_powersetCard_filter_mem_div_choose hN1 hk i,
    card_powersetCard_filter_mem_div_choose hN1 hk j, mul_div_cancel₀ _ hchoose0]
  dsimp [p]; field_simp [hN0, hNm1]; ring

/-- For `k ≤ N` and a zero-sum Euclidean vector `a`, the linear contrast `∑ i, a_i x_i` has mean
zero under `hammingSliceMeasure N k`. -/
theorem integral_hammingSliceMeasure_linear_eq_zero
    {N k : ℕ} (hk : k ≤ N) {a : EuclideanSpace ℝ (Fin N)} (ha : ∑ i : Fin N, a.ofLp i = 0) :
    ∫ x, (∑ i : Fin N, a.ofLp i * x i) ∂hammingSliceMeasure N k = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let _ : IsProbabilityMeasure (hammingSliceMeasure N k) :=
      isProbabilityMeasure_hammingSliceMeasure hk
    rw [integral_finsetSum _ fun i _ ↦ integrable_hammingSliceMeasure N k _]
    have hcoord : ∀ i : Fin N, ∫ x, a.ofLp i * x i ∂hammingSliceMeasure N k =
        a.ofLp i * (2 * ((k : ℝ) / (N : ℝ)) - 1) := fun i ↦ by
      have hx : (fun x : Fin N → ℝ ↦ x i) = fun x ↦ 2 * ((x i + 1) / 2) - 1 := by ext x; ring
      rw [integral_const_mul, hx,
        integral_sub (integrable_hammingSliceMeasure N k _) (integrable_const 1),
        integral_const_mul, hammingSlice_indicator_mean hN hk i, integral_const, probReal_univ,
        one_smul]
    simp_rw [hcoord, ← Finset.sum_mul, ha, zero_mul]

/-- For `2 ≤ N`, `k ≤ N`, and a zero-sum Euclidean vector `a`, the second moment (variance) of the
linear contrast `∑ i, a_i x_i` under `hammingSliceMeasure N k` equals
`(4 * k * (N - k) / (N * (N - 1))) * ‖a‖ ^ 2`. -/
theorem integral_sq_hammingSliceMeasure_linear
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {a : EuclideanSpace ℝ (Fin N)}
    (ha : ∑ i : Fin N, a.ofLp i = 0) :
    ∫ x, (∑ i : Fin N, a.ofLp i * x i) ^ 2 ∂hammingSliceMeasure N k =
      (4 * (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * ‖a‖ ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  let d : (Fin N → ℝ) → Fin N → ℝ := fun x i ↦ (x i + 1) / 2 - (k : ℝ) / (N : ℝ)
  have hlin : ∀ x : Fin N → ℝ, (∑ i : Fin N, a.ofLp i * x i) ^ 2 =
      4 * ∑ i : Fin N, ∑ j : Fin N, (a.ofLp i * a.ofLp j) * (d x i * d x j) := fun x ↦ by
    have hrew : ∑ i : Fin N, a.ofLp i * x i = 2 * ∑ i : Fin N, a.ofLp i * d x i := by
      have hterm : ∀ i : Fin N,
          a.ofLp i * x i = 2 * (a.ofLp i * d x i) + a.ofLp i * (2 * ((k : ℝ) / (N : ℝ)) - 1) :=
        fun i ↦ by dsimp [d]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha, zero_mul,
        add_zero]
    rw [hrew, mul_pow, sq (∑ i : Fin N, a.ofLp i * d x i), Finset.sum_mul_sum]
    norm_num
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hlin]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_hammingSliceMeasure N k _]
  have hrow : ∀ i : Fin N,
      ∫ x, (∑ j : Fin N, (a.ofLp i * a.ofLp j) * (d x i * d x j)) ∂hammingSliceMeasure N k =
        (a.ofLp i) ^ 2 * ((k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ integrable_hammingSliceMeasure N k _,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ x, (a.ofLp i * a.ofLp i) * (d x i * d x i) ∂hammingSliceMeasure N k =
        (a.ofLp i) ^ 2 * ((k : ℝ) * ((N : ℝ) - (k : ℝ)) / (N : ℝ) ^ 2) := by
      simp_rw [← sq]; rw [integral_const_mul, hammingSlice_indicator_var hN1 hk i]
    have hoff : ∀ j ∈ Finset.univ.erase i,
        ∫ x, (a.ofLp i * a.ofLp j) * (d x i * d x j) ∂hammingSliceMeasure N k =
          (a.ofLp i * a.ofLp j) *
            (-((k : ℝ) * ((N : ℝ) - (k : ℝ))) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) := fun j hj ↦ by
      rw [integral_const_mul, hammingSlice_indicator_cov hN hk (Finset.ne_of_mem_erase hj).symm]
    have herase_sum : ∑ j ∈ Finset.univ.erase i, a.ofLp j = -a.ofLp i := by
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ a.ofLp j) (Finset.mem_univ i)
      linarith
    rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.sum_mul, ← Finset.mul_sum, herase_sum]
    field_simp [hN0, hNm1]
    ring
  simp_rw [hrow, ← Finset.sum_mul, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  ring

/-! ### 4. Second-Order MGF-to-Variance Lemma and Parity Slice Maximization -/

private lemma cubic_taylor_le_exp (u : ℝ) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  let q : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  let q₁ : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  let q₂ : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t)
  have hq₂_nonneg : ∀ t : ℝ, 0 ≤ q₂ t := fun t ↦ by
    dsimp [q₂]
    linarith [Real.add_one_le_exp t]
  have hd_q₁ : ∀ t : ℝ, HasDerivAt q₁ (q₂ t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact h1.fun_add h2
    exact (Real.hasDerivAt_exp t).fun_sub hpoly
  have hd_q : ∀ t : ℝ, HasDerivAt q (q₁ t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2 + s ^ 3 / 6)
        (1 + t + t ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t :=
        ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
      exact (h1.fun_add h2).fun_add h3
    exact (Real.hasDerivAt_exp t).fun_sub hpoly
  have hmono_q₁ : Monotone q₁ := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hd_q₁ t).differentiableAt) fun t ↦ ?_
    rw [(hd_q₁ t).deriv]
    exact hq₂_nonneg t
  have hq₁_zero : q₁ 0 = 0 := by norm_num [q₁]
  have hq_zero : q 0 = 0 := by norm_num [q]
  have hq_nonneg : 0 ≤ q u := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn q (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ ↦ (hd_q t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hd_q t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hd_q t).deriv, ← hq₁_zero]
        exact hmono_q₁ (interior_subset ht)
      rw [← hq_zero]
      exact hmono (Set.mem_Ici.mpr le_rfl) hu hu
    · have hanti : AntitoneOn q (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ ↦ (hd_q t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hd_q t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hd_q t).deriv, ← hq₁_zero]
        exact hmono_q₁ (interior_subset ht)
      rw [← hq_zero]
      exact hanti hu (Set.mem_Iic.mpr le_rfl) hu
  dsimp [q] at hq_nonneg
  linarith

/-- If an almost surely bounded zero-mean random variable `Y` on a probability space satisfies the
sub-Gaussian moment-generating function bound
`∫ ω, Real.exp (lam * Y ω) ∂μ ≤ Real.exp (lam ^ 2 / 2 * V)` for all `lam : ℝ`, then its second
moment satisfies `∫ ω, (Y ω) ^ 2 ∂μ ≤ V`. -/
theorem integral_sq_le_of_mgf_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {B V : ℝ}
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY_bound : ∀ᵐ ω ∂μ, |Y ω| ≤ B)
    (hY_mean : ∫ ω, Y ω ∂μ = 0)
    (hmgf : ∀ lam : ℝ, ∫ ω, Real.exp (lam * Y ω) ∂μ ≤ Real.exp (lam ^ 2 / 2 * V)) :
    ∫ ω, (Y ω) ^ 2 ∂μ ≤ V := by
  obtain ⟨_, hB0⟩ := hY_bound.exists
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans hB0
  have hint_Y : Integrable Y μ := Integrable.of_bound hY_meas B (by
    filter_upwards [hY_bound] with ω hω; rwa [Real.norm_eq_abs])
  have hint_Y2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ := Integrable.of_bound (hY_meas.pow 2) (B ^ 2) (by
    filter_upwards [hY_bound] with ω hω
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hint_Y3 : Integrable (fun ω ↦ (Y ω) ^ 3) μ := Integrable.of_bound (hY_meas.pow 3) (B ^ 3) (by
    filter_upwards [hY_bound] with ω hω
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 3)
  have hint_exp : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * Y ω)) μ := fun lam ↦
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul lam))
      (Real.exp (|lam| * B)) (by
        filter_upwards [hY_bound] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        calc lam * Y ω ≤ |lam * Y ω| := le_abs_self _
          _ = |lam| * |Y ω| := abs_mul lam (Y ω)
          _ ≤ |lam| * B := mul_le_mul_of_nonneg_left hω (abs_nonneg lam))
  set S : ℝ := ∫ ω, (Y ω) ^ 2 ∂μ
  set C : ℝ := ∫ ω, (Y ω) ^ 3 ∂μ
  have hS_nonneg : 0 ≤ S := integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hone_side : ∀ lam : ℝ,
      1 + lam ^ 2 / 2 * S + lam ^ 3 / 6 * C ≤ Real.exp (lam ^ 2 / 2 * V) := by
    intro lam
    have hpoly_eq :
        (fun ω ↦ 1 + (lam * Y ω) + (lam * Y ω) ^ 2 / 2 + (lam * Y ω) ^ 3 / 6) =
          fun ω ↦ ((1 + lam * Y ω) + lam ^ 2 / 2 * (Y ω) ^ 2) + lam ^ 3 / 6 * (Y ω) ^ 3 := by
      ext ω
      ring
    have hint1 : Integrable (fun ω ↦ 1 + lam * Y ω) μ :=
      (integrable_const 1).add (hint_Y.const_mul lam)
    have hint12 : Integrable (fun ω ↦ (1 + lam * Y ω) + lam ^ 2 / 2 * (Y ω) ^ 2) μ :=
      hint1.add (hint_Y2.const_mul (lam ^ 2 / 2))
    have hint_poly :
        Integrable (fun ω ↦ 1 + (lam * Y ω) + (lam * Y ω) ^ 2 / 2 + (lam * Y ω) ^ 3 / 6) μ := by
      rw [hpoly_eq]
      exact hint12.add (hint_Y3.const_mul (lam ^ 3 / 6))
    have hle := (integral_mono hint_poly (hint_exp lam) fun ω ↦
      cubic_taylor_le_exp (lam * Y ω)).trans (hmgf lam)
    rw [hpoly_eq, integral_add hint12 (hint_Y3.const_mul _),
      integral_add hint1 (hint_Y2.const_mul _),
      integral_add (integrable_const 1) (hint_Y.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, hY_mean, mul_zero, add_zero] at hle
    exact hle
  have hquad : ∀ x : ℝ, 0 < x → 1 + x * S ≤ Real.exp (x * V) := by
    intro x hx
    let lam : ℝ := Real.sqrt (2 * x)
    have hlam2 : lam ^ 2 / 2 = x := by
      dsimp [lam]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hp := hone_side lam
    have hm := hone_side (-lam)
    have hneg_sq : (-lam) ^ 2 / 2 = lam ^ 2 / 2 := by ring
    have hneg_cube : (-lam) ^ 3 / 6 * C = -(lam ^ 3 / 6 * C) := by ring
    rw [hneg_sq, hneg_cube] at hm
    rw [hlam2] at hp hm
    linarith
  have hlin_step : ∀ x : ℝ, 0 < x → x * V < 1 → S - V ≤ x * (V * S) := by
    intro x hx hxV
    have h1m : 0 < 1 - x * V := by linarith
    have hexp_neg : 1 - x * V ≤ Real.exp (-(x * V)) := by
      linarith [Real.add_one_le_exp (-(x * V))]
    have hmul1 : (1 - x * V) * (1 + x * S) ≤ (1 - x * V) * Real.exp (x * V) :=
      mul_le_mul_of_nonneg_left (hquad x hx) h1m.le
    have hmul2 : (1 - x * V) * Real.exp (x * V) ≤ 1 := by
      calc (1 - x * V) * Real.exp (x * V)
          ≤ Real.exp (-(x * V)) * Real.exp (x * V) :=
            mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcomb : (1 - x * V) * (1 + x * S) ≤ 1 := hmul1.trans hmul2
    have hexpand : x * (S - V - x * (V * S)) ≤ 0 := by nlinarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hexpand hx)
  by_contra! hVS
  rcases le_or_gt V 0 with hV0 | hVpos
  · have h1 := hlin_step 1 zero_lt_one (by linarith)
    have hVS_nonpos : V * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hV0 hS_nonneg
    linarith
  · have hS_pos : 0 < S := hVpos.trans hVS
    have hVS_pos : 0 < V * S := mul_pos hVpos hS_pos
    let x : ℝ := min (1 / (2 * V)) ((S - V) / (2 * (V * S)))
    have hx_pos : 0 < x := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hxV : x * V < 1 := by
      have hx1 : x ≤ 1 / (2 * V) := min_le_left _ _
      calc x * V ≤ (1 / (2 * V)) * V := mul_le_mul_of_nonneg_right hx1 hVpos.le
        _ = 1 / 2 := by field_simp [hVpos.ne']
        _ < 1 := by norm_num
    have hxVS : x * (V * S) < S - V := by
      have hx2 : x ≤ (S - V) / (2 * (V * S)) := min_le_right _ _
      calc x * (V * S) ≤ ((S - V) / (2 * (V * S))) * (V * S) :=
            mul_le_mul_of_nonneg_right hx2 hVS_pos.le
        _ = (S - V) / 2 := by field_simp [hVS_pos.ne']
        _ < S - V := by linarith
    linarith [hlin_step x hx_pos hxV]

/-- The Hamming-slice zero-sum linear contrast variance factor
`4 * k * (N - k) / (N * (N - 1))`. -/
def sliceVarFactor (N k : ℕ) : ℝ :=
  4 * (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Explicit formula for `sliceVarFactor`. -/
theorem sliceVarFactor_def (N k : ℕ) :
    sliceVarFactor N k = 4 * (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) :=
  rfl

/-- For `2 ≤ N` and `1 ≤ k < N`, `sliceVarFactor N k` is maximized at `k = N / 2`. -/
theorem sliceVarFactor_le_div_two {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) :
    sliceVarFactor N k ≤ sliceVarFactor N (N / 2) := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [sliceVarFactor_def, sliceVarFactor_def, div_le_div_iff_of_pos_right hden_pos]
  set a : ℕ := k - 1
  set b : ℕ := N - 1 - k
  have hk_eq : (k : ℝ) = (a : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk1).symm
  have hNk_eq : (N : ℝ) - (k : ℝ) = (b : ℝ) + 1 := by
    rw [← Nat.cast_sub hkN.le]
    exact_mod_cast (show N - k = b + 1 by omega)
  have hN_eq : N = a + b + 2 := by omega
  rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : ((N / 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      exact_mod_cast (show N / 2 = m + 1 by omega)
    have hrem : (N : ℝ) - ((N / 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [← Nat.cast_sub (Nat.div_le_self N 2)]
      exact_mod_cast (show N - N / 2 = m + 1 by omega)
    have hab : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast (show a + b = 2 * m by omega)
    have hb_eq : (b : ℝ) = 2 * (m : ℝ) - (a : ℝ) := by linarith
    rw [hNk_eq, hk_eq, hrem, hdiv, hb_eq]
    have hdiff : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 1) -
        4 * ((a : ℝ) + 1) * (2 * (m : ℝ) - (a : ℝ) + 1) =
        4 * ((m : ℝ) - (a : ℝ)) ^ 2 := by ring
    have hsq : 0 ≤ 4 * ((m : ℝ) - (a : ℝ)) ^ 2 := by positivity
    linarith
  · have hdiv : ((N / 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      exact_mod_cast (show N / 2 = m + 1 by omega)
    have hrem : (N : ℝ) - ((N / 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by
      rw [← Nat.cast_sub (Nat.div_le_self N 2)]
      exact_mod_cast (show N - N / 2 = m + 2 by omega)
    have hab : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    have hb_eq : (b : ℝ) = 2 * (m : ℝ) + 1 - (a : ℝ) := by linarith
    rw [hNk_eq, hk_eq, hrem, hdiv, hb_eq]
    have hdiff : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) -
        4 * ((a : ℝ) + 1) * (2 * (m : ℝ) + 1 - (a : ℝ) + 1) =
        4 * (((a : ℝ) - (m : ℝ)) * ((a : ℝ) - ((m : ℝ) + 1))) := by ring
    have hnonneg : 0 ≤ ((a : ℝ) - (m : ℝ)) * ((a : ℝ) - ((m : ℝ) + 1)) := by
      rcases (by omega : a ≤ m ∨ m + 1 ≤ a) with ham | ham
      · have ham' : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have ham' : (m : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ham
        exact mul_nonneg (by linarith) (by linarith)
    linarith

/-- For even `N ≥ 2`, `sliceVarFactor N (N / 2)` equals `N / (N - 1)`. -/
theorem sliceVarFactor_div_two_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) :
    sliceVarFactor N (N / 2) = (N : ℝ) / ((N : ℝ) - 1) := by
  rw [sliceVarFactor_def]
  obtain ⟨M, rfl⟩ := hEven
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  rw [show (M + M) / 2 = M by omega]
  push_cast
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hNm1 : (M : ℝ) + (M : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hM0, hNm1]; ring

/-- For odd `N ≥ 2`, `sliceVarFactor N (N / 2)` equals `(N + 1) / N`. -/
theorem sliceVarFactor_div_two_of_odd {N : ℕ} (hN : 2 ≤ N) (hOdd : Odd N) :
    sliceVarFactor N (N / 2) = ((N : ℝ) + 1) / (N : ℝ) := by
  rw [sliceVarFactor_def]
  obtain ⟨M, rfl⟩ := hOdd
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  rw [show (2 * M + 1) / 2 = M by omega]
  push_cast
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hN0 : 2 * (M : ℝ) + 1 ≠ 0 := by linarith
  have hNm1 : 2 * (M : ℝ) + 1 - 1 ≠ 0 := by linarith
  field_simp [hM0, hN0, hNm1]; ring

end Papers.arxiv_2608_04900

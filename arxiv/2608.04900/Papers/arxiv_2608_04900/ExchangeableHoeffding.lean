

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
public import Papers.arxiv_2608_04900.TwoLevel
public import TauCeti.Probability.Exchangeability.Family

import TauCeti.Probability.Distributions.Uniform.Permutation

/-!
# Sharper Hoeffding MGF and Tail Bounds for Weighted Exchangeable Random Variables

This module formalizes the finite-exchangeability permutation bridges, the Hamming-slice log-MGF
inequality via two-level reduction and centered hypergeometric cumulant-generating functions, the
master permutation-symmetrization and cube-vertex reduction from slice bounds to weighted
exchangeable moment-generating functions, and the resulting finite-population Hoeffding MGF and
one-sided tail inequalities from Seongchan Lee and Ilmun Kim,
*A Sharper Hoeffding Bound for Weighted Sums of Exchangeable Random Variables*
(`Revision1/Arxiv/Arxiv.tex`).

## Main declarations

* **Finite exchangeability bridges**:
  `Papers.arxiv_2608_04900.exchangeableFamily_map_perm_eq`,
  `Papers.arxiv_2608_04900.exchangeableFamily_fin_iff_map_perm`,
  `Papers.arxiv_2608_04900.exchangeableFamily_of_exchangeableAt`.
* **Two-level slice reduction and Hamming-slice inequality**:
  `Papers.arxiv_2608_04900.exists_hypergeomCenteredCGF_ge_sliceLogMGF`,
  `Papers.arxiv_2608_04900.mul_hypergeomVarFactor_eq_gammaTerm`,
  `Papers.arxiv_2608_04900.mul_hypergeomVarFactor_le_gammaN`,
  `Papers.arxiv_2608_04900.sliceLogMGF_zero`,
  `Papers.arxiv_2608_04900.sliceLogMGF_self`,
  `Papers.arxiv_2608_04900.sliceLogMGF_le_gammaN`,
  `Papers.arxiv_2608_04900.sliceLogMGF_le_of_le`,
  `Papers.arxiv_2608_04900.log_sum_powersetCard_exp_div_choose_le_gammaN`.
* **Master slice-to-exchangeable MGF reduction**:
  `Papers.arxiv_2608_04900.integrable_exp_weighted_exchangeable`,
  `Papers.arxiv_2608_04900.mgf_weighted_exchangeable_le_of_slice_bound`.
* **Weighted exchangeable Hoeffding MGF bound, sub-Gaussianity, and tail inequality**:
  `Papers.arxiv_2608_04900.mgf_weighted_exchangeable_le_gammaN`,
  `Papers.arxiv_2608_04900.hasSubgaussianMGF_weighted_exchangeable`,
  `Papers.arxiv_2608_04900.gammaN_sub_one_isBigO_inv`,
  `Papers.arxiv_2608_04900.measureReal_weighted_exchangeable_ge_le`,
  `Papers.arxiv_2608_04900.measure_weighted_exchangeable_ge_le`.

## Source correspondence

* `\label{sec:proof-main}` (Section 3, permutation symmetrization and vertex reduction):
  `exchangeableFamily_map_perm_eq`, `exchangeableFamily_fin_iff_map_perm`,
  `exchangeableFamily_of_exchangeableAt`, `integrable_exp_weighted_exchangeable`, and
  `mgf_weighted_exchangeable_le_of_slice_bound`.
* `\label{eq:slice}` and `\label{eq:d-value}` (Section 3, Hamming-slice inequality and two-level
  hypergeometric reduction): `exists_hypergeomCenteredCGF_ge_sliceLogMGF`,
  `mul_hypergeomVarFactor_eq_gammaTerm`, `mul_hypergeomVarFactor_le_gammaN`, `sliceLogMGF_zero`,
  `sliceLogMGF_self`, `sliceLogMGF_le_gammaN`, `sliceLogMGF_le_of_le`, and
  `log_sum_powersetCard_exp_div_choose_le_gammaN`.
* `\label{thm:main}` (Theorem 1): `mgf_weighted_exchangeable_le_gammaN`,
  `hasSubgaussianMGF_weighted_exchangeable`, and `gammaN_sub_one_isBigO_inv` (together with
  `gammaN_eq_closedForm` and `gammaN_asymptotic` in `GammaFactor.lean`).
* `\label{cor:tail}` (Corollary 1): `measureReal_weighted_exchangeable_ge_le` and
  `measure_weighted_exchangeable_ge_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_04900

/-! ### 1. Finite Exchangeability Bridges -/

/-- For an exchangeable family `X : Fin N → Ω → α`, permuting the index set `Fin N` by any
`σ : Equiv.Perm (Fin N)` preserves the joint pushforward law on `Fin N → α`. -/
theorem exchangeableFamily_map_perm_eq
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → α} (h : TauCeti.Probability.ExchangeableFamily μ X)
    (σ : Equiv.Perm (Fin N)) :
    μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) := by
  simpa only [TauCeti.Probability.blockLaw_def, id_eq] using
    h.blockLaw_eq σ id σ.injective Function.injective_id

/-- A family `X : Fin N → Ω → α` with `μ`-almost-everywhere measurable coordinates is an
`ExchangeableFamily` if and only if its joint law on `Fin N → α` is invariant under every
permutation `σ : Equiv.Perm (Fin N)`. -/
theorem exchangeableFamily_fin_iff_map_perm
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ) :
    TauCeti.Probability.ExchangeableFamily μ X ↔
      ∀ σ : Equiv.Perm (Fin N), μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) := by
  refine ⟨fun h σ ↦ exchangeableFamily_map_perm_eq h σ, fun hperm ↦ ?_⟩
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l k hl hk
  have hblk : TauCeti.Probability.blockLaw μ X σ = TauCeti.Probability.blockLaw μ X id := by
    simpa only [TauCeti.Probability.blockLaw_def, id_eq] using hperm σ
  have hmap := congrArg (Measure.map (fun (x : Fin N → α) (i : Fin m) ↦ x (l i))) hblk
  rw [TauCeti.Probability.map_blockLaw_reindex μ σ l (fun j ↦ hX (σ j)),
    TauCeti.Probability.map_blockLaw_reindex μ id l (fun j ↦ hX j)] at hmap
  have hcomp_k : (⇑σ) ∘ l = k := funext hσ
  have hcomp_l : id ∘ l = l := rfl
  rwa [hcomp_k, hcomp_l] at hmap

/-- Restricting a process `Y : ℕ → Ω → α` that is `ExchangeableAt μ Y N` with almost-everywhere
measurable first `N` coordinates to `Fin N` yields an `ExchangeableFamily`. -/
theorem exchangeableFamily_of_exchangeableAt
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {N : ℕ} {μ : Measure Ω}
    {Y : ℕ → Ω → α} (h : TauCeti.Probability.ExchangeableAt μ Y N)
    (hY : ∀ i : Fin N, AEMeasurable (Y i.val) μ) :
    TauCeti.Probability.ExchangeableFamily μ (fun i : Fin N ↦ Y i.val) := by
  rw [exchangeableFamily_fin_iff_map_perm hY]
  intro σ
  simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using
    h.permute σ

/-! ### 2. Exact Two-Level Slice Reduction and Hamming-Slice Inequality -/

/-- For `2 ≤ N`, `1 ≤ k < N`, and any zero-sum Euclidean vector `y ∈ ℝ^N`, there exist a level
multiplicity `m ∈ [1, N)` and a signed level gap `d ∈ ℝ` with
`d ^ 2 = ‖y‖ ^ 2 * N / (m * (N - m))` such that `sliceLogMGF N k y` is bounded above by the
centered hypergeometric cumulant-generating function `hypergeomCenteredCGF N k m d`. -/
theorem exists_hypergeomCenteredCGF_ge_sliceLogMGF
    {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∑ i : Fin N, y.ofLp i = 0) :
    ∃ m ∈ Finset.Ico 1 N, ∃ d : ℝ,
      d ^ 2 = ‖y‖ ^ 2 * (N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ))) ∧
      sliceLogMGF N k y ≤ hypergeomCenteredCGF N k m d := by
  have hy_mem : y ∈ zeroSumSphere N ‖y‖ := mem_zeroSumSphere_iff.mpr ⟨hy, rfl⟩
  obtain ⟨z, hz_mem, hz_max, hz_card⟩ :=
    exists_isMaxOn_sliceLogMGF_card_image_le_two hk1 hkN (norm_nonneg y)
  have hyz : sliceLogMGF N k y ≤ sliceLogMGF N k z := hz_max hy_mem
  obtain ⟨A, d, hA1, hAN, _, hd_sq, hS_sum⟩ :=
    exists_two_level_decomp_of_card_image_le_two hN hz_mem hz_card
  refine ⟨#A, Finset.mem_Ico.mpr ⟨hA1, hAN⟩, d, hd_sq, hyz.trans_eq ?_⟩
  rw [sliceLogMGF_eq_log_sum_powersetCard]
  have hsum_eq :
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, Real.exp (∑ i ∈ S, z.ofLp i)) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          Real.exp (d * ((#(S ∩ A) : ℝ) - (k : ℝ) * (#A : ℝ) / (N : ℝ))) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : #S = k := (Finset.mem_powersetCard.mp hS).2
    rw [hS_sum S, hScard]
  rw [hsum_eq, log_integral_powersetCard_card_inter_eq_hypergeomCenteredCGF hkN.le rfl d]

private lemma min_sub_mem_Icc_div_two {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    1 ≤ min m (N - m) ∧ min m (N - m) ≤ N / 2 :=
  ⟨by omega, by omega⟩

/-- Algebraic bridge identifying the rescaled hypergeometric variance factor
`(N / (m (N - m))) * hypergeomVarFactor N m` with `gammaTerm N (min m (N - m))` for `1 ≤ m < N`. -/
theorem mul_hypergeomVarFactor_eq_gammaTerm {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    ((N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) * hypergeomVarFactor N m =
      gammaTerm N (min m (N - m)) := by
  rw [hypergeomVarFactor_def, gammaTerm_def]
  set s : ℕ := min m (N - m)
  have hs1 : 1 ≤ s := (min_sub_mem_Icc_div_two hm1 hmN).1
  have hsN : s < N := lt_of_le_of_lt (min_le_left _ _) hmN
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hNs_pos : (0 : ℝ) < (N : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hsN)
  have hprod : (m : ℝ) * ((N : ℝ) - (m : ℝ)) = (s : ℝ) * ((N : ℝ) - (s : ℝ)) := by
    rcases le_total m (N - m) with hle | hge
    · have hs_eq : s = m := min_eq_left hle
      rw [hs_eq]
    · have hs_eq : s = N - m := min_eq_right hge
      rw [hs_eq, Nat.cast_sub hmN.le]
      ring
  rw [hprod, ← mul_assoc]
  congr 1
  field_simp [hs_pos.ne', hNs_pos.ne']

/-- For `2 ≤ N` and `1 ≤ m < N`, the rescaled hypergeometric variance factor
`(N / (m (N - m))) * hypergeomVarFactor N m` is bounded above by `gammaN N`. -/
theorem mul_hypergeomVarFactor_le_gammaN {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    ((N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) * hypergeomVarFactor N m ≤ gammaN N := by
  rw [mul_hypergeomVarFactor_eq_gammaTerm hm1 hmN]
  obtain ⟨hs1, hs2⟩ := min_sub_mem_Icc_div_two hm1 hmN
  exact gammaTerm_le_gammaN hN hs1 hs2

/-- At slice cardinality `k = 0`, `sliceLogMGF N 0 y` vanishes identically. -/
@[simp]
theorem sliceLogMGF_zero {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    sliceLogMGF N 0 y = 0 := by
  rw [sliceLogMGF_eq_log_sum_powersetCard]
  simp

/-- At full slice cardinality `k = N`, `sliceLogMGF N N y` vanishes whenever `y` has zero coordinate
sum. -/
theorem sliceLogMGF_self {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} (hy : ∑ i : Fin N, y.ofLp i = 0) :
    sliceLogMGF N N y = 0 := by
  rw [sliceLogMGF_eq_log_sum_powersetCard]
  have hpow : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [hpow, Finset.sum_singleton, hy, Real.exp_zero, Nat.choose_self, Nat.cast_one, div_one,
    Real.log_one]

private lemma sliceLogMGF_le_of_slice_bound_aux
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ k, 1 ≤ k → k < N → ∀ y : EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, y.ofLp i = 0 → sliceLogMGF N k y ≤ C / 8 * ‖y‖ ^ 2)
    {k : ℕ} (hk : k ≤ N) {y : EuclideanSpace ℝ (Fin N)} (hy : ∑ i : Fin N, y.ofLp i = 0) :
    sliceLogMGF N k y ≤ C / 8 * ‖y‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [sliceLogMGF_zero]
    positivity
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · rw [sliceLogMGF_self hy]
      positivity
    · exact hslice k hk_pos hk_lt y hy

/-- Hamming-slice log-MGF inequality: for `2 ≤ N`, `1 ≤ k < N`, and any zero-sum vector
`y ∈ EuclideanSpace ℝ (Fin N)`, `sliceLogMGF N k y ≤ gammaN N / 8 * ‖y‖ ^ 2`. -/
theorem sliceLogMGF_le_gammaN
    {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∑ i : Fin N, y.ofLp i = 0) :
    sliceLogMGF N k y ≤ gammaN N / 8 * ‖y‖ ^ 2 := by
  obtain ⟨m, hm_mem, d, hd_sq, hle⟩ := exists_hypergeomCenteredCGF_ge_sliceLogMGF hN hk1 hkN hy
  obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm_mem
  have hcgf : hypergeomCenteredCGF N k m d ≤ d ^ 2 / 8 * hypergeomVarFactor N m :=
    hypergeomCenteredCGF_le hkN.le hm1 hmN d
  have hmul : ((N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) * hypergeomVarFactor N m ≤ gammaN N :=
    mul_hypergeomVarFactor_le_gammaN hN hm1 hmN
  calc
    sliceLogMGF N k y ≤ hypergeomCenteredCGF N k m d := hle
    _ ≤ d ^ 2 / 8 * hypergeomVarFactor N m := hcgf
    _ = (‖y‖ ^ 2 / 8) *
          (((N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) * hypergeomVarFactor N m) := by
        rw [hd_sq]
        ring
    _ ≤ (‖y‖ ^ 2 / 8) * gammaN N :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = gammaN N / 8 * ‖y‖ ^ 2 := by ring

/-- Hamming-slice log-MGF inequality across all slice sizes `0 ≤ k ≤ N` (including the boundary
slices `k = 0` and `k = N`) for `2 ≤ N` and zero-sum `y ∈ EuclideanSpace ℝ (Fin N)`. -/
theorem sliceLogMGF_le_of_le
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∑ i : Fin N, y.ofLp i = 0) :
    sliceLogMGF N k y ≤ gammaN N / 8 * ‖y‖ ^ 2 :=
  sliceLogMGF_le_of_slice_bound_aux (gammaN_pos hN).le
    (fun _ hk1 hkN _ hy' ↦ sliceLogMGF_le_gammaN hN hk1 hkN hy') hk hy

/-- Subset-sum form of the Hamming-slice log-MGF inequality: for `2 ≤ N`, `k ≤ N`, and any
zero-sum vector `y ∈ EuclideanSpace ℝ (Fin N)`, the logarithm of the average of
`exp (∑ i ∈ S, y_i)` over all `k`-element subsets `S` of `Fin N` is at most
`gammaN N / 8 * ‖y‖ ^ 2`. -/
theorem log_sum_powersetCard_exp_div_choose_le_gammaN
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∑ i : Fin N, y.ofLp i = 0) :
    Real.log ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        Real.exp (∑ i ∈ S, y.ofLp i)) / (N.choose k : ℝ)) ≤
      gammaN N / 8 * ‖y‖ ^ 2 := by
  rw [← sliceLogMGF_eq_log_sum_powersetCard]
  exact sliceLogMGF_le_of_le hN hk hy

/-! ### 3. Master Slice-to-Exchangeable MGF Reduction -/

private lemma integrable_exp_linear_of_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {Y : Fin N → Ω → ℝ} (hY_meas : ∀ j, AEMeasurable (Y j) μ)
    (hY_mem : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc (-1 : ℝ) 1) (c : Fin N → ℝ) :
    Integrable (fun ω ↦ Real.exp (∑ j : Fin N, c j * Y j ω)) μ := by
  have hmeas : AEMeasurable (fun ω ↦ Real.exp (∑ j : Fin N, c j * Y j ω)) μ := by
    refine AEMeasurable.exp ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hY_meas j).const_mul (c j)
  refine (integrable_const (Real.exp (∑ j : Fin N, |c j|))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hY_mem] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : |Y j ω| ≤ 1 := abs_le.mpr (hω j)
  calc
    c j * Y j ω ≤ |c j * Y j ω| := le_abs_self _
    _ = |c j| * |Y j ω| := abs_mul _ _
    _ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    _ = |c j| := mul_one _

/-- Exponential integrability of any weighted finite-population centered sum of bounded random
variables `X_i ∈ [-1, 1]` a.s. on a probability space. -/
theorem integrable_exp_weighted_exchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hn : n ≤ N) {X : Fin N → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Integrable
      (fun ω ↦ Real.exp (lam * ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω)))) μ := by
  have hmean_meas : AEMeasurable (fun ω ↦ sampleMean (fun j ↦ X j ω)) μ := by
    simp_rw [sampleMean_def]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hX_meas j).const_mul (1 / (N : ℝ))
  have hmeas :
      AEMeasurable
        (fun ω ↦ Real.exp (lam * ∑ i : Fin n, w.ofLp i *
          (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω)))) μ := by
    refine AEMeasurable.exp ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul lam)
    exact ((hX_meas (Fin.castLE hn i)).sub hmean_meas).const_mul (w.ofLp i)
  set B : ℝ := 1 + (1 / (N : ℝ)) * (N : ℝ)
  refine (integrable_const (Real.exp (|lam| * ∑ i : Fin n, |w.ofLp i| * B))).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hX_mem] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hmean_abs : |sampleMean (fun j ↦ X j ω)| ≤ (1 / (N : ℝ)) * (N : ℝ) := by
    rw [sampleMean_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ j : Fin N, |X j ω|) ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ abs_le.mpr (hω j)
      _ = (N : ℝ) := by simp
  calc
    lam * ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))
      ≤ |lam * ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))| :=
        le_abs_self _
    _ = |lam| * |∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))| :=
        abs_mul _ _
    _ ≤ |lam| * ∑ i : Fin n, |w.ofLp i| * B := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi : |X (Fin.castLE hn i) ω| ≤ 1 := abs_le.mpr (hω (Fin.castLE hn i))
        exact (abs_sub _ _).trans (add_le_add hi hmean_abs)

private def permAvgExp {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (x : Fin N → ℝ) : ℝ :=
  (N.factorial : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N), Real.exp (lam * ∑ j : Fin N, a.ofLp j * x (σ j))

private lemma exp_mul_le_convex_comb {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    Real.exp (c * t) ≤
      ((1 - t) / 2) * Real.exp (c * (-1)) + ((1 + t) / 2) * Real.exp (c * 1) := by
  have hu : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have hv : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have h1 : (-c - c * t) + 1 ≤ Real.exp (-c - c * t) := Real.add_one_le_exp _
  have h2 : (c - c * t) + 1 ≤ Real.exp (c - c * t) := Real.add_one_le_exp _
  have hcomb : 1 ≤ ((1 - t) / 2) * Real.exp (-c - c * t) + ((1 + t) / 2) * Real.exp (c - c * t) :=
    calc
      (1 : ℝ) = ((1 - t) / 2) * ((-c - c * t) + 1) + ((1 + t) / 2) * ((c - c * t) + 1) := by ring
      _ ≤ ((1 - t) / 2) * Real.exp (-c - c * t) + ((1 + t) / 2) * Real.exp (c - c * t) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (c * t)).le
  refine (le_of_eq_of_le (by ring) hmul).trans_eq ?_
  rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have he1 : -c - c * t + c * t = c * (-1) := by ring
  have he2 : c - c * t + c * t = c * 1 := by ring
  rw [he1, he2]

private lemma permAvgExp_le_max_update {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    {x : Fin N → ℝ} (k : Fin N) (hk : x k ∈ Set.Icc (-1 : ℝ) 1) :
    permAvgExp a lam x ≤
      max (permAvgExp a lam (Function.update x k (-1)))
        (permAvgExp a lam (Function.update x k 1)) := by
  classical
  have hsplit : ∀ (s : ℝ) (σ : Equiv.Perm (Fin N)),
      Real.exp (lam * ∑ j : Fin N, a.ofLp j * Function.update x k s (σ j)) =
        Real.exp (lam * ∑ j ∈ Finset.univ.erase (σ.symm k), a.ofLp j * x (σ j)) *
          Real.exp ((lam * a.ofLp (σ.symm k)) * s) := by
    intro s σ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
    have hrest :
        (∑ j ∈ Finset.univ.erase (σ.symm k), a.ofLp j * Function.update x k s (σ j)) =
          ∑ j ∈ Finset.univ.erase (σ.symm k), a.ofLp j * x (σ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : σ j ≠ k := by
        intro hEq
        exact (Finset.ne_of_mem_erase hj) (σ.symm_apply_eq.mpr hEq.symm).symm
      rw [Function.update_of_ne hj_ne]
    rw [σ.apply_symm_apply, Function.update_self, hrest, mul_add, Real.exp_add]
    ring_nf
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      Real.exp (lam * ∑ j : Fin N, a.ofLp j * x (σ j)) ≤
        ((1 - x k) / 2) *
            Real.exp (lam * ∑ j : Fin N, a.ofLp j * Function.update x k (-1) (σ j)) +
          ((1 + x k) / 2) *
            Real.exp (lam * ∑ j : Fin N, a.ofLp j * Function.update x k 1 (σ j)) := by
    intro σ
    have hx_upd : Function.update x k (x k) = x := Function.update_eq_self k x
    conv_lhs => rw [← hx_upd]
    rw [hsplit (x k) σ, hsplit (-1) σ, hsplit 1 σ]
    set A : ℝ := Real.exp (lam * ∑ j ∈ Finset.univ.erase (σ.symm k), a.ofLp j * x (σ j))
    have hA : 0 ≤ A := (Real.exp_pos _).le
    have hconv :=
      mul_le_mul_of_nonneg_left (exp_mul_le_convex_comb hk (lam * a.ofLp (σ.symm k))) hA
    exact hconv.trans_eq (by ring)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) fun σ _ ↦
    hterm σ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcomb :
      permAvgExp a lam x ≤
        ((1 - x k) / 2) * permAvgExp a lam (Function.update x k (-1)) +
          ((1 + x k) / 2) * permAvgExp a lam (Function.update x k 1) := by
    unfold permAvgExp
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    ring
  have hu : 0 ≤ (1 - x k) / 2 := by linarith [hk.2]
  have hv : 0 ≤ (1 + x k) / 2 := by linarith [hk.1]
  set M := max (permAvgExp a lam (Function.update x k (-1)))
    (permAvgExp a lam (Function.update x k 1))
  calc
    permAvgExp a lam x
      ≤ ((1 - x k) / 2) * permAvgExp a lam (Function.update x k (-1)) +
          ((1 + x k) / 2) * permAvgExp a lam (Function.update x k 1) := hcomb
    _ ≤ ((1 - x k) / 2) * M + ((1 + x k) / 2) * M :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
    _ = M := by ring

private lemma exists_vertex_ge_permAvgExp {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    {x : Fin N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ v : Fin N → ℝ, (∀ j, v j = -1 ∨ v j = 1) ∧ permAvgExp a lam x ≤ permAvgExp a lam v := by
  classical
  have hround : ∀ m ≤ N,
      ∃ v : Fin N → ℝ, (∀ j, v j ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ j : Fin N, j.val < m → v j = -1 ∨ v j = 1) ∧
        permAvgExp a lam x ≤ permAvgExp a lam v := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨x, hx, fun j hj ↦ absurd hj (Nat.not_lt_zero _), le_rfl⟩
    | succ m ih =>
      obtain ⟨u, hu_mem, hu_vert, hxu⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin N := ⟨m, hm⟩
      have hmax := permAvgExp_le_max_update a lam k (hu_mem k)
      rcases le_max_iff.mp hmax with hneg | hpos
      · refine ⟨Function.update u k (-1), ?_, ?_, hxu.trans hneg⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact hu_mem j
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; left; simp
          · rw [Function.update_of_ne hjk]
            exact hu_vert j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (Fin.val_ne_of_ne hjk))
      · refine ⟨Function.update u k 1, ?_, ?_, hxu.trans hpos⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact hu_mem j
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; right; simp
          · rw [Function.update_of_ne hjk]
            exact hu_vert j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (Fin.val_ne_of_ne hjk))
  obtain ⟨v, _, hv_vert, hxv⟩ := hround N le_rfl
  exact ⟨v, fun j ↦ hv_vert j j.isLt, hxv⟩

private lemma permAvgExp_vertex_eq_exp_sliceLogMGF
    {N : ℕ} {a : EuclideanSpace ℝ (Fin N)} (ha : ∑ j : Fin N, a.ofLp j = 0) (lam : ℝ)
    {v : Fin N → ℝ} (hv : ∀ j, v j = -1 ∨ v j = 1) :
    ∃ k ≤ N, permAvgExp a lam v = Real.exp (sliceLogMGF N k ((2 * lam) • a)) := by
  classical
  let P : Finset (Fin N) := Finset.univ.filter fun j ↦ v j = 1
  have hk : #P ≤ N := by simpa using P.card_le_univ
  refine ⟨#P, hk, ?_⟩
  let y : EuclideanSpace ℝ (Fin N) := (2 * lam) • a
  have hinner : ∀ σ : Equiv.Perm (Fin N),
      lam * ∑ j : Fin N, a.ofLp j * v (σ j) =
        ∑ j ∈ P.preimage σ σ.injective.injOn, y.ofLp j := by
    intro σ
    set S : Finset (Fin N) := P.preimage σ σ.injective.injOn
    have hterm : ∀ j : Fin N,
        a.ofLp j * v (σ j) + a.ofLp j = if j ∈ S then 2 * a.ofLp j else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have hv1 : v (σ j) = 1 := (Finset.mem_filter.mp (Finset.mem_preimage.mp hj)).2
        rw [ite_eq_left hj, hv1]
        ring
      · have hnot1 : v (σ j) ≠ 1 := fun h1 ↦
          hj (Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        have hvm1 : v (σ j) = -1 := (hv (σ j)).resolve_right hnot1
        rw [ite_eq_right hj, hvm1]
        ring
    have hsum2 : ∑ j : Fin N, a.ofLp j * v (σ j) = ∑ j ∈ S, 2 * a.ofLp j := by
      have h1 : (∑ j : Fin N, (a.ofLp j * v (σ j) + a.ofLp j)) =
          ∑ j : Fin N, (if j ∈ S then 2 * a.ofLp j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      rw [Finset.sum_add_distrib, ha, add_zero, Finset.sum_ite_mem, Finset.univ_inter] at h1
      exact h1
    rw [hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y, PiLp.smul_apply, smul_eq_mul]
    ring
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Finset (Fin N)) := ⊤
  let _ : MeasurableSingletonClass (Finset (Fin N)) := ⟨fun _ ↦ trivial⟩
  let ψ : Finset (Fin N) → ℝ := fun S ↦ Real.exp (∑ j ∈ S, y.ofLp j)
  have hperm_int :
      ∫ σ, ψ (P.preimage σ σ.injective.injOn)
          ∂uniformOn (Set.univ : Set (Equiv.Perm (Fin N))) =
        permAvgExp a lam v := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
    unfold permAvgExp
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ by dsimp [ψ]; rw [hinner σ]
  have hslice_int :
      ∫ S, ψ S ∂uniformOn (Set.powersetCard (Fin N) #P) =
        Real.exp (sliceLogMGF N #P y) := by
    rw [Set.powersetCard.coe_finset (Fin N) #P, Finset.integral_uniformOn_finset,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
    have hpos := esymm_exp_div_choose_pos hk y
    rw [sliceLogMGF_def] at *
    have hlog := sliceLogMGF_eq_log_sum_powersetCard N #P y
    rw [sliceLogMGF_def] at hlog
    rw [Real.exp_log hpos]
    have hexp := congrArg Real.exp hlog
    have hpos_sum :
        0 < (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard #P,
          Real.exp (∑ i ∈ S, y.ofLp i)) / (N.choose #P : ℝ) :=
      div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.powersetCard_nonempty.mpr (by simpa using hk)))
        (Nat.cast_pos.mpr (Nat.choose_pos hk))
    rw [Real.exp_log hpos, Real.exp_log hpos_sum] at hexp
    exact hexp.symm
  rw [← hperm_int, ← hslice_int, ← P.map_preimage_uniformOn_perm,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Master reduction from a zero-sum Hamming-slice log-MGF bound with constant `C ≥ 0` to the
corresponding moment-generating function bound for arbitrary weighted sums of bounded exchangeable
random variables centered at their finite-population mean. -/
theorem mgf_weighted_exchangeable_le_of_slice_bound
    {N : ℕ} (hN : 2 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ k, 1 ≤ k → k < N → ∀ y : EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, y.ofLp i = 0 → sliceLogMGF N k y ≤ C / 8 * ‖y‖ ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : n ≤ N) {X : Fin N → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
      Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2) := by
  classical
  set a : EuclideanSpace ℝ (Fin N) := projOnesOrth (zeroPad hn w)
  have hN1 : 1 ≤ N := by omega
  have ha_sum : ∑ j : Fin N, a.ofLp j = 0 := sum_projOnesOrth_eq_zero (zeroPad hn w)
  have hcenter : ∀ ω : Ω,
      ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω)) =
        ∑ j : Fin N, a.ofLp j * X j ω :=
    fun ω ↦ sum_mul_sub_sampleMean_eq hN1 hn w (fun j ↦ X j ω)
  let g : (Fin N → ℝ) → ℝ := fun x ↦ Real.exp (lam * ∑ j : Fin N, a.ofLp j * x j)
  have hg_meas : Measurable g := by fun_prop
  have hperm_eq : ∀ σ : Equiv.Perm (Fin N),
      ∫ ω, Real.exp (lam * ∑ j : Fin N, a.ofLp j * X (σ j) ω) ∂μ =
        ∫ ω, Real.exp (lam * ∑ j : Fin N, a.ofLp j * X j ω) ∂μ := by
    intro σ
    have hX_id : AEMeasurable (fun ω j ↦ X j ω) μ := AEMeasurable.of_eval hX_meas
    have hX_σ : AEMeasurable (fun ω j ↦ X (σ j) ω) μ :=
      AEMeasurable.of_eval fun j ↦ hX_meas (σ j)
    calc
      ∫ ω, g (fun j ↦ X (σ j) ω) ∂μ
        = ∫ x, g x ∂(μ.map (fun ω j ↦ X (σ j) ω)) :=
            (integral_map hX_σ hg_meas.aestronglyMeasurable).symm
      _ = ∫ x, g x ∂(μ.map (fun ω j ↦ X j ω)) := by
            rw [exchangeableFamily_map_perm_eq hX_exch σ]
      _ = ∫ ω, g (fun j ↦ X j ω) ∂μ :=
            integral_map hX_id hg_meas.aestronglyMeasurable
  have hint_σ : ∀ σ : Equiv.Perm (Fin N),
      Integrable (fun ω ↦ Real.exp (lam * ∑ j : Fin N, a.ofLp j * X (σ j) ω)) μ := by
    intro σ
    have hlin : ∀ ω : Ω,
        lam * ∑ j : Fin N, a.ofLp j * X (σ j) ω =
          ∑ j : Fin N, (lam * a.ofLp j) * X (σ j) ω := by
      intro ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hlin]
    exact integrable_exp_linear_of_mem_Icc (fun j ↦ hX_meas (σ j)) (fun j ↦ hX_mem (σ j))
      (fun j ↦ lam * a.ofLp j)
  have hint_Phi : Integrable (fun ω ↦ permAvgExp a lam (fun j ↦ X j ω)) μ := by
    unfold permAvgExp
    exact (integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ).const_mul _
  have hsymm :
      ∫ ω, Real.exp (lam * ∑ i : Fin n, w.ofLp i *
          (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ =
        ∫ ω, permAvgExp a lam (fun j ↦ X j ω) ∂μ := by
    simp_rw [hcenter]
    unfold permAvgExp
    rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ]
    have hsum_const :
        (∑ σ : Equiv.Perm (Fin N),
            ∫ ω, Real.exp (lam * ∑ j : Fin N, a.ofLp j * X (σ j) ω) ∂μ) =
          (N.factorial : ℝ) * ∫ ω, Real.exp (lam * ∑ j : Fin N, a.ofLp j * X j ω) ∂μ := by
      rw [Finset.sum_congr rfl fun σ _ ↦ hperm_eq σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfact_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [hsum_const, ← mul_assoc, inv_mul_cancel₀ hfact_ne, one_mul]
  have hae_le : ∀ᵐ ω ∂μ,
      permAvgExp a lam (fun j ↦ X j ω) ≤ Real.exp (lam ^ 2 / 2 * C * ‖a‖ ^ 2) := by
    filter_upwards [ae_all_iff.mpr hX_mem] with ω hω
    obtain ⟨v, hv_vert, hPhi_v⟩ := exists_vertex_ge_permAvgExp a lam hω
    obtain ⟨k, hk, hv_slice⟩ := permAvgExp_vertex_eq_exp_sliceLogMGF ha_sum lam hv_vert
    rw [hv_slice] at hPhi_v
    refine hPhi_v.trans ?_
    rw [Real.exp_le_exp]
    have hy_sum : ∑ j : Fin N, ((2 * lam) • a).ofLp j = 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha_sum, mul_zero]
    have hbound := sliceLogMGF_le_of_slice_bound_aux hC hslice hk hy_sum
    refine hbound.trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsymm]
  refine (integral_mono_ae hint_Phi (integrable_const _) hae_le).trans_eq ?_
  simp

/-! ### 4. Main Hoeffding MGF Bound, Sub-Gaussianity, and Asymptotic Rate -/

/-- Moment-generating function bound for weighted sums of bounded exchangeable random variables
centered at their finite-population average: for `2 ≤ N`, `n ≤ N`, exchangeable
`X_1, …, X_N ∈ [-1, 1]` a.s., `w ∈ ℝ^n`, and `lam ∈ ℝ`,
`𝔼[exp(lam ∑_{i=1}^n w_i (X_i - X̄_N))] ≤ exp((lam^2 / 2) Γ_N ‖P_{1^⊥} w̃‖_2^2)`. -/
theorem mgf_weighted_exchangeable_le_gammaN
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
      Real.exp (lam ^ 2 / 2 * gammaN N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2) :=
  mgf_weighted_exchangeable_le_of_slice_bound hN (gammaN_pos hN).le
    (fun _ hk1 hkN _ hy ↦ sliceLogMGF_le_gammaN hN hk1 hkN hy)
    hn hX_meas hX_exch hX_mem w lam

/-- For `2 ≤ N`, `n ≤ N`, exchangeable `X_1, …, X_N ∈ [-1, 1]` a.s., and `w ∈ ℝ^n`, the centered
weighted sum `∑_{i=1}^n w_i (X_i - X̄_N)` has sub-Gaussian moment-generating function with variance
proxy `Real.toNNReal (gammaN N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)`. -/
theorem hasSubgaussianMGF_weighted_exchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF
      (fun ω ↦ ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω)))
      (Real.toNNReal (gammaN N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)) μ where
  integrable_exp_mul lam := integrable_exp_weighted_exchangeable hn hX_meas hX_mem w lam
  mgf_le lam := by
    have hv : 0 ≤ gammaN N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2 :=
      mul_nonneg (gammaN_pos hN).le (sq_nonneg _)
    rw [mgf, Real.coe_toNNReal _ hv]
    refine (mgf_weighted_exchangeable_le_gammaN hN hn hX_meas hX_exch hX_mem w lam).trans_eq ?_
    congr 1
    ring

/-- The excess finite-population inflation `gammaN N - 1` decays at rate `O(1 / N)` as `N → ∞`. -/
theorem gammaN_sub_one_isBigO_inv :
    (fun N : ℕ ↦ gammaN N - 1) =O[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  have hsq : (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) =O[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hrem :
      (fun N : ℕ ↦ gammaN N - (1 + 3 / (2 * (N : ℝ)))) =O[Filter.atTop]
        (fun N : ℕ ↦ 1 / (N : ℝ)) :=
    gammaN_asymptotic.trans hsq
  have hlead : (fun N : ℕ ↦ 3 / (2 * (N : ℝ))) =O[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 / 2, Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith [show 3 / (2 * (N : ℝ)) = (3 / 2) * (1 / (N : ℝ)) by ring]
  exact (hrem.add hlead).congr_left fun N ↦ by ring

/-! ### 5. One-Sided Sub-Gaussian Tail Inequality -/

/-- One-sided finite-population Hoeffding tail bound in `ℝ`: for `2 ≤ N`, `n ≤ N`, exchangeable
`X_1, …, X_N ∈ [-1, 1]` a.s., `w ∈ ℝ^n` with `projOnesOrth (zeroPad hn w) ≠ 0`, and
`δ ∈ (0, 1)`, the probability that `∑_{i=1}^n w_i (X_i - X̄_N)` is at least
`‖projOnesOrth (zeroPad hn w)‖ * sqrt (2 * gammaN N * log (1 / δ))` is at most `δ`. -/
theorem measureReal_weighted_exchangeable_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : projOnesOrth (zeroPad hn w) ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ.real {ω |
      ‖projOnesOrth (zeroPad hn w)‖ * Real.sqrt (2 * gammaN N * Real.log (1 / δ)) ≤
        ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))} ≤ δ := by
  set a : EuclideanSpace ℝ (Fin N) := projOnesOrth (zeroPad hn w)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hw
  have hγ_pos : 0 < gammaN N := gammaN_pos hN
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hrad_nonneg : 0 ≤ 2 * gammaN N * Real.log (1 / δ) := by positivity
  set ε : ℝ := ‖a‖ * Real.sqrt (2 * gammaN N * Real.log (1 / δ))
  have hε_nonneg : 0 ≤ ε := mul_nonneg ha_pos.le (Real.sqrt_nonneg _)
  have hsg := hasSubgaussianMGF_weighted_exchangeable hN hn hX_meas hX_exch hX_mem w
  refine (hsg.measure_ge_le hε_nonneg).trans_eq ?_
  have hv_nonneg : 0 ≤ gammaN N * ‖a‖ ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg _)
  rw [Real.coe_toNNReal _ hv_nonneg]
  have hsq : ε ^ 2 = ‖a‖ ^ 2 * (2 * gammaN N * Real.log (1 / δ)) := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
  have ha_sq_ne : ‖a‖ ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
  have hquot : -ε ^ 2 / (2 * (gammaN N * ‖a‖ ^ 2)) = Real.log δ := by
    rw [hsq, one_div, Real.log_inv]
    field_simp [hγ_pos.ne', ha_sq_ne]
  rw [hquot, Real.exp_log hδ.1]

/-- One-sided finite-population Hoeffding tail bound in `ℝ≥0∞`: under the hypotheses of
`measureReal_weighted_exchangeable_ge_le`, the measure of the upper tail event is at most
`ENNReal.ofReal δ`. -/
theorem measure_weighted_exchangeable_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : projOnesOrth (zeroPad hn w) ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ {ω |
      ‖projOnesOrth (zeroPad hn w)‖ * Real.sqrt (2 * gammaN N * Real.log (1 / δ)) ≤
        ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))} ≤
      ENNReal.ofReal δ := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hδ.1.le, ← measureReal_def]
  exact measureReal_weighted_exchangeable_ge_le hN hn hX_meas hX_exch hX_mem hw hδ

/-! ### Joint Intended-Domain Non-Vacuity Check -/

-- Concrete non-i.i.d. sampling-without-replacement witness on `N = 4`, `n = 2`, population
-- `p = ![-1, -1/3, 1/3, 1]`, weight `w = (1, -1)`, and `δ = 1 / 4`, jointly inhabiting all
-- hypotheses of both `mgf_weighted_exchangeable_le_gammaN` and
-- `measureReal_weighted_exchangeable_ge_le`.
private lemma nonvacuity_sampling_without_replacement :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 4 → Ω → ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      (∀ i, AEMeasurable (X i) μ) ∧
      TauCeti.Probability.ExchangeableFamily μ X ∧
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      projOnesOrth (zeroPad (by decide : 2 ≤ 4) w) ≠ 0 ∧
      μ.real {ω |
        ‖projOnesOrth (zeroPad (by decide : 2 ≤ 4) w)‖ *
            Real.sqrt (2 * gammaN 4 * Real.log (1 / (1 / 4 : ℝ))) ≤
          ∑ i : Fin 2, w.ofLp i *
            (X (Fin.castLE (by decide : 2 ≤ 4) i) ω - sampleMean (fun j ↦ X j ω))} ≤
        (1 / 4 : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 4)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin 4)) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Equiv.Perm (Fin 4)) := uniformOn (Set.univ : Set (Equiv.Perm (Fin 4)))
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let p : Fin 4 → ℝ := ![-1, -(1 / 3 : ℝ), 1 / 3, 1]
  let X : Fin 4 → Equiv.Perm (Fin 4) → ℝ := fun i σ ↦ p (σ i)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_exch : TauCeti.Probability.ExchangeableFamily μ X := by
    rw [exchangeableFamily_fin_iff_map_perm hX_meas]
    intro τ
    have hmul : μ.map (fun σ : Equiv.Perm (Fin 4) ↦ σ * τ) = μ :=
      (Equiv.mulRight τ).map_uniformOn_univ
    have hcomp :
        (fun σ : Equiv.Perm (Fin 4) ↦ fun i : Fin 4 ↦ X (τ i) σ) =
          (fun σ : Equiv.Perm (Fin 4) ↦ fun i : Fin 4 ↦ X i σ) ∘ (fun σ ↦ σ * τ) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmul]
  have hX_mem : ∀ i, ∀ᵐ σ ∂μ, X i σ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    refine Filter.Eventually.of_forall fun σ ↦ ?_
    change p (σ i) ∈ Set.Icc (-1 : ℝ) 1
    generalize σ i = j
    fin_cases j <;> simp [p] <;> norm_num
  have hw_ne : projOnesOrth (zeroPad (by decide : 2 ≤ 4) w) ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) h0
    simp only [projOnesOrth_ofLp, Fin.sum_univ_four, WithLp.ofLp_zero, Pi.zero_apply] at hval
    have hz0 : (zeroPad (by decide : 2 ≤ 4) w).ofLp 0 = 1 := by
      rw [zeroPad_ofLp_lt (by decide : 2 ≤ 4) w 0 (by decide)]; simp [w]
    have hz1 : (zeroPad (by decide : 2 ≤ 4) w).ofLp 1 = -1 := by
      rw [zeroPad_ofLp_lt (by decide : 2 ≤ 4) w 1 (by decide)]; simp [w]
    have hz2 : (zeroPad (by decide : 2 ≤ 4) w).ofLp 2 = 0 :=
      zeroPad_ofLp_ge (by decide : 2 ≤ 4) w 2 (by decide)
    have hz3 : (zeroPad (by decide : 2 ≤ 4) w).ofLp 3 = 0 :=
      zeroPad_ofLp_ge (by decide : 2 ≤ 4) w 3 (by decide)
    rw [hz0, hz1, hz2, hz3] at hval
    norm_num at hval
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨Equiv.Perm (Fin 4), ⊤, μ, hprob, X, w, hX_meas, hX_exch, hX_mem, hw_ne, ?_⟩
  exact measureReal_weighted_exchangeable_ge_le (by decide) (by decide) hX_meas hX_exch hX_mem
    hw_ne hδ

end Papers.arxiv_2608_04900

end

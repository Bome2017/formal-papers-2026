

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

public import Papers.arxiv_2608_04900.ExchangeableHoeffding
public import Papers.arxiv_2608_04900.HammingSlice

/-!
# Optimal Hoeffding Inflation Constant, Hypergeometric Variational Identity, and Rate Optimality

This module formalizes the optimal finite-population Hoeffding inflation constant `C_N^⋆`
(`optimalInflationConst`), its attainment as the minimum of the closed set of admissible moment-
generating function constants (`isLeast_optimalInflationConst`), universe-independence of the
admissible constant set, the exact hypergeometric variational characterization `C_N^⋆ = 𝒱_N`
(`optimalInflationConst_eq_hypergeomVariationalConst`), the parity-sharp variance lower bound and
`1 / N` excess-inflation rate optimality, the resulting optimal-constant sub-Gaussian MGF and one-
sided tail bounds, and a concrete `N = 4` non-i.i.d. benchmark summary from Seongchan Lee and
Ilmun Kim, *A Sharper Hoeffding Bound for Weighted Sums of Exchangeable Random Variables*
(`Revision1/Arxiv/Arxiv.tex`).

## Main declarations

* **Admissible MGF constants, universe bridges & optimal constant `C_N^⋆`**:
  `Papers.arxiv_2608_04900.exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.exchangeableMGFConsts_def`,
  `Papers.arxiv_2608_04900.mem_exchangeableMGFConsts_iff`,
  `Papers.arxiv_2608_04900.mgf_weighted_exchangeable_le_of_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.mem_exchangeableMGFConsts_of_forall_univ`,
  `Papers.arxiv_2608_04900.optimalInflationConst`,
  `Papers.arxiv_2608_04900.optimalInflationConst_def`,
  `Papers.arxiv_2608_04900.gammaN_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.nonempty_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.nonneg_of_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.bddBelow_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.isClosed_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.isLeast_optimalInflationConst`,
  `Papers.arxiv_2608_04900.optimalInflationConst_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.optimalInflationConst_le_iff`,
  `Papers.arxiv_2608_04900.optimalInflationConst_le_gammaN`,
  `Papers.arxiv_2608_04900.mgf_weighted_exchangeable_le_optimalInflationConst`,
  `Papers.arxiv_2608_04900.hasSubgaussianMGF_weighted_exchangeable_optimal`,
  `Papers.arxiv_2608_04900.measureReal_weighted_exchangeable_ge_le_optimal`,
  `Papers.arxiv_2608_04900.measure_weighted_exchangeable_ge_le_optimal`.
* **Hypergeometric variational constant `𝒱_N` and identity `C_N^⋆ = 𝒱_N`**:
  `Papers.arxiv_2608_04900.hypergeomVariationalTerm`,
  `Papers.arxiv_2608_04900.hypergeomVariationalTerm_def`,
  `Papers.arxiv_2608_04900.bddAbove_hypergeomCenteredCGF_div_sq`,
  `Papers.arxiv_2608_04900.hypergeomVariationalTerm_nonneg`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst_def`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst_of_ge_two`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst_le_of_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.optimalInflationConst_eq_hypergeomVariationalConst`.
* **Rate-optimality lower bounds and `N = 2` / `N = 4` evaluations**:
  `Papers.arxiv_2608_04900.sliceVarFactor_le_of_mem_exchangeableMGFConsts`,
  `Papers.arxiv_2608_04900.max_sliceVarFactor_le_optimalInflationConst`,
  `Papers.arxiv_2608_04900.optimalInflationConst_ge_of_even`,
  `Papers.arxiv_2608_04900.optimalInflationConst_ge_of_odd`,
  `Papers.arxiv_2608_04900.optimalInflationConst_ge_parity`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq`, `Papers.arxiv_2608_04900.lowerBoundRemSeq_def`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq_of_even`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq_of_odd`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq_nonneg`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq_le_two`,
  `Papers.arxiv_2608_04900.lowerBoundRemSeq_isBigO_one`,
  `Papers.arxiv_2608_04900.optimalInflationConst_ge_one_add_inv`,
  `Papers.arxiv_2608_04900.one_lt_optimalInflationConst`,
  `Papers.arxiv_2608_04900.optimalInflationConst_two`,
  `Papers.arxiv_2608_04900.hypergeomVariationalConst_two`,
  `Papers.arxiv_2608_04900.inv_isBigO_optimalInflationConst_sub_one`,
  `Papers.arxiv_2608_04900.optimalInflationConst_sub_one_isBigO_inv`,
  `Papers.arxiv_2608_04900.optimalInflationConst_sub_one_isTheta_inv`,
  `Papers.arxiv_2608_04900.benchmark_four_summary`.

## Source correspondence

* `Revision1/Arxiv/Arxiv.tex`:
  - Rate-optimality definition (lines 171–173) together with `\label{thm:main}` and
    `\label{cor:tail}`: `exchangeableMGFConsts`,
    `mgf_weighted_exchangeable_le_of_mem_exchangeableMGFConsts`,
    `mem_exchangeableMGFConsts_of_forall_univ`, `optimalInflationConst`,
    `isLeast_optimalInflationConst`, `optimalInflationConst_le_gammaN`,
    `mgf_weighted_exchangeable_le_optimalInflationConst`,
    `measureReal_weighted_exchangeable_ge_le_optimal`, and
    `measure_weighted_exchangeable_ge_le_optimal`.
  - `\label{remark}` (lines 190–213) and verification lines 408–440: `hypergeomVariationalTerm`,
    `bddAbove_hypergeomCenteredCGF_div_sq`, `hypergeomVariationalConst`,
    `hypergeomVariationalConst_mem_exchangeableMGFConsts`,
    `hypergeomVariationalConst_le_of_mem_exchangeableMGFConsts`, and
    `optimalInflationConst_eq_hypergeomVariationalConst`.
  - `\label{prop:lower-bound}` (lines 174–185) and `\label{app:proof-lower}` (lines 627–657):
    `sliceVarFactor_le_of_mem_exchangeableMGFConsts`,
    `max_sliceVarFactor_le_optimalInflationConst`, `optimalInflationConst_ge_of_even`,
    `optimalInflationConst_ge_of_odd`, `optimalInflationConst_ge_parity`, `lowerBoundRemSeq`,
    `lowerBoundRemSeq_isBigO_one`, `optimalInflationConst_ge_one_add_inv`,
    `one_lt_optimalInflationConst`, `optimalInflationConst_two`, `hypergeomVariationalConst_two`,
    `inv_isBigO_optimalInflationConst_sub_one`, `optimalInflationConst_sub_one_isBigO_inv`,
    `optimalInflationConst_sub_one_isTheta_inv`, and `benchmark_four_summary`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_04900

/-! ### 1. Admissible and Optimal Hoeffding Inflation Constants -/

/-- The set of admissible Hoeffding inflation constants `C ∈ ℝ` at finite-population size `N`:
constants `C` such that for every `Type`-level probability space `(Ω, μ)`, sample size `n ≤ N`,
`μ`-almost-everywhere measurable exchangeable family `X : Fin N → Ω → ℝ` taking values almost surely
in `[-1, 1]`, weight vector `w ∈ ℝ^n`, and tilt `lam ∈ ℝ`,
`𝔼[exp(lam ∑_{i=1}^n w_i (X_i - X̄_N))] ≤ exp((lam^2 / 2) C ‖P_{1^⊥} w̃‖_2^2)`. -/
def exchangeableMGFConsts (N : ℕ) : Set ℝ :=
  {C : ℝ | ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≤ N) (X : Fin N → Ω → ℝ),
    (∀ i, AEMeasurable (X i) μ) →
    TauCeti.Probability.ExchangeableFamily μ X →
    (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
      ∫ ω, Real.exp (lam * ∑ i : Fin n,
          w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
        Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)}

/-- Explicit set-builder formula for `exchangeableMGFConsts N`. -/
theorem exchangeableMGFConsts_def (N : ℕ) :
    exchangeableMGFConsts N =
      {C : ℝ | ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n : ℕ} (hn : n ≤ N) (X : Fin N → Ω → ℝ),
        (∀ i, AEMeasurable (X i) μ) →
        TauCeti.Probability.ExchangeableFamily μ X →
        (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
          ∫ ω, Real.exp (lam * ∑ i : Fin n,
              w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
            Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)} :=
  rfl

/-- Membership characterization for `exchangeableMGFConsts N`. -/
@[simp, grind =]
theorem mem_exchangeableMGFConsts_iff {N : ℕ} {C : ℝ} :
    C ∈ exchangeableMGFConsts N ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n : ℕ} (hn : n ≤ N) (X : Fin N → Ω → ℝ),
        (∀ i, AEMeasurable (X i) μ) →
        TauCeti.Probability.ExchangeableFamily μ X →
        (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
          ∫ ω, Real.exp (lam * ∑ i : Fin n,
              w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
            Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2) :=
  Iff.rfl

/-- Universe-polymorphic moment-generating function bound from membership in
`exchangeableMGFConsts N`: any `C ∈ exchangeableMGFConsts N` bounds the centered weighted MGF on
probability spaces `(Ω, μ)` in an arbitrary universe `Type*`. -/
theorem mgf_weighted_exchangeable_le_of_mem_exchangeableMGFConsts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N n : ℕ} (hn : n ≤ N) {C : ℝ} (hC : C ∈ exchangeableMGFConsts N)
    {X : Fin N → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ i : Fin n,
        w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
      Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2) := by
  let Φ : Ω → Fin N → ℝ := fun ω i ↦ X i ω
  have hΦ : AEMeasurable Φ μ := AEMeasurable.of_eval hX_meas
  let ν : Measure (Fin N → ℝ) := μ.map Φ
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hΦ).mpr inferInstance
  let Y : Fin N → (Fin N → ℝ) → ℝ := fun i x ↦ x i
  have hY_meas : ∀ i, AEMeasurable (Y i) ν := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hY_exch : TauCeti.Probability.ExchangeableFamily ν Y := by
    refine TauCeti.Probability.ExchangeableFamily.intro fun m u v hu hv ↦ ?_
    have hblk : ∀ r : Fin m → Fin N,
        TauCeti.Probability.blockLaw ν Y r = TauCeti.Probability.blockLaw μ X r := fun r ↦ by
      have hr : Measurable (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (r j)) := by fun_prop
      rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
        AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hΦ]
      rfl
    rw [hblk u, hblk v]
    exact hX_exch.blockLaw_eq u v hu hv
  have hY_mem : ∀ i, ∀ᵐ x ∂ν, Y i x ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    (ae_map_iff hΦ (measurableSet_Icc.preimage (measurable_pi_apply i))).mpr (hX_mem i)
  let F : (Fin N → ℝ) → ℝ := fun x ↦
    Real.exp (lam * ∑ i : Fin n, w.ofLp i * (x (Fin.castLE hn i) - sampleMean x))
  have hF_meas : Measurable F := by
    simp_rw [F, sampleMean_def]
    fun_prop
  have hint_eq :
      ∫ ω, Real.exp (lam * ∑ i : Fin n,
          w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ =
        ∫ x, F x ∂ν :=
    (integral_map hΦ hF_meas.aestronglyMeasurable).symm
  rw [hint_eq]
  exact (mem_exchangeableMGFConsts_iff.mp hC) (Fin N → ℝ) ν hn Y hY_meas hY_exch hY_mem w lam

/-- Universe-lifting criterion for `exchangeableMGFConsts N`: if `C : ℝ` satisfies the centered
weighted exchangeable moment-generating function bound on every probability space `(Ω : Type u)` in
a fixed universe `u`, then `C ∈ exchangeableMGFConsts N`. -/
theorem mem_exchangeableMGFConsts_of_forall_univ.{u} {N : ℕ} {C : ℝ}
    (hC : ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {n : ℕ} (hn : n ≤ N) (X : Fin N → Ω → ℝ),
      (∀ i, AEMeasurable (X i) μ) →
      TauCeti.Probability.ExchangeableFamily μ X →
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
        ∫ ω, Real.exp (lam * ∑ i : Fin n,
            w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
          Real.exp (lam ^ 2 / 2 * C * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)) :
    C ∈ exchangeableMGFConsts N := by
  rw [mem_exchangeableMGFConsts_iff]
  intro Ω₀ _ μ₀ _ n hn X₀ hX₀_meas hX₀_exch hX₀_mem w lam
  let e : ULift.{u} Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  let μ₁ : Measure (ULift.{u} Ω₀) := μ₀.map e.symm
  let _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  let X₁ : Fin N → ULift.{u} Ω₀ → ℝ := fun i ω ↦ X₀ i (e ω)
  have hX₁_meas : ∀ i, AEMeasurable (X₁ i) μ₁ := fun i ↦ by
    rw [e.symm.measurableEmbedding.aemeasurable_map_iff]
    simpa [X₁, Function.comp_def] using hX₀_meas i
  have hX₁_exch : TauCeti.Probability.ExchangeableFamily μ₁ X₁ := by
    refine TauCeti.Probability.ExchangeableFamily.intro fun m u v hu hv ↦ ?_
    have hblk : ∀ r : Fin m → Fin N,
        TauCeti.Probability.blockLaw μ₁ X₁ r = TauCeti.Probability.blockLaw μ₀ X₀ r := fun r ↦ by
      have hr : AEMeasurable (fun ω (j : Fin m) ↦ X₁ (r j) ω) μ₁ :=
        AEMeasurable.of_eval fun j ↦ hX₁_meas (r j)
      rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
        AEMeasurable.map_map_of_aemeasurable hr e.symm.measurable.aemeasurable]
      exact congrArg μ₀.map (funext fun ω₀ ↦ funext fun j ↦ by simp [X₁])
    rw [hblk u, hblk v]
    exact hX₀_exch.blockLaw_eq u v hu hv
  have hX₁_mem : ∀ i, ∀ᵐ ω ∂μ₁, X₁ i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    rw [e.symm.measurableEmbedding.ae_map_iff]
    simpa [X₁] using hX₀_mem i
  have hint_eq :
      ∫ ω, Real.exp (lam * ∑ i : Fin n,
          w.ofLp i * (X₁ (Fin.castLE hn i) ω - sampleMean (fun j ↦ X₁ j ω))) ∂μ₁ =
        ∫ ω₀, Real.exp (lam * ∑ i : Fin n,
          w.ofLp i * (X₀ (Fin.castLE hn i) ω₀ - sampleMean (fun j ↦ X₀ j ω₀))) ∂μ₀ := by
    rw [e.symm.measurableEmbedding.integral_map]
    simp [X₁]
  rw [← hint_eq]
  exact hC (ULift.{u} Ω₀) μ₁ hn X₁ hX₁_meas hX₁_exch hX₁_mem w lam

/-- The optimal finite-population Hoeffding inflation constant `C_N^⋆`, defined as the infimum of
all admissible MGF constants `exchangeableMGFConsts N`. -/
def optimalInflationConst (N : ℕ) : ℝ :=
  sInf (exchangeableMGFConsts N)

/-- Explicit definition of `optimalInflationConst N` as `sInf (exchangeableMGFConsts N)`. -/
theorem optimalInflationConst_def (N : ℕ) :
    optimalInflationConst N = sInf (exchangeableMGFConsts N) :=
  rfl

/-- For `2 ≤ N`, the explicit inflation factor `gammaN N` belongs to `exchangeableMGFConsts N`. -/
theorem gammaN_mem_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) :
    gammaN N ∈ exchangeableMGFConsts N :=
  mem_exchangeableMGFConsts_iff.mpr fun _ _ _ _ _ hn _ hX_meas hX_exch hX_mem w lam ↦
    mgf_weighted_exchangeable_le_gammaN hN hn hX_meas hX_exch hX_mem w lam

/-- For `2 ≤ N`, the set of admissible constants `exchangeableMGFConsts N` is nonempty. -/
theorem nonempty_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) :
    (exchangeableMGFConsts N).Nonempty :=
  ⟨gammaN N, gammaN_mem_exchangeableMGFConsts hN⟩

/-- Every admissible Hoeffding inflation constant `C ∈ exchangeableMGFConsts N` (`2 ≤ N`) is
nonnegative. -/
theorem nonneg_of_mem_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) {C : ℝ}
    (hC : C ∈ exchangeableMGFConsts N) : 0 ≤ C := by
  have h1N : 1 ≤ N := by omega
  obtain ⟨w, hw⟩ := nonempty_zeroSumSphere hN zero_le_one
  rcases mem_zeroSumSphere_iff.mp hw with ⟨hw_sum, hw_norm⟩
  let μ := hammingSliceMeasure N 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_hammingSliceMeasure h1N
  have hbound := (mem_exchangeableMGFConsts_iff.mp hC) (Fin N → ℝ) μ (le_refl N)
    (fun i x ↦ x i) (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (exchangeableFamily_hammingSliceMeasure N 1)
    (ae_coord_mem_Icc_hammingSliceMeasure h1N) w 1
  have hproj : projOnesOrth (zeroPad (le_refl N) w) = w := by
    rw [zeroPad_self, (projOnesOrth_eq_self_iff h1N).mpr hw_sum]
  have hlin : ∀ x : Fin N → ℝ,
      1 * ∑ i : Fin N, w.ofLp i * (x (Fin.castLE (le_refl N) i) - sampleMean x) =
        ∑ i : Fin N, w.ofLp i * x i := fun x ↦ by
    rw [one_mul, sum_mul_sub_sampleMean_eq h1N (le_refl N) w x, hproj]
  simp_rw [hlin, hproj, hw_norm, one_pow, mul_one] at hbound
  have h1_le : 1 ≤ ∫ x, Real.exp (∑ i : Fin N, w.ofLp i * x i) ∂μ := by
    have hmean := integral_hammingSliceMeasure_linear_eq_zero (k := 1) h1N hw_sum
    have hmono :
        ∫ x, (1 + ∑ i : Fin N, w.ofLp i * x i) ∂μ ≤
          ∫ x, Real.exp (∑ i : Fin N, w.ofLp i * x i) ∂μ :=
      integral_mono (integrable_hammingSliceMeasure N 1 _)
        (integrable_hammingSliceMeasure N 1 _) fun x ↦ by
          linarith [Real.add_one_le_exp (∑ i : Fin N, w.ofLp i * x i)]
    rw [integral_add (integrable_const 1) (integrable_hammingSliceMeasure N 1 _),
      integral_const, probReal_univ, one_smul, hmean, add_zero] at hmono
    exact hmono
  have hexp : 1 ≤ Real.exp (1 / 2 * C) := h1_le.trans hbound
  have hnonneg : 0 ≤ 1 / 2 * C := Real.one_le_exp_iff.mp hexp
  linarith

/-- For `2 ≤ N`, the set `exchangeableMGFConsts N` is bounded below. -/
theorem bddBelow_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) :
    BddBelow (exchangeableMGFConsts N) :=
  ⟨0, fun _ hC ↦ nonneg_of_mem_exchangeableMGFConsts hN hC⟩

/-- For every `N`, the set of admissible constants `exchangeableMGFConsts N` is closed in `ℝ`. -/
theorem isClosed_exchangeableMGFConsts (N : ℕ) :
    IsClosed (exchangeableMGFConsts N) := by
  rw [exchangeableMGFConsts_def]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Ω ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun μ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun n ↦ isClosed_iInter fun hn ↦
    isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun w ↦ isClosed_iInter fun lam ↦ ?_
  exact isClosed_le continuous_const (by fun_prop)

/-- For `2 ≤ N`, `optimalInflationConst N` is the least element of `exchangeableMGFConsts N`. -/
theorem isLeast_optimalInflationConst {N : ℕ} (hN : 2 ≤ N) :
    IsLeast (exchangeableMGFConsts N) (optimalInflationConst N) := by
  rw [optimalInflationConst_def]
  exact ⟨(isClosed_exchangeableMGFConsts N).csInf_mem
      (nonempty_exchangeableMGFConsts hN) (bddBelow_exchangeableMGFConsts hN),
    fun _ hC ↦ csInf_le (bddBelow_exchangeableMGFConsts hN) hC⟩

/-- For `2 ≤ N`, the optimal constant `optimalInflationConst N` is itself admissible. -/
theorem optimalInflationConst_mem_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) :
    optimalInflationConst N ∈ exchangeableMGFConsts N :=
  (isLeast_optimalInflationConst hN).1

/-- For `2 ≤ N`, a real number `C` lies in `exchangeableMGFConsts N` if and only if
`optimalInflationConst N ≤ C`. -/
theorem optimalInflationConst_le_iff {N : ℕ} (hN : 2 ≤ N) {C : ℝ} :
    optimalInflationConst N ≤ C ↔ C ∈ exchangeableMGFConsts N := by
  refine ⟨fun hle ↦ ?_, fun hC ↦ (isLeast_optimalInflationConst hN).2 hC⟩
  rw [mem_exchangeableMGFConsts_iff]
  intro Ω _ μ _ n hn X hX_meas hX_exch hX_mem w lam
  refine ((mem_exchangeableMGFConsts_iff.mp (optimalInflationConst_mem_exchangeableMGFConsts hN))
    Ω μ hn X hX_meas hX_exch hX_mem w lam).trans ?_
  rw [Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- For `2 ≤ N`, `optimalInflationConst N` is at most the explicit inflation factor `gammaN N`. -/
theorem optimalInflationConst_le_gammaN {N : ℕ} (hN : 2 ≤ N) :
    optimalInflationConst N ≤ gammaN N :=
  (optimalInflationConst_le_iff hN).mpr (gammaN_mem_exchangeableMGFConsts hN)

/-- Universe-polymorphic centered weighted exchangeable moment-generating function bound with the
optimal finite-population constant `optimalInflationConst N` (`2 ≤ N`). -/
theorem mgf_weighted_exchangeable_le_optimalInflationConst
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))) ∂μ ≤
      Real.exp (lam ^ 2 / 2 * optimalInflationConst N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2) :=
  mgf_weighted_exchangeable_le_of_mem_exchangeableMGFConsts hn
    (optimalInflationConst_mem_exchangeableMGFConsts hN) hX_meas hX_exch hX_mem w lam

/-! ### 2. Hypergeometric Variational Characterization `C_N^⋆ = 𝒱_N` -/

/-- The `(k, m)`-th hypergeometric variational candidate
`(8 N / (m (N - m))) * sup_{t ≠ 0} (ψ_{N,k,m}(t) / t^2)`. -/
def hypergeomVariationalTerm (N k m : ℕ) : ℝ :=
  (8 * (N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) *
    sSup ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0})

/-- Explicit formula for `hypergeomVariationalTerm N k m`. -/
theorem hypergeomVariationalTerm_def (N k m : ℕ) :
    hypergeomVariationalTerm N k m =
      (8 * (N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ)))) *
        sSup ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0}) :=
  rfl

/-- For `k ≤ N` and `1 ≤ m < N`, the normalized centered hypergeometric cumulant-generating ratios
`hypergeomCenteredCGF N k m t / t ^ 2` for `t ≠ 0` are bounded above. -/
theorem bddAbove_hypergeomCenteredCGF_div_sq
    {N k m : ℕ} (hk : k ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    BddAbove ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0}) := by
  refine ⟨hypergeomVarFactor N m / 8, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [div_le_iff₀ ht2]
  exact (hypergeomCenteredCGF_le hk hm1 hmN t).trans_eq (by ring)

/-- For `2 ≤ N`, `k ≤ N`, and `1 ≤ m < N`, `hypergeomVariationalTerm N k m` is nonnegative. -/
theorem hypergeomVariationalTerm_nonneg
    {N k m : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    0 ≤ hypergeomVariationalTerm N k m := by
  rw [hypergeomVariationalTerm_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hN)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hmN)
  refine mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hN_pos.le)
    (mul_pos hm_pos hNm_pos).le) ?_
  have h1_mem : (1 : ℝ) ∈ {t : ℝ | t ≠ 0} := one_ne_zero
  have h0_le : 0 ≤ hypergeomCenteredCGF N k m 1 / 1 ^ 2 :=
    div_nonneg (hypergeomCenteredCGF_nonneg hk hmN.le 1) (by positivity)
  exact h0_le.trans (le_csSup (bddAbove_hypergeomCenteredCGF_div_sq hk hm1 hmN) ⟨1, h1_mem, rfl⟩)

/-- The hypergeometric variational constant
`𝒱_N = max_{1 ≤ k, m ≤ N - 1} (8 N / (m (N - m))) sup_{t ≠ 0} (ψ_{N,k,m}(t) / t^2)` for `2 ≤ N`
(defaulting to `0` for `N < 2`). -/
def hypergeomVariationalConst (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then
    (Finset.Ico 1 N ×ˢ Finset.Ico 1 N).sup'
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hN⟩,
        Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩⟩
      (fun p ↦ hypergeomVariationalTerm N p.1 p.2)
  else 0

/-- Explicit definition of `hypergeomVariationalConst N`. -/
theorem hypergeomVariationalConst_def (N : ℕ) :
    hypergeomVariationalConst N =
      if hN : 2 ≤ N then
        (Finset.Ico 1 N ×ˢ Finset.Ico 1 N).sup'
          ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hN⟩,
            Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩⟩
          (fun p ↦ hypergeomVariationalTerm N p.1 p.2)
      else 0 :=
  rfl

/-- For `2 ≤ N`, `hypergeomVariationalConst N` equals the finite maximum of
`hypergeomVariationalTerm N k m` over `(k, m) ∈ Ico 1 N ×ˢ Ico 1 N`. -/
theorem hypergeomVariationalConst_of_ge_two {N : ℕ} (hN : 2 ≤ N) :
    hypergeomVariationalConst N =
      (Finset.Ico 1 N ×ˢ Finset.Ico 1 N).sup'
        ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hN⟩,
          Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩⟩
        (fun p ↦ hypergeomVariationalTerm N p.1 p.2) := by
  simp [hypergeomVariationalConst_def, hN]

private lemma hypergeomVariationalTerm_le_const
    {N k m : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) (hm1 : 1 ≤ m) (hmN : m < N) :
    hypergeomVariationalTerm N k m ≤ hypergeomVariationalConst N := by
  rw [hypergeomVariationalConst_of_ge_two hN]
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ hypergeomVariationalTerm N p.1 p.2) (b := (k, m))
    (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkN⟩, Finset.mem_Ico.mpr ⟨hm1, hmN⟩⟩)

/-- For `2 ≤ N`, `hypergeomVariationalConst N` is an admissible Hoeffding inflation constant. -/
theorem hypergeomVariationalConst_mem_exchangeableMGFConsts {N : ℕ} (hN : 2 ≤ N) :
    hypergeomVariationalConst N ∈ exchangeableMGFConsts N := by
  have hV_nonneg : 0 ≤ hypergeomVariationalConst N :=
    (hypergeomVariationalTerm_nonneg hN (by omega) le_rfl hN).trans
      (hypergeomVariationalTerm_le_const hN le_rfl hN le_rfl hN)
  rw [mem_exchangeableMGFConsts_iff]
  intro Ω _ μ _ n hn X hX_meas hX_exch hX_mem w lam
  refine mgf_weighted_exchangeable_le_of_slice_bound hN hV_nonneg ?_ hn hX_meas hX_exch hX_mem w lam
  intro k hk1 hkN y hy
  by_cases hy0 : y = 0
  · subst hy0
    have hchoose : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkN.le).ne'
    rw [sliceLogMGF_eq_log_sum_powersetCard]
    simp [hchoose]
  · have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    obtain ⟨m, hm_mem, d, hd_sq, hle⟩ := exists_hypergeomCenteredCGF_ge_sliceLogMGF hN hk1 hkN hy
    obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm_mem
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hmN)
    have hd2_pos : 0 < d ^ 2 := by
      rw [hd_sq]
      exact div_pos (mul_pos hy_pos hN_pos) (mul_pos hm_pos hNm_pos)
    have hd_ne : d ≠ 0 := fun hd0 ↦ by simp [hd0] at hd2_pos
    have hsup : hypergeomCenteredCGF N k m d / d ^ 2 ≤
        sSup ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0}) :=
      le_csSup (bddAbove_hypergeomCenteredCGF_div_sq hkN.le hm1 hmN) ⟨d, hd_ne, rfl⟩
    have hterm_le := hypergeomVariationalTerm_le_const hN hk1 hkN hm1 hmN
    calc
      sliceLogMGF N k y ≤ hypergeomCenteredCGF N k m d := hle
      _ = (hypergeomCenteredCGF N k m d / d ^ 2) * d ^ 2 :=
          (div_mul_cancel₀ _ hd2_pos.ne').symm
      _ ≤ sSup ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0}) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hsup hd2_pos.le
      _ = hypergeomVariationalTerm N k m / 8 * ‖y‖ ^ 2 := by
          rw [hypergeomVariationalTerm_def, hd_sq]
          field_simp [hm_pos.ne', hNm_pos.ne']
      _ ≤ hypergeomVariationalConst N / 8 * ‖y‖ ^ 2 := by
          gcongr

/-- Every admissible constant `C ∈ exchangeableMGFConsts N` (`2 ≤ N`) is at least
`hypergeomVariationalConst N`. -/
theorem hypergeomVariationalConst_le_of_mem_exchangeableMGFConsts
    {N : ℕ} (hN : 2 ≤ N) {C : ℝ} (hC : C ∈ exchangeableMGFConsts N) :
    hypergeomVariationalConst N ≤ C := by
  have h1N : 1 ≤ N := by omega
  rw [hypergeomVariationalConst_of_ge_two hN]
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨hk, hm⟩
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkN⟩
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmN⟩
  set k := p.1
  set m := p.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hmN)
  have hfac_pos : 0 < 8 * (N : ℝ) / ((m : ℝ) * ((N : ℝ) - (m : ℝ))) :=
    div_pos (by positivity) (mul_pos hm_pos hNm_pos)
  rw [hypergeomVariationalTerm_def, ← le_div_iff₀' hfac_pos]
  have hne : ((fun t : ℝ ↦ hypergeomCenteredCGF N k m t / t ^ 2) '' {t : ℝ | t ≠ 0}).Nonempty :=
    ⟨hypergeomCenteredCGF N k m 1 / 1 ^ 2, 1, one_ne_zero, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨A, _, hA_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := m)
      (by simpa using hmN.le)
  let μ := hammingSliceMeasure N k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_hammingSliceMeasure hkN.le
  have hbound := (mem_exchangeableMGFConsts_iff.mp hC) (Fin N → ℝ) μ (le_refl N)
    (fun i x ↦ x i) (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (exchangeableFamily_hammingSliceMeasure N k)
    (ae_coord_mem_Icc_hammingSliceMeasure hkN.le) (twoLevelZeroSumVec A t) 1
  have hlin : ∀ x : Fin N → ℝ,
      1 * ∑ i : Fin N, (twoLevelZeroSumVec A t).ofLp i *
          (x (Fin.castLE (le_refl N) i) - sampleMean x) =
        ∑ i : Fin N, (twoLevelZeroSumVec A t).ofLp i * (x i - sampleMean x) :=
    fun _ ↦ one_mul _
  simp_rw [hlin] at hbound
  rw [mgf_hammingSliceMeasure_twoLevelZeroSumVec h1N hkN.le hA_card t, zeroPad_self,
    projOnesOrth_twoLevelZeroSumVec h1N A t,
    norm_twoLevelZeroSumVec_sq h1N (hA_card.trans_le hmN.le) t, hA_card, Real.exp_le_exp] at hbound
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [div_le_iff₀ ht2_pos]
  refine hbound.trans_eq ?_
  field_simp [hN_pos.ne', hm_pos.ne', hNm_pos.ne']
  ring

/-- Exact hypergeometric variational identity for the optimal Hoeffding inflation constant
(`2 ≤ N`): `optimalInflationConst N = hypergeomVariationalConst N`. -/
theorem optimalInflationConst_eq_hypergeomVariationalConst {N : ℕ} (hN : 2 ≤ N) :
    optimalInflationConst N = hypergeomVariationalConst N :=
  le_antisymm
    ((optimalInflationConst_le_iff hN).mpr (hypergeomVariationalConst_mem_exchangeableMGFConsts hN))
    (hypergeomVariationalConst_le_of_mem_exchangeableMGFConsts hN
      (optimalInflationConst_mem_exchangeableMGFConsts hN))

/-! ### 3. Rate-Optimality Lower Bound and Optimal-Constant Tail Inequality -/

/-- For `2 ≤ N`, `k ≤ N`, and any admissible constant `C ∈ exchangeableMGFConsts N`, the `k`-th
Hamming-slice contrast variance factor `sliceVarFactor N k` is at most `C`. -/
theorem sliceVarFactor_le_of_mem_exchangeableMGFConsts
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) {C : ℝ}
    (hC : C ∈ exchangeableMGFConsts N) :
    sliceVarFactor N k ≤ C := by
  have h1N : 1 ≤ N := by omega
  obtain ⟨a, ha⟩ := nonempty_zeroSumSphere hN zero_le_one
  rcases mem_zeroSumSphere_iff.mp ha with ⟨ha_sum, ha_norm⟩
  let μ := hammingSliceMeasure N k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_hammingSliceMeasure hk
  let Y : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, a.ofLp i * x i
  have hY_meas : AEStronglyMeasurable Y μ := (by fun_prop : Continuous Y).aestronglyMeasurable
  have hY_bound : ∀ᵐ x ∂μ, |Y x| ≤ ∑ i : Fin N, |a.ofLp i| := by
    filter_upwards [ae_all_iff.mpr (ae_coord_mem_Icc_hammingSliceMeasure hk)] with x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hx i))
  have hY_mean : ∫ x, Y x ∂μ = 0 := integral_hammingSliceMeasure_linear_eq_zero hk ha_sum
  have hproj : projOnesOrth (zeroPad (le_refl N) a) = a := by
    rw [zeroPad_self, (projOnesOrth_eq_self_iff h1N).mpr ha_sum]
  have hmgf : ∀ lam : ℝ, ∫ x, Real.exp (lam * Y x) ∂μ ≤ Real.exp (lam ^ 2 / 2 * C) := by
    intro lam
    have hbound := (mem_exchangeableMGFConsts_iff.mp hC) (Fin N → ℝ) μ (le_refl N)
      (fun i x ↦ x i) (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (exchangeableFamily_hammingSliceMeasure N k)
      (ae_coord_mem_Icc_hammingSliceMeasure hk) a lam
    have hlin : ∀ x : Fin N → ℝ,
        ∑ i : Fin N, a.ofLp i * (x (Fin.castLE (le_refl N) i) - sampleMean x) = Y x := fun x ↦ by
      rw [sum_mul_sub_sampleMean_eq h1N (le_refl N) a x, hproj]
    simp_rw [hlin, hproj, ha_norm, one_pow, mul_one] at hbound
    exact hbound
  have hsq_le := integral_sq_le_of_mgf_exp_le hY_meas hY_bound hY_mean hmgf
  have hsq_eq := integral_sq_hammingSliceMeasure_linear hN hk ha_sum
  rw [← sliceVarFactor_def, ha_norm, one_pow, mul_one] at hsq_eq
  linarith [show ∫ x, (Y x) ^ 2 ∂μ = sliceVarFactor N k from hsq_eq]

/-- For `2 ≤ N`, the maximum of `sliceVarFactor N k` over `1 ≤ k < N` is bounded above by
`optimalInflationConst N`. -/
theorem max_sliceVarFactor_le_optimalInflationConst {N : ℕ} (hN : 2 ≤ N) :
    (Finset.Ico 1 N).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩ (sliceVarFactor N) ≤
      optimalInflationConst N :=
  Finset.sup'_le _ _ fun _ hk ↦
    sliceVarFactor_le_of_mem_exchangeableMGFConsts hN (Finset.mem_Ico.mp hk).2.le
      (optimalInflationConst_mem_exchangeableMGFConsts hN)

/-- Rate-optimality lower bound for even population sizes `N ≥ 2`:
`N / (N - 1) ≤ optimalInflationConst N`. -/
theorem optimalInflationConst_ge_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) :
    (N : ℝ) / ((N : ℝ) - 1) ≤ optimalInflationConst N := by
  rw [← sliceVarFactor_div_two_of_even hN hEven]
  exact sliceVarFactor_le_of_mem_exchangeableMGFConsts hN (Nat.div_le_self N 2)
    (optimalInflationConst_mem_exchangeableMGFConsts hN)

/-- Rate-optimality lower bound for odd population sizes `N ≥ 2`:
`(N + 1) / N ≤ optimalInflationConst N`. -/
theorem optimalInflationConst_ge_of_odd {N : ℕ} (hN : 2 ≤ N) (hOdd : Odd N) :
    ((N : ℝ) + 1) / (N : ℝ) ≤ optimalInflationConst N := by
  rw [← sliceVarFactor_div_two_of_odd hN hOdd]
  exact sliceVarFactor_le_of_mem_exchangeableMGFConsts hN (Nat.div_le_self N 2)
    (optimalInflationConst_mem_exchangeableMGFConsts hN)

/-- Unified parity lower bound on `optimalInflationConst N` for `2 ≤ N`:
`N / (N - 1)` when `N` is even and `(N + 1) / N` when `N` is odd. -/
theorem optimalInflationConst_ge_parity {N : ℕ} (hN : 2 ≤ N) :
    (if Even N then (N : ℝ) / ((N : ℝ) - 1) else ((N : ℝ) + 1) / (N : ℝ)) ≤
      optimalInflationConst N := by
  split_ifs with hEven
  · exact optimalInflationConst_ge_of_even hN hEven
  · exact optimalInflationConst_ge_of_odd hN (Nat.not_even_iff_odd.mp hEven)

/-- The second-order remainder coefficient `c_N` in the expansion
`1 + N⁻¹ + c_N N⁻² ≤ optimalInflationConst N`, equal to `N / (N - 1)` for even `N` and `0` for
odd `N`. -/
def lowerBoundRemSeq (N : ℕ) : ℝ :=
  if Even N then (N : ℝ) / ((N : ℝ) - 1) else 0

/-- Explicit definition of `lowerBoundRemSeq N`. -/
theorem lowerBoundRemSeq_def (N : ℕ) :
    lowerBoundRemSeq N = if Even N then (N : ℝ) / ((N : ℝ) - 1) else 0 :=
  rfl

/-- For even `N`, `lowerBoundRemSeq N` equals `N / (N - 1)`. -/
theorem lowerBoundRemSeq_of_even {N : ℕ} (hEven : Even N) :
    lowerBoundRemSeq N = (N : ℝ) / ((N : ℝ) - 1) := by
  simp [lowerBoundRemSeq_def, hEven]

/-- For odd `N`, `lowerBoundRemSeq N` vanishes. -/
theorem lowerBoundRemSeq_of_odd {N : ℕ} (hOdd : Odd N) :
    lowerBoundRemSeq N = 0 := by
  simp [lowerBoundRemSeq_def, Nat.not_even_iff_odd.mpr hOdd]

/-- For `2 ≤ N`, `lowerBoundRemSeq N` is nonnegative. -/
theorem lowerBoundRemSeq_nonneg {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ lowerBoundRemSeq N := by
  rw [lowerBoundRemSeq_def]
  split_ifs
  · have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

/-- For `2 ≤ N`, `lowerBoundRemSeq N` is bounded above by `2`. -/
theorem lowerBoundRemSeq_le_two {N : ℕ} (hN : 2 ≤ N) :
    lowerBoundRemSeq N ≤ 2 := by
  rw [lowerBoundRemSeq_def]
  split_ifs
  · have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ (by linarith)]
    linarith
  · norm_num

/-- The remainder sequence `lowerBoundRemSeq` is `O(1)` as `N → ∞`. -/
theorem lowerBoundRemSeq_isBigO_one :
    lowerBoundRemSeq =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (lowerBoundRemSeq_nonneg hN), norm_one, mul_one]
  exact lowerBoundRemSeq_le_two hN

/-- Second-order asymptotic form of the rate-optimality lower bound (`2 ≤ N`):
`1 + N⁻¹ + lowerBoundRemSeq N * (N ^ 2)⁻¹ ≤ optimalInflationConst N`. -/
theorem optimalInflationConst_ge_one_add_inv {N : ℕ} (hN : 2 ≤ N) :
    1 + ((N : ℝ))⁻¹ + lowerBoundRemSeq N * ((N : ℝ) ^ 2)⁻¹ ≤ optimalInflationConst N := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rcases Nat.even_or_odd N with hEven | hOdd
  · refine (le_of_eq ?_).trans (optimalInflationConst_ge_of_even hN hEven)
    rw [lowerBoundRemSeq_of_even hEven]
    field_simp [hN0, hNm1]
    ring
  · refine (le_of_eq ?_).trans (optimalInflationConst_ge_of_odd hN hOdd)
    rw [lowerBoundRemSeq_of_odd hOdd]
    field_simp [hN0]
    ring

/-- For every `N ≥ 2`, the optimal inflation constant strictly exceeds `1`. -/
theorem one_lt_optimalInflationConst {N : ℕ} (hN : 2 ≤ N) :
    1 < optimalInflationConst N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < ((N : ℝ))⁻¹ := inv_pos.mpr hN_pos
  have hrem_nonneg : 0 ≤ lowerBoundRemSeq N * ((N : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (lowerBoundRemSeq_nonneg hN) (by positivity)
  linarith [optimalInflationConst_ge_one_add_inv hN]

/-- At population size `N = 2`, the optimal Hoeffding inflation constant equals `2`. -/
@[simp]
theorem optimalInflationConst_two : optimalInflationConst 2 = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using optimalInflationConst_le_gammaN le_rfl
  · have h := optimalInflationConst_ge_of_even le_rfl ⟨1, rfl⟩
    norm_num at h
    exact h

/-- At population size `N = 2`, the hypergeometric variational constant equals `2`. -/
@[simp]
theorem hypergeomVariationalConst_two : hypergeomVariationalConst 2 = 2 := by
  rw [← optimalInflationConst_eq_hypergeomVariationalConst le_rfl, optimalInflationConst_two]

/-- Excess inflation above `1` of order `1 / N` is unavoidable:
`(fun N ↦ 1 / N) =O[atTop] (fun N ↦ optimalInflationConst N - 1)`. -/
theorem inv_isBigO_optimalInflationConst_sub_one :
    (fun N : ℕ ↦ 1 / (N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ optimalInflationConst N - 1) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrem : 0 ≤ lowerBoundRemSeq N * ((N : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (lowerBoundRemSeq_nonneg hN) (by positivity)
  have hge := optimalInflationConst_ge_one_add_inv hN
  have hsub_pos : 0 ≤ optimalInflationConst N - 1 :=
    (one_lt_optimalInflationConst hN).le |> sub_nonneg.mpr
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hsub_pos, one_mul, one_div]
  linarith

/-- The optimal excess inflation `optimalInflationConst N - 1` decays at rate `O(1 / N)` as
`N → ∞`. -/
theorem optimalInflationConst_sub_one_isBigO_inv :
    (fun N : ℕ ↦ optimalInflationConst N - 1) =O[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ gammaN_sub_one_isBigO_inv
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hsub_opt : 0 ≤ optimalInflationConst N - 1 :=
    sub_nonneg.mpr (one_lt_optimalInflationConst hN).le
  have hsub_gam : 0 ≤ gammaN N - 1 := sub_nonneg.mpr (one_lt_gammaN hN).le
  rw [Real.norm_of_nonneg hsub_opt, Real.norm_of_nonneg hsub_gam, one_mul]
  linarith [optimalInflationConst_le_gammaN hN]

/-- Exact asymptotic rate optimality of finite-population excess inflation:
`(fun N ↦ optimalInflationConst N - 1) =Θ[atTop] (fun N ↦ 1 / N)`. -/
theorem optimalInflationConst_sub_one_isTheta_inv :
    (fun N : ℕ ↦ optimalInflationConst N - 1) =Θ[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  ⟨optimalInflationConst_sub_one_isBigO_inv, inv_isBigO_optimalInflationConst_sub_one⟩

/-- For `2 ≤ N`, `n ≤ N`, exchangeable `X_1, …, X_N ∈ [-1, 1]` a.s., and `w ∈ ℝ^n`, the centered
weighted sum `∑_{i=1}^n w_i (X_i - X̄_N)` has sub-Gaussian moment-generating function with optimal
variance proxy `Real.toNNReal (optimalInflationConst N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)`. -/
theorem hasSubgaussianMGF_weighted_exchangeable_optimal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF
      (fun ω ↦ ∑ i : Fin n, w.ofLp i *
        (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω)))
      (Real.toNNReal (optimalInflationConst N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2)) μ where
  integrable_exp_mul lam := integrable_exp_weighted_exchangeable hn hX_meas hX_mem w lam
  mgf_le lam := by
    have hpos : 0 ≤ optimalInflationConst N :=
      zero_lt_one.trans (one_lt_optimalInflationConst hN) |>.le
    have hv : 0 ≤ optimalInflationConst N * ‖projOnesOrth (zeroPad hn w)‖ ^ 2 :=
      mul_nonneg hpos (sq_nonneg _)
    rw [mgf, Real.coe_toNNReal _ hv]
    refine (mgf_weighted_exchangeable_le_optimalInflationConst hN hn hX_meas hX_exch hX_mem
      w lam).trans_eq ?_
    congr 1
    ring

/-- One-sided finite-population Hoeffding tail bound in `ℝ` with the optimal constant
`optimalInflationConst N`: for `2 ≤ N`, `n ≤ N`, exchangeable `X_1, …, X_N ∈ [-1, 1]` a.s.,
`w ∈ ℝ^n` with `projOnesOrth (zeroPad hn w) ≠ 0`, and `δ ∈ (0, 1)`, the probability that
`∑_{i=1}^n w_i (X_i - X̄_N)` is at least
`‖projOnesOrth (zeroPad hn w)‖ * sqrt (2 * optimalInflationConst N * log (1 / δ))` is at most
`δ`. -/
theorem measureReal_weighted_exchangeable_ge_le_optimal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : projOnesOrth (zeroPad hn w) ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ.real {ω |
      ‖projOnesOrth (zeroPad hn w)‖ *
          Real.sqrt (2 * optimalInflationConst N * Real.log (1 / δ)) ≤
        ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))} ≤ δ := by
  set a : EuclideanSpace ℝ (Fin N) := projOnesOrth (zeroPad hn w)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hw
  have hC_pos : 0 < optimalInflationConst N :=
    zero_lt_one.trans (one_lt_optimalInflationConst hN)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hrad_nonneg : 0 ≤ 2 * optimalInflationConst N * Real.log (1 / δ) := by positivity
  set ε : ℝ := ‖a‖ * Real.sqrt (2 * optimalInflationConst N * Real.log (1 / δ))
  have hε_nonneg : 0 ≤ ε := mul_nonneg ha_pos.le (Real.sqrt_nonneg _)
  have hsg := hasSubgaussianMGF_weighted_exchangeable_optimal hN hn hX_meas hX_exch hX_mem w
  refine (hsg.measure_ge_le hε_nonneg).trans_eq ?_
  have hv_nonneg : 0 ≤ optimalInflationConst N * ‖a‖ ^ 2 := mul_nonneg hC_pos.le (sq_nonneg _)
  rw [Real.coe_toNNReal _ hv_nonneg]
  have hsq : ε ^ 2 = ‖a‖ ^ 2 * (2 * optimalInflationConst N * Real.log (1 / δ)) := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt hrad_nonneg]
  have ha_sq_ne : ‖a‖ ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
  have hquot : -ε ^ 2 / (2 * (optimalInflationConst N * ‖a‖ ^ 2)) = Real.log δ := by
    rw [hsq, one_div, Real.log_inv]; field_simp [hC_pos.ne', ha_sq_ne]
  rw [hquot, Real.exp_log hδ.1]

/-- One-sided finite-population Hoeffding tail bound in `ℝ≥0∞` with the optimal constant
`optimalInflationConst N`: under the hypotheses of
`measureReal_weighted_exchangeable_ge_le_optimal`, the measure of the upper tail event is at most
`ENNReal.ofReal δ`. -/
theorem measure_weighted_exchangeable_ge_le_optimal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : projOnesOrth (zeroPad hn w) ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ {ω |
      ‖projOnesOrth (zeroPad hn w)‖ *
          Real.sqrt (2 * optimalInflationConst N * Real.log (1 / δ)) ≤
        ∑ i : Fin n, w.ofLp i * (X (Fin.castLE hn i) ω - sampleMean (fun j ↦ X j ω))} ≤
      ENNReal.ofReal δ := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hδ.1.le, ← measureReal_def]
  exact measureReal_weighted_exchangeable_ge_le_optimal hN hn hX_meas hX_exch hX_mem hw hδ

/-! ### 4. Concrete Intended-Domain Benchmark at `N = 4` -/

/-- Joint intended-domain benchmark at population size `N = 4` on `hammingSliceMeasure 4 2` with
partial sample size `n = 3`, weight vector `w = (2, -1, 0)`, and confidence level `δ = 1 / 4`,
simultaneously certifying the constant hierarchy
`4 / 3 ≤ C_4^⋆ = 𝒱_4 ≤ Γ_4 = 13 / 9 < 1 + ε_4 = 36 / 23`, strict negative pairwise indicator
covariance `-(1 / 12)` (witnessing non-i.i.d. finite exchangeability), non-vanishing projected
zero-padded weights, and the optimal-constant one-sided tail inequality `≤ 1 / 4`. -/
theorem benchmark_four_summary :
    ((4 : ℝ) / 3 ≤ optimalInflationConst 4 ∧
      optimalInflationConst 4 = hypergeomVariationalConst 4 ∧
      optimalInflationConst 4 ≤ gammaN 4 ∧
      gammaN 4 = 13 / 9 ∧
      gammaN 4 < 1 + barberEps 4 ∧
      1 + barberEps 4 = 36 / 23) ∧
    (∫ x, ((x 0 + 1) / 2 - (2 : ℝ) / 4) * ((x 1 + 1) / 2 - (2 : ℝ) / 4)
        ∂hammingSliceMeasure 4 2 = -(1 / 12)) ∧
    projOnesOrth (zeroPad (by decide : 3 ≤ 4) (WithLp.toLp 2 ![2, -1, 0])) ≠ 0 ∧
    (hammingSliceMeasure 4 2).real {x |
      ‖projOnesOrth (zeroPad (by decide : 3 ≤ 4) (WithLp.toLp 2 ![2, -1, 0]))‖ *
          Real.sqrt (2 * optimalInflationConst 4 * Real.log (1 / (1 / 4 : ℝ))) ≤
        ∑ i : Fin 3, (WithLp.toLp 2 ![2, -1, 0]).ofLp i *
          (x (Fin.castLE (by decide : 3 ≤ 4) i) - sampleMean x)} ≤ 1 / 4 := by
  have hge : (4 : ℝ) / 3 ≤ optimalInflationConst 4 := by
    have h := optimalInflationConst_ge_of_even (by decide : 2 ≤ 4) ⟨2, rfl⟩
    norm_num at h; exact h
  have hvar : optimalInflationConst 4 = hypergeomVariationalConst 4 :=
    optimalInflationConst_eq_hypergeomVariationalConst (by decide : 2 ≤ 4)
  have hle_gamma : optimalInflationConst 4 ≤ gammaN 4 :=
    optimalInflationConst_le_gammaN (by decide : 2 ≤ 4)
  have hgamma4 : gammaN 4 = 13 / 9 := by
    rw [gammaN_of_even (by decide : 2 ≤ 4) ⟨2, rfl⟩]; norm_num [Finset.sum_Ico_succ_top]
  have hlt_barber : gammaN 4 < 1 + barberEps 4 :=
    gammaN_lt_one_add_barberEps (by decide : 3 ≤ 4)
  have hbarber4 : 1 + barberEps 4 = 36 / 23 := by
    rw [one_add_barberEps_eq (by decide : 2 ≤ 4)]; norm_num [harmonic]
  have hcov : ∫ x, ((x 0 + 1) / 2 - (2 : ℝ) / 4) * ((x 1 + 1) / 2 - (2 : ℝ) / 4)
      ∂hammingSliceMeasure 4 2 = -(1 / 12) := by
    have h24 : (2 : ℝ) / 4 = ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
    rw [h24, hammingSlice_indicator_cov (by decide : 2 ≤ 4) (by decide : 2 ≤ 4)
      (by decide : (0 : Fin 4) ≠ 1)]
    norm_num
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -1, 0]
  have hw_ne : projOnesOrth (zeroPad (by decide : 3 ≤ 4) w) ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) h0
    simp only [projOnesOrth_ofLp, Fin.sum_univ_four, WithLp.ofLp_zero, Pi.zero_apply] at hval
    have hz0 : (zeroPad (by decide : 3 ≤ 4) w).ofLp 0 = 2 := by
      rw [zeroPad_ofLp_lt (by decide : 3 ≤ 4) w 0 (by decide)]; simp [w]
    have hz1 : (zeroPad (by decide : 3 ≤ 4) w).ofLp 1 = -1 := by
      rw [zeroPad_ofLp_lt (by decide : 3 ≤ 4) w 1 (by decide)]; simp [w]
    have hz2 : (zeroPad (by decide : 3 ≤ 4) w).ofLp 2 = 0 := by
      rw [zeroPad_ofLp_lt (by decide : 3 ≤ 4) w 2 (by decide)]; simp [w]
    have hz3 : (zeroPad (by decide : 3 ≤ 4) w).ofLp 3 = 0 :=
      zeroPad_ofLp_ge (by decide : 3 ≤ 4) w 3 (by decide)
    rw [hz0, hz1, hz2, hz3] at hval; norm_num at hval
  have htail :
      (hammingSliceMeasure 4 2).real {x |
        ‖projOnesOrth (zeroPad (by decide : 3 ≤ 4) w)‖ *
            Real.sqrt (2 * optimalInflationConst 4 * Real.log (1 / (1 / 4 : ℝ))) ≤
          ∑ i : Fin 3, w.ofLp i *
            (x (Fin.castLE (by decide : 3 ≤ 4) i) - sampleMean x)} ≤ 1 / 4 := by
    let _ : IsProbabilityMeasure (hammingSliceMeasure 4 2) :=
      isProbabilityMeasure_hammingSliceMeasure (by decide : 2 ≤ 4)
    exact measureReal_weighted_exchangeable_ge_le_optimal (by decide : 2 ≤ 4) (by decide : 3 ≤ 4)
      (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (exchangeableFamily_hammingSliceMeasure 4 2)
      (ae_coord_mem_Icc_hammingSliceMeasure (by decide : 2 ≤ 4))
      hw_ne (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
  exact ⟨⟨hge, hvar, hle_gamma, hgamma4, hlt_barber, hbarber4⟩, hcov, hw_ne, htail⟩

end Papers.arxiv_2608_04900

end

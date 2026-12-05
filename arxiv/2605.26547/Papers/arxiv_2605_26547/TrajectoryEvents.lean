module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Papers.arxiv_2605_26547.Defs
public import Papers.arxiv_2605_26547.HarmonicSums
public import Papers.arxiv_2605_26547.WeightedScan

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.SubGamma
import Papers.arxiv_2605_26547.BetaProjection
import Papers.arxiv_2605_26547.Concentration
import Papers.arxiv_2605_26547.StochasticAlgorithm
import Papers.arxiv_2605_26547.SubGaussianNoise
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Trajectory Events and Unrolled Descent for Algorithm 1

High-probability trajectory events and unrolled descent inequality for Algorithm 1
(`\label{alg:SA_1}`, Section 3 of `arXiv:2605.26547v2`):

1. Weighted-scan contraction and prefix events (`\label{lem:cE_rho}`, `\eqref{eq:cE_rho}`,
   `\eqref{eq:cE_rho_K}`): `zoEventRho`, `zoEventRhoSuffix`, `zoEventRhoPlus`,
   `measureReal_zoEventRho_joint`.
2. Unrolled descent (`\label{lem:dec_2}`, `\eqref{eq:dec_2}`): `zoActualProd`, `zoTermY`,
   `apply_zoStochIter_le_dec_2`.
3. Gaussian-norm event (`\label{lem:E_u}`, `\eqref{eq:E_u}`): `zoEventU`,
   `measureReal_zoEventU_ge_one_sub`.
4. Raw projection variance-proxy event (`\label{lem:V_up_explicit}`, `\eqref{eq:V_up_explicit}`):
   `zoVarConst`, `zoEventV`, `zoEventVHat`, `measureReal_zoEventVHat_ge_one_sub`,
   `zoEventVHat_subset_zoEventV`.
5. Quadratic noise event (`\label{lem:Q_up}`, `\eqref{eq:cE_Q_subg}`):
   `zoEventQ`, `measureReal_zoEventQ_ge_one_sub`, `sum_quadratic_noise_le_of_zoEventQ`.
6. Smoothing-bias event: `zoChiConst`, `zoEventAlpha`,
   `measureReal_zoEventAlpha_ge_one_sub`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Weighted-Scan Contraction and Prefix Events -/

section WeightedScanEvents

/-- Initial weighted-angle contraction event `\cE_{\rho_K}` (`\eqref{eq:cE_rho}`):
`exp (-2 * d * ∑ t < K, ζ_t / T_t) ≤ ρ_K`. -/
def zoEventRho {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C Γ : ℝ) (K : ℕ) : Set Ω :=
  {ω | Real.exp (-2 * (d : ℝ) * ∑ t ∈ Finset.range K,
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) ≤
      zoRho C T₀ Γ K}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventRho`. -/
@[simp, grind =]
theorem mem_zoEventRho_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C Γ : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventRho f F μ T₀ α x₀ u ξ e₀ C Γ K ↔
      Real.exp (-2 * (d : ℝ) * ∑ t ∈ Finset.range K,
        zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) ≤
          zoRho C T₀ Γ K := by rfl

/-- Suffix weighted-angle contraction event `\cE_{\rho_{K,k}}` (`\eqref{eq:cE_rho_K}`):
`exp (-2 * d * ∑ t ∈ [k + 1, K), ζ_t / T_t) ≤ ρ_{K,k}`. -/
def zoEventRhoSuffix {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C Γ : ℝ) (K k : ℕ) : Set Ω :=
  {ω | Real.exp (-2 * (d : ℝ) * ∑ t ∈ Finset.Ico (k + 1) K,
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) ≤
      zoRhoSuffix C T₀ Γ K k}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventRhoSuffix`. -/
@[simp, grind =]
theorem mem_zoEventRhoSuffix_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C Γ : ℝ} {K k : ℕ} {ω : Ω} :
    ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k ↔
      Real.exp (-2 * (d : ℝ) * ∑ t ∈ Finset.Ico (k + 1) K,
        zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) ≤
          zoRhoSuffix C T₀ Γ K k := by rfl

/-- Prefix weighted-angle upper-tail event `\cE_\rho^+`:
`d * ∑ t < K, ζ_t / T_t ≤ C * Λ + C * (Γ / T₀)` for all `1 ≤ K ≤ T`. -/
def zoEventRhoPlus {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C Γ : ℝ) (T : ℕ) : Set Ω :=
  {ω | ∀ K, 1 ≤ K → K ≤ T →
    (d : ℝ) * ∑ t ∈ Finset.range K,
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ ≤
        C * zoLambda T T₀ + C * (Γ / T₀)}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventRhoPlus`. -/
@[grind =]
theorem mem_zoEventRhoPlus_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C Γ : ℝ} {T : ℕ} {ω : Ω} :
    ω ∈ zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C Γ T ↔
      ∀ K, 1 ≤ K → K ≤ T →
        (d : ℝ) * ∑ t ∈ Finset.range K,
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ ≤
            C * zoLambda T T₀ + C * (Γ / T₀) := by rfl

/-- Simultaneous weighted-scan probability bound:
for `2 ≤ d`, `1 ≤ T`, `0 < μ ≤ L`, `0 < α`, `0 < δ < 1`, `C ≥ 2 * zoScanConst`, and
`Γ ≥ zoGammaScan T (zoStochT0 d L μ) δ`, the joint event
`(⋂ K ∈ Icc 1 T, zoEventRho ... K ∩ ⋂ k ∈ range K, zoEventRhoSuffix ... K k) ∩ zoEventRhoPlus ... T`
has probability at least `1 - δ`. -/
theorem measureReal_zoEventRho_joint
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T) {L μ α δ C Γ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (_hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (_hsc : StrongConvexOn Set.univ μ f)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 2 * zoScanConst ≤ C)
    (hΓ : zoGammaScan T (zoStochT0 d L μ) δ ≤ Γ)
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hu_law : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    let T₀ := zoStochT0 d L μ
    1 - δ ≤ P.real
      ((⋂ K ∈ Finset.Icc 1 T,
        zoEventRho f F μ T₀ α x₀ u ξ e₀ C Γ K ∩
          ⋂ k ∈ Finset.range K, zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k) ∩
        zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C Γ T) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T₀ : ℝ := zoStochT0 d L μ
  have hd1 : 1 ≤ d := by omega
  have hT₀_gt : 1 < T₀ := one_lt_zoStochT0 hd1 hμ hμL
  have hT₀_pos : 0 < T₀ := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) e₀
  have hu_adp : ∀ t, StronglyMeasurable[zoPreDirFiltration u ξ (t + 1)] (u t) := fun t ↦ by
    have h1 := (measurable_u_zoPostDirFiltration hu_meas ξ t).mono
      (zoPostDirFiltration_le_zoPostStepFiltration u ξ t) le_rfl
    rw [zoPostStepFiltration_apply] at h1
    exact h1.stronglyMeasurable
  have hu_indep : ∀ t, ProbabilityTheory.Indep (zoPreDirFiltration u ξ t)
      (MeasurableSpace.comap (u t) inferInstance) P :=
    fun t ↦ indep_zoPreDirFiltration_u hu_meas hξ_meas hindep t
  have ha_meas : ∀ t < T, StronglyMeasurable[zoPreDirFiltration u ξ t] (a t) := fun t _ ↦
    stronglyMeasurable_zoUnitDir_zoStochIter hL.le hf hF_meas hu_meas hξ_meas
      stronglyMeasurable_const
  have ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1 := fun t _ ω ↦ norm_zoUnitDir f _ he₀
  have hscan := measureReal_weighted_scan_bounds hT hd1 hT₀_gt.le hδ0 hδ1 hu_meas hu_adp
    hu_indep hu_law ha_meas ha_norm
  refine hscan.trans (measureReal_mono fun ω ⟨hlow, hpref⟩ ↦ ?_)
  have hζ_eq (t : ℕ) : (1 / ((t : ℝ) + T₀)) * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) =
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ := by
    rw [← zoDirProj_eq_sq_inner_zoUnitDir, zoTk_def, one_div_mul_eq_div]
  have hC_pos : 0 < C := by linarith [zoScanConst_pos]
  have hΓ_scan : 1 ≤ zoGammaScan T T₀ δ := one_le_zoGammaScan T hT₀_pos hδ0 hδ1.le
  have hΓ_pos : 0 < Γ := by linarith
  have hCΓ_le : 2 * zoScanConst / T₀ * zoGammaScan T T₀ δ ≤ 2 * C / T₀ * Γ :=
    mul_le_mul (div_le_div_of_nonneg_right (by linarith [zoScanConst_pos]) hT₀_pos.le)
      hΓ (by linarith) (by positivity)
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_inter_iff, Finset.mem_range]
    intro K ⟨hK1, hKT⟩; refine ⟨?_, fun k _hkK ↦ ?_⟩
    · rw [mem_zoEventRho_iff, zoRho_def]; apply Real.exp_le_exp.mpr
      have hsuf := weighted_suffix_sum_of_weighted_lower_scan hlow hK1 hKT (Nat.zero_le (K - 1))
      simp_rw [hζ_eq] at hsuf; rw [Nat.Ico_zero_eq_range] at hsuf
      have hmul := mul_le_mul_of_nonneg_left hsuf (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      have hlhs : 2 * (d : ℝ) * (1 / (2 * (d : ℝ)) * ∑ t ∈ Finset.range K, (1 / ((t : ℝ) + T₀)) -
          zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ) =
          ∑ t ∈ Finset.range K, 1 / zoTk t T₀ - 2 * zoScanConst / T₀ * zoGammaScan T T₀ δ := by
        simp only [zoTk_def]; field_simp [hd_pos.ne', hT₀_pos.ne']
      rw [hlhs] at hmul; linarith
    · rw [mem_zoEventRhoSuffix_iff, zoRhoSuffix_def]; apply Real.exp_le_exp.mpr
      by_cases hkk : k + 1 ≤ K - 1
      · have hsuf := weighted_suffix_sum_of_weighted_lower_scan hlow hK1 hKT hkk
        simp_rw [hζ_eq] at hsuf
        have hmul := mul_le_mul_of_nonneg_left hsuf (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        have hlhs : 2 * (d : ℝ) * (1 / (2 * (d : ℝ)) *
              ∑ t ∈ Finset.Ico (k + 1) K, (1 / ((t : ℝ) + T₀)) -
            zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ) =
            ∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ -
              2 * zoScanConst / T₀ * zoGammaScan T T₀ δ := by
          simp only [zoTk_def]; field_simp [hd_pos.ne', hT₀_pos.ne']
        rw [hlhs] at hmul; linarith
      · rw [Finset.Ico_eq_empty_iff.mpr (by omega)]
        simp only [Finset.sum_empty, mul_zero, neg_zero, zero_add]; positivity
  · rw [mem_zoEventRhoPlus_iff]; intro K hK1 hKT
    have hp := hpref K hK1 hKT; simp_rw [hζ_eq] at hp
    have hT₀_ge_64 : 64 ≤ T₀ := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
      dsimp [T₀]; rw [zoStochT0_def, mul_div_assoc]; nlinarith
    have hlam_ge_one : 1 ≤ zoLambda T T₀ := by
      rw [zoLambda_def]
      have hexp1 : Real.exp 1 ≤ (T : ℝ) + T₀ := by
        linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) T]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have hfirst : zoScanConst * (1 + Real.log ((T : ℝ) + T₀)) ≤ C * zoLambda T T₀ := by
      rw [← zoLambda_def]
      calc zoScanConst * (1 + zoLambda T T₀) ≤ zoScanConst * (2 * zoLambda T T₀) :=
            mul_le_mul_of_nonneg_left (by linarith) zoScanConst_pos.le
        _ ≤ C * zoLambda T T₀ := by
          rw [show zoScanConst * (2 * zoLambda T T₀) = (2 * zoScanConst) * zoLambda T T₀ by ring]
          exact mul_le_mul_of_nonneg_right hC (by linarith)
    have hsecond : zoScanConst / T₀ * zoGammaScan T T₀ δ ≤ C * (Γ / T₀) := by
      calc zoScanConst / T₀ * zoGammaScan T T₀ δ ≤ (C / T₀) * Γ :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith [zoScanConst_pos]) hT₀_pos.le)
              hΓ (by linarith) (by positivity)
        _ = C * (Γ / T₀) := by ring
    linarith

end WeightedScanEvents

/-! ### 2. Unrolled Suffix-Product Descent (`\label{lem:dec_2}`, `\eqref{eq:dec_2}`) -/

section UnrolledDescent

/-- Actual suffix product `\Pi_{K,k} := ∏ t ∈ [k + 1, K), (1 - 2d / T_t * ζ_t)`. -/
def zoActualProd {Ω Ξ : Type*} (d : ℕ) (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (K k : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ Finset.Ico (k + 1) K,
    (1 - 2 * (d : ℝ) / zoTk t T₀ *
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)

/-- Defining formula for `Papers.arxiv_2605_26547.zoActualProd`. -/
theorem zoActualProd_def {Ω Ξ : Type*} (d : ℕ) (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (K k : ℕ) (ω : Ω) :
    zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω =
      ∏ t ∈ Finset.Ico (k + 1) K,
        (1 - 2 * (d : ℝ) / zoTk t T₀ *
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) := by rfl

/-- Normalized linear martingale increment `Y_{K,k}^Π`:
`(Π_{K,k} / T_k) * (⟪gradient f (x_k ω), ⟪u_k ω, e_k ω⟫ • u_k ω⟫ / ‖u_k ω‖ ^ 2)`.
Multiplying by `4 * d / μ` recovers the linear term in `\eqref{eq:dec_2}`. -/
def zoTermY {Ω Ξ : Type*} (d : ℕ) (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (K k : ℕ) (ω : Ω) : ℝ :=
  (zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω / zoTk k T₀) *
    (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω),
      ⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ • u k ω⟫_ℝ /
        ‖u k ω‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2605_26547.zoTermY`. -/
theorem zoTermY_def {Ω Ξ : Type*} (d : ℕ) (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (K k : ℕ) (ω : Ω) :
    zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω =
      (zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω / zoTk k T₀) *
        (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω),
          ⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ • u k ω⟫_ℝ /
            ‖u k ω‖ ^ 2) := by rfl

private lemma unroll_affine_rec (Δ A B : ℕ → ℝ) (K : ℕ)
    (hA : ∀ t < K, 0 ≤ A t) (hrec : ∀ t < K, Δ (t + 1) ≤ A t * Δ t + B t) :
    Δ K ≤ (∏ t ∈ Finset.range K, A t) * Δ 0 +
      ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * B k := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK_step := hrec K (Nat.lt_succ_self K)
    have hAK := hA K (Nat.lt_succ_self K)
    have hih := ih (fun t ht ↦ hA t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hrec t (Nat.lt_succ_of_lt ht))
    have hmul := mul_le_mul_of_nonneg_left hih hAK
    have hprod0 : A K * ∏ t ∈ Finset.range K, A t = ∏ t ∈ Finset.range (K + 1), A t := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum : A K * ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * B k + B K =
        ∑ k ∈ Finset.range (K + 1), (∏ t ∈ Finset.Ico (k + 1) (K + 1), A t) * B k := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, mul_comm (A K), Finset.prod_Ico_succ_top (Finset.mem_range.mp hk)]
    calc Δ (K + 1) ≤ A K * Δ K + B K := hK_step
      _ ≤ A K * ((∏ t ∈ Finset.range K, A t) * Δ 0 +
            ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * B k) + B K := by linarith
      _ = (A K * ∏ t ∈ Finset.range K, A t) * Δ 0 +
            (A K * ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * B k + B K) := by ring
      _ = _ := by rw [hprod0, hsum]

private lemma zoStochBias_le_explicit {d : ℕ} {Ξ : Type*}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hT₀ : 0 < T₀) (hα : 0 < α)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) {ξ : Ξ}
    (hFξ : HasLipschitzGradient L (fun y ↦ F y ξ)) (k : ℕ) :
    zoStochBias F L α (zoStochStepsize μ T₀ k u) x u ξ ≤
      (d : ℝ) * L ^ 2 * α ^ 2 * ‖u‖ ^ 2 / (2 * μ * zoTk k T₀) +
        4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) := by
  have hβ2 : zoStochGradRem F α x u ξ ^ 2 ≤ (L * α / 2 * ‖u‖ ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_zoStochGradRem_le hL.le hα hFξ x u) 2
  have hη0 : 0 ≤ zoStochStepsize μ T₀ k u := zoStochStepsize_nonneg hμ.le hT₀.le k u
  have hηu : zoStochStepsize μ T₀ k u * ‖u‖ ^ 2 = 4 * (d : ℝ) / (μ * zoTk k T₀) := by
    rw [zoStochStepsize_mul_norm_sq μ T₀ k hu, zoTk_def]
  have hTk : 0 < zoTk k T₀ := zoTk_pos k hT₀
  rw [zoStochBias_apply]
  have h1 : zoStochStepsize μ T₀ k u * zoStochGradRem F α x u ξ ^ 2 / 2 ≤
      (d : ℝ) * L ^ 2 * α ^ 2 * ‖u‖ ^ 2 / (2 * μ * zoTk k T₀) :=
    calc zoStochStepsize μ T₀ k u * zoStochGradRem F α x u ξ ^ 2 / 2
        ≤ (zoStochStepsize μ T₀ k u * ‖u‖ ^ 2) * (L ^ 2 * α ^ 2 * ‖u‖ ^ 2 / 8) := by
          linarith [show zoStochStepsize μ T₀ k u * zoStochGradRem F α x u ξ ^ 2 / 2 ≤
            zoStochStepsize μ T₀ k u * (L * α / 2 * ‖u‖ ^ 2) ^ 2 / 2 by gcongr]
      _ = _ := by rw [hηu]; field_simp [hμ.ne', hTk.ne']; ring
  have h2 : L * zoStochStepsize μ T₀ k u ^ 2 * zoStochGradRem F α x u ξ ^ 2 * ‖u‖ ^ 2 ≤
      4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) :=
    calc L * zoStochStepsize μ T₀ k u ^ 2 * zoStochGradRem F α x u ξ ^ 2 * ‖u‖ ^ 2
        ≤ (zoStochStepsize μ T₀ k u * ‖u‖ ^ 2) ^ 2 * (L ^ 3 * α ^ 2 * ‖u‖ ^ 2 / 4) := by
          linarith [show L * zoStochStepsize μ T₀ k u ^ 2 * zoStochGradRem F α x u ξ ^ 2 * ‖u‖ ^ 2
            ≤ L * zoStochStepsize μ T₀ k u ^ 2 * (L * α / 2 * ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 by gcongr]
      _ = _ := by rw [hηu]; field_simp [hμ.ne', hTk.ne']
  exact add_le_add h1 h2

/-- Unrolled suffix-product descent inequality (`\label{lem:dec_2}`, `\eqref{eq:dec_2}`):
on the intersection of `\cE_{\rho_K}` and `∀ k < K, \cE_{\rho_{K,k}}`, with `1 ≤ d`,
`0 < μ ≤ L`, `0 < α`, `T₀ = zoStochT0 d L μ`, nonzero directions `u t ω ≠ 0` for `t < K`, and
`L`-smooth stochastic samples `F (·; ξ t ω)` for `t < K`, `\eqref{eq:dec_2}` holds. -/
theorem apply_zoStochIter_le_dec_2
    {Ω Ξ : Type*} {d K : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α C Γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hT₀ : T₀ = zoStochT0 d L μ)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    (he₀ : ‖e₀‖ = 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hu_ne : ∀ t < K, u t ω ≠ 0)
    (hFξ : ∀ t < K, HasLipschitzGradient L (fun y ↦ F y (ξ t ω)))
    (hEρ : ω ∈ zoEventRho f F μ T₀ α x₀ u ξ e₀ C Γ K)
    (hEρ_suf : ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k) :
    f (zoStochIter F μ T₀ α x₀ u ξ K ω) - f xStar ≤
      zoRho C T₀ Γ K * (f x₀ - f xStar) +
        ∑ k ∈ Finset.range K,
          (4 * (d : ℝ) / μ) * zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω +
        ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
          (32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) *
            (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
              ‖u k ω‖ ^ 2)) +
        ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
          ((d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
            4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2)) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos hd hL hμ
  have hT₀_val : T₀ = 32 * (d : ℝ) * L / μ := by rw [hT₀, zoStochT0_def]
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ zoStochIter F μ T₀ α x₀ u ξ t ω
  let e : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ zoStochNoise f F (x t) (ξ t ω)
  let ζ : ℕ → ℝ := fun t ↦ zoDirProj f (x t) (u t ω) e₀
  let A : ℕ → ℝ := fun t ↦ 1 - 2 * (d : ℝ) / zoTk t T₀ * ζ t
  let Δ : ℕ → ℝ := fun t ↦ f (x t) - f xStar
  let Q : ℕ → ℝ := fun k ↦
    32 * L * (d : ℝ) ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2) * (⟪u k ω, e k⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)
  let Φ : ℕ → ℝ := fun k ↦
    (d : ℝ) * L ^ 2 * α ^ 2 * ‖u k ω‖ ^ 2 / (2 * μ * zoTk k T₀) +
      4 * (d : ℝ) ^ 2 * L ^ 3 * α ^ 2 * ‖u k ω‖ ^ 2 / (μ ^ 2 * zoTk k T₀ ^ 2)
  let Lin : ℕ → ℝ := fun k ↦
    zoStochStepsize μ T₀ k (u k ω) * ⟪gradient f (x k), ⟪u k ω, e k⟫_ℝ • u k ω⟫_ℝ
  have hA_nonneg (t : ℕ) : 0 ≤ A t := by
    have hζ_nn : 0 ≤ ζ t := zoDirProj_nonneg f (x t) (u t ω) e₀
    have hζ_le : ζ t ≤ 1 := zoDirProj_le_one f (x t) (u t ω) he₀
    have hTk_ge : 32 * (d : ℝ) * L / μ ≤ zoTk t T₀ := by
      rw [zoTk_def, hT₀_val]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hTk_pos : 0 < zoTk t T₀ := zoTk_pos t hT₀_pos
    have hcoef_le : 2 * (d : ℝ) / zoTk t T₀ ≤ 1 := by
      rw [div_le_one hTk_pos]
      have _hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
      have h32 : 2 * (d : ℝ) ≤ 32 * (d : ℝ) * (L / μ) := by nlinarith
      linarith [show 32 * (d : ℝ) * L / μ = 32 * (d : ℝ) * (L / μ) by ring]
    have _hcoef_nn : 0 ≤ 2 * (d : ℝ) / zoTk t T₀ := by positivity
    dsimp [A]; nlinarith
  have hrec (t : ℕ) (ht : t < K) : Δ (t + 1) ≤ A t * Δ t + (Lin t + (Q t + Φ t)) := by
    have hη := zoStochStepsize_le_inv_eight_L hμ hL hT₀_val t (hu_ne t ht)
    have hstep := apply_zoStochIter_succ_le_normalized hL hα hμ hT₀_pos hf hsc hxStar
      (x₀ := x₀) t ω e₀ (hFξ t ht) hη
    have hquad_eq : 2 * L * zoStochStepsize μ T₀ t (u t ω) ^ 2 * ‖u t ω‖ ^ 2 *
        ⟪u t ω, e t⟫_ℝ ^ 2 = Q t := by
      have hu2_ne : ‖u t ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne t ht))
      have hTk_ne : zoTk t T₀ ≠ 0 := (zoTk_pos t hT₀_pos).ne'
      dsimp [Q, e, x]; rw [zoStochStepsize_apply, ← zoTk_def]
      field_simp [hμ.ne', hTk_ne, hu2_ne]; ring
    have hbias_le : zoStochBias F L α (zoStochStepsize μ T₀ t (u t ω)) (x t) (u t ω) (ξ t ω) ≤
        Φ t :=
      zoStochBias_le_explicit hL hμ hT₀_pos hα (hu_ne t ht) (hFξ t ht) t
    dsimp [Δ, A, Lin, ζ, e, x] at hstep hquad_eq hbias_le ⊢
    rw [← zoTk_def] at hstep; linarith
  have hunroll := unroll_affine_rec Δ A (fun k ↦ Lin k + (Q k + Φ k)) K
    (fun t _ ↦ hA_nonneg t) hrec
  have hexp_prod (s : Finset ℕ) :
      ∏ t ∈ s, A t ≤ Real.exp (-2 * (d : ℝ) * ∑ t ∈ s, ζ t / zoTk t T₀) := by
    have hle : ∏ t ∈ s, A t ≤ ∏ t ∈ s, Real.exp (-(2 * (d : ℝ) / zoTk t T₀ * ζ t)) :=
      Finset.prod_le_prod₀ (fun t _ ↦ hA_nonneg t) fun t _ ↦
        by linarith [Real.add_one_le_exp (-(2 * (d : ℝ) / zoTk t T₀ * ζ t))]
    refine hle.trans_eq ?_
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hprod_le_rho : ∏ t ∈ Finset.range K, A t ≤ zoRho C T₀ Γ K :=
    (hexp_prod (Finset.range K)).trans ((mem_zoEventRho_iff).mp hEρ)
  have hsuf_le (k : ℕ) (hk : k < K) :
      zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ≤ zoRhoSuffix C T₀ Γ K k :=
    (hexp_prod (Finset.Ico (k + 1) K)).trans ((mem_zoEventRhoSuffix_iff).mp (hEρ_suf k hk))
  have hprod_eq (k : ℕ) :
      ∏ t ∈ Finset.Ico (k + 1) K, A t = zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω := rfl
  have hΔ0_nn : 0 ≤ Δ 0 := by
    dsimp [Δ, x]; rw [zoStochIter_zero]; exact sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  have hinit_le : (∏ t ∈ Finset.range K, A t) * Δ 0 ≤ zoRho C T₀ Γ K * (f x₀ - f xStar) := by
    have h0 : Δ 0 = f x₀ - f xStar := by dsimp [Δ, x]; rw [zoStochIter_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hprod_le_rho hΔ0_nn
  have hlin_sum : ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Lin k =
      ∑ k ∈ Finset.range K, (4 * (d : ℝ) / μ) * zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hu2_ne : ‖u k ω‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne k (Finset.mem_range.mp hk)))
      have hTk_ne : zoTk k T₀ ≠ 0 := (zoTk_pos k hT₀_pos).ne'
      rw [hprod_eq, zoTermY_def]; dsimp [Lin, x, e]
      rw [zoStochStepsize_apply, ← zoTk_def]; field_simp [hμ.ne', hTk_ne, hu2_ne]
  have hsplit : ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * (Lin k + (Q k + Φ k)) =
      ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Lin k +
        ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Q k +
        ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Φ k := by
    simp only [mul_add, Finset.sum_add_distrib]; ring
  have hQ_sum : ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Q k ≤
      ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k * Q k :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hsuf_le k (Finset.mem_range.mp hk)) (by dsimp [Q]; positivity)
  have hΦ_sum : ∑ k ∈ Finset.range K, (∏ t ∈ Finset.Ico (k + 1) K, A t) * Φ k ≤
      ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k * Φ k :=
    Finset.sum_le_sum fun k hk ↦ by
      have hTk_nn : 0 ≤ zoTk k T₀ := (zoTk_pos k hT₀_pos).le
      exact mul_le_mul_of_nonneg_right (hsuf_le k (Finset.mem_range.mp hk))
        (by dsimp [Φ]; positivity)
  dsimp [Δ, x, Q, Φ, e] at hunroll hinit_le hQ_sum hΦ_sum ⊢; linarith

end UnrolledDescent

/-! ### 3. Simultaneous Gaussian-Norm Event (`\label{lem:E_u}`, `\eqref{eq:E_u}`) -/

section GaussianNormEvent

/-- Simultaneous Gaussian-norm lower-bound event `\cE_u` (`\eqref{eq:E_u}`):
`d / 2 ≤ ‖u t ω‖ ^ 2` for all `t < T`. -/
def zoEventU {Ω : Type*} (T d : ℕ) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Set Ω :=
  {ω | ∀ t < T, (d : ℝ) / 2 ≤ ‖u t ω‖ ^ 2}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventU`. -/
@[grind =]
theorem mem_zoEventU_iff {Ω : Type*} {T d : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    ω ∈ zoEventU T d u ↔ ∀ t < T, (d : ℝ) / 2 ≤ ‖u t ω‖ ^ 2 := by rfl

/-- High-probability bound for `\cE_u`:
under `1 ≤ d`, `1 ≤ T`, `0 < δ < 1`, and `16 * log (T / δ) ≤ d`, for independent standard
Gaussian directions `u`, `1 - δ ≤ P.real (zoEventU T d u)`. -/
theorem measureReal_zoEventU_ge_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log ((T : ℝ) / δ) ≤ (d : ℝ))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - δ ≤ P.real (zoEventU T d u) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun t ω ↦ ‖u t ω‖ ^ 2
  have hindep_X : ProbabilityTheory.iIndepFun X P :=
    hindep.comp (fun _ (x : EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 2) (fun _ ↦ by fun_prop)
  have hX : ∀ t < T, ProbabilityTheory.HasLaw (X t)
      (TauCeti.Probability.chiSquaredMeasure d) P := fun t _ ↦ by
    simpa [X, finrank_euclideanSpace_fin] using (hu t).norm_sq_stdGaussian
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htail := measureReal_min_chiSquared_le_le hT hd_pos hδ0 hδ1 hindep_X hX
  have hT_ne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_eq : Real.log (T : ℝ) + Real.log (1 / δ) = Real.log ((T : ℝ) / δ) := by
    rw [one_div, Real.log_inv, Real.log_div hT_pos.ne' hδ0.ne', sub_eq_add_neg]
  have _hlog_nn : 0 ≤ Real.log ((T : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT]))
  have hthresh : (d : ℝ) / 2 ≤
      (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * (Real.log (T : ℝ) + Real.log (1 / δ))) := by
    rw [hlog_eq]
    have h4 : 4 * ((d : ℝ) * Real.log ((T : ℝ) / δ)) ≤ ((d : ℝ) / 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdim hd_pos.le; nlinarith
    have hsqrt : Real.sqrt ((d : ℝ) * Real.log ((T : ℝ) / δ)) ≤ (d : ℝ) / 4 :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hnull : NullMeasurableSet (zoEventU T d u) P := by
    rw [show zoEventU T d u = ⋂ t ∈ Finset.range T, {ω | (d : ℝ) / 2 ≤ ‖u t ω‖ ^ 2} by
      ext; simp [mem_zoEventU_iff]]
    exact NullMeasurableSet.biInter (Finset.range T).countable_toSet fun t _ ↦
      (((hu t).aemeasurable.norm).pow_const 2).nullMeasurable measurableSet_Ici
  have hcompl_sub : (zoEventU T d u)ᶜ ⊆
      {ω | (Finset.range T).inf' hT_ne (fun t ↦ X t ω) ≤
        (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * (Real.log (T : ℝ) + Real.log (1 / δ)))} := by
    intro ω hω; simp only [Set.mem_compl_iff, mem_zoEventU_iff, not_forall, not_le] at hω
    rcases hω with ⟨t, ht, hlt⟩
    have hinf := Finset.inf'_le (fun s ↦ X s ω) (Finset.mem_range.mpr ht)
    dsimp [X] at hinf ⊢; linarith
  have hcompl_le : P.real (zoEventU T d u)ᶜ ≤ δ :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans htail
  rw [probReal_compl_eq_one_sub₀ hnull] at hcompl_le; linarith

end GaussianNormEvent

/-! ### 4. Raw Gaussian Projection Variance-Proxy Event -/

section RawProjectionVariance

/-- Universal numerical constant `C_V = 4 ≥ 1` in `\label{lem:V_up_explicit}`
(`\eqref{eq:V_up_explicit}`). -/
def zoVarConst : ℝ := 4

/-- Defining formula for `Papers.arxiv_2605_26547.zoVarConst`. -/
theorem zoVarConst_def : zoVarConst = 4 := by rfl

/-- Lower bound `1 ≤ zoVarConst`. -/
theorem one_le_zoVarConst : 1 ≤ zoVarConst := by
  rw [zoVarConst_def]; norm_num

/-- Raw Gaussian projection variance-proxy event `\cE_{V_K}` (`\eqref{eq:V_up_explicit}`). -/
def zoEventV {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (L σ C Γ : ℝ) (Δbar : ℕ → ℝ) (δ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Finset.range K,
    (|zoRhoSuffix C T₀ Γ K k| *
      |⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ| / zoTk k T₀ * σ) ^ 2 ≤
    zoVarConst * L * σ ^ 2 *
      (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k +
        Real.sqrt ((∑ k ∈ Finset.range K,
          (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) ^ 2) * Real.log (1 / δ)) +
        (if h : 1 ≤ K then
          (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k)
         else 0) * Real.log (1 / δ))}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventV`. -/
@[simp, grind =]
theorem mem_zoEventV_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {L σ C Γ : ℝ} {Δbar : ℕ → ℝ} {δ : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventV f F μ T₀ α x₀ u ξ L σ C Γ Δbar δ K ↔
      ∑ k ∈ Finset.range K,
        (|zoRhoSuffix C T₀ Γ K k| *
          |⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ| / zoTk k T₀ * σ) ^ 2 ≤
        zoVarConst * L * σ ^ 2 *
          (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k +
            Real.sqrt ((∑ k ∈ Finset.range K,
              (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) ^ 2) * Real.log (1 / δ)) +
            (if h : 1 ≤ K then
              (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
                (fun k ↦ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k)
             else 0) * Real.log (1 / δ)) := by rfl

/-- Relaxed Laurent–Massart event `\widehat{\cE}_{V_K}`, using the
predictable unit direction `zoUnitDir f (x_k ω) e₀`. -/
def zoEventVHat {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C Γ : ℝ) (Δbar : ℕ → ℝ) (δ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Finset.range K,
    (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) *
      ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 ≤
    zoVarConst / 2 *
      (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k +
        Real.sqrt ((∑ k ∈ Finset.range K,
          (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) ^ 2) * Real.log (1 / δ)) +
        (if h : 1 ≤ K then
          (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k)
         else 0) * Real.log (1 / δ))}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventVHat`. -/
@[simp, grind =]
theorem mem_zoEventVHat_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C Γ : ℝ} {Δbar : ℕ → ℝ} {δ : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ K ↔
      ∑ k ∈ Finset.range K,
        (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) *
          ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 ≤
        zoVarConst / 2 *
          (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k +
            Real.sqrt ((∑ k ∈ Finset.range K,
              (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) ^ 2) * Real.log (1 / δ)) +
            (if h : 1 ≤ K then
              (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
                (fun k ↦ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k)
             else 0) * Real.log (1 / δ)) := by rfl

private lemma integrable_mul_of_nonneg_condExp_le {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ) {X Y : Ω → ℝ}
    (hX_sm : StronglyMeasurable[m₁] X) (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P)
    {K : ℝ} (hK_nn : 0 ≤ K) (hY_ce : P[Y | m₁] ≤ᵐ[P] fun _ ↦ K) :
    Integrable (fun ω ↦ X ω * Y ω) P := by
  have hXY_aesm : AEStronglyMeasurable[mΩ] (fun ω ↦ X ω * Y ω) P :=
    ((hX_sm.mono hm₁).aestronglyMeasurable.mul hY_int.aestronglyMeasurable).congr
      (ae_of_all _ (Pi.mul_apply X Y))
  let S : ℕ → Set Ω := fun N ↦ {ω | X ω ≤ (N : ℝ)}
  let XN : ℕ → Ω → ℝ := fun N ↦ (S N).indicator X
  have hXN_sm (N : ℕ) : StronglyMeasurable[m₁] (XN N) :=
    hX_sm.indicator (measurableSet_le hX_sm.measurable measurable_const)
  have hXN_bd (N : ℕ) (ω : Ω) : 0 ≤ XN N ω ∧ XN N ω ≤ (N : ℝ) ∧ XN N ω ≤ X ω := by
    dsimp only [XN, S]; by_cases hω : X ω ≤ (N : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | X ω' ≤ (N : ℝ)} from hω)]
      exact ⟨hX_nn ω, hω, le_rfl⟩
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | X ω' ≤ (N : ℝ)} from hω)]
      exact ⟨le_rfl, Nat.cast_nonneg N, hX_nn ω⟩
  have hXY_N_int (N : ℕ) : Integrable (fun ω ↦ XN N ω * Y ω) P :=
    (hY_int.bdd_mul (c := (N : ℝ)) ((hXN_sm N).mono hm₁).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hXN_bd N ω).1]; exact (hXN_bd N ω).2.1)).congr
      (ae_of_all _ (Pi.mul_apply (XN N) Y))
  have hlint_bd (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (XN N ω * Y ω) ∂P ≤
      ENNReal.ofReal ((∫ ω, X ω ∂P) * K) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hXY_N_int N)
      (ae_of_all _ fun ω ↦ mul_nonneg (hXN_bd N ω).1 (hY_nn ω))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← integral_condExp hm₁]
    have hle_ae : P[fun ω ↦ XN N ω * Y ω | m₁] ≤ᵐ[P] fun ω ↦ X ω * K :=
      (condExp_mul_of_stronglyMeasurable_left (hXN_sm N) (hXY_N_int N) hY_int).mp
        (hY_ce.mono fun ω hce hp ↦ by
          change P[fun ω' ↦ XN N ω' * Y ω' | m₁] ω = XN N ω * P[Y | m₁] ω at hp; rw [hp]
          exact (mul_le_mul_of_nonneg_left hce (hXN_bd N ω).1).trans
            (mul_le_mul_of_nonneg_right (hXN_bd N ω).2.2 hK_nn))
    exact (integral_mono_ae integrable_condExp (hX_int.mul_const K) hle_ae).trans_eq
      (integral_mul_const K X)
  have hmono : ∀ᵐ ω ∂P, Monotone (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω)) :=
    ae_of_all _ fun ω N M hNM ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
      (Set.indicator_le_indicator_of_subset
        (show S N ⊆ S M from fun ω' (hω' : X ω' ≤ (N : ℝ)) ↦ hω'.trans (Nat.cast_le.mpr hNM))
        (fun ω' ↦ hX_nn ω') ω) (hY_nn ω)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω))
      atTop (nhds (ENNReal.ofReal (X ω * Y ω))) := ae_of_all _ fun ω ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (X ω)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      simp only [XN, Set.indicator_of_mem (show ω ∈ S N from hN₀.trans (Nat.cast_le.mpr hN))]⟩)
  refine ⟨hXY_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlint_top := (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (hXY_N_int N).aemeasurable.ennreal_ofReal) hmono htend) hlint_bd).trans_lt
    ENNReal.ofReal_lt_top
  simpa only [Real.norm_of_nonneg (mul_nonneg (hX_nn _) (hY_nn _))] using hlint_top

private def unitClamp {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v

private lemma measurable_unitClamp {d : ℕ} : Measurable (unitClamp (d := d)) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    (measurable_norm.inv.smul measurable_id)

private lemma norm_unitClamp_le_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖unitClamp v‖ ≤ 1 := by
  dsimp [unitClamp]; split_ifs with hv
  · exact hv
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

private lemma unitClamp_eq_of_norm_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    unitClamp v = v := by
  dsimp [unitClamp]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv.le))]

private lemma map_inner_stdGaussian_eq_gaussianReal {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun y ↦ ⟪y, v⟫_ℝ) =
      ProbabilityTheory.gaussianReal 0 1 := by
  have hL : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
    ext y; simpa [innerSL_apply_apply] using (real_inner_comm y v).symm
  rw [hL, IsGaussian.map_eq_gaussianReal (innerSL ℝ v), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hv]; simp

private lemma hasSubGammaMGF_sq_inner_sub_one_stdGaussian {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ProbabilityTheory.HasSubGammaMGF (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫_ℝ ^ 2 - 1) 2 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hlaw_z : ProbabilityTheory.HasLaw (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫_ℝ)
      (ProbabilityTheory.gaussianReal 0 1) γ :=
    ⟨(continuous_id.inner continuous_const).measurable.aemeasurable,
      map_inner_stdGaussian_eq_gaussianReal hv⟩
  have hlaw_sq : ProbabilityTheory.HasLaw (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 1) γ :=
    (⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩ :
      ProbabilityTheory.HasLaw (fun x : ℝ ↦ x ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 1) (ProbabilityTheory.gaussianReal 0 1)).comp
      hlaw_z
  have hbase := (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1).right
  simp only [NNReal.coe_one, mul_one] at hbase; rw [← hlaw_sq.map_eq] at hbase
  exact ProbabilityTheory.HasSubGammaMGF.of_map (X := fun x : ℝ ↦ x - 1) hlaw_sq.aemeasurable hbase

private lemma integrable_and_integral_exp_unitClamp_le {d : ℕ}
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (s * (⟪y, unitClamp v⟫_ℝ ^ 2 - 1)))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (s * (⟪y, unitClamp v⟫_ℝ ^ 2 - 1))
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        Real.exp (2 * s ^ 2 / (2 * (1 - 2 * s))) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let v₀ : EuclideanSpace ℝ (Fin d) := unitClamp v
  have hv₀_le : ‖v₀‖ ≤ 1 := norm_unitClamp_le_one v
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (s * (⟪y, v₀⟫_ℝ ^ 2 - 1))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (((continuous_id.inner continuous_const).measurable.pow_const 2).sub measurable_const))
  by_cases hv0 : v₀ = 0
  · have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (s * (⟪y, v₀⟫_ℝ ^ 2 - 1))) =
        fun _ ↦ Real.exp (-s) := by ext y; simp [hv0]
    rw [heq]; refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul, Real.exp_le_exp]
    have _hden : 0 < 1 - 2 * s := by linarith
    have hrhs : 0 ≤ 2 * s ^ 2 / (2 * (1 - 2 * s)) := by positivity
    linarith
  · let v₁ : EuclideanSpace ℝ (Fin d) := ‖v₀‖⁻¹ • v₀
    have hv₁_norm : ‖v₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hsg := hasSubGammaMGF_sq_inner_sub_one_stdGaussian hv₁_norm
    have hint1 := hsg.integrable_exp_mul hs0 (by simpa using hs1)
    have hmgf1 := hsg.mgf_le hs0 (by simpa using hs1)
    rw [mgf] at hmgf1
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        Real.exp (s * (⟪y, v₀⟫_ℝ ^ 2 - 1)) ≤ Real.exp (s * (⟪y, v₁⟫_ℝ ^ 2 - 1)) := fun y ↦ by
      apply Real.exp_le_exp.mpr
      have hv₀_eq : v₀ = ‖v₀‖ • v₁ := by
        dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
      have hsq_le : ⟪y, v₀⟫_ℝ ^ 2 ≤ ⟪y, v₁⟫_ℝ ^ 2 := by
        conv_lhs => rw [hv₀_eq, real_inner_smul_right, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg v₀])
      nlinarith
    have hint0 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (s * (⟪y, v₀⟫_ℝ ^ 2 - 1))) γ :=
      hint1.mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt y)
    exact ⟨hint0, (integral_mono hint0 hint1 hpt).trans (by simpa using hmgf1)⟩

private lemma condExp_exp_mul_sq_inner_sub_one_le {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (he₀ : ‖e₀‖ = 1) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    Integrable (fun ω ↦ Real.exp (s * (⟪u k ω, zoUnitDir f
      (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 - 1))) P ∧
      P[fun ω ↦ Real.exp (s * (⟪u k ω, zoUnitDir f
        (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 - 1)) | zoPreDirFiltration u ξ k] ≤ᵐ[P]
        fun _ ↦ Real.exp (2 * s ^ 2 / (2 * (1 - 2 * s))) := by
  let a : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀
  have ha_sm : StronglyMeasurable[zoPreDirFiltration u ξ k] a :=
    stronglyMeasurable_zoUnitDir_zoStochIter hL hf hF_meas hu_meas hξ_meas stronglyMeasurable_const
  have ha_m0 : Measurable a := ha_sm.measurable.mono ((zoPreDirFiltration u ξ).le k) le_rfl
  have hind_au :=
    indepFun_of_measurable_zoPreDirFiltration_u hu_meas hξ_meas hindep ha_sm.measurable
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmap : P.map (fun ω ↦ (a ω, u k ω)) = (P.map a).prod γ := by
    rw [hind_au.map_prod_eq_prod_map_map ha_m0.aemeasurable (hu_meas k).aemeasurable,
      (hu_law k).map_eq]
  let _ : IsProbabilityMeasure (P.map a) :=
    ⟨by rw [Measure.map_apply ha_m0 MeasurableSet.univ]; simp⟩
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Real.exp (s * (⟪p.2, unitClamp p.1⟫_ℝ ^ 2 - 1))
  have hg_meas : Measurable g := Real.continuous_exp.measurable.comp (measurable_const.mul
    (((continuous_inner.measurable.comp
      (measurable_snd.prodMk (measurable_unitClamp.comp measurable_fst))).pow_const 2).sub
        measurable_const))
  have hg_prod_int : Integrable g ((P.map a).prod γ) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun v ↦ (integrable_and_integral_exp_unitClamp_le hs0 hs1 v).1, ?_⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.norm.integral_prod_right'
      (Real.exp (2 * s ^ 2 / (2 * (1 - 2 * s)))) (ae_of_all _ fun v ↦ ?_)
    have heq : (fun y ↦ ‖g (v, y)‖) = fun y ↦ g (v, y) := by
      ext y; exact Real.norm_of_nonneg (Real.exp_pos _).le
    rw [heq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact (integrable_and_integral_exp_unitClamp_le hs0 hs1 v).2
  have hcomp_eq (ω : Ω) : g (a ω, u k ω) = Real.exp (s * (⟪u k ω, a ω⟫_ℝ ^ 2 - 1)) := by
    dsimp [g]; rw [unitClamp_eq_of_norm_eq_one (norm_zoUnitDir f _ he₀)]
  have hint_main : Integrable (fun ω ↦ Real.exp (s * (⟪u k ω, a ω⟫_ℝ ^ 2 - 1))) P := by
    rw [← hmap] at hg_prod_int
    simpa only [Function.comp_def, hcomp_eq] using
      hg_prod_int.comp_aemeasurable (ha_m0.prodMk (hu_meas k)).aemeasurable
  refine ⟨hint_main, ?_⟩
  have hind_m := indep_zoPreDirFiltration_u hu_meas hξ_meas hindep k
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (μ := P) ((zoPreDirFiltration u ξ).le k) ha_sm.measurable (hu_meas k) hind_m.symm
    hg_meas.stronglyMeasurable (hint_main.congr (ae_of_all _ fun ω ↦ (hcomp_eq ω).symm))
  have hce' : P[fun ω ↦ Real.exp (s * (⟪u k ω, a ω⟫_ℝ ^ 2 - 1)) | zoPreDirFiltration u ξ k] =ᵐ[P]
      fun ω ↦ ∫ y, g (a ω, y) ∂γ :=
    (condExp_congr_ae (ae_of_all _ fun ω ↦ (hcomp_eq ω).symm)).trans
      (hce.mono fun _ hω ↦ by simpa only [(hu_law k).map_eq] using hω)
  filter_upwards [hce'] with ω hω
  rw [hω]; exact (integrable_and_integral_exp_unitClamp_le hs0 hs1 (a ω)).2

private lemma integral_exp_sum_range_sq_inner_sub_one_le {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (he₀ : ‖e₀‖ = 1) {w : ℕ → ℝ≥0} (hw_bd : ∀ k < K, (w k : ℝ) ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : 2 * t < 1) (n : ℕ) (hn : n ≤ K) :
    Integrable (fun ω ↦ Real.exp (∑ k ∈ Finset.range n,
      t * (w k : ℝ) * (⟪u k ω, zoUnitDir f
        (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 - 1))) P ∧
    ∫ ω, Real.exp (∑ k ∈ Finset.range n,
      t * (w k : ℝ) * (⟪u k ω, zoUnitDir f
        (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 - 1)) ∂P ≤
      Real.exp (∑ k ∈ Finset.range n, (2 * (w k : ℝ) ^ 2) * t ^ 2 / (2 * (1 - 2 * t))) := by
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero]
    exact ⟨integrable_const (1 : ℝ), by rw [integral_const, probReal_univ, one_smul]⟩
  | succ n ih =>
    have hn_le : n ≤ K := Nat.le_of_succ_le hn
    obtain ⟨hPn_int, hPn_bd⟩ := ih hn_le
    let Pn : Ω → ℝ := fun ω ↦ Real.exp (∑ k ∈ Finset.range n,
      t * (w k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1))
    let Qn : Ω → ℝ := fun ω ↦ Real.exp (t * (w n : ℝ) * (⟪u n ω, a n ω⟫_ℝ ^ 2 - 1))
    have hPn_sm : StronglyMeasurable[zoPreDirFiltration u ξ n] Pn := by
      have hterm : ∀ k ∈ Finset.range n, Measurable[zoPreDirFiltration u ξ n]
          (fun ω ↦ t * (w k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1)) := fun k hk ↦ by
        have hk_lt : k < n := Finset.mem_range.mp hk
        have huk1 := (measurable_u_zoPostDirFiltration hu_meas ξ k).mono
          (zoPostDirFiltration_le_zoPostStepFiltration u ξ k) le_rfl
        rw [zoPostStepFiltration_apply] at huk1
        have huk := huk1.mono ((zoPreDirFiltration u ξ).mono hk_lt) le_rfl
        have hak : Measurable[zoPreDirFiltration u ξ n] (a k) :=
          (stronglyMeasurable_zoUnitDir_zoStochIter hL hf hF_meas hu_meas hξ_meas
            stronglyMeasurable_const).measurable.mono ((zoPreDirFiltration u ξ).mono hk_lt.le)
            le_rfl
        exact measurable_const.mul
          ((((continuous_inner.measurable.comp (huk.prodMk hak)).pow_const 2)).sub
            measurable_const)
      exact (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum (Finset.range n) hterm)).stronglyMeasurable
    have hsn1 : 2 * (t * (w n : ℝ)) < 1 := by
      have h1 : t * (w n : ℝ) ≤ t := mul_le_of_le_one_right ht0 (hw_bd n hn); linarith
    obtain ⟨hQn_int, hQn_ce⟩ := condExp_exp_mul_sq_inner_sub_one_le (μ := μ) (T₀ := T₀) (α := α)
      (x₀ := x₀) hL hf hF_meas hu_meas hξ_meas hu_law hindep he₀ n
      (mul_nonneg ht0 (w n).coe_nonneg) hsn1
    let M : ℝ := Real.exp ((2 * (w n : ℝ) ^ 2) * t ^ 2 / (2 * (1 - 2 * t)))
    have hQn_ce' : P[Qn | zoPreDirFiltration u ξ n] ≤ᵐ[P] fun _ ↦ M := by
      refine hQn_ce.trans (Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr ?_)
      have hden_le : 2 * (1 - 2 * t) ≤ 2 * (1 - 2 * (t * (w n : ℝ))) := by
        have h1 : t * (w n : ℝ) ≤ t := mul_le_of_le_one_right ht0 (hw_bd n hn); linarith
      rw [show 2 * (t * (w n : ℝ)) ^ 2 = (2 * (w n : ℝ) ^ 2) * t ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden_le
    have hprod_int : Integrable (fun ω ↦ Pn ω * Qn ω) P :=
      integrable_mul_of_nonneg_condExp_le ((zoPreDirFiltration u ξ).le n) hPn_sm
        (fun _ ↦ (Real.exp_pos _).le) hPn_int (fun _ ↦ (Real.exp_pos _).le) hQn_int
        (Real.exp_pos _).le hQn_ce'
    have hsplit : (fun ω ↦ Real.exp (∑ k ∈ Finset.range (n + 1),
        t * (w k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1))) = fun ω ↦ Pn ω * Qn ω := by
      ext ω; dsimp only [Pn, Qn]; rw [Finset.sum_range_succ, Real.exp_add]
    change Integrable (fun ω ↦ Real.exp (∑ k ∈ Finset.range (n + 1),
        t * (w k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1))) P ∧ _
    rw [hsplit]; refine ⟨hprod_int, ?_⟩
    have hpull := condExp_mul_of_stronglyMeasurable_left hPn_sm hprod_int hQn_int
    change P[fun ω ↦ Pn ω * Qn ω | zoPreDirFiltration u ξ n] =ᵐ[P]
      fun ω ↦ Pn ω * P[Qn | zoPreDirFiltration u ξ n] ω at hpull
    have hle_ae : P[fun ω ↦ Pn ω * Qn ω | zoPreDirFiltration u ξ n] ≤ᵐ[P] fun ω ↦ Pn ω * M :=
      hpull.mp (hQn_ce'.mono fun ω hce hp ↦ by
        rw [hp]; exact mul_le_mul_of_nonneg_left hce (Real.exp_pos _).le)
    calc ∫ ω, Pn ω * Qn ω ∂P
        = ∫ ω, P[fun ω' ↦ Pn ω' * Qn ω' | zoPreDirFiltration u ξ n] ω ∂P :=
          (integral_condExp ((zoPreDirFiltration u ξ).le n)).symm
      _ ≤ ∫ ω, Pn ω * M ∂P :=
          integral_mono_ae integrable_condExp (hPn_int.mul_const M) hle_ae
      _ = (∫ ω, Pn ω ∂P) * M := integral_mul_const M Pn
      _ ≤ Real.exp (∑ k ∈ Finset.range n, (2 * (w k : ℝ) ^ 2) * t ^ 2 / (2 * (1 - 2 * t))) * M :=
          mul_le_mul_of_nonneg_right hPn_bd (Real.exp_pos _).le
      _ = Real.exp (∑ k ∈ Finset.range (n + 1),
            (2 * (w k : ℝ) ^ 2) * t ^ 2 / (2 * (1 - 2 * t))) := by
          dsimp only [M]; rw [← Real.exp_add, Finset.sum_range_succ]

/-- High-probability bound for the relaxed Laurent–Massart event `\widehat{\cE}_{V_K}`: `1 - δ ≤
P.real (zoEventVHat ...)`. -/
theorem measureReal_zoEventVHat_ge_one_sub
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d K : ℕ} (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α C Γ δ : ℝ} (hL : 0 ≤ L) (hT₀ : 0 < T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    {Δbar : ℕ → ℝ} (hΔbar : ∀ k < K, 0 ≤ Δbar k) :
    1 - δ ≤ P.real (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ K) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k
  have hw_nn (k : ℕ) (hk : k < K) : 0 ≤ w k := by
    have hTk : 0 < zoTk k T₀ := zoTk_pos k hT₀; have hΔ := hΔbar k hk; dsimp [w]; positivity
  let wmax : ℝ := (Finset.range K).sup' hK_ne w
  have hwmax_nn : 0 ≤ wmax := (hw_nn 0 hK).trans (Finset.le_sup' w (Finset.mem_range.mpr hK))
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range K, w k * ⟪u k ω, a k ω⟫_ℝ ^ 2
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum (Finset.range K) fun k _ ↦ ?_
    have hak : Measurable (a k) :=
      (stronglyMeasurable_zoUnitDir_zoStochIter hL hf hF_meas hu_meas hξ_meas
        stronglyMeasurable_const).measurable.mono ((zoPreDirFiltration u ξ).le k) le_rfl
    exact measurable_const.mul
      ((continuous_inner.measurable.comp ((hu_meas k).prodMk hak)).pow_const 2)
  rcases eq_or_lt_of_le hwmax_nn with hwmax0 | hwmax_pos
  · have hwk0 : ∀ k ∈ Finset.range K, w k = 0 := fun k hk ↦
      le_antisymm ((Finset.le_sup' w hk).trans hwmax0.symm.le) (hw_nn k (Finset.mem_range.mp hk))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hV : 0 ≤ zoVarConst := by rw [zoVarConst_def]; norm_num
    have hW_nn : 0 ≤ ∑ k ∈ Finset.range K, w k :=
      Finset.sum_nonneg fun k hk ↦ hw_nn k (Finset.mem_range.mp hk)
    have hrhs_nn : 0 ≤ zoVarConst / 2 * (∑ k ∈ Finset.range K, w k +
        Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * Real.log (1 / δ)) +
        wmax * Real.log (1 / δ)) := by positivity
    have huniv : zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ K = Set.univ := by
      ext ω; simp only [mem_zoEventVHat_iff, Set.mem_univ, iff_true]; split_ifs
      change S ω ≤ _ at *; dsimp [w] at hrhs_nn
      rw [show S ω = 0 from Finset.sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]]
      exact hrhs_nn
    rw [huniv, probReal_univ]; linarith
  · let wbar : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (w k / wmax)
    have hwbar_coe (k : ℕ) (hk : k < K) : (wbar k : ℝ) = w k / wmax :=
      Real.coe_toNNReal _ (div_nonneg (hw_nn k hk) hwmax_nn)
    have hwbar_bd (k : ℕ) (hk : k < K) : (wbar k : ℝ) ≤ 1 := by
      rw [hwbar_coe k hk, div_le_one hwmax_pos]; exact Finset.le_sup' w (Finset.mem_range.mpr hk)
    let vbar : ℝ≥0 := 2 * ∑ k ∈ Finset.range K, wbar k ^ 2
    let S_sub : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range K, (wbar k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1)
    have hsg : ProbabilityTheory.HasSubGammaMGF S_sub vbar 2 P := by
      rw [ProbabilityTheory.hasSubGammaMGF_iff]
      have heq_fun (t : ℝ) : (fun ω ↦ Real.exp (t * S_sub ω)) = fun ω ↦ Real.exp
          (∑ k ∈ Finset.range K, t * (wbar k : ℝ) * (⟪u k ω, a k ω⟫_ℝ ^ 2 - 1)) := by
        ext ω; congr 1; dsimp [S_sub]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine ⟨fun t ht0 hct ↦ ?_, fun t ht0 hct ↦ ?_⟩
      · rw [heq_fun t]
        exact (integral_exp_sum_range_sq_inner_sub_one_le (μ := μ) (T₀ := T₀) (α := α)
          (x₀ := x₀) hL hf hF_meas hu_meas hξ_meas hu_law hindep he₀ hwbar_bd ht0
          (by simpa using hct) K le_rfl).1
      · have hstep := (integral_exp_sum_range_sq_inner_sub_one_le (μ := μ) (T₀ := T₀) (α := α)
          (x₀ := x₀) hL hf hF_meas hu_meas hξ_meas hu_law hindep he₀ hwbar_bd ht0
          (by simpa using hct) K le_rfl).2
        rw [mgf, heq_fun t]; refine hstep.trans (Real.exp_le_exp.mpr ?_)
        dsimp [vbar]; push_cast; rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    set s : ℝ := Real.log (1 / δ)
    have hs : 0 ≤ s := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hq := hsg.measureReal_gt_quantile_le hs
    rw [show Real.exp (-s) = δ by
      dsimp [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]] at hq
    have hQ_eq : (vbar : ℝ) = 2 * (∑ k ∈ Finset.range K, w k ^ 2) / wmax ^ 2 := by
      have hsum_sq : ∑ k ∈ Finset.range K, (wbar k : ℝ) ^ 2 =
          (∑ k ∈ Finset.range K, w k ^ 2) / wmax ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hwbar_coe k (Finset.mem_range.mp hk), div_pow]
      dsimp [vbar]; push_cast; rw [hsum_sq]; ring
    have hsqrt_eq : Real.sqrt (2 * (vbar : ℝ) * s) =
        2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) / wmax := by
      rw [hQ_eq, show 2 * (2 * (∑ k ∈ Finset.range K, w k ^ 2) / wmax ^ 2) * s =
          (2 / wmax) ^ 2 * ((∑ k ∈ Finset.range K, w k ^ 2) * s) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
    have hq_scaled : P.real {ω | ∑ k ∈ Finset.range K, w k +
        2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) + 2 * wmax * s < S ω} ≤ δ := by
      refine (le_of_eq ?_).trans hq
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hS_sub : S_sub ω = (S ω - ∑ k ∈ Finset.range K, w k) / wmax := by
        calc S_sub ω = ∑ k ∈ Finset.range K, (w k * ⟪u k ω, a k ω⟫_ℝ ^ 2 - w k) / wmax :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hwbar_coe k (Finset.mem_range.mp hk)]; ring
          _ = (S ω - ∑ k ∈ Finset.range K, w k) / wmax := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
      have hlhs_eq : (2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) / wmax + 2 * s) *
          wmax = 2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) + 2 * wmax * s := by
        field_simp [hwmax_pos.ne']
      rw [hS_sub, hsqrt_eq, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, lt_div_iff₀ hwmax_pos, hlhs_eq]
      constructor <;> intro hω <;> linarith
    have hq_relax : ∑ k ∈ Finset.range K, w k +
        2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) + 2 * wmax * s ≤
        zoVarConst / 2 * (∑ k ∈ Finset.range K, w k +
          Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) + wmax * s) := by
      have hW_nn : 0 ≤ ∑ k ∈ Finset.range K, w k :=
        Finset.sum_nonneg fun k hk ↦ hw_nn k (Finset.mem_range.mp hk)
      rw [zoVarConst_def]; linarith [Real.sqrt_nonneg ((∑ k ∈ Finset.range K, w k ^ 2) * s)]
    let T_bad : Set Ω := {ω | ∑ k ∈ Finset.range K, w k +
      2 * Real.sqrt ((∑ k ∈ Finset.range K, w k ^ 2) * s) + 2 * wmax * s < S ω}
    have hnull : NullMeasurableSet T_bad P := hS_meas.aemeasurable.nullMeasurable measurableSet_Ioi
    have hprob_le : 1 - δ ≤ P.real T_badᶜ := by
      rw [probReal_compl_eq_one_sub₀ hnull]; exact sub_le_sub_left hq_scaled 1
    refine hprob_le.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    rw [mem_zoEventVHat_iff]; split_ifs
    exact (le_of_not_gt (by simpa [T_bad] using hω)).trans hq_relax

/-- Deterministic inclusion `\widehat{\cE}_{V_K} ⊆ \cE_{V_K}`
whenever `f` is `L`-smooth (`0 ≤ L`), `xStar` is a global minimizer, and
`f (x_k ω) - f xStar ≤ Δ̄ k` for all `k < K`. -/
theorem zoEventVHat_subset_zoEventV
    {Ω Ξ : Type*} {d K : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α σ C Γ δ : ℝ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {Δbar : ℕ → ℝ} {ω : Ω}
    (hΔ : ∀ k < K, f (zoStochIter F μ T₀ α x₀ u ξ k ω) - f xStar ≤ Δbar k)
    (hVHat : ω ∈ zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ K) :
    ω ∈ zoEventV f F μ T₀ α x₀ u ξ L σ C Γ Δbar δ K := by
  rw [mem_zoEventVHat_iff] at hVHat; rw [mem_zoEventV_iff]
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      (|zoRhoSuffix C T₀ Γ K k| *
          |⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ| / zoTk k T₀ * σ) ^ 2 ≤
        2 * L * σ ^ 2 * ((zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) *
            ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2) := by
    let xk := zoStochIter F μ T₀ α x₀ u ξ k ω
    have hgrad_Δ : ‖gradient f xk‖ ^ 2 ≤ 2 * L * Δbar k :=
      ((hf.hasLipschitzGrad hL).norm_grad_sq_le_two_mul_sub_of_isMin hxStar xk).trans
        (mul_le_mul_of_nonneg_left (hΔ k (Finset.mem_range.mp hk)) (by positivity))
    have hinner_sq : ⟪gradient f xk, u k ω⟫_ℝ ^ 2 ≤
        2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2 := by
      by_cases hg : gradient f xk = 0
      · simp only [hg, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hΔ0 : 0 ≤ Δbar k := by
          linarith [sub_nonneg.mpr (hxStar (Set.mem_univ xk)), hΔ k (Finset.mem_range.mp hk)]
        positivity
      · have hunit : zoUnitDir f xk e₀ = ‖gradient f xk‖⁻¹ • gradient f xk := by
          rw [zoUnitDir_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hg))]
        have hid : ⟪gradient f xk, u k ω⟫_ℝ ^ 2 =
            ‖gradient f xk‖ ^ 2 * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2 := by
          rw [hunit, real_inner_smul_right, real_inner_comm (u k ω), mul_pow]
          field_simp [norm_ne_zero_iff.mpr hg]
        rw [hid]; exact mul_le_mul_of_nonneg_right hgrad_Δ (sq_nonneg _)
    have hcoef_nn : 0 ≤ zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * σ ^ 2 := by positivity
    calc (|zoRhoSuffix C T₀ Γ K k| * |⟪gradient f xk, u k ω⟫_ℝ| / zoTk k T₀ * σ) ^ 2
        = (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * σ ^ 2) * ⟪gradient f xk, u k ω⟫_ℝ ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, sq_abs, sq_abs]; ring
      _ ≤ (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * σ ^ 2) *
            (2 * L * Δbar k * ⟪u k ω, zoUnitDir f xk e₀⟫_ℝ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_sq hcoef_nn
      _ = _ := by ring
  have hsum : ∑ k ∈ Finset.range K,
      (|zoRhoSuffix C T₀ Γ K k| *
        |⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ| / zoTk k T₀ * σ) ^ 2 ≤
      2 * L * σ ^ 2 * ∑ k ∈ Finset.range K,
        (zoRhoSuffix C T₀ Γ K k ^ 2 / zoTk k T₀ ^ 2 * Δbar k) *
          ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  exact hsum.trans ((mul_le_mul_of_nonneg_left hVHat (by positivity : 0 ≤ 2 * L * σ ^ 2)).trans_eq
    (by ring))

end RawProjectionVariance

/-! ### 5. Quadratic Stochastic-Noise Event -/

section QuadraticNoiseEvent

/-- Quadratic stochastic-noise concentration event `\cE_{Q_K}` (`\eqref{eq:cE_Q_subg}`). -/
def zoEventQ {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (σ C Γ δ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Finset.range K,
    (zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2) *
      (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
        ‖u k ω‖ ^ 2) ≤
    2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2 +
      2 * σ ^ 2 * Real.log (1 / δ) *
        (if h : 1 ≤ K then
          (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2)
         else 0)}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventQ`. -/
@[simp, grind =]
theorem mem_zoEventQ_iff {Ω Ξ : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {σ C Γ δ : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K ↔
      ∑ k ∈ Finset.range K,
        (zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2) *
          (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
            ‖u k ω‖ ^ 2) ≤
        2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2 +
          2 * σ ^ 2 * Real.log (1 / δ) *
            (if h : 1 ≤ K then
              (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
                (fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2)
             else 0) := by rfl

private def fdApprox {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) (i : Fin d) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (F (x + (n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1) ξ - F x ξ)

private def stochGradMeasApprox {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox F x ξ i n : EReal)) atTop)

private lemma measurable_stochGradMeasApprox {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ stochGradMeasApprox F p.1 p.2) := by
  have hfun : Measurable (fun (p : EuclideanSpace ℝ (Fin d) × Ξ) (i : Fin d) ↦
      EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox F p.1 p.2 i n : EReal)) atTop)) := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.ereal_toReal (Measurable.liminf fun n ↦ ?_)
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
        F (p.1 + (n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1) p.2) :=
      hF.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ F p.1 p.2) :=
      hF.comp (measurable_fst.prodMk measurable_snd)
    exact (measurable_const.mul (h1.sub h2)).coe_real_ereal
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hfun

private lemma stochGradMeasApprox_eq_gradient {d : ℕ} {Ξ : Type*}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ξ : Ξ}
    (hdiff : Differentiable ℝ (fun y ↦ F y ξ)) :
    stochGradMeasApprox F x ξ = gradient (fun y ↦ F y ξ) x := by
  ext i
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (x + s • EuclideanSpace.single i (1 : ℝ)) ξ)
      ⟪gradient (fun y ↦ F y ξ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ 0 := by
    have hg' : HasFDerivAt (fun y ↦ F y ξ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient (fun y ↦ F y ξ) x))
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using (hdiff x).hasGradientAt.hasFDerivAt
    simpa [Function.comp_def] using (hg'.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  have hinner : ⟪gradient (fun y ↦ F y ξ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      gradient (fun y ↦ F y ξ) x i := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  rw [hinner] at hcomp
  have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop), Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hlim : Tendsto (fun n : ℕ ↦ fdApprox F x ξ i n)
      atTop (𝓝 (gradient (fun y ↦ F y ξ) x i)) := by
    simpa [fdApprox, Function.comp_def, smul_eq_mul, inv_inv] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hseq
  dsimp [stochGradMeasApprox]
  change EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox F x ξ i n : EReal)) atTop) = _
  rw [(EReal.tendsto_coe.mpr hlim).liminf_eq, EReal.toReal_coe]

private lemma indep_zoPreDirFiltration_sup_xi_u {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {d : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) (k : ℕ) :
    ProbabilityTheory.Indep
      (zoPreDirFiltration u ξ k ⊔ MeasurableSpace.comap (ξ k) inferInstance)
      (MeasurableSpace.comap (u k) inferInstance) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Set (ℕ ⊕ ℕ) := ({Sum.inr k} : Set (ℕ ⊕ ℕ)) ∪
    ((Sum.inl '' {s : ℕ | s < k}) ∪ (Sum.inr '' {s : ℕ | s < k}))
  have hdisj : Disjoint S ({Sum.inl k} : Set (ℕ ⊕ ℕ)) := by
    rw [Set.disjoint_singleton_right]
    rintro (heq | ⟨s, hs, heq⟩ | ⟨s, _hs, heq⟩)
    · cases heq
    · cases heq; simp only [Set.mem_ofPred_eq] at hs; omega
    · cases heq
  have hm : ∀ i, Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
      (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance) i ≤ mΩ
    | Sum.inl s => (hu s).comap_le
    | Sum.inr s => (hξ s).comap_le
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint hm hindep hdisj
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Sum.elim_inl] at hsup
  refine ProbabilityTheory.indep_of_indep_of_le_left hsup (sup_le ?_ ?_)
  · cases k with
    | zero => rw [zoPreDirFiltration_zero]; exact bot_le
    | succ s =>
      rw [zoPreDirFiltration_succ]
      refine le_trans inf_le_left (iSup₂_le fun t ht ↦ sup_le
        (le_iSup₂_of_le (Sum.inl t) (Or.inr (Or.inl ⟨t, Nat.lt_succ_of_le ht, rfl⟩)) le_rfl)
        (le_iSup₂_of_le (Sum.inr t) (Or.inr (Or.inr ⟨t, Nat.lt_succ_of_le ht, rfl⟩)) le_rfl))
  · exact le_iSup₂_of_le (Sum.inr k) (Or.inl rfl) le_rfl

private def zoNoiseApprox {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω) -
    stochGradMeasApprox F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)

private lemma measurable_zoNoiseApprox {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s)) (k : ℕ) :
    Measurable[zoPreDirFiltration u ξ (k + 1)] (zoNoiseApprox f F μ T₀ α x₀ u ξ k) := by
  have hx := (stronglyAdapted_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hF_meas hu_meas hξ_meas k).measurable.mono ((zoPreDirFiltration u ξ).mono (Nat.le_succ k))
    le_rfl
  have hg := (stronglyMeasurable_gradient_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hL hf hF_meas hu_meas hξ_meas k).measurable.mono
    ((zoPreDirFiltration u ξ).mono (Nat.le_succ k)) le_rfl
  have hξk := measurable_xi_zoPostStepFiltration u hξ_meas k
  rw [zoPostStepFiltration_apply] at hξk
  exact continuous_sub.measurable.comp (hg.prodMk
    ((measurable_stochGradMeasApprox hF_meas).comp (hx.prodMk hξk)))

private lemma comap_zoNoiseApprox_le {Ω Ξ : Type*} (m₀ m₁ : MeasurableSpace Ω)
    [MeasurableSpace Ξ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : Measurable (Function.uncurry F))
    {x : Ω → EuclideanSpace ℝ (Fin d)} {ξk : Ω → Ξ}
    (hx : Measurable[m₀] x) (hξ : Measurable[m₁] ξk)
      (hg : Measurable[m₀] (fun ω ↦ gradient f (x ω))) :
    MeasurableSpace.comap (fun ω ↦ gradient f (x ω) - stochGradMeasApprox F (x ω) (ξk ω))
      inferInstance ≤ m₀ ⊔ m₁ := by
  have hx' : Measurable[m₀ ⊔ m₁] x := hx.mono le_sup_left le_rfl
  have hξ' : Measurable[m₀ ⊔ m₁] ξk := hξ.mono le_sup_right le_rfl
  have hg' : Measurable[m₀ ⊔ m₁] (fun ω ↦ gradient f (x ω)) := hg.mono le_sup_left le_rfl
  let _ : MeasurableSpace Ω := m₀ ⊔ m₁
  exact (continuous_sub.measurable.comp (hg'.prodMk
    ((measurable_stochGradMeasApprox hF).comp (hx'.prodMk hξ')))).comap_le

private lemma indep_zoNoiseApprox {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) (k : ℕ) :
    ProbabilityTheory.Indep
      (zoPreDirFiltration u ξ k ⊔
        MeasurableSpace.comap (zoNoiseApprox f F μ T₀ α x₀ u ξ k) inferInstance)
      (MeasurableSpace.comap (u k) inferInstance) P := by
  have hx0 := (stronglyAdapted_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hF_meas hu_meas hξ_meas k).measurable
  have hg0 := (stronglyMeasurable_gradient_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hL hf hF_meas hu_meas hξ_meas k).measurable
  have hle : MeasurableSpace.comap (zoNoiseApprox f F μ T₀ α x₀ u ξ k) inferInstance ≤
      zoPreDirFiltration u ξ k ⊔ MeasurableSpace.comap (ξ k) inferInstance :=
    comap_zoNoiseApprox_le (zoPreDirFiltration u ξ k) (MeasurableSpace.comap (ξ k) inferInstance)
      hF_meas hx0 (comap_measurable (ξ k)) hg0
  exact ProbabilityTheory.indep_of_indep_of_le_left
    (indep_zoPreDirFiltration_sup_xi_u hu_meas hξ_meas hindep k) (sup_le le_sup_left hle)

private lemma ae_eq_zoNoiseApprox {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {ν : Measure Ξ} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {ξ : ℕ → Ω → Ξ} {L : ℝ}
    (hF_smooth : HasStochasticSmoothness ν L F) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P) (k : ℕ) :
    zoNoiseApprox f F μ T₀ α x₀ u ξ k =ᵐ[P]
      fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω) := by
  rw [hasStochasticSmoothness_iff] at hF_smooth
  have hqmp : MeasureTheory.QuasiMeasurePreserving (ξ k) P ν :=
    ⟨(hξ_meas k).aemeasurable, by rw [(hξ_law k).map_eq]⟩
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hqmp
    (hF_smooth.mono fun _ h ↦ h.differentiable)] with ω hω
  dsimp [zoNoiseApprox]; rw [zoStochNoise_apply, stochGradMeasApprox_eq_gradient hω]

/-- High-probability bound for the quadratic stochastic-noise event `\cE_{Q_K}`
(`\label{lem:Q_up}`, `\eqref{eq:cE_Q_subg}`). -/
theorem measureReal_zoEventQ_ge_one_sub
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α C Γ δ : ℝ} (hL : 0 ≤ L) (hT₀ : 0 < T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_subg : HasCondSubGaussianNoise ν σ f F)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    {x₀ : EuclideanSpace ℝ (Fin d)} :
    1 - δ ≤ P.real (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2
  have hw : ∀ k < K, 0 ≤ w k := fun k _ ↦
    div_nonneg (zoRhoSuffix_pos C T₀ Γ K k).le (pow_nonneg (zoTk_pos k hT₀).le 2)
  have hu_adp : ∀ k < K, Measurable[zoPreDirFiltration u ξ (k + 1)] (u k) := fun k _ ↦ by
    have h1 := (measurable_u_zoPostDirFiltration hu_meas ξ k).mono
      (zoPostDirFiltration_le_zoPostStepFiltration u ξ k) le_rfl
    rwa [zoPostStepFiltration_apply] at h1
  have he'_subg : ∀ k < K, ∀ l : ℝ, 0 < l → l < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (l * ‖zoNoiseApprox f F μ T₀ α x₀ u ξ k ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (l * ‖zoNoiseApprox f F μ T₀ α x₀ u ξ k ω‖ ^ 2) |
          zoPreDirFiltration u ξ k] ≤ᵐ[P] fun _ ↦ Real.exp (l * σ ^ 2) := by
    intro k _ l hl0 hl1
    have hint_e := integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter (μ := μ) (T₀ := T₀)
      (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hF_subg hu_meas hξ_meas hξ_law hindep k hl0 hl1
    have hce_e := condExp_exp_mul_norm_sq_zoStochNoise_zoPreDirFiltration (μ := μ) (T₀ := T₀)
      (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hF_subg hu_meas hξ_meas hξ_law hindep k hl0 hl1
    have hae_eq : (fun ω ↦ Real.exp (l * ‖zoNoiseApprox f F μ T₀ α x₀ u ξ k ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ Real.exp (l * ‖zoStochNoise f F
          (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)‖ ^ 2) :=
      (ae_eq_zoNoiseApprox f F μ T₀ α x₀ u hF_smooth hξ_meas hξ_law k).mono
        fun _ hω ↦ by dsimp only; rw [hω]
    exact ⟨hint_e.congr hae_eq.symm, (condExp_congr_ae hae_eq).le.trans hce_e⟩
  have hbase := measureReal_sum_weighted_sq_inner_div_norm_sq_le hd hK hδ0 hδ1
    hF_subg.sigma_pos hw
    (fun k _ ↦ measurable_zoNoiseApprox hL hf hF_meas hu_meas hξ_meas k)
    hu_adp (fun k _ ↦ hu_law k)
    (fun k _ ↦ indep_zoNoiseApprox hL hf hF_meas hu_meas hξ_meas hindep k) he'_subg
  let S₀ : Set Ω := {ω | ∑ k ∈ Finset.range K, w k *
      (⟪u k ω, zoNoiseApprox f F μ T₀ α x₀ u ξ k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤
    2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, w k + 2 * σ ^ 2 *
      ((Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) * Real.log (1 / δ)}
  have hset_ae : S₀ =ᵐ[P] (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K : Set Ω) := by
    filter_upwards [(Finset.eventually_all (I := Finset.range K)).mpr
      fun k _ ↦ ae_eq_zoNoiseApprox f F μ T₀ α x₀ u hF_smooth hξ_meas hξ_law k] with ω hω
    have hsum_eq : ∑ k ∈ Finset.range K, w k *
          (⟪u k ω, zoNoiseApprox f F μ T₀ α x₀ u ξ k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) =
        ∑ k ∈ Finset.range K, w k * (⟪u k ω,
          zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk]
    have hrhs_eq : 2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, w k + 2 * σ ^ 2 *
          ((Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) *
            Real.log (1 / δ) =
        2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2 +
          2 * σ ^ 2 * Real.log (1 / δ) * (if h : 1 ≤ K then (Finset.range K).sup'
            (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2) else 0) := by
      dsimp [w]; split_ifs; ring
    dsimp only [S₀]; rw [Set.mem_ofPred_eq, mem_zoEventQ_iff, hsum_eq, hrhs_eq]
  exact hbase.trans_eq (by rw [measureReal_def, measureReal_def, measure_congr hset_ae])

/-- Deterministic quadratic stochastic-noise bound on `\cE_{Q_K}`. -/
theorem sum_quadratic_noise_le_of_zoEventQ
    {Ω Ξ : Type*} {d K : ℕ} (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α σ C Γ δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hEQ : ω ∈ zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K) :
    ∑ k ∈ Finset.range K,
      (zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2) *
        (|⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ| ^ 2 /
          ‖u k ω‖ ^ 2) ≤
      2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2 +
        2 * σ ^ 2 * Real.log (1 / δ) *
          (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2) := by
  rw [mem_zoEventQ_iff] at hEQ; split_ifs at hEQ; simpa only [sq_abs] using hEQ

end QuadraticNoiseEvent

/-! ### 6. Smoothing-Bias Chi-Square Event -/

section SmoothingBiasEvent

/-- Universal numerical constant `C_χ = 2 ≥ 1` in `\label{lem:alp_term_up}`. -/
def zoChiConst : ℝ := 2

/-- Defining formula for `Papers.arxiv_2605_26547.zoChiConst`. -/
theorem zoChiConst_def : zoChiConst = 2 := by rfl

/-- Lower bound `1 ≤ zoChiConst`. -/
theorem one_le_zoChiConst : 1 ≤ zoChiConst := by
  rw [zoChiConst_def]; norm_num

/-- Smoothing-bias chi-square concentration event `\cE_{\alpha_K}`,
with `c₁ = d * L ^ 2 / (2 * μ)` and `c₂ = 4 * d ^ 2 * L ^ 3 / μ ^ 2`. -/
def zoEventAlpha {Ω : Type*} {d : ℕ} (L μ T₀ C Γ δ : ℝ) (K : ℕ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Set Ω :=
  {ω | ∑ k ∈ Finset.range K,
    (zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
      (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)) * ‖u k ω‖ ^ 2 ≤
    zoChiConst * (d : ℝ) *
      (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
        (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
          (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2) +
        Real.sqrt (Real.log (1 / δ) * ∑ k ∈ Finset.range K,
          (zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
            (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)) ^ 2) +
        Real.log (1 / δ) *
          (if h : 1 ≤ K then
            (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
              (fun k ↦ zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
                (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2))
           else 0))}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventAlpha`. -/
@[simp, grind =]
theorem mem_zoEventAlpha_iff {Ω : Type*} {d : ℕ} {L μ T₀ C Γ δ : ℝ} {K : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    ω ∈ zoEventAlpha L μ T₀ C Γ δ K u ↔
      ∑ k ∈ Finset.range K,
        (zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
          (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)) * ‖u k ω‖ ^ 2 ≤
        zoChiConst * (d : ℝ) *
          (∑ k ∈ Finset.range K, zoRhoSuffix C T₀ Γ K k *
            (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
              (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2) +
            Real.sqrt (Real.log (1 / δ) * ∑ k ∈ Finset.range K,
              (zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
                (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)) ^ 2) +
            Real.log (1 / δ) *
              (if h : 1 ≤ K then
                (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega))
                  (fun k ↦ zoRhoSuffix C T₀ Γ K k * (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ +
                    (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2))
               else 0)) := by rfl

/-- High-probability bound for `\cE_{\alpha_K}`:
for `1 ≤ d`, `1 ≤ K`, `0 ≤ L`, `0 < μ`, `0 < T₀`, `0 < δ < 1`, and mutually independent standard
Gaussian directions `u`, `1 - δ ≤ P.real (zoEventAlpha L μ T₀ C Γ δ K u)`. -/
theorem measureReal_zoEventAlpha_ge_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) {L μ T₀ C Γ δ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hT₀ : 0 < T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ k, ProbabilityTheory.HasLaw (u k)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - δ ≤ P.real (zoEventAlpha L μ T₀ C Γ δ K u) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ K k *
    (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ + (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)
  have hw : ∀ k < K, 0 ≤ w k := fun k _ ↦ by
    have hTk : 0 < zoTk k T₀ := zoTk_pos k hT₀
    have hrho : 0 ≤ zoRhoSuffix C T₀ Γ K k := (zoRhoSuffix_pos C T₀ Γ K k).le
    dsimp [w]; positivity
  have hbase := measureReal_weighted_norm_sq_stdGaussian_le_ge_one_sub hd hK hδ0 hδ1 hw hindep hu
  have hK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  refine hbase.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  rw [mem_zoEventAlpha_iff]; split_ifs
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hW_nn : 0 ≤ ∑ k ∈ Finset.range K, w k :=
    Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have h1 : (d : ℝ) * ∑ k ∈ Finset.range K, w k ≤
      2 * (d : ℝ) * ∑ k ∈ Finset.range K, w k := by nlinarith
  have hS_nn : 0 ≤ Real.log (1 / δ) * ∑ k ∈ Finset.range K, w k ^ 2 :=
    mul_nonneg hlog (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : Real.sqrt ((d : ℝ) * (∑ k ∈ Finset.range K, w k ^ 2) * Real.log (1 / δ)) ≤
      (d : ℝ) * Real.sqrt (Real.log (1 / δ) * ∑ k ∈ Finset.range K, w k ^ 2) := by
    rw [show (d : ℝ) * (∑ k ∈ Finset.range K, w k ^ 2) * Real.log (1 / δ) =
        (d : ℝ) * (Real.log (1 / δ) * ∑ k ∈ Finset.range K, w k ^ 2) by ring]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith) hS_nn)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsup_nn := (hw 0 hK).trans (Finset.le_sup' w (Finset.mem_range.mpr hK))
  have h3 : (Finset.range K).sup' hK_ne w * Real.log (1 / δ) ≤
      (d : ℝ) * (Real.log (1 / δ) * (Finset.range K).sup' hK_ne w) := by
    rw [mul_comm (Real.log (1 / δ))]
    exact le_mul_of_one_le_left (mul_nonneg hsup_nn hlog) hd1
  have hω' : ∑ k ∈ Finset.range K, w k * ‖u k ω‖ ^ 2 ≤
      (d : ℝ) * ∑ k ∈ Finset.range K, w k +
        2 * Real.sqrt ((d : ℝ) * (∑ k ∈ Finset.range K, w k ^ 2) * Real.log (1 / δ)) +
        2 * ((Finset.range K).sup' hK_ne w) * Real.log (1 / δ) := hω
  rw [zoChiConst_def]; linarith

end SmoothingBiasEvent

end Papers.arxiv_2605_26547

end

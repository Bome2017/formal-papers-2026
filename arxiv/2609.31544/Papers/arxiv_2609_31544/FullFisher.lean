module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_31544.Defs
public import Papers.arxiv_2609_31544.UnconstrainedFlow
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Local Multivariate Fisher Information Expansion of Jeffreys Divergence

This module formalizes the pointwise log-density score, score Fisher matrix, equivalence with
`InformationTheory.fisherMatrix`, zero expected score, Bartlett Hessian identity, Fisher matrix
continuity, directed Kullback--Leibler and full Jeffreys $o(\|h\|^2)$ Taylor expansions, the
end-to-end unconstrained flow-matching Fisher correspondence, and a multivariate Gaussian location
non-vacuity check from Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural
Representational Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `logDensityScore`, `scoreFisherMatrix`, `scoreFisherMatrix_eq_fisherMatrix`,
  `posSemidef_scoreFisherMatrix`: pointwise score, score Fisher matrix, and `fisherMatrix` link.
- `integral_logDensityScore_eq_zero`, `scoreFisherMatrix_apply_eq_neg_integral_hessian`,
  `tendsto_scoreFisherMatrix_add`, `isLittleO_toReal_klDiv_sub_half_scoreFisherMatrix`,
  `isLittleO_toReal_klDiv_rev_sub_half_scoreFisherMatrix`,
  `isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix`,
  `isLittleO_flowJeffreysReal_sub_scoreFisherMatrix`,
  `isLittleO_unconstrainedEndpointLaw_sub_scoreFisherMatrix`: Bartlett identities, Fisher
  continuity, local multivariate Fisher expansions, and unconstrained FM Fisher correspondence.
- `gaussLocPDF`, `scoreFisherMatrix_gaussLocPDF_zero`, `isLittleO_toReal_jeffreysDiv_gaussLocPDF`,
  `exists_gaussianLocation_fullFisher`: 2D Gaussian location non-vacuity check with $J(0) = I$.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A: unconstrained endpoint recovery and
    multivariate Fisher information expansion $D_{\mathrm{J}}(q_\theta^{\mathrm{uncon}},
    q_{\theta + h}^{\mathrm{uncon}}) = h^\top J(\theta) h + o(\|h\|^2)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Asymptotics Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Score Fisher Matrix and Bartlett Identities -/

section ScoreDefinitions

variable {κ Ω : Type*} [DecidableEq κ] [MeasurableSpace Ω]

/-- Pointwise log-likelihood score component $\partial_{\theta_i} \log f_\theta(x)$. -/
def logDensityScore (f : (κ → ℝ) → Ω → ℝ) (θ : κ → ℝ) (x : Ω) (i : κ) : ℝ :=
  fderiv ℝ (fun ξ ↦ Real.log (f ξ x)) θ (Pi.single i 1)

omit [MeasurableSpace Ω] in
lemma logDensityScore_def (f : (κ → ℝ) → Ω → ℝ) (θ : κ → ℝ) (x : Ω) (i : κ) :
    logDensityScore f θ x i = fderiv ℝ (fun ξ ↦ Real.log (f ξ x)) θ (Pi.single i 1) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem logDensityScore_apply (f : (κ → ℝ) → Ω → ℝ) (θ : κ → ℝ) (x : Ω) (i : κ) :
    logDensityScore f θ x i = fderiv ℝ (fun ξ ↦ Real.log (f ξ x)) θ (Pi.single i 1) := by rfl

/-- Classical score Fisher information matrix $J_{ij}(\theta) =
\mathbb{E}_{P_\theta}[s_i(X; \theta) s_j(X; \theta)]$ for density family `f` with respect to
reference measure `ν`. -/
def scoreFisherMatrix (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ∫ x, logDensityScore f θ x i * logDensityScore f θ x j
    ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))

lemma scoreFisherMatrix_def (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) :
    scoreFisherMatrix f ν θ = Matrix.of fun i j ↦
      ∫ x, logDensityScore f θ x i * logDensityScore f θ x j
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)) := by rfl

@[simp, grind =]
theorem scoreFisherMatrix_apply (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) (i j : κ) :
    scoreFisherMatrix f ν θ i j = ∫ x, logDensityScore f θ x i * logDensityScore f θ x j
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)) := by rfl

@[simp]
theorem scoreFisherMatrix_transpose (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) :
    (scoreFisherMatrix f ν θ)ᵀ = scoreFisherMatrix f ν θ := by
  ext i j; simp only [Matrix.transpose_apply, scoreFisherMatrix_apply, mul_comm]

theorem isSymm_scoreFisherMatrix (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) :
    (scoreFisherMatrix f ν θ).IsSymm := scoreFisherMatrix_transpose f ν θ

theorem isHermitian_scoreFisherMatrix (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ) :
    (scoreFisherMatrix f ν θ).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_scoreFisherMatrix f ν θ

/-- When a continuous linear score operator `S : (κ → ℝ) →L[ℝ] Lp ℝ 2 (P θ)` represents
`logDensityScore f θ · i` on coordinate directions, `scoreFisherMatrix f ν θ` coincides with
`InformationTheory.fisherMatrix S`. -/
theorem scoreFisherMatrix_eq_fisherMatrix (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω) (θ : κ → ℝ)
    (S : (κ → ℝ) →L[ℝ] Lp ℝ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)))
    (hS : ∀ i : κ, (S (Pi.single i 1) : Ω → ℝ) =ᵐ[ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)]
      fun x ↦ logDensityScore f θ x i) :
    scoreFisherMatrix f ν θ = InformationTheory.fisherMatrix S := by
  ext i j; rw [scoreFisherMatrix_apply, InformationTheory.fisherMatrix_apply_eq_integral]
  exact integral_congr_ae ((hS i).mul (hS j)).symm

/-- Whenever all pairwise score products are integrable under the tilted density measure,
`scoreFisherMatrix f ν θ` is positive semidefinite. -/
theorem posSemidef_scoreFisherMatrix [Finite κ] (f : (κ → ℝ) → Ω → ℝ) (ν : Measure Ω)
    (θ : κ → ℝ)
    (hint : ∀ i j : κ, Integrable (fun x ↦ logDensityScore f θ x i * logDensityScore f θ x j)
      (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))) :
    (scoreFisherMatrix f ν θ).PosSemidef := by
  have := Fintype.ofFinite κ; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_scoreFisherMatrix f ν θ, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, scoreFisherMatrix_apply, Finset.mul_sum]
  have hint' (i j : κ) := ((hint i j).mul_const (v j)).const_mul (v i)
  simp_rw [← integral_mul_const, ← integral_const_mul,
    ← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint' _ j]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint' i j]
  refine integral_nonneg fun x ↦
    (sq_nonneg (∑ i : κ, v i * logDensityScore f θ x i)).trans_eq ?_
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end ScoreDefinitions

/-! ### 2. Expected Score Centering and Bartlett Hessian Identity -/

section BartlettIdentities

private lemma integrableOn_of_integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} {g : Ω → ℝ} (hg : ∫ x in supp, g x ∂ν = 1) : IntegrableOn g supp ν := by
  by_contra h; rw [integral_undef h] at hg; norm_num at hg

private lemma integrable_of_eq_zero_off {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {g : Ω → ℝ} (hg_int : IntegrableOn g supp ν)
    (hg_zero : ∀ x, x ∉ supp → g x = 0) :
    Integrable g ν ∧ ∫ x, g x ∂ν = ∫ x in supp, g x ∂ν := by
  have hind : g = supp.indicator g := by ext x; by_cases hx : x ∈ supp <;> simp [hx, hg_zero]
  refine ⟨hind ▸ (integrable_indicator_iff hsupp).mpr hg_int, ?_⟩
  conv_lhs => rw [hind]; exact integral_indicator hsupp

private lemma withDensity_eq_restrict_withDensity {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {g : Ω → ℝ} (hg_zero : ∀ x, x ∉ supp → g x = 0) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      (ν.restrict supp).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator hs, ← lintegral_indicator (hs.inter hsupp)]
  congr 1; ext x; by_cases hxs : x ∈ s <;> by_cases hxp : x ∈ supp <;> simp [hxs, hxp, hg_zero]

private lemma isProbabilityMeasure_densMeas {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {g : Ω → ℝ} (hg_pos : ∀ x ∈ supp, 0 < g x)
    (hg_zero : ∀ x, x ∉ supp → g x = 0) (hg_one : ∫ x in supp, g x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have h1 := integrable_of_eq_zero_off hsupp (integrableOn_of_integral_eq_one hg_one) hg_zero
  have hg_nn : 0 ≤ᵐ[ν] g := .of_forall fun x ↦ by
    change 0 ≤ g x; by_cases hx : x ∈ supp <;> [exact (hg_pos x hx).le; rw [hg_zero x hx]]
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h1.1 hg_nn, h1.2.trans hg_one, ENNReal.ofReal_one]⟩

private lemma integral_densMeas_eq_restrict {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g ν)
    (hg_pos : ∀ x ∈ supp, 0 < g x) (hg_zero : ∀ x, x ∉ supp → g x = 0) (φ : Ω → ℝ) :
    ∫ x, φ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x in supp, g x * φ x ∂ν := by
  rw [withDensity_eq_restrict_withDensity hsupp hg_zero,
    integral_withDensity_eq_integral_toReal_smul₀ hg_meas.restrict.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hsupp fun x hx ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hg_pos x hx).le]

private lemma integrable_densMeas_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g ν)
    (hg_pos : ∀ x ∈ supp, 0 < g x) (hg_zero : ∀ x, x ∉ supp → g x = 0) (φ : Ω → ℝ) :
    Integrable φ (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      IntegrableOn (fun x ↦ g x * φ x) supp ν := by
  rw [withDensity_eq_restrict_withDensity hsupp hg_zero,
    integrable_withDensity_iff_integrable_smul₀' hg_meas.restrict.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrableOn_congr_fun
    (fun x hx ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (hg_pos x hx).le]) hsupp

private lemma aestronglyMeasurable_fderiv_apply {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U)
    {ξ : κ → ℝ} (hξ : ξ ∈ U) {g : (κ → ℝ) → Ω → ℝ}
    (hg_meas : ∀ η ∈ U, AEStronglyMeasurable (g η) (ν.restrict supp))
    (hg_diff : ∀ x ∈ supp, DifferentiableAt ℝ (fun η ↦ g η x) ξ) (v : κ → ℝ) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun η ↦ g η x) ξ v) (ν.restrict supp) := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU ξ hξ
  rcases eq_or_ne v 0 with rfl | _
  · simp only [map_zero]; exact aestronglyMeasurable_const
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((by simpa using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖v‖ : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1)⁻¹ * ‖v‖) atTop (𝓝 0)) (Metric.ball_mem_nhds 0 hδ))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ((hg_meas
    (ξ + (((k + N : ℕ) : ℝ) + 1)⁻¹ • v) (hδU (by
      simpa [mem_ball, dist_eq_norm, norm_smul] using hN (k + N) (Nat.le_add_left N k)))).sub
    (hg_meas ξ hξ)).const_mul (((k + N : ℕ) : ℝ) + 1)) ?_
  filter_upwards [ae_restrict_mem hsupp] with x hx
  have hd : HasDerivAt (fun t : ℝ ↦ g (ξ + t • v) x) (fderiv ℝ (fun η ↦ g η x) ξ v) 0 := by
    have hd₁ : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
    have hd₂ : HasFDerivAt (fun η ↦ g η x) (fderiv ℝ (fun η ↦ g η x) ξ) (ξ + (0 : ℝ) • v) := by
      simpa using (hg_diff x hx).hasFDerivAt
    simpa [Function.comp_def] using hd₂.comp_hasDerivAt 0 hd₁
  simpa [Function.comp_def, smul_eq_mul, one_div] using hd.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N))
      (.of_forall fun k ↦ Set.mem_Ioi.mpr (div_pos one_pos (Nat.cast_add_one_pos (k + N)))))

private lemma aestronglyMeasurable_fderiv_op {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U)
    {ξ : κ → ℝ} (hξ : ξ ∈ U) {g : (κ → ℝ) → Ω → ℝ}
    (hg_meas : ∀ η ∈ U, AEStronglyMeasurable (g η) (ν.restrict supp))
    (hg_diff : ∀ x ∈ supp, DifferentiableAt ℝ (fun η ↦ g η x) ξ) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun η ↦ g η x) ξ) (ν.restrict supp) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have heq : (fun x ↦ fderiv ℝ (fun η ↦ g η x) ξ) = ∑ i : κ, fun x ↦
      (fderiv ℝ (fun η ↦ g η x) ξ (Pi.single i 1)) • (ContinuousLinearMap.proj (R := ℝ) i) := by
    ext x v; simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hv : v = ∑ i : κ, v i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [heq]; exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (aestronglyMeasurable_fderiv_apply hsupp hU hξ hg_meas hg_diff (Pi.single i 1)).smul
      aestronglyMeasurable_const

private lemma fderiv_fderiv_apply_eq {κ : Type*} [Fintype κ] {h : (κ → ℝ) → ℝ} {ξ : κ → ℝ}
    (hcd : ContDiffAt ℝ 2 h ξ) (v w : κ → ℝ) :
    fderiv ℝ (fun η ↦ fderiv ℝ h η v) ξ w = fderiv ℝ (fderiv ℝ h) ξ w v :=
  congrArg (· w) ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp ξ
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv

private lemma norm_fderiv_fderiv_apply_le {κ : Type*} [Fintype κ] {h : (κ → ℝ) → ℝ} {ξ : κ → ℝ}
    (hcd : ContDiffAt ℝ 2 h ξ) (v w : κ → ℝ) :
    ‖fderiv ℝ (fun η ↦ fderiv ℝ h η v) ξ w‖ ≤ ‖iteratedFDeriv ℝ 2 h ξ‖ * ‖v‖ * ‖w‖ := by
  rw [fderiv_fderiv_apply_eq hcd v w, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  calc ‖TauCeti.continuousMultilinearCurryFin2 ℝ (κ → ℝ) ℝ (iteratedFDeriv ℝ 2 h ξ) w v‖
      ≤ ‖TauCeti.continuousMultilinearCurryFin2 ℝ (κ → ℝ) ℝ (iteratedFDeriv ℝ 2 h ξ) w‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ 2 h ξ‖ * ‖w‖ * ‖v‖ := by
        gcongr; simpa [LinearIsometryEquiv.norm_map] using ContinuousLinearMap.le_opNorm
          (TauCeti.continuousMultilinearCurryFin2 ℝ (κ → ℝ) ℝ (iteratedFDeriv ℝ 2 h ξ)) w
    _ = ‖iteratedFDeriv ℝ 2 h ξ‖ * ‖v‖ * ‖w‖ := by ring

private lemma mul_fderiv_log_eq {κ Ω : Type*} [Fintype κ] {f : (κ → ℝ) → Ω → ℝ}
    {U : Set (κ → ℝ)} (hU : IsOpen U) {ξ : κ → ℝ} (hξ : ξ ∈ U) {x : Ω} (hf_pos : 0 < f ξ x)
    (hf_cd : ContDiffOn ℝ 3 (fun η ↦ f η x) U) (v : κ → ℝ) :
    f ξ x * fderiv ℝ (fun η ↦ Real.log (f η x)) ξ v = fderiv ℝ (fun η ↦ f η x) ξ v := by
  have hd := (hf_cd.contDiffAt (hU.mem_nhds hξ)).differentiableAt (by norm_num)
  simp only [(hd.hasFDerivAt.log hf_pos.ne').fderiv, smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul]

private lemma hasFDerivAt_dens_integral_eq_zero {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp)
    {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ} {r : ℝ} (hball : closedBall θ r ⊆ U)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    {ξ : κ → ℝ} (hξ : ξ ∈ ball θ r) :
    HasFDerivAt (fun η ↦ ∫ x in supp, f η x ∂ν) (∫ x in supp, fderiv ℝ (fun η ↦ f η x) ξ ∂ν) ξ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν.restrict supp) (s := ball θ r) (F := f)
    (F' := fun η x ↦ fderiv ℝ (fun ζ ↦ f ζ x) η) (isOpen_ball.mem_nhds hξ)
    (by filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
        exact (hf_meas η (hball (ball_subset_closedBall hη))).restrict)
    (integrableOn_of_integral_eq_one (hf_one ξ (ball_subset_closedBall hξ)))
    (aestronglyMeasurable_fderiv_op hsupp hU (hball (ball_subset_closedBall hξ))
      (fun η hη ↦ (hf_meas η hη).restrict) fun x hx ↦ ((hf_cd x hx).contDiffAt
        (hU.mem_nhds (hball (ball_subset_closedBall hξ)))).differentiableAt (by norm_num))
    (ae_restrict_of_forall_mem hsupp fun x hx η hη ↦ hB_fd η (ball_subset_closedBall hη) x hx)
    hB_int (ae_restrict_of_forall_mem hsupp fun x hx η hη ↦ ((hf_cd x hx).contDiffAt
      (hU.mem_nhds (hball (ball_subset_closedBall hη)))).differentiableAt (by norm_num)
        |>.hasFDerivAt)

private lemma aestronglyMeasurable_log_hessian_apply {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp)
    {U : Set (κ → ℝ)} (hU : IsOpen U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {ξ : κ → ℝ} (hξ : ξ ∈ U) (u v : κ → ℝ) :
    AEStronglyMeasurable (fun x ↦
      fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η u) ξ v) (ν.restrict supp) :=
  aestronglyMeasurable_fderiv_apply hsupp hU hξ (fun η hη ↦ aestronglyMeasurable_fderiv_apply hsupp
    hU hη (fun ζ hζ ↦ (Real.measurable_log.comp_aemeasurable
      (hf_meas ζ hζ).restrict.aemeasurable).aestronglyMeasurable) (fun x hx ↦
        (((hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne').contDiffAt
          (hU.mem_nhds hη)).differentiableAt (by norm_num)) u)
    (fun x hx ↦ ((((hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne').contDiffAt
      (hU.mem_nhds hξ)).fderiv_right (m := 2) (by norm_num)).clm_apply
        contDiffAt_const |>.differentiableAt (by norm_num)) v

private lemma integrableOn_mul_log_hessian_apply {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp)
    {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ} {r : ℝ} (hball : closedBall θ r ⊆ U)
    (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x) (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    {ξ₁ ξ₂ : κ → ℝ} (hξ₁ : ξ₁ ∈ closedBall θ r) (hξ₂ : ξ₂ ∈ closedBall θ r) (u v : κ → ℝ) :
    IntegrableOn (fun x ↦ f ξ₁ x *
      fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η u) ξ₂ v) supp ν := by
  refine (hB_int.const_mul (‖u‖ * ‖v‖)).mono' ((hf_meas ξ₁ (hball hξ₁)).restrict.mul
    (aestronglyMeasurable_log_hessian_apply hsupp hU hf_pos hf_meas hf_cd (hball hξ₂) u v))
    (ae_restrict_of_forall_mem hsupp fun x hx ↦ ?_)
  have hcd2 : ContDiffAt ℝ 2 (fun ζ ↦ Real.log (f ζ x)) ξ₂ := (((hf_cd x hx).log fun ζ hζ ↦
    (hf_pos ζ hζ x hx).ne').contDiffAt (hU.mem_nhds (hball hξ₂))).of_le (by norm_num)
  rw [norm_mul, Real.norm_of_nonneg (hf_pos ξ₁ (hball hξ₁) x hx).le]
  linarith [mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_apply_le hcd2 u v)
    (hf_pos ξ₁ (hball hξ₁) x hx).le, mul_le_mul_of_nonneg_left (hB_log2 ξ₁ hξ₁ ξ₂ hξ₂ x hx)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

private lemma prod_log_fderiv_eq {κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → Ω → ℝ} {U : Set (κ → ℝ)} (hU : IsOpen U) {x : Ω}
    (hf_pos : ∀ ξ ∈ U, 0 < f ξ x) (hf_cd : ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {ξ : κ → ℝ} (hξ : ξ ∈ U) (i j : κ) :
    fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ f ζ x) η (Pi.single i 1)) ξ (Pi.single j 1) =
      f ξ x * (fderiv ℝ (fun η ↦ Real.log (f η x)) ξ (Pi.single i 1) *
        fderiv ℝ (fun η ↦ Real.log (f η x)) ξ (Pi.single j 1) +
        fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ
          (Pi.single j 1)) := by
  have hd_f := (hf_cd.contDiffAt (hU.mem_nhds hξ)).differentiableAt (by norm_num)
  have hd_score : DifferentiableAt ℝ
      (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ :=
    ((((hf_cd.log fun η hη ↦ (hf_pos η hη).ne').contDiffAt (hU.mem_nhds hξ)).fderiv_right
      (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have happly := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    ((hd_f.hasFDerivAt.mul hd_score.hasFDerivAt).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hξ] with η hη
      exact (mul_fderiv_log_eq hU hη (hf_pos η hη) hf_cd (Pi.single i 1)).symm)).fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at happly
  rw [happly, ← mul_fderiv_log_eq hU hξ (hf_pos ξ hξ) hf_cd (Pi.single j 1)]; ring

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]

omit [DecidableEq κ] in
private lemma integral_fderiv_dens_apply_eq_zero {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hball : closedBall θ r ⊆ U)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    {ξ : κ → ℝ} (hξ : ξ ∈ ball θ r) (v : κ → ℝ) :
    ∫ x in supp, fderiv ℝ (fun η ↦ f η x) ξ v ∂ν = 0 := by
  have hξ_cb := ball_subset_closedBall hξ; have hξ_U := hball hξ_cb
  have hzero_fd := ((hasFDerivAt_dens_integral_eq_zero hsupp hU hball hf_one hf_meas hf_cd hB_int
    hB_fd hξ).congr_of_eventuallyEq (Eventually.mono (isOpen_ball.mem_nhds hξ) fun η hη ↦
      (hf_one η (ball_subset_closedBall hη)).symm)).unique (hasFDerivAt_const _ _)
  have hint_fd : Integrable (fun x ↦ fderiv ℝ (fun η ↦ f η x) ξ) (ν.restrict supp) :=
    hB_int.mono' (aestronglyMeasurable_fderiv_op hsupp hU hξ_U (fun η hη ↦ (hf_meas η hη).restrict)
      fun x hx ↦ ((hf_cd x hx).contDiffAt (hU.mem_nhds hξ_U)).differentiableAt (by norm_num))
      (ae_restrict_of_forall_mem hsupp fun x hx ↦ hB_fd ξ hξ_cb x hx)
  have happly := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L v) hzero_fd
  rwa [zero_apply, ContinuousLinearMap.integral_apply hint_fd] at happly

/-- **Zero expected score** under regular density families: for every coordinate $i \in \kappa$,
$\mathbb{E}_{P_\theta}[\partial_{\theta_i} \log f_\theta(X)] = 0$. -/
theorem integral_logDensityScore_eq_zero {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω} {supp : Set Ω}
    (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ} {r : ℝ}
    (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x) (i : κ) :
    ∫ x, logDensityScore f θ x i ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)) = 0 := by
  have hθ_ball : θ ∈ ball θ r := mem_ball_self hr
  have hθ_cb := ball_subset_closedBall hθ_ball; have hθ_U := hball hθ_cb
  rw [integral_densMeas_eq_restrict hsupp (hf_meas θ hθ_U)
    (fun x hx ↦ hf_pos θ hθ_U x hx) (hf_zero θ hθ_cb)]
  exact (setIntegral_congr_fun hsupp fun x hx ↦ mul_fderiv_log_eq hU hθ_U
    (hf_pos θ hθ_U x hx) (hf_cd x hx) (Pi.single i 1)).trans (integral_fderiv_dens_apply_eq_zero
    hsupp hU hball hf_one hf_meas hf_cd hB_int hB_fd hθ_ball (Pi.single i 1))

/-- **Bartlett / Hessian information identity**: under dominated second-order parameter
regularity, $J_{ij}(\theta) = -\mathbb{E}_{P_\theta}[\partial_{\theta_i}\partial_{\theta_j}
\log f_\theta(X)]$. -/
theorem scoreFisherMatrix_apply_eq_neg_integral_hessian {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) (i j : κ) :
    scoreFisherMatrix f ν θ i j = - ∫ x, fderiv ℝ (fun ξ ↦
      fderiv ℝ (fun η ↦ Real.log (f η x)) ξ (Pi.single i 1)) θ (Pi.single j 1)
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f θ x)) := by
  have hθ_ball : θ ∈ ball θ r := mem_ball_self hr
  have hθ_cb := ball_subset_closedBall hθ_ball; have hθ_U := hball hθ_cb
  have h1 : ‖(Pi.single i 1 : κ → ℝ)‖ = 1 := by simp [Pi.norm_single]
  let gi : (κ → ℝ) → Ω → ℝ := fun η x ↦ fderiv ℝ (fun ζ ↦ f ζ x) η (Pi.single i 1)
  have hgi_cd2 : ∀ η ∈ U, ∀ x ∈ supp, ContDiffAt ℝ 2 (fun ζ ↦ gi ζ x) η := fun η hη x hx ↦
    (((hf_cd x hx).contDiffAt (hU.mem_nhds hη)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const
  have hgi_meas : ∀ η ∈ U, AEStronglyMeasurable (gi η) (ν.restrict supp) := fun η hη ↦
    aestronglyMeasurable_fderiv_apply hsupp hU hη (fun ζ hζ ↦ (hf_meas ζ hζ).restrict)
      (fun x hx ↦ ((hf_cd x hx).contDiffAt (hU.mem_nhds hη)).differentiableAt (by norm_num)) _
  have hgi_bound : ∀ η ∈ ball θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun ζ ↦ gi ζ x) η‖ ≤ B x :=
    fun η hη x hx ↦ (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa [h1] using norm_fderiv_fderiv_apply_le (((hf_cd x hx).contDiffAt (hU.mem_nhds
        (hball (ball_subset_closedBall hη)))).of_le (by norm_num)) (Pi.single i 1) v).trans
      (hB_hess η (ball_subset_closedBall hη) x hx)
  have hgi_op_meas := aestronglyMeasurable_fderiv_op hsupp hU hθ_U hgi_meas fun x hx ↦
    (hgi_cd2 θ hθ_U x hx).differentiableAt (by norm_num)
  have hfd_gi := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν.restrict supp)
    (s := ball θ r) (F := gi) (F' := fun η x ↦ fderiv ℝ (fun ζ ↦ gi ζ x) η)
    (isOpen_ball.mem_nhds hθ_ball) (Eventually.mono (isOpen_ball.mem_nhds hθ_ball) fun η hη ↦
      hgi_meas η (hball (ball_subset_closedBall hη)))
    (hB_int.mono' (hgi_meas θ hθ_U) (ae_restrict_of_forall_mem hsupp fun x hx ↦ by
      simpa [h1] using (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun ζ ↦ f ζ x) θ)
        (Pi.single i (1 : ℝ))).trans (mul_le_mul_of_nonneg_right (hB_fd θ hθ_cb x hx)
          (by norm_num)))) hgi_op_meas (ae_restrict_of_forall_mem hsupp fun x hx η hη ↦
      hgi_bound η hη x hx) hB_int (ae_restrict_of_forall_mem hsupp fun x hx η hη ↦
      ((hgi_cd2 η (hball (ball_subset_closedBall hη)) x hx).differentiableAt
        (by norm_num)).hasFDerivAt)
  have hint_dgi : Integrable (fun x ↦ fderiv ℝ (fun ζ ↦ gi ζ x) θ) (ν.restrict supp) :=
    hB_int.mono' hgi_op_meas (ae_restrict_of_forall_mem hsupp fun x hx ↦ hgi_bound θ hθ_ball x hx)
  have hzero_hess := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    ((hfd_gi.congr_of_eventuallyEq (Eventually.mono (isOpen_ball.mem_nhds hθ_ball) fun η hη ↦
      (integral_fderiv_dens_apply_eq_zero hsupp hU hball hf_one hf_meas hf_cd hB_int hB_fd
        hη (Pi.single i 1)).symm)).unique (hasFDerivAt_const _ _))
  rw [zero_apply, ContinuousLinearMap.integral_apply hint_dgi] at hzero_hess
  have hterm2 := integrableOn_mul_log_hessian_apply hsupp hU hball hf_pos hf_meas hf_cd hB_int
    hB_log2 hθ_cb hθ_cb (Pi.single i 1) (Pi.single j 1)
  have hsplit_int₁ : IntegrableOn (fun x ↦
      f θ x * (logDensityScore f θ x i * logDensityScore f θ x j)) supp ν :=
    IntegrableOn.congr_fun ((hint_dgi.apply_continuousLinearMap (Pi.single j 1)).sub hterm2)
      (fun x hx ↦ by
        have hp := prod_log_fderiv_eq hU (fun η hη ↦ hf_pos η hη x hx) (hf_cd x hx) hθ_U i j
        simp only [logDensityScore_apply]; dsimp only [gi, Pi.sub_apply]; linarith) hsupp
  rw [scoreFisherMatrix_apply]
  simp_rw [integral_densMeas_eq_restrict hsupp (hf_meas θ hθ_U)
    (fun x hx ↦ hf_pos θ hθ_U x hx) (hf_zero θ hθ_cb)]
  have hcongr : ∫ x in supp, (f θ x * (logDensityScore f θ x i * logDensityScore f θ x j) +
      f θ x * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) θ
        (Pi.single j 1)) ∂ν = 0 := by
    rw [← hzero_hess]; refine setIntegral_congr_fun hsupp fun x hx ↦ ?_
    simp_rw [logDensityScore_apply]; dsimp only [gi]; rw [← mul_add]
    exact (prod_log_fderiv_eq hU (fun η hη ↦ hf_pos η hη x hx) (hf_cd x hx) hθ_U i j).symm
  rw [MeasureTheory.integral_add hsplit_int₁ hterm2] at hcongr; linarith

end BartlettIdentities

/-! ### 3. Fisher Matrix Continuity and Local KL / Jeffreys Expansions -/

section FisherContinuityAndExpansions

private lemma tendsto_const_add_nhds_zero {κ : Type*} (θ : κ → ℝ) :
    Tendsto (fun h : κ → ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
  simpa only [add_zero] using ((continuous_const_add θ).continuousAt (x := 0)).tendsto

private lemma klDiv_densMeas_ac_and_llr {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {f₁ f₂ : Ω → ℝ}
    (hf₁_pos : ∀ x ∈ supp, 0 < f₁ x) (hf₁_zero : ∀ x ∉ supp, f₁ x = 0)
    (hf₁_one : ∫ x in supp, f₁ x ∂ν = 1) (hf₁_meas : AEStronglyMeasurable f₁ ν)
    (hf₂_pos : ∀ x ∈ supp, 0 < f₂ x) (hf₂_zero : ∀ x ∉ supp, f₂ x = 0)
    (hf₂_one : ∫ x in supp, f₂ x ∂ν = 1) (hf₂_meas : AEStronglyMeasurable f₂ ν) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ∧
      IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ≪
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      llr (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) =ᵐ[ν.withDensity fun x ↦
          ENNReal.ofReal (f₁ x)] fun x ↦ Real.log (f₁ x) - Real.log (f₂ x) := by
  have hP1 := isProbabilityMeasure_densMeas hsupp hf₁_pos hf₁_zero hf₁_one
  have hP2 := isProbabilityMeasure_densMeas hsupp hf₂_pos hf₂_zero hf₂_one
  let q : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₁ x / f₂ x)
  have hq_meas : AEMeasurable q (ν.restrict supp) :=
    (hf₁_meas.restrict.aemeasurable.div hf₂_meas.restrict.aemeasurable).ennreal_ofReal
  have hac {g : Ω → ℝ} (hz : ∀ x ∉ supp, g x = 0) :
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) ≪ ν.restrict supp := by
    rw [withDensity_eq_restrict_withDensity hsupp hz]; exact withDensity_absolutelyContinuous _ _
  have hP1_eq : (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) =
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).withDensity q := by
    rw [withDensity_eq_restrict_withDensity hsupp hf₁_zero,
      withDensity_eq_restrict_withDensity hsupp hf₂_zero,
      ← withDensity_mul₀ hf₂_meas.restrict.aemeasurable.ennreal_ofReal hq_meas]
    refine withDensity_congr_ae ?_; filter_upwards [ae_restrict_mem hsupp] with x hx
    dsimp only [Pi.mul_apply, q]
    rw [← ENNReal.ofReal_mul (hf₂_pos x hx).le, mul_div_cancel₀ _ (hf₂_pos x hx).ne']
  have h12 : (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ≪
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
    rw [hP1_eq]; exact withDensity_absolutelyContinuous _ _
  have hrn := (Measure.rnDeriv_withDensity₀ (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))
    (hq_meas.mono_ac (hac hf₂_zero))).filter_mono h12.ae_le
  rw [← hP1_eq] at hrn; refine ⟨hP1, hP2, h12, ?_⟩
  filter_upwards [hrn, (ae_restrict_mem hsupp).filter_mono (hac hf₁_zero).ae_le] with x hqx hx
  rw [MeasureTheory.llr_def]; dsimp only
  rw [hqx, ENNReal.toReal_ofReal (div_pos (hf₁_pos x hx) (hf₂_pos x hx)).le,
    Real.log_div (hf₁_pos x hx).ne' (hf₂_pos x hx).ne']

private lemma abs_taylor_two_remainder_le {κ : Type*} [Fintype κ] {U : Set (κ → ℝ)}
    (hU : IsOpen U) {g : (κ → ℝ) → ℝ} (hg_cd : ContDiffOn ℝ 2 g U) {ξ₁ ξ₂ : κ → ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ξ₁ + t • (ξ₂ - ξ₁) ∈ U) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 g (ξ₁ + t • (ξ₂ - ξ₁)) - iteratedFDeriv ℝ 2 g ξ₁‖ ≤ M) :
    |g ξ₂ - g ξ₁ - fderiv ℝ g ξ₁ (ξ₂ - ξ₁) -
      2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ g η (ξ₂ - ξ₁)) ξ₁ (ξ₂ - ξ₁)| ≤
      2⁻¹ * M * ‖ξ₂ - ξ₁‖ ^ 2 := by
  let w : κ → ℝ := ξ₂ - ξ₁; let γ : ℝ → κ → ℝ := fun t ↦ ξ₁ + t • w
  let φ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun η ↦ fderiv ℝ g η w) (γ t) w
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ''_cont : ContinuousOn φ'' (Icc 0 1) := fun t ht ↦ by
    have hcd1 : ContDiffAt ℝ 1 (fun η ↦ fderiv ℝ g η w) (γ t) :=
      ((hg_cd.contDiffAt (hU.mem_nhds (hseg t ht))).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const
    have hc : ContinuousAt (fun η ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ g ζ w) η w) (γ t) :=
      ((hcd1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    exact (hc.comp hγ_cont.continuousAt).continuousWithinAt
  have hcont_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * φ'' t) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact
      (continuous_const.sub continuous_id).continuousOn.mul hφ''_cont)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (γ s) + (1 - s) * fderiv ℝ g (γ s) w) ((1 - t) * φ'' t) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hcd := hg_cd.contDiffAt (hU.mem_nhds (hseg t ht))
    have hγ : HasDerivAt γ w t := by simpa [γ] using ((hasDerivAt_id t).smul_const w).const_add ξ₁
    have hfd : HasFDerivAt (fun η ↦ fderiv ℝ g η w) (fderiv ℝ (fun η ↦ fderiv ℝ g η w) (γ t))
        (γ t) := (((hcd.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := w))).differentiableAt (by norm_num)).hasFDerivAt
    refine (((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (by
        simpa only [Function.comp_def] using hfd.comp_hasDerivAt t hγ))).congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int
  rw [show g (γ 1) + (1 - 1) * fderiv ℝ g (γ 1) w = g ξ₂ by simp [γ, w],
    show g (γ 0) + (1 - 0) * fderiv ℝ g (γ 0) w = g ξ₁ + fderiv ℝ g ξ₁ w by simp [γ]] at hftc
  have hint1m : ∫ t in (0 : ℝ)..1, (1 - t) = 2⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t ↦ 1 - t)
      (f := fun s ↦ s - s ^ 2 / 2) (fun t _ ↦ ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring))
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num
  have hlin_int (c : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hrem_eq : g ξ₂ - g ξ₁ - fderiv ℝ g ξ₁ w - 2⁻¹ * φ'' 0 =
      ∫ t in (0 : ℝ)..1, (1 - t) * (φ'' t - φ'' 0) := by
    have hsub := intervalIntegral.integral_sub hcont_int (hlin_int (φ'' 0))
    simp_rw [← mul_sub] at hsub
    rw [hftc, intervalIntegral.integral_mul_const, hint1m] at hsub; rw [hsub]; ring
  have hcd_ξ₁ := hg_cd.contDiffAt (hU.mem_nhds (by simpa [γ] using hseg 0 (by norm_num)))
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |(1 - t) * (φ'' t - φ'' 0)| ≤ (1 - t) * (M * ‖w‖ ^ 2) := by
    intro t ht; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [abs_mul, abs_of_nonneg h1t]; refine mul_le_mul_of_nonneg_left ?_ h1t
    rw [show φ'' t - φ'' 0 = (fderiv ℝ (fderiv ℝ g) (γ t) - fderiv ℝ (fderiv ℝ g) ξ₁) w w by
      dsimp only [φ'', γ]; rw [zero_smul, add_zero, fderiv_fderiv_apply_eq (hg_cd.contDiffAt
        (hU.mem_nhds (hseg t ht))) w w, fderiv_fderiv_apply_eq hcd_ξ₁ w w, sub_apply, sub_apply],
      ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ g) (γ t) - fderiv ℝ (fderiv ℝ g) ξ₁) w w‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (γ t) - fderiv ℝ (fderiv ℝ g) ξ₁‖ * ‖w‖ * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g ξ₁‖ * ‖w‖ ^ 2 := by
          rw [TauCeti.norm_fderiv_fderiv_sub]; ring
      _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (hM t ht) (sq_nonneg _)
  change |g ξ₂ - g ξ₁ - fderiv ℝ g ξ₁ w - 2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ g η w) ξ₁ w| ≤
    2⁻¹ * M * ‖w‖ ^ 2
  rw [← show φ'' 0 = fderiv ℝ (fun η ↦ fderiv ℝ g η w) ξ₁ w by simp [φ'', γ], hrem_eq]
  calc |∫ t in (0 : ℝ)..1, (1 - t) * (φ'' t - φ'' 0)|
      ≤ ∫ t in (0 : ℝ)..1, |(1 - t) * (φ'' t - φ'' 0)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖w‖ ^ 2) := intervalIntegral.integral_mono_on zero_le_one
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact
          ((continuous_const.sub continuous_id).continuousOn.mul
            (hφ''_cont.sub continuousOn_const)).abs)) (hlin_int (M * ‖w‖ ^ 2)) hbound
    _ = 2⁻¹ * M * ‖w‖ ^ 2 := by rw [intervalIntegral.integral_mul_const, hint1m]; ring

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]

private lemma scoreFisherMatrix_apply_eq_neg_setIntegral_hessian {f : (κ → ℝ) → Ω → ℝ}
    {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U)
    {θ : κ → ℝ} {r : ℝ} (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    {ξ : κ → ℝ} (hξ : ξ ∈ ball θ r) (i j : κ) :
    scoreFisherMatrix f ν ξ i j = - ∫ x in supp, f ξ x * fderiv ℝ (fun η ↦
      fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ (Pi.single j 1) ∂ν := by
  have hsub : closedBall ξ (r - dist ξ θ) ⊆ closedBall θ r := fun η hη ↦
    mem_closedBall.mpr ((dist_triangle η ξ θ).trans (by linarith [mem_closedBall.mp hη]))
  have hξ_cb := ball_subset_closedBall hξ
  rw [scoreFisherMatrix_apply_eq_neg_integral_hessian hsupp hU (sub_pos.mpr (mem_ball.mp hξ))
    (hsub.trans hball) hf_pos (fun η hη ↦ hf_zero η (hsub hη)) (fun η hη ↦ hf_one η (hsub hη))
    hf_meas hf_cd hB_int (fun η hη ↦ hB_fd η (hsub hη)) (fun η hη ↦ hB_hess η (hsub hη))
    (fun ξ₁ h₁ ξ₂ h₂ ↦ hB_log2 ξ₁ (hsub h₁) ξ₂ (hsub h₂)) i j,
    integral_densMeas_eq_restrict hsupp (hf_meas ξ (hball hξ_cb))
      (fun x hx ↦ hf_pos ξ (hball hξ_cb) x hx) (hf_zero ξ hξ_cb)]

/-- **Continuity of the score Fisher matrix** at $\theta$: under dominated second-order
regularity on `closedBall θ r`, `h ↦ scoreFisherMatrix f ν (θ + h)` is continuous at `0`. -/
theorem tendsto_scoreFisherMatrix_add {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω} {supp : Set Ω}
    (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ} {r : ℝ}
    (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) :
    Tendsto (fun h : κ → ℝ ↦ scoreFisherMatrix f ν (θ + h)) (𝓝 0)
      (𝓝 (scoreFisherMatrix f ν θ)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hθ_U : θ ∈ U := hball (ball_subset_closedBall (mem_ball_self hr))
  have hmem : ∀ᶠ h : κ → ℝ in 𝓝 0, θ + h ∈ ball θ r :=
    (tendsto_const_add_nhds_zero θ).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  have h_eq : (fun h : κ → ℝ ↦ scoreFisherMatrix f ν (θ + h) i j) =ᶠ[𝓝 0]
      fun h ↦ -∫ x in supp, f (θ + h) x * fderiv ℝ (fun ξ ↦ fderiv ℝ (fun ζ ↦
        Real.log (f ζ x)) ξ (Pi.single i 1)) (θ + h) (Pi.single j 1) ∂ν :=
    hmem.mono fun _ hh ↦ scoreFisherMatrix_apply_eq_neg_setIntegral_hessian hsupp hU hball
      hf_pos hf_zero hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2 hh i j
  rw [scoreFisherMatrix_apply_eq_neg_setIntegral_hessian hsupp hU hball hf_pos hf_zero hf_one
    hf_meas hf_cd hB_int hB_fd hB_hess hB_log2 (mem_ball_self hr) i j]
  refine Tendsto.congr' h_eq.symm (Tendsto.neg
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_))
  · filter_upwards [hmem] with h hh
    have hθh := hball (ball_subset_closedBall hh)
    exact (hf_meas (θ + h) hθh).restrict.mul (aestronglyMeasurable_log_hessian_apply hsupp hU
      hf_pos hf_meas hf_cd hθh (Pi.single i 1) (Pi.single j 1))
  · filter_upwards [hmem] with h hh
    have hθh_cb := ball_subset_closedBall hh
    filter_upwards [ae_restrict_mem hsupp] with x hx
    have hle := norm_fderiv_fderiv_apply_le ((((hf_cd x hx).log fun ζ hζ ↦
      (hf_pos ζ hζ x hx).ne').contDiffAt (hU.mem_nhds (hball hθh_cb))).of_le (by norm_num))
      (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    simp only [Pi.norm_single, norm_one, mul_one] at hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos (θ + h) (hball hθh_cb) x hx)]
    exact (mul_le_mul_of_nonneg_left hle (hf_pos (θ + h) (hball hθh_cb) x hx).le).trans
      (hB_log2 (θ + h) hθh_cb (θ + h) hθh_cb x hx)
  · filter_upwards [ae_restrict_mem hsupp] with x hx
    have hcd1 : ContDiffAt ℝ 1 (fun ξ ↦
        fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) ξ (Pi.single i 1)) θ :=
      ((((hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne').contDiffAt
        (hU.mem_nhds hθ_U)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hlog_hess_cont : ContinuousAt (fun η ↦ fderiv ℝ (fun ξ ↦
        fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) ξ (Pi.single i 1)) η (Pi.single j 1)) θ :=
      ((hcd1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    simpa only [Function.comp_def, Pi.mul_apply] using
      (((hf_cd x hx).contDiffAt (hU.mem_nhds hθ_U)).continuousAt.mul
        hlog_hess_cont).tendsto.comp (tendsto_const_add_nhds_zero θ)

omit [MeasurableSpace Ω] in
private lemma hessian_log_apply_eq_sum {supp : Set Ω} {f : (κ → ℝ) → Ω → ℝ} {U : Set (κ → ℝ)}
    (hU : IsOpen U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {ξ : κ → ℝ} (hξ : ξ ∈ U) {x : Ω} (hx : x ∈ supp) (w : κ → ℝ) :
    fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η w) ξ w =
      ∑ i : κ, ∑ j : κ, w i * w j * fderiv ℝ (fun η ↦
        fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ (Pi.single j 1) := by
  have hcd2 : ContDiffAt ℝ 2 (fun ζ ↦ Real.log (f ζ x)) ξ :=
    (((hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne').contDiffAt
      (hU.mem_nhds hξ)).of_le (by norm_num)
  have hw : w = ∑ i : κ, w i • (Pi.single i (1 : ℝ)) := by ext k; simp [Pi.single_apply]
  let L := fderiv ℝ (fderiv ℝ fun ζ ↦ Real.log (f ζ x)) ξ
  rw [fderiv_fderiv_apply_eq hcd2 w w]
  calc L w w = L (∑ j : κ, w j • Pi.single j 1) w := congrArg (fun u ↦ L u w) hw
    _ = ∑ j : κ, ∑ i : κ, w i * w j * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η
          (Pi.single i 1)) ξ (Pi.single j 1) := by
        rw [map_sum, sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul]; conv_lhs => rhs; rw [hw]
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]; change w j * (w i * L (Pi.single j 1) (Pi.single i 1)) = _
        rw [← fderiv_fderiv_apply_eq hcd2 (Pi.single i 1) (Pi.single j 1)]; ring
    _ = _ := Finset.sum_comm

omit [DecidableEq κ] [MeasurableSpace Ω] in
private lemma log_hessian_diff_le_two_div {supp : Set Ω} {f : (κ → ℝ) → Ω → ℝ} {U : Set (κ → ℝ)}
    {θ : κ → ℝ} {r : ℝ} (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    {B : Ω → ℝ} (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    {ξ₁ ξ₂ : κ → ℝ} (hξ₁ : ξ₁ ∈ ball θ r) (hξ₂ : ξ₂ ∈ ball θ r) {x : Ω} (hx : x ∈ supp)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) (ξ₁ + t • (ξ₂ - ξ₁)) -
      iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₁‖ ≤ 2 * B x / f ξ₁ x := by
  have h1cb := ball_subset_closedBall hξ₁; have hfpos := hf_pos ξ₁ (hball h1cb) x hx
  have hmid := ball_subset_closedBall ((convex_ball θ r).add_smul_sub_mem hξ₁ hξ₂ ht)
  rw [le_div_iff₀ hfpos, mul_comm _ (f ξ₁ x)]
  have htri := mul_le_mul_of_nonneg_left (norm_sub_le
    (iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) (ξ₁ + t • (ξ₂ - ξ₁)))
    (iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₁)) hfpos.le
  rw [mul_add] at htri; linarith [hB_log2 ξ₁ h1cb _ hmid x hx, hB_log2 ξ₁ h1cb ξ₁ h1cb x hx]

private lemma klDiv_sub_half_scoreFisherMatrix_abs_le {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) {B : Ω → ℝ}
    (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    {ξ₁ ξ₂ : κ → ℝ} (hξ₁ : ξ₁ ∈ ball θ r) (hξ₂ : ξ₂ ∈ ball θ r) :
    klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₂ x)) ≠ ⊤ ∧
      |(klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₁ x))
          (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₂ x))).toReal -
          2⁻¹ * ((ξ₂ - ξ₁) ⬝ᵥ (scoreFisherMatrix f ν ξ₁ *ᵥ (ξ₂ - ξ₁)))| ≤
        ∫ x in supp, f ξ₁ x * |Real.log (f ξ₂ x) - Real.log (f ξ₁ x) -
          fderiv ℝ (fun η ↦ Real.log (f η x)) ξ₁ (ξ₂ - ξ₁) -
          2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (ξ₂ - ξ₁)) ξ₁
            (ξ₂ - ξ₁)| ∂ν := by
  have hξ₁_cb := ball_subset_closedBall hξ₁; have hξ₂_cb := ball_subset_closedBall hξ₂
  have hξ₁_U := hball hξ₁_cb; have hξ₂_U := hball hξ₂_cb
  let P₁ := ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₁ x)
  let P₂ := ν.withDensity fun x ↦ ENNReal.ofReal (f ξ₂ x); let w : κ → ℝ := ξ₂ - ξ₁
  let R : Ω → ℝ := fun x ↦ Real.log (f ξ₂ x) - Real.log (f ξ₁ x) -
    fderiv ℝ (fun η ↦ Real.log (f η x)) ξ₁ w -
    2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η w) ξ₁ w
  obtain ⟨hP1, hP2, h12, hllr⟩ := klDiv_densMeas_ac_and_llr hsupp
    (fun x hx ↦ hf_pos ξ₁ hξ₁_U x hx) (hf_zero ξ₁ hξ₁_cb) (hf_one ξ₁ hξ₁_cb) (hf_meas ξ₁ hξ₁_U)
    (fun x hx ↦ hf_pos ξ₂ hξ₂_U x hx) (hf_zero ξ₂ hξ₂_cb) (hf_one ξ₂ hξ₂_cb) (hf_meas ξ₂ hξ₂_U)
  have hlog_meas : ∀ η ∈ U, AEStronglyMeasurable (fun x ↦ Real.log (f η x)) (ν.restrict supp) :=
    fun η hη ↦ (Real.measurable_log.comp_aemeasurable
      (hf_meas η hη).restrict.aemeasurable).aestronglyMeasurable
  have hf_diff : ∀ η ∈ U, ∀ x ∈ supp, DifferentiableAt ℝ (fun ζ ↦ Real.log (f ζ x)) η :=
    fun η hη x hx ↦ (((hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne').contDiffAt
      (hU.mem_nhds hη)).differentiableAt (by norm_num)
  have hlin_int : IntegrableOn (fun x ↦ f ξ₁ x * fderiv ℝ (fun η ↦ Real.log (f η x)) ξ₁ w)
      supp ν := (hB_int.const_mul ‖w‖).mono' ((hf_meas ξ₁ hξ₁_U).restrict.mul
    (aestronglyMeasurable_fderiv_apply hsupp hU hξ₁_U hlog_meas (hf_diff ξ₁ hξ₁_U) w))
    (ae_restrict_of_forall_mem hsupp fun x hx ↦ by
      rw [mul_fderiv_log_eq hU hξ₁_U (hf_pos ξ₁ hξ₁_U x hx) (hf_cd x hx) w, mul_comm ‖w‖]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB_fd ξ₁ hξ₁_cb x hx) (norm_nonneg _)))
  have hquad_int : IntegrableOn (fun x ↦ f ξ₁ x *
      (2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η w) ξ₁ w)) supp ν :=
    IntegrableOn.congr_fun ((integrableOn_mul_log_hessian_apply hsupp hU hball hf_pos hf_meas
      hf_cd hB_int hB_log2 hξ₁_cb hξ₁_cb w w).const_mul (2⁻¹ : ℝ)) (fun _ _ ↦ by ring) hsupp
  have hR_int : IntegrableOn (fun x ↦ f ξ₁ x * R x) supp ν :=
    (hB_int.const_mul (‖w‖ ^ 2)).mono' ((hf_meas ξ₁ hξ₁_U).restrict.mul ((((hlog_meas ξ₂ hξ₂_U).sub
      (hlog_meas ξ₁ hξ₁_U)).sub (aestronglyMeasurable_fderiv_apply hsupp hU hξ₁_U hlog_meas
        (hf_diff ξ₁ hξ₁_U) w)).sub ((aestronglyMeasurable_log_hessian_apply hsupp hU hf_pos hf_meas
          hf_cd hξ₁_U w w).const_mul 2⁻¹))) (ae_restrict_of_forall_mem hsupp fun x hx ↦ by
      have hrem := abs_taylor_two_remainder_le hU (((hf_cd x hx).log fun ζ hζ ↦
        (hf_pos ζ hζ x hx).ne').of_le (by norm_num)) (fun t ht ↦ hball (ball_subset_closedBall
          ((convex_ball θ r).add_smul_sub_mem hξ₁ hξ₂ ht)))
        (fun t ht ↦ log_hessian_diff_le_two_div hball hf_pos hB_log2 hξ₁ hξ₂ hx t ht)
      rw [norm_mul, Real.norm_of_nonneg (hf_pos ξ₁ hξ₁_U x hx).le, Real.norm_eq_abs]
      have hne := (hf_pos ξ₁ hξ₁_U x hx).ne'
      exact (mul_le_mul_of_nonneg_left hrem (hf_pos ξ₁ hξ₁_U x hx).le).trans_eq
        (by field_simp [hne]; ring))
  have hlog_eq : ∀ x ∈ supp, f ξ₁ x * (Real.log (f ξ₁ x) - Real.log (f ξ₂ x)) =
      -(f ξ₁ x * fderiv ℝ (fun η ↦ Real.log (f η x)) ξ₁ w) - f ξ₁ x *
        (2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η w) ξ₁ w) -
        f ξ₁ x * R x := fun x _ ↦ by dsimp only [R]; ring
  refine ⟨klDiv_ne_top h12 ((integrable_congr hllr).mpr ((integrable_densMeas_iff hsupp
    (hf_meas ξ₁ hξ₁_U) (fun x hx ↦ hf_pos ξ₁ hξ₁_U x hx) (hf_zero ξ₁ hξ₁_cb) _).mpr
    (((hlin_int.neg.sub hquad_int).sub hR_int).congr_fun
      (fun x hx ↦ (hlog_eq x hx).symm) hsupp))), ?_⟩
  have hkl_eq : (klDiv P₁ P₂).toReal =
      ∫ x in supp, f ξ₁ x * (Real.log (f ξ₁ x) - Real.log (f ξ₂ x)) ∂ν := by
    rw [toReal_klDiv_of_measure_eq h12 (by have := hP1; have := hP2; simp), integral_congr_ae hllr,
      integral_densMeas_eq_restrict hsupp (hf_meas ξ₁ hξ₁_U) (fun x hx ↦ hf_pos ξ₁ hξ₁_U x hx)
        (hf_zero ξ₁ hξ₁_cb)]
  have hlin_zero : ∫ x in supp, f ξ₁ x * fderiv ℝ (fun η ↦ Real.log (f η x)) ξ₁ w ∂ν = 0 := by
    rw [setIntegral_congr_fun hsupp fun x hx ↦
      mul_fderiv_log_eq hU hξ₁_U (hf_pos ξ₁ hξ₁_U x hx) (hf_cd x hx) w]
    exact integral_fderiv_dens_apply_eq_zero hsupp hU hball hf_one hf_meas hf_cd hB_int hB_fd hξ₁ w
  have hquad_eq : ∫ x in supp, f ξ₁ x * (2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦
        Real.log (f ζ x)) η w) ξ₁ w) ∂ν = -(2⁻¹ * (w ⬝ᵥ (scoreFisherMatrix f ν ξ₁ *ᵥ w))) := by
    have hh_int (i j : κ) := integrableOn_mul_log_hessian_apply hsupp hU hball hf_pos hf_meas
      hf_cd hB_int hB_log2 hξ₁_cb hξ₁_cb (Pi.single i 1) (Pi.single j 1)
    calc ∫ x in supp, f ξ₁ x * (2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦
          Real.log (f ζ x)) η w) ξ₁ w) ∂ν
        = 2⁻¹ * ∫ x in supp, ∑ i : κ, ∑ j : κ, w i * w j * (f ξ₁ x * fderiv ℝ (fun η ↦
            fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ₁ (Pi.single j 1)) ∂ν := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun hsupp fun x hx ↦ ?_
          rw [hessian_log_apply_eq_sum hU hf_pos hf_cd hξ₁_U hx w, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2⁻¹ * ∑ i : κ, ∑ j : κ, w i * w j * ∫ x in supp, f ξ₁ x * fderiv ℝ (fun η ↦
            fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (Pi.single i 1)) ξ₁ (Pi.single j 1) ∂ν := by
          rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hh_int i j).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hh_int i j).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = -(2⁻¹ * (w ⬝ᵥ (scoreFisherMatrix f ν ξ₁ *ᵥ w))) := by
          rw [dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [scoreFisherMatrix_apply_eq_neg_setIntegral_hessian hsupp hU hball hf_pos hf_zero
            hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2 hξ₁ i j]; ring
  have hsub1 := MeasureTheory.integral_sub (hlin_int.neg.sub hquad_int) hR_int
  have hsub2 := MeasureTheory.integral_sub hlin_int.neg hquad_int
  dsimp only [Pi.sub_apply, Pi.neg_apply] at hsub1 hsub2
  rw [show (klDiv P₁ P₂).toReal - 2⁻¹ * (w ⬝ᵥ (scoreFisherMatrix f ν ξ₁ *ᵥ w)) =
      -∫ x in supp, f ξ₁ x * R x ∂ν by
    rw [hkl_eq, setIntegral_congr_fun hsupp hlog_eq, hsub1, hsub2, MeasureTheory.integral_neg,
      hlin_zero, hquad_eq]; ring, abs_neg, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun hsupp fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos ξ₁ hξ₁_U x hx)])

omit [DecidableEq κ] in
private lemma isLittleO_klDiv_remainder {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : Ω → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    {ξ₁ ξ₂ : (κ → ℝ) → (κ → ℝ)}
    (hξ₁_tend : Tendsto ξ₁ (𝓝 0) (𝓝 θ)) (hξ₂_tend : Tendsto ξ₂ (𝓝 0) (𝓝 θ)) :
    (fun h : κ → ℝ ↦ ∫ x in supp, f (ξ₁ h) x * |Real.log (f (ξ₂ h) x) - Real.log (f (ξ₁ h) x) -
      fderiv ℝ (fun η ↦ Real.log (f η x)) (ξ₁ h) (ξ₂ h - ξ₁ h) -
      2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (ξ₂ h - ξ₁ h))
        (ξ₁ h) (ξ₂ h - ξ₁ h)| ∂ν) =o[𝓝 0] fun h ↦ ‖ξ₂ h - ξ₁ h‖ ^ 2 := by
  classical
  let R : (κ → ℝ) → Ω → ℝ := fun h x ↦ Real.log (f (ξ₂ h) x) - Real.log (f (ξ₁ h) x) -
    fderiv ℝ (fun η ↦ Real.log (f η x)) (ξ₁ h) (ξ₂ h - ξ₁ h) -
    2⁻¹ * fderiv ℝ (fun η ↦ fderiv ℝ (fun ζ ↦ Real.log (f ζ x)) η (ξ₂ h - ξ₁ h))
      (ξ₁ h) (ξ₂ h - ξ₁ h)
  let Q : (κ → ℝ) → Ω → ℝ := fun h x ↦
    if ξ₂ h = ξ₁ h then 0 else f (ξ₁ h) x * |R h x| / ‖ξ₂ h - ξ₁ h‖ ^ 2
  have hlog_cd3 : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun η ↦ Real.log (f η x)) U := fun x hx ↦
    (hf_cd x hx).log fun ζ hζ ↦ (hf_pos ζ hζ x hx).ne'
  have hlog_meas : ∀ η ∈ U, AEStronglyMeasurable (fun x ↦ Real.log (f η x)) (ν.restrict supp) :=
    fun η hη ↦ (Real.measurable_log.comp_aemeasurable
      (hf_meas η hη).restrict.aemeasurable).aestronglyMeasurable
  have hf_diff : ∀ η ∈ U, ∀ x ∈ supp, DifferentiableAt ℝ (fun ζ ↦ Real.log (f ζ x)) η :=
    fun η hη x hx ↦ ((hlog_cd3 x hx).contDiffAt (hU.mem_nhds hη)).differentiableAt (by norm_num)
  have hQ_nn {h : κ → ℝ} {x : Ω} (h1U : ξ₁ h ∈ U) (hx : x ∈ supp) (heq : ξ₂ h ≠ ξ₁ h) :
      0 ≤ Q h x := by
    dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
    exact div_nonneg (mul_nonneg (hf_pos _ h1U x hx).le (abs_nonneg _)) (sq_nonneg _)
  have hmem : ∀ᶠ h in 𝓝 (0 : κ → ℝ), ξ₁ h ∈ ball θ r ∧ ξ₂ h ∈ ball θ r :=
    (hξ₁_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).and
      (hξ₂_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
  have hQ_tend : Tendsto (fun h : κ → ℝ ↦ ∫ x in supp, Q h x ∂ν) (𝓝 0) (𝓝 0) := by
    rw [← show ∫ _x in supp, (0 : ℝ) ∂ν = 0 from integral_zero _ _]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [hmem] with h ⟨h1, h2⟩
      have h1U := hball (ball_subset_closedBall h1); have h2U := hball (ball_subset_closedBall h2)
      by_cases heq : ξ₂ h = ξ₁ h
      · simpa [Q, heq] using aestronglyMeasurable_const
      · simpa [Q, heq, div_eq_mul_inv] using ((hf_meas _ h1U).restrict.mul
          (continuous_abs.comp_aestronglyMeasurable ((((hlog_meas _ h2U).sub (hlog_meas _ h1U)).sub
            (aestronglyMeasurable_fderiv_apply hsupp hU h1U hlog_meas (hf_diff _ h1U) _)).sub
            ((aestronglyMeasurable_log_hessian_apply hsupp hU hf_pos hf_meas hf_cd h1U _ _
              ).const_mul 2⁻¹)))).mul_const (‖ξ₂ h - ξ₁ h‖ ^ 2)⁻¹
    · filter_upwards [hmem] with h ⟨h1, h2⟩
      have h1U := hball (ball_subset_closedBall h1)
      filter_upwards [ae_restrict_mem hsupp] with x hx
      by_cases heq : ξ₂ h = ξ₁ h
      · have hθ_cb : θ ∈ closedBall θ r := ball_subset_closedBall (mem_ball_self hr)
        simpa [Q, heq] using le_trans (mul_nonneg (hf_pos θ (hball hθ_cb) x hx).le
          (norm_nonneg _)) (hB_log2 θ hθ_cb θ hθ_cb x hx)
      · have hrem := abs_taylor_two_remainder_le hU ((hlog_cd3 x hx).of_le (by norm_num))
          (fun t ht ↦ hball (ball_subset_closedBall ((convex_ball θ r).add_smul_sub_mem h1 h2 ht)))
          (fun t ht ↦ log_hessian_diff_le_two_div hball hf_pos hB_log2 h1 h2 hx t ht)
        rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nn h1U hx heq)]
        dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' heq, div_le_iff₀
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)))]
        have hne := (hf_pos _ h1U x hx).ne'
        exact (mul_le_mul_of_nonneg_left hrem (hf_pos _ h1U x hx).le).trans_eq (by field_simp [hne])
    · filter_upwards [ae_restrict_mem hsupp] with x hx
      rw [Metric.tendsto_nhds]; intro ε hε
      have hθ_U : θ ∈ U := hball (ball_subset_closedBall (mem_ball_self hr))
      have hpos_den : 0 < f θ x + 1 := add_pos (hf_pos θ hθ_U x hx) zero_lt_one
      let ε' : ℝ := ε / (2 * (f θ x + 1))
      obtain ⟨δ₁, hδ₁, hδ₁_f⟩ := Metric.continuousAt_iff.mp
        ((hf_cd x hx).contDiffAt (hU.mem_nhds hθ_U)).continuousAt 1 zero_lt_one
      obtain ⟨δ₂, hδ₂, hδ₂_d2⟩ := Metric.continuousAt_iff.mp
        (((hlog_cd3 x hx).contDiffAt (hU.mem_nhds hθ_U)).continuousAt_iteratedFDeriv (k := 2)
          (by norm_num)) ε' (div_pos hε (mul_pos two_pos hpos_den))
      let δ := min r (min δ₁ δ₂)
      have hball_δ : ball θ δ ∈ 𝓝 θ :=
        isOpen_ball.mem_nhds (mem_ball_self (lt_min hr (lt_min hδ₁ hδ₂)))
      filter_upwards [(hξ₁_tend.eventually hball_δ).and (hξ₂_tend.eventually hball_δ)]
        with h ⟨h1, h2⟩
      rw [Real.dist_eq, sub_zero]; by_cases heq : ξ₂ h = ξ₁ h; · simpa [Q, heq] using hε
      have h1U := hball (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) h1))
      let D2 (z : κ → ℝ) := iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) z
      have hδ_le₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      have hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖D2 (ξ₁ h + t • (ξ₂ h - ξ₁ h)) - D2 (ξ₁ h)‖ ≤ 2 * ε' :=
        fun t ht ↦ by
          have hm := hδ₂_d2 ((mem_ball.mp ((convex_ball θ δ).add_smul_sub_mem h1 h2 ht)).trans_le
            hδ_le₂)
          have h1' := hδ₂_d2 ((mem_ball.mp h1).trans_le hδ_le₂)
          rw [dist_eq_norm] at hm h1'
          linarith [norm_sub_le_norm_sub_add_norm_sub (D2 (ξ₁ h + t • (ξ₂ h - ξ₁ h))) (D2 θ)
            (D2 (ξ₁ h)), norm_sub_rev (D2 θ) (D2 (ξ₁ h))]
      have hrem : |R h x| ≤ ε' * ‖ξ₂ h - ξ₁ h‖ ^ 2 := by
        simpa only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_mul] using
          abs_taylor_two_remainder_le hU ((hlog_cd3 x hx).of_le (by norm_num)) (fun t ht ↦
            hball (ball_subset_closedBall (ball_subset_ball (min_le_left _ _)
              ((convex_ball θ δ).add_smul_sub_mem h1 h2 ht)))) hM
      have hf1_lt : f (ξ₁ h) x < f θ x + 1 := by
        have hd := hδ₁_f ((mem_ball.mp h1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
      have hQ_le : Q h x ≤ f (ξ₁ h) x * ε' := by
        dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' heq, div_le_iff₀
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)))]
        exact (mul_le_mul_of_nonneg_left hrem (hf_pos _ h1U x hx).le).trans_eq (by ring)
      rw [abs_of_nonneg (hQ_nn h1U hx heq)]
      exact (hQ_le.trans (mul_le_mul_of_nonneg_right hf1_lt.le (div_pos hε
        (mul_pos two_pos hpos_den)).le)).trans_lt ((by dsimp only [ε']; rw [mul_div_assoc',
          mul_comm (f θ x + 1), mul_div_mul_right _ _ hpos_den.ne'] :
            (f θ x + 1) * ε' = ε / 2) ▸ half_lt_self hε)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hmem, (Metric.tendsto_nhds.mp hQ_tend c hc).mono fun h hh ↦ by
    rw [Real.dist_eq, sub_zero] at hh; exact (le_abs_self _).trans hh.le] with h ⟨h1, _⟩ hcQ
  have h1U := hball (ball_subset_closedBall h1)
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hsupp fun x hx ↦
    mul_nonneg (hf_pos _ h1U x hx).le (abs_nonneg _)), Real.norm_of_nonneg (sq_nonneg _)]
  by_cases heq : ξ₂ h = ξ₁ h; · simp [heq]
  have heq_int : ∫ x in supp, f (ξ₁ h) x * |R h x| ∂ν =
      ‖ξ₂ h - ξ₁ h‖ ^ 2 * ∫ x in supp, Q h x ∂ν := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hsupp fun x _ ↦ ?_
    dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' heq,
      mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)))]
  rw [heq_int, mul_comm c]; exact mul_le_mul_of_nonneg_left hcQ (sq_nonneg _)

/-- **Local multivariate Fisher expansion of forward KL divergence**:
$D_{\mathrm{KL}}(P_\theta \Vert P_{\theta + h}) = \frac{1}{2} h^\top J(\theta) h + o(\|h\|^2)$. -/
theorem isLittleO_toReal_klDiv_sub_half_scoreFisherMatrix {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : Ω → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) :
    (fun h : κ → ℝ ↦ (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f (θ + h) x))).toReal -
      2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  have hrem := isLittleO_klDiv_remainder hsupp hU hr hball hf_pos hf_meas hf_cd hB_int hB_log2
    (tendsto_const_nhds (x := θ)) (tendsto_const_add_nhds_zero θ)
  rw [Asymptotics.isLittleO_iff] at hrem ⊢; intro c hc
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr), hrem hc] with h hh hrem_h
  have hθh : θ + h ∈ ball θ r := by simpa [mem_ball, dist_eq_norm] using hh
  have hkl := (klDiv_sub_half_scoreFisherMatrix_abs_le hsupp hU hball hf_pos hf_zero hf_one
    hf_meas hf_cd hB_int hB_fd hB_hess hB_log2 (mem_ball_self hr) hθh).2
  simp only [add_sub_cancel_left] at hkl hrem_h; rw [Real.norm_eq_abs] at hrem_h ⊢
  exact hkl.trans ((le_abs_self _).trans hrem_h)

/-- **Local multivariate Fisher expansion of reverse KL divergence**:
$D_{\mathrm{KL}}(P_{\theta + h} \Vert P_\theta) = \frac{1}{2} h^\top J(\theta) h + o(\|h\|^2)$. -/
theorem isLittleO_toReal_klDiv_rev_sub_half_scoreFisherMatrix {f : (κ → ℝ) → Ω → ℝ}
    {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U)
    {θ : κ → ℝ} {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U)
    (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : Ω → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) :
    (fun h : κ → ℝ ↦ (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f (θ + h) x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))).toReal -
      2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  have hrem := isLittleO_klDiv_remainder hsupp hU hr hball hf_pos hf_meas hf_cd hB_int hB_log2
    (tendsto_const_add_nhds_zero θ) (tendsto_const_nhds (x := θ))
  have h_part1 : (fun h : κ → ℝ ↦ (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f (θ + h) x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))).toReal -
      2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν (θ + h) *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff] at hrem ⊢; intro c hc
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr), hrem hc] with h hh hrem_h
    have hθh : θ + h ∈ ball θ r := by simpa [mem_ball, dist_eq_norm] using hh
    have hkl := (klDiv_sub_half_scoreFisherMatrix_abs_le hsupp hU hball hf_pos hf_zero hf_one
      hf_meas hf_cd hB_int hB_fd hB_hess hB_log2 hθh (mem_ball_self hr)).2
    have hsub : θ - (θ + h) = -h := by abel
    rw [hsub, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at hkl
    rw [hsub, norm_neg] at hrem_h; rw [Real.norm_eq_abs] at hrem_h ⊢
    exact hkl.trans ((le_abs_self _).trans hrem_h)
  have hJ_cont := tendsto_scoreFisherMatrix_add hsupp hU hr hball hf_pos hf_zero hf_one
    hf_meas hf_cd hB_int hB_fd hB_hess hB_log2
  have h_part2 : (fun h : κ → ℝ ↦ 2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν (θ + h) *ᵥ h)) -
      2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hsum_tend : Tendsto (fun h : κ → ℝ ↦ ∑ i : κ, ∑ j : κ,
        |scoreFisherMatrix f ν (θ + h) i j - scoreFisherMatrix f ν θ i j|) (𝓝 0) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _i : κ, ∑ _j : κ, (0 : ℝ) by simp]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      simpa only [sub_self, abs_zero] using ((tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp hJ_cont i) j).sub_const (scoreFisherMatrix f ν θ i j)).abs
    filter_upwards [Metric.tendsto_nhds.mp hsum_tend (2 * c) (by positivity)] with h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hh
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), show 2⁻¹ * (h ⬝ᵥ
        (scoreFisherMatrix f ν (θ + h) *ᵥ h)) - 2⁻¹ * (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h)) =
        2⁻¹ * ∑ i : κ, ∑ j : κ, h i * h j *
          (scoreFisherMatrix f ν (θ + h) i j - scoreFisherMatrix f ν θ i j) by
      rw [dotProduct, dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    calc 2⁻¹ * |∑ i : κ, ∑ j : κ, h i * h j *
            (scoreFisherMatrix f ν (θ + h) i j - scoreFisherMatrix f ν θ i j)|
        ≤ 2⁻¹ * ∑ i : κ, ∑ j : κ, ‖h‖ ^ 2 *
            |scoreFisherMatrix f ν (θ + h) i j - scoreFisherMatrix f ν θ i j| := by
          gcongr; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          rw [abs_mul, abs_mul, ← Real.norm_eq_abs (h i), ← Real.norm_eq_abs (h j), sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_le_pi_norm h i)
            (norm_le_pi_norm h j) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ ≤ c * ‖h‖ ^ 2 := by simp_rw [← Finset.mul_sum]; nlinarith [sq_nonneg ‖h‖]
  simpa only [sub_add_sub_cancel] using h_part1.add h_part2

/-- **Local multivariate Fisher expansion of Jeffreys divergence** (Appendix A,
Proposition `prop:app-fm-unconstrained`, Part 2):
$D_{\mathrm{J}}(P_\theta, P_{\theta + h}) = h^\top J(\theta) h + o(\|h\|^2)$. -/
theorem isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix {f : (κ → ℝ) → Ω → ℝ}
    {ν : Measure Ω} {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U)
    {θ : κ → ℝ} {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U)
    (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : Ω → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) :
    (fun h : κ → ℝ ↦ (jeffreysDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f (θ + h) x))).toReal -
      (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  have h1 := isLittleO_toReal_klDiv_sub_half_scoreFisherMatrix hsupp hU hr hball hf_pos hf_zero
    hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2
  have h2 := isLittleO_toReal_klDiv_rev_sub_half_scoreFisherMatrix hsupp hU hr hball hf_pos
    hf_zero hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2
  refine (h1.add h2).congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with h hh
  have hθh : θ + h ∈ ball θ r := by simpa [mem_ball, dist_eq_norm] using hh
  have hfin (a b : κ → ℝ) (ha : a ∈ ball θ r) (hb : b ∈ ball θ r) :=
    (klDiv_sub_half_scoreFisherMatrix_abs_le hsupp hU hball hf_pos hf_zero hf_one hf_meas hf_cd
      hB_int hB_fd hB_hess hB_log2 ha hb).1
  rw [jeffreysDiv_def, ENNReal.toReal_add (hfin _ _ (mem_ball_self hr) hθh)
    (hfin _ _ hθh (mem_ball_self hr))]; ring

/-- Formulation of `isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix` in terms of
`flowJeffreysReal` for unconstrained flows matching $q_c^{\mathrm{uncon}} = p_c$. -/
theorem isLittleO_flowJeffreysReal_sub_scoreFisherMatrix {f : (κ → ℝ) → Ω → ℝ} {ν : Measure Ω}
    {supp : Set Ω} (hsupp : MeasurableSet supp) {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    {r : ℝ} (hr : 0 < r) (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : Ω → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) :
    (fun h : κ → ℝ ↦
      flowJeffreysReal (fun ξ ↦ ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)) θ (θ + h) -
        (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  simpa only [flowJeffreysReal_apply] using isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix
    hsupp hU hr hball hf_pos hf_zero hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2

end FisherContinuityAndExpansions

section UnconstrainedFisherBridge

/-- **Proposition A.9 (end-to-end unconstrained flow-matching Fisher correspondence)**: combining
unconstrained population optimality (`unconstrainedEndpointLaw_eq_of_condFmLoss_le`) with the
multivariate Fisher information expansion (`isLittleO_flowJeffreysReal_sub_scoreFisherMatrix`), any
continuous uniformly spatially Lipschitz family `(v ξ)` minimizing `condFmLoss ρ₀ p_ξ α β` over
`IsMeasurableL2Vel` on a neighborhood of $\theta$ satisfies
$D_{\mathrm{J}}(q_\theta^{\mathrm{uncon}}, q_{\theta+h}^{\mathrm{uncon}}) =
h^\top J(\theta) h + o(\|h\|^2)$ as $h \to 0$. -/
theorem isLittleO_unconstrainedEndpointLaw_sub_scoreFisherMatrix
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {ρ₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] (hρ₀ : MemLp id 2 ρ₀)
    {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {f : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ} {ν : Measure (EuclideanSpace ℝ ι)}
    {supp : Set (EuclideanSpace ℝ ι)} (hsupp : MeasurableSet supp)
    {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall θ r ⊆ U) (hf_pos : ∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x)
    (hf_zero : ∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0)
    (hf_one : ∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1)
    (hf_meas : ∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν)
    (hf_cd : ∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U)
    {B : EuclideanSpace ℝ ι → ℝ} (hB_int : IntegrableOn B supp ν)
    (hB_fd : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_hess : ∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x)
    (hB_log2 : ∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
      f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x)
    (hf_lp : ∀ ξ ∈ closedBall θ r,
      MemLp id 2 (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)))
    {v : (κ → ℝ) → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hv_cont : ∀ ξ, Continuous (uncurry (v ξ)))
    (hv_lip : ∀ ξ, ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v ξ t))
    (hmin : ∀ ξ ∈ closedBall θ r, ∀ w,
      IsMeasurableL2Vel ρ₀ (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)) α β w →
      condFmLoss ρ₀ (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)) α β (v ξ) ≤
        condFmLoss ρ₀ (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)) α β w) :
    (fun h : κ → ℝ ↦
      flowJeffreysReal (fun ξ ↦ unconstrainedEndpointLaw ρ₀ (v ξ) (hv_cont ξ) (hv_lip ξ))
          θ (θ + h) -
        (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  have hlaw : ∀ ξ ∈ closedBall θ r, unconstrainedEndpointLaw ρ₀ (v ξ) (hv_cont ξ) (hv_lip ξ) =
      ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x) := fun ξ hξ ↦ by
    have : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f ξ x)) :=
      isProbabilityMeasure_densMeas hsupp (fun x hx ↦ hf_pos ξ (hball hξ) x hx)
        (hf_zero ξ hξ) (hf_one ξ hξ)
    exact unconstrainedEndpointLaw_eq_of_condFmLoss_le hρ₀ (hf_lp ξ hξ) hsched (hv_cont ξ)
      (hv_lip ξ) (hmin ξ hξ)
  have hbase := isLittleO_flowJeffreysReal_sub_scoreFisherMatrix hsupp hU hr hball hf_pos hf_zero
    hf_one hf_meas hf_cd hB_int hB_fd hB_hess hB_log2
  refine hbase.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with h hh
  have hθh : θ + h ∈ closedBall θ r :=
    ball_subset_closedBall (by simpa [mem_ball, dist_eq_norm] using hh)
  rw [flowJeffreysReal_apply, flowJeffreysReal_apply,
    hlaw θ (mem_closedBall_self hr.le), hlaw (θ + h) hθh]

end UnconstrainedFisherBridge

/-! ### 4. Concrete Multivariate Gaussian Location Non-Vacuity Check -/

section GaussianLocationNonVacuity

/-- Two-dimensional isotropic unit-covariance Gaussian location density
$f_\xi(x) = (2\pi)^{-1} \exp(-\frac{1}{2}\|x - \xi\|_2^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def gaussLocPDF (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ξ) 1 x

lemma gaussLocPDF_def : gaussLocPDF = fun ξ x ↦
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ξ) 1 x := by rfl

@[simp, grind =]
theorem gaussLocPDF_apply (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussLocPDF ξ x =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ξ) 1 x := by rfl

private def gaussLocExp (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2⁻¹ * ∑ i : Fin 2, (x i - ξ i) ^ 2

private def gaussLocL1 (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 2, (x i - ξ i) • ContinuousLinearMap.proj (R := ℝ) i

private def gaussLocL2 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  -∑ i : Fin 2, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) i)

private def gaussLocEnv (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp 1 * 64 * Real.exp (-8⁻¹ * ‖x‖ ^ 2)

private lemma gaussLocPDF_pos (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussLocPDF ξ x :=
  gaussLocPDF_apply ξ x ▸ TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.det_pos : 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ).det) (WithLp.toLp 2 ξ) x

private lemma aestronglyMeasurable_gaussLocPDF (ξ : Fin 2 → ℝ) :
    AEStronglyMeasurable (gaussLocPDF ξ) volume :=
  (TauCeti.Probability.measurable_multivariateGaussianPDFReal
    (WithLp.toLp 2 ξ) 1).aestronglyMeasurable

private lemma gaussLocPDF_eq (ξ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussLocPDF ξ x = (2 * Real.pi)⁻¹ * Real.exp (gaussLocExp ξ x) := by
  rw [gaussLocPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
    Matrix.det_one, inv_one, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id
      from Matrix.toLpLin_one (2 : ℝ≥0∞)]
  dsimp only
  rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.one_rpow, mul_one,
    Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs,
      sq_abs], gaussLocExp]; congr 1; ring_nf

private lemma hasFDerivAt_coord_sub (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) (i : Fin 2) :
    HasFDerivAt (fun η : Fin 2 → ℝ ↦ x i - η i) (-ContinuousLinearMap.proj (R := ℝ) i) ξ := by
  simpa using (hasFDerivAt_const (x i) ξ).fun_sub (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_gaussLocExp (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun η ↦ gaussLocExp η x) (gaussLocL1 ξ x) ξ := by
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun (i : Fin 2) (η : Fin 2 → ℝ) ↦ (x i - η i) ^ 2) fun i _ ↦
      (hasFDerivAt_coord_sub x ξ i).pow 2).const_mul (-2⁻¹)
  simpa only [gaussLocExp, Finset.sum_apply, neg_smul, Finset.sum_neg_distrib] using
    hsum.congr_fderiv (by ext v; simp [gaussLocL1]; ring)

private lemma hasFDerivAt_gaussLocL1 (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun η ↦ gaussLocL1 η x) gaussLocL2 ξ := by
  refine (HasFDerivAt.fun_sum (u := Finset.univ) (A := fun (i : Fin 2) (η : Fin 2 → ℝ) ↦
      (x i - η i) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i)
    fun i _ ↦ (hasFDerivAt_coord_sub x ξ i).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i)).congr_fderiv ?_
  ext v w; simp only [gaussLocL2, sum_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, neg_smul, Finset.sum_neg_distrib]

private lemma contDiff_gaussLocPDF (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 3 (fun ξ ↦ gaussLocPDF ξ x) := by
  rw [show (fun ξ ↦ gaussLocPDF ξ x) = fun ξ ↦ (2 * Real.pi)⁻¹ * Real.exp (gaussLocExp ξ x) from
    funext fun ξ ↦ gaussLocPDF_eq ξ x]
  exact contDiff_const.mul ((contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_const.sub
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).contDiff).pow 2)).exp)

private lemma hasFDerivAt_gaussLocPDF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun η ↦ gaussLocPDF η x) (gaussLocPDF ξ x • gaussLocL1 ξ x) ξ := by
  refine (((hasFDerivAt_gaussLocExp x ξ).exp.const_mul (2 * Real.pi)⁻¹).congr_of_eventuallyEq
    (.of_forall fun η ↦ gaussLocPDF_eq η x)).congr_fderiv ?_
  ext v; change (2 * Real.pi)⁻¹ * (Real.exp (gaussLocExp ξ x) * gaussLocL1 ξ x v) =
    gaussLocPDF ξ x * gaussLocL1 ξ x v; rw [gaussLocPDF_eq ξ x, mul_assoc]

private lemma hasFDerivAt_fderiv_gaussLocPDF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fderiv ℝ fun η ↦ gaussLocPDF η x)
      ((gaussLocPDF ξ x • gaussLocL1 ξ x).smulRight (gaussLocL1 ξ x) +
        gaussLocPDF ξ x • gaussLocL2) ξ :=
  (((hasFDerivAt_gaussLocPDF x ξ).smul (hasFDerivAt_gaussLocL1 x ξ)).congr_of_eventuallyEq
    (.of_forall fun η ↦ (hasFDerivAt_gaussLocPDF x η).fderiv)).congr_fderiv (add_comm _ _)

private lemma fderiv_log_gaussLocPDF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    fderiv ℝ (fun η ↦ Real.log (gaussLocPDF η x)) ξ = gaussLocL1 ξ x :=
  (((hasFDerivAt_gaussLocExp x ξ).const_add (Real.log (2 * Real.pi)⁻¹)).congr_of_eventuallyEq
    (.of_forall fun η ↦ by rw [gaussLocPDF_eq, Real.log_mul (inv_ne_zero (by positivity))
      (Real.exp_ne_zero _), Real.log_exp])).fderiv

private lemma fderiv_fderiv_log_gaussLocPDF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ fun η ↦ Real.log (gaussLocPDF η x)) ξ = gaussLocL2 :=
  ((hasFDerivAt_gaussLocL1 x ξ).congr_of_eventuallyEq
    (.of_forall (fderiv_log_gaussLocPDF x))).fderiv

private lemma norm_gaussLocL1_le {ξ : Fin 2 → ℝ} (hξ : ξ ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖gaussLocL1 ξ x‖ ≤ 2 * (‖x‖ + 1) := by
  rw [mem_closedBall, dist_zero_right] at hξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [gaussLocL1, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Real.norm_eq_abs]
  calc |∑ i : Fin 2, (x i - ξ i) * v i|
      ≤ ∑ _i : Fin 2, (‖x‖ + 1) * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (add_le_add
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
            ((norm_le_pi_norm ξ i).trans hξ))) (norm_le_pi_norm v i)
            (abs_nonneg _) (by positivity))
    _ = 2 * (‖x‖ + 1) * ‖v‖ := by simp [Finset.sum_const]; ring

private lemma norm_gaussLocL2_le : ‖gaussLocL2‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [gaussLocL2, neg_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Real.norm_eq_abs, abs_neg]
  calc |∑ i : Fin 2, v i * w i|
      ≤ ∑ _i : Fin 2, ‖v‖ * ‖w‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun i _ ↦ abs_mul (v i) (w i) ▸ mul_le_mul (norm_le_pi_norm v i)
          (norm_le_pi_norm w i) (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖v‖ * ‖w‖ := by simp [Finset.sum_const]; ring

private lemma gaussLocPDF_mul_poly_le_gaussLocEnv {ξ : Fin 2 → ℝ}
    (hξ : ξ ∈ closedBall (0 : Fin 2 → ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussLocPDF ξ x * ((2 * (‖x‖ + 1)) ^ 2 + 2) ≤ gaussLocEnv x := by
  have hξn : ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
  have hexp : gaussLocExp ξ x ≤ -4⁻¹ * ‖x‖ ^ 2 + 1 := by
    have hξsq : ∑ i : Fin 2, ξ i ^ 2 ≤ 2 := by
      calc ∑ i : Fin 2, ξ i ^ 2 ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            simpa using (sq_abs (ξ i)).symm.trans_le
              (pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm ξ i).trans hξn) 2)
        _ = 2 := by simp [Finset.sum_const]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      show 2⁻¹ * x i ^ 2 - ξ i ^ 2 ≤ (x i - ξ i) ^ 2 by nlinarith [sq_nonneg (x i - 2 * ξ i)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have hnorm : (∑ i : Fin 2, x i ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
    rw [gaussLocExp]; linarith
  have hpdf : gaussLocPDF ξ x ≤ (2 * Real.pi)⁻¹ * Real.exp 1 * Real.exp (-4⁻¹ * ‖x‖ ^ 2) := by
    rw [gaussLocPDF_eq, show (2 * Real.pi)⁻¹ * Real.exp 1 * Real.exp (-4⁻¹ * ‖x‖ ^ 2) =
      (2 * Real.pi)⁻¹ * Real.exp (-4⁻¹ * ‖x‖ ^ 2 + 1) by rw [Real.exp_add]; ring]; gcongr
  have hpoly : (2 * (‖x‖ + 1)) ^ 2 + 2 ≤ 64 * Real.exp (8⁻¹ * ‖x‖ ^ 2) := by
    nlinarith [Real.add_one_le_exp (8⁻¹ * ‖x‖ ^ 2), sq_nonneg (2 * ‖x‖ - 2)]
  calc gaussLocPDF ξ x * ((2 * (‖x‖ + 1)) ^ 2 + 2)
      ≤ ((2 * Real.pi)⁻¹ * Real.exp 1 * Real.exp (-4⁻¹ * ‖x‖ ^ 2)) *
          (64 * Real.exp (8⁻¹ * ‖x‖ ^ 2)) := mul_le_mul hpdf hpoly (by positivity) (by positivity)
    _ = gaussLocEnv x := by
        rw [gaussLocEnv, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_gaussLocEnv : IntegrableOn gaussLocEnv Set.univ volume := by
  rw [integrableOn_univ]; refine Integrable.const_mul ?_ ((2 * Real.pi)⁻¹ * Real.exp 1 * 64)
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-8⁻¹ * ‖x‖ ^ 2)) =
      (fun y : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-8⁻¹ * y i ^ 2)) ∘
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm from funext fun x ↦ by
    rw [Function.comp_apply, MeasurableEquiv.coe_toLp_symm, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding).mpr (by
      rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))

private lemma integral_gaussLocPDF_eq_one (ξ : Fin 2 → ℝ) :
    ∫ x in Set.univ, gaussLocPDF ξ x ∂volume = 1 := by
  rw [setIntegral_univ]
  have hprob : (volume.withDensity fun x ↦ ENNReal.ofReal (gaussLocPDF ξ x)) Set.univ = 1 := by
    have hEq := TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef) (WithLp.toLp 2 ξ)
    simp_rw [gaussLocPDF_apply, ← TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← hEq]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  have hnn : ∀ x, 0 ≤ gaussLocPDF ξ x := fun x ↦ (gaussLocPDF_pos ξ x).le
  have hint : Integrable (gaussLocPDF ξ) volume := ⟨aestronglyMeasurable_gaussLocPDF ξ, by
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_of_nonneg (hnn _)]; rw [hprob]; simp⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp
    (by rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), hprob, ENNReal.ofReal_one])

private lemma gaussLoc_hB_fd (ξ : Fin 2 → ℝ) (hξ : ξ ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ (fun η ↦ gaussLocPDF η x) ξ‖ ≤ gaussLocEnv x := by
  have hpos := gaussLocPDF_pos ξ x; have := norm_gaussLocL1_le hξ x
  rw [(hasFDerivAt_gaussLocPDF x ξ).fderiv, norm_smul, Real.norm_of_nonneg hpos.le]
  exact (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hpos.le).trans
    (gaussLocPDF_mul_poly_le_gaussLocEnv hξ x)

private lemma gaussLoc_hB_hess (ξ : Fin 2 → ℝ) (hξ : ξ ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 2 (fun η ↦ gaussLocPDF η x) ξ‖ ≤ gaussLocEnv x := by
  have hpos := gaussLocPDF_pos ξ x
  have h1 := norm_gaussLocL1_le hξ x; have h2 := norm_gaussLocL2_le
  rw [← (TauCeti.continuousMultilinearCurryFin2 ℝ (Fin 2 → ℝ) ℝ).norm_map,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    (hasFDerivAt_fderiv_gaussLocPDF x ξ).fderiv]
  have ht1 : ‖(gaussLocPDF ξ x • gaussLocL1 ξ x).smulRight (gaussLocL1 ξ x)‖ ≤
      gaussLocPDF ξ x * (2 * (‖x‖ + 1)) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hpos.le, mul_assoc,
      ← sq]; gcongr
  have ht2 : ‖gaussLocPDF ξ x • gaussLocL2‖ ≤ gaussLocPDF ξ x * 2 :=
    (ContinuousLinearMap.opNorm_smul_le _ _).trans (by rw [Real.norm_of_nonneg hpos.le]; gcongr)
  exact ((ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ht1 ht2)).trans
    (le_trans (by ring_nf; rfl) (gaussLocPDF_mul_poly_le_gaussLocEnv hξ x))

private lemma gaussLoc_hB_log2 (ξ₁ ξ₂ : Fin 2 → ℝ) (hξ₁ : ξ₁ ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (_hξ₂ : ξ₂ ∈ closedBall (0 : Fin 2 → ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussLocPDF ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (gaussLocPDF η x)) ξ₂‖ ≤
      gaussLocEnv x := by
  have hpos := gaussLocPDF_pos ξ₁ x; have := norm_gaussLocL2_le
  rw [← (TauCeti.continuousMultilinearCurryFin2 ℝ (Fin 2 → ℝ) ℝ).norm_map,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, fderiv_fderiv_log_gaussLocPDF]
  exact (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hpos.le).trans
    (gaussLocPDF_mul_poly_le_gaussLocEnv hξ₁ x)

/-- For the 2D standard Gaussian location family `gaussLocPDF`, `scoreFisherMatrix` at `0` equals
the identity matrix `1`. -/
theorem scoreFisherMatrix_gaussLocPDF_zero :
    scoreFisherMatrix gaussLocPDF volume (0 : Fin 2 → ℝ) = 1 := by
  have hprob := isProbabilityMeasure_densMeas MeasurableSet.univ (fun x _ ↦ gaussLocPDF_pos 0 x)
    (fun _ hx ↦ absurd (Set.mem_univ _) hx) (integral_gaussLocPDF_eq_one 0)
  ext i j
  rw [scoreFisherMatrix_apply_eq_neg_integral_hessian MeasurableSet.univ isOpen_univ zero_lt_one
    (Set.subset_univ _) (fun ξ _ x _ ↦ gaussLocPDF_pos ξ x) (fun _ _ _ hx ↦ absurd
      (Set.mem_univ _) hx) (fun ξ _ ↦ integral_gaussLocPDF_eq_one ξ) (fun ξ _ ↦
      aestronglyMeasurable_gaussLocPDF ξ) (fun x _ ↦ (contDiff_gaussLocPDF x).contDiffOn)
    integrableOn_gaussLocEnv (fun ξ hξ x _ ↦ gaussLoc_hB_fd ξ hξ x) (fun ξ hξ x _ ↦
      gaussLoc_hB_hess ξ hξ x) (fun ξ₁ hξ₁ ξ₂ hξ₂ x _ ↦ gaussLoc_hB_log2 ξ₁ ξ₂ hξ₁ hξ₂ x) i j]
  have heval (v w : Fin 2 → ℝ) : gaussLocL2 v w = -∑ k : Fin 2, v k * w k := by simp [gaussLocL2]
  have hhess (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦
      Real.log (gaussLocPDF η x)) ξ (Pi.single i 1)) 0 (Pi.single j 1) =
      -(if i = j then (1 : ℝ) else 0) := by
    have hcd : ContDiffAt ℝ 2 (fun η ↦ Real.log (gaussLocPDF η x)) 0 :=
      (((contDiff_gaussLocPDF x).contDiffOn.log fun η _ ↦ (gaussLocPDF_pos η x).ne').contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le (by norm_num)
    rw [fderiv_fderiv_apply_eq hcd, fderiv_fderiv_log_gaussLocPDF, heval]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  simp_rw [hhess, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    neg_neg, Matrix.one_apply]

/-- Local multivariate Fisher expansion of Jeffreys divergence for the 2D Gaussian location family
`gaussLocPDF` at `θ = 0`. -/
theorem isLittleO_toReal_jeffreysDiv_gaussLocPDF :
    (fun h : Fin 2 → ℝ ↦
      (jeffreysDiv (volume.withDensity fun x ↦ ENNReal.ofReal (gaussLocPDF 0 x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (gaussLocPDF (0 + h) x))).toReal -
        (h ⬝ᵥ (scoreFisherMatrix gaussLocPDF volume 0 *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 :=
  isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix MeasurableSet.univ isOpen_univ zero_lt_one
    (Set.subset_univ _) (fun ξ _ x _ ↦ gaussLocPDF_pos ξ x) (fun _ _ _ hx ↦ absurd
      (Set.mem_univ _) hx) (fun ξ _ ↦ integral_gaussLocPDF_eq_one ξ) (fun ξ _ ↦
      aestronglyMeasurable_gaussLocPDF ξ) (fun x _ ↦ (contDiff_gaussLocPDF x).contDiffOn)
    integrableOn_gaussLocEnv (fun ξ hξ x _ ↦ gaussLoc_hB_fd ξ hξ x) (fun ξ hξ x _ ↦
      gaussLoc_hB_hess ξ hξ x) (fun ξ₁ hξ₁ ξ₂ hξ₂ x _ ↦ gaussLoc_hB_log2 ξ₁ ξ₂ hξ₁ hξ₂ x)

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the 2D Gaussian location family:
all hypotheses of `scoreFisherMatrix_apply_eq_neg_integral_hessian` and
`isLittleO_toReal_jeffreysDiv_sub_scoreFisherMatrix` hold simultaneously, `scoreFisherMatrix` at
`0` is the identity matrix `1`, and the $o(\|h\|^2)$ Jeffreys expansion holds. -/
theorem exists_gaussianLocation_fullFisher :
    ∃ (f : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (supp : Set (EuclideanSpace ℝ (Fin 2))) (U : Set (Fin 2 → ℝ)) (θ : Fin 2 → ℝ) (r : ℝ)
      (B : EuclideanSpace ℝ (Fin 2) → ℝ),
      MeasurableSet supp ∧ IsOpen U ∧ 0 < r ∧ closedBall θ r ⊆ U ∧
      (∀ ξ ∈ U, ∀ x ∈ supp, 0 < f ξ x) ∧ (∀ ξ ∈ closedBall θ r, ∀ x ∉ supp, f ξ x = 0) ∧
      (∀ ξ ∈ closedBall θ r, ∫ x in supp, f ξ x ∂ν = 1) ∧
      (∀ ξ ∈ U, AEStronglyMeasurable (f ξ) ν) ∧
      (∀ x ∈ supp, ContDiffOn ℝ 3 (fun ξ ↦ f ξ x) U) ∧ IntegrableOn B supp ν ∧
      (∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖fderiv ℝ (fun η ↦ f η x) ξ‖ ≤ B x) ∧
      (∀ ξ ∈ closedBall θ r, ∀ x ∈ supp, ‖iteratedFDeriv ℝ 2 (fun η ↦ f η x) ξ‖ ≤ B x) ∧
      (∀ ξ₁ ∈ closedBall θ r, ∀ ξ₂ ∈ closedBall θ r, ∀ x ∈ supp,
        f ξ₁ x * ‖iteratedFDeriv ℝ 2 (fun η ↦ Real.log (f η x)) ξ₂‖ ≤ B x) ∧
      scoreFisherMatrix f ν θ = 1 ∧ ((fun h : Fin 2 → ℝ ↦
        (jeffreysDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f θ x))
            (ν.withDensity fun x ↦ ENNReal.ofReal (f (θ + h) x))).toReal -
          (h ⬝ᵥ (scoreFisherMatrix f ν θ *ᵥ h))) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2) :=
  ⟨gaussLocPDF, volume, Set.univ, Set.univ, 0, 1, gaussLocEnv, MeasurableSet.univ, isOpen_univ,
    zero_lt_one, Set.subset_univ _, fun ξ _ x _ ↦ gaussLocPDF_pos ξ x, fun _ _ _ hx ↦
      absurd (Set.mem_univ _) hx, fun ξ _ ↦ integral_gaussLocPDF_eq_one ξ, fun ξ _ ↦
      aestronglyMeasurable_gaussLocPDF ξ, fun x _ ↦ (contDiff_gaussLocPDF x).contDiffOn,
    integrableOn_gaussLocEnv, fun ξ hξ x _ ↦ gaussLoc_hB_fd ξ hξ x, fun ξ hξ x _ ↦
      gaussLoc_hB_hess ξ hξ x, fun ξ₁ hξ₁ ξ₂ hξ₂ x _ ↦ gaussLoc_hB_log2 ξ₁ ξ₂ hξ₁ hξ₂ x,
    scoreFisherMatrix_gaussLocPDF_zero, isLittleO_toReal_jeffreysDiv_gaussLocPDF⟩

end GaussianLocationNonVacuity

end Papers.arxiv_2609_31544

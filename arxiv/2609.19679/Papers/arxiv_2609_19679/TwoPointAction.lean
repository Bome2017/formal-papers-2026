module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.ContactFoundations
public import Papers.arxiv_2609_19679.PotentialConstruction
public import Papers.arxiv_2609_19679.PathMeasureAction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Legendre Map, Diffusive Semigroup, Two-Point Action, and Contact HJ Viscosity Solution

Formalization of the Legendre map (`\label{eq:legendre_map}`), the constant-divergence
specialization (`\label{subsec:H2}` / `\label{rmk:mean-sigma-zero}`), the diffusive
Chapman–Kolmogorov semigroup limit (`\label{lem:semigroup}`) alongside a macroscopic
non-diffusive divergence counterexample, the dynamic programming principle and Crandall–Lions
viscosity Hamilton–Jacobi solution property of `twoPointAction` (`\label{def:two-point-action}`,
`\label{thm:contact-ldp}`(i)), exact constant-coefficient transition weights with the fixed-`t`
normalization-offset counterexample to `\label{eq:laplace-N}` (`\label{thm:contact-ldp}`(ii)),
and gauge invariance of `endpointDensity` (`\label{thm:contact-ldp}`(iii), `\label{rmk:scaling}`).

## Main declarations

- **Legendre map & constant divergence**: `gradient_constraintLagrangian_phi_eq_zero_iff`,
  `gradient_constraintLagrangian_quadContactPotential_phi_eq_zero_iff`,
  `gradient_velocityConstraintDensity_eq`, `gradient_zeroOrderPotential_of_const_contractionRate`,
  `const_contractionRate_eq_zero_of_integrable`.
- **Diffusive semigroup & macroscopic counterexample**:
  `tendsto_stepKernel_chapmanKolmogorov_diffusive`,
  `stepKernel_chapmanKolmogorov_macroscopic_divergence`.
- **Two-point action & viscosity HJ**: `twoPointAction_zero`,
  `velocityConstraintDensity_legendre_le`, `velocityConstraintDensity_legendre_eq`,
  `intervalTwoPointAction_dp_le`, `isTimeDepHJSupersolutionOn_twoPointAction`,
  `IsPiecewiseAdmissiblePathOn`, `intervalPiecewiseTwoPointAction`, `piecewiseTwoPointAction`,
  `piecewiseTwoPointAction_dp_eq`, `twoPointAction_eq_piecewiseTwoPointAction_of_posDef`,
  `isTimeDepHJSolutionOn_twoPointAction_of_posDef`.
- **Transition weights, fixed-`t` counterexample & gauge invariance**: `twoPointAction_const_eq`,
  `neg_inv_mul_log_discreteTransitionWeight_const`,
  `tendsto_neg_inv_mul_log_discreteTransitionWeight_const`, `eq_laplace_N_fixed_t_counterexample`,
  `endpointDensity_mul_const_left`, `discreteTransitionWeight_add_gauge`,
  `endpointDensity_discreteTransitionWeight_add_gauge`,
  `endpointDensity_exp_neg_twoPointAction_add_gauge`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`): Sections 2.2.1
  (`\label{eq:legendre_map}`), 3.3.3 (`\label{subsec:H2}`), and 4.2 (`\label{lem:semigroup}`,
  `\label{def:two-point-action}`, `\label{thm:contact-ldp}`(i)–(iii), `\label{rmk:scaling}`,
  `\label{eq:laplace-N}`).

## Formalization notes

Two statements in `arXiv:2609.19679v1` are paired with sharp repairs and verified counterexamples:
1. `\label{lem:semigroup}` holds for `y`-dependent coefficients under diffusive scaling
   `y(T) = x + T • v s x + √T • u` (`tendsto_stepKernel_chapmanKolmogorov_diffusive`), whereas
   at fixed macroscopic endpoints `x ≠ y` it diverges to `+∞`
   (`stepKernel_chapmanKolmogorov_macroscopic_divergence`).
2. `\label{eq:laplace-N}` holds as `t → ∞`, whereas at fixed `t > 0` the single surviving
   Gaussian normalization prefactor contributes
   `(n / (2 * t)) * ln(2π t) + (1 / (2 * t)) * ln det A`
   (`neg_inv_mul_log_discreteTransitionWeight_const`, `eq_laplace_N_fixed_t_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix

/-! ### Section 1: Legendre Map and Constant-Divergence Case -/

section LegendreAndConstantDiv

/-- The fibre stationarity condition `∇_φ ε(t, y, φ, yDot) = 0` recovers the Legendre map
`yDot = ∇_φ H(t, y, φ)` (`\label{eq:legendre_map}`). -/
theorem gradient_constraintLagrangian_phi_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : ℝ → E → E → ℝ) {t : ℝ} {y φ yDot : E}
    (hH : DifferentiableAt ℝ (fun φ' ↦ H t y φ') φ) :
    gradient (fun φ' ↦ constraintLagrangian H t y φ' yDot) φ = 0 ↔
      yDot = gradient (fun φ' ↦ H t y φ') φ := by
  have h1 : HasGradientAt (fun φ' ↦ ⟪φ', yDot⟫_ℝ) yDot φ :=
    hasGradientAt_iff_hasFDerivAt.mpr <| ((innerSL ℝ yDot).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun φ' ↦ by simp [real_inner_comm])).congr_fderiv (by
        ext u; simp [toDual_apply_apply])
  have hsub : HasGradientAt (fun φ' ↦ constraintLagrangian H t y φ' yDot)
      (yDot - gradient (fun φ' ↦ H t y φ') φ) φ :=
    hasGradientAt_iff_hasFDerivAt.mpr <| by
      simpa only [constraintLagrangian_apply, map_sub] using
        h1.hasFDerivAt.fun_sub hH.hasGradientAt.hasFDerivAt
  rw [hsub.gradient, sub_eq_zero]

/-- Specialization of `gradient_constraintLagrangian_phi_eq_zero_iff` to `quadContactPotential`:
stationarity in `φ` is equivalent to `yDot = charVelocity v A t y φ`
(`\label{eq:legendre_map}`). -/
theorem gradient_constraintLagrangian_quadContactPotential_phi_eq_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y φ yDot : EuclideanSpace ℝ ι} (hA : (A t y).IsSymm) :
    gradient (fun φ' ↦ constraintLagrangian (quadContactPotential H₀ v A) t y φ' yDot) φ = 0 ↔
      yDot = charVelocity v A t y φ := by
  have hH := hasGradientAt_quadContactPotential (φ := φ) H₀ v A hA
  rw [gradient_constraintLagrangian_phi_eq_zero_iff _ hH.differentiableAt, hH.gradient]

/-- Inverse Legendre map (`\label{eq:legendre_map}`): `∇_{yDot} ε(t, y, yDot) = A⁺ (yDot - v)`. -/
theorem gradient_velocityConstraintDensity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y yDot : EuclideanSpace ℝ ι) :
    gradient (velocityConstraintDensity H₀ v A t y) yDot =
      (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y) := by
  let B := (A t y).hermitianPseudoInverse
  have hB : B.IsSymm := Matrix.isHermitian_hermitianPseudoInverse (A t y)
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have htr : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ w - v t y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) yDot := (hasFDerivAt_id yDot).sub_const _
  have hq : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪u, L u⟫_ℝ)
      (innerSL ℝ (L (yDot - v t y))) (yDot - v t y) :=
    (((hasFDerivAt_id (yDot - v t y)).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext h; simp only [one_div, id_eq, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
            smul_eq_mul, coe_innerSL_apply, L, Matrix.toEuclideanCLM_apply]
          have := hsymm (yDot - v t y) h
          rw [real_inner_comm (B.toEuclideanLin (yDot - v t y)) h]; linarith)
  have hcomp : HasGradientAt (velocityConstraintDensity H₀ v A t y)
      (B.toEuclideanLin (yDot - v t y)) yDot := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((hq.comp yDot htr).sub_const (H₀ t y)).congr_of_eventuallyEq (.of_forall fun w ↦ by
      simp [velocityConstraintDensity_apply, L, B])).congr_fderiv (by ext h; simp [L, B])
  exact hcomp.gradient

/-- In the constant-contraction-rate case (`σ(s, z) = γ`), `∇_y H⁽⁰⁾(t, y) = γ₀ • ∇ ln ρ(y)`
for all `t`, so `A(t, y)` annihilates `∇ ln ρ(y)` at all times (`\label{subsec:H2}`). -/
theorem gradient_zeroOrderPotential_of_const_contractionRate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (st : StandingAssumptions ι) {γ : ℝ}
    (hconst : ∀ s z, contractionRate st.v s z = γ) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) t) y =
        st.γ₀ • logDensityGrad st.ρ y ∧
      (st.A t y).toEuclideanLin (logDensityGrad st.ρ y) = 0 := by
  have hrep : zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) t =
      fun z ↦ st.γ₀ * Real.log (st.ρ z) - st.γ₀ * (Real.log st.ρ₀ + t * γ) := by
    ext z
    have h0 := (zeroOrderPotential_eq_sub_integral_contractionRate (γ₀ := st.γ₀) st.hflow_id
      st.hflow_ode st.hflow_smooth.continuous (st.hv_smooth.of_le (by simp))
      (st.hρ_smooth.of_le (by simp)) st.hρ_pos st.hρ₀ st.hliouville t z).1.1
    rw [h0, Real.log_div (st.hρ_pos z).ne' st.hρ₀.ne']
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hlog : DifferentiableAt ℝ (fun z ↦ Real.log (st.ρ z)) y :=
    ((st.hρ_smooth.differentiable (by simp) y).hasFDerivAt.log (st.hρ_pos y).ne').differentiableAt
  have hgrad : gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) t) y =
      st.γ₀ • logDensityGrad st.ρ y := by
    rw [hrep, logDensityGrad_apply, gradient, fderiv_sub_const, ← gradient,
      show (fun z ↦ st.γ₀ * Real.log (st.ρ z)) = st.γ₀ • (fun z ↦ Real.log (st.ρ z)) from rfl,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  refine ⟨hgrad, ?_⟩
  have hdeg := st.hA_deg t y
  rw [hgrad, map_smul, smul_eq_zero] at hdeg
  exact hdeg.resolve_left st.hγ₀.ne'

/-- Under the integrability hypotheses of `\label{rmk:mean-sigma-zero}`, any spatially constant
contraction rate `σ(t, ·) ≡ γ` must vanish (`γ = 0`). -/
theorem const_contractionRate_eq_zero_of_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (st : StandingAssumptions ι) {γ : ℝ} (t : ℝ)
    (hconst : ∀ z, contractionRate st.v t z = γ)
    (hwi : ∀ i : ι, Integrable (fun z ↦ (Real.log (st.ρ z) * st.ρ z) * st.v t z i))
    (hdw_i : ∀ i : ι, Integrable (fun z ↦
      (fderiv ℝ (fun u ↦ (Real.log (st.ρ u) * st.ρ u) • st.v t u) z
        (EuclideanSpace.single i 1)) i))
    (hρ_int_pos : 0 < ∫ y, st.ρ y) :
    γ = 0 := by
  have h0 : ∫ y : EuclideanSpace ℝ ι, contractionRate st.v t y * st.ρ y = 0 :=
    (integral_spatialDivergence_and_contractionRate_eq_zero (w := fun _ ↦ 0)
      (differentiable_const _) (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ by simp)).2
      (st.hρ_smooth.differentiable (by simp)) st.hρ_pos
      ((st.hv_smooth.differentiable (by simp)).comp
        ((differentiable_const t).prodMk differentiable_id))
      (st.hliouville t) hwi hdw_i
  simp_rw [hconst, integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right hρ_int_pos.ne'

end LegendreAndConstantDiv

/-! ### Section 2: Diffusive Semigroup Property and Macroscopic Counterexample -/

section SemigroupAndMacroscopicCounterexample

private lemma toEuclideanLin_eigenvectorBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext j; simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) j

private lemma inner_hermitianPseudoInverse_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ =
      ∑ i : ι, (hA.eigenvalues i)⁻¹ * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  have heig : ∀ i, A.hermitianPseudoInverse.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i)⁻¹ • hA.eigenvectorBasis i := fun i ↦
    Matrix.hermitianPseudoInverse_def A ▸
      hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (toEuclideanLin_eigenvectorBasis_apply hA i)
  conv_lhs => rhs; rw [← hA.eigenvectorBasis.sum_repr' x, map_sum]
  simp_rw [map_smul, heig, inner_sum, inner_smul_right, real_inner_comm x (hA.eigenvectorBasis _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posDef_and_det_ge_of_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAsym : A.IsSymm) {c_min : ℝ} (hc : 0 < c_min)
    (hle : ∀ w : EuclideanSpace ℝ ι, c_min * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ) :
    A.PosDef ∧ c_min ^ Fintype.card ι ≤ A.det := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAsym
  have heig : ∀ i, c_min ≤ hH.eigenvalues i := fun i ↦ by
    have h1 := hle (hH.eigenvectorBasis i)
    rw [toEuclideanLin_eigenvectorBasis_apply hH i, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i] at h1
    simpa using h1
  refine ⟨hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ lt_of_lt_of_le hc (heig i), ?_⟩
  rw [hH.det_eq_prod_eigenvalues]
  calc c_min ^ Fintype.card ι = ∏ _ : ι, c_min := by simp [Finset.prod_const]
    _ ≤ ∏ i : ι, hH.eigenvalues i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) fun i _ ↦ heig i

private lemma inner_inv_ge_of_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hApd : A.PosDef) {c_max : ℝ} (_hc : 0 < c_max)
    (hle : ∀ w : EuclideanSpace ℝ ι, ⟪w, A.toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    (w : EuclideanSpace ℝ ι) :
    c_max⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, A⁻¹.toEuclideanLin w⟫_ℝ := by
  have hH := hApd.isHermitian
  have heig : ∀ i, hH.eigenvalues i ≤ c_max := fun i ↦ by
    have h1 := hle (hH.eigenvectorBasis i)
    rw [toEuclideanLin_eigenvectorBasis_apply hH i, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i] at h1
    simpa using h1
  rw [← Matrix.hermitianPseudoInverse_of_posDef hApd, inner_hermitianPseudoInverse_eig hH w,
    ← hH.eigenvectorBasis.sum_sq_inner_right w, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ (hApd.eigenvalues_pos i) (heig i)) (sq_nonneg _)

private lemma inner_pseudoInverse_le_of_range_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c_min : ℝ} (hc : 0 < c_min)
    (hge : ∀ w ∈ LinearMap.range A.toEuclideanLin, c_min * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, A.hermitianPseudoInverse.toEuclideanLin u⟫_ℝ ≤ c_min⁻¹ * ‖u‖ ^ 2 := by
  have hH := hA.isHermitian
  rw [inner_hermitianPseudoInverse_eig hH u, ← hH.eigenvectorBasis.sum_sq_inner_right u,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hi : hH.eigenvalues i = 0
  · rw [hi, inv_zero]; positivity
  · have hmem : hH.eigenvectorBasis i ∈ LinearMap.range A.toEuclideanLin :=
      ⟨(hH.eigenvalues i)⁻¹ • hH.eigenvectorBasis i, by
        rw [map_smul, toEuclideanLin_eigenvectorBasis_apply hH i, smul_smul, inv_mul_cancel₀ hi,
          one_smul]⟩
    have h1 := hge (hH.eigenvectorBasis i) hmem
    rw [toEuclideanLin_eigenvectorBasis_apply hH i, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i] at h1
    exact inv_anti₀ hc (by simpa using h1)

private lemma inner_pseudoInverse_ge_of_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c_max : ℝ} (_hc : 0 < c_max)
    (hle : ∀ w : EuclideanSpace ℝ ι, ⟪w, A.toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ LinearMap.range A.toEuclideanLin) :
    c_max⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, A.hermitianPseudoInverse.toEuclideanLin u⟫_ℝ := by
  have hH := hA.isHermitian; rcases hu with ⟨w, rfl⟩
  rw [inner_hermitianPseudoInverse_eig hH _, ← hH.eigenvectorBasis.sum_sq_inner_right _,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i = 0
  · have hz : ⟪hH.eigenvectorBasis i, A.toEuclideanLin w⟫_ℝ = 0 := by
      rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (hH.eigenvectorBasis i) w,
        toEuclideanLin_eigenvectorBasis_apply hH i, hi, zero_smul, inner_zero_left]
    simp [hz]
  · have h1 := hle (hH.eigenvectorBasis i)
    rw [toEuclideanLin_eigenvectorBasis_apply hH i, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i] at h1
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)) (by simpa using h1))
      (sq_nonneg _)

private lemma stepKernel_eq_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δt : ℝ} (hΔt : 0 < Δt) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x y : EuclideanSpace ℝ ι} (hA : (A s x).PosDef) :
    stepKernel Δt H₀ v A s x y =
      (2 * Real.pi * Δt) ^ (-(Fintype.card ι : ℝ) / 2) * (A s x).det ^ (-(1 : ℝ) / 2) *
        Real.exp (Δt * H₀ s x - (1 / 2 : ℝ) * Δt⁻¹ *
          ⟪y - x - Δt • v s x, (A s x)⁻¹.toEuclideanLin (y - x - Δt • v s x)⟫_ℝ) := by
  have hrange : Δt⁻¹ • (y - x) - v s x ∈ LinearMap.range (A s x).toEuclideanLin :=
    ⟨(A s x)⁻¹.toEuclideanLin (Δt⁻¹ • (y - x) - v s x), by
      simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit]⟩
  have hdiff : Δt⁻¹ • (y - x) - v s x = Δt⁻¹ • (y - x - Δt • v s x) := by
    rw [smul_sub Δt⁻¹ (y - x) (Δt • v s x), smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul]
  have hquad : -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (y - x) - v s x,
      (A s x).hermitianPseudoInverse.toEuclideanLin (Δt⁻¹ • (y - x) - v s x)⟫_ℝ - H₀ s x) =
      Δt * H₀ s x - (1 / 2 : ℝ) * Δt⁻¹ *
        ⟪y - x - Δt • v s x, (A s x)⁻¹.toEuclideanLin (y - x - Δt • v s x)⟫_ℝ := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hA, hdiff, map_smul, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [hΔt.ne']; ring
  rw [stepKernel_def, Set.indicator_of_mem hrange, stepNormalization_of_posDef hΔt hA, hquad]

private lemma diffusive_prefactor_cancel {n : ℕ} {θ₁ θ₂ T d₁ d₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hT : 0 < T) (hd₁ : 0 < d₁) :
    (Real.sqrt (θ₁ * θ₂ * T)) ^ n *
      (((2 * Real.pi * (θ₁ * T)) ^ (-(n : ℝ) / 2) * d₁ ^ (-(1 : ℝ) / 2)) *
        ((2 * Real.pi * (θ₂ * T)) ^ (-(n : ℝ) / 2) * d₂ ^ (-(1 : ℝ) / 2)) /
        ((2 * Real.pi * T) ^ (-(n : ℝ) / 2) * d₁ ^ (-(1 : ℝ) / 2))) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * d₂ ^ (-(1 : ℝ) / 2) := by
  let n2 : ℝ := (n : ℝ) / 2
  have hneg : ∀ a : ℝ, 0 < a → a ^ (-(n : ℝ) / 2) = (a ^ n2)⁻¹ := fun a ha ↦ by
    rw [← Real.rpow_neg ha.le]; dsimp [n2]; congr 1; ring
  have hsc : (Real.sqrt (θ₁ * θ₂ * T)) ^ n = θ₁ ^ n2 * θ₂ ^ n2 * T ^ n2 := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_pos (mul_pos hθ₁ hθ₂) hT).le,
      show (1 / 2 : ℝ) * (n : ℝ) = n2 from by dsimp [n2]; ring,
      Real.mul_rpow (mul_pos hθ₁ hθ₂).le hT.le, Real.mul_rpow hθ₁.le hθ₂.le]
  rw [hsc, hneg _ (by positivity), hneg _ (by positivity), hneg _ (by positivity),
    hneg _ (by positivity), Real.mul_rpow (by positivity) (mul_pos hθ₁ hT).le,
    Real.mul_rpow hθ₁.le hT.le, Real.mul_rpow (by positivity) (mul_pos hθ₂ hT).le,
    Real.mul_rpow hθ₂.le hT.le, Real.mul_rpow (by positivity) hT.le]
  have hd : d₁ ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd₁ _).ne'
  have hpi : (2 * Real.pi) ^ n2 ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hp1 : θ₁ ^ n2 ≠ 0 := (Real.rpow_pos_of_pos hθ₁ _).ne'
  have hp2 : θ₂ ^ n2 ≠ 0 := (Real.rpow_pos_of_pos hθ₂ _).ne'
  have hpT : T ^ n2 ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  field_simp [hd, hpi, hp1, hp2, hpT]

private lemma diffusive_quad_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] E) (hL : L.IsSymmetric) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hθ : θ₁ + θ₂ = 1) (u η : E) :
    ⟪Real.sqrt θ₁ • u + Real.sqrt θ₂ • η, L (Real.sqrt θ₁ • u + Real.sqrt θ₂ • η)⟫_ℝ +
      ⟪Real.sqrt θ₂ • u - Real.sqrt θ₁ • η, L (Real.sqrt θ₂ • u - Real.sqrt θ₁ • η)⟫_ℝ =
      ⟪u, L u⟫_ℝ + ⟪η, L η⟫_ℝ := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [← hL η u, real_inner_comm (L η) u]
  calc _ = (Real.sqrt θ₁ ^ 2 + Real.sqrt θ₂ ^ 2) * ⟪u, L u⟫_ℝ +
        (Real.sqrt θ₁ ^ 2 + Real.sqrt θ₂ ^ 2) * ⟪η, L η⟫_ℝ := by ring
    _ = ⟪u, L u⟫_ℝ + ⟪η, L η⟫_ℝ := by
      rw [Real.sq_sqrt hθ₁, Real.sq_sqrt hθ₂, hθ, one_mul, one_mul]

/-- Diffusive Chapman–Kolmogorov semigroup limit (`\label{lem:semigroup}`) for continuous,
uniformly elliptic, bounded `(H₀, v, A)` under diffusive endpoint scaling
`y(T) = x + T • v s x + √T • u`. -/
theorem tendsto_stepKernel_chapmanKolmogorov_diffusive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {θ₁ θ₂ B_H B_v c_min c_max : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ : θ₁ + θ₂ = 1)
    (hH₀_cont : Continuous (Function.uncurry H₀)) (hH₀_bdd : ∀ t z, |H₀ t z| ≤ B_H)
    (hv_cont : Continuous (Function.uncurry v)) (hv_bdd : ∀ t z, ‖v t z‖ ≤ B_v)
    (hA_cont : Continuous (Function.uncurry A)) (hA_symm : ∀ t z, (A t z).IsSymm)
    (hc_min : 0 < c_min) (hA_ge : ∀ t z w, c_min * ‖w‖ ^ 2 ≤ ⟪w, (A t z).toEuclideanLin w⟫_ℝ)
    (hc_max : 0 < c_max) (hA_le : ∀ t z w, ⟪w, (A t z).toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    (s : ℝ) (x u : EuclideanSpace ℝ ι) :
    Tendsto (fun T : ℝ ↦
        (∫ z, stepKernel (θ₁ * T) H₀ v A s x z *
            stepKernel (θ₂ * T) H₀ v A (s + θ₁ * T) z (x + T • v s x + Real.sqrt T • u)) /
          stepKernel T H₀ v A s x (x + T • v s x + Real.sqrt T • u))
      (𝓝[>] 0) (𝓝 1) := by
  have hApd : ∀ t z, (A t z).PosDef := fun t z ↦
    (posDef_and_det_ge_of_lower_bound (hA_symm t z) hc_min (hA_ge t z)).1
  have hAdet_ge : ∀ t z, c_min ^ Fintype.card ι ≤ (A t z).det := fun t z ↦
    (posDef_and_det_ge_of_lower_bound (hA_symm t z) hc_min (hA_ge t z)).2
  have hAinv_ge : ∀ t z w, c_max⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, (A t z)⁻¹.toEuclideanLin w⟫_ℝ := fun t z w ↦
    inner_inv_ge_of_upper_bound (hApd t z) hc_max (hA_le t z) w
  let yT : ℝ → EuclideanSpace ℝ ι := fun T ↦ x + T • v s x + Real.sqrt T • u
  let zStar : ℝ → EuclideanSpace ℝ ι := fun T ↦ x + (θ₁ * T) • v s x + (θ₁ * Real.sqrt T) • u
  let sc : ℝ → ℝ := fun T ↦ Real.sqrt (θ₁ * θ₂ * T)
  let zPt : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun T η ↦ zStar T + sc T • η
  let rTerm : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun T η ↦ Real.sqrt (θ₂ * T) • (v s x - v (s + θ₁ * T) (zPt T η))
  let w₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun η ↦ Real.sqrt θ₁ • u + Real.sqrt θ₂ • η
  let w₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun T η ↦ Real.sqrt θ₂ • u - Real.sqrt θ₁ • η + rTerm T η
  let F : ℝ → EuclideanSpace ℝ ι → ℝ := fun T η ↦
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (A (s + θ₁ * T) (zPt T η)).det ^ (-(1 : ℝ) / 2) *
      Real.exp (θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x) +
        (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ)
  have h_eq_int : ∀ T : ℝ, 0 < T →
      (∫ z, stepKernel (θ₁ * T) H₀ v A s x z *
          stepKernel (θ₂ * T) H₀ v A (s + θ₁ * T) z (yT T)) /
        stepKernel T H₀ v A s x (yT T) = ∫ η, F T η := fun T hT ↦ by
    have hT1 : 0 < θ₁ * T := mul_pos hθ₁ hT
    have hT2 : 0 < θ₂ * T := mul_pos hθ₂ hT
    have hsc_pos : 0 < sc T := Real.sqrt_pos.mpr (mul_pos (mul_pos hθ₁ hθ₂) hT)
    rw [← integral_div, ← integral_add_left_eq_self _ (zStar T)]
    have hsmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun w ↦ stepKernel (θ₁ * T) H₀ v A s x (zStar T + w) *
        stepKernel (θ₂ * T) H₀ v A (s + θ₁ * T) (zStar T + w) (yT T) /
        stepKernel T H₀ v A s x (yT T)) (sc T) (hR := hsc_pos.le)
    rw [finrank_euclideanSpace, smul_eq_mul] at hsmul
    rw [← one_mul (∫ w, _), ← mul_inv_cancel₀ (pow_ne_zero (Fintype.card ι) hsc_pos.ne'),
      mul_assoc, ← hsmul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [stepKernel_eq_of_posDef hT1 H₀ v A (hApd s x),
      stepKernel_eq_of_posDef hT2 H₀ v A (hApd (s + θ₁ * T) (zPt T η)),
      stepKernel_eq_of_posDef hT H₀ v A (hApd s x)]
    have hd0 : yT T - x - T • v s x = Real.sqrt T • u := by dsimp only [yT]; abel
    have hd1 : zPt T η - x - (θ₁ * T) • v s x = Real.sqrt (θ₁ * T) • w₁ η := by
      dsimp only [zPt, zStar, sc, w₁]
      have hs1 : Real.sqrt (θ₁ * θ₂ * T) = Real.sqrt (θ₁ * T) * Real.sqrt θ₂ := by
        rw [show θ₁ * θ₂ * T = (θ₁ * T) * θ₂ by ring, Real.sqrt_mul (mul_nonneg hθ₁.le hT.le)]
      have hs2 : θ₁ * Real.sqrt T = Real.sqrt (θ₁ * T) * Real.sqrt θ₁ := by
        rw [Real.sqrt_mul hθ₁.le, mul_right_comm, Real.mul_self_sqrt hθ₁.le]
      rw [smul_add, smul_smul, smul_smul, ← hs1, ← hs2]
      abel
    have hd2 : yT T - zPt T η - (θ₂ * T) • v (s + θ₁ * T) (zPt T η) =
        Real.sqrt (θ₂ * T) • w₂ T η := by
      dsimp only [yT, zPt, zStar, sc, w₂, rTerm]
      have hs1 : Real.sqrt (θ₁ * θ₂ * T) = Real.sqrt (θ₂ * T) * Real.sqrt θ₁ := by
        rw [show θ₁ * θ₂ * T = (θ₂ * T) * θ₁ by ring, Real.sqrt_mul (mul_nonneg hθ₂.le hT.le)]
      have hs2 : θ₂ * Real.sqrt T = Real.sqrt (θ₂ * T) * Real.sqrt θ₂ := by
        rw [Real.sqrt_mul hθ₂.le, mul_right_comm, Real.mul_self_sqrt hθ₂.le]
      have hs3 : Real.sqrt (θ₂ * T) * Real.sqrt (θ₂ * T) = θ₂ * T := Real.mul_self_sqrt hT2.le
      have h_v : T • v s x - (θ₁ * T) • v s x = (θ₂ * T) • v s x := by
        have hsum : θ₁ * T + θ₂ * T = T := by rw [← add_mul, hθ, one_mul]
        rw [← sub_smul, show T - θ₁ * T = θ₂ * T by linarith]
      have h_u : Real.sqrt T • u - (θ₁ * Real.sqrt T) • u = (θ₂ * Real.sqrt T) • u := by
        have hsum : θ₁ * Real.sqrt T + θ₂ * Real.sqrt T = Real.sqrt T := by
          rw [← add_mul, hθ, one_mul]
        rw [← sub_smul, show Real.sqrt T - θ₁ * Real.sqrt T = θ₂ * Real.sqrt T by linarith]
      calc
        _ = (T • v s x - (θ₁ * T) • v s x) + (Real.sqrt T • u - (θ₁ * Real.sqrt T) • u) -
              Real.sqrt (θ₁ * θ₂ * T) • η - (θ₂ * T) • v (s + θ₁ * T) (zPt T η) := by abel
        _ = (θ₂ * T) • v s x + (θ₂ * Real.sqrt T) • u - Real.sqrt (θ₁ * θ₂ * T) • η -
              (θ₂ * T) • v (s + θ₁ * T) (zPt T η) := by rw [h_v, h_u]
        _ = _ := by
          rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, ← hs1, ← hs2, hs3, smul_sub]
          abel
    have hq_sc : ∀ {c : ℝ} (hc : 0 < c) (M : Matrix ι ι ℝ) (z w : EuclideanSpace ℝ ι),
        z = Real.sqrt c • w → c⁻¹ * ⟪z, M.toEuclideanLin z⟫_ℝ = ⟪w, M.toEuclideanLin w⟫_ℝ := by
      rintro c hc M z w rfl
      simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      rw [← mul_assoc (Real.sqrt c), Real.mul_self_sqrt hc.le, ← mul_assoc,
        inv_mul_cancel₀ hc.ne', one_mul]
    have hexp : Real.exp (θ₁ * T * H₀ s x - (1 / 2 : ℝ) * (θ₁ * T)⁻¹ *
            ⟪zPt T η - x - (θ₁ * T) • v s x,
              (A s x)⁻¹.toEuclideanLin (zPt T η - x - (θ₁ * T) • v s x)⟫_ℝ) *
          Real.exp (θ₂ * T * H₀ (s + θ₁ * T) (zPt T η) - (1 / 2 : ℝ) * (θ₂ * T)⁻¹ *
            ⟪yT T - zPt T η - (θ₂ * T) • v (s + θ₁ * T) (zPt T η),
              (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin
                (yT T - zPt T η - (θ₂ * T) • v (s + θ₁ * T) (zPt T η))⟫_ℝ) /
          Real.exp (T * H₀ s x - (1 / 2 : ℝ) * T⁻¹ *
            ⟪yT T - x - T • v s x, (A s x)⁻¹.toEuclideanLin (yT T - x - T • v s x)⟫_ℝ) =
        Real.exp (θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x) +
          (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1
      rw [mul_assoc (1 / 2 : ℝ) (θ₁ * T)⁻¹ _, hq_sc hT1 _ _ _ hd1,
        mul_assoc (1 / 2 : ℝ) (θ₂ * T)⁻¹ _, hq_sc hT2 _ _ _ hd2,
        mul_assoc (1 / 2 : ℝ) T⁻¹ _, hq_sc hT _ _ _ hd0]
      rw [show T * H₀ s x = (θ₁ + θ₂) * (T * H₀ s x) by rw [hθ, one_mul]]
      ring
    have hpre := diffusive_prefactor_cancel (n := Fintype.card ι)
      (d₂ := (A (s + θ₁ * T) (zPt T η)).det) hθ₁ hθ₂ hT (hApd s x).det_pos
    have hmul_eq : ∀ a1 e1 a2 e2 a3 e3 : ℝ,
        sc T ^ Fintype.card ι * ((a1 * e1) * (a2 * e2) / (a3 * e3)) =
          (sc T ^ Fintype.card ι * (a1 * a2 / a3)) * (e1 * e2 / e3) := fun _ _ _ _ _ _ ↦ by ring
    rw [hmul_eq, hpre, hexp]
  let A_dom : Matrix ι ι ℝ := (2 * c_max / θ₁) • (1 : Matrix ι ι ℝ)
  have hA_dom_pd : A_dom.PosDef := Matrix.PosDef.one.smul (by positivity)
  let K_dom : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (c_min ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
    Real.exp (θ₂ * (2 * B_H) + (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ +
      (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 / (2 * c_max))
  let C_dom : ℝ := K_dom / stepNormalization 1 A_dom
  let G : EuclideanSpace ℝ ι → ℝ :=
    fun η ↦ C_dom * stepKernel 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ A_dom) 0 0 η
  have hG_int : Integrable G := (integrable_stepKernel zero_lt_one _ _ _ hA_dom_pd).const_mul _
  have hG_eq : ∀ η, G η = K_dom * Real.exp (-(θ₁ / (4 * c_max)) * ‖η‖ ^ 2) := fun η ↦ by
    have hinv_dom : A_dom⁻¹ = (θ₁ / (2 * c_max)) • (1 : Matrix ι ι ℝ) := by
      dsimp only [A_dom]
      exact (Matrix.inv_smul' (1 : Matrix ι ι ℝ) (Units.mk0 (2 * c_max / θ₁) (by positivity))
        (by simp)).trans (by simp [Units.smul_def, inv_div])
    have hlin_dom : A_dom⁻¹.toEuclideanLin η = (θ₁ / (2 * c_max)) • η := by
      rw [hinv_dom]; ext i; simp
    have h1 : stepKernel 1 (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : EuclideanSpace ℝ ι))
        (fun _ _ ↦ A_dom) 0 0 η =
        stepNormalization 1 A_dom * Real.exp (-(θ₁ / (4 * c_max)) * ‖η‖ ^ 2) := by
      rw [stepKernel_eq_of_posDef zero_lt_one _ _ _ hA_dom_pd,
        stepNormalization_of_posDef zero_lt_one hA_dom_pd]
      simp only [zero_sub, sub_zero, mul_zero, smul_zero, inv_one, hlin_dom,
        inner_smul_right, real_inner_self_eq_norm_sq]
      congr 2; ring
    dsimp only [G, C_dom]; rw [h1]
    field_simp [(stepNormalization_pos zero_lt_one hA_dom_pd.posSemidef).ne']
  have hmeas : ∀ᶠ T in 𝓝[>] 0, AEStronglyMeasurable (F T) volume := by
    filter_upwards [self_mem_nhdsWithin] with T _
    have hzPt_c : Continuous (fun η ↦ zPt T η) :=
      (continuous_const (y := zStar T)).add (continuous_id.const_smul (sc T))
    have hpair_c : Continuous (fun η ↦ (s + θ₁ * T, zPt T η)) :=
      continuous_const.prodMk hzPt_c
    have hA_tz : Continuous (fun η ↦ A (s + θ₁ * T) (zPt T η)) := hA_cont.comp hpair_c
    have hA_inv_tz : Continuous (fun η ↦ (A (s + θ₁ * T) (zPt T η))⁻¹) :=
      continuous_iff_continuousAt.mpr fun η ↦
        (continuousAt_matrix_inv _ (by
          change ContinuousAt (fun t : ℝ ↦ Ring.inverse t) (A (s + θ₁ * T) (zPt T η)).det
          simp only [Ring.inverse_eq_inv']
          exact continuousAt_id.inv₀ (hApd _ _).det_pos.ne')).comp hA_tz.continuousAt
    have hv_tz : Continuous (fun η ↦ v (s + θ₁ * T) (zPt T η)) := hv_cont.comp hpair_c
    have hH₀_tz : Continuous (fun η ↦ H₀ (s + θ₁ * T) (zPt T η)) := hH₀_cont.comp hpair_c
    have hw1_c : Continuous w₁ :=
      (continuous_const (y := Real.sqrt θ₁ • u)).add (continuous_id.const_smul (Real.sqrt θ₂))
    have hw2_c : Continuous (fun η ↦ w₂ T η) :=
      ((continuous_const (y := Real.sqrt θ₂ • u)).sub (continuous_id.const_smul (Real.sqrt θ₁))).add
        (((continuous_const (y := v s x)).sub hv_tz).const_smul (Real.sqrt (θ₂ * T)))
    have hF_c : Continuous (F T) := by
      dsimp only [F]
      refine (continuous_const.mul (hA_tz.matrix_det.rpow_const fun _ ↦
        Or.inl (hApd _ _).det_pos.ne')).mul (Real.continuous_exp.comp ?_)
      have hH_c : Continuous (fun η ↦ θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x)) :=
        continuous_const.mul (hH₀_tz.sub continuous_const)
      have hQ1_c : Continuous (fun η ↦ (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ) :=
        continuous_const.mul
          (hw1_c.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) (A s x)⁻¹).continuous.comp hw1_c))
      have hQ2_c : Continuous (fun η ↦ (1 / 2 : ℝ) *
          ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ) :=
        continuous_const.mul (hw2_c.inner
          ((Matrix.continuous_toEuclideanCLM.comp hA_inv_tz).clm_apply hw2_c))
      exact ((hH_c.add continuous_const).sub hQ1_c).sub hQ2_c
    exact hF_c.aestronglyMeasurable
  have hbound : ∀ᶠ T in 𝓝[>] 0, ∀ᵐ η, ‖F T η‖ ≤ G η := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
      with T hT1 hT0
    refine .of_forall fun η ↦ ?_
    rw [hG_eq η, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (hApd _ _).det_pos.le _)) (Real.exp_pos _).le)]
    have hcpow : 0 < c_min ^ Fintype.card ι := pow_pos hc_min _
    have hdet_le : (A (s + θ₁ * T) (zPt T η)).det ^ (-(1 : ℝ) / 2) ≤
        (c_min ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (hApd _ _).det_pos.le, Real.rpow_neg hcpow.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcpow _)
        (Real.rpow_le_rpow hcpow.le (hAdet_ge _ _) (by norm_num))
    have hH_le : θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x) ≤ θ₂ * (2 * B_H) := by
      have hB : 0 ≤ B_H := (abs_nonneg _).trans (hH₀_bdd s x)
      have hd : H₀ (s + θ₁ * T) (zPt T η) - H₀ s x ≤ 2 * B_H := by
        linarith [(abs_le.mp (hH₀_bdd (s + θ₁ * T) (zPt T η))).2, (abs_le.mp (hH₀_bdd s x)).1]
      calc θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x) ≤ θ₂ * T * (2 * B_H) :=
            mul_le_mul_of_nonneg_left hd (mul_nonneg hθ₂.le (le_of_lt hT0))
        _ ≤ θ₂ * 1 * (2 * B_H) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hT1) hθ₂.le)
              (by linarith)
        _ = θ₂ * (2 * B_H) := by ring
    have hQ1_nn : 0 ≤ (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ :=
      mul_nonneg (by norm_num) (posSemidef_toEuclideanLin_nonneg (hApd s x).inv.posSemidef _)
    have hr_le : ‖rTerm T η‖ ≤ Real.sqrt θ₂ * (2 * B_v) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_of_le_one_right hθ₂.le (le_of_lt hT1)))
        (by calc ‖v s x - v (s + θ₁ * T) (zPt T η)‖ ≤ ‖v s x‖ + ‖v (s + θ₁ * T) (zPt T η)‖ :=
                norm_sub_le _ _
              _ ≤ 2 * B_v := by linarith [hv_bdd s x, hv_bdd (s + θ₁ * T) (zPt T η)])
        (norm_nonneg _) (Real.sqrt_nonneg _)
    have hnorm_w2 : (1 / 2 : ℝ) * θ₁ * ‖η‖ ^ 2 - (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 ≤
        ‖w₂ T η‖ ^ 2 := by
      let bV := Real.sqrt θ₂ • u + rTerm T η
      have htri : ‖Real.sqrt θ₁ • η‖ ≤ ‖w₂ T η‖ + ‖bV‖ := by
        have hsplit : Real.sqrt θ₁ • η = -(w₂ T η) + bV := by dsimp only [w₂, bV]; abel
        rw [hsplit, ← norm_neg (w₂ T η)]
        exact norm_add_le _ _
      have hsq : ‖Real.sqrt θ₁ • η‖ ^ 2 ≤ 2 * ‖w₂ T η‖ ^ 2 + 2 * ‖bV‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w₂ T η‖ - ‖bV‖), htri, norm_nonneg (Real.sqrt θ₁ • η),
          norm_nonneg (w₂ T η), norm_nonneg bV]
      have hsc_a : ‖Real.sqrt θ₁ • η‖ ^ 2 = θ₁ * ‖η‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hθ₁.le]
      have hb_le : ‖bV‖ ≤ Real.sqrt θ₂ * (‖u‖ + 2 * B_v) := by
        calc ‖bV‖ ≤ ‖Real.sqrt θ₂ • u‖ + ‖rTerm T η‖ := norm_add_le _ _
          _ ≤ Real.sqrt θ₂ * ‖u‖ + Real.sqrt θ₂ * (2 * B_v) := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact add_le_add le_rfl hr_le
          _ = Real.sqrt θ₂ * (‖u‖ + 2 * B_v) := by ring
      have hB_v : 0 ≤ B_v := (norm_nonneg (v s x)).trans (hv_bdd s x)
      have huB : 0 ≤ Real.sqrt θ₂ * (‖u‖ + 2 * B_v) := by positivity
      have hb_sq : ‖bV‖ ^ 2 ≤ (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg bV]) hb_le
      nlinarith
    have hQ2_ge : (θ₁ / (4 * c_max)) * ‖η‖ ^ 2 -
        (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 / (2 * c_max) ≤
        (1 / 2 : ℝ) * ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hnorm_w2 (by positivity : 0 ≤ (1 / 2 : ℝ) * c_max⁻¹)
      have h2 := mul_le_mul_of_nonneg_left (hAinv_ge (s + θ₁ * T) (zPt T η) (w₂ T η))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hle := (h1.trans_eq (mul_assoc _ _ _)).trans h2
      refine le_trans (le_of_eq ?_) hle
      field_simp [hc_max.ne']; ring
    have hexp_le : Real.exp (θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x) +
        (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ) ≤
        Real.exp (θ₂ * (2 * B_H) + (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ +
          (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 / (2 * c_max)) *
        Real.exp (-(θ₁ / (4 * c_max)) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (c_min ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
            (Real.exp (θ₂ * (2 * B_H) + (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ +
              (Real.sqrt θ₂ * (‖u‖ + 2 * B_v)) ^ 2 / (2 * c_max)) *
            Real.exp (-(θ₁ / (4 * c_max)) * ‖η‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdet_le (by positivity)) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = K_dom * Real.exp (-(θ₁ / (4 * c_max)) * ‖η‖ ^ 2) := by
          dsimp only [K_dom]; ring
  let L : EuclideanSpace ℝ ι → ℝ :=
    stepKernel 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ A s x) 0 0
  have hlim_pt : ∀ᵐ η, Tendsto (fun T ↦ F T η) (𝓝[>] 0) (𝓝 (L η)) := .of_forall fun η ↦ by
    have ht0 : Tendsto (fun T : ℝ ↦ T) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht0
    have hzStar_lim : Tendsto zStar (𝓝[>] 0) (𝓝 x) := by
      simpa [zStar] using (tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul_const
        (v s x))).add ((tendsto_const_nhds.mul hsqrt0).smul_const u)
    have hsc_lim : Tendsto sc (𝓝[>] 0) (𝓝 0) := by
      simpa [sc, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht0)
    have hzPt_lim : Tendsto (fun T ↦ zPt T η) (𝓝[>] 0) (𝓝 x) := by
      simpa [zPt] using hzStar_lim.add (hsc_lim.smul_const η)
    have hs'_lim : Tendsto (fun T ↦ s + θ₁ * T) (𝓝[>] 0) (𝓝 s) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ht0)
    have hA_lim : Tendsto (fun T ↦ A (s + θ₁ * T) (zPt T η)) (𝓝[>] 0) (𝓝 (A s x)) :=
      hA_cont.continuousAt.tendsto.comp (hs'_lim.prodMk_nhds hzPt_lim)
    have hdet_lim : Tendsto (fun T ↦ (A (s + θ₁ * T) (zPt T η)).det ^ (-(1 : ℝ) / 2))
        (𝓝[>] 0) (𝓝 ((A s x).det ^ (-(1 : ℝ) / 2))) :=
      (continuousAt_id.rpow_const (Or.inl (hApd s x).det_pos.ne')).tendsto.comp
        ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hA_lim)
    have hAinv_lim : Tendsto (fun T ↦ (A (s + θ₁ * T) (zPt T η))⁻¹) (𝓝[>] 0) (𝓝 (A s x)⁻¹) := by
      have hdet_inv : ContinuousAt (fun t : ℝ ↦ Ring.inverse t) (A s x).det := by
        simp only [Ring.inverse_eq_inv']
        exact continuousAt_id.inv₀ (hApd s x).det_pos.ne'
      exact (continuousAt_matrix_inv (A s x) hdet_inv).tendsto.comp hA_lim
    have hr_lim : Tendsto (fun T ↦ rTerm T η) (𝓝[>] 0) (𝓝 0) := by
      have hv_lim := hv_cont.continuousAt.tendsto.comp (hs'_lim.prodMk_nhds hzPt_lim)
      have hsq : Tendsto (fun T ↦ Real.sqrt (θ₂ * T)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using
          Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht0)
      simpa [rTerm] using hsq.smul (tendsto_const_nhds.sub hv_lim)
    have hw2_lim : Tendsto (fun T ↦ w₂ T η) (𝓝[>] 0)
        (𝓝 (Real.sqrt θ₂ • u - Real.sqrt θ₁ • η)) := by
      simpa [w₂] using tendsto_const_nhds.add hr_lim
    have hH_lim : Tendsto (fun T ↦ θ₂ * T * (H₀ (s + θ₁ * T) (zPt T η) - H₀ s x))
        (𝓝[>] 0) (𝓝 0) := by
      have hH0 := hH₀_cont.continuousAt.tendsto.comp (hs'_lim.prodMk_nhds hzPt_lim)
      simpa using (tendsto_const_nhds.mul ht0).mul (hH0.sub tendsto_const_nhds)
    have hQ2_lim : Tendsto (fun T ↦ (1 / 2 : ℝ) *
          ⟪w₂ T η, (A (s + θ₁ * T) (zPt T η))⁻¹.toEuclideanLin (w₂ T η)⟫_ℝ) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * ⟪Real.sqrt θ₂ • u - Real.sqrt θ₁ • η,
          (A s x)⁻¹.toEuclideanLin (Real.sqrt θ₂ • u - Real.sqrt θ₁ • η)⟫_ℝ)) :=
      tendsto_const_nhds.mul (hw2_lim.inner
        ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
          ((Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp hAinv_lim).prodMk_nhds
            hw2_lim)))
    have hL_eq : L η = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (A s x).det ^ (-(1 : ℝ) / 2) *
        Real.exp (0 + (1 / 2 : ℝ) * ⟪u, (A s x)⁻¹.toEuclideanLin u⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w₁ η, (A s x)⁻¹.toEuclideanLin (w₁ η)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪Real.sqrt θ₂ • u - Real.sqrt θ₁ • η,
            (A s x)⁻¹.toEuclideanLin (Real.sqrt θ₂ • u - Real.sqrt θ₁ • η)⟫_ℝ) := by
      have hq := diffusive_quad_identity (A s x)⁻¹.toEuclideanLin
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hApd s x).inv.isHermitian) hθ₁.le hθ₂.le hθ u η
      have hL0 := stepKernel_eq_of_posDef zero_lt_one (fun _ _ ↦ (0 : ℝ))
        (fun _ _ ↦ (0 : EuclideanSpace ℝ ι)) (fun _ _ ↦ A s x) (s := 0) (x := 0) (y := η)
        (hApd s x)
      dsimp only [L]; rw [hL0]
      simp only [mul_one, one_mul, smul_zero, sub_zero, inv_one, w₁]
      congr 2; linarith
    rw [hL_eq]
    exact (tendsto_const_nhds.mul hdet_lim).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (((hH_lim.add tendsto_const_nhds).sub tendsto_const_nhds).sub hQ2_lim))
  have hlim_int := tendsto_integral_filter_of_dominated_convergence G hmeas hbound hG_int hlim_pt
  rw [show ∫ η, L η = 1 from by
    have hintL := integral_stepKernel_eq_exp zero_lt_one (fun _ _ ↦ (0 : ℝ))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ ι)) (fun _ _ ↦ A s x) (s := 0) (x := 0) (hApd s x)
    dsimp only [L]; rw [hintL, mul_zero, Real.exp_zero]] at hlim_int
  exact hlim_int.congr'
    (by filter_upwards [self_mem_nhdsWithin] with T hT; exact (h_eq_int T hT).symm)

private def macroAFun : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ y ↦ Matrix.of fun _ _ ↦ 1 + (Real.sin (y 0)) ^ 2

private lemma macroAFun_posDef (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : (macroAFun t y).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [macroAFun]) fun w hw ↦ by
    have hw0 : w 0 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
    have hpos : 0 < 1 + (Real.sin (y 0)) ^ 2 := by linarith [sq_nonneg (Real.sin (y 0))]
    simp only [macroAFun, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      star_trivial]
    nlinarith [sq_pos_of_ne_zero hw0, hpos]

private def macroStandingAssumptions : StandingAssumptions (Fin 1) where
  γ₀ := 1
  hγ₀ := one_pos
  ρ₀ := 1
  hρ₀ := one_pos
  v := fun _ _ ↦ 0
  hv_smooth := contDiff_const
  flow := fun _ _ z ↦ z
  hflow_id := fun _ _ ↦ rfl
  hflow_comp := fun _ _ _ _ ↦ rfl
  hflow_ode := fun _ _ z ↦ hasDerivAt_const _ z
  hflow_smooth := contDiff_snd.comp contDiff_snd
  ρ := fun _ ↦ 1
  hρ_smooth := contDiff_const
  hρ_pos := fun _ ↦ one_pos
  hliouville := fun _ _ ↦ by simp [spatialDivergence_def]
  A := macroAFun
  hA_smooth := fun i j ↦ by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ macroAFun p.1 p.2 i j) =
        fun p ↦ 1 + (Real.sin ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) p.2)) ^ 2 := by
      ext p; simp [macroAFun]
    rw [hfun]
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_snd
    exact contDiff_const.add ((Real.contDiff_sin.comp hp).pow 2)
  hA_psd := fun t y ↦ (macroAFun_posDef t y).posSemidef
  rankA := 1
  hA_rank := fun t y ↦ by
    rw [(macroAFun_posDef t y).isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦
        ((macroAFun_posDef t y).eigenvalues_pos i).ne')]
    simp
  hA_deg := fun t y ↦ by
    have h0 : zeroOrderPotential 1 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
        (fun _ w ↦ w) t = 0 := funext fun _ ↦ by simp [zeroOrderPotential_apply]
    simp [h0, gradient]
  hA_transport := fun t y ↦ by
    have hd : driftJacobian (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t y = 0 := by
      ext a b; simp [driftJacobian_apply]
    have hmd :
        matrixMaterialDeriv (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) macroAFun t y = 0 := by
      ext a b
      rw [matrixMaterialDeriv_apply, materialDeriv_apply]
      have hderiv : deriv (fun τ ↦ macroAFun τ y a b) t = 0 := deriv_const t _
      simp [hderiv]
    dsimp only
    simp [hmd, reducedJacobian_def, rotationalCompensator_def, hd]

/-- Macroscopic counterexample for `\label{lem:semigroup}`: when `v = 0` and `A(y) = 1 + sin²(y)`,
the Chapman–Kolmogorov ratio at fixed macroscopic endpoints `x = 0` and `y = e₀` diverges to `+∞`
as `T → 0⁺`, demonstrating that `\label{lem:semigroup}` requires diffusive endpoint scaling. -/
theorem stepKernel_chapmanKolmogorov_macroscopic_divergence :
    ∃ (st : StandingAssumptions (Fin 1)) (x y : EuclideanSpace ℝ (Fin 1)),
      (∀ t z, zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w) t z = 0) ∧
      Tendsto (fun T : ℝ ↦
          (∫ z, stepKernel ((1 / 2 : ℝ) * T)
              (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w))
              st.v st.A 0 x z *
            stepKernel ((1 / 2 : ℝ) * T)
              (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w))
              st.v st.A (0 + (1 / 2 : ℝ) * T) z y) /
          stepKernel T
            (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)) st.v st.A 0 x y)
        (𝓝[>] 0) atTop := by
  let st := macroStandingAssumptions
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hH₀ : ∀ t z, zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w) t z = 0 :=
    fun _ _ ↦ by simp [st, macroStandingAssumptions, zeroOrderPotential_apply]
  refine ⟨st, x, y, hH₀, ?_⟩
  let φ : ℝ → ℝ := fun u ↦ 1 / 2 - u ^ 2 - (1 - u) ^ 2 / (1 + (Real.sin u) ^ 2)
  have hφ_cont : Continuous φ :=
    (continuous_const.sub (continuous_id.pow 2)).sub
      (((continuous_const.sub continuous_id).pow 2).div
        (continuous_const.add (Real.continuous_sin.pow 2))
        fun u ↦ by linarith [sq_nonneg (Real.sin u)])
  have hφ_pos : 0 < φ (1 / 2) := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 1 / 2) (by norm_num)
      (by linarith [Real.two_le_pi])
    have hdiv : (1 - (1 / 2 : ℝ)) ^ 2 / (1 + (Real.sin (1 / 2)) ^ 2) < 1 / 4 := by
      rw [show (1 - (1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) by norm_num]
      exact div_lt_self (by norm_num) (by linarith [sq_pos_of_pos hsin])
    dsimp only [φ]; linarith
  obtain ⟨δ, hδ_pos, hδ_φ⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 1 / 2))
    (φ (1 / 2) / 2) (half_pos hφ_pos)
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he1_mp : MeasurePreserving e1 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  let C_lb : ℝ := Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * δ *
    (2 : ℝ) ^ (1 / 2 : ℝ)
  have hC_pos : 0 < C_lb := by positivity
  let H₀_fun := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
  have hH₀' : ∀ t z, H₀_fun t z = 0 := hH₀
  have h_lb : ∀ᶠ T in 𝓝[>] 0, C_lb * T ^ (-(1 / 2 : ℝ)) ≤
      (∫ z, stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A 0 x z *
        stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A (0 + (1 / 2 : ℝ) * T) z y) /
      stepKernel T H₀_fun st.v st.A 0 x y := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT_pos : 0 < T := hT; have hT2 : 0 < (1 / 2 : ℝ) * T := mul_pos (by norm_num) hT_pos
    have hAx : st.A 0 x = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [st, macroStandingAssumptions, macroAFun, x]
    have hK0 : stepKernel T H₀_fun st.v st.A 0 x y =
        (2 * Real.pi * T) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (2 * T))) := by
      rw [stepKernel_eq_of_posDef hT_pos H₀_fun st.v st.A (macroAFun_posDef 0 x)]
      have hv0 : st.v 0 x = 0 := rfl
      have hin : ⟪y - x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (y - x)⟫_ℝ = 1 := by
        simp [x, y]
      simp only [hAx, Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
        inv_one, hH₀', hv0, smul_zero, sub_zero, hin]
      ring_nf
    have hK1 : ∀ u : ℝ, stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A 0 x (e1 u) =
        (Real.pi * T) ^ (-(1 : ℝ) / 2) * Real.exp (-(u ^ 2 / T)) := fun u ↦ by
      rw [stepKernel_eq_of_posDef hT2 H₀_fun st.v st.A (macroAFun_posDef 0 x)]
      have hv0 : st.v 0 x = 0 := rfl
      have hin : ⟪e1 u, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (e1 u)⟫_ℝ = u ^ 2 := by
        rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        rfl
      simp only [hAx, Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
        inv_one, hH₀', hv0, smul_zero, sub_zero, x, hin]
      have h2pi : 2 * Real.pi * ((1 / 2 : ℝ) * T) = Real.pi * T := by ring
      have hexp : 1 / 2 * T * 0 - 1 / 2 * (1 / 2 * T)⁻¹ * u ^ 2 = -(u ^ 2 / T) := by
        field_simp [hT_pos.ne']; ring
      rw [h2pi, hexp]
    let a : ℝ → ℝ := fun u ↦ 1 + (Real.sin u) ^ 2
    have ha_cont : Continuous a := continuous_const.add (Real.continuous_sin.pow 2)
    have ha_ge : ∀ u, 1 ≤ a u := fun u ↦ by dsimp [a]; linarith [sq_nonneg (Real.sin u)]
    have ha_le : ∀ u, a u ≤ 2 := fun u ↦ by dsimp [a]; linarith [Real.sin_sq_le_one u]
    have ha_ne : ∀ u, a u ≠ 0 := fun u ↦ (by linarith [ha_ge u] : 0 < a u).ne'
    have hK2 : ∀ u : ℝ, stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A (0 + (1 / 2 : ℝ) * T)
          (e1 u) y =
        (Real.pi * T) ^ (-(1 : ℝ) / 2) * (a u) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((1 - u) ^ 2 / (a u * T))) := fun u ↦ by
      rw [stepKernel_eq_of_posDef hT2 H₀_fun st.v st.A (macroAFun_posDef (0 + 1 / 2 * T) (e1 u))]
      have hAst : st.A (0 + (1 / 2 : ℝ) * T) (e1 u) = Matrix.of fun _ _ ↦ a u := rfl
      have hdet : (st.A (0 + (1 / 2 : ℝ) * T) (e1 u)).det = a u := by
        rw [hAst, Matrix.det_unique]; rfl
      have hinv1 : (st.A (0 + (1 / 2 : ℝ) * T) (e1 u))⁻¹ = Matrix.of fun _ _ ↦ (a u)⁻¹ := by
        ext i j; fin_cases i; fin_cases j
        have ha_pos : 0 < a u := by linarith [ha_ge u]
        rw [hAst, Matrix.inv_def, Matrix.det_unique]; simp
      have hin : ⟪y - e1 u, (st.A (0 + (1 / 2 : ℝ) * T) (e1 u))⁻¹.toEuclideanLin (y - e1 u)⟫_ℝ =
          (1 - u) ^ 2 / a u := by
        rw [hinv1, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.of_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        have hy0 : y 0 = 1 := by simp [y]
        have he0 : (e1 u) 0 = u := rfl
        rw [hy0, he0, div_eq_mul_inv]; ring
      have hv0 : st.v (0 + (1 / 2 : ℝ) * T) (e1 u) = 0 := rfl
      simp only [Fintype.card_fin, Nat.cast_one, hdet, hH₀', hv0, smul_zero, sub_zero, hin]
      have h2pi : 2 * Real.pi * ((1 / 2 : ℝ) * T) = Real.pi * T := by ring
      have hexp : 1 / 2 * T * 0 - 1 / 2 * (1 / 2 * T)⁻¹ * ((1 - u) ^ 2 / a u) =
          -((1 - u) ^ 2 / (a u * T)) := by
        field_simp [hT_pos.ne', ha_ne u]; ring
      rw [h2pi, hexp]
    let g : ℝ → ℝ := fun u ↦
      stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A 0 x (e1 u) *
      stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A (0 + (1 / 2 : ℝ) * T) (e1 u) y /
      stepKernel T H₀_fun st.v st.A 0 x y
    have hg_eq : ∀ u : ℝ, g u = Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) *
        T ^ (-(1 / 2 : ℝ)) * (a u) ^ (-(1 : ℝ) / 2) * Real.exp (φ u / T) := fun u ↦ by
      dsimp only [g]; rw [hK1 u, hK2 u, hK0]
      have hpref : (Real.pi * T) ^ (-(1 : ℝ) / 2) * (Real.pi * T) ^ (-(1 : ℝ) / 2) /
          (2 * Real.pi * T) ^ (-(1 : ℝ) / 2) =
          Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
        have hpi_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        have h2_ne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have hT_ne : T ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
          Real.mul_rpow Real.pi_pos.le hT_pos.le,
          Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hT_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg Real.pi_pos.le, Real.rpow_neg hT_pos.le]
        field_simp [hpi_ne, h2_ne, hT_ne]
      have hexp : Real.exp (-(u ^ 2 / T)) * Real.exp (-((1 - u) ^ 2 / (a u * T))) /
          Real.exp (-(1 / (2 * T))) = Real.exp (φ u / T) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1
        dsimp only [φ, a]; field_simp [hT_pos.ne']; ring
      rw [show (Real.pi * T) ^ (-(1 : ℝ) / 2) * Real.exp (-(u ^ 2 / T)) *
            ((Real.pi * T) ^ (-(1 : ℝ) / 2) * (a u) ^ (-(1 : ℝ) / 2) *
              Real.exp (-((1 - u) ^ 2 / (a u * T)))) /
            ((2 * Real.pi * T) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (2 * T)))) =
          ((Real.pi * T) ^ (-(1 : ℝ) / 2) * (Real.pi * T) ^ (-(1 : ℝ) / 2) /
            (2 * Real.pi * T) ^ (-(1 : ℝ) / 2)) * (a u) ^ (-(1 : ℝ) / 2) *
            (Real.exp (-(u ^ 2 / T)) * Real.exp (-((1 - u) ^ 2 / (a u * T))) /
              Real.exp (-(1 / (2 * T)))) by ring, hpref, hexp]
    have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
      have ha_pos : 0 < a u := by linarith [ha_ge u]
      rw [hg_eq u]; positivity
    have hg_int : Integrable g := by
      have h1 : Integrable (fun u ↦ stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A 0 x (e1 u)) :=
        (he1_mp.integrable_comp_emb e1.measurableEmbedding).mpr
          (integrable_stepKernel hT2 H₀_fun st.v st.A (macroAFun_posDef 0 x))
      have hK2_cont : Continuous (fun u ↦
          stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A (0 + (1 / 2 : ℝ) * T) (e1 u) y /
          stepKernel T H₀_fun st.v st.A 0 x y) := by
        simp_rw [hK2]
        have hden : Continuous (fun u ↦ a u * T) := ha_cont.mul continuous_const
        refine Continuous.div_const (Continuous.mul (continuous_const.mul
          (ha_cont.rpow_const fun u ↦ Or.inl (ha_ne u))) (Real.continuous_exp.comp ?_)) _
        exact ((((continuous_const (y := (1 : ℝ))).sub continuous_id).pow 2).div hden
          fun u ↦ (mul_pos (by linarith [ha_ge u]) hT_pos).ne').neg
      have hK2_bdd : ∀ u, ‖stepKernel ((1 / 2 : ℝ) * T) H₀_fun st.v st.A
            (0 + (1 / 2 : ℝ) * T) (e1 u) y /
            stepKernel T H₀_fun st.v st.A 0 x y‖ ≤
          (Real.pi * T) ^ (-(1 : ℝ) / 2) / stepKernel T H₀_fun st.v st.A 0 x y := fun u ↦ by
        have hposK : 0 < stepKernel T H₀_fun st.v st.A 0 x y := by rw [hK0]; positivity
        rw [Real.norm_of_nonneg (div_nonneg (stepKernel_nonneg hT2 H₀_fun st.v st.A
          (macroAFun_posDef (0 + 1 / 2 * T) (e1 u)).posSemidef) hposK.le), hK2 u]
        refine div_le_div_of_nonneg_right ?_ hposK.le
        have h1' : (a u) ^ (-(1 : ℝ) / 2) ≤ 1 := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
            Real.rpow_neg (by linarith [ha_ge u])]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (ha_ge u) (by norm_num))
        have h2' : Real.exp (-((1 - u) ^ 2 / (a u * T))) ≤ 1 := Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [ha_ge u]) hT_pos.le)))
        calc (Real.pi * T) ^ (-(1 : ℝ) / 2) * (a u) ^ (-(1 : ℝ) / 2) *
              Real.exp (-((1 - u) ^ 2 / (a u * T)))
            ≤ (Real.pi * T) ^ (-(1 : ℝ) / 2) * 1 * 1 := by gcongr
          _ = _ := by ring
      refine (h1.bdd_mul hK2_cont.aestronglyMeasurable (ae_of_all _ hK2_bdd)).congr
        (.of_forall fun u ↦ ?_)
      dsimp only [g]; ring
    have hpt_lb : ∀ u ∈ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2),
        Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          T ^ (-(1 / 2 : ℝ)) ≤ g u := fun u hu ↦ by
      rw [hg_eq u]
      have hdist : dist u (1 / 2) < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have hφ_u : 0 ≤ φ u := by
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ_φ hdist)).1]
      have hexp_ge : 1 ≤ Real.exp (φ u / T) := Real.one_le_exp (div_nonneg hφ_u hT_pos.le)
      have ha_inv : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (a u) ^ (-(1 : ℝ) / 2) := by
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith [ha_ge u])]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [ha_ge u]) _)
          (Real.rpow_le_rpow (by linarith [ha_ge u]) (ha_le u) (by norm_num))
      have ha_pos : 0 < a u := by linarith [ha_ge u]
      calc Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            T ^ (-(1 / 2 : ℝ))
          = Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ (-(1 : ℝ) / 2) * 1 := by ring
        _ ≤ _ := by gcongr
    have hconst_int := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hg_int.integrableOn measurableSet_Icc hpt_lb
    have hvol : ∫ _ in Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2),
        (Real.pi ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          T ^ (-(1 / 2 : ℝ))) = C_lb * T ^ (-(1 / 2 : ℝ)) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      dsimp only [C_lb]; ring_nf
    rw [← integral_div, ← he1_mp.integral_comp']
    exact (hvol ▸ hconst_int).trans (setIntegral_le_integral hg_int (ae_of_all _ hg_nn))
  have htend : Tendsto (fun T : ℝ ↦ C_lb * T ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
    have h0 : Tendsto (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp [Real.zero_rpow]),
          by filter_upwards [self_mem_nhdsWithin] with T hT; exact Real.rpow_pos_of_pos hT _⟩
    have hinv : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp h0).congr' (by
        filter_upwards [self_mem_nhdsWithin] with T hT
        simp [Real.rpow_neg (le_of_lt hT)])
    exact hinv.const_mul_atTop hC_pos
  exact tendsto_atTop_mono' _ h_lb htend

end SemigroupAndMacroscopicCounterexample

end Papers.arxiv_2609_19679
end

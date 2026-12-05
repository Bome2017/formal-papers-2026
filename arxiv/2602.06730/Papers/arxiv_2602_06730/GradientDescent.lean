module

public import Papers.arxiv_2602_06730.SurrogateRegularity

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Strong

/-!
# Distributionally Robust Repeated Gradient Descent (`arXiv:2602.06730v2`)

Population projected-gradient operators, fixed-point characterization of distributionally robust
performative stability, step-size and contraction-rate algebra, quasi-contraction under inexact
inner maximization, Banach equilibrium existence and uniqueness, and linear convergence guarantees
for distributionally robust repeated gradient descent in Siyi Wang, Zifan Wang, and Karl H.
Johansson, *Wasserstein Robust Performative Prediction via Lagrangian Relaxation*
(`arXiv:2602.06730v2`).

## Main declarations

- **Gradient estimates, exact and inexact population DR-RGD operators, and selectors**:
  `Papers.arxiv_2602_06730.rgdGradEst`, `Papers.arxiv_2602_06730.rgdGradEst_def`,
  `Papers.arxiv_2602_06730.rgdGradEst_apply`,
  `Papers.arxiv_2602_06730.rgdGradEst_eq_gradient_robustSurrogate`,
  `Papers.arxiv_2602_06730.inexactRgdOp`, `Papers.arxiv_2602_06730.inexactRgdOp_def`,
  `Papers.arxiv_2602_06730.inexactRgdOp_apply`, `Papers.arxiv_2602_06730.inexactRgdOp_mem`,
  `Papers.arxiv_2602_06730.inexactRgdOp_iterate_mem`,
  `Papers.arxiv_2602_06730.exactRgdOp`, `Papers.arxiv_2602_06730.exactRgdOp_def`,
  `Papers.arxiv_2602_06730.exactRgdOp_apply`, `Papers.arxiv_2602_06730.exactRgdOp_mem`,
  `Papers.arxiv_2602_06730.exactRgdOp_iterate_mem`,
  `Papers.arxiv_2602_06730.inexactRgdOp_advPerturbation_eq_exactRgdOp`,
  `Papers.arxiv_2602_06730.exactRgdOp_eq_self_iff_isRobustPerformativeStable`,
  `Papers.arxiv_2602_06730.isApproxAdvSelector_of_continuousOn`,
  `Papers.arxiv_2602_06730.isApproxAdvSelector_advPerturbation`,
  `Papers.arxiv_2602_06730.integrable_rgdGradEst_of_isApproxAdvSelector`.
- **Step-size and contraction-rate algebra**:
  `Papers.arxiv_2602_06730.rgdRate_nonneg`, `Papers.arxiv_2602_06730.rgdRate_sq_nonneg`,
  `Papers.arxiv_2602_06730.rgdRate_sq`, `Papers.arxiv_2602_06730.rgdRate_pos_of_lt`,
  `Papers.arxiv_2602_06730.rgdRate_lt_one_iff`,
  `Papers.arxiv_2602_06730.rgdRate_lt_one_of_stepsize`.
- **Curvature-smoothness dominance and DR-RGD contraction and convergence**:
  `Papers.arxiv_2602_06730.le_of_strongConvexOn_of_isLossSmoothOn`,
  `Papers.arxiv_2602_06730.norm_inexactRgdOp_sub_exactRgdOp_le`,
  `Papers.arxiv_2602_06730.norm_exactRgdOp_sub_le`,
  `Papers.arxiv_2602_06730.norm_inexactRgdOp_sub_stable_le`,
  `Papers.arxiv_2602_06730.existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one`,
  `Papers.arxiv_2602_06730.norm_inexactRgdOp_iterate_sub_stable_le`,
  `Papers.arxiv_2602_06730.norm_inexactRgdOp_iterate_sub_stable_le_of_stepsize`,
  `Papers.arxiv_2602_06730.norm_exactRgdOp_iterate_sub_stable_le`,
  `Papers.arxiv_2602_06730.tendsto_exactRgdOp_iterate_stable`,
  `Papers.arxiv_2602_06730.exists_rgd_linear_convergence_witness`.

## Source correspondence

Anchored to `{3algorithm,6appendix}.tex`:

- `3algorithm.tex` (`\label{sec:alg}`, lines 194–228) and
  `6appendix.tex` (`\label{eq:gradient estimate exact}`,
  lines 267–280): `rgdGradEst`, `rgdGradEst_eq_gradient_robustSurrogate`, `inexactRgdOp`,
  `exactRgdOp`, `inexactRgdOp_advPerturbation_eq_exactRgdOp`,
  `exactRgdOp_eq_self_iff_isRobustPerformativeStable`, `isApproxAdvSelector_of_continuousOn`,
  `isApproxAdvSelector_advPerturbation`, `integrable_rgdGradEst_of_isApproxAdvSelector`.
- `3algorithm.tex` (`\label{theo:gradient descent}`, lines 229–240) and `6appendix.tex`
  (`\label{eq:G_gd diff}`, lines 267–352):
  `rgdRate_sq_nonneg`, `rgdRate_sq`, `rgdRate_lt_one_iff`, `rgdRate_lt_one_of_stepsize`,
  `le_of_strongConvexOn_of_isLossSmoothOn`, `norm_exactRgdOp_sub_le`,
  `norm_inexactRgdOp_sub_exactRgdOp_le`, `norm_inexactRgdOp_sub_stable_le`,
  `existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one`,
  `norm_inexactRgdOp_iterate_sub_stable_le`, `norm_inexactRgdOp_iterate_sub_stable_le_of_stepsize`,
  `norm_exactRgdOp_iterate_sub_stable_le`, `tendsto_exactRgdOp_iterate_stable`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open Performative (IsEpsilonSensitive IsFirstOrderOptimalOn isEpsilonSensitive_dirac_iff
  isFirstOrderOptimalOn_iff isFirstOrderOptimalOn_of_isMinOn isMinOn_of_isFirstOrderOptimalOn
  norm_integral_grad_sub_le_of_isEpsilonSensitive)
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Exact and inexact population DR-RGD operators -/

section Operators

/-- Single-sample robust gradient estimate
$g(\theta, \xi, z) = \nabla_\theta l(\theta, z) - c(\xi, z)\,\nabla_\theta \lambda(\theta)$
evaluated at decision parameter `θ`, nominal sample `ξ`, and inner perturbation `z`. -/
noncomputable def rgdGradEst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ z : F) : E :=
  gradient (fun x ↦ l x z) θ - c ξ z • gradient lam θ

/-- Definitional unfolding of `rgdGradEst`. -/
theorem rgdGradEst_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ z : F) :
    rgdGradEst l lam c θ ξ z = gradient (fun x ↦ l x z) θ - c ξ z • gradient lam θ := by rfl

@[simp, grind =]
theorem rgdGradEst_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ z : F) :
    rgdGradEst l lam c θ ξ z = gradient (fun x ↦ l x z) θ - c ξ z • gradient lam θ := by rfl

/-- Under `IsLossSmoothOn` and `IsPenaltyRegularOn`, `rgdGradEst l lam sqDistCost θ ξ z` coincides
with the partial gradient of `robustSurrogate` in the decision parameter at `θ`. -/
theorem rgdGradEst_eq_gradient_robustSurrogate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (θ : E) (ξ z : F) :
    rgdGradEst l lam sqDistCost θ ξ z =
      gradient (fun x ↦ robustSurrogate l lam sqDistCost x ξ z) θ := by
  rw [rgdGradEst_apply, gradient_robustSurrogate_theta hl hlam θ ξ z]

/-- Inexact population distributionally robust repeated gradient descent operator
$G_{\mathrm{gd}}^\epsilon(\theta) = \mathrm{Proj}_\Theta\bigl(\theta - \eta \int
g(\theta, \xi, z(\theta, \xi)) \, \mathrm{d}(\hat{P}(\theta))(\xi)\bigr)$ with step size `η` and
inner perturbation selector `z : E → F → F`. -/
noncomputable def inexactRgdOp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (z : E → F → F) (θ : E) : E :=
  projOn Θ (θ - η • ∫ ξ, rgdGradEst l lam c θ ξ (z θ ξ) ∂(P_hat θ))

/-- Definitional unfolding of `inexactRgdOp`. -/
theorem inexactRgdOp_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (z : E → F → F) (θ : E) :
    inexactRgdOp Θ l lam c P_hat η z θ =
      projOn Θ (θ - η • ∫ ξ, rgdGradEst l lam c θ ξ (z θ ξ) ∂(P_hat θ)) := by rfl

@[simp, grind =]
theorem inexactRgdOp_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (z : E → F → F) (θ : E) :
    inexactRgdOp Θ l lam c P_hat η z θ =
      projOn Θ (θ - η • ∫ ξ, rgdGradEst l lam c θ ξ (z θ ξ) ∂(P_hat θ)) := by rfl

/-- Every output of `inexactRgdOp` belongs to `Θ` when `Θ` is nonempty, closed, and convex. -/
theorem inexactRgdOp_mem {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (z : E → F → F) (θ : E) :
    inexactRgdOp Θ l lam c P_hat η z θ ∈ Θ :=
  projOn_mem hΘne hΘcl hΘconv _

/-- All iterates of `inexactRgdOp` starting from `θ₀ ∈ Θ` remain in `Θ` when `Θ` is closed and
convex. -/
theorem inexactRgdOp_iterate_mem {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    {Θ : Set E} (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (z : E → F → F) {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    (inexactRgdOp Θ l lam c P_hat η z)^[t] θ₀ ∈ Θ := by
  induction t with
  | zero => exact hθ₀
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact inexactRgdOp_mem ⟨θ₀, hθ₀⟩ hΘcl hΘconv l lam c P_hat η z _

/-- Exact population distributionally robust repeated gradient descent operator
$G_{\mathrm{gd}}(\theta) = \mathrm{Proj}_\Theta\bigl(\theta - \eta \int
\nabla_\theta f(\theta, \xi) \, \mathrm{d}(\hat{P}(\theta))(\xi)\bigr)$. -/
noncomputable def exactRgdOp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (η : ℝ) (θ : E) : E :=
  projOn Θ (θ - η • ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam c Ξ x ξ) θ ∂(P_hat θ))

/-- Definitional unfolding of `exactRgdOp`. -/
theorem exactRgdOp_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (η : ℝ) (θ : E) :
    exactRgdOp Θ Ξ l lam c P_hat η θ =
      projOn Θ (θ - η • ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam c Ξ x ξ) θ ∂(P_hat θ)) := by
  rfl

@[simp, grind =]
theorem exactRgdOp_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (η : ℝ) (θ : E) :
    exactRgdOp Θ Ξ l lam c P_hat η θ =
      projOn Θ (θ - η • ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam c Ξ x ξ) θ ∂(P_hat θ)) := by
  rfl

/-- Every output of `exactRgdOp` belongs to `Θ` when `Θ` is nonempty, closed, and convex. -/
theorem exactRgdOp_mem {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) (θ : E) :
    exactRgdOp Θ Ξ l lam c P_hat η θ ∈ Θ :=
  projOn_mem hΘne hΘcl hΘconv _

/-- All iterates of `exactRgdOp` starting from `θ₀ ∈ Θ` remain in `Θ` when `Θ` is closed and
convex. -/
theorem exactRgdOp_iterate_mem {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace F]
    {Θ : Set E} (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (η : ℝ) {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    (exactRgdOp Θ Ξ l lam c P_hat η)^[t] θ₀ ∈ Θ := by
  induction t with
  | zero => exact hθ₀
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact exactRgdOp_mem ⟨θ₀, hθ₀⟩ hΘcl hΘconv Ξ l lam c P_hat η _

private lemma continuousOn_robustSurrogate_zeta_of_isLossSmoothOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (lam : E → ℝ) (θ : E) (ξ : F) :
    ContinuousOn (robustSurrogate l lam sqDistCost θ ξ) Ξ := by
  have hl_c : Continuous (fun ζ : F ↦ l θ ζ) :=
    hl.continuous.comp (continuous_const.prodMk continuous_id)
  have hc_c : Continuous (fun ζ : F ↦ sqDistCost ξ ζ) :=
    continuous_sqDistCost.comp (continuous_const.prodMk continuous_id)
  have hfun : robustSurrogate l lam sqDistCost θ ξ =
      (fun ζ ↦ l θ ζ) - (fun _ ↦ lam θ) * fun ζ ↦ sqDistCost ξ ζ :=
    funext fun ζ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
  rw [hfun]
  exact (hl_c.sub (continuous_const.mul hc_c)).continuousOn

/-- When the inner perturbation selector is the exact maximizer `advPerturbation l lam sqDistCost Ξ`
and `P_hat θ ∈ supportedProbMeasures Ξ`, `inexactRgdOp` coincides with `exactRgdOp` at `θ ∈ Θ`. -/
theorem inexactRgdOp_advPerturbation_eq_exactRgdOp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (η : ℝ) {θ : E} (hθ : θ ∈ Θ) (hP : P_hat θ ∈ supportedProbMeasures Ξ) :
    inexactRgdOp Θ l lam sqDistCost P_hat η (advPerturbation l lam sqDistCost Ξ) θ =
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ := by
  rw [inexactRgdOp_apply, exactRgdOp_apply]
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hP
  have hae : (fun ξ ↦ rgdGradEst l lam sqDistCost θ ξ (advPerturbation l lam sqDistCost Ξ θ ξ))
      =ᵐ[P_hat θ] fun ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ := by
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hP] with ξ hξ
    exact (rgdGradEst_eq_gradient_robustSurrogate hl hlam θ ξ _).trans
      (gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ).symm
  rw [MeasureTheory.integral_congr_ae hae]

private lemma exactRgdOp_eq_self_of_isRobustPerformativeStable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {η : ℝ} (hη : 0 < η) {θ_s : E}
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s) :
    exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s = θ_s := by
  obtain ⟨hθ_s, hmin⟩ := isRobustPerformativeStable_iff.mp hstab
  have hfderiv : HasFDerivAt (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ_s x)
      (innerSL ℝ
        (∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ_s ∂(P_hat θ_s)))
      θ_s :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam (hP θ_s hθ_s) hθ_s)
  have hfo := isFirstOrderOptimalOn_of_isMinOn
    (g := fun θ ↦ ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ_s))
    hΘconv hθ_s hmin hfderiv
  rw [exactRgdOp_apply, projOn_sub_smul_eq_self_iff ⟨θ_s, hθ_s⟩ hΘcl hΘconv hη hθ_s]
  exact (isFirstOrderOptimalOn_iff.mp hfo).2

/-- **Fixed-point characterization of distributionally robust performative stability**: for step
size `0 < η` and nonnegative surrogate convexity modulus `0 ≤ γ_l - H_lam * Metric.diam Ξ ^ 2`, a
point `θ_s : E` is fixed by `exactRgdOp` if and only if it is a distributionally robust
performative stable point on `Θ`. -/
theorem exactRgdOp_eq_self_iff_isRobustPerformativeStable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 ≤ γ_l - H_lam * Metric.diam Ξ ^ 2) {η : ℝ} (hη : 0 < η) {θ_s : E} :
    exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s = θ_s ↔
      IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s := by
  refine ⟨fun hfix ↦ ?_,
    exactRgdOp_eq_self_of_isRobustPerformativeStable hΘcl hΘconv hΞ hP hl hconc hlam hη⟩
  have hθ_s : θ_s ∈ Θ :=
    hfix ▸ exactRgdOp_mem hΘne hΘcl hΘconv Ξ l lam sqDistCost P_hat η θ_s
  rw [exactRgdOp_apply] at hfix
  have hvi := (projOn_sub_smul_eq_self_iff hΘne hΘcl hΘconv hη hθ_s _).mp hfix
  have hopt : IsFirstOrderOptimalOn Θ
      (fun θ ↦ ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ_s))
      θ_s :=
    isFirstOrderOptimalOn_iff.mpr ⟨hθ_s, hvi⟩
  have hfderiv : HasFDerivAt (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ_s x)
      (innerSL ℝ
        (∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ_s ∂(P_hat θ_s)))
      θ_s :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam (hP θ_s hθ_s) hθ_s)
  have hsc := strongConvexOn_decoupledRisk_snd hΘconv hΞ hl hlam hl_sc (hP θ_s hθ_s)
  exact isRobustPerformativeStable_iff.mpr
    ⟨hθ_s, isMinOn_of_isFirstOrderOptimalOn hγ hsc hfderiv hopt⟩

/-- Any selector `z : E → F → F` that is continuous on compact `Ξ` for each `θ ∈ Θ` and satisfies
`z θ ξ ∈ Ξ` and `‖z θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ‖ ≤ ε_tol` (`0 ≤ ε_tol`) on `Ξ`
automatically satisfies `IsApproxAdvSelector`. -/
theorem isApproxAdvSelector_of_continuousOn {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΞ : IsCompact Ξ) (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hε_tol : 0 ≤ ε_tol)
    (hz_cont : ∀ θ ∈ Θ, ContinuousOn (z θ) Ξ)
    (hz_approx : ∀ θ ∈ Θ, ∀ ξ ∈ Ξ,
      z θ ξ ∈ Ξ ∧ ‖z θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ‖ ≤ ε_tol) :
    IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z := by
  rw [isApproxAdvSelector_iff]
  refine ⟨hε_tol, fun θ hθ ↦ ⟨hz_approx θ hθ, ?_⟩⟩
  exact aestronglyMeasurable_of_continuousOn_of_mem_supportedProbMeasures hΞ
    (hz_cont θ hθ) (hP θ hθ)

/-- The exact adversarial perturbation `advPerturbation l lam sqDistCost Ξ` satisfies
`IsApproxAdvSelector` for every tolerance `0 ≤ ε_tol` (in particular for `ε_tol = 0`). -/
theorem isApproxAdvSelector_advPerturbation {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hε_tol : 0 ≤ ε_tol) :
    IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol (advPerturbation l lam sqDistCost Ξ) := by
  refine isApproxAdvSelector_of_continuousOn hΞ hP hε_tol (fun θ hθ ↦ ?_) (fun θ hθ ξ _ ↦ ?_)
  · have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures (hP θ hθ)
    obtain ⟨_, hlam_min0, hlam_minmax, _, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
    have hlam_max0 : 0 ≤ lam_max := hlam_min0.trans hlam_minmax
    have hμ : 0 < μ := hconc.pos
    set K : ℝ := phiLipZetaXi lam_max / μ
    have hK : 0 ≤ K := by dsimp only [K]; rw [phiLipZetaXi_apply]; positivity
    refine ((lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal K)).mpr
      (fun ξ hξ ξ' hξ' ↦ ?_)).continuousOn
    rw [Real.coe_toNNReal K hK]
    exact norm_advPerturbation_sub_xi_le hΞne hΞ hl hconc hlam hθ hξ hξ'
  · have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures (hP θ hθ)
    exact ⟨(advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta_of_isLossSmoothOn hl lam θ ξ)).1,
      by rw [sub_self, norm_zero]; exact hε_tol⟩

/-- Bochner integrability of the gradient estimate `ξ ↦ rgdGradEst l lam sqDistCost θ ξ (z θ ξ)`
for any approximate adversarial selector `z` under `IsLossSmoothOn` and compact `Ξ`. -/
theorem integrable_rgdGradEst_of_isApproxAdvSelector {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΞ : IsCompact Ξ) {θ : E} (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ rgdGradEst l lam sqDistCost θ ξ (z θ ξ)) (P_hat θ) := by
  obtain ⟨hz_mem, hz_meas⟩ := (isApproxAdvSelector_iff.mp hz).2 θ hθ
  have hcont : Continuous (fun q : F × F ↦ rgdGradEst l lam sqDistCost θ q.1 q.2) := by
    have hfun : (fun q : F × F ↦ rgdGradEst l lam sqDistCost θ q.1 q.2) =
        fun q : F × F ↦ gradient (fun x ↦ l x q.2) θ - sqDistCost q.1 q.2 • gradient lam θ :=
      funext fun q ↦ rgdGradEst_apply l lam sqDistCost θ q.1 q.2
    rw [hfun]
    have hl_c : Continuous (fun q : F × F ↦ gradient (fun x ↦ l x q.2) θ) :=
      hl.continuous_gradient_fst.comp (continuous_const.prodMk continuous_snd)
    exact hl_c.sub (continuous_sqDistCost.smul continuous_const)
  exact integrable_comp_selector_of_continuous hΞ hP hcont (fun ξ hξ ↦ (hz_mem ξ hξ).1) hz_meas

end Operators

/-! ### Step-size and contraction-rate algebra -/

section RateAlgebra

/-- The repeated gradient descent rate `rgdRate η β ε L_θξ_f γ` is always nonnegative. -/
theorem rgdRate_nonneg (η β ε L_θξ_f γ : ℝ) : 0 ≤ rgdRate η β ε L_θξ_f γ := by
  rw [rgdRate_apply]; exact Real.sqrt_nonneg _

/-- Whenever `0 ≤ η` and `γ - ε * L_θξ_f ≤ β`, the radicand
`η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1` of `rgdRate` is at least `(η * β - 1) ^ 2`, hence
nonnegative. -/
theorem rgdRate_sq_nonneg {η β ε L_θξ_f γ : ℝ} (hη : 0 ≤ η) (hγβ : γ - ε * L_θξ_f ≤ β) :
    0 ≤ η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 := by
  have hid : η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 =
      (η * β - 1) ^ 2 + 2 * η * (β - (γ - ε * L_θξ_f)) := by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hη) (sub_nonneg.mpr hγβ))

/-- Exact square of `rgdRate η β ε L_θξ_f γ` when `0 ≤ η` and `γ - ε * L_θξ_f ≤ β`. -/
theorem rgdRate_sq {η β ε L_θξ_f γ : ℝ} (hη : 0 ≤ η) (hγβ : γ - ε * L_θξ_f ≤ β) :
    (rgdRate η β ε L_θξ_f γ) ^ 2 = η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 := by
  rw [rgdRate_apply]; exact Real.sq_sqrt (rgdRate_sq_nonneg hη hγβ)

/-- Strict positivity of `rgdRate η β ε L_θξ_f γ` whenever `0 < η` and `γ - ε * L_θξ_f < β`. -/
theorem rgdRate_pos_of_lt {η β ε L_θξ_f γ : ℝ} (hη : 0 < η) (hγβ : γ - ε * L_θξ_f < β) :
    0 < rgdRate η β ε L_θξ_f γ := by
  rw [rgdRate_apply]
  refine Real.sqrt_pos.mpr ?_
  have hid : η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 =
      (η * β - 1) ^ 2 + 2 * η * (β - (γ - ε * L_θξ_f)) := by ring
  rw [hid]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos zero_lt_two hη) (sub_pos.mpr hγβ))

/-- **Contraction step-size characterization**: for `0 ≤ η`, `0 < β`, and `γ - ε * L_θξ_f ≤ β`,
`rgdRate η β ε L_θξ_f γ < 1` holds if and only if `0 < η` and `η < 2 * (γ - ε * L_θξ_f) / β ^ 2`.
-/
theorem rgdRate_lt_one_iff {η β ε L_θξ_f γ : ℝ}
    (hη : 0 ≤ η) (hβ : 0 < β) (hγβ : γ - ε * L_θξ_f ≤ β) :
    rgdRate η β ε L_θξ_f γ < 1 ↔ 0 < η ∧ η < 2 * (γ - ε * L_θξ_f) / β ^ 2 := by
  rw [rgdRate_apply, Real.sqrt_lt (rgdRate_sq_nonneg hη hγβ) zero_le_one, one_pow]
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  constructor
  · intro hlt
    rcases hη.eq_or_lt with rfl | hη_pos
    · norm_num at hlt
    · refine ⟨hη_pos, (lt_div_iff₀ hβ2).mpr ?_⟩
      exact lt_of_mul_lt_mul_left (a := η) (by linarith) hη_pos.le
  · rintro ⟨hη_pos, hη_up⟩
    have hmul : η * β ^ 2 < 2 * (γ - ε * L_θξ_f) := (lt_div_iff₀ hβ2).mp hη_up
    nlinarith [mul_lt_mul_of_pos_left hmul hη_pos]

/-- **Direct contraction bound from the step-size condition**: whenever `0 < β`, `0 < η`, and
`η < 2 * (γ - ε * L_θξ_f) / β ^ 2`, we have `rgdRate η β ε L_θξ_f γ < 1` without requiring
`γ - ε * L_θξ_f ≤ β`. -/
theorem rgdRate_lt_one_of_stepsize {η β ε L_θξ_f γ : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hη_lt : η < 2 * (γ - ε * L_θξ_f) / β ^ 2) :
    rgdRate η β ε L_θξ_f γ < 1 := by
  rw [rgdRate_apply, Real.sqrt_lt' zero_lt_one, one_pow]
  have hmul : η * β ^ 2 < 2 * (γ - ε * L_θξ_f) := (lt_div_iff₀ (sq_pos_of_pos hβ)).mp hη_lt
  nlinarith [mul_lt_mul_of_pos_left hmul hη]

end RateAlgebra

/-! ### Curvature-smoothness dominance on distinct parameter pairs -/

section CurvatureDominance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On any convex set `Θ` containing two distinct points `θ ≠ θ'`, `γ_l`-strong convexity of
`x ↦ l x ζ` together with `IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l` at `ζ ∈ Ξ` implies `γ_l ≤ L_θθ`. -/
theorem le_of_strongConvexOn_of_isLossSmoothOn
    {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ γ_l : ℝ} {l : E → F → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) {ζ : F} (hζ : ζ ∈ Ξ)
    (hl_sc : StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hne : θ ≠ θ') :
    γ_l ≤ L_θθ := by
  have hfd_θ : HasFDerivAt (fun x ↦ l x ζ) (innerSL ℝ (gradient (fun x ↦ l x ζ) θ)) θ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hl.hasGradientAt_fst θ ζ)
  have hfd_θ' : HasFDerivAt (fun x ↦ l x ζ) (innerSL ℝ (gradient (fun x ↦ l x ζ) θ')) θ' :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hl.hasGradientAt_fst θ' ζ)
  have h1 := hl_sc.add_add_le_of_hasFDerivWithinAt hθ hθ' hfd_θ.hasFDerivWithinAt
  have h2 := hl_sc.add_add_le_of_hasFDerivWithinAt hθ' hθ hfd_θ'.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev θ' θ] at h1
  have hneg : ⟪gradient (fun x ↦ l x ζ) θ, θ' - θ⟫_ℝ =
      -⟪gradient (fun x ↦ l x ζ) θ, θ - θ'⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hmono : γ_l * ‖θ - θ'‖ ^ 2 ≤
      ⟪gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ', θ - θ'⟫_ℝ := by
    rw [inner_sub_left]; linarith
  have hlip := (isLossSmoothOn_iff.mp hl).2.2.2.2.1 θ hθ θ' hθ' ζ hζ
  have hupper : ⟪gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ', θ - θ'⟫_ℝ ≤
      L_θθ * ‖θ - θ'‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (by ring))
  exact le_of_mul_le_mul_right (hmono.trans hupper) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))

end CurvatureDominance

/-! ### Quasi-contraction, equilibrium uniqueness, and linear convergence of DR-RGD -/

section ConstantBounds

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]

private lemma nonneg_rgd_constants {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) ∧
      0 ≤ surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ ∧
      0 ≤ surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ ∧
      0 ≤ rgdSmoothness
        (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ)
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) := by
  obtain ⟨_, hL_θθ0, hL_θζ0, hL_ζθ0, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, hlam_min0, hlam_minmax, hL_lam0, hH_lam0, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hμ : 0 < μ := hconc.pos
  have hε0 : 0 ≤ ε := hsens.nonneg
  have hdiam0 : 0 ≤ Metric.diam Ξ := Metric.diam_nonneg
  have hlam_max0 : 0 ≤ lam_max := hlam_min0.trans hlam_minmax
  have hφ : 0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) := by
    rw [phiLipThetaZeta_apply]; positivity
  have hθθ : 0 ≤ surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ := by
    rw [surrogateLipThetaTheta_apply]; positivity
  have hθξ : 0 ≤ surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ := by
    rw [surrogateLipThetaXi_apply]; positivity
  refine ⟨hφ, hθθ, hθξ, ?_⟩
  rw [rgdSmoothness_apply]; positivity

private lemma gamma_sub_le_rgdSmoothness_of_ne {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞne : Ξ.Nonempty) (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hne : θ ≠ θ') :
    (γ_l - H_lam * Metric.diam Ξ ^ 2) -
        ε * surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ ≤
      rgdSmoothness
        (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ)
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) := by
  obtain ⟨ζ₀, hζ₀⟩ := hΞne
  have hγL : γ_l ≤ L_θθ :=
    le_of_strongConvexOn_of_isLossSmoothOn hl hζ₀ (hl_sc ζ₀ hζ₀) hθ hθ' hne
  obtain ⟨_, _, hL_θζ0, hL_ζθ0, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, hH_lam0, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hμ : 0 < μ := hconc.pos
  have hε0 : 0 ≤ ε := hsens.nonneg
  have hdiam0 : 0 ≤ Metric.diam Ξ := Metric.diam_nonneg
  have hθξ0 := (nonneg_rgd_constants hsens hl hconc hlam).2.2.1
  have hfrac0 : 0 ≤ (L_θζ + 2 * Metric.diam Ξ * L_lam) *
      (L_ζθ + 2 * Metric.diam Ξ * L_lam) / μ := by positivity
  have hH_nn : 0 ≤ H_lam * Metric.diam Ξ ^ 2 := by positivity
  have hεθξ_nn : 0 ≤ ε * surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ :=
    mul_nonneg hε0 hθξ0
  rw [rgdSmoothness_apply, surrogateLipThetaTheta_apply]; linarith

end ConstantBounds

section InnerError

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

private lemma norm_expected_rgdGradEst_sub_exact_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΞ : IsCompact Ξ)
    {θ : E} (hPθ : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    ‖(∫ ξ, rgdGradEst l lam sqDistCost θ ξ (z θ ξ) ∂(P_hat θ)) -
      ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ)‖ ≤
      phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol := by
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hPθ
  have hprob : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hPθ
  have hz_mem := ((isApproxAdvSelector_iff.mp hz).2 θ hθ).1
  have hint_z := integrable_rgdGradEst_of_isApproxAdvSelector hΞ hPθ hl hz hθ
  have hint_ex := integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ hPθ
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hφ_nn : 0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) := by
    rw [phiLipThetaZeta_apply]; have := Metric.diam_nonneg (s := Ξ); positivity
  have hae : ∀ᵐ ξ ∂(P_hat θ),
      ‖rgdGradEst l lam sqDistCost θ ξ (z θ ξ) -
        gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ‖ ≤
        phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol := by
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hPθ] with ξ hξ
    obtain ⟨hzξ, hz_dist⟩ := hz_mem ξ hξ
    have huξ := (advPerturbation_mem_and_isMaxOn hΞne hΞ
      (continuousOn_robustSurrogate_zeta_of_isLossSmoothOn hl lam θ ξ)).1
    rw [rgdGradEst_eq_gradient_robustSurrogate hl hlam,
      gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ hξ]
    exact (norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hθ hξ hzξ huξ).trans
      (mul_le_mul_of_nonneg_left hz_dist hφ_nn)
  rw [← integral_sub hint_z hint_ex]
  calc
    ‖∫ ξ, (rgdGradEst l lam sqDistCost θ ξ (z θ ξ) -
        gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ) ∂(P_hat θ)‖
        ≤ ∫ ξ, ‖rgdGradEst l lam sqDistCost θ ξ (z θ ξ) -
            gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ‖ ∂(P_hat θ) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol ∂(P_hat θ) :=
      integral_mono_ae (hint_z.sub hint_ex).norm (integrable_const _) hae
    _ = phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol := by
      rw [integral_const, probReal_univ, one_smul]

/-- **One-step approximation error between inexact and exact population DR-RGD**: for `0 ≤ η` and
any `ε_tol`-approximate adversarial selector `z`,
`‖inexactRgdOp ... z θ - exactRgdOp ... θ‖ ≤ rgdErrorBound η (phiLipThetaZeta ...) ε_tol`. -/
theorem norm_inexactRgdOp_sub_exactRgdOp_le {Θ : Set E} {Ξ : Set F}
    {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    {θ : E} (hPθ : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {η : ℝ} (hη : 0 ≤ η)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    ‖inexactRgdOp Θ l lam sqDistCost P_hat η z θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ‖ ≤
      rgdErrorBound η (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol := by
  rw [inexactRgdOp_apply, exactRgdOp_apply]
  have hproj := norm_projOn_sub_projOn_le ⟨θ, hθ⟩ hΘcl hΘconv
    (θ - η • ∫ ξ, rgdGradEst l lam sqDistCost θ ξ (z θ ξ) ∂(P_hat θ))
    (θ - η • ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ))
  have hsub : (θ - η • ∫ ξ, rgdGradEst l lam sqDistCost θ ξ (z θ ξ) ∂(P_hat θ)) -
      (θ - η • ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ)) =
      -η • ((∫ ξ, rgdGradEst l lam sqDistCost θ ξ (z θ ξ) ∂(P_hat θ)) -
        ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ)) := by
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη] at hproj
  have herr := norm_expected_rgdGradEst_sub_exact_le hΞ hPθ hl hconc hlam hz hθ
  rw [rgdErrorBound_apply, mul_assoc]
  exact hproj.trans (mul_le_mul_of_nonneg_left herr hη)

end InnerError

section Convergence

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

private lemma norm_expected_worstCaseGrad_shift_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    ‖(∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ' ∂(P_hat θ)) -
      ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ' ∂(P_hat θ')‖ ≤
      ε * surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖θ - θ'‖ := by
  have hPθ := hP θ hθ
  have hPθ' := hP θ' hθ'
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hPθ
  have hΞne : Ξ.Nonempty := ⟨ξ₀, hξ₀⟩
  have hΞconv : Convex ℝ Ξ := (strongConcaveOn_iff_convex.mp (hconc.strongConcaveOn hθ hξ₀)).1
  have hθξ_nn := (nonneg_rgd_constants hsens hl hconc hlam).2.2.1
  let g_ext : E → F → E := fun w ξ ↦
    gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x (projOn Ξ ξ)) w
  have hg_lip : ∀ ξ₁ ξ₂ : F,
      ‖g_ext θ' ξ₁ - g_ext θ' ξ₂‖ ≤
        surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * dist ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    have hp₁ := projOn_mem hΞne hΞ.isClosed hΞconv ξ₁
    have hp₂ := projOn_mem hΞne hΞ.isClosed hΞconv ξ₂
    exact (norm_gradient_worstCaseSurrogate_sub_xi_le hΞne hΞ hl hconc hlam
      hθ' hp₁ hp₂).trans ((mul_le_mul_of_nonneg_left
      (norm_projOn_sub_projOn_le hΞne hΞ.isClosed hΞconv ξ₁ ξ₂) hθξ_nn).trans_eq
      (by rw [dist_eq_norm]))
  have hae_eq : ∀ {ν : Measure F}, ν ∈ supportedProbMeasures Ξ →
      g_ext θ' =ᵐ[ν] fun ξ ↦ gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ' := by
    intro ν hν
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hν] with ξ hξ
    dsimp only [g_ext]; rw [projOn_eq_self_of_mem hΞne hΞ.isClosed hΞconv hξ]
  have hint₁ : Integrable (g_ext θ') (P_hat θ) :=
    (integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ' hPθ).congr
      (hae_eq hPθ).symm
  have hint₂ : Integrable (g_ext θ') (P_hat θ') :=
    (integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ' hPθ').congr
      (hae_eq hPθ').symm
  have hshift := norm_integral_grad_sub_le_of_isEpsilonSensitive
    (y₁ := (⟨θ, hθ⟩ : Θ)) (y₂ := (⟨θ', hθ'⟩ : Θ))
    hsens hθξ_nn hg_lip measurable_edist hint₁ hint₂
  rw [integral_congr_ae (hae_eq hPθ), integral_congr_ae (hae_eq hPθ'),
    Subtype.dist_eq, dist_eq_norm] at hshift
  linarith

/-- **Exact Lipschitz contraction bound of `exactRgdOp`**: under distribution `ε`-sensitivity, loss
smoothness, strong surrogate concavity `IsSurrogateConcaveOn`, regular penalty, `γ_l`-strong
convexity of `l · ζ`, and nonnegative step size `0 ≤ η`, `exactRgdOp` is `κ_gd`-Lipschitz on
`Θ` (including the case `κ_gd = 0`). -/
theorem norm_exactRgdOp_sub_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 ≤ η)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ'‖ ≤
      rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
          (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2) * ‖θ - θ'‖ := by
  set γ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_θθ_f := surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ
  set L_θξ_f := surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ
  set β := rgdSmoothness L_θθ_f ε L_θξ_f
  set κ_gd := rgdRate η β ε L_θξ_f γ
  have hPθ := hP θ hθ
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hPθ
  have hprobθ : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hPθ
  set a_star : E := ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ ∂(P_hat θ)
  set b_star : E := ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ' ∂(P_hat θ')
  set c_star : E := ∫ ξ, gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ' ∂(P_hat θ)
  have hproj_le : ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ'‖ ≤ ‖(θ - θ') - η • (a_star - b_star)‖ := by
    rw [exactRgdOp_apply, exactRgdOp_apply]
    have hrew : (θ - η • a_star) - (θ' - η • b_star) =
        (θ - θ') - η • (a_star - b_star) := by rw [smul_sub]; abel
    exact (norm_projOn_sub_projOn_le ⟨θ, hθ⟩ hΘcl hΘconv _ _).trans_eq (congrArg norm hrew)
  have hproj_sq : ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ'‖ ^ 2 ≤
      ‖θ - θ'‖ ^ 2 - 2 * η * ⟪θ - θ', a_star - b_star⟫_ℝ + η ^ 2 * ‖a_star - b_star‖ ^ 2 := by
    have hrhs : ‖(θ - θ') - η • (a_star - b_star)‖ ^ 2 =
        ‖θ - θ'‖ ^ 2 - 2 * η * ⟪θ - θ', a_star - b_star⟫_ℝ + η ^ 2 * ‖a_star - b_star‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow]
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2).trans_eq hrhs
  have hc_shift : ‖c_star - b_star‖ ≤ ε * L_θξ_f * ‖θ - θ'‖ :=
    norm_expected_worstCaseGrad_shift_le hΞ hP hsens hl hconc hlam hθ hθ'
  have hsc_J := strongConvexOn_decoupledRisk_snd hΘconv hΞ hl hlam hl_sc hPθ
  have hfd_θ : HasFDerivAt (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ x)
      (innerSL ℝ a_star) θ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam hPθ hθ)
  have hfd_θ' : HasFDerivAt (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ x)
      (innerSL ℝ c_star) θ' :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam hPθ hθ')
  have hJ1 := hsc_J.add_add_le_of_hasFDerivWithinAt hθ hθ' hfd_θ.hasFDerivWithinAt
  have hJ2 := hsc_J.add_add_le_of_hasFDerivWithinAt hθ' hθ hfd_θ'.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at hJ1 hJ2
  rw [norm_sub_rev θ' θ] at hJ1
  have hmono_ac : γ * ‖θ - θ'‖ ^ 2 ≤ ⟪θ - θ', a_star - c_star⟫_ℝ := by
    have hneg : ⟪a_star, θ' - θ⟫_ℝ = -⟪a_star, θ - θ'⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [real_inner_comm, inner_sub_left]; linarith
  have hT2 : (γ - ε * L_θξ_f) * ‖θ - θ'‖ ^ 2 ≤ ⟪θ - θ', a_star - b_star⟫_ℝ := by
    have hdecomp : a_star - b_star = (a_star - c_star) + (c_star - b_star) := by abel
    rw [hdecomp, inner_add_right]
    have hcs_cb : -⟪θ - θ', c_star - b_star⟫_ℝ ≤ (ε * L_θξ_f) * ‖θ - θ'‖ ^ 2 := by
      have h1 : -⟪θ - θ', c_star - b_star⟫_ℝ ≤ ‖θ - θ'‖ * ‖c_star - b_star‖ := by
        rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      nlinarith [norm_nonneg (θ - θ')]
    linarith
  have hac_lip : ‖a_star - c_star‖ ≤ L_θθ_f * ‖θ - θ'‖ := by
    have hint_θ := integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ hPθ
    have hint_θ' := integrable_gradient_worstCaseSurrogate_xi hΞ hl hconc hlam hθ' hPθ
    dsimp only [a_star, c_star]; rw [← integral_sub hint_θ hint_θ']
    calc
      ‖∫ ξ, (gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ -
          gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ') ∂(P_hat θ)‖
          ≤ ∫ ξ, ‖gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ -
              gradient (fun x ↦ worstCaseSurrogate l lam sqDistCost Ξ x ξ) θ'‖ ∂(P_hat θ) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ, L_θθ_f * ‖θ - θ'‖ ∂(P_hat θ) :=
        integral_mono_ae (hint_θ.sub hint_θ').norm (integrable_const _)
          ((ae_mem_of_mem_supportedProbMeasures hPθ).mono fun ξ hξ ↦
            norm_gradient_worstCaseSurrogate_sub_theta_le hΘconv hΞne hΞ hl hconc hlam hθ hθ' hξ)
      _ = L_θθ_f * ‖θ - θ'‖ := by rw [integral_const, probReal_univ, one_smul]
  have hab_star : ‖a_star - b_star‖ ≤ β * ‖θ - θ'‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub a_star c_star b_star
    have hβ_def : L_θθ_f * ‖θ - θ'‖ + ε * L_θξ_f * ‖θ - θ'‖ = β * ‖θ - θ'‖ := by
      dsimp only [β]; rw [rgdSmoothness_apply]; ring
    linarith
  have hT3 : ‖a_star - b_star‖ ^ 2 ≤ (β * ‖θ - θ'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hab_star 2
  have hrad_combined : ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ'‖ ^ 2 ≤
      (η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1) * ‖θ - θ'‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hT2 (mul_nonneg zero_le_two hη),
      mul_le_mul_of_nonneg_left hT3 (sq_nonneg η)]
  have hsq' : ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
      exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ'‖ ^ 2 ≤ (κ_gd * ‖θ - θ'‖) ^ 2 := by
    by_cases hne : θ = θ'
    · simp [hne]
    · have hκ_sq : η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 = κ_gd ^ 2 :=
        (rgdRate_sq hη
          (gamma_sub_le_rgdSmoothness_of_ne hΞne hsens hl hconc hlam hl_sc hθ hθ' hne)).symm
      rw [hκ_sq] at hrad_combined
      nlinarith
  exact (abs_le_of_sq_le_sq' hsq' (mul_nonneg (rgdRate_nonneg _ _ _ _ _) (norm_nonneg _))).2

/-- **One-step distance bound to a robust performative stable point under inexact DR-RGD**: if
`θ_s` is a distributionally robust performative stable point on `Θ`, `0 < η`, and `z` is an
`ε_tol`-approximate adversarial selector, then
`‖inexactRgdOp ... z θ - θ_s‖ ≤ κ_gd * ‖θ - θ_s‖ + rgdErrorBound η L_θζ_φ ε_tol`
for every `θ ∈ Θ`. -/
theorem norm_inexactRgdOp_sub_stable_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 < η)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z)
    {θ_s : E} (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    {θ : E} (hθ : θ ∈ Θ) :
    ‖inexactRgdOp Θ l lam sqDistCost P_hat η z θ - θ_s‖ ≤
      rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
          (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2) * ‖θ - θ_s‖ +
      rgdErrorBound η (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol := by
  have hθ_s : θ_s ∈ Θ := (isRobustPerformativeStable_iff.mp hstab).1
  have hfix : exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s = θ_s :=
    exactRgdOp_eq_self_of_isRobustPerformativeStable hΘcl hΘconv hΞ hP hl hconc hlam hη hstab
  have htri : ‖inexactRgdOp Θ l lam sqDistCost P_hat η z θ - θ_s‖ ≤
      ‖inexactRgdOp Θ l lam sqDistCost P_hat η z θ - exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ‖ +
        ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ -
          exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s‖ := by
    rw [hfix]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have herr := norm_inexactRgdOp_sub_exactRgdOp_le hΘcl hΘconv hΞ (hP θ hθ) hl hconc hlam hη.le
    hz hθ
  have hex := norm_exactRgdOp_sub_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc hη.le hθ hθ_s
  linarith

/-- **Existence and uniqueness of the robust performative stable point under `κ_gd < 1`**: when
`Θ` is nonempty, closed, and convex, `0 < η`, and `rgdRate η β ε L_θξ_f γ < 1`, there exists a
unique distributionally robust performative stable point `θ_s` on `Θ`. -/
theorem existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 < η)
    (hκ_lt : rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
        (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
      ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1) :
    ∃! θ_s, IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s := by
  set γ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_θθ_f := surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ
  set L_θξ_f := surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ
  set β := rgdSmoothness L_θθ_f ε L_θξ_f
  set κ_gd := rgdRate η β ε L_θξ_f γ
  have hγ_pos : 0 < γ := by
    have hε0 : 0 ≤ ε := hsens.nonneg
    have hθξ0 := (nonneg_rgd_constants hsens hl hconc hlam).2.2.1
    by_contra hle; push Not at hle
    have hrad_ge : 1 ≤ η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1 := by
      have hdiff_nn : 0 ≤ ε * L_θξ_f - γ := by nlinarith [mul_nonneg hε0 hθξ0]
      nlinarith [sq_nonneg (η * β), mul_nonneg hη.le hdiff_nn]
    have hκ_ge : 1 ≤ κ_gd := by
      dsimp only [κ_gd]; rw [rgdRate_apply]; exact Real.one_le_sqrt.mpr hrad_ge
    linarith
  let G : E → E := exactRgdOp Θ Ξ l lam sqDistCost P_hat η
  have hmaps : MapsTo G Θ Θ := fun θ _ ↦
    exactRgdOp_mem hΘne hΘcl hΘconv Ξ l lam sqDistCost P_hat η θ
  set K : ℝ≥0 := Real.toNNReal κ_gd
  have hK_coe : (K : ℝ) = κ_gd := Real.coe_toNNReal κ_gd (rgdRate_nonneg _ _ _ _ _)
  have hK_lt : K < 1 := by rw [← NNReal.coe_lt_coe, hK_coe, NNReal.coe_one]; exact hκ_lt
  have hlip : LipschitzWith K (hmaps.restrict G Θ Θ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [hK_coe, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact norm_exactRgdOp_sub_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc hη.le x.2 y.2
  have hcontr : ContractingWith K (hmaps.restrict G Θ Θ) := ⟨hK_lt, hlip⟩
  obtain ⟨θ₀, hθ₀⟩ := hΘne
  obtain ⟨θ_s, _, hfix, _, _⟩ :=
    hcontr.exists_fixedPoint' hΘcl.isComplete hmaps hθ₀ (edist_ne_top θ₀ (G θ₀))
  have hstab_s : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s :=
    (exactRgdOp_eq_self_iff_isRobustPerformativeStable ⟨θ₀, hθ₀⟩ hΘcl hΘconv hΞ hP hl hconc
      hlam hl_sc hγ_pos.le hη).mp hfix.eq
  refine ⟨θ_s, hstab_s, fun θ' hstab' ↦ ?_⟩
  have hθ_s : θ_s ∈ Θ := (isRobustPerformativeStable_iff.mp hstab_s).1
  have hθ' : θ' ∈ Θ := (isRobustPerformativeStable_iff.mp hstab').1
  have hfix' : G θ' = θ' :=
    (exactRgdOp_eq_self_iff_isRobustPerformativeStable ⟨θ₀, hθ₀⟩ hΘcl hΘconv hΞ hP hl hconc
      hlam hl_sc hγ_pos.le hη).mpr hstab'
  have hle : ‖θ' - θ_s‖ ≤ κ_gd * ‖θ' - θ_s‖ := by
    calc
      ‖θ' - θ_s‖ = ‖G θ' - G θ_s‖ := by rw [hfix', hfix.eq]
      _ ≤ κ_gd * ‖θ' - θ_s‖ :=
        norm_exactRgdOp_sub_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc hη.le hθ' hθ_s
  have hzero : ‖θ' - θ_s‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith : (1 - κ_gd) * ‖θ' - θ_s‖ ≤ 0)
      (sub_pos.mpr hκ_lt)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Linear convergence of inexact population DR-RGD to an equilibrium neighborhood**: when
`0 < η`, `κ_gd < 1`, `z` is an `ε_tol`-approximate adversarial selector, `θ_s` is a robust
performative stable point on `Θ`, and `θ₀ ∈ Θ`, every iterate `G_gd^[t] θ₀` lies in `Θ` and
satisfies
`‖G_gd^[t] θ₀ - θ_s‖ ≤ κ_gd ^ t * ‖θ₀ - θ_s‖ + rgdErrorBound η L_θζ_φ ε_tol / (1 - κ_gd)`. -/
theorem norm_inexactRgdOp_iterate_sub_stable_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 < η)
    (hκ_lt : rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
        (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
      ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z)
    {θ_s : E} (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    (inexactRgdOp Θ l lam sqDistCost P_hat η z)^[t] θ₀ ∈ Θ ∧
      ‖(inexactRgdOp Θ l lam sqDistCost P_hat η z)^[t] θ₀ - θ_s‖ ≤
        (rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
            (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
          ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
          (γ_l - H_lam * Metric.diam Ξ ^ 2)) ^ t * ‖θ₀ - θ_s‖ +
        rgdErrorBound η (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol /
          (1 - rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
              (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
            ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
            (γ_l - H_lam * Metric.diam Ξ ^ 2)) := by
  set γ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_θθ_f := surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ
  set L_θξ_f := surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ
  set L_θζ_φ := phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)
  set β := rgdSmoothness L_θθ_f ε L_θξ_f
  set κ_gd := rgdRate η β ε L_θξ_f γ
  set C_gd := rgdErrorBound η L_θζ_φ ε_tol
  let G := inexactRgdOp Θ l lam sqDistCost P_hat η z
  refine ⟨inexactRgdOp_iterate_mem hΘcl hΘconv l lam sqDistCost P_hat η z hθ₀ t, ?_⟩
  have hκ_nn : 0 ≤ κ_gd := rgdRate_nonneg _ _ _ _ _
  have h1κ : 0 < 1 - κ_gd := sub_pos.mpr hκ_lt
  have hε_tol0 : 0 ≤ ε_tol := (isApproxAdvSelector_iff.mp hz).1
  have hφ0 := (nonneg_rgd_constants hsens hl hconc hlam).1
  have hC0 : 0 ≤ C_gd := by dsimp only [C_gd]; rw [rgdErrorBound_apply]; positivity
  have hgeom : ∀ n : ℕ, ‖G^[n] θ₀ - θ_s‖ ≤
      κ_gd ^ n * ‖θ₀ - θ_s‖ + C_gd * (1 - κ_gd ^ n) / (1 - κ_gd) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_mem := inexactRgdOp_iterate_mem hΘcl hΘconv l lam sqDistCost P_hat η z hθ₀ n
      have hstep := norm_inexactRgdOp_sub_stable_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc
        hη hz hstab hn_mem
      have hmul := mul_le_mul_of_nonneg_left ih hκ_nn
      have hid : κ_gd * (κ_gd ^ n * ‖θ₀ - θ_s‖ + C_gd * (1 - κ_gd ^ n) / (1 - κ_gd)) + C_gd =
          κ_gd ^ (n + 1) * ‖θ₀ - θ_s‖ + C_gd * (1 - κ_gd ^ (n + 1)) / (1 - κ_gd) := by
        field_simp [h1κ.ne']; ring
      linarith
  have hpow_nn : 0 ≤ κ_gd ^ t := pow_nonneg hκ_nn t
  have htail_le : C_gd * (1 - κ_gd ^ t) / (1 - κ_gd) ≤ C_gd / (1 - κ_gd) :=
    div_le_div_of_nonneg_right (by nlinarith) h1κ.le
  linarith [hgeom t]

/-- **Linear convergence of inexact population DR-RGD from the explicit step-size condition**:
matching `\label{theo:gradient descent}` (`3algorithm.tex:231`), when `0 < β`, `0 < η`, and
`η < 2 * (γ - ε * L_θξ_f) / β ^ 2` (which automatically implies `ε * L_θξ_f < γ`), we have
`κ_gd < 1`, every iterate `G_gd^[t] θ₀` lies in `Θ`, and
`‖G_gd^[t] θ₀ - θ_s‖ ≤ κ_gd ^ t * ‖θ₀ - θ_s‖ + rgdErrorBound η L_θζ_φ ε_tol / (1 - κ_gd)`. -/
theorem norm_inexactRgdOp_iterate_sub_stable_le_of_stepsize {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η ε_tol : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hβ_pos : 0 < rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
        (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
    (hη : 0 < η)
    (hη_lt : η < 2 * ((γ_l - H_lam * Metric.diam Ξ ^ 2) -
        ε * surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) /
      (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ)
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)) ^ 2)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z)
    {θ_s : E} (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
          (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1 ∧
      (inexactRgdOp Θ l lam sqDistCost P_hat η z)^[t] θ₀ ∈ Θ ∧
      ‖(inexactRgdOp Θ l lam sqDistCost P_hat η z)^[t] θ₀ - θ_s‖ ≤
        (rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
            (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
          ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
          (γ_l - H_lam * Metric.diam Ξ ^ 2)) ^ t * ‖θ₀ - θ_s‖ +
        rgdErrorBound η (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol /
          (1 - rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
              (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
            ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
            (γ_l - H_lam * Metric.diam Ξ ^ 2)) := by
  have hκ_lt := rgdRate_lt_one_of_stepsize hβ_pos hη hη_lt
  exact ⟨hκ_lt, norm_inexactRgdOp_iterate_sub_stable_le hΘcl hΘconv hΞ hP hsens hl hconc hlam
    hl_sc hη hκ_lt hz hstab hθ₀ t⟩

/-- **Exact iterate contraction bound of `exactRgdOp`**: when `0 < η`, `θ_s` is a robust
performative stable point on `Θ`, and `θ₀ ∈ Θ`, every iterate satisfies
`‖exactRgdOp^[t] θ₀ - θ_s‖ ≤ κ_gd ^ t * ‖θ₀ - θ_s‖`. -/
theorem norm_exactRgdOp_iterate_sub_stable_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 < η)
    {θ_s : E} (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) (t : ℕ) :
    ‖(exactRgdOp Θ Ξ l lam sqDistCost P_hat η)^[t] θ₀ - θ_s‖ ≤
      (rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
          (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2)) ^ t * ‖θ₀ - θ_s‖ := by
  have hθ_s : θ_s ∈ Θ := (isRobustPerformativeStable_iff.mp hstab).1
  have hfix : exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s = θ_s :=
    exactRgdOp_eq_self_of_isRobustPerformativeStable hΘcl hΘconv hΞ hP hl hconc hlam hη hstab
  set κ_gd := rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
      (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
    ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
    (γ_l - H_lam * Metric.diam Ξ ^ 2)
  have hκ_nn : 0 ≤ κ_gd := rgdRate_nonneg _ _ _ _ _
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have ht_mem := exactRgdOp_iterate_mem hΘcl hΘconv Ξ l lam sqDistCost P_hat η hθ₀ t
    have hstep := norm_exactRgdOp_sub_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc hη.le
      ht_mem hθ_s
    calc
      ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η
          ((exactRgdOp Θ Ξ l lam sqDistCost P_hat η)^[t] θ₀) - θ_s‖
          = ‖exactRgdOp Θ Ξ l lam sqDistCost P_hat η
              ((exactRgdOp Θ Ξ l lam sqDistCost P_hat η)^[t] θ₀) -
              exactRgdOp Θ Ξ l lam sqDistCost P_hat η θ_s‖ := by rw [hfix]
      _ ≤ κ_gd * ‖(exactRgdOp Θ Ξ l lam sqDistCost P_hat η)^[t] θ₀ - θ_s‖ := hstep
      _ ≤ κ_gd * (κ_gd ^ t * ‖θ₀ - θ_s‖) := mul_le_mul_of_nonneg_left ih hκ_nn
      _ = κ_gd ^ (t + 1) * ‖θ₀ - θ_s‖ := by ring

/-- **Exact linear convergence of `exactRgdOp` iterates to the stable point**: when `0 < η`,
`κ_gd < 1`, `θ_s` is a robust performative stable point on `Θ`, and `θ₀ ∈ Θ`, the exact repeated
gradient descent sequence `(exactRgdOp ...)^[t] θ₀` converges to `θ_s` as `t → ∞`. -/
theorem tendsto_exactRgdOp_iterate_stable {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ γ_l η : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) (hη : 0 < η)
    (hκ_lt : rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
        (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
      ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1)
    {θ_s : E} (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Θ) :
    Tendsto (fun t : ℕ ↦ (exactRgdOp Θ Ξ l lam sqDistCost P_hat η)^[t] θ₀) atTop (𝓝 θ_s) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℕ ↦
      (rgdRate η (rgdSmoothness (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam
          (Metric.diam Ξ) μ) ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2)) ^ t * ‖θ₀ - θ_s‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rgdRate_nonneg _ _ _ _ _) hκ_lt).mul_const
        ‖θ₀ - θ_s‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_exactRgdOp_iterate_sub_stable_le hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc
      hη hstab hθ₀)
    hzero

end Convergence

/-! ### Non-degenerate intended-domain satisfiability witness -/

section Witness

/-- **Intended-domain joint satisfiability witness for DR-RGD**: on `Θ = [-1, 1] ⊆ ℝ` and
`Ξ = [-1, 1] ⊆ ℝ` with genuinely decision-dependent distribution map
`P_hat θ = Measure.dirac ((1 / 8) * θ)` (`(1 / 8)`-sensitive), strongly convex loss
`l θ ζ = θ ^ 2`, constant penalty `lam θ = 1`, strong surrogate concavity modulus `μ = 2`, and
step size `η = 1 / 4`, all hypotheses of `norm_exactRgdOp_sub_le`,
`norm_inexactRgdOp_sub_stable_le`, `existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one`,
`norm_inexactRgdOp_iterate_sub_stable_le`, `norm_inexactRgdOp_iterate_sub_stable_le_of_stepsize`,
and `tendsto_exactRgdOp_iterate_stable` hold simultaneously with `0 < κ_gd < 1` and
`0 < η < 2 * (γ - ε * L_θξ^f) / β ^ 2`. -/
theorem exists_rgd_linear_convergence_witness :
    ∃ (Θ Ξ : Set ℝ) (P_hat : ℝ → Measure ℝ) (l : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (η : ℝ),
      Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      (∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, P_hat θ₁ ≠ P_hat θ₂) ∧
      (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
      IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) (1 / 8) ∧
      IsLossSmoothOn Θ Ξ 2 0 0 l ∧
      IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 ∧
      IsPenaltyRegularOn Θ 1 1 0 0 lam ∧
      (∀ ζ ∈ Ξ, StrongConvexOn Θ 2 (fun θ ↦ l θ ζ)) ∧
      (1 / 8 : ℝ) * surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2 < 2 - 0 * Metric.diam Ξ ^ 2 ∧
      0 < rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
        (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) ∧
      0 < η ∧
      η < 2 * ((2 - 0 * Metric.diam Ξ ^ 2) -
          (1 / 8 : ℝ) * surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) /
        (rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
          (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2)) ^ 2 ∧
      0 < rgdRate η (rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
          (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2))
        (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) (2 - 0 * Metric.diam Ξ ^ 2) ∧
      rgdRate η (rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
          (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2))
        (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) (2 - 0 * Metric.diam Ξ ^ 2) < 1 ∧
      ∃! θ_s, IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s := by
  let Θ : Set ℝ := Icc (-1) 1
  let Ξ : Set ℝ := Icc (-1) 1
  let P_hat : ℝ → Measure ℝ := fun θ ↦ Measure.dirac ((1 / 8 : ℝ) * θ)
  let l : ℝ → ℝ → ℝ := fun θ _ ↦ sqDistCost 0 θ
  let lam : ℝ → ℝ := fun _ ↦ 1
  have hΘne : Θ.Nonempty := ⟨0, by norm_num [Θ]⟩
  have hΘcl : IsClosed Θ := isClosed_Icc
  have hΘconv : Convex ℝ Θ := convex_Icc (-1) 1
  have hΞne : Ξ.Nonempty := ⟨0, by norm_num [Ξ]⟩
  have hΞ : IsCompact Ξ := isCompact_Icc
  have hΞconv : Convex ℝ Ξ := convex_Icc (-1) 1
  have hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ := fun θ hθ ↦
    dirac_mem_supportedProbMeasures measurableSet_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hP_nonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, P_hat θ₁ ≠ P_hat θ₂ := by
    refine ⟨0, by norm_num [Θ], 1, by norm_num [Θ], fun heq ↦ ?_⟩
    have hval := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
    simp only [P_hat, integral_dirac] at hval; norm_num at hval
  have hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) (1 / 8) := by
    rw [isEpsilonSensitive_dirac_iff]
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; norm_num
  have hgrad_fst : ∀ θ ζ : ℝ, gradient (fun x ↦ l x ζ) θ = 2 * θ := fun θ _ ↦ by
    simpa only [l, sub_zero, smul_eq_mul] using gradient_sqDistCost_snd (0 : ℝ) θ
  have hgrad_snd : ∀ θ ζ : ℝ, gradient (fun z ↦ l θ z) ζ = 0 := fun θ ζ ↦ by
    simpa only [map_zero] using (hasDerivAt_const ζ (l θ ζ)).hasGradientAt.gradient
  have hl : IsLossSmoothOn Θ Ξ 2 0 0 l := by
    rw [isLossSmoothOn_iff]
    have hfun : (fun p : ℝ × ℝ ↦ l p.1 p.2) = fun p : ℝ × ℝ ↦ p.1 * p.1 :=
      funext fun p ↦ by
        simp only [l, sqDistCost_apply, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]; ring
    refine ⟨hfun ▸ contDiff_fst.mul contDiff_fst, zero_le_two, le_rfl, le_rfl,
      fun θ _ θ' _ ζ _ ↦ ?_, fun θ _ ζ _ ζ' _ ↦ ?_, fun θ _ θ' _ ζ _ ↦ ?_⟩
    · rw [hgrad_fst θ ζ, hgrad_fst θ' ζ, ← mul_sub, norm_mul]; norm_num
    · rw [hgrad_fst θ ζ, sub_self, norm_zero, zero_mul]
    · rw [hgrad_snd θ ζ, hgrad_snd θ' ζ, sub_self, norm_zero, zero_mul]
  have hloss_conc : IsLossConcaveOn Θ Ξ l :=
    isLossConcaveOn_iff.mpr fun θ _ ↦ concaveOn_const (sqDistCost 0 θ) hΞconv
  have hlam : IsPenaltyRegularOn Θ 1 1 0 0 lam := by
    rw [isPenaltyRegularOn_iff]
    have hg0 : ∀ θ : ℝ, gradient lam θ = 0 := fun θ ↦ by
      simpa only [map_zero] using (hasDerivAt_const θ (1 : ℝ)).hasGradientAt.gradient
    refine ⟨contDiff_const, zero_le_one, le_rfl, le_rfl, le_rfl,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun θ _ ↦ ?_, fun θ _ θ' _ ↦ ?_⟩
    · rw [hg0, norm_zero]
    · rw [hg0, hg0, sub_self, norm_zero, zero_mul]
  have hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 := by
    simpa only [mul_one] using
      isSurrogateConcaveOn_of_isLossConcaveOn hΞconv hloss_conc hlam zero_lt_one
  have hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ 2 (fun θ ↦ l θ ζ) := by
    intro ζ _; rw [strongConvexOn_iff_convex]
    refine ⟨hΘconv, fun x _ y _ p q _ _ hpq ↦ ?_⟩
    simp only [l, sqDistCost_apply, zero_sub, norm_neg, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hL_θξ_eq : surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2 = 0 := by
    simp [surrogateLipThetaXi_apply]
  have hβ_eq : rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
      (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) = 2 := by
    simp [rgdSmoothness_apply, surrogateLipThetaTheta_apply, surrogateLipThetaXi_apply]
  have hκ_eq : rgdRate (1 / 4) (rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
        (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2))
      (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) (2 - 0 * Metric.diam Ξ ^ 2) =
        1 / 2 := by
    rw [rgdRate_apply, hβ_eq, hL_θξ_eq]
    rw [show (1 / 4 : ℝ) ^ 2 * 2 ^ 2 + 2 * (1 / 4) * (1 / 8 * 0 - (2 - 0 * Metric.diam Ξ ^ 2)) +
      1 = (1 / 2 : ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num)
  have hκ_lt : rgdRate (1 / 4) (rgdSmoothness (surrogateLipThetaTheta 2 0 0 0 0 (Metric.diam Ξ) 2)
        (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2))
      (1 / 8) (surrogateLipThetaXi 1 0 0 (Metric.diam Ξ) 2) (2 - 0 * Metric.diam Ξ ^ 2) < 1 := by
    linarith [hκ_eq]
  have huniq := existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one
    hΘne hΘcl hΘconv hΞ hP hsens hl hconc hlam hl_sc (by norm_num) hκ_lt
  refine ⟨Θ, Ξ, P_hat, l, lam, 1 / 4, hΘne, hΘcl, hΘconv, hΞne, hΞ, hΞconv,
    hP_nonconst, hP, hsens, hl, hconc, hlam, hl_sc, by rw [hL_θξ_eq]; norm_num,
    by rw [hβ_eq]; norm_num, by norm_num, by rw [hβ_eq, hL_θξ_eq]; norm_num, ?_, ?_, huniq⟩
  · simpa only [mul_one] using (show (0 : ℝ) < _ by linarith [hκ_eq])
  · simpa only [mul_one] using hκ_lt

end Witness

end Papers.arxiv_2602_06730

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.GoverningEquations
public import Papers.arxiv_2605_00007.ScalarTCL
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Exact Linear Mean-Field Guidance and OU Drift Generalization

Formalizes `thm:linear-guidance`, Steps 1--4 (`SI:eq:proof-ddot-m`, `SI:eq:proof-dtu`,
`SI:eq:nu-linear`), global integration by parts for non-compactly supported densities, the SDE
expectation derivative (`IsMultiItoProcess`), `cor:delta-IC`, `rem:schrodinger`, and `cor:OU`
(`SI:eq:nu-OU`, `mf_arXiv02_23_26.tex`, lines 640--726 and 1292--1421, `arXiv:2605.00007` (v1)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter ProbabilityTheory TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Matrix Gradient Topology NNReal

section SpatialGradientHJB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma gradient_eq_symm_fderiv (g : E → ℝ) (x : E) :
    ∇ g x = (toDual ℝ E).symm (fderiv ℝ g x) :=
  ((toDual ℝ E).eq_symm_apply).mpr (toDual_gradient (f := g) (x := x))

private lemma contDiff_gradient_of_contDiff {n : ℕ∞} {g : E → ℝ}
    (hg : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) g) : ContDiff ℝ n (∇ g) := by
  rw [show ∇ g = (toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ g from
    funext (gradient_eq_symm_fderiv g)]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hg.fderiv_right le_rfl)

private lemma hasDerivAt_gradient_eq_gradient_deriv {J : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hJ_tx : ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) :
    HasDerivAt (fun s ↦ ∇ (J s) x) (∇ (fun y ↦ deriv (fun s ↦ J s y) t) x) t := by
  have hF_min : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry J) (t, x) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact hJ_tx
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ (Function.uncurry J) z :=
    ((hJ_tx.of_le (by norm_num)).eventually (by simp)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hfd_s : HasDerivAt (fun s ↦ fderiv ℝ (J s) x)
      (fderiv ℝ (timeFDeriv (Function.uncurry J) t) x) t := by
    refine (hasDerivAt_spatialFDeriv hF_min).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with s hs
    dsimp only [id] at hs; change fderiv ℝ (J s) x = spatialFDeriv (Function.uncurry J) x s
    rw [← fderiv_timeSlice (F := Function.uncurry J) hs]; rfl
  rw [← (hJ_tx.of_le (by norm_num)).deriv_parameterCurve_eventuallyEq_timeFDeriv.fderiv_eq]
    at hfd_s
  let L : (E →L[ℝ] ℝ) ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  exact ((L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hfd_s).congr_of_eventuallyEq
    (.of_forall fun s ↦ (gradient_eq_symm_fderiv (J s) x).symm)).congr_deriv
    (gradient_eq_symm_fderiv (fun y ↦ deriv (fun s ↦ J s y) t) x).symm

/-- **Step 2 (`SI:eq:proof-dtu`, general drift, `HasDerivAt` form)**: differentiating MF-HJB in
space for $u_t = -\nabla J_t$ yields the evolution PDE for $u_t(x)$. -/
theorem hasDerivAt_hjb_spatial_grad {Veff : ℝ → E → ℝ} {f : ℝ → E → E} {J : ℝ → E → ℝ}
    {t : ℝ} {x : E} (hHJB : ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt Veff f J q.1 q.2)
    (hJ_tx : ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiffAt ℝ 3 (J t) x)
    (hVeff : DifferentiableAt ℝ (Veff t) x) (hf : DifferentiableAt ℝ (f t) x) :
    let u : ℝ → E → E := fun s z ↦ -∇ (J s) z
    HasDerivAt (fun s ↦ u s x) (∇ (Veff t) x - (fderiv ℝ (f t) x).adjoint (u t x) -
      fderiv ℝ (u t) x (f t x + u t x) - (1 / 2 : ℝ) • Δ (u t) x) t := by
  intro u; have hJ_x2 : ContDiffAt ℝ 2 (J t) x := hJ_x3.of_le (by norm_num)
  have hev : (fun y ↦ -deriv (fun s ↦ J s y) t) =ᶠ[𝓝 x] fun y ↦ Veff t y + ⟪f t y, ∇ (J t) y⟫ +
      (1 / 2 : ℝ) * Δ (J t) y - (1 / 2 : ℝ) * ‖∇ (J t) y‖ ^ 2 :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hHJB).mono fun y hy ↦
      (isMFHJBSolutionAt_iff Veff f J t y).mp hy
  have hg_lhs : HasFDerivAt (fun y ↦ -deriv (fun s ↦ J s y) t)
      (toDual ℝ E (-∇ (fun y ↦ deriv (fun s ↦ J s y) t) x)) x := by
    have hg_pos : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ J s y) t) x :=
      hJ_tx.differentiableAt_timeFDeriv.congr_of_eventuallyEq
        (hJ_tx.of_le (by norm_num)).deriv_parameterCurve_eventuallyEq_timeFDeriv
    simpa only [map_neg] using hg_pos.hasGradientAt.hasFDerivAt.fun_neg
  have hg_inner : HasFDerivAt (fun y ↦ ⟪f t y, ∇ (J t) y⟫) (toDual ℝ E
      ((fderiv ℝ (f t) x).adjoint (∇ (J t) x) + fderiv ℝ (∇ (J t)) x (f t x))) x := by
    refine (hf.hasFDerivAt.inner ℝ (differentiableAt_gradient hJ_x2).hasFDerivAt).congr_fderiv ?_
    ext w; simp only [toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_fderiv_gradient_comm hJ_x2 (f t x) w, real_inner_comm w _,
      real_inner_comm (fderiv ℝ (f t) x w) (∇ (J t) x), add_comm]
  have hlap_diff : DifferentiableAt ℝ (Δ (J t)) x := by
    rw [show Δ (J t) = TauCeti.traceL (E := E) (F := ℝ) ∘ fderiv ℝ (fderiv ℝ (J t)) from
      funext (TauCeti.laplacian_eq_traceL (J t))]
    exact (TauCeti.traceL (E := E) (F := ℝ)).differentiableAt.comp x (((hJ_x3.fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hg_rhs : HasFDerivAt (fun y ↦ Veff t y + ⟪f t y, ∇ (J t) y⟫ + (1 / 2 : ℝ) * Δ (J t) y -
      (1 / 2 : ℝ) * ‖∇ (J t) y‖ ^ 2) (toDual ℝ E (∇ (Veff t) x + ((fderiv ℝ (f t) x).adjoint
      (∇ (J t) x) + fderiv ℝ (∇ (J t)) x (f t x)) + (1 / 2 : ℝ) • ∇ (Δ (J t)) x -
      fderiv ℝ (∇ (J t)) x (∇ (J t) x))) x := by
    have h4 := (((differentiableAt_gradient hJ_x2).norm_sq ℝ).const_mul
      (1 / 2 : ℝ)).hasGradientAt.hasFDerivAt
    rw [gradient_half_norm_sq_gradient hJ_x2] at h4
    simpa only [map_add, map_sub, map_smul] using ((hVeff.hasGradientAt.hasFDerivAt.fun_add
      hg_inner).fun_add (hlap_diff.hasGradientAt.hasFDerivAt.const_mul (1 / 2 : ℝ))).fun_sub h4
  have hgrad_eq : -∇ (fun y ↦ deriv (fun s ↦ J s y) t) x = ∇ (Veff t) x +
      ((fderiv ℝ (f t) x).adjoint (∇ (J t) x) + fderiv ℝ (∇ (J t)) x (f t x)) +
      (1 / 2 : ℝ) • ∇ (Δ (J t)) x - fderiv ℝ (∇ (J t)) x (∇ (J t) x) :=
    (toDual ℝ E).injective ((hg_lhs.congr_of_eventuallyEq hev.symm).unique hg_rhs)
  have hu_fd : fderiv ℝ (u t) x = -fderiv ℝ (∇ (J t)) x := fderiv_neg
  have hu_lap : Δ (u t) x = -Δ (∇ (J t)) x := by
    simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.id_apply] using
      ((hJ_x3.gradient_right (by norm_num)).laplacian_CLM_comp_left
        (l := -ContinuousLinearMap.id ℝ E))
  refine (hasDerivAt_gradient_eq_gradient_deriv hJ_tx).neg.congr_deriv ?_; rw [hgrad_eq]
  rw [show (fderiv ℝ (f t) x).adjoint (∇ (J t) x) = -(fderiv ℝ (f t) x).adjoint (u t x) by
      simp [u],
    show fderiv ℝ (∇ (J t)) x (f t x) = -fderiv ℝ (u t) x (f t x) by
      rw [hu_fd, neg_apply, neg_neg],
    show fderiv ℝ (∇ (J t)) x (∇ (J t) x) = fderiv ℝ (u t) x (u t x) by
      change _ = fderiv ℝ (u t) x (-∇ (J t) x); rw [hu_fd, neg_apply, map_neg, neg_neg],
    show (1 / 2 : ℝ) • ∇ (Δ (J t)) x = -((1 / 2 : ℝ) • Δ (u t) x) by
      rw [← TauCeti.PDE.laplacian_gradient_of_contDiffAt hJ_x3, hu_lap, smul_neg, neg_neg],
    map_add]; abel

/-- **Step 2 (`SI:eq:proof-dtu`, general drift)**: spatial gradient of MF-HJB for
$u_t = -\nabla J_t$. -/
theorem differentiable_hjb_spatial_grad {Veff : ℝ → E → ℝ} {f : ℝ → E → E} {J : ℝ → E → ℝ}
    {t : ℝ} {x : E} (hHJB : ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt Veff f J q.1 q.2)
    (hJ_tx : ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiffAt ℝ 3 (J t) x)
    (hVeff : DifferentiableAt ℝ (Veff t) x) (hf : DifferentiableAt ℝ (f t) x) :
    let u : ℝ → E → E := fun s z ↦ -∇ (J s) z
    deriv (fun s ↦ u s x) t = ∇ (Veff t) x - (fderiv ℝ (f t) x).adjoint (u t x) -
      fderiv ℝ (u t) x (f t x + u t x) - (1 / 2 : ℝ) • Δ (u t) x :=
  (hasDerivAt_hjb_spatial_grad hHJB hJ_tx hJ_x3 hVeff hf).deriv

/-- **Step 2 (`SI:eq:proof-dtu`, zero drift $f_t = 0$)**:
$\partial_t u_t^* = \nabla V_t^{(\mathrm{eff})} -
(u_t^* \cdot \nabla) u_t^* - \frac{1}{2}\Delta u_t^*$. -/
theorem differentiable_hjb_spatial_grad_zero_drift {Veff : ℝ → E → ℝ} {J : ℝ → E → ℝ}
    {t : ℝ} {x : E} (hHJB : ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt Veff 0 J q.1 q.2)
    (hJ_tx : ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiffAt ℝ 3 (J t) x)
    (hVeff : DifferentiableAt ℝ (Veff t) x) :
    let u : ℝ → E → E := fun s z ↦ -∇ (J s) z
    deriv (fun s ↦ u s x) t =
      ∇ (Veff t) x - fderiv ℝ (u t) x (u t x) - (1 / 2 : ℝ) • Δ (u t) x := by
  intro u
  have h := differentiable_hjb_spatial_grad hHJB hJ_tx hJ_x3 hVeff (differentiableAt_const 0)
  dsimp only [u] at h ⊢
  rw [show (0 : ℝ → E → E) t = fun _ ↦ (0 : E) from rfl, fderiv_const_apply] at h; simpa using h

end SpatialGradientHJB

section GlobalIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global divergence theorem (no compact-support restriction)**: if $Z \in C^1(E; E)$
with $Z$ and $\nabla \cdot Z$ integrable against a Haar measure $\mu$, then
$\int_E (\nabla \cdot Z) \, \mathrm{d}\mu = 0$. -/
theorem integral_pointwiseDiv_eq_zero_of_integrable_measure [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Z : E → E} (hZ : ContDiff ℝ 1 Z)
    (hZ_int : Integrable Z μ) (hdiv_int : Integrable (pointwiseDiv Z) μ) :
    ∫ x, pointwiseDiv Z x ∂μ = 0 := by
  obtain ⟨C, hC0, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  choose ρ ρ' hρ_cd hρ_rng hρ_one hρ_zero hρ_fd hρ_bd using
    fun n : ℕ ↦ hcut (0 : E) (n + 1 : ℝ) (by positivity)
  have hzero_n : ∀ n : ℕ, ∫ x, pointwiseDiv (fun y ↦ ρ n y • Z y) x ∂μ = 0 := fun n ↦
    TauCeti.PDE.integral_pointwiseDiv_eq_zero_of_hasCompactSupport ((hρ_cd n 1).smul hZ)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E)
        (2 * (n + 1 : ℝ))) fun x hx ↦ by
        rw [Metric.mem_closedBall]; by_contra hgt; push Not at hgt
        exact hx (by simp [hρ_zero n x hgt]))
  have hev_n : ∀ n x, pointwiseDiv (fun y ↦ ρ n y • Z y) x =
      ⟪∇ (ρ n) x, Z x⟫ + ρ n x * pointwiseDiv Z x := fun n x ↦
    pointwiseDiv_smul ((hρ_cd n 1).differentiable one_ne_zero x)
      (hZ.differentiable one_ne_zero x)
  let bound : E → ℝ := fun x ↦ C * ‖Z x‖ + ‖pointwiseDiv Z x‖
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖pointwiseDiv (fun y ↦ ρ n y • Z y) x‖ ≤ bound x :=
    fun n ↦ ae_of_all μ fun x ↦ by
      rw [hev_n n x, Real.norm_eq_abs]
      have hgn : ‖∇ (ρ n) x‖ ≤ C := by
        rw [gradient_eq_symm_fderiv, LinearIsometryEquiv.norm_map, (hρ_fd n x).fderiv]
        exact (hρ_bd n x).trans (mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ (by linarith)))
      have h2 : |ρ n x * pointwiseDiv Z x| ≤ ‖pointwiseDiv Z x‖ := by
        rw [abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [(hρ_rng n x).1], (hρ_rng n x).2⟩)
      exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))) h2)
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ pointwiseDiv (fun y ↦ ρ n y • Z y) x) atTop
      (𝓝 (pointwiseDiv Z x)) := ae_of_all μ fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hn_lt : ‖x‖ < (n + 1 : ℝ) := by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hev1 : ρ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hn_lt))
      fun y hy ↦ hρ_one n y (Metric.ball_subset_closedBall hy)
    have hgrad0 : ∇ (ρ n) x = 0 := by
      apply (toDual ℝ E).injective; simp [toDual_gradient, hev1.fderiv_eq]
    dsimp only; rw [hev_n n x, hgrad0, inner_zero_left, zero_add, hρ_one n x
      (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn_lt.le)), one_mul]
  have hlim := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (continuousOn_univ.mp (TauCeti.PDE.continuousOn_pointwiseDiv isOpen_univ
      ((hρ_cd n 1).smul hZ).contDiffOn)).aestronglyMeasurable)
    ((hZ_int.norm.const_mul C).add hdiv_int.norm) hbound htend
  exact tendsto_nhds_unique (hlim.congr fun n ↦ hzero_n n) tendsto_const_nhds

/-- **Global divergence theorem against `volume`**: for $Z \in C^1(E; E)$ with $Z$ and
$\nabla \cdot Z$ integrable, $\int_E (\nabla \cdot Z)(x) \, \mathrm{d}x = 0$. -/
theorem integral_pointwiseDiv_eq_zero_of_integrable [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Z : E → E} (hZ : ContDiff ℝ 1 Z)
    (hZ_int : Integrable Z) (hdiv_int : Integrable (pointwiseDiv Z)) :
    ∫ x, pointwiseDiv Z x = 0 :=
  integral_pointwiseDiv_eq_zero_of_integrable_measure hZ hZ_int hdiv_int

/-- Fixed-time integration-by-parts identity for a pointwise KFP solution against a $C^2$ test
function $\varphi$. -/
theorem kfp_integral_mul_deriv_eq [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ}
    {φ : E → ℝ} (hkfp : ∀ x, IsKFPSolutionAt f u p t x) (hφ : ContDiff ℝ 2 φ)
    (hp_c2 : ContDiff ℝ 2 (p t)) (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x))
    (hp'_int : Integrable (fun x ↦ φ x * deriv (fun s ↦ p s x) t))
    (hZ1_int : Integrable (fun x ↦ φ x • p t x • (f t x + u t x)))
    (hdivZ1_int : Integrable (pointwiseDiv (fun x ↦ φ x • p t x • (f t x + u t x))))
    (hZ2_int : Integrable (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x))
    (hdivZ2_int : Integrable (pointwiseDiv (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x))) :
    Integrable (fun x ↦ p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x)) ∧
      ∫ x, φ x * deriv (fun s ↦ p s x) t =
        ∫ x, p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x) := by
  let Z₁ : E → E := fun x ↦ φ x • p t x • (f t x + u t x)
  let Z₂ : E → E := fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x
  have hφ_c1 := hφ.of_le (m := 1) (by norm_num); have hp_c1 := hp_c2.of_le (m := 1) (by norm_num)
  have hpt : ∀ x, φ x * deriv (fun s ↦ p s x) t = p t x * (⟪∇ φ x, f t x + u t x⟫ +
      (1 / 2 : ℝ) * Δ φ x) - pointwiseDiv Z₁ x + (1 / 2 : ℝ) * pointwiseDiv Z₂ x := fun x ↦ by
    have hφ_d := hφ_c1.differentiable one_ne_zero x
    have hp_d := hp_c1.differentiable one_ne_zero x
    have hdZ1 : pointwiseDiv Z₁ x = p t x * ⟪∇ φ x, f t x + u t x⟫ +
        φ x * pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x := by
      rw [show Z₁ = fun z ↦ φ z • (p t z • (f t z + u t z)) from rfl, pointwiseDiv_smul
        (u := fun z ↦ p t z • (f t z + u t z)) hφ_d (hp_d.fun_smul
          (hfu_c1.differentiable one_ne_zero x)), inner_smul_right]
    have hdZ2 : pointwiseDiv Z₂ x = φ x * Δ (p t) x - p t x * Δ φ x := by
      rw [show Z₂ = fun z ↦ φ z • ∇ (p t) z - p t z • ∇ φ z from rfl,
        pointwiseDiv_sub (hφ_d.fun_smul (differentiableAt_gradient hp_c2.contDiffAt))
          (hp_d.fun_smul (differentiableAt_gradient hφ.contDiffAt)),
        pointwiseDiv_smul hφ_d (differentiableAt_gradient hp_c2.contDiffAt),
        pointwiseDiv_smul hp_d (differentiableAt_gradient hφ.contDiffAt),
        pointwiseDiv_gradient, pointwiseDiv_gradient,
        real_inner_comm (∇ (p t) x) (∇ φ x)]; ring
    have hk := (isKFPSolutionAt_iff f u p t x).mp (hkfp x)
    have hdt : deriv (fun s ↦ p s x) t =
        (1 / 2 : ℝ) * Δ (p t) x - pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x := by linarith
    rw [hdt, hdZ1, hdZ2]; ring
  have hRHS_int : Integrable (fun x ↦
      p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x)) := by
    rw [show (fun x ↦ p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x)) = fun x ↦
        φ x * deriv (fun s ↦ p s x) t + pointwiseDiv Z₁ x - (1 / 2 : ℝ) * pointwiseDiv Z₂ x from
      funext fun x ↦ by linarith [hpt x]]
    exact (hp'_int.add hdivZ1_int).sub (hdivZ2_int.const_mul (1 / 2 : ℝ))
  have hz1 : ∫ x, pointwiseDiv Z₁ x = 0 := integral_pointwiseDiv_eq_zero_of_integrable
    (hφ_c1.smul (hp_c1.smul hfu_c1)) hZ1_int hdivZ1_int
  have hz2 : ∫ x, pointwiseDiv Z₂ x = 0 := integral_pointwiseDiv_eq_zero_of_integrable
    ((hφ_c1.smul (contDiff_gradient_of_contDiff (n := 1) hp_c2)).sub
      (hp_c1.smul (contDiff_gradient_of_contDiff (n := 1) hφ))) hZ2_int hdivZ2_int
  have h12 : Integrable (fun x ↦
      p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x) - pointwiseDiv Z₁ x) :=
    hRHS_int.sub hdivZ1_int
  refine ⟨hRHS_int, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add h12 (hdivZ2_int.const_mul (1 / 2 : ℝ)),
    integral_sub hRHS_int hdivZ1_int, integral_const_mul, hz1, hz2]; ring

/-- **KFP expectation time-derivative**: for any pointwise KFP solution $p$ and $C^2$ test scalar
$\varphi$ satisfying dominated time differentiation and global $L^1$ flux decay,
$\frac{\mathrm{d}}{\mathrm{d}t} \int \varphi \, p_t =
\int p_t (\langle \nabla \varphi, f_t + u_t \rangle + \frac{1}{2} \Delta \varphi)$. -/
theorem kfp_expectation_deriv [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ}
    {φ : E → ℝ} {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound_t : E → ℝ}
    (hkfp : ∀ x, IsKFPSolutionAt f u p t x) (hφ : ContDiff ℝ 2 φ) (hp_c2 : ContDiff ℝ 2 (p t))
    (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x))
    (hp_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ φ x * p s x) volume)
    (hp_int : Integrable (fun x ↦ φ x * p t x))
    (hp'_meas : AEStronglyMeasurable (fun x ↦ φ x * deriv (fun s ↦ p s x) t) volume)
    (hbound_int : Integrable bound_t)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖φ x * deriv (fun s' ↦ p s' x) s‖ ≤ bound_t x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun s' ↦ p s' x) s)
    (hZ1_int : Integrable (fun x ↦ φ x • p t x • (f t x + u t x)))
    (hdivZ1_int : Integrable (pointwiseDiv (fun x ↦ φ x • p t x • (f t x + u t x))))
    (hZ2_int : Integrable (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x))
    (hdivZ2_int : Integrable (pointwiseDiv (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x))) :
    HasDerivAt (fun s ↦ ∫ x, φ x * p s x)
      (∫ x, p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x)) t := by
  have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_t hp_meas hp_int hp'_meas
    hbound hbound_int (hp_t_diff.mono fun x hx s hs ↦ (hx s hs).hasDerivAt.const_mul (φ x))
  exact hdt.2.congr_deriv (kfp_integral_mul_deriv_eq hkfp hφ hp_c2 hfu_c1 hdt.1 hZ1_int
    hdivZ1_int hZ2_int hdivZ2_int).2

end GlobalIntegrationByParts

section MeanDynamicsAndCancellation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma kfp_ibp_inner_field [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ}
    {v : E → E} (hkfp : ∀ x, IsKFPSolutionAt f u p t x) (hp_c2 : ContDiff ℝ 2 (p t))
    (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x)) (hv_c2 : ContDiff ℝ 2 v)
    (hp'v_int : Integrable (fun x ↦ deriv (fun s ↦ p s x) t • v x)) (hvpfu_int : Integrable
      (fun x ↦ ‖v x‖ * ‖p t x • (f t x + u t x)‖)) (hvdiv_int : Integrable (fun x ↦ ‖v x‖ *
      |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|)) (hDvpfu_int : Integrable (fun x ↦
      ‖fderiv ℝ v x‖ * ‖p t x • (f t x + u t x)‖)) (hvgradp_int : Integrable (fun x ↦
      ‖v x‖ * ‖∇ (p t) x‖)) (hpDv_int : Integrable (fun x ↦ |p t x| * ‖fderiv ℝ v x‖))
    (hvlapp_int : Integrable (fun x ↦ ‖v x‖ * |Δ (p t) x|)) (hplapv_int : Integrable (fun x ↦
      |p t x| * ‖Δ v x‖)) :
    Integrable (fun x ↦ p t x • (fderiv ℝ v x (f t x + u t x) + (1 / 2 : ℝ) • Δ v x)) ∧
      ∫ x, deriv (fun s ↦ p s x) t • v x =
        ∫ x, p t x • (fderiv ℝ v x (f t x + u t x) + (1 / 2 : ℝ) • Δ v x) := by
  let b := stdOrthonormalBasis ℝ E
  let rhs : E → E := fun x ↦ fderiv ℝ v x (f t x + u t x) + (1 / 2 : ℝ) • Δ v x
  have hcoord : ∀ i, Integrable (fun x ↦ p t x * ⟪b i, rhs x⟫) ∧
      ⟪b i, ∫ x, deriv (fun s ↦ p s x) t • v x⟫ = ∫ x, p t x * ⟪b i, rhs x⟫ := fun i ↦ by
    let φ : E → ℝ := fun x ↦ ⟪b i, v x⟫
    have hφ_c2 : ContDiff ℝ 2 φ := (innerSL ℝ (b i)).contDiff.comp hv_c2
    have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le (by norm_num)
    have hp_c1 : ContDiff ℝ 1 (p t) := hp_c2.of_le (by norm_num)
    have hgrad_φ : ∀ x, ∇ φ x = (fderiv ℝ v x).adjoint (b i) := fun x ↦ by
      apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
      refine ((innerSL ℝ (b i)).hasFDerivAt.comp x ((hv_c2.of_le
        (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).congr_fderiv ?_
      ext w; simp [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    have hgrad_norm : ∀ x, ‖∇ φ x‖ ≤ ‖fderiv ℝ v x‖ := fun x ↦ by
      rw [hgrad_φ x]; exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
        rw [ContinuousLinearMap.adjoint.norm_map, b.norm_eq_one, mul_one])
    have hlap_φ : ∀ x, Δ φ x = ⟪b i, Δ v x⟫ := fun x ↦
      hv_c2.contDiffAt.laplacian_CLM_comp_left (l := innerSL ℝ (b i))
    have hφ_le : ∀ x, |φ x| ≤ ‖v x‖ := fun x ↦ by
      simpa [φ, b.norm_eq_one] using abs_real_inner_le_norm (b i) (v x)
    have hZ1_int : Integrable (fun x ↦ φ x • p t x • (f t x + u t x)) :=
      hvpfu_int.mono' (hφ_c1.continuous.smul (hp_c1.continuous.smul
        hfu_c1.continuous)).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _))
    have hdivZ1_int : Integrable (pointwiseDiv (fun x ↦ φ x • p t x • (f t x + u t x))) :=
      (hDvpfu_int.add hvdiv_int).mono' (continuousOn_univ.mp (TauCeti.PDE.continuousOn_pointwiseDiv
        isOpen_univ (hφ_c1.smul (hp_c1.smul hfu_c1)).contDiffOn)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          have hdiv_pt := pointwiseDiv_smul (u := fun z ↦ p t z • (f t z + u t z))
            (hφ_c1.differentiable one_ne_zero x) ((hp_c1.differentiable one_ne_zero x).fun_smul
              (hfu_c1.differentiable one_ne_zero x))
          rw [Real.norm_eq_abs, hdiv_pt]
          exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgrad_norm x) (norm_nonneg _)))
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg _))))
    have hZ2_int : Integrable (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x) :=
      (hvgradp_int.add hpDv_int).mono' ((hφ_c1.continuous.smul (contDiff_gradient_of_contDiff
        (n := 1) hp_c2).continuous).sub (hp_c1.continuous.smul (contDiff_gradient_of_contDiff
          (n := 1) hφ_c2).continuous)).aestronglyMeasurable (.of_forall fun x ↦
        (norm_sub_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _))
          (by rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hgrad_norm x) (abs_nonneg _))))
    have hdivZ2_int : Integrable (pointwiseDiv (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x)) := by
      rw [show pointwiseDiv (fun x ↦ φ x • ∇ (p t) x - p t x • ∇ φ x) = fun x ↦
          φ x * Δ (p t) x - p t x * Δ φ x from funext fun x ↦ by
        rw [pointwiseDiv_sub ((hφ_c1.differentiable one_ne_zero x).fun_smul
            (differentiableAt_gradient hp_c2.contDiffAt))
            ((hp_c1.differentiable one_ne_zero x).fun_smul
              (differentiableAt_gradient hφ_c2.contDiffAt)),
          pointwiseDiv_smul (hφ_c1.differentiable one_ne_zero x)
            (differentiableAt_gradient hp_c2.contDiffAt),
          pointwiseDiv_smul (hp_c1.differentiable one_ne_zero x)
            (differentiableAt_gradient hφ_c2.contDiffAt),
          pointwiseDiv_gradient, pointwiseDiv_gradient,
          real_inner_comm (∇ (p t) x) (∇ φ x)]; ring]
      refine (hvlapp_int.add hplapv_int).mono' ((hφ_c1.continuous.mul
        hp_c2.continuous_laplacian).sub (hp_c1.continuous.mul
          hφ_c2.continuous_laplacian)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg _))
        (by rw [abs_mul, hlap_φ x]; exact mul_le_mul_of_nonneg_left (by
          simpa [b.norm_eq_one] using abs_real_inner_le_norm (b i) (Δ v x)) (abs_nonneg _)))
    have hibp := kfp_integral_mul_deriv_eq hkfp hφ_c2 hp_c2 hfu_c1 (((innerSL ℝ
      (b i)).integrable_comp hp'v_int).congr (.of_forall fun x ↦ by simp [φ, mul_comm]))
      hZ1_int hdivZ1_int hZ2_int hdivZ2_int
    rw [show (fun x ↦ p t x * (⟪∇ φ x, f t x + u t x⟫ + (1 / 2 : ℝ) * Δ φ x)) = fun x ↦
        p t x * ⟪b i, rhs x⟫ from funext fun x ↦ by
      rw [hgrad_φ x, ContinuousLinearMap.adjoint_inner_left, hlap_φ x, inner_add_right,
        inner_smul_right]] at hibp
    have hL := (innerSL ℝ (b i)).integral_comp_comm hp'v_int
    simp only [innerSL_apply_apply, inner_smul_right] at hL
    exact ⟨hibp.1, by rw [← hL, ← hibp.2]; exact integral_congr_ae (.of_forall fun x ↦ by
      simp [φ, mul_comm])⟩
  have hrhs_int : Integrable (fun x ↦ p t x • rhs x) := by
    rw [show (fun x ↦ p t x • rhs x) = fun x ↦ ∑ i, (p t x * ⟪b i, rhs x⟫) • b i from
      funext fun x ↦ by simp_rw [mul_smul, ← Finset.smul_sum, ← OrthonormalBasis.repr_apply_apply,
        b.sum_repr]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1.smul_const (b i)
  refine ⟨hrhs_int, ?_⟩
  rw [← b.sum_repr (∫ x, deriv (fun s ↦ p s x) t • v x), ← b.sum_repr (∫ x, p t x • rhs x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR := (innerSL ℝ (b i)).integral_comp_comm hrhs_int
  simp only [OrthonormalBasis.repr_apply_apply, innerSL_apply_apply, inner_smul_right] at hR ⊢
  rw [(hcoord i).2, hR]

/-- **Step 1a (KFP mean velocity)**:
$\frac{\mathrm{d}}{\mathrm{d}t}\int x \, p_t(x)\,\mathrm{d}x =
\int (f_t(x) + u_t(x)) \, p_t(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_meanVec_of_kfp [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ}
    {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound_t : E → ℝ} (hkfp : ∀ x, IsKFPSolutionAt f u p t x)
    (hp_c2 : ContDiff ℝ 2 (p t)) (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x))
    (hp_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume)
    (hp_int : Integrable (fun x ↦ p t x • x)) (hp'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun s ↦ p s x) t • x) volume) (hbound_int : Integrable bound_t)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_t x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun s' ↦ p s' x) s)
    (hpfu_int : Integrable (fun x ↦ p t x • (f t x + u t x))) (hxpfu_int : Integrable (fun x ↦
      ‖x‖ * ‖p t x • (f t x + u t x)‖)) (hxdiv_int : Integrable (fun x ↦ ‖x‖ *
      |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|)) (hxgradp_int : Integrable (fun x ↦
      ‖x‖ * ‖∇ (p t) x‖)) (hp_only_int : Integrable (p t)) (hxlapp_int : Integrable (fun x ↦
      ‖x‖ * |Δ (p t) x|)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • x) (∫ x, p t x • (f t x + u t x)) t := by
  have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_t hp_meas hp_int hp'_meas
    hbound hbound_int (hp_t_diff.mono fun x hx s hs ↦ (hx s hs).hasDerivAt.smul_const x)
  have hfd_id : ∀ x : E, fderiv ℝ (id : E → E) x = ContinuousLinearMap.id ℝ E :=
    fun _ ↦ fderiv_fun_id
  have hlap_id : ∀ x : E, Δ (id : E → E) x = 0 := fun x ↦ by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (id : E → E) = fun _ ↦
      ContinuousLinearMap.id ℝ E from funext hfd_id, fderiv_const_apply, map_zero]
  have hibp := (kfp_ibp_inner_field hkfp hp_c2 hfu_c1 contDiff_id hdt.1 hxpfu_int hxdiv_int
    (by simp_rw [hfd_id]; exact hpfu_int.norm.const_mul _) hxgradp_int
    (by simp_rw [hfd_id]; exact hp_only_int.abs.mul_const _) hxlapp_int
    (by simp_rw [hlap_id, norm_zero, mul_zero]; exact integrable_zero _ _ _)).2
  dsimp only [id] at hibp
  exact (hdt.2.congr_deriv hibp).congr_deriv (integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [hfd_id x, ContinuousLinearMap.id_apply, hlap_id x, smul_zero, add_zero]))

/-- **Step 1b (`SI:eq:proof-ddot-m`, general drift)**: differentiating
$m'(t) = \int p_t(x) (f_t(x) + u_t(x))\,\mathrm{d}x$ via KFP integration by parts gives
$\ddot m_t = \frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[f_t] +
\mathbb{E}[\partial_t u_t + ((f_t + u_t) \cdot \nabla) u_t + \frac{1}{2}\Delta u_t]$. -/
theorem hasDerivAt_meanVec_deriv_of_kfp [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ}
    {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound : E → ℝ} (hkfp : ∀ x, IsKFPSolutionAt f u p t x)
    (hp_c2 : ContDiff ℝ 2 (p t)) (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x))
    (hu_c2 : ContDiff ℝ 2 (u t)) (hpu'_meas : AEStronglyMeasurable (fun x ↦
      deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume)
    (hbound_int : Integrable bound) (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t,
      ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) (hu_t_diff :
      ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ u r x) s) (hp'u_int : Integrable
      (fun x ↦ deriv (fun s ↦ p s x) t • u t x)) (hpf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable
      (fun x ↦ p s x • f s x)) (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x))
    (hpf_diff : DifferentiableAt ℝ (fun s ↦ ∫ x, p s x • f s x) t) (hupfu_int : Integrable
      (fun x ↦ ‖u t x‖ * ‖p t x • (f t x + u t x)‖)) (hudiv_int : Integrable (fun x ↦
      ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|)) (hDupfu_int : Integrable
      (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • (f t x + u t x)‖)) (hugradp_int : Integrable
      (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖)) (hpDu_int : Integrable (fun x ↦ |p t x| *
      ‖fderiv ℝ (u t) x‖)) (hulapp_int : Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|))
    (hplapu_int : Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • (f s x + u s x))
      (deriv (fun s ↦ ∫ x, p s x • f s x) t + ∫ x, p t x • (deriv (fun s ↦ u s x) t +
        fderiv ℝ (u t) x (f t x + u t x) + (1 / 2 : ℝ) • Δ (u t) x)) t := by
  have hdt_pu := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_t
    (hpu_int_nhds.mono fun _ h ↦ h.aestronglyMeasurable) hpu_int_nhds.self_of_nhds hpu'_meas
    hbound hbound_int (by filter_upwards [hp_t_diff, hu_t_diff] with x hxp hxu s hs; exact
      ((hxp s hs).hasDerivAt.fun_smul (hxu s hs).hasDerivAt).congr_deriv (add_comm _ _))
  have hpu'_int : Integrable (fun x ↦ p t x • deriv (fun s ↦ u s x) t) := by
    rw [show (fun x ↦ p t x • deriv (fun s ↦ u s x) t) = fun x ↦ (deriv (fun s ↦ p s x) t •
        u t x + p t x • deriv (fun s ↦ u s x) t) - deriv (fun s ↦ p s x) t • u t x from
      funext fun x ↦ by abel]
    exact hdt_pu.1.sub hp'u_int
  have hibp := kfp_ibp_inner_field hkfp hp_c2 hfu_c1 hu_c2 hp'u_int hupfu_int hudiv_int
    hDupfu_int hugradp_int hpDu_int hulapp_int hplapu_int
  have hderiv_pu : HasDerivAt (fun s ↦ ∫ x, p s x • u s x) (∫ x, p t x •
      (deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (f t x + u t x) + (1 / 2 : ℝ) • Δ (u t) x)) t :=
    hdt_pu.2.congr_deriv (by
      rw [integral_add hp'u_int hpu'_int, hibp.2, add_comm, ← integral_add hpu'_int hibp.1]
      exact integral_congr_ae (.of_forall fun x ↦ by simp only [smul_add, add_assoc]))
  refine (hpf_diff.hasDerivAt.add hderiv_pu).congr_of_eventuallyEq ?_
  filter_upwards [hpf_int_nhds, hpu_int_nhds] with s hsf hsu
  simp_rw [smul_add]; exact integral_add hsf hsu

/-- **Step 3 (`SI:eq:proof-ddot-m` + HJB cancellation, general drift `cor:OU`)**: substituting
the spatial gradient of MF-HJB cancels the convective and Laplacian terms identically, leaving
$\ddot m_t = \frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[f_t] +
\mathbb{E}[\nabla V_t^{(\mathrm{eff})} - (\nabla f_t)^\top u_t]$. -/
theorem hasDerivAt_meanVec_deriv_of_kfp_hjb [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Veff : ℝ → E → ℝ} {f u : ℝ → E → E}
    {J : ℝ → E → ℝ} {p : ℝ → E → ℝ} {t : ℝ} {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound : E → ℝ}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x) (hkfp : ∀ x, IsKFPSolutionAt f u p t x)
    (hHJB : ∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt Veff f J q.1 q.2)
    (hJ_tx : ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiff ℝ 3 (J t))
    (hVeff : ∀ x, DifferentiableAt ℝ (Veff t) x) (hf_diff : ∀ x, DifferentiableAt ℝ (f t) x)
    (hp_c2 : ContDiff ℝ 2 (p t)) (hfu_c1 : ContDiff ℝ 1 (fun x ↦ f t x + u t x))
    (hpu'_meas : AEStronglyMeasurable (fun x ↦
      deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume)
    (hbound_int : Integrable bound) (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t,
      ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) (hu_t_diff :
      ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ u r x) s) (hp'u_int : Integrable
      (fun x ↦ deriv (fun s ↦ p s x) t • u t x)) (hpf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable
      (fun x ↦ p s x • f s x)) (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x))
    (hpf_diff : DifferentiableAt ℝ (fun s ↦ ∫ x, p s x • f s x) t) (hupfu_int : Integrable
      (fun x ↦ ‖u t x‖ * ‖p t x • (f t x + u t x)‖)) (hudiv_int : Integrable (fun x ↦
      ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|)) (hDupfu_int : Integrable
      (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • (f t x + u t x)‖)) (hugradp_int : Integrable
      (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖)) (hpDu_int : Integrable (fun x ↦ |p t x| *
      ‖fderiv ℝ (u t) x‖)) (hulapp_int : Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|))
    (hplapu_int : Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • (f s x + u s x))
      (deriv (fun s ↦ ∫ x, p s x • f s x) t +
        ∫ x, p t x • (∇ (Veff t) x - (fderiv ℝ (f t) x).adjoint (u t x))) t := by
  have hu_c2 : ContDiff ℝ 2 (u t) := by
    rw [show u t = fun x ↦ -∇ (J t) x from funext (hu_eq t)]
    exact (contDiff_gradient_of_contDiff (n := 2) hJ_x3).neg
  refine (hasDerivAt_meanVec_deriv_of_kfp hI_t hkfp hp_c2 hfu_c1 hu_c2 hpu'_meas
    hbound_int hbound hp_t_diff hu_t_diff hp'u_int hpf_int_nhds hpu_int_nhds hpf_diff hupfu_int
    hudiv_int hDupfu_int hugradp_int hpDu_int hulapp_int hplapu_int).congr_deriv
    (congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_)))
  dsimp only
  have hstep2 := differentiable_hjb_spatial_grad (hHJB x) (hJ_tx x) hJ_x3.contDiffAt
    (hVeff x) (hf_diff x)
  rw [show (fun s ↦ u s x) = fun s ↦ -∇ (J s) x from funext fun s ↦ hu_eq s x,
    show u t = fun z ↦ -∇ (J t) z from funext (hu_eq t), hstep2]
  dsimp only; congr 1; abel

/-- **Step 3 (zero drift $f_t = 0$)**:
$\ddot m_t = \mathbb{E}[\nabla V_t^{(\mathrm{eff})}(x_t)]$. -/
theorem hasDerivAt_meanVec_deriv_of_kfp_hjb_zero_drift [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Veff : ℝ → E → ℝ} {u : ℝ → E → E}
    {J : ℝ → E → ℝ} {p : ℝ → E → ℝ} {t : ℝ} {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound : E → ℝ}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x) (hkfp : ∀ x, IsKFPSolutionAt 0 u p t x)
    (hHJB : ∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt Veff 0 J q.1 q.2)
    (hJ_tx : ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiff ℝ 3 (J t))
    (hVeff : ∀ x, DifferentiableAt ℝ (Veff t) x) (hp_c2 : ContDiff ℝ 2 (p t))
    (hpu'_meas : AEStronglyMeasurable (fun x ↦
      deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume)
    (hbound_int : Integrable bound) (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t,
      ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) (hu_t_diff :
      ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ u r x) s) (hp'u_int : Integrable
      (fun x ↦ deriv (fun s ↦ p s x) t • u t x)) (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable
      (fun x ↦ p s x • u s x)) (hupu_int : Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖))
    (hudiv_int : Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|))
    (hDupu_int : Integrable (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖))
    (hugradp_int : Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖)) (hpDu_int : Integrable
      (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖)) (hulapp_int : Integrable (fun x ↦
      ‖u t x‖ * |Δ (p t) x|)) (hplapu_int : Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • u s x) (∫ x, p t x • ∇ (Veff t) x) t := by
  have hu_c1 : ContDiff ℝ 1 (u t) := by
    rw [show u t = fun x ↦ -∇ (J t) x from funext (hu_eq t)]
    exact ((contDiff_gradient_of_contDiff (n := 2) hJ_x3).neg).of_le (by norm_num)
  have h := hasDerivAt_meanVec_deriv_of_kfp_hjb hI_t hu_eq hkfp hHJB hJ_tx hJ_x3 hVeff
    (fun _ ↦ differentiableAt_const 0) hp_c2 (by simp [hu_c1]) hpu'_meas hbound_int hbound
    hp_t_diff hu_t_diff hp'u_int (.of_forall fun _ ↦ by simp) hpu_int_nhds
    (by simp [differentiableAt_const]) (by simpa using hupu_int) (by simpa using hudiv_int)
    (by simpa using hDupu_int) hugradp_int hpDu_int hulapp_int hplapu_int
  have hfd0 : ∀ x, (fderiv ℝ (fun z ↦ (0 : ℝ → E → E) t z) x).adjoint (u t x) = 0 := fun x ↦ by
    rw [show (fun z ↦ (0 : ℝ → E → E) t z) = fun _ ↦ (0 : E) from rfl, fderiv_const_apply,
      map_zero, zero_apply]
  simpa [hfd0] using h

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {g : ℝ → ℝ} {s : ℝ≥0} :
    ∫ r in Set.Ioc 0 s, g (r : ℝ) ∂TauCeti.nnvolume = ∫ r in (0 : ℝ)..(s : ℝ), g r := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hset := he.setIntegral_map (μ := TauCeti.nnvolume) g (Set.Ioc (0 : ℝ) (s : ℝ))
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s := by ext r; simp
  rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) _) ↦ hx.1.le), hpre] at hset
  rw [intervalIntegral.integral_of_le s.coe_nonneg, hset]

private lemma integral_eq_sum_basisFun {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Ω → EuclideanSpace ℝ ι} (hF : ∀ i, Integrable (fun ω ↦ F ω i) P) :
    ∫ ω, F ω ∂P = ∑ i, (∫ ω, F ω i ∂P) • EuclideanSpace.basisFun ι ℝ i := by
  let e := EuclideanSpace.basisFun ι ℝ
  have hpt : F = fun ω ↦ ∑ i, (F ω i) • e i := funext fun ω ↦ by
    conv_lhs => rw [← e.sum_repr (F ω)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.basisFun_repr]
  conv_lhs => rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ (hF i).smul_const (e i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (e i)

/-- **Step 1 (`IsMultiItoProcess` SDE form)**: if the coordinates of
$X : \mathbb{R}_{\ge 0} \times \Omega \to \mathbb{R}^d$ satisfy `IsMultiItoProcess` on
`MultiWienerSpace ι` with drift $f_t(X_t) + u_t(X_t)$, then for $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[X_t] = \mathbb{E}[f_t(X_t) + u_t(X_t)]$. -/
theorem hasDerivAt_mean_of_isMultiItoProcess {ι : Type*} [Fintype ι]
    {X : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ ι}
    {X₀ : MultiWienerSpace ι → EuclideanSpace ℝ ι}
    {f u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {b : ι → ι → ℝ≥0 → MultiWienerSpace ι → ℝ} {t : ℝ} (ht : 0 < t)
    (hX : ∀ i : ι, IsMultiItoProcess (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
      (multiWienerMeasure ι) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ (f (s : ℝ) (X s ω) + u (s : ℝ) (X s ω)) i) (b i))
    (h_int : Integrable (fun ω ↦ f t (X (Real.toNNReal t) ω) + u t (X (Real.toNNReal t) ω))
      (multiWienerMeasure ι)) (h_cont : ∀ i : ι, ContinuousAt (fun r : ℝ ↦ ∫ ω,
      (f r (X (Real.toNNReal r) ω) + u r (X (Real.toNNReal r) ω)) i ∂multiWienerMeasure ι) t) :
    HasDerivAt (fun s ↦ ∫ ω, X (Real.toNNReal s) ω ∂multiWienerMeasure ι)
      (∫ ω, f t (X (Real.toNNReal t) ω) + u t (X (Real.toNNReal t) ω) ∂multiWienerMeasure ι)
      t := by
  let P := multiWienerMeasure ι; let e := EuclideanSpace.basisFun ι ℝ
  let F : ℝ → MultiWienerSpace ι → EuclideanSpace ℝ ι :=
    fun r ω ↦ f r (X (Real.toNNReal r) ω) + u r (X (Real.toNNReal r) ω)
  have hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun s ↦ multiWienerCoord j s ω) :=
    fun j ↦ ae_of_all P (continuous_multiWienerCoord j)
  have hcoord : ∀ i : ι, HasDerivAt (fun s ↦ ∫ ω, X (Real.toNNReal s) ω i ∂P)
      (∫ ω, F t ω i ∂P) t := fun i ↦ by
    let g : ℝ → ℝ := fun r ↦ ∫ ω, F r ω i ∂P; let T : ℝ≥0 := Real.toNNReal (t + 1)
    have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) ((volume.restrict (Set.Ioc 0 (T : ℝ))).comap
        ((↑) : ℝ≥0 → ℝ)) = volume.restrict (Set.Ioc 0 (T : ℝ)) := by
      rw [he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_right.mpr (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) _) ↦ hx.1.le)]
    have hr_int_Ioc : IntegrableOn g (Set.Ioc (0 : ℝ) (t + 1)) volume := by
      rw [IntegrableOn, ← Real.coe_toNNReal (t + 1) (by linarith), ← hmap]
      exact he.integrable_map_iff.mpr (by simpa only [Function.comp_def, g, F,
        Function.uncurry_apply_pair, Real.toNNReal_coe] using
        (((hX i).brownianIntegrable_drift.memLp T).integrable one_le_two).integral_prod_left)
    have hg_int : IntervalIntegrable g volume 0 t := intervalIntegrable_iff_integrableOn_Ioc_of_le
      ht.le |>.mpr (hr_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hr_int_Ioc.aestronglyMeasurable
        (Filter.mem_of_superset (Ioo_mem_nhds ht (by linarith)) Set.Ioo_subset_Ioc_self)
    have hev : (fun s ↦ (∫ ω, X₀ ω i ∂P) + ∫ r in (0 : ℝ)..s, g r) =ᶠ[𝓝 t]
        fun s ↦ ∫ ω, X (Real.toNNReal s) ω i ∂P :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [(hX i).integral_eq hW_cont (Real.toNNReal s)]; congr 1
        conv_lhs => rw [← Real.coe_toNNReal s hs.le, ← setIntegral_Ioc_nnvolume_eq_intervalIntegral]
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [g, F, Real.toNNReal_coe]
    simpa only [g, F, zero_add] using ((intervalIntegral.integral_hasDerivAt_right hg_int hg_meas
      (h_cont i)).const_add (∫ ω, X₀ ω i ∂P)).congr_of_eventuallyEq hev.symm
  rw [show (fun s ↦ ∫ ω, X (Real.toNNReal s) ω ∂P) = fun s ↦
      ∑ i, (∫ ω, X (Real.toNNReal s) ω i ∂P) • e i from funext fun s ↦
        integral_eq_sum_basisFun fun i ↦ ((hX i).memLp_X (Real.toNNReal s)).integrable one_le_two,
    show (∫ ω, F t ω ∂P) = ∑ i, (∫ ω, F t ω i ∂P) • e i from integral_eq_sum_basisFun fun i ↦
      ((innerSL ℝ (e i)).integrable_comp h_int).congr (.of_forall fun ω ↦ by
        simp [e, F, EuclideanSpace.basisFun_inner])]
  exact HasDerivAt.fun_sum fun i _ ↦ (hcoord i).smul_const (e i)

end MeanDynamicsAndCancellation

section LinearGuidanceTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Step 4 (two-point BVP for $\ddot m_t = 0$)**: any trajectory $m : [0, 1] \to V$ continuous
on $[0, 1]$, differentiable on $(0, 1)$ with $\dot m'_t = 0$ on $(0, 1)$,
$m(0) = \bar m^{(\mathrm{in})}$, and $m(1) = \bar m^{(\mathrm{tar})}$ equals
$(1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$. -/
theorem eq_linearInterpolant_of_second_deriv_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {m m' : ℝ → V} {mIn mTar : V}
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hm'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m' 0 t) (hm0 : m 0 = mIn)
    (hm1 : m 1 = mTar) : ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t := by
  have hm'_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m' t = m' (1 / 2) := fun t ht ↦
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hm'_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hm'_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hs)]
        ext; simp)
      ht ⟨by norm_num, by norm_num⟩
  let c : V := m' (1 / 2)
  let g : ℝ → V := fun t ↦ m t - t • c
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ s • c) c t := by simpa using (hasDerivAt_id t).smul_const c
    exact ((hm_deriv t ht).sub hc).congr_deriv (sub_eq_zero.mpr (hm'_const t ht))
  let d : V := g (1 / 2)
  have hg_Ioo : Set.EqOn g (fun _ ↦ d) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hs)]
        ext; simp)
      ht ⟨by norm_num, by norm_num⟩
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    hm_cont.sub (continuous_id.smul continuous_const).continuousOn
  have hg_Icc : Set.EqOn g (fun _ ↦ d) (Set.Icc (0 : ℝ) 1) := by
    refine Set.EqOn.of_subset_closure hg_Ioo hg_cont continuousOn_const
      Set.Ioo_subset_Icc_self ?_
    rw [closure_Ioo zero_ne_one]
  have hd_eq : d = mIn := by
    have h0 := (hg_Icc ⟨le_rfl, zero_le_one⟩).symm
    simpa [g, hm0] using h0
  have hc_eq : c = mTar - mIn := by
    have h1 := hg_Icc ⟨zero_le_one, le_rfl⟩
    rw [hd_eq] at h1
    dsimp only [g] at h1
    rw [hm1, one_smul] at h1
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
  intro t ht
  have hgt : m t - t • c = mIn := (hg_Icc ht).trans hd_eq
  rw [sub_eq_iff_eq_add.mp hgt, hc_eq, linearInterpolant_apply, smul_sub, sub_smul, one_smul]
  abel

/-- **Step 4 (guided potential mean acceleration)**: under $f_t = 0$ and
$V_t(x) = \frac{\beta_t}{2}\|x - \nu_t\|^2 + c_t$, $\ddot m_t = \beta_t (m_t - \nu_t)$. -/
theorem hasDerivAt_meanVec_deriv_guidedQuad [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {β c : ℝ → ℝ} {ν : ℝ → E} {u : ℝ → E → E}
    {J : ℝ → E → ℝ} {p : ℝ → E → ℝ} {t : ℝ} {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound : E → ℝ}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x) (hkfp : ∀ x, IsKFPSolutionAt 0 u p t x)
    (hHJB : ∀ x, ∀ᶠ q in 𝓝 (t, x),
      IsMFHJBSolutionAt (fun s z ↦ guidedQuadPotential (β s) (ν s) z + c s) 0 J q.1 q.2)
    (hJ_tx : ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiff ℝ 3 (J t))
    (hp_c2 : ContDiff ℝ 2 (p t)) (hpu'_meas : AEStronglyMeasurable (fun x ↦
      deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume)
    (hbound_int : Integrable bound) (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t,
      ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s)
    (hu_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hp'u_int : Integrable (fun x ↦ deriv (fun s ↦ p s x) t • u t x))
    (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x))
    (hupu_int : Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖))
    (hudiv_int : Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|))
    (hDupu_int : Integrable (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖))
    (hugradp_int : Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖))
    (hpDu_int : Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖))
    (hulapp_int : Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|))
    (hplapu_int : Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖))
    (hp_only_int : Integrable (p t)) (hp_one : ∫ x, p t x = 1)
    (hpx_int : Integrable (fun x ↦ p t x • x)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • u s x) (β t • ((∫ x, p t x • x) - ν t)) t := by
  let Veff : ℝ → E → ℝ := fun s z ↦ guidedQuadPotential (β s) (ν s) z + c s
  have hVeff_grad : ∀ x, HasGradientAt (Veff t) (β t • (x - ν t)) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientAt_guidedQuadPotential (β t) (ν t) x).hasFDerivAt.add_const (c t))
  refine (hasDerivAt_meanVec_deriv_of_kfp_hjb_zero_drift hI_t hu_eq hkfp hHJB hJ_tx hJ_x3
    (fun x ↦ (hVeff_grad x).differentiableAt) hp_c2 hpu'_meas hbound_int hbound hp_t_diff
    hu_t_diff hp'u_int hpu_int_nhds hupu_int hudiv_int hDupu_int hugradp_int hpDu_int hulapp_int
    hplapu_int).congr_deriv ?_
  rw [show (fun x ↦ p t x • ∇ (Veff t) x) = fun x ↦ β t • (p t x • x - p t x • ν t) from
    funext fun x ↦ by rw [(hVeff_grad x).gradient, smul_comm (p t x) (β t), smul_sub],
    integral_smul, integral_sub hpx_int (hp_only_int.smul_const (ν t)), integral_smul_const,
    hp_one, one_smul]

private lemma hasDerivAt_meanVec_of_kfp_zero_drift [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {u : ℝ → E → E} {J : ℝ → E → ℝ}
    {p : ℝ → E → ℝ} {t : ℝ} {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {bound_m : E → ℝ}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x) (hkfp : ∀ x, IsKFPSolutionAt 0 u p t x)
    (hJ_x3 : ContDiff ℝ 3 (J t)) (hp_c2 : ContDiff ℝ 2 (p t))
    (hp_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume)
    (hp_int : Integrable (fun x ↦ p t x • x))
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume)
    (hbound_int : Integrable bound_m)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s)
    (hpu_int : Integrable (fun x ↦ p t x • u t x))
    (hxpu_int : Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖))
    (hxdiv_int : Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|))
    (hxgradp_int : Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖))
    (hp_only_int : Integrable (p t)) (hxlapp_int : Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • x) (∫ x, p t x • u t x) t := by
  have hu_c1 : ContDiff ℝ 1 (u t) := by
    rw [show u t = fun x ↦ -∇ (J t) x from funext (hu_eq t)]
    exact ((contDiff_gradient_of_contDiff (n := 2) hJ_x3).neg).of_le (by norm_num)
  simpa using hasDerivAt_meanVec_of_kfp hI_t hkfp hp_c2 (by simp [hu_c1]) hp_meas hp_int
    hp'_meas hbound_int hbound hp_t_diff (by simpa using hpu_int) (by simpa using hxpu_int)
    (by simpa using hxdiv_int) hxgradp_int hp_only_int hxlapp_int

/-- **Theorem (`thm:linear-guidance`, `SI:eq:nu-linear`, guided H-PID self-consistent form)**:
for $f_t = 0$, arbitrary $\beta : \mathbb{R} \to \mathbb{R}$, and $\nu_t = m_t$ on $(0, 1)$
with $m$ continuous on $[0, 1]$, $\ddot m_t = 0$ on $(0, 1)$ and
$\nu_t = m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$, allowing singular
endpoint measures. -/
theorem thm_linear_guidance_guided [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {β c : ℝ → ℝ} {ν : ℝ → E} {u : ℝ → E → E}
    {J : ℝ → E → ℝ} {p : ℝ → E → ℝ} {m : ℝ → E} {mIn mTar : E}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m t = ∫ x, p t x • x)
    (hm_in : m 0 = mIn) (hm_tar : m 1 = mTar)
    (hcons : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ν t = ∫ x, p t x • x)
    (hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : E → ℝ,
      (∀ x, IsKFPSolutionAt 0 u p t x) ∧ (∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (ν s) z + c s) 0 J q.1 q.2) ∧
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧ ContDiff ℝ 3 (J t) ∧
      ContDiff ℝ 2 (p t) ∧ (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • u t x +
        p t x • deriv (fun s ↦ u s x) t) volume ∧ Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |Δ (p t) x|) ∧ Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) ∧
      Integrable (p t) ∧ ∫ x, p t x = 1 ∧ Integrable (fun x ↦ p t x • x)) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∫ x, p s x • u s x) (β t • ((∫ x, p t x • x) - ν t)) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ν t = linearInterpolant mIn mTar t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t) := by
  have hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (∫ x, p t x • u t x) t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, bound_m, _, h1, _, _, h4, h5, hm1, hm2, hm3, hm4, _, _, _, h9, _, _,
      h12, xm1, xm2, xm3, xm4, _, _, _, _, _, _, _, h20, _, h22⟩ := hreg t ht
    exact (hasDerivAt_meanVec_of_kfp_zero_drift hI_t hu_eq h1 h4 h5 hm1 h22 hm2 hm3 hm4 h9
      h12.self_of_nhds xm1 xm2 xm3 h20 xm4).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hm_eq)
  have hm''_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∫ x, p s x • u s x) (β t • ((∫ x, p t x • x) - ν t)) t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, _, bound, h1, h2, h3, h4, h5, _, _, _, _, h6, h7, h8, h9, h10, h11, h12,
      _, _, _, _, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := hreg t ht
    exact hasDerivAt_meanVec_deriv_guidedQuad hI_t hu_eq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      h14 h15 h16 h17 h18 h19 h20 h21 h22
  have hm''_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t :=
    fun t ht ↦ by simpa [hcons t ht] using hm''_eq t ht
  have hm_lin :=
    eq_linearInterpolant_of_second_deriv_zero hm_cont hm_deriv hm''_zero hm_in hm_tar
  exact ⟨hm''_eq, hm''_zero,
    fun t ht ↦ by rw [hcons t ht, ← hm_eq t ht, hm_lin t (Set.Ioo_subset_Icc_self ht)], hm_lin⟩

private lemma integrable_smul_id_of_memLp_withDensity {ι : Type*} [Fintype ι]
    {pDens : EuclideanSpace ℝ ι → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y) (hp_int : Integrable pDens)
    (hp_one : ∫ y, pDens y = 1)
    (hp_mem : MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y)))) :
    Integrable (fun y ↦ pDens y • y) := by
  let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal volume hp_nn hp_int hp_one
  exact ((integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp_aemeasurable hp_int.aemeasurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp (hp_mem.integrable (μ := μ) one_le_two)).congr
    (.of_forall fun y ↦ by simp [ENNReal.toReal_ofReal (hp_nn y)])

private lemma gradient_effectivePotentialDensity_isotropicQuad {ι : Type*} [Fintype ι] (β : ℝ)
    {pDens : EuclideanSpace ℝ ι → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y) (hp_int : Integrable pDens)
    (hp_one : ∫ y, pDens y = 1)
    (hp_mem : MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))))
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (effectivePotentialDensity (isotropicQuadPotential β) pDens)
      (β • (x - ∫ y, pDens y • y)) x := by
  let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal volume hp_nn hp_int hp_one
  rw [show effectivePotentialDensity (isotropicQuadPotential β) pDens = fun z ↦
      guidedQuadPotential β (∫ y, pDens y • y) z + (β / 2) * (TauCeti.covMatrix μ).trace from
    funext fun z ↦ effectivePotentialDensity_isotropicQuad β hp_nn hp_int hp_one hp_mem z]
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_guidedQuadPotential β (∫ y, pDens y • y) x).hasFDerivAt.add_const _)

/-- Unconditional vanishing of the expected mean-field force for the isotropic quadratic
potential $V_t(z) = \frac{\beta_t}{2}\|z\|^2$:
$\int p_t(x) \, \nabla_x V_t^{(\mathrm{eff})}(x)\,\mathrm{d}x = 0$. -/
theorem integral_smul_gradient_effectivePotential_isotropicQuad {ι : Type*} [Fintype ι]
    (β : ℝ) {pDens : EuclideanSpace ℝ ι → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y)
    (hp_int : Integrable pDens) (hp_one : ∫ y, pDens y = 1)
    (hp_mem : MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y)))) :
    ∫ x, pDens x • ∇ (effectivePotentialDensity (isotropicQuadPotential β) pDens) x = 0 := by
  let m : EuclideanSpace ℝ ι := ∫ y, pDens y • y
  have hpx_int := integrable_smul_id_of_memLp_withDensity hp_nn hp_int hp_one hp_mem
  rw [show (fun x ↦ pDens x • ∇ (effectivePotentialDensity (isotropicQuadPotential β) pDens) x) =
      fun x ↦ β • (pDens x • x) - β • (pDens x • m) from funext fun x ↦ by
    rw [(gradient_effectivePotentialDensity_isotropicQuad β hp_nn hp_int hp_one
      hp_mem x).gradient, smul_comm (pDens x) β, smul_sub, smul_sub],
    integral_sub (f := fun x ↦ β • (pDens x • x)) (g := fun x ↦ β • (pDens x • m))
      (hpx_int.smul β) ((hp_int.smul_const m).smul β), integral_smul, integral_smul,
    integral_smul_const, hp_one, one_smul, sub_self]

/-- **Theorem (`thm:linear-guidance`, `SI:eq:nu-linear`, density effective-potential form)**:
for $f_t = 0$ and
$V_t^{(\mathrm{eff})}(x) = \int \frac{\beta_t}{2}\|x - y\|^2 p_t(y)\,\mathrm{d}y$ with
interior regularity on $(0, 1)$ and continuous mean trajectory $m$ on $[0, 1]$,
$\int p_t \nabla V_t^{(\mathrm{eff})} = 0$ unconditionally, forcing
$m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$ for all $t \in [0, 1]$. -/
theorem thm_linear_guidance_effectivePotential {ι : Type*} [Fintype ι] {β : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {J : ℝ → EuclideanSpace ℝ ι → ℝ}
    {p : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι}
    {mIn mTar : EuclideanSpace ℝ ι} (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m t = ∫ x, p t x • x)
    (hm_in : m 0 = mIn) (hm_tar : m 1 = mTar)
    (hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : EuclideanSpace ℝ ι → ℝ,
      (∀ x, IsKFPSolutionAt 0 u p t x) ∧ (∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt (fun s z ↦
        effectivePotentialDensity (isotropicQuadPotential (β s)) (p s) z) 0 J q.1 q.2) ∧
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧ ContDiff ℝ 3 (J t) ∧
      ContDiff ℝ 2 (p t) ∧ (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • u t x +
        p t x • deriv (fun s ↦ u s x) t) volume ∧ Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |Δ (p t) x|) ∧ Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) ∧
      (∀ y, 0 ≤ p t y) ∧ Integrable (p t) ∧ ∫ y, p t y = 1 ∧
      MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (p t y)))) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t) := by
  have hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (∫ x, p t x • u t x) t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, bound_m, _, h1, _, _, h4, h5, hm1, hm2, hm3, hm4, _, _, _, h9, _, _,
      h12, xm1, xm2, xm3, xm4, _, _, _, _, _, _, _, h20, h21, h22, h23⟩ := hreg t ht
    exact (hasDerivAt_meanVec_of_kfp_zero_drift hI_t hu_eq h1 h4 h5 hm1
      (integrable_smul_id_of_memLp_withDensity h20 h21 h22 h23) hm2 hm3 hm4 h9 h12.self_of_nhds
      xm1 xm2 xm3 h21 xm4).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hm_eq)
  have hm''_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t :=
    fun t ht ↦ by
      obtain ⟨I_t, hI_t, _, bound, h1, h2, h3, h4, h5, _, _, _, _, h6, h7, h8, h9, h10, h11, h12,
        _, _, _, _, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hreg t ht
      have hstep3 := hasDerivAt_meanVec_deriv_of_kfp_hjb_zero_drift hI_t hu_eq h1 h2 h3 h4
        (fun x ↦ (gradient_effectivePotentialDensity_isotropicQuad (β t) h20 h21 h22 h23
          x).differentiableAt) h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
      rwa [integral_smul_gradient_effectivePotential_isotropicQuad (β t) h20 h21 h22 h23]
        at hstep3
  exact ⟨hm''_zero,
    eq_linearInterpolant_of_second_deriv_zero hm_cont hm_deriv hm''_zero hm_in hm_tar⟩

/-- **Corollary (`cor:delta-IC`)**: when $p_0$ may be singular (e.g. Dirac $\delta_0$ with
`m 0 = 0 = ∫ x, x ∂(Measure.dirac 0)`), and density regularity plus
$m_t = \int x \, p_t(x)\,\mathrm{d}x$ hold on $(0, 1)$ with $m$ continuous on $[0, 1]$ and
$m_1 = \bar m^{(\mathrm{tar})}$, $m_t = t\,\bar m^{(\mathrm{tar})}$ for all $t \in [0, 1]$. -/
theorem cor_delta_IC {ι : Type*} [Fintype ι] {β : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {J : ℝ → EuclideanSpace ℝ ι → ℝ}
    {p : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {mTar : EuclideanSpace ℝ ι}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m t = ∫ x, p t x • x)
    (hm_in : m 0 = ∫ x, x ∂(Measure.dirac (0 : EuclideanSpace ℝ ι))) (hm_tar : m 1 = mTar)
    (hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : EuclideanSpace ℝ ι → ℝ,
      (∀ x, IsKFPSolutionAt 0 u p t x) ∧ (∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt (fun s z ↦
        effectivePotentialDensity (isotropicQuadPotential (β s)) (p s) z) 0 J q.1 q.2) ∧
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧ ContDiff ℝ 3 (J t) ∧
      ContDiff ℝ 2 (p t) ∧ (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • u t x +
        p t x • deriv (fun s ↦ u s x) t) volume ∧ Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |Δ (p t) x|) ∧ Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) ∧
      (∀ y, 0 ≤ p t y) ∧ Integrable (p t) ∧ ∫ y, p t y = 1 ∧
      MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (p t y)))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = t • mTar := fun t ht ↦ by
  rw [(thm_linear_guidance_effectivePotential hu_eq hm_cont hm_eq
    (by simpa using hm_in) hm_tar hreg).2 t ht, linearInterpolant_zero_left]

/-- **Remark (`rem:schrodinger`)**: when $\beta_t \equiv 0$
(so $\nabla V_t^{(\mathrm{eff})} = 0$), Itô--HJB cancellation on $(0, 1)$ yields
$\ddot m_t = 0$ on $(0, 1)$ and $m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$,
allowing singular endpoint measures. -/
theorem rem_schrodinger_zero_beta [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Veff : ℝ → E → ℝ} {u : ℝ → E → E}
    {J : ℝ → E → ℝ} {p : ℝ → E → ℝ} {m : ℝ → E} {mIn mTar : E}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hVeff_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, Veff t x = 0)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m t = ∫ x, p t x • x)
    (hm_in : m 0 = mIn) (hm_tar : m 1 = mTar)
    (hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : E → ℝ,
      (∀ x, IsKFPSolutionAt 0 u p t x) ∧ (∀ x, ∀ᶠ q in 𝓝 (t, x),
        IsMFHJBSolutionAt Veff 0 J q.1 q.2) ∧ (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧
      ContDiff ℝ 3 (J t) ∧ ContDiff ℝ 2 (p t) ∧
      (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume) ∧
      Integrable (fun x ↦ p t x • x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume ∧
      Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (p t) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |Δ (p t) x|) ∧ Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∇ (Veff t) x = 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t) := by
  have hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (∫ x, p t x • u t x) t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, bound_m, _, h1, _, _, h4, h5, hm1, hm2, hm3, hm4, hm5, _, _, _, h9, _, _,
      h12, xm1, xm2, xm3, hpo, xm4, _, _, _, _, _, _, _⟩ := hreg t ht
    exact (hasDerivAt_meanVec_of_kfp_zero_drift hI_t hu_eq h1 h4 h5 hm1 hm2 hm3 hm4 hm5 h9
      h12.self_of_nhds xm1 xm2 xm3 hpo xm4).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hm_eq)
  have hgrad0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∇ (Veff t) x = 0 := fun t ht x ↦ by
    rw [show Veff t = fun _ ↦ (0 : ℝ) from funext (hVeff_zero t ht)]
    exact (hasGradientAt_const x (0 : ℝ)).gradient
  have hm''_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t :=
    fun t ht ↦ by
      obtain ⟨I_t, hI_t, _, bound, h1, h2, h3, h4, h5, _, _, _, _, _, h6, h7, h8, h9, h10, h11,
        h12, _, _, _, _, _, h13, h14, h15, h16, h17, h18, h19⟩ := hreg t ht
      simpa [hgrad0 t (Set.Ioo_subset_Icc_self ht)] using
        hasDerivAt_meanVec_deriv_of_kfp_hjb_zero_drift hI_t hu_eq h1 h2 h3
          h4 (fun x ↦ by rw [show Veff t = fun _ ↦ (0 : ℝ) from
                            funext (hVeff_zero t (Set.Ioo_subset_Icc_self ht))]
                         exact differentiableAt_const 0)
          h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨hgrad0, hm''_zero,
    eq_linearInterpolant_of_second_deriv_zero hm_cont hm_deriv hm''_zero hm_in hm_tar⟩

private lemma cor_OU_linear_drift_hm_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {J : ℝ → EuclideanSpace ℝ ι → ℝ} {p : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {I_t : Set ℝ}
    (hI_t : I_t ∈ 𝓝 t) {bound_m : EuclideanSpace ℝ ι → ℝ} (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hkfp : ∀ x, IsKFPSolutionAt (fun _ z ↦ A.toEuclideanLin z) u p t x)
    (hJ_x3 : ContDiff ℝ 3 (J t)) (hp_c2 : ContDiff ℝ 2 (p t))
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume)
    (hbound_m_int : Integrable bound_m)
    (hbound_m : ∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s)
    (hpx_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • x))
    (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x))
    (hxpfu_int : Integrable (fun x ↦ ‖x‖ * ‖p t x • (A.toEuclideanLin x + u t x)‖))
    (hxdiv_int : Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ p t z •
      (A.toEuclideanLin z + u t z)) x|))
    (hxgradp_int : Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖))
    (hp_only_int : Integrable (p t)) (hxlapp_int : Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|)) :
    HasDerivAt (fun s ↦ ∫ x, p s x • x) (∫ x, p t x • (A.toEuclideanLin x + u t x)) t := by
  let LA := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hLA := Matrix.toEuclideanCLM_apply A
  have hfu_c1 : ContDiff ℝ 1 (fun x ↦ A.toEuclideanLin x + u t x) := by
    rw [show (fun x ↦ A.toEuclideanLin x + u t x) = fun x ↦ LA x - ∇ (J t) x from
      funext fun x ↦ by rw [← hLA, hu_eq t x, sub_eq_add_neg]]
    exact LA.contDiff.sub ((contDiff_gradient_of_contDiff (n := 2) hJ_x3).of_le (by norm_num))
  have hpf_int : Integrable (fun x ↦ p t x • A.toEuclideanLin x) volume :=
    (LA.integrable_comp hpx_int_nhds.self_of_nhds).congr
      (.of_forall fun x ↦ by dsimp only; rw [map_smul, hLA])
  have hpfu_int : Integrable (fun x ↦ p t x • (A.toEuclideanLin x + u t x)) :=
    (hpf_int.add hpu_int_nhds.self_of_nhds).congr (.of_forall fun x ↦ by simp [smul_add])
  exact hasDerivAt_meanVec_of_kfp (f := fun _ z ↦ A.toEuclideanLin z) hI_t hkfp hp_c2 hfu_c1
    (hpx_int_nhds.mono fun _ h ↦ h.aestronglyMeasurable) hpx_int_nhds.self_of_nhds hp'_meas
    hbound_m_int hbound_m hp_t_diff hpfu_int hxpfu_int hxdiv_int hxgradp_int hp_only_int
    hxlapp_int

/-- **Corollary (`cor:OU`, linear base drift $f_t(x) = A x$)**:
for linear drift $f_t(x) = A x$ and isotropic quadratic interaction potential,
$\dot m_t = A m_t + \mathbb{E}[u_t(x_t)]$ and $\ddot m_t = (A - A^\top) \dot m_t + A^\top A m_t$. -/
theorem cor_OU_linear_drift {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (β : ℝ → ℝ) {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {J : ℝ → EuclideanSpace ℝ ι → ℝ} {p : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {I_t : Set ℝ}
    (hI_t : I_t ∈ 𝓝 t) {bound_m bound : EuclideanSpace ℝ ι → ℝ}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hkfp : ∀ x, IsKFPSolutionAt (fun _ z ↦ A.toEuclideanLin z) u p t x) (hHJB : ∀ x, ∀ᶠ q in
      𝓝 (t, x), IsMFHJBSolutionAt (fun s z ↦ effectivePotentialDensity (isotropicQuadPotential
        (β s)) (p s) z) (fun _ z ↦ A.toEuclideanLin z) J q.1 q.2)
    (hJ_tx : ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) (hJ_x3 : ContDiff ℝ 3 (J t))
    (hp_c2 : ContDiff ℝ 2 (p t))
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume)
    (hbound_m_int : Integrable bound_m)
    (hbound_m : ∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x)
    (hpu'_meas : AEStronglyMeasurable (fun x ↦
      deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume)
    (hbound_int : Integrable bound) (hbound : ∀ᵐ x ∂volume, ∀ s ∈ I_t,
      ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x)
    (hp_t_diff : ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) (hu_t_diff :
      ∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ u r x) s) (hp'u_int : Integrable
      (fun x ↦ deriv (fun s ↦ p s x) t • u t x)) (hpx_int_nhds : ∀ᶠ s in 𝓝 t, Integrable
      (fun x ↦ p s x • x)) (hpu_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x))
    (hxpfu_int : Integrable (fun x ↦ ‖x‖ * ‖p t x • (A.toEuclideanLin x + u t x)‖))
    (hxdiv_int : Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ p t z •
      (A.toEuclideanLin z + u t z)) x|))
    (hxgradp_int : Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖))
    (hxlapp_int : Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|))
    (hupfu_int : Integrable (fun x ↦ ‖u t x‖ * ‖p t x • (A.toEuclideanLin x + u t x)‖))
    (hudiv_int : Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z •
      (A.toEuclideanLin z + u t z)) x|)) (hDupfu_int : Integrable (fun x ↦
      ‖fderiv ℝ (u t) x‖ * ‖p t x • (A.toEuclideanLin x + u t x)‖)) (hugradp_int : Integrable
      (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖)) (hpDu_int : Integrable (fun x ↦ |p t x| *
      ‖fderiv ℝ (u t) x‖)) (hulapp_int : Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|))
    (hplapu_int : Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖)) (hp_nn : ∀ y, 0 ≤ p t y)
    (hp_only_int : Integrable (p t)) (hp_one : ∫ y, p t y = 1) (hp_mem : MemLp id 2
      (volume.withDensity (fun y ↦ ENNReal.ofReal (p t y)))) :
    let m : ℝ → EuclideanSpace ℝ ι := fun s ↦ ∫ x, p s x • x
    let m' : ℝ → EuclideanSpace ℝ ι := fun s ↦ ∫ x, p s x • (A.toEuclideanLin x + u s x)
    HasDerivAt m (m' t) t ∧
      HasDerivAt m' ((A - Aᵀ).toEuclideanLin (m' t) + (Aᵀ * A).toEuclideanLin (m t)) t := by
  intro m m'
  let LA := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let LAT := Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ
  have hLA := Matrix.toEuclideanCLM_apply A; have hLAT := Matrix.toEuclideanCLM_apply Aᵀ
  have hVg := fun x ↦
    gradient_effectivePotentialDensity_isotropicQuad (β t) hp_nn hp_only_int hp_one hp_mem x
  have hfu_c1 : ContDiff ℝ 1 (fun x ↦ A.toEuclideanLin x + u t x) := by
    rw [show (fun x ↦ A.toEuclideanLin x + u t x) = fun x ↦ LA x - ∇ (J t) x from
      funext fun x ↦ by rw [← hLA, hu_eq t x, sub_eq_add_neg]]
    exact LA.contDiff.sub ((contDiff_gradient_of_contDiff (n := 2) hJ_x3).of_le (by norm_num))
  have hpf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • A.toEuclideanLin x) volume :=
    hpx_int_nhds.mono fun s hs ↦ (LA.integrable_comp hs).congr
      (.of_forall fun x ↦ by dsimp only; rw [map_smul, hLA])
  have hm_deriv : HasDerivAt m (m' t) t :=
    cor_OU_linear_drift_hm_deriv A hI_t hu_eq hkfp hJ_x3 hp_c2 hp'_meas hbound_m_int hbound_m
      hp_t_diff hpx_int_nhds hpu_int_nhds hxpfu_int hxdiv_int hxgradp_int hp_only_int hxlapp_int
  have hpf_eq : (fun s ↦ ∫ x, p s x • A.toEuclideanLin x) =ᶠ[𝓝 t] fun s ↦ LA (m s) :=
    hpx_int_nhds.mono fun s hs ↦ by
      dsimp only [m]; rw [← LA.integral_comp_comm hs]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [map_smul, hLA])
  have hpf_deriv : HasDerivAt (fun s ↦ ∫ x, p s x • A.toEuclideanLin x) (LA (m' t)) t :=
    (LA.hasFDerivAt.comp_hasDerivAt t hm_deriv).congr_of_eventuallyEq hpf_eq
  refine ⟨hm_deriv, (hasDerivAt_meanVec_deriv_of_kfp_hjb (f := fun _ z ↦ A.toEuclideanLin z) hI_t
    hu_eq hkfp hHJB hJ_tx hJ_x3 (fun x ↦ (hVg x).differentiableAt)
    (fun _ ↦ by simp_rw [← hLA]; exact LA.differentiableAt) hp_c2 hfu_c1 hpu'_meas hbound_int
    hbound hp_t_diff hu_t_diff hp'u_int hpf_int_nhds hpu_int_nhds hpf_deriv.differentiableAt
    hupfu_int hudiv_int hDupfu_int hugradp_int hpDu_int hulapp_int hplapu_int).congr_deriv ?_⟩
  have hpu_int := hpu_int_nhds.self_of_nhds
  have hfd_adj : ∀ x, (fderiv ℝ (fun z ↦ A.toEuclideanLin z) x).adjoint (u t x) = LAT (u t x) :=
    fun x ↦ by rw [show (fun z ↦ A.toEuclideanLin z) = LA from funext fun z ↦ (hLA z).symm,
      LA.fderiv, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hadj_int : Integrable
      (fun x ↦ p t x • (fderiv ℝ (fun z ↦ A.toEuclideanLin z) x).adjoint (u t x)) := by
    simp_rw [hfd_adj]; exact (LAT.integrable_comp hpu_int).congr (.of_forall fun x ↦ by simp)
  have hveff_int : Integrable (fun x ↦
      p t x • ∇ (effectivePotentialDensity (isotropicQuadPotential (β t)) (p t)) x) := by
    simp_rw [fun x ↦ (hVg x).gradient, smul_comm _ (β t), smul_sub]
    exact (hpx_int_nhds.self_of_nhds.smul (β t)).sub ((hp_only_int.smul_const (m t)).smul (β t))
  have hm'_split : m' t = LA (m t) + ∫ x, p t x • u t x := by
    dsimp only [m']; simp_rw [smul_add]
    rw [integral_add hpf_int_nhds.self_of_nhds hpu_int]; congr 1; exact hpf_eq.self_of_nhds
  have hadj_eval : ∫ x, p t x • (fderiv ℝ (fun z ↦ A.toEuclideanLin z) x).adjoint (u t x) =
      LAT (m' t - LA (m t)) := by
    simp_rw [hfd_adj]
    rw [show (fun x ↦ p t x • LAT (u t x)) = fun x ↦ LAT (p t x • u t x) from
      funext fun x ↦ (LAT.map_smul _ _).symm,
      LAT.integral_comp_comm hpu_int, eq_sub_of_add_eq' hm'_split.symm]
  rw [hpf_deriv.deriv]; simp_rw [smul_sub]
  rw [integral_sub hveff_int hadj_int,
    integral_smul_gradient_effectivePotential_isotropicQuad (β t) hp_nn hp_only_int hp_one hp_mem,
    zero_sub, hadj_eval, map_sub, hLA (m' t), hLAT (m' t), hLAT (LA (m t)), hLA (m t),
    show Aᵀ.toEuclideanLin (A.toEuclideanLin (m t)) = (Aᵀ * A).toEuclideanLin (m t) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], map_sub, LinearMap.sub_apply]
  abel

/-- Coordinatewise uniqueness for $\ddot m_t = \kappa^2 m_t$ on $(0, 1)$ with $m$ continuous on
$[0, 1]$, $m_0 = 0$, and $m_1 = \bar m^{(\mathrm{tar})}$. -/
theorem eq_sinh_of_second_deriv_kappa_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : ℝ} (hκ : κ ≠ 0) {m m' : ℝ → V} {mTar : V}
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hm'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m' ((κ ^ 2) • m t) t)
    (hm0 : m 0 = 0) (hm1 : m 1 = mTar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = (Real.sinh (κ * t) / Real.sinh κ) • mTar := by
  intro t ht; refine ext_inner_left ℝ fun y ↦ ?_
  let L := innerSL ℝ y
  have h1 := tclMeanMF_bvp_unique_Ioo (mTar := L mTar) hκ
    (L.continuous.continuousOn.comp hm_cont (Set.mapsTo_univ _ _))
    (fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s (hm_deriv s hs))
    (fun s hs ↦ (L.hasFDerivAt.comp_hasDerivAt s (hm'_deriv s hs)).congr_deriv
      (by simp only [map_smul, smul_eq_mul]; rfl))
    (by simp [hm0]) (by simp [hm1]) t ht
  rw [tclMeanMF_def] at h1
  simp only [L, Function.comp_apply, innerSL_apply_apply, inner_smul_right] at h1 ⊢
  rw [h1]; ring

/-- **Corollary (`cor:OU`, `SI:eq:nu-OU`, isotropic OU base drift $f_t(x) = -\kappa x$)**:
under $f_t(x) = -\kappa x$ ($\kappa \neq 0$) with interior density regularity and
$m_t = \int x \, p_t(x)\,\mathrm{d}x$ on $(0, 1)$, continuous mean trajectory $m$ on $[0, 1]$,
possibly singular $p_0$ (e.g. Dirac $\delta_0$ with
`m 0 = 0 = ∫ x, x ∂(Measure.dirac 0)`), and $m_1 = \bar m^{(\mathrm{tar})}$,
$\ddot m_t = \kappa^2 m_t$ on $(0, 1)$ and hence
$m_t = \frac{\sinh(\kappa t)}{\sinh(\kappa)}\,\bar m^{(\mathrm{tar})}$ on $[0, 1]$. -/
theorem cor_OU_scalar_kappa {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℝ} (hκ : κ ≠ 0)
    (β : ℝ → ℝ) {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {J : ℝ → EuclideanSpace ℝ ι → ℝ} {p : ℝ → EuclideanSpace ℝ ι → ℝ}
    {m : ℝ → EuclideanSpace ℝ ι} {mTar : EuclideanSpace ℝ ι}
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, m t = ∫ x, p t x • x)
    (hm0 : m 0 = ∫ x, x ∂(Measure.dirac (0 : EuclideanSpace ℝ ι))) (hm1 : m 1 = mTar)
    (hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : EuclideanSpace ℝ ι → ℝ,
      (∀ x, IsKFPSolutionAt (fun _ z ↦ (-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin z) u p t x) ∧
      (∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt (fun s z ↦ effectivePotentialDensity
        (isotropicQuadPotential (β s)) (p s) z) (fun _ z ↦
        (-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin z) J q.1 q.2) ∧
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧ ContDiff ℝ 3 (J t) ∧
      ContDiff ℝ 2 (p t) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧ Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • u t x +
        p t x • deriv (fun s ↦ u s x) t) volume ∧ Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • x)) ∧
      (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦
        ‖x‖ * ‖p t x • ((-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin x + u t x)‖) ∧
      Integrable (fun x ↦ ‖x‖ * |pointwiseDiv
        (fun z ↦ p t z • ((-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦
        ‖u t x‖ * ‖p t x • ((-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv
        (fun z ↦ p t z • ((-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖fderiv ℝ (u t) x‖ *
        ‖p t x • ((-(κ • (1 : Matrix ι ι ℝ))).toEuclideanLin x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ |p t x| *
        ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) ∧ (∀ y, 0 ≤ p t y) ∧ Integrable (p t) ∧
      ∫ y, p t y = 1 ∧ MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (p t y)))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = (Real.sinh (κ * t) / Real.sinh κ) • mTar := by
  let A : Matrix ι ι ℝ := -(κ • (1 : Matrix ι ι ℝ))
  have hm_all : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt m (∫ x, p t x • (A.toEuclideanLin x + u t x)) t ∧
      HasDerivAt (fun s ↦ ∫ x, p s x • (A.toEuclideanLin x + u s x))
        ((κ ^ 2) • m t) t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, bound_m, bound, h1, h2, h3, h4, h5, hm1, hm2, hm3, h6, h7, h8, h9, h10,
      h11, h12, h13, xm1, xm2, xm3, xm4, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ :=
      hreg t ht
    have hAT : Aᵀ = A := by simp [A, Matrix.transpose_neg, Matrix.transpose_smul]
    have hpair := cor_OU_linear_drift A β hI_t hu_eq h1 h2 h3 h4 h5 hm1 hm2 hm3 h6 h7 h8 h9
      h10 h11 h12 h13 xm1 xm2 xm3 xm4 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    refine ⟨hpair.1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hm_eq), hpair.2.congr_deriv ?_⟩
    rw [show A - Aᵀ = 0 by rw [hAT, sub_self], map_zero, LinearMap.zero_apply, zero_add,
      show Aᵀ * A = (κ ^ 2) • 1 from by rw [hAT]; ext i j; simp [A, mul_assoc, sq],
      map_smul, LinearMap.smul_apply, show (1 : Matrix ι ι ℝ).toEuclideanLin (∫ x, p t x • x) =
        ∫ x, p t x • x from by ext i; simp [Matrix.toEuclideanLin], ← hm_eq t ht]
  exact eq_sinh_of_second_deriv_kappa_sq hκ hm_cont (fun t ht ↦ (hm_all t ht).1)
    (fun t ht ↦ (hm_all t ht).2) (by simpa using hm0) hm1

end LinearGuidanceTheorems

end Papers.arxiv_2605_00007

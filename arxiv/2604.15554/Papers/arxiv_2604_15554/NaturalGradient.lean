module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Nouy, Agustín Somacal, "Natural
   gradient descent with momentum", arXiv:2604.15554 (v1), https://arxiv.org/abs/2604.15554.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2604_15554.ProblemSetting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Natural Gradient Descent in Parameter and Function Space

Formalizes Section 3 of `arXiv:2604.15554v1` under standard Lean axioms: penalized first-order
models, Euclidean and SPD-preconditioned gradient descent, Newton and Gauss–Newton steps,
Moore–Penrose natural gradient descent on over-parametrized manifolds, spectral whitening,
weighted $L^2$ Hessian Gram matrices and cross-entropy density estimation, spectral and Tikhonov
regularizations with asymptotics, Riemannian Riesz representations, orthogonal projections,
one-step elliptic quadratic convergence, Galerkin Newton projections, and natural gradient flows.

## Source correspondence
`main.tex` (`arXiv:2604.15554v1`), Section 3
(`\label{sec:gradient-descent}`, lines 233–624): `\label{eq:taylor_gd}`,
and `\label{prop:projection}`.

## Formalization Notes
- **Example 3.2(iv) (`arXiv:2604.15554v1`, lines 378–382)**: for $\mathcal{L}(v) =
  -\int_{\mathcal{X}} \log(v(x))\,\mathrm{d}\mu(x)$ with $\mathrm{d}\mu = u\,\mathrm{d}\nu$, the
  Hessian Gram entry is $\int \psi_i^{(k)}\psi_j^{(k)} v^{-2}\,\mathrm{d}\mu = \int \psi_i^{(k)}
  \psi_j^{(k)} u v^{-2}\,\mathrm{d}\nu$, whereas line 380 writes $\mathrm{d}\mu$ with $u/v^2$.
  `crossEntropyHessian_dmu_counterexample` gives unit-mass probability densities $u$ and
  $D(\theta_0)$ on `Fin 2` where the Hessian entry is $4$ while
  $\int u v^{-2}\,\mathrm{d}\mu = 5/2 \neq 4$; `hasDerivAt_crossEntropyLoss_secondDeriv` and
  `crossEntropyHessian_repaired_eq` prove the second directional derivative and measure-change
  identities.
-/

public section
namespace Papers.arxiv_2604_15554
open Filter Matrix MeasureTheory Optimization Set Submodule
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Penalized First-Order Model, Gradient Descent, Preconditioned GD, and Gauss–Newton -/

section PenalizedAndNewton
variable {d : ℕ} {V : Type*}
section PenalizedLossAPI
variable (L₀ : ℝ) (g : EuclideanSpace ℝ (Fin d))
  (ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
  (θk : EuclideanSpace ℝ (Fin d))
/-- Penalized first-order Taylor model `L₀ + ⟪g, θ - θk⟫_ℝ + (1 / (2 * s)) * ρ θ θk`. -/
noncomputable def penalizedLoss (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L₀ + ⟪g, θ - θk⟫_ℝ + (1 / (2 * s)) * ρ θ θk
/-- Unapplied definitional unfolding of `penalizedLoss`. -/
theorem penalizedLoss_def :
    penalizedLoss L₀ g ρ s θk = fun θ ↦ L₀ + ⟪g, θ - θk⟫_ℝ + (1 / (2 * s)) * ρ θ θk := by rfl
/-- Pointwise evaluation of `penalizedLoss` at `θ`. -/
@[simp, grind =] theorem penalizedLoss_apply (θ : EuclideanSpace ℝ (Fin d)) :
    penalizedLoss L₀ g ρ s θk θ = L₀ + ⟪g, θ - θk⟫_ℝ + (1 / (2 * s)) * ρ θ θk := by rfl
end PenalizedLossAPI
/-- At any local minimizer `θkp` of `penalizedLoss` (`0 < s`), `∇_θ ρ(θkp, θk) = -(2 * s) • g`. -/
theorem grad_metric_eq_of_isLocalMin_penalizedLoss (L₀ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {s : ℝ} (hs : 0 < s)
    (θk θkp : EuclideanSpace ℝ (Fin d)) (hρ : DifferentiableAt ℝ (fun θ ↦ ρ θ θk) θkp)
    (hmin : IsLocalMin (penalizedLoss L₀ g ρ s θk) θkp) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun θ ↦ ρ θ θk) θkp) = -(2 * s) • g := by
  let d0 := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hlin : HasFDerivAt (fun θ ↦ L₀ + ⟪g, θ - θk⟫_ℝ) (d0 g) θkp :=
    ((((d0 g).hasFDerivAt (x := θkp)).sub_const ((d0 g) θk)).const_add L₀).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp; rw [← map_sub, InnerProductSpace.toDual_apply_apply])
  have hzero : d0 g + (1 / (2 * s)) • fderiv ℝ (fun θ ↦ ρ θ θk) θkp = 0 := by
    rw [penalizedLoss_def] at hmin
    rw [← (hlin.add (hρ.hasFDerivAt.const_smul (1 / (2 * s)))).fderiv]; exact hmin.fderiv_eq_zero
  have hfderiv : fderiv ℝ (fun θ ↦ ρ θ θk) θkp = (-(2 * s)) • d0 g := by
    ext v; have hv := DFunLike.congr_fun hzero v
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at hv ⊢
    have hs0 : s ≠ 0 := hs.ne'; field_simp at hv; linarith
  rw [hfderiv, map_smul, LinearIsometryEquiv.symm_apply_apply, neg_smul]
private lemma quadMetric_eq_two_mul_quadObj (M : Matrix (Fin d) (Fin d) ℝ)
    (θ θk : EuclideanSpace ℝ (Fin d)) :
    (θ - θk).ofLp ⬝ᵥ (M *ᵥ (θ - θk).ofLp) = (2 : ℝ) * quadObj M 0 (θ - θk) := by
  have h : ⟪θ - θk, M.toEuclideanLin (θ - θk)⟫_ℝ = (θ - θk).ofLp ⬝ᵥ (M *ᵥ (θ - θk).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [quadObj_def, inner_zero_left, sub_zero, h]; ring
private lemma norm_sub_sq_eq_one_mulVec (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 = (x - y).ofLp ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x - y).ofLp) := by
  rw [one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
/-- Riesz gradient `(2 : ℝ) • WithLp.toLp 2 (M *ᵥ (θ - θk).ofLp)` of `(x - θk)^T M (x - θk)`. -/
theorem grad_quadMetric {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (θ θk : EuclideanSpace ℝ (Fin d)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x - θk).ofLp ⬝ᵥ (M *ᵥ (x - θk).ofLp)) θ) =
      (2 : ℝ) • WithLp.toLp 2 (M *ᵥ (θ - θk).ofLp) := by
  have hfn := funext fun x ↦ quadMetric_eq_two_mul_quadObj M x θk
  have hc := (hasGradientAt_quadObj hM 0 (θ - θk)).hasFDerivAt.comp θ
    ((hasFDerivAt_id θ).sub_const θk)
  rw [sub_zero, ContinuousLinearMap.comp_id] at hc
  have hd : HasFDerivAt (fun x ↦ (2 : ℝ) * quadObj M 0 (x - θk))
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (M.toEuclideanLin (θ - θk))) θ := hc.const_mul 2
  rw [hfn, hd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]; rfl
/-- The Riesz gradient of `x ↦ ‖x - θk‖ ^ 2` at `θ` is `(2 : ℝ) • (θ - θk)`. -/
theorem grad_norm_sub_sq (θ θk : EuclideanSpace ℝ (Fin d)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun x ↦ ‖x - θk‖ ^ 2) θ) = (2 : ℝ) • (θ - θk) := by
  simp_rw [norm_sub_sq_eq_one_mulVec]; rw [grad_quadMetric isHermitian_one, one_mulVec]
/-- Global minimizer of `penalizedLoss` under a positive definite matrix metric (`0 < s`). -/
theorem isMinOn_penalizedLoss_posDef_iff {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (L₀ : ℝ) (g : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s)
    (θk θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (penalizedLoss L₀ g (fun x y ↦ (x - y).ofLp ⬝ᵥ (M *ᵥ (x - y).ofLp)) s θk)
        univ θ ↔ θ = θk - s • WithLp.toLp 2 (M⁻¹ *ᵥ g.ofLp) := by
  have hpen (x : EuclideanSpace ℝ (Fin d)) :
      penalizedLoss L₀ g (fun u v ↦ (u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp)) s θk x =
        L₀ + s⁻¹ * quadObj M (-(s • g)) (x - θk) := by
    have hs0 : s ≠ 0 := hs.ne'
    simp only [penalizedLoss_apply, quadMetric_eq_two_mul_quadObj, quadObj_def,
      inner_zero_left, sub_zero, inner_neg_left, real_inner_smul_left]; field_simp; ring
  have hpos : 0 < s⁻¹ := inv_pos.mpr hs
  have hequiv : IsMinOn (penalizedLoss L₀ g
        (fun u v ↦ (u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp)) s θk) univ θ ↔
      IsMinOn (quadObj M (-(s • g))) univ (θ - θk) := by
    simp only [isMinOn_univ_iff, hpen]
    exact ⟨fun h q ↦ le_of_mul_le_mul_left (by have hq := h (θk + q); simpa using hq) hpos,
      fun h q ↦ by have hq := mul_le_mul_of_nonneg_left (h (q - θk)) hpos.le; linarith⟩
  rw [hequiv, isMinOn_quadObj_iff_eq hM, sub_eq_iff_eq_add,
    show M⁻¹.toEuclideanLin (-(s • g)) + θk = θk - s • WithLp.toLp 2 (M⁻¹ *ᵥ g.ofLp) by
      rw [map_neg, map_smul, sub_eq_add_neg, add_comm]; rfl]
/-- Classical Euclidean GD optimality (`0 < s`) under `ρ θ θk = ‖θ - θk‖ ^ 2`. -/
theorem isMinOn_penalizedLoss_norm_sq_iff (L₀ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) (θk θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (penalizedLoss L₀ g (fun x y ↦ ‖x - y‖ ^ 2) s θk) univ θ ↔ θ = θk - s • g := by
  simp_rw [norm_sub_sq_eq_one_mulVec]
  rw [isMinOn_penalizedLoss_posDef_iff PosDef.one L₀ g hs,
    inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin d) (Fin d) ℝ)), one_mulVec]
/-- Loss dissipation `-‖paramGrad L D (θ t)‖ ^ 2` and Euler consistency along gradient flow. -/
theorem hasDerivAt_paramLoss_along_gradFlow [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hL : DifferentiableAt ℝ L (D (θ t))) (hD : DifferentiableAt ℝ D (θ t))
    (hflow : HasDerivAt θ (-paramGrad L D (θ t)) t) :
    HasDerivAt (paramLoss L D ∘ θ) (-‖paramGrad L D (θ t)‖ ^ 2) t ∧
      Tendsto (fun s : ℝ ↦ s⁻¹ • (θ (t + s) - (θ t - s • paramGrad L D (θ t))))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
  have hcomp := (show DifferentiableAt ℝ (paramLoss L D) (θ t) by
    rw [paramLoss_def]; exact hL.comp (θ t) hD).hasFDerivAt.comp_hasDerivAt t hflow
  rw [map_neg, ← InnerProductSpace.toDual_symm_apply, ← paramGrad_def,
    real_inner_self_eq_norm_sq] at hcomp
  have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ • (θ (t + s) - θ t) - (-paramGrad L D (θ t)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
    simpa [sub_self] using (hasDerivAt_iff_tendsto_slope_zero.mp hflow).sub_const
      (-paramGrad L D (θ t))
  refine ⟨hcomp, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sub_sub_eq_add_sub, add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ hs,
    one_smul, sub_neg_eq_add]
/-- Newton's step uniquely minimizes the Hessian-penalized model for positive definite Hessian. -/
theorem isMinOn_penalizedLoss_newton_iff (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    {s : ℝ} (hs : 0 < s) {θk : EuclideanSpace ℝ (Fin d)}
    (hH : (hessianMatrix (paramLoss L D) θk).PosDef) (θ : EuclideanSpace ℝ (Fin d)) :
    let H := hessianMatrix (paramLoss L D) θk
    IsMinOn (penalizedLoss (paramLoss L D θk) (paramGrad L D θk)
        (fun x y ↦ (x - y).ofLp ⬝ᵥ (H *ᵥ (x - y).ofLp)) s θk) univ θ ↔
      θ = θk - s • WithLp.toLp 2 (H⁻¹ *ᵥ (paramGrad L D θk).ofLp) :=
  isMinOn_penalizedLoss_posDef_iff hH _ _ hs θk θ
/-- Gauss–Newton decomposition `H_L(θk) = G(θk) + K(θk)`, PSD `G(θk)`, and affine `K(θk) = 0`. -/
theorem newtonHessian_eq_gaussNewton_add_curvature [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θk : EuclideanSpace ℝ (Fin d)}
    (hD : ContDiffAt ℝ 2 D θk) (hL : ContDiffAt ℝ 2 L (D θk))
    (hsymm : ∀ v₁ v₂ : V, hessianOp L (D θk) v₁ v₂ = hessianOp L (D θk) v₂ v₁)
    (hnonneg : ∀ v : V, 0 ≤ hessianOp L (D θk) v v) :
    hessianMatrix (paramLoss L D) θk = gaussNewtonMatrix L D θk + curvatureMatrix L D θk ∧
      (gaussNewtonMatrix L D θk).PosSemidef ∧
      ∀ (v₀ : V) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] V), ContDiffAt ℝ 2 L (v₀ + A θk) →
        curvatureMatrix L (fun θ ↦ v₀ + A θ) θk = 0 ∧
          hessianMatrix (paramLoss L (fun θ ↦ v₀ + A θ)) θk =
            gaussNewtonMatrix L (fun θ ↦ v₀ + A θ) θk := by
  refine ⟨hessianMatrix_paramLoss_eq hD hL, posSemidef_gaussNewtonMatrix L D θk hsymm hnonneg,
    fun v₀ A hLA ↦ ⟨curvatureMatrix_eq_zero_of_affine L v₀ A θk, ?_⟩⟩
  rw [hessianMatrix_paramLoss_eq (contDiff_const.add A.contDiff).contDiffAt hLA,
    curvatureMatrix_eq_zero_of_affine, add_zero]
private lemma covariancePseudoInverse_eq_inv_of_posDef {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) : G.covariancePseudoInverse = G⁻¹ := by
  have hu : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  calc G.covariancePseudoInverse = G⁻¹ * (G * G.covariancePseudoInverse * G) * G⁻¹ := by
        simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = G⁻¹ := by rw [mul_covariancePseudoInverse_mul hG.posSemidef,
        nonsing_inv_mul _ hu, Matrix.one_mul]
/-- For `L v = (1 / 2) * ‖v - u‖ ^ 2` on a Hilbert space `V`, `gaussNewtonMatrix` equals the Gram
matrix and the SPD Gauss–Newton step coincides with `natGradStep`. -/
theorem gaussNewton_hilbert_half_norm_sq_eq_natGradStep [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (u : V) (D : EuclideanSpace ℝ (Fin d) → V)
    (s : ℝ) (θk : EuclideanSpace ℝ (Fin d)) (hG : (gram ℝ (tangentGen D θk)).PosDef) :
    let L : V → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2
    gaussNewtonMatrix L D θk = gram ℝ (tangentGen D θk) ∧
      θk - s • WithLp.toLp 2 ((gaussNewtonMatrix L D θk)⁻¹ *ᵥ (paramGrad L D θk).ofLp) =
        natGradStep L D (tangentGen D θk) s θk := by
  intro L; have hgn := (gaussNewtonMatrix_hilbert_half_norm_sq u D θk).2.2.2
  exact ⟨hgn, by rw [hgn, natGradStep_def, natGradDir_def,
    covariancePseudoInverse_eq_inv_of_posDef hG]⟩
end PenalizedAndNewton

/-! ### Natural Gradient in Parameter Space, Whitening, Cross-Entropy, and Regularizations -/

section ParameterNaturalGradient
variable {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
/-- Pullback tangent-space squared norm `‖tangentCombine ψW (θ - θk)‖ ^ 2` on parameter space. -/
noncomputable def tangentMetric (ψW : Fin d → W) (θ θk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖tangentCombine ψW (θ - θk)‖ ^ 2
/-- Unapplied definitional unfolding of `tangentMetric`. -/
theorem tangentMetric_def (ψW : Fin d → W) :
    tangentMetric ψW = fun θ θk ↦ ‖tangentCombine ψW (θ - θk)‖ ^ 2 := by rfl
/-- Pointwise evaluation of `tangentMetric` at `(θ, θk)`. -/
@[simp, grind =] theorem tangentMetric_apply (ψW : Fin d → W) (θ θk : EuclideanSpace ℝ (Fin d)) :
    tangentMetric ψW θ θk = ‖tangentCombine ψW (θ - θk)‖ ^ 2 := by rfl
/-- Quadratic Gram identity `tangentMetric ψW θ θk = (θ - θk).ofLp ⬝ᵥ (G *ᵥ (θ - θk).ofLp)`. -/
theorem tangentMetric_eq_gram_mulVec (ψW : Fin d → W) (θ θk : EuclideanSpace ℝ (Fin d)) :
    tangentMetric ψW θ θk = (θ - θk).ofLp ⬝ᵥ (gram ℝ ψW *ᵥ (θ - θk).ofLp) := by
  rw [tangentMetric_apply, norm_sq_tangentCombine]
section OverparametrizedNGD
variable {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θk : EuclideanSpace ℝ (Fin d)}
  {ψW : Fin d → W}
private lemma ortho_ker_paramGrad (hL : DifferentiableAt ℝ L (D θk))
    (hD : DifferentiableAt ℝ D θk)
    (hker : ∀ c, tangentCombine ψW c = 0 → ∑ i, c.ofLp i • tangentGen D θk i = 0) :
    ∀ c, tangentCombine ψW c = 0 → c.ofLp ⬝ᵥ (paramGrad L D θk).ofLp = 0 := fun c hc ↦
  dotProduct_paramGrad_eq_zero_of_sum_tangentGen_eq_zero hL hD (hker c hc)
/-- Under differentiability of `L`, `D` and kernel compatibility of `ψW`, `paramGrad` lies in the
range of `(Matrix.gram ℝ ψW).toEuclideanLin`. -/
theorem paramGrad_mem_range_gram (hL : DifferentiableAt ℝ L (D θk)) (hD : DifferentiableAt ℝ D θk)
    (hker : ∀ c, tangentCombine ψW c = 0 → ∑ i, c.ofLp i • tangentGen D θk i = 0) :
    paramGrad L D θk ∈ LinearMap.range (gram ℝ ψW).toEuclideanLin := by
  refine ⟨natGradDir ψW (paramGrad L D θk), (WithLp.ofLp_injective 2) ?_⟩
  change gram ℝ ψW *ᵥ (natGradDir ψW (paramGrad L D θk)).ofLp = (paramGrad L D θk).ofLp
  rw [natGradDir_ofLp]
  exact gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker _ (ortho_ker_paramGrad hL hD hker)
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma natGradStep_sub_eq_toLp (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (ψW : Fin d → W) (s : ℝ) (θk : EuclideanSpace ℝ (Fin d)) :
    natGradStep L D ψW s θk - θk = WithLp.toLp 2
      (-s • ((gram ℝ ψW).covariancePseudoInverse *ᵥ (paramGrad L D θk).ofLp)) := by
  ext i; simp [natGradStep_def, natGradDir_ofLp]
/-- Normal-equation characterization of global minimizers of the tangent-metric model. -/
theorem isMinOn_penalizedLoss_tangentMetric_iff {s : ℝ} (hs : 0 < s)
    (hL : DifferentiableAt ℝ L (D θk)) (hD : DifferentiableAt ℝ D θk)
    (hker : ∀ c, tangentCombine ψW c = 0 → ∑ i, c.ofLp i • tangentGen D θk i = 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (penalizedLoss (paramLoss L D θk) (paramGrad L D θk) (tangentMetric ψW) s θk)
        univ θ ↔ gram ℝ ψW *ᵥ (θ - θk).ofLp = -s • (paramGrad L D θk).ofLp := by
  rw [← isMinOn_penalizedQuad_iff ψW (ortho_ker_paramGrad hL hD hker) hs (θ - θk)]
  have hpen (x : EuclideanSpace ℝ (Fin d)) :
      penalizedLoss (paramLoss L D θk) (paramGrad L D θk) (tangentMetric ψW) s θk x =
        paramLoss L D θk + ((paramGrad L D θk).ofLp ⬝ᵥ (x - θk).ofLp +
          (1 / (2 * s)) * ((x - θk).ofLp ⬝ᵥ (gram ℝ ψW *ᵥ (x - θk).ofLp))) := by
    rw [penalizedLoss_apply, tangentMetric_eq_gram_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, add_assoc]
  simp only [isMinOn_univ_iff, hpen]
  exact ⟨fun h x ↦ by have hx := h (θk + x); rw [add_sub_cancel_left] at hx; linarith,
    fun h x ↦ by have hx := h (x - θk); linarith⟩
/-- `natGradStep L D ψW s θk` (`0 < s`) is the unique global minimizer of minimal step norm. -/
theorem natGradStep_min_norm_optimality {s : ℝ} (hs : 0 < s)
    (hL : DifferentiableAt ℝ L (D θk)) (hD : DifferentiableAt ℝ D θk)
    (hker : ∀ c, tangentCombine ψW c = 0 → ∑ i, c.ofLp i • tangentGen D θk i = 0) :
    let pen := penalizedLoss (paramLoss L D θk) (paramGrad L D θk) (tangentMetric ψW) s θk
    let θNGD := natGradStep L D ψW s θk
    IsMinOn pen univ θNGD ∧ ∀ θ : EuclideanSpace ℝ (Fin d), IsMinOn pen univ θ →
      ‖θNGD - θk‖ ≤ ‖θ - θk‖ ∧ (‖θ - θk‖ = ‖θNGD - θk‖ ↔ θ = θNGD) := by
  intro pen θNGD; have hb := ortho_ker_paramGrad hL hD hker
  have hmin_ngd : IsMinOn pen univ θNGD := by
    rw [isMinOn_penalizedLoss_tangentMetric_iff hs hL hD hker, natGradStep_sub_eq_toLp]
    change gram ℝ ψW *ᵥ (-s • ((gram ℝ ψW).covariancePseudoInverse *ᵥ
      (paramGrad L D θk).ofLp)) = -s • (paramGrad L D θk).ofLp
    rw [mulVec_smul, gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψW hb]
  refine ⟨hmin_ngd, fun θ hmin ↦ ?_⟩
  have hq := (isMinOn_penalizedQuad_iff ψW hb hs (θ - θk)).mpr
    ((isMinOn_penalizedLoss_tangentMetric_iff hs hL hD hker θ).mp hmin)
  refine ⟨by rw [show θNGD = natGradStep L D ψW s θk from rfl, natGradStep_sub_eq_toLp]
             exact norm_le_of_isMinOn_penalizedQuad ψW hb hs hq, ?_⟩
  rw [eq_comm, show θNGD = natGradStep L D ψW s θk from rfl, natGradStep_sub_eq_toLp,
    norm_eq_iff_of_isMinOn_penalizedQuad ψW hb hs hq, ← natGradStep_sub_eq_toLp, sub_left_inj]
end OverparametrizedNGD
/-- Spectral whitening `G† = Qᵀ Q` and orthonormal basis expansion of `manifoldGradW`. -/
theorem manifoldGradW_eq_sum_orthonormalTangentFamily (ψW : Fin d → W)
    (g : EuclideanSpace ℝ (Fin d)) :
    (whitenMatrix ψW)ᵀ * whitenMatrix ψW = (gram ℝ ψW).covariancePseudoInverse ∧
      (natGradDir ψW g).ofLp = (whitenMatrix ψW)ᵀ *ᵥ (whitenMatrix ψW *ᵥ g.ofLp) ∧
      manifoldGradW ψW g =
        ∑ a : posEigenIdx ψW, (whitenMatrix ψW *ᵥ g.ofLp) a • orthonormalTangentFamily ψW a ∧
      Orthonormal ℝ (orthonormalTangentFamily ψW) ∧
      span ℝ (range (orthonormalTangentFamily ψW)) = tangentSpan ψW ∧
      Fintype.card (posEigenIdx ψW) = Module.finrank ℝ (tangentSpan ψW) := by
  have hdir : (natGradDir ψW g).ofLp = (whitenMatrix ψW)ᵀ *ᵥ (whitenMatrix ψW *ᵥ g.ofLp) := by
    rw [natGradDir_ofLp, ← whitenMatrix_transpose_mul_self ψW, mulVec_mulVec]
  refine ⟨whitenMatrix_transpose_mul_self ψW, hdir, ?_, orthonormal_orthonormalTangentFamily ψW,
    span_orthonormalTangentFamily ψW, card_posEigenIdx_eq_finrank_tangentSpan ψW⟩
  rw [manifoldGradW_def, tangentCombine_def, hdir]
  have h1 : ∑ j : Fin d, ((whitenMatrix ψW)ᵀ *ᵥ (whitenMatrix ψW *ᵥ g.ofLp)) j • ψW j =
      ∑ j : Fin d, (∑ a : posEigenIdx ψW,
        whitenMatrix ψW a j * (whitenMatrix ψW *ᵥ g.ofLp) a) • ψW j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [mulVec, dotProduct]
  rw [h1]; simp_rw [Finset.sum_smul, orthonormalTangentFamily_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
end ParameterNaturalGradient

section WeightedHessianAndCrossEntropy
variable {d : ℕ} {X : Type*} [MeasurableSpace X]
/-- Weighted `L²(μ)` Hessian Gram matrix with `(i, j)` entry `∫ x, ψ i x * w x * ψ j x ∂μ`. -/
noncomputable def weightedHessianGram (μ : Measure X) (w : X → ℝ) (ψ : Fin d → X → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := of fun i j ↦ ∫ x, ψ i x * w x * ψ j x ∂μ
/-- Unapplied definitional unfolding of `weightedHessianGram`. -/
theorem weightedHessianGram_def (μ : Measure X) (w : X → ℝ) (ψ : Fin d → X → ℝ) :
    weightedHessianGram μ w ψ = of fun i j ↦ ∫ x, ψ i x * w x * ψ j x ∂μ := by rfl
/-- Entrywise evaluation of `weightedHessianGram` at `(i, j)`. -/
@[simp, grind =]
theorem weightedHessianGram_apply (μ : Measure X) (w : X → ℝ) (ψ : Fin d → X → ℝ) (i j : Fin d) :
    weightedHessianGram μ w ψ i j = ∫ x, ψ i x * w x * ψ j x ∂μ := by rfl

private lemma integral_sum_finset (s : Finset (Fin d)) {μ : Measure X}
    {f : Fin d → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hint_s, by rw [integral_add hfa hint_s, heq_s]⟩

/-- When `w` is `μ`-almost everywhere nonnegative and pairwise weighted products are integrable,
`weightedHessianGram μ w ψ` is positive semidefinite with quadratic form
`c ⬝ᵥ (weightedHessianGram μ w ψ *ᵥ c) = ∫ x, w x * (∑ i, c i * ψ i x) ^ 2 ∂μ`. -/
theorem posSemidef_weightedHessianGram {μ : Measure X} {w : X → ℝ} {ψ : Fin d → X → ℝ}
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hint : ∀ i j : Fin d, Integrable (fun x ↦ ψ i x * w x * ψ j x) μ) :
    (weightedHessianGram μ w ψ).PosSemidef ∧ ∀ c : Fin d → ℝ,
      c ⬝ᵥ (weightedHessianGram μ w ψ *ᵥ c) = ∫ x, w x * (∑ i : Fin d, c i * ψ i x) ^ 2 ∂μ := by
  have hquad : ∀ c : Fin d → ℝ,
      c ⬝ᵥ (weightedHessianGram μ w ψ *ᵥ c) = ∫ x, w x * (∑ i : Fin d, c i * ψ i x) ^ 2 ∂μ := by
    intro c
    have hrow : ∀ i : Fin d, c i * ∑ j : Fin d, (∫ x, ψ i x * w x * ψ j x ∂μ) * c j =
        ∫ x, ∑ j : Fin d, c i * ((ψ i x * w x * ψ j x) * c j) ∂μ := fun i ↦ by
      rw [Finset.mul_sum, (integral_sum_finset _ fun j _ ↦
        ((hint i j).mul_const (c j)).const_mul (c i)).2]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← integral_mul_const, ← integral_const_mul]
    simp only [dotProduct, mulVec, weightedHessianGram_apply, hrow]
    rw [← (integral_sum_finset _ fun i _ ↦ (integral_sum_finset _ fun j _ ↦
      ((hint i j).mul_const (c j)).const_mul (c i)).1).2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩, hquad⟩
  · ext i j; simp only [conjTranspose_apply, star_trivial, weightedHessianGram_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  · rw [star_trivial, hquad c]
    exact integral_nonneg_of_ae (hw.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _))

/-- Dominated second directional derivative of the pointwise Nemytskii loss
`integralLoss (fun (u : X → ℝ) x ↦ lTilde (u x) x) μ` along `(ψ i, ψ j)`, yielding the `(i, j)`
entry of `weightedHessianGram μ (fun x ↦ deriv (deriv (fun a ↦ lTilde a x)) (v x)) ψ`. -/
theorem hasDerivAt_integralLoss_secondDeriv_eq_weightedHessianGram {μ : Measure X}
    {lTilde : ℝ → X → ℝ} {v : X → ℝ} {ψ : Fin d → X → ℝ} (i j : Fin d) {r : ℝ} (hr : 0 < r)
    {bound₁ bound₂ : X → ℝ} (hbound₁ : Integrable bound₁ μ) (hbound₂ : Integrable bound₂ μ)
    (hlTilde_meas : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ∈ Metric.ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ lTilde (v x + s * ψ i x + t * ψ j x) x) μ)
    (hlTilde_int : ∀ s ∈ Metric.ball (0 : ℝ) r,
      Integrable (fun x ↦ lTilde (v x + s * ψ i x) x) μ)
    (hderiv₁_meas : ∀ s ∈ Metric.ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x) μ)
    (hderiv₂_meas : AEStronglyMeasurable
      (fun x ↦ ψ i x * deriv (deriv (fun a ↦ lTilde a x)) (v x) * ψ j x) μ)
    (hdiff₁ : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ∈ Metric.ball (0 : ℝ) r,
      DifferentiableAt ℝ (fun a ↦ lTilde a x) (v x + s * ψ i x + t * ψ j x))
    (hdiff₂ : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r,
      DifferentiableAt ℝ (deriv (fun a ↦ lTilde a x)) (v x + s * ψ i x))
    (hdom₁ : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ∈ Metric.ball (0 : ℝ) r,
      |deriv (fun a ↦ lTilde a x) (v x + s * ψ i x + t * ψ j x) * ψ j x| ≤ bound₁ x)
    (hdom₂ : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r,
      |ψ i x * deriv (deriv (fun a ↦ lTilde a x)) (v x + s * ψ i x) * ψ j x| ≤ bound₂ x) :
    (∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ integralLoss (fun (u : X → ℝ) x ↦ lTilde (u x) x) μ
          (fun x ↦ v x + s * ψ i x + t * ψ j x))
        (∫ x, deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x ∂μ) 0) ∧
      Integrable (fun x ↦ ψ i x * deriv (deriv (fun a ↦ lTilde a x)) (v x) * ψ j x) μ ∧
      HasDerivAt (fun s : ℝ ↦ ∫ x, deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x ∂μ)
        (weightedHessianGram μ (fun x ↦ deriv (deriv (fun a ↦ lTilde a x)) (v x)) ψ i j) 0 := by
  have hball : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have hstage1 : ∀ s ∈ Metric.ball (0 : ℝ) r,
      Integrable (fun x ↦ deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x) μ ∧
      HasDerivAt (fun t : ℝ ↦ integralLoss (fun (u : X → ℝ) x ↦ lTilde (u x) x) μ
          (fun x ↦ v x + s * ψ i x + t * ψ j x))
        (∫ x, deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x ∂μ) 0 := by
    intro s hs
    let F : ℝ → X → ℝ := fun t x ↦ lTilde (v x + s * ψ i x + t * ψ j x) x
    let F' : ℝ → X → ℝ :=
      fun t x ↦ deriv (fun a ↦ lTilde a x) (v x + s * ψ i x + t * ψ j x) * ψ j x
    have hF0_int : Integrable (F 0) μ := by simpa [F] using hlTilde_int s hs
    have hF'0_meas : AEStronglyMeasurable (F' 0) μ := by simpa [F'] using hderiv₁_meas s hs
    have hbd : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖F' t x‖ ≤ bound₁ x :=
      hdom₁.mono fun x hx t ht ↦ by rw [Real.norm_eq_abs]; exact hx s hs t ht
    have hdf : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt (F · x) (F' t x) t :=
      hdiff₁.mono fun x hx t ht ↦ by
        have hlin : HasDerivAt (fun b : ℝ ↦ v x + s * ψ i x + b * ψ j x) (ψ j x) t := by
          simpa using ((hasDerivAt_id t).mul_const (ψ j x)).const_add (v x + s * ψ i x)
        exact (hx s hs t ht).hasDerivAt.comp t hlin
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
      (eventually_of_mem hball (hlTilde_meas s hs)) hF0_int hF'0_meas hbd hbound₁ hdf
    refine ⟨by simpa [F'] using key.1, ?_⟩
    simp_rw [integralLoss_apply]; simpa [F, F'] using key.2
  let G : ℝ → X → ℝ := fun s x ↦ deriv (fun a ↦ lTilde a x) (v x + s * ψ i x) * ψ j x
  let G' : ℝ → X → ℝ :=
    fun s x ↦ ψ i x * deriv (deriv (fun a ↦ lTilde a x)) (v x + s * ψ i x) * ψ j x
  have hG0_int : Integrable (G 0) μ := by
    simpa [G] using (hstage1 0 (Metric.mem_ball_self hr)).1
  have hG'0_meas : AEStronglyMeasurable (G' 0) μ := by simpa [G'] using hderiv₂_meas
  have hbd2 : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r, ‖G' s x‖ ≤ bound₂ x :=
    hdom₂.mono fun x hx s hs ↦ by rw [Real.norm_eq_abs]; exact hx s hs
  have hdf2 : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (G · x) (G' s x) s :=
    hdiff₂.mono fun x hx s hs ↦ by
      have hlin : HasDerivAt (fun b : ℝ ↦ v x + b * ψ i x) (ψ i x) s := by
        simpa using ((hasDerivAt_id s).mul_const (ψ i x)).const_add (v x)
      have h1 := ((hx s hs).hasDerivAt.comp s hlin).mul_const (ψ j x)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp [G']; ring)
  have key2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (eventually_of_mem hball hderiv₁_meas) hG0_int hG'0_meas hbd2 hbound₂ hdf2
  refine ⟨fun s hs ↦ (hstage1 s hs).2, by simpa [G'] using key2.1, ?_⟩
  rw [weightedHessianGram_apply]; simpa [G, G'] using key2.2

/-- Repaired cross-entropy Hessian Gram identity `∫ ψᵢ ψⱼ (1 / v²) ∂μ = ∫ ψᵢ ψⱼ (u / v²) ∂ν`. -/
theorem crossEntropyHessian_repaired_eq (ν : Measure X) {u : X → ℝ} (hu_meas : AEMeasurable u ν)
    (hu_nonneg : ∀ᵐ x ∂ν, 0 ≤ u x) {v : X → ℝ} (hv : ∀ᵐ x ∂ν, v x ≠ 0) (ψ : Fin d → X → ℝ)
    (i j : Fin d) (hint : Integrable (fun x ↦ ψ i x * ψ j x * (u x / (v x) ^ 2)) ν) :
    let μ : Measure X := ν.withDensity (fun x ↦ ENNReal.ofReal (u x))
    Integrable (fun x ↦ ψ i x * ψ j x * (1 / (v x) ^ 2)) μ ∧
      ∫ x, ψ i x * ψ j x * (1 / (v x) ^ 2) ∂μ = ∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν := by
  intro μ
  have hlt : ∀ᵐ x ∂ν, ENNReal.ofReal (u x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hae : (fun x ↦ (ENNReal.ofReal (u x)).toReal • (ψ i x * ψ j x * (1 / (v x) ^ 2))) =ᵐ[ν]
      fun x ↦ ψ i x * ψ j x * (u x / (v x) ^ 2) := by
    filter_upwards [hu_nonneg, hv] with x hx hvx
    have hvx2 : (v x) ^ 2 ≠ 0 := pow_ne_zero 2 hvx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]; field_simp
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hu_meas.ennreal_ofReal
    hlt).mpr (hint.congr hae.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hu_meas.ennreal_ofReal hlt]
  exact integral_congr_ae hae

/-- Dominated second directional derivative of `crossEntropyLoss` along `(ψ i, ψ j)` under bounded
relative perturbations `|ψ i x| ≤ c * v x`, `|ψ j x| ≤ c * v x`, yielding both the `dν` integral
`∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν` and the `dμ` integral
`∫ x, ψ i x * ψ j x * (1 / (v x) ^ 2) ∂μ`
(`weightedHessianGram μ (fun x ↦ 1 / (v x) ^ 2) ψ i j`). -/
theorem hasDerivAt_crossEntropyLoss_secondDeriv {ν : Measure X} {u v : X → ℝ}
    {ψ : Fin d → X → ℝ} (i j : Fin d) {c : ℝ} (hc : 0 ≤ c) (hu : Integrable u ν)
    (hv_meas : AEMeasurable v ν) (hψi_meas : AEMeasurable (ψ i) ν)
    (hψj_meas : AEMeasurable (ψ j) ν) (hu_nonneg : ∀ᵐ x ∂ν, 0 ≤ u x)
    (hv_pos : ∀ᵐ x ∂ν, 0 < v x) (hψi_dom : ∀ᵐ x ∂ν, |ψ i x| ≤ c * v x)
    (hψj_dom : ∀ᵐ x ∂ν, |ψ j x| ≤ c * v x)
    (hv_log : Integrable (fun x ↦ Real.log (v x) * u x) ν) :
    let μ : Measure X := ν.withDensity (fun x ↦ ENNReal.ofReal (u x))
    (∀ s ∈ Metric.ball (0 : ℝ) (1 / (2 * (c + 1))),
      HasDerivAt (fun t : ℝ ↦ crossEntropyLoss μ (fun x ↦ v x + s * ψ i x + t * ψ j x))
        (-∫ x, ψ j x * (u x / (v x + s * ψ i x)) ∂ν) 0) ∧
      Integrable (fun x ↦ ψ i x * ψ j x * (u x / (v x) ^ 2)) ν ∧
      Integrable (fun x ↦ ψ i x * ψ j x * (1 / (v x) ^ 2)) μ ∧
      HasDerivAt (fun s : ℝ ↦ -∫ x, ψ j x * (u x / (v x + s * ψ i x)) ∂ν)
        (∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν) 0 ∧
      ∫ x, ψ i x * ψ j x * (1 / (v x) ^ 2) ∂μ = ∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν ∧
      weightedHessianGram μ (fun x ↦ 1 / (v x) ^ 2) ψ i j =
        ∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν := by
  intro μ
  set r : ℝ := 1 / (2 * (c + 1))
  have hr_pos : 0 < r := div_pos one_pos (mul_pos two_pos (by linarith))
  have hbs : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) r,
      (1 / 2 : ℝ) * v x ≤ v x + s * ψ i x ∧ v x + s * ψ i x ≤ 2 * v x := by
    filter_upwards [hv_pos, hψi_dom] with x hvx hix s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hmul : |s * ψ i x| ≤ (1 / 2 : ℝ) * v x :=
      calc |s * ψ i x| = |s| * |ψ i x| := abs_mul s (ψ i x)
        _ ≤ r * (c * v x) := mul_le_mul hs.le hix (abs_nonneg _) hr_pos.le
        _ = (c / (2 * (c + 1))) * v x := by simp only [r]; ring
        _ ≤ (1 / 2 : ℝ) * v x := mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ (by linarith) two_pos).mpr (by linarith)) hvx.le
    exact ⟨by linarith [neg_abs_le (s * ψ i x)], by linarith [le_abs_self (s * ψ i x)]⟩
  have hG_int : ∀ s ∈ Metric.ball (0 : ℝ) r,
      Integrable (fun x ↦ ψ j x * (u x / (v x + s * ψ i x))) ν := fun s hs ↦ by
    refine (hu.norm.const_mul (2 * c)).mono'
      ((hψj_meas.mul (hu.aemeasurable.div
        (hv_meas.add (hψi_meas.const_mul s)))).aestronglyMeasurable) ?_
    filter_upwards [hbs, hv_pos, hu_nonneg, hψj_dom] with x hx hvx hux hjx
    have hden_le := (hx s hs).1; have hden_pos : 0 < v x + s * ψ i x := by linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hux, abs_of_pos hden_pos]
    calc |ψ j x| * (u x / (v x + s * ψ i x))
        ≤ (c * v x) * (u x / ((1 / 2 : ℝ) * v x)) := by gcongr
      _ = 2 * c * u x := by have := hvx.ne'; field_simp
  have hstage1 : ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ crossEntropyLoss μ (fun x ↦ v x + s * ψ i x + t * ψ j x))
        (-∫ x, ψ j x * (u x / (v x + s * ψ i x)) ∂ν) 0 := fun s hs ↦ by
    have hv_s_pos : ∀ᵐ x ∂ν, 0 < v x + s * ψ i x :=
      (hbs.and hv_pos).mono fun x ⟨hx, hvx⟩ ↦ by linarith [(hx s hs).1]
    have hdom_s : ∀ᵐ x ∂ν, |ψ j x| ≤ (2 * c) * (v x + s * ψ i x) :=
      (hbs.and hψj_dom).mono fun x ⟨hx, hjx⟩ ↦ by
        linarith [mul_le_mul_of_nonneg_left (hx s hs).1 hc]
    have hlog_diff :
        Integrable (fun x ↦ (Real.log (v x + s * ψ i x) - Real.log (v x)) * u x) ν := by
      refine (hu.norm.const_mul (Real.log 2)).mono'
        ((((hv_meas.add (hψi_meas.const_mul s)).log.sub hv_meas.log).mul
          hu.aemeasurable).aestronglyMeasurable) ?_
      filter_upwards [hbs, hv_pos, hu_nonneg] with x hx hvx hux
      obtain ⟨hlo, hhi⟩ := hx s hs
      have hden_pos : 0 < v x + s * ψ i x := by linarith
      have hq_pos : 0 < (v x + s * ψ i x) / v x := div_pos hden_pos hvx
      have hq_lo : (2 : ℝ)⁻¹ ≤ (v x + s * ψ i x) / v x :=
        (le_div_iff₀ hvx).mpr (by linarith)
      have hq_hi : (v x + s * ψ i x) / v x ≤ 2 := (div_le_iff₀ hvx).mpr hhi
      have habs_log : |Real.log (v x + s * ψ i x) - Real.log (v x)| ≤ Real.log 2 := by
        rw [← Real.log_div hden_pos.ne' hvx.ne']
        exact abs_le.mpr ⟨by simpa [Real.log_inv] using Real.log_le_log (by norm_num) hq_lo,
          Real.log_le_log hq_pos hq_hi⟩
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right habs_log (abs_nonneg _)
    have hv_s_log : Integrable (fun x ↦ Real.log (v x + s * ψ i x) * u x) ν :=
      (hv_log.add hlog_diff).congr (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
    exact hasDerivAt_crossEntropyLoss (mul_nonneg zero_le_two hc) hu.aemeasurable
      (hv_meas.add (hψi_meas.const_mul s)) hψj_meas hu_nonneg hv_s_pos hdom_s hv_s_log (hG_int s hs)
  let G : ℝ → X → ℝ := fun s x ↦ ψ j x * (u x / (v x + s * ψ i x))
  let G' : ℝ → X → ℝ := fun s x ↦ -(ψ i x * ψ j x * (u x / (v x + s * ψ i x) ^ 2))
  have hG0_int : Integrable (G 0) ν := by simpa [G] using hG_int 0 (Metric.mem_ball_self hr_pos)
  have hG_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (G s) ν := Eventually.of_forall fun s ↦
    (hψj_meas.mul (hu.aemeasurable.div (hv_meas.add (hψi_meas.const_mul s)))).aestronglyMeasurable
  have hG'0_meas : AEStronglyMeasurable (G' 0) ν := by
    have h0 : G' 0 = fun x ↦ -(ψ i x * ψ j x * (u x / (v x) ^ 2)) := by ext x; simp [G']
    rw [h0]
    exact ((hψi_meas.mul hψj_meas).mul
      (hu.aemeasurable.div (hv_meas.pow_const 2))).neg.aestronglyMeasurable
  have hG'_bd : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) r, ‖G' s x‖ ≤ (4 * c ^ 2) * ‖u x‖ := by
    filter_upwards [hbs, hv_pos, hu_nonneg, hψi_dom, hψj_dom] with x hx hvx hux hix hjx s hs
    have hden_le := (hx s hs).1; have hden_pos : 0 < v x + s * ψ i x := by linarith
    simp only [G', Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_pow, abs_of_nonneg hux,
      abs_of_pos hden_pos]
    calc |ψ i x| * |ψ j x| * (u x / (v x + s * ψ i x) ^ 2)
        ≤ (c * v x) * (c * v x) * (u x / ((1 / 2 : ℝ) * v x) ^ 2) := by gcongr
      _ = 4 * c ^ 2 * u x := by have := hvx.ne'; field_simp; ring
  have hG_diff : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (G · x) (G' s x) s := by
    filter_upwards [hbs, hv_pos] with x hx hvx s hs
    have hden_pos : 0 < v x + s * ψ i x := lt_of_lt_of_le (by linarith) (hx s hs).1
    have hlin : HasDerivAt (fun b : ℝ ↦ v x + b * ψ i x) (ψ i x) s := by
      simpa using ((hasDerivAt_id s).mul_const (ψ i x)).const_add (v x)
    have hinv := ((hasDerivAt_inv hden_pos.ne').comp s hlin).const_mul (ψ j x * u x)
    exact (hinv.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
      dsimp [G]; rw [div_eq_mul_inv, mul_assoc])).congr_deriv (by
      dsimp [G']; have := hden_pos.ne'; field_simp)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr_pos)
    hG_meas hG0_int hG'0_meas hG'_bd (hu.norm.const_mul (4 * c ^ 2)) hG_diff
  have hint_nu : Integrable (fun x ↦ ψ i x * ψ j x * (u x / (v x) ^ 2)) ν := by
    simpa [G'] using key.1.neg
  have hderiv2 : HasDerivAt (fun s : ℝ ↦ -∫ x, ψ j x * (u x / (v x + s * ψ i x)) ∂ν)
      (∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν) 0 := by
    have hkey2 : HasDerivAt (fun s : ℝ ↦ ∫ x, ψ j x * (u x / (v x + s * ψ i x)) ∂ν)
        (-(∫ x, ψ i x * ψ j x * (u x / (v x) ^ 2) ∂ν)) 0 := by
      simpa [G, G', integral_neg] using key.2
    exact (hkey2.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (neg_neg _)
  obtain ⟨hint_mu, heq_mu⟩ := crossEntropyHessian_repaired_eq ν hu.aemeasurable hu_nonneg
    (hv_pos.mono fun _ h ↦ h.ne') ψ i j hint_nu
  have hw_eq : weightedHessianGram μ (fun x ↦ 1 / (v x) ^ 2) ψ i j =
      ∫ x, ψ i x * ψ j x * (1 / (v x) ^ 2) ∂μ := by
    rw [weightedHessianGram_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  exact ⟨hstage1, hint_nu, hint_mu, hderiv2, heq_mu, hw_eq.trans heq_mu⟩
end WeightedHessianAndCrossEntropy

/-- Unit-mass probability-density counterexample on `Fin 2`: for target density `u = ![1/4, 3/4]`
(`∫ u ∂ν = 1`) and probability model `D θ = ![θ₀, 1 - θ₀]` at `θ₀ = !₂[1/2]` (`∫ D θ₀ ∂ν = 1`),
the cross-entropy Hessian entry and valid integrals (`u / v² ∂ν` and `1 / v² ∂μ`) equal `4`,
whereas the printed `dμ` integral `∫ u / v² ∂μ` equals `5 / 2 ≠ 4`. -/
theorem crossEntropyHessian_dmu_counterexample :
    let ν : Measure (Fin 2) := Measure.count; let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let μ : Measure (Fin 2) := ν.withDensity (fun x ↦ ENNReal.ofReal (u x))
    let D : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ) := fun θ ↦ ![θ.ofLp 0, 1 - θ.ofLp 0]
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[1 / 2]
    let L : (Fin 2 → ℝ) → ℝ := crossEntropyLoss μ
    (∀ x : Fin 2, 0 < u x) ∧ ∫ x, u x ∂ν = 1 ∧
      (∀ x : Fin 2, 0 < D θ₀ x) ∧ ∫ x, D θ₀ x ∂ν = 1 ∧
      hessianOp L (D θ₀) (tangentGen D θ₀ 0) (tangentGen D θ₀ 0) = 4 ∧
      ∫ x, tangentGen D θ₀ 0 x * tangentGen D θ₀ 0 x * (u x / (D θ₀ x) ^ 2) ∂ν = 4 ∧
      ∫ x, tangentGen D θ₀ 0 x * tangentGen D θ₀ 0 x * (1 / (D θ₀ x) ^ 2) ∂μ = 4 ∧
      ∫ x, tangentGen D θ₀ 0 x * tangentGen D θ₀ 0 x * (u x / (D θ₀ x) ^ 2) ∂μ = 5 / 2 ∧
      ∫ x, tangentGen D θ₀ 0 x * tangentGen D θ₀ 0 x * (u x / (D θ₀ x) ^ 2) ∂μ ≠
        hessianOp L (D θ₀) (tangentGen D θ₀ 0) (tangentGen D θ₀ 0) := by
  intro ν u μ D θ₀ L
  have hint_count (f : Fin 2 → ℝ) : ∫ x, f x ∂ν = f 0 + f 1 := by
    rw [integral_fintype Integrable.of_finite]; simp [ν, Fin.sum_univ_two]
  have hint_mu (f : Fin 2 → ℝ) : ∫ x, f x ∂μ = (1 / 4 : ℝ) * f 0 + (3 / 4 : ℝ) * f 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hint_count]
    simp [show (ENNReal.ofReal (u 0)).toReal = 1 / 4 by norm_num [u],
      show (ENNReal.ofReal (u 1)).toReal = 3 / 4 by norm_num [u]]
  have hD0 (x : Fin 2) : D θ₀ x = 1 / 2 := by fin_cases x <;> norm_num [D, θ₀]
  have hgen : tangentGen D θ₀ 0 = ![1, -1] := by
    let v₀ : Fin 2 → ℝ := ![0, 1]
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 2 → ℝ) := (EuclideanSpace.proj 0).smulRight ![1, -1]
    have hDeq : D = fun θ ↦ v₀ + A θ := by
      ext θ x; fin_cases x <;> simp [D, v₀, A, sub_eq_add_neg]
    rw [hDeq, tangentGen_affine]; ext x; fin_cases x <;> simp [A, EuclideanSpace.basisFun_apply]
  let e : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.proj
  have hne (i : Fin 2) : e i (D θ₀) ≠ 0 := by simp [e, hD0]
  have hfderiv_ev : ∀ᶠ v : Fin 2 → ℝ in 𝓝 (D θ₀),
      fderiv ℝ L v = -((1 / 4 : ℝ) • ((v 0)⁻¹ • e 0) + (3 / 4 : ℝ) • ((v 1)⁻¹ • e 1)) := by
    filter_upwards [(e 0).continuous.continuousAt.tendsto.eventually_ne (hne 0),
      (e 1).continuous.continuousAt.tendsto.eventually_ne (hne 1)] with v hv0 hv1
    have hd (i : Fin 2) (hvi : e i v ≠ 0) :
        HasFDerivAt (fun w : Fin 2 → ℝ ↦ Real.log (w i)) ((v i)⁻¹ • e i) v :=
      HasDerivAt.comp_hasFDerivAt v (Real.hasDerivAt_log hvi) (e i).hasFDerivAt
    exact (((((hd 0 hv0).const_mul (1 / 4 : ℝ)).add
      ((hd 1 hv1).const_mul (3 / 4 : ℝ))).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [L, crossEntropyLoss_apply, hint_mu])).fderiv
  have hhess : hessianOp L (D θ₀) (tangentGen D θ₀ 0) (tangentGen D θ₀ 0) = 4 := by
    have hi (i : Fin 2) : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v i)⁻¹) (-(4 : ℝ) • e i) (D θ₀) :=
      (HasDerivAt.comp_hasFDerivAt (D θ₀) (hasDerivAt_inv (hne i))
        (e i).hasFDerivAt).congr_fderiv (by ext w; simp [e, hD0]; norm_num)
    have hd2 : HasFDerivAt
        (fun v : Fin 2 → ℝ ↦ -((1 / 4 : ℝ) • ((v 0)⁻¹ • e 0) + (3 / 4 : ℝ) • ((v 1)⁻¹ • e 1)))
        (-((1 / 4 : ℝ) • (-(4 : ℝ) • e 0).smulRight (e 0) +
          (3 / 4 : ℝ) • (-(4 : ℝ) • e 1).smulRight (e 1))) (D θ₀) :=
      ((((hi 0).smul_const (e 0)).const_smul (1 / 4 : ℝ)).add
        (((hi 1).smul_const (e 1)).const_smul (3 / 4 : ℝ))).neg
    rw [hessianOp_def, EventuallyEq.fderiv_eq hfderiv_ev, hd2.fderiv, hgen]; simp [e]; norm_num
  have h_dmu2 :
      ∫ x, tangentGen D θ₀ 0 x * tangentGen D θ₀ 0 x * (u x / (D θ₀ x) ^ 2) ∂μ = 5 / 2 := by
    rw [hint_mu, hgen]; norm_num [u, hD0]
  exact ⟨fun x ↦ by fin_cases x <;> norm_num [u], by rw [hint_count]; norm_num [u],
    fun x ↦ by rw [hD0 x]; norm_num, by rw [hint_count]; norm_num [hD0], hhess,
    by rw [hint_count, hgen]; norm_num [u, hD0],
    by rw [hint_mu, hgen]; norm_num [hD0], h_dmu2, by rw [h_dmu2, hhess]; norm_num⟩

section RegularizedNGD
variable {d : ℕ} {V W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V) (ψW : Fin d → W) (s ε : ℝ)
/-- Spectral-cutoff natural gradient descent step replacing `G†` by `spectralCutoffInv G ε`. -/
noncomputable def spectralCutoffNGDStep (θk : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θk - s • WithLp.toLp 2 (spectralCutoffInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp)
/-- Unapplied definitional unfolding of `spectralCutoffNGDStep`. -/
theorem spectralCutoffNGDStep_def : spectralCutoffNGDStep L D ψW s ε = fun θk ↦
    θk - s • WithLp.toLp 2 (spectralCutoffInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- Pointwise evaluation of `spectralCutoffNGDStep` at `θk`. -/
@[simp, grind =] theorem spectralCutoffNGDStep_apply (θk : EuclideanSpace ℝ (Fin d)) :
    spectralCutoffNGDStep L D ψW s ε θk =
    θk - s • WithLp.toLp 2 (spectralCutoffInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- At threshold `ε = 0`, `spectralCutoffNGDStep` coincides with `natGradStep`. -/
theorem spectralCutoffNGDStep_zero_eq_natGradStep (θk : EuclideanSpace ℝ (Fin d)) :
    spectralCutoffNGDStep L D ψW s 0 θk = natGradStep L D ψW s θk := by
  rw [spectralCutoffNGDStep_apply, spectralCutoffInv_zero_of_posSemidef (posSemidef_gram ℝ ψW),
    natGradStep_def, natGradDir_def]
/-- Tikhonov (spectral-shift) regularized natural gradient step using `(G + ε • 1)⁻¹`. -/
noncomputable def tikhonovNGDStep (θk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θk - s • WithLp.toLp 2 (tikhonovInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp)
/-- Unapplied definitional unfolding of `tikhonovNGDStep`. -/
theorem tikhonovNGDStep_def : tikhonovNGDStep L D ψW s ε = fun θk ↦
    θk - s • WithLp.toLp 2 (tikhonovInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- Pointwise evaluation of `tikhonovNGDStep` at `θk`. -/
@[simp, grind =] theorem tikhonovNGDStep_apply (θk : EuclideanSpace ℝ (Fin d)) :
    tikhonovNGDStep L D ψW s ε θk =
      θk - s • WithLp.toLp 2 (tikhonovInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- For `0 < s` and `0 < ε`, `tikhonovNGDStep` uniquely minimizes the `(G + ε • 1)`-model. -/
theorem isMinOn_penalizedLoss_tikhonovNGDStep_iff {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (θk θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (penalizedLoss (paramLoss L D θk) (paramGrad L D θk)
        (fun x y ↦ (x - y).ofLp ⬝ᵥ ((gram ℝ ψW + ε • 1) *ᵥ (x - y).ofLp)) s θk)
        univ θ ↔ θ = tikhonovNGDStep L D ψW s ε θk := by
  rw [isMinOn_penalizedLoss_posDef_iff (posDef_add_smul_one (posSemidef_gram ℝ ψW) hε) _ _ hs,
    tikhonovNGDStep_apply, tikhonovInv_def]
/-- Zero-damping limit `tikhonovNGDStep L D ψW s ε θk → natGradStep L D ψW s θk` (`ε → 0⁺`). -/
theorem tendsto_tikhonovNGDStep_nhdsWithin_zero [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θk : EuclideanSpace ℝ (Fin d)}
    {ψW : Fin d → W} (s : ℝ) (hL : DifferentiableAt ℝ L (D θk)) (hD : DifferentiableAt ℝ D θk)
    (hker : ∀ c, tangentCombine ψW c = 0 → ∑ i, c.ofLp i • tangentGen D θk i = 0) :
    Tendsto (fun ε : ℝ ↦ tikhonovNGDStep L D ψW s ε θk)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (natGradStep L D ψW s θk)) := by
  have hvec := tendsto_tikhonovInv_mulVec_of_mem_range (posSemidef_gram ℝ ψW)
    (paramGrad_mem_range_gram hL hD hker)
  have hφ : Continuous (fun v : Fin d → ℝ ↦ θk - s • (EuclideanSpace.equiv (Fin d) ℝ).symm v) :=
    continuous_const.sub ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.const_smul s)
  simpa [Function.comp_def, tikhonovNGDStep_apply, natGradStep_def, natGradDir_def,
    EuclideanSpace.equiv] using (hφ.tendsto _).comp hvec
/-- Ambient specialization (`ψW = tangentGen D θk`) of zero-damping Tikhonov convergence. -/
theorem tendsto_tikhonovNGDStep_self_nhdsWithin_zero
    {L : W → ℝ} {D : EuclideanSpace ℝ (Fin d) → W} {θk : EuclideanSpace ℝ (Fin d)} (s : ℝ)
    (hL : DifferentiableAt ℝ L (D θk)) (hD : DifferentiableAt ℝ D θk) :
    Tendsto (fun ε : ℝ ↦ tikhonovNGDStep L D (tangentGen D θk) s ε θk)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (natGradStep L D (tangentGen D θk) s θk)) :=
  tendsto_tikhonovNGDStep_nhdsWithin_zero s hL hD fun _ hc ↦ by rwa [tangentCombine_def] at hc
/-- High-damping asymptotics (`s ε / ε → c` as `ε → +∞`) recovering classical GD `θk - c • ∇L`. -/
theorem tendsto_tikhonovNGDStep_atTop {s : ℝ → ℝ} {c : ℝ}
    (hs : Tendsto (fun ε : ℝ ↦ s ε / ε) atTop (𝓝 c)) (θk : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ ↦ tikhonovNGDStep L D ψW (s ε) ε θk)
      atTop (𝓝 (θk - c • paramGrad L D θk)) := by
  let φ : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun M ↦ θk - (EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ (paramGrad L D θk).ofLp)
  have hmul : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ (paramGrad L D θk).ofLp) :=
    continuous_pi fun i ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hφ : Continuous φ :=
    continuous_const.sub ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hmul)
  have hlim := (hφ.tendsto (c • 1)).comp (tendsto_smul_tikhonovInv_atTop (gram ℝ ψW) hs)
  rw [show φ (c • 1) = θk - c • paramGrad L D θk by ext i; simp [φ, smul_mulVec]] at hlim
  exact hlim.congr fun ε ↦ by ext i; simp [φ, tikhonovNGDStep_apply, smul_mulVec]
/-- Spectrally floored natural gradient step replacing `G†` by `spectralFloorInv G ε`. -/
noncomputable def spectralFloorNGDStep (θk : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θk - s • WithLp.toLp 2 (spectralFloorInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp)
/-- Unapplied definitional unfolding of `spectralFloorNGDStep`. -/
theorem spectralFloorNGDStep_def : spectralFloorNGDStep L D ψW s ε = fun θk ↦
    θk - s • WithLp.toLp 2 (spectralFloorInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- Pointwise evaluation of `spectralFloorNGDStep` at `θk`. -/
@[simp, grind =] theorem spectralFloorNGDStep_apply (θk : EuclideanSpace ℝ (Fin d)) :
    spectralFloorNGDStep L D ψW s ε θk =
      θk - s • WithLp.toLp 2 (spectralFloorInv (gram ℝ ψW) ε *ᵥ (paramGrad L D θk).ofLp) := by rfl
/-- Orthogonal split of `spectralFloorNGDStep` into `spectralCutoffNGDStep` and `(≤ ε)`-GD. -/
theorem spectralFloorNGDStep_eq_cutoff_sub_lowProj (θk : EuclideanSpace ℝ (Fin d)) :
    let G := gram ℝ ψW; let g := paramGrad L D θk
    spectralFloorNGDStep L D ψW s ε θk = spectralCutoffNGDStep L D ψW s ε θk -
        (s * ε⁻¹) • (Module.End.pointSpectralSubspace G.toEuclideanLin (Iic ε)).starProjection g
      ∧ ⟪WithLp.toLp 2 (spectralCutoffInv G ε *ᵥ g.ofLp),
          WithLp.toLp 2 (spectralLowProj G ε *ᵥ g.ofLp)⟫_ℝ = 0 := by
  intro G g; have hGh : G.IsHermitian := isHermitian_gram ℝ ψW
  have hproj : WithLp.toLp 2 (spectralLowProj G ε *ᵥ g.ofLp) =
      (Module.End.pointSpectralSubspace G.toEuclideanLin (Iic ε)).starProjection g :=
    LinearMap.congr_fun (toEuclideanLin_spectralLowProj hGh ε) g
  refine ⟨by rw [← hproj, spectralFloorNGDStep_apply, spectralCutoffNGDStep_apply,
    spectralFloorInv_eq_add G ε, add_mulVec, smul_mulVec]; ext i
             simp [sub_eq_add_neg]; ring, ?_⟩
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ G) := G.finite_real_spectrum.continuousOn f
  have hprod : spectralLowProj G ε * spectralCutoffInv G ε = 0 := by
    rw [spectralLowProj_def, spectralCutoffInv_def,
      ← cfc_mul ((Iic ε).indicator 1) (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) G
        (hcont _) (hcont _),
      show (fun x : ℝ ↦ (Iic ε).indicator (1 : ℝ → ℝ) x * (if ε < x then x⁻¹ else 0)) = 0
        by ext x; by_cases hx : ε < x <;> simp [hx, not_le.mpr], cfc_zero ℝ G]
  have hsymm : (spectralLowProj G ε)ᵀ = spectralLowProj G ε := by
    rw [spectralLowProj_def, hGh.cfc_eq]
    simp [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_mulVec,
    ← mulVec_transpose, hsymm]
  change (spectralLowProj G ε *ᵥ (spectralCutoffInv G ε *ᵥ g.ofLp)) ⬝ᵥ g.ofLp = 0
  rw [mulVec_mulVec, hprod, zero_mulVec, zero_dotProduct]
end RegularizedNGD

/-! ### Natural Gradient in Function Space, Projections, and Functional Flows -/

/-- `tangentSpace D θ` is finite-dimensional as the span of `Fin d`-indexed generators. -/
scoped instance instFiniteDimensionalTangentSpace {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : EuclideanSpace ℝ (Fin d) → V) (θ : EuclideanSpace ℝ (Fin d)) :
    FiniteDimensional ℝ (tangentSpace D θ) := by
  rw [tangentSpace_def]; exact FiniteDimensional.span_of_finite ℝ (finite_range (tangentGen D θ))

section FunctionSpaceInner
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Riemannian gradient Riesz characterization of `manifoldGrad` on `tangentSpace D θk`. -/
theorem eq_manifoldGrad_iff {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V}
    {θk : EuclideanSpace ℝ (Fin d)} (hL : DifferentiableAt ℝ L (D θk))
    (hD : DifferentiableAt ℝ D θk) (g : V) :
    (g ∈ tangentSpace D θk ∧ ∀ w ∈ tangentSpace D θk, ⟪g, w⟫_ℝ = fderiv ℝ L (D θk) w) ↔
      g = manifoldGrad L D (tangentGen D θk) θk := by
  have hspan : tangentSpace D θk = tangentSpan (tangentGen D θk) := by
    rw [tangentSpace_def, tangentSpan_def]
  have hm : manifoldGrad L D (tangentGen D θk) θk = tangentCombine (tangentGen D θk)
      (WithLp.toLp 2 ((gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        fun i ↦ fderiv ℝ L (D θk) (tangentGen D θk i))) := by
    rw [manifoldGrad_self_eq_manifoldGradW, manifoldGradW_def, natGradDir_def,
      funext fun i ↦ paramGrad_apply hL hD i]
  refine ⟨fun ⟨hg_mem, hg_in⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hspan] at hg_mem hg_in; rw [hm]
    exact eq_tangentCombine_covariancePseudoInverse_of_inner_eq _ _ hg_mem hg_in
  · subst h; refine ⟨manifoldGrad_mem_tangentSpace L D (tangentGen D θk) θk, fun w hw ↦ ?_⟩
    rw [hspan] at hw; rw [hm]; exact inner_tangentCombine_covariancePseudoInverse_eq _ _ hw
/-- Both `paramRetraction` and `tangentRetraction` yield `D (natGradStep ...)` for any `G`. -/
theorem tangentRetraction_natGrad_eq (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (s : ℝ) (θk : EuclideanSpace ℝ (Fin d)) :
    paramRetraction D θk (-s • natGradDir (tangentGen D θk) (paramGrad L D θk)) =
        D (natGradStep L D (tangentGen D θk) s θk) ∧
      tangentRetraction D θk (-s • manifoldGrad L D (tangentGen D θk) θk) =
        D (natGradStep L D (tangentGen D θk) s θk) := by
  refine ⟨by rw [paramRetraction_apply, natGradStep_def, neg_smul, sub_eq_add_neg], ?_⟩
  set ψ := tangentGen D θk; set G := gram ℝ ψ
  have hcomb : -s • manifoldGrad L D ψ θk =
      tangentCombine ψ (-s • natGradDir ψ (paramGrad L D θk)) := by
    rw [manifoldGrad_self_eq_manifoldGradW, manifoldGradW_def, tangentCombine_smul]
  have hortho (c : EuclideanSpace ℝ (Fin d)) (hc : tangentCombine ψ c = 0) :
      c.ofLp ⬝ᵥ (-s • natGradDir ψ (paramGrad L D θk)).ofLp = 0 := by
    have hpen : G.covariancePseudoInverse =
        (G.covariancePseudoInverse * G.covariancePseudoInverse) * G := by
      rw [Matrix.mul_assoc, ← (commute_covariancePseudoInverse G).eq,
        ← Matrix.mul_assoc, covariancePseudoInverse_mul_self_mul]
    have hGdag_c : G.covariancePseudoInverse *ᵥ c.ofLp = 0 := by
      rw [hpen, ← mulVec_mulVec, (gram_mulVec_eq_zero_iff ψ c).mpr hc, mulVec_zero]
    have hGt : (G.covariancePseudoInverse)ᵀ = G.covariancePseudoInverse :=
      (posSemidef_covariancePseudoInverse G).isHermitian.eq
    have hvec : (-s • natGradDir ψ (paramGrad L D θk)).ofLp =
        (-s) • (G.covariancePseudoInverse *ᵥ (paramGrad L D θk).ofLp) := by
      rw [neg_smul, WithLp.ofLp_neg, WithLp.ofLp_smul, natGradDir_ofLp, neg_smul]
    rw [hvec, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, hGt, hGdag_c,
      zero_dotProduct, smul_zero]
  rw [hcomb, tangentRetraction_tangentCombine_eq_of_ortho_ker D θk _ hortho,
    natGradStep_def, neg_smul, sub_eq_add_neg]
/-- Equivalence of functional natural gradient flow and parameter ODE (`dim T_{v(t)} = d`). -/
theorem hasDerivAt_comp_eq_neg_manifoldGrad_iff {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V}
    {θ p : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hD : DifferentiableAt ℝ D (θ t))
    (hlin : LinearIndependent ℝ (tangentGen D (θ t))) (hθ : HasDerivAt θ (p t) t) :
    HasDerivAt (D ∘ θ) (-manifoldGrad L D (tangentGen D (θ t)) (θ t)) t ↔
      p t = -natGradDir (tangentGen D (θ t)) (paramGrad L D (θ t)) := by
  have hvel : HasDerivAt (D ∘ θ) (∑ i : Fin d, (p t).ofLp i • tangentGen D (θ t) i) t := by
    simpa [fderiv_eq_sum_tangentGen hD (p t)] using hD.hasFDerivAt.comp_hasDerivAt t hθ
  have hneg_m : -manifoldGrad L D (tangentGen D (θ t)) (θ t) =
      ∑ i : Fin d, (-natGradDir (tangentGen D (θ t)) (paramGrad L D (θ t))).ofLp i •
        tangentGen D (θ t) i := by
    rw [manifoldGrad_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [neg_smul]
  refine ⟨fun hflow ↦ ?_, fun hp ↦ by rw [hneg_m, ← hp]; exact hvel⟩
  have heq := (hvel.unique hflow).trans hneg_m
  apply (WithLp.ofLp_injective 2); ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin
    (fun j ↦ (p t).ofLp j - (-natGradDir (tangentGen D (θ t)) (paramGrad L D (θ t))).ofLp j)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]) i)
end FunctionSpaceInner

section SubspaceProjection
variable {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- Subspace projection of `manifoldGradW` and `manifoldGrad` under `ι : W →L[ℝ] V`. -/
theorem manifoldGradW_eq_starProjection_riesz (ι : W →L[ℝ] V) {L : V → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → V} {ψW : Fin d → W} {θ : EuclideanSpace ℝ (Fin d)}
    (hL : DifferentiableAt ℝ L (D θ)) (hD : DifferentiableAt ℝ D θ)
    (hψ : ∀ i : Fin d, ι (ψW i) = tangentGen D θ i) :
    let gradW : W := (InnerProductSpace.toDual ℝ W).symm ((fderiv ℝ L (D θ)).comp ι)
    (∀ w : W, ⟪gradW, w⟫_ℝ = fderiv ℝ L (D θ) (ι w)) ∧
      (∀ vW : W, D θ = ι vW → gradW = hilbertGrad (L ∘ ι) vW) ∧
      manifoldGradW ψW (paramGrad L D θ) = (tangentSpan ψW).starProjection gradW ∧
      ι (manifoldGradW ψW (paramGrad L D θ)) = manifoldGrad L D ψW θ := by
  intro gradW
  have hinner (w : W) : ⟪gradW, w⟫_ℝ = fderiv ℝ L (D θ) (ι w) := by
    dsimp [gradW]; rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hcomp (vW : W) (hvW : D θ = ι vW) : gradW = hilbertGrad (L ∘ ι) vW := by
    dsimp [gradW]
    rw [hvW, hilbertGrad_def, fderiv_comp vW (hvW ▸ hL) ι.differentiableAt, ι.hasFDerivAt.fderiv]
  have hg : (paramGrad L D θ).ofLp = innerVec ψW gradW := by
    ext i; rw [paramGrad_apply hL hD i, ← hψ i, ← hinner (ψW i), real_inner_comm, innerVec_apply]
  refine ⟨hinner, hcomp, by rw [manifoldGradW_def, natGradDir_def, hg,
    tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection], ?_⟩
  rw [manifoldGradW_def, tangentCombine_def, manifoldGrad_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hψ i]
/-- Dirac–Frenkel projected gradient flow in `W` under `ι : W →L[ℝ] V`. -/
theorem natGradFlowW_iff_starProjection (ι : W →L[ℝ] V) {L : V → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ψW : ℝ → Fin d → W} {vW : ℝ → W} {t : ℝ} (hL : DifferentiableAt ℝ L (D (θ t)))
    (hD : DifferentiableAt ℝ D (θ t)) (hψ : ∀ i : Fin d, ι (ψW t i) = tangentGen D (θ t) i) :
    let gradW : W := (InnerProductSpace.toDual ℝ W).symm ((fderiv ℝ L (D (θ t))).comp ι)
    HasDerivAt vW (-manifoldGradW (ψW t) (paramGrad L D (θ t))) t ↔
      HasDerivAt vW (-(tangentSpan (ψW t)).starProjection gradW) t := by
  intro gradW; rw [(manifoldGradW_eq_starProjection_riesz ι hL hD hψ).2.2.1]
end SubspaceProjection

section HilbertProjection
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- On a Hilbert space, `manifoldGrad` projects `hilbertGrad L (D θ)` onto `tangentSpace D θ`. -/
theorem manifoldGrad_eq_starProjection_hilbertGrad {L : W → ℝ} {D : EuclideanSpace ℝ (Fin d) → W}
    {θ : EuclideanSpace ℝ (Fin d)} (hL : DifferentiableAt ℝ L (D θ))
    (hD : DifferentiableAt ℝ D θ) :
    manifoldGrad L D (tangentGen D θ) θ =
      (tangentSpace D θ).starProjection (hilbertGrad L (D θ)) := by
  obtain ⟨-, -, hproj, hmap⟩ := manifoldGradW_eq_starProjection_riesz
    (ContinuousLinearMap.id ℝ W) hL hD (fun _ ↦ rfl)
  have hspan : tangentSpan (tangentGen D θ) = tangentSpace D θ := by
    rw [tangentSpan_def, tangentSpace_def]
  rw [← hmap, ContinuousLinearMap.id_apply, hproj, ContinuousLinearMap.comp_id, ← hilbertGrad_def]
  congr!
private lemma hasFDerivAt_ellipticQuad (u v : W) :
    let L : W → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ - ⟪u, x⟫_ℝ
    (∀ x : W, L x = (1 / 2 : ℝ) * ‖x - u‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2) ∧
      HasFDerivAt L (InnerProductSpace.toDual ℝ W (v - u)) v := by
  intro L
  have hdiff_eq (x : W) : L x = (1 / 2 : ℝ) * ‖x - u‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    dsimp [L]; rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm u x]; ring
  have hnsq := (((hasFDerivAt_id v).sub_const u).norm_sq.const_mul (1 / 2 : ℝ)).sub_const
    ((1 / 2 : ℝ) * ‖u‖ ^ 2)
  exact ⟨hdiff_eq, (hnsq.congr_of_eventuallyEq
    (Eventually.of_forall hdiff_eq)).congr_fderiv (by ext w; simp)⟩
/-- For `L v = (1 / 2) * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ`, `-manifoldGrad` projects `u - D θk` onto `T_k`. -/
theorem neg_manifoldGrad_ellipticQuad_eq_starProjection (u : W) {D : EuclideanSpace ℝ (Fin d) → W}
    {θk : EuclideanSpace ℝ (Fin d)} (hD : DifferentiableAt ℝ D θk) :
    let L : W → ℝ := fun v ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ;
    -manifoldGrad L D (tangentGen D θk) θk = (tangentSpace D θk).starProjection (u - D θk) := by
  intro L; have hfL := (hasFDerivAt_ellipticQuad u (D θk)).2
  have hgrad : hilbertGrad L (D θk) = D θk - u := by
    rw [hilbertGrad_def, hfL.fderiv, LinearIsometryEquiv.symm_apply_apply]
  rw [manifoldGrad_eq_starProjection_hilbertGrad hfL.differentiableAt hD, hgrad, ← map_neg]
  rw [neg_sub]
/-- One-step exact NGD convergence (`s = 1`) on continuous linear `D` for elliptic quadratics. -/
theorem natGradStep_ellipticQuad_linear_one (u : W) (D : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    let L : W → ℝ := fun v ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ
    have : FiniteDimensional ℝ (LinearMap.range D.toLinearMap) :=
      LinearMap.finiteDimensional_range D.toLinearMap
    D (natGradStep L D (tangentGen D θ₀) 1 θ₀) =
        (LinearMap.range D.toLinearMap).starProjection u ∧
      IsMinOn L (modelClass D) (D (natGradStep L D (tangentGen D θ₀) 1 θ₀)) := by
  intro L _
  have hDc (c : EuclideanSpace ℝ (Fin d)) : D c = ∑ i : Fin d, c.ofLp i • tangentGen D θ₀ i := by
    simpa [(D.hasFDerivAt (x := θ₀)).fderiv] using
      fderiv_eq_sum_tangentGen (D.differentiableAt (x := θ₀)) c
  have hspan : tangentSpace D θ₀ = LinearMap.range D.toLinearMap := by
    rw [tangentSpace_def]; apply le_antisymm
    · rw [span_le]; rintro _ ⟨i, rfl⟩
      exact ⟨_, by rw [tangentGen_apply, D.hasFDerivAt.fderiv]; rfl⟩
    · rintro _ ⟨c, rfl⟩; change D c ∈ _; rw [hDc c]
      exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hstep : D (natGradStep L D (tangentGen D θ₀) 1 θ₀) =
      (LinearMap.range D.toLinearMap).starProjection u := by
    rw [natGradStep_def, one_smul, map_sub, hDc (natGradDir _ _), ← manifoldGrad_def,
      sub_eq_add_neg, neg_manifoldGrad_ellipticQuad_eq_starProjection u D.differentiableAt]
    have hP : (tangentSpace D θ₀).starProjection (u - D θ₀) =
        (LinearMap.range D.toLinearMap).starProjection (u - D θ₀) := by congr!
    have hmem0 : D θ₀ ∈ LinearMap.range D.toLinearMap := ⟨θ₀, rfl⟩
    rw [hP, map_sub, starProjection_eq_self_iff.mpr hmem0]; abel
  refine ⟨hstep, ?_⟩
  rw [hstep]; intro v hv; obtain ⟨θ, rfl⟩ := (mem_modelClass_iff D v).mp hv
  set P := (LinearMap.range D.toLinearMap).starProjection
  have horth : ⟪u - P u, P u - D θ⟫_ℝ = 0 := starProjection_inner_eq_zero u _
    ((LinearMap.range D.toLinearMap).sub_mem (starProjection_apply_mem _ u) ⟨θ, rfl⟩)
  have hpyth : ‖D θ - u‖ ^ 2 = ‖P u - u‖ ^ 2 + ‖P u - D θ‖ ^ 2 := by
    rw [norm_sub_rev (D θ) u, norm_sub_rev (P u) u,
      show u - D θ = (u - P u) + (P u - D θ) by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hdiff := (hasFDerivAt_ellipticQuad u u).1
  have h1 := hdiff (P u); have h2 := hdiff (D θ)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖P u - D θ‖ ^ 2 := by positivity
  change L (P u) ≤ L (D θ); dsimp only [L] at *; linarith
/-- Hilbert-space natural gradient flow and loss dissipation along `v` (`v t = D (θ t)`). -/
theorem natGradFlow_hilbert_iff_starProjection {L : W → ℝ} {D : EuclideanSpace ℝ (Fin d) → W}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {v : ℝ → W} {t : ℝ} (hvt : v t = D (θ t))
    (hL : DifferentiableAt ℝ L (D (θ t))) (hD : DifferentiableAt ℝ D (θ t)) :
    (HasDerivAt v (-manifoldGrad L D (tangentGen D (θ t)) (θ t)) t ↔
      HasDerivAt v (-(tangentSpace D (θ t)).starProjection (hilbertGrad L (v t))) t) ∧
      (HasDerivAt v (-manifoldGrad L D (tangentGen D (θ t)) (θ t)) t →
        HasDerivAt (L ∘ v)
          (-‖(tangentSpace D (θ t)).starProjection (hilbertGrad L (v t))‖ ^ 2) t) := by
  have hm : manifoldGrad L D (tangentGen D (θ t)) (θ t) =
      (tangentSpace D (θ t)).starProjection (hilbertGrad L (v t)) := by
    rw [hvt]; exact manifoldGrad_eq_starProjection_hilbertGrad hL hD
  refine ⟨by rw [hm], fun hv ↦ ?_⟩
  rw [hm] at hv; have hcomp := (hvt.symm ▸ hL).hasFDerivAt.comp_hasDerivAt t hv
  set P := (tangentSpace D (θ t)).starProjection; set g := hilbertGrad L (v t)
  have horth := starProjection_inner_eq_zero g (P g) (starProjection_apply_mem _ g)
  rw [inner_sub_left, sub_eq_zero] at horth
  rwa [show fderiv ℝ L (v t) (-P g) = -‖P g‖ ^ 2 by
    rw [map_neg, ← inner_hilbertGrad_left]; change -⟪g, P g⟫_ℝ = -‖P g‖ ^ 2
    rw [horth, real_inner_self_eq_norm_sq]] at hcomp
end HilbertProjection

/-- Galerkin projection characterization of Hessian-metric NGD: for `ι : W ≃L[ℝ] V` with
`⟪w₁, w₂⟫_W = ⟪H_op (ι w₁), ι w₂⟫_V`, `-manifoldGrad L D ψW θ` equals the `H_op`-Galerkin
projection of `-H_op.symm (hilbertGrad L (D θ))` onto `tangentSpace D θ`. -/
theorem hessianMetric_manifoldGrad_eq_galerkin_newton {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ι : W ≃L[ℝ] V) (H_op : V ≃L[ℝ] V) (hinner : ∀ w₁ w₂ : W, ⟪w₁, w₂⟫_ℝ = ⟪H_op (ι w₁), ι w₂⟫_ℝ)
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {ψW : Fin d → W}
    {θ : EuclideanSpace ℝ (Fin d)} (hL : DifferentiableAt ℝ L (D θ))
    (hD : DifferentiableAt ℝ D θ) (hψ : ∀ i : Fin d, ι (ψW i) = tangentGen D θ i) :
    let gradW : W := (InnerProductSpace.toDual ℝ W).symm ((fderiv ℝ L (D θ)).comp (ι : W →L[ℝ] V))
    gradW = ι.symm (H_op.symm (hilbertGrad L (D θ))) ∧
      -manifoldGrad L D ψW θ =
        -ι ((tangentSpan ψW).starProjection (ι.symm (H_op.symm (hilbertGrad L (D θ))))) ∧
      ∀ w ∈ tangentSpace D θ,
        ⟪H_op (manifoldGrad L D ψW θ), w⟫_ℝ = ⟪hilbertGrad L (D θ), w⟫_ℝ := by
  intro gradW
  obtain ⟨hGW, -, hproj, hmap⟩ := manifoldGradW_eq_starProjection_riesz (ι : W →L[ℝ] V) hL hD hψ
  have hRiesz : gradW = ι.symm (H_op.symm (hilbertGrad L (D θ))) := by
    apply ext_inner_right ℝ; intro w
    rw [hGW w, hinner, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, inner_hilbertGrad_left]; rfl
  have hm : manifoldGrad L D ψW θ =
      ι ((tangentSpan ψW).starProjection (ι.symm (H_op.symm (hilbertGrad L (D θ))))) := by
    dsimp only [gradW] at hRiesz; rw [← hmap, hproj, hRiesz]; rfl
  refine ⟨hRiesz, neg_inj.mpr hm, fun w hw ↦ ?_⟩
  rw [tangentSpace_def, mem_span_range_iff_exists_fun ℝ] at hw; obtain ⟨c, rfl⟩ := hw
  set z := ι.symm (H_op.symm (hilbertGrad L (D θ)))
  have horth := starProjection_inner_eq_zero z _
    (tangentCombine_mem_tangentSpan ψW (WithLp.toLp 2 c))
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [hm, show (∑ i : Fin d, c i • tangentGen D θ i) = ι (tangentCombine ψW (WithLp.toLp 2 c)) by
    simp [tangentCombine_def, map_sum, map_smul, hψ],
    ← hinner, ← horth, hinner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end Papers.arxiv_2604_15554

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.CurvatureRecovery
public import Papers.arxiv_2601_17166.OrnsteinUhlenbeck
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Formal Counterexamples to Source Statement Discrepancies (`arXiv:2601.17166v1`)

This module records compiling counterexamples on the genuine Ornstein–Uhlenbeck diffusion system
`(OUSpace n, ouMeasure n, ouDiffusionSemigroup n, ouFirstOrderDiffusionCalculus n)` (`n : ℕ`)
for the four mathematical sign and regularity discrepancies in
`main.tex` (`arXiv:2601.17166v1`):

1. **`bakryEmeryRicci_sign_counterexample`** (`\eqref{eq:Bochner-BE}`, Theorem 4.6
   `\label{thm:recover-curvature}`, `\eqref{eq:Bochner-weighted}`): on `OUSpace n` with Gaussian
   density `ρ(x) = c exp(-‖x‖²/2)`, `Ric_g = 0` and `∇² log ρ = -g`, so `Ric_{-log ρ} = +g`
   balances `Γ_2(f)(x) = 1 = ‖∇² f‖²_{HS, g} + Ric_{-log ρ}(∇f, ∇f)` for `f(y) = ⟨e₀, y⟩`, whereas
   `‖∇² f‖²_{HS, g} + (Ric_g + ∇² log ρ)(∇f, ∇f) = -1 ≠ 1`.
2. **`intrinsic_koszul_sign_counterexample`** (`\eqref{eq:Koszul-Gamma-4p5}`,
   `\eqref{eq:Koszul-Gamma}`): on `OUSpace 0 = ℝ²` at `x = 0` with `f(y) = y₀`, `g(y) = y₀ y₁`,
   `h(y) = y₁`, the inner product `⟨∇_{∇f} ∇g, ∇h⟩` equals `1`, matching the repaired identity
   `(1/2) (Γ(f, Γ(g, h)) + Γ(h, Γ(f, g)) - Γ(g, Γ(f, h))) = 1`, whereas the source formula
   `(1/2) (Γ(f, Γ(g, h)) + Γ(g, Γ(f, h)) - Γ(h, Γ(f, g)))` evaluates to `0 ≠ 1`.
3. **`measurable_bijection_not_continuous_counterexample`**
   (`subsec:information-equivalence`, Corollary 4.11 `\label{cor:4.11}`): swapping `0` and `e₀` on
   `OUSpace 0` gives a measurable, `ouMeasure 0`-preserving bijection conjugating
   `ouSemigroup 0 t` a.e. for all `t ≥ 0` and all bounded measurable functions, yet discontinuous
   at `0` (hence not a diffeomorphism or isometry).
4. **`id_identity_sign_counterexample`** (`\eqref{eq:ID-identity}`, Section 2.5): for
   `E = {x : OUSpace 0 | 0 ≤ x₀}` and `u_t = P_t 1_E`, at `t₀ = 1` the time derivative
   `(d/dt) H(B | Y_t)` equals `+ ∫ Γ(u₁) / (u₁ (1 - u₁)) dμ > 0`, whereas the source right-hand
   side `- ∫ Γ(u₁) / (u₁ (1 - u₁)) dμ` is strictly negative.
-/

public section

open Bundle Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped Bundle ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold NNReal
  RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Sign of the weighted Bakry–Émery Ricci tensor (`thm:recover-curvature`) -/

section BakryEmerySignDiscrepancy

private lemma recoveredMetric_ou_toRiemannianMetric (n : ℕ) :
    (recoveredMetric (ouFirstOrderDiffusionCalculus n)
        (ouHasPosDefCometric n)).toRiemannianMetric =
      (riemannianMetricVectorSpace (OUSpace n)).toRiemannianMetric := by
  have hinner :
      (recoveredMetric (ouFirstOrderDiffusionCalculus n)
          (ouHasPosDefCometric n)).toRiemannianMetric.inner =
        (riemannianMetricVectorSpace (OUSpace n)).toRiemannianMetric.inner := by
    funext x
    ext v w
    exact (recoveredMetric_ou_inner n x v w).trans
      (TauCeti.Manifold.inner_tangentSpace_vectorSpace v w).symm
  rcases h₁ : (recoveredMetric (ouFirstOrderDiffusionCalculus n)
      (ouHasPosDefCometric n)).toRiemannianMetric with ⟨i₁, s₁, p₁, c₁, b₁⟩
  rcases h₂ : (riemannianMetricVectorSpace (OUSpace n)).toRiemannianMetric with
    ⟨i₂, s₂, p₂, c₂, b₂⟩
  rw [h₁, h₂] at hinner
  subst hinner
  rfl

private lemma hessian_of_eq_mgradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [inst : RiemannianBundle (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric)
    {f : F → ℝ} {V : F → F}
    (hgrad : ∀ y, TauCeti.Manifold.mgradient 𝓘(ℝ, F) f y =
      (NormedSpace.fromTangentSpace y).symm (V y))
    {x : F} (hV : DifferentiableAt ℝ V x) (v w : TangentSpace 𝓘(ℝ, F) x) :
    TauCeti.Manifold.hessian 𝓘(ℝ, F) f x v w =
      inner ℝ (fderiv ℝ V x (NormedSpace.fromTangentSpace x v))
        (NormedSpace.fromTangentSpace x w) := by
  let V' : ∀ y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (V y)
  have hgrad_fun : TauCeti.Manifold.mgradient 𝓘(ℝ, F) f = V' := funext hgrad
  obtain ⟨_⟩ := inst
  dsimp only at hg
  subst hg
  rw [TauCeti.Manifold.hessian_def, hgrad_fun]
  have hV' : DifferentiableAt ℝ V' x := hV
  have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hV'
    (NormedSpace.fromTangentSpace x v)
  change (NormedSpace.fromTangentSpace x)
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F V' x)
        ((NormedSpace.fromTangentSpace x).symm ((NormedSpace.fromTangentSpace x) v))) =
      fderiv ℝ V' x (NormedSpace.fromTangentSpace x v) at hconn
  rw [ContinuousLinearEquiv.symm_apply_apply] at hconn
  have hfd : fderiv ℝ V' x = fderiv ℝ V x := rfl
  rw [hfd] at hconn
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, hconn]

private lemma ricciTensor_eq_zero_of_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [inst : RiemannianBundle (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric)
    (cov : CovariantDerivative 𝓘(ℝ, F) F (TangentSpace 𝓘(ℝ, F) : F → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov = CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) (x : F) :
    cov.ricciTensor x = 0 := by
  subst hcov
  obtain ⟨_⟩ := inst
  dsimp only at hg
  subst hg
  convert TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x

private lemma mgradient_log_recoveredMeasureDensity_ou (n : ℕ) (y : OUSpace n) :
    let C := ouFirstOrderDiffusionCalculus n
    let hpos := ouHasPosDefCometric n
    let _ : RiemannianBundle (fun z : OUSpace n ↦ TangentSpace 𝓘(ℝ, OUSpace n) z) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
        (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y =
      (NormedSpace.fromTangentSpace y).symm (-y) := by
  intro C hpos instRec
  have hgm := recoveredMetric_ou_toRiemannianMetric n
  have hdiff : ∀ w : OUSpace n,
      ⟪NormedSpace.fromTangentSpace y (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
          (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y), w⟫_ℝ = ⟪-y, w⟫_ℝ := by
    intro w
    let u : OUSpace n → ℝ := fun z ↦ ⟪w, z⟫_ℝ
    have hu_sm : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ u :=
      contMDiff_iff_contDiff.mpr (InnerProductSpace.toDual ℝ (OUSpace n) w).contDiff
    have hu_cd : ContDiff ℝ 2 u := (contMDiff_iff_contDiff.mp hu_sm).of_le (by simp)
    have hgu : gradient u y = w := by
      have hfd : fderiv ℝ u y = InnerProductSpace.toDual ℝ (OUSpace n) w :=
        (InnerProductSpace.toDual ℝ (OUSpace n) w).fderiv
      rw [gradient, hfd, LinearIsometryEquiv.symm_apply_apply]
    have hgen := generator_eq_laplaceBeltrami_add_inner_log_density C hpos hu_sm y
    have hlap := TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_eq (F := OUSpace n) hgm
      ((hu_cd.gradient_right (m := 1) (by norm_num)).differentiable (by norm_num) y)
    have hmg := TauCeti.Manifold.mgradient_eq_gradient_of_eq (F := OUSpace n) hgm u y
    have hou : (ouDiffusionSemigroup n).generator u y = Δ u y - ⟪y, w⟫_ℝ := by
      rw [ouDiffusionSemigroup_generator, ouGenerator_apply, hgu]
    have hinner :
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
            (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y)
          ((NormedSpace.fromTangentSpace y).symm w) =
          ⟪NormedSpace.fromTangentSpace y (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
              (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y), w⟫_ℝ := by
      let gρ := TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
        (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y
      change (recoveredMetric C hpos).inner y gρ ((NormedSpace.fromTangentSpace y).symm w) = _
      rw [recoveredMetric_ou_inner n y gρ ((NormedSpace.fromTangentSpace y).symm w),
        ContinuousLinearEquiv.apply_symm_apply]
    have hmg_eq : TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) u y =
        (NormedSpace.fromTangentSpace y).symm w := by
      rw [hmg, hgu]
      rfl
    have hfin : Δ u y - ⟪y, w⟫_ℝ = Δ u y +
        ⟪NormedSpace.fromTangentSpace y (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n)
            (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) y), w⟫_ℝ := by
      rw [← hou, ← hlap, ← hinner, ← hmg_eq]
      exact hgen
    rw [inner_neg_left]; linarith
  apply (NormedSpace.fromTangentSpace y).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ext_inner_right ℝ hdiff

private lemma hessian_log_recoveredMeasureDensity_ou (n : ℕ) (x : OUSpace n)
    (v w : TangentSpace 𝓘(ℝ, OUSpace n) x) :
    let C := ouFirstOrderDiffusionCalculus n
    let hpos := ouHasPosDefCometric n
    let _ : RiemannianBundle (fun z : OUSpace n ↦ TangentSpace 𝓘(ℝ, OUSpace n) z) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n)
        (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) x v w =
      -⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  intro C hpos instRec
  have hgm := recoveredMetric_ou_toRiemannianMetric n
  have hfd : fderiv ℝ (fun y : OUSpace n ↦ -y) x = -ContinuousLinearMap.id ℝ (OUSpace n) :=
    (hasFDerivAt_id x).neg.fderiv
  rw [hessian_of_eq_mgradient hgm (V := fun y : OUSpace n ↦ -y)
    (fun y ↦ mgradient_log_recoveredMeasureDensity_ou n y) differentiableAt_id.neg v w,
    hfd, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left]

/-- **Counterexample for Discrepancy 1 (`thm:recover-curvature`, `\eqref{eq:Bochner-BE}`,
`\eqref{eq:Bochner-weighted}`):** on `OUSpace n` with Gaussian invariant measure, for the linear
function `f(y) = ⟨e₀, y⟩` at `x = 0`, `‖∇² f‖²_{HS, g} = 0`, `Ric_g = 0`, and `∇² log ρ(v, v) = -1`,
so `Ric_{-log ρ}(v, v) = +1 = Γ_2(f)(0)`, whereas the source formula `(Ric_g + ∇² log ρ)(v, v)`
yields `-1 ≠ 1`. -/
theorem bakryEmeryRicci_sign_counterexample (n : ℕ) :
    let C := ouFirstOrderDiffusionCalculus n
    let hpos := ouHasPosDefCometric n
    let e₀ : OUSpace n := EuclideanSpace.single 0 (1 : ℝ)
    let f : OUSpace n → ℝ := fun y ↦ ⟪e₀, y⟫_ℝ
    let x : OUSpace n := 0
    let _ : RiemannianBundle (fun y : OUSpace n ↦ TangentSpace 𝓘(ℝ, OUSpace n) y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, OUSpace n) x)
    ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f ∧
    TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x =
      (NormedSpace.fromTangentSpace x).symm e₀ ∧
    iteratedCarreDuChamp C f x = 1 ∧
    (∑ i, ∑ j, TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n) f x (b i) (b j) ^ 2) = 0 ∧
    (recoveredConnection C hpos).ricciTensor x
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = 0 ∧
    TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n)
        (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = -1 ∧
    TauCeti.Manifold.bakryEmeryRicci 𝓘(ℝ, OUSpace n)
        (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = 1 ∧
    (∑ i, ∑ j, TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n) f x (b i) (b j) ^ 2) +
      ((recoveredConnection C hpos).ricciTensor x
          (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) +
        TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n)
          (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x
          (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)) = -1 ∧
    (-1 : ℝ) ≠ 1 := by
  intro C hpos e₀ f x instRec instCD b
  have he₀_norm : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have hf_sm : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f :=
    contMDiff_iff_contDiff.mpr (InnerProductSpace.toDual ℝ (OUSpace n) e₀).contDiff
  have hf_grad : ∀ y : OUSpace n, gradient f y = e₀ := fun y ↦ by
    have hfd : fderiv ℝ f y = InnerProductSpace.toDual ℝ (OUSpace n) e₀ :=
      (InnerProductSpace.toDual ℝ (OUSpace n) e₀).fderiv
    rw [gradient, hfd, LinearIsometryEquiv.symm_apply_apply]
  have hgm := recoveredMetric_ou_toRiemannianMetric n
  have hmg_all (y : OUSpace n) : TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f y =
      (NormedSpace.fromTangentSpace y).symm e₀ := by
    have h1 := TauCeti.Manifold.mgradient_eq_gradient_of_eq (F := OUSpace n) hgm f y
    rw [hf_grad y] at h1
    apply (NormedSpace.fromTangentSpace y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h1
  have hmg := hmg_all x
  have hγ_const : C.gamma f f = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hf_grad y, he₀_norm]
  have hLf : (ouDiffusionSemigroup n).generator f = -f := funext fun y ↦ by
    rw [ouDiffusionSemigroup_generator, ouGenerator_apply]
    have hΔ : Δ f y = 0 := by
      rw [TauCeti.laplacian_eq_traceL]
      have hfd_fun : fderiv ℝ f = fun _ ↦ InnerProductSpace.toDual ℝ (OUSpace n) e₀ := funext
        fun z ↦ (InnerProductSpace.toDual ℝ (OUSpace n) e₀).fderiv
      rw [hfd_fun, fderiv_const_apply, map_zero]
    rw [hΔ, hf_grad y, zero_sub, real_inner_comm]
    rfl
  have hΓ2 : iteratedCarreDuChamp C f x = 1 := by
    rw [iteratedCarreDuChamp_apply, hγ_const, C.generator_const 1, Pi.zero_apply]
    rw [hLf, C.gamma_neg_right hf_sm hf_sm, Pi.neg_apply, hγ_const]
    norm_num
  have hhess_f :
      (∑ i, ∑ j, TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n) f x (b i) (b j) ^ 2) = 0 := by
    have hpt (u w : TangentSpace 𝓘(ℝ, OUSpace n) x) :
        TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n) f x u w = 0 := by
      rw [hessian_of_eq_mgradient hgm hmg_all (differentiableAt_const e₀) u w,
        fderiv_const_apply, zero_apply, inner_zero_left]
    simp [hpt]
  have hric : (recoveredConnection C hpos).ricciTensor x
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = 0 := by
    have hric_zero : (recoveredConnection C hpos).ricciTensor x = 0 :=
      ricciTensor_eq_zero_of_eq hgm (recoveredConnection C hpos)
        (recoveredConnection_def C hpos) x
    rw [hric_zero]
    simp
  have hhess_log : TauCeti.Manifold.hessian 𝓘(ℝ, OUSpace n)
      (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = -1 := by
    rw [hessian_log_recoveredMeasureDensity_ou n x, hmg, ContinuousLinearEquiv.apply_symm_apply,
      he₀_norm]
  have hBE : TauCeti.Manifold.bakryEmeryRicci 𝓘(ℝ, OUSpace n)
      (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace n) f x) = 1 := by
    rw [bakryEmeryRicci_neg_log_recoveredMeasureDensity_apply C hpos x, hric, hhess_log]
    norm_num
  refine ⟨hf_sm, hmg, hΓ2, hhess_f, hric, hhess_log, hBE, ?_, by norm_num⟩
  rw [hhess_f, hric, hhess_log]
  norm_num

end BakryEmerySignDiscrepancy

/-! ### 2. Sign/variable-ordering discrepancy in intrinsic Koszul identity (`eq:Koszul-Gamma`) -/

section IntrinsicKoszulDiscrepancy

/-- **Counterexample for Discrepancy 2 (`\eqref{eq:Koszul-Gamma-4p5}`, `\eqref{eq:Koszul-Gamma}`):**
on `OUSpace 0 = ℝ²` at `x = 0` with `f(y) = y₀`, `g(y) = y₀ y₁`, `h(y) = y₁`, the connection
inner product `⟨∇_{∇f} ∇g, ∇h⟩_g` equals `1`, matching
`(1/2) (Γ(f, Γ(g, h)) + Γ(h, Γ(f, g)) - Γ(g, Γ(f, h))) = 1`, while the source formula
`(1/2) (Γ(f, Γ(g, h)) + Γ(g, Γ(f, h)) - Γ(h, Γ(f, g)))` evaluates to `0 ≠ 1`. -/
theorem intrinsic_koszul_sign_counterexample :
    let C := ouFirstOrderDiffusionCalculus 0
    let hpos := ouHasPosDefCometric 0
    let f : OUSpace 0 → ℝ := fun y ↦ y 0
    let g : OUSpace 0 → ℝ := fun y ↦ y 0 * y 1
    let h : OUSpace 0 → ℝ := fun y ↦ y 1
    let _ : RiemannianBundle (fun y : OUSpace 0 ↦ TangentSpace 𝓘(ℝ, OUSpace 0) y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ f ∧
    ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ g ∧
    ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ h ∧
    inner ℝ ((recoveredConnection C hpos) (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace 0) g) 0
        (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace 0) f 0))
      (TauCeti.Manifold.mgradient 𝓘(ℝ, OUSpace 0) h 0) = 1 ∧
    (1 / 2 : ℝ) * (C.gamma f (C.gamma g h) 0 + C.gamma h (C.gamma f g) 0 -
      C.gamma g (C.gamma f h) 0) = 1 ∧
    (1 / 2 : ℝ) * (C.gamma f (C.gamma g h) 0 + C.gamma g (C.gamma f h) 0 -
      C.gamma h (C.gamma f g) 0) = 0 ∧
    (1 : ℝ) ≠ 0 := by
  intro C hpos f g h instRec
  let e₀ : OUSpace 0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : OUSpace 0 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hf_eq : f = fun y ↦ ⟪e₀, y⟫_ℝ := funext fun y ↦ by
    simp [f, e₀, EuclideanSpace.inner_single_left]
  have hh_eq : h = fun y ↦ ⟪e₁, y⟫_ℝ := funext fun y ↦ by
    simp [h, e₁, EuclideanSpace.inner_single_left]
  have hf_sm : ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ f := by
    rw [hf_eq]
    exact contMDiff_iff_contDiff.mpr (InnerProductSpace.toDual ℝ (OUSpace 0) e₀).contDiff
  have hh_sm : ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ h := by
    rw [hh_eq]
    exact contMDiff_iff_contDiff.mpr (InnerProductSpace.toDual ℝ (OUSpace 0) e₁).contDiff
  have hg_sm : ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ g := hf_sm.mul hh_sm
  have hgf (y : OUSpace 0) : gradient f y = e₀ := by
    have hfd : fderiv ℝ (fun z : OUSpace 0 ↦ ⟪e₀, z⟫_ℝ) y =
        InnerProductSpace.toDual ℝ (OUSpace 0) e₀ :=
      (InnerProductSpace.toDual ℝ (OUSpace 0) e₀).fderiv
    rw [hf_eq, gradient, hfd, LinearIsometryEquiv.symm_apply_apply]
  have hgh (y : OUSpace 0) : gradient h y = e₁ := by
    have hfd : fderiv ℝ (fun z : OUSpace 0 ↦ ⟪e₁, z⟫_ℝ) y =
        InnerProductSpace.toDual ℝ (OUSpace 0) e₁ :=
      (InnerProductSpace.toDual ℝ (OUSpace 0) e₁).fderiv
    rw [hh_eq, gradient, hfd, LinearIsometryEquiv.symm_apply_apply]
  have hgg (y : OUSpace 0) : gradient g y = y 1 • e₀ + y 0 • e₁ := by
    have hmul : g = f * h := rfl
    rw [hmul, gradient_mul_apply (contMDiff_iff_contDiff.mp hf_sm)
      (contMDiff_iff_contDiff.mp hh_sm) y, hgf y, hgh y, add_comm]
  have hfg : C.gamma f g = h := funext fun y ↦ by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgf y, hgg y, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    simp [h, e₀, e₁, EuclideanSpace.inner_single_left]
  have hfh : C.gamma f h = 0 := funext fun y ↦ by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgf y, hgh y]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hgh_γ : C.gamma g h = f := funext fun y ↦ by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgg y, hgh y, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    simp [f, e₀, e₁, EuclideanSpace.inner_single_left]
  have hf_f : C.gamma f f 0 = 1 := by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgf 0]
    simp [e₀]
  have hh_h : C.gamma h h 0 = 1 := by
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgh 0]
    simp [e₁]
  have hg_0 : C.gamma g 0 0 = 0 := by
    change C.gamma g (fun _ ↦ (0 : ℝ)) 0 = 0
    rw [C.gamma_const_right hg_sm 0]
    rfl
  have hkoszul := intrinsic_koszul_gamma C hpos hf_sm hg_sm hh_sm 0
  dsimp only at hkoszul
  rw [hgh_γ, hfg, hfh, hf_f, hh_h, hg_0] at hkoszul
  have htrue : (1 / 2 : ℝ) * (1 + 1 - 0) = 1 := by norm_num
  have hsrc : (1 / 2 : ℝ) * (C.gamma f (C.gamma g h) 0 + C.gamma g (C.gamma f h) 0 -
      C.gamma h (C.gamma f g) 0) = 0 := by
    rw [hgh_γ, hfg, hfh, hf_f, hh_h, hg_0]
    norm_num
  refine ⟨hf_sm, hg_sm, hh_sm, ?_, ?_, hsrc, one_ne_zero⟩
  · linarith
  · rw [hgh_γ, hfg, hfh, hf_f, hh_h, hg_0]; norm_num

end IntrinsicKoszulDiscrepancy

/-! ### 3. Measurable bijection vs. smooth diffeomorphism (`cor:4.11`) -/

section MeasurableBijectionDiscrepancy

private lemma nullSingletonClass_ouMeasure (n : ℕ) : NullSingletonClass (ouMeasure n) := by
  refine ⟨fun x ↦ ?_⟩
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hpi :
      NullSingletonClass (Measure.pi fun _ : Fin (n + 2) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    Measure.pi_nullSingletonClass (0 : Fin (n + 2))
  have hstd : (stdGaussian (OUSpace n)) {x} = 0 := by
    rw [← map_pi_eq_stdGaussian,
      Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable
        (measurableSet_singleton x)]
    have hpre :
        (WithLp.toLp 2 ⁻¹' ({x} : Set (OUSpace n))) = ({x.ofLp} : Set (Fin (n + 2) → ℝ)) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hy ↦ congrArg WithLp.ofLp hy, fun hy ↦ congrArg (WithLp.toLp 2) hy⟩
    rw [hpre]
    exact hpi.measure_singleton x.ofLp
  exact hstd

/-- **Counterexample for Discrepancy 3 (`subsec:information-equivalence`, Corollary 4.11):**
swapping `0` and `e₀` on `OUSpace 0` defines a measurable bijection `Φ : OUSpace 0 ≃ OUSpace 0`
which preserves `ouMeasure 0` and conjugates `(ouDiffusionSemigroup 0).semigroup t` a.e. for all
`t ≥ 0` and all bounded measurable functions, yet `Φ` is discontinuous at `0` (hence neither a
homeomorphism, smooth diffeomorphism, nor Riemannian isometry). -/
theorem measurable_bijection_not_continuous_counterexample :
    let P := ouDiffusionSemigroup 0
    let μ := ouMeasure 0
    let e₀ : OUSpace 0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let Φ : OUSpace 0 ≃ OUSpace 0 := Equiv.swap 0 e₀
    Function.Bijective Φ ∧ Measurable Φ ∧ Measurable Φ.symm ∧
    MeasurePreserving Φ μ μ ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : OUSpace 0 → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
      (fun x ↦ P.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ)) ∧
    ¬ Continuous Φ := by
  intro P μ e₀ Φ
  have _ : NullSingletonClass μ := nullSingletonClass_ouMeasure 0
  have he₀_ne : (0 : OUSpace 0) ≠ e₀ := by
    intro h
    have h0 := congrArg (fun z : OUSpace 0 ↦ ⟪e₀, z⟫_ℝ) h
    simp [e₀] at h0
  have hΦ_meas : Measurable Φ := by
    have hfun : (Φ : OUSpace 0 → OUSpace 0) =
        fun x ↦ if x = 0 then e₀ else if x = e₀ then 0 else x := by
      ext x
      by_cases hx0 : x = 0
      · subst hx0; simp [Φ]
      · by_cases hxe : x = e₀
        · subst hxe; simp [Φ, hx0]
        · simp [Φ, Equiv.swap_apply_of_ne_of_ne hx0 hxe, hx0, hxe]
    rw [hfun]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton e₀) measurable_const measurable_id)
  have hΦ_symm_meas : Measurable Φ.symm := by
    have hsymm : (Φ.symm : OUSpace 0 → OUSpace 0) = Φ := by
      ext x; simp [Φ, Equiv.symm_swap]
    rw [hsymm]
    exact hΦ_meas
  have hΦ_ae_id : (Φ : OUSpace 0 → OUSpace 0) =ᵐ[μ] id := by
    have hnull : μ ({0, e₀} : Set (OUSpace 0)) = 0 :=
      Set.Finite.measure_zero (by simp) μ
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  have hmp : MeasurePreserving Φ μ μ := by
    refine ⟨hΦ_meas, ?_⟩
    rw [Measure.map_congr hΦ_ae_id, Measure.map_id]
  have hconj : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : OUSpace 0 → ℝ}, Measurable f →
      (∃ B : ℝ, ∀ y, |f y| ≤ B) →
      (fun x ↦ P.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ) := by
    intro t ht f hf _
    have hLHS : (fun x ↦ P.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t f := by
      filter_upwards [hΦ_ae_id] with x hx
      dsimp only [id_eq] at hx
      rw [hx]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hRHS : P.semigroup 0 (f ∘ Φ) =ᵐ[μ] P.semigroup 0 f := by
        dsimp only [P]
        simp only [ouDiffusionSemigroup_semigroup, ouSemigroup_zero]
        filter_upwards [hΦ_ae_id] with x hx
        dsimp only [Function.comp_apply, id_eq] at hx ⊢
        rw [hx]
      exact hLHS.trans hRHS.symm
    · have hb_pos : 0 < Real.sqrt (1 - Real.exp (-2 * t)) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      have hRHS : P.semigroup t (f ∘ Φ) = P.semigroup t f := funext fun x ↦ by
        dsimp only [P]
        rw [ouDiffusionSemigroup_semigroup, ouSemigroup_apply, ouSemigroup_apply]
        let T : OUSpace 0 → OUSpace 0 :=
          fun y ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y
        have hT_inj : Function.Injective T := fun y₁ y₂ hy ↦ by
          dsimp only [T] at hy
          exact smul_right_injective (OUSpace 0) hb_pos.ne' (add_left_cancel hy)
        have hfin : (T ⁻¹' ({0, e₀} : Set (OUSpace 0))).Finite :=
          (Set.toFinite ({0, e₀} : Set (OUSpace 0))).preimage hT_inj.injOn
        have hnull : μ (T ⁻¹' ({0, e₀} : Set (OUSpace 0))) = 0 := hfin.measure_zero μ
        refine integral_congr_ae ?_
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun y hy ↦ ?_) hnull
        by_contra hnot
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hnot
        exact hy (congrArg f (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2))
      exact hLHS.trans (hRHS ▸ EventuallyEq.rfl)
  have hnot_cont : ¬ Continuous Φ := by
    intro hc
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ • e₀) atTop (𝓝 (0 : OUSpace 0)) := by
      simpa using h0.smul (tendsto_const_nhds (x := e₀))
    have hlim1 : Tendsto (fun k : ℕ ↦ Φ (((k : ℝ) + 2)⁻¹ • e₀)) atTop (𝓝 (Φ 0)) :=
      (hc.continuousAt (x := 0)).tendsto.comp hlim_seq
    have hlim2 : Tendsto (fun k : ℕ ↦ Φ (((k : ℝ) + 2)⁻¹ • e₀)) atTop (𝓝 (0 : OUSpace 0)) := by
      have hseq : ∀ k : ℕ, Φ (((k : ℝ) + 2)⁻¹ • e₀) = ((k : ℝ) + 2)⁻¹ • e₀ := fun k ↦ by
        have hne0 : ((k : ℝ) + 2)⁻¹ • e₀ ≠ 0 := by
          intro h0'
          rcases smul_eq_zero.mp h0' with hinv | he
          · exact absurd hinv (inv_ne_zero (by positivity))
          · exact he₀_ne he.symm
        have hnee : ((k : ℝ) + 2)⁻¹ • e₀ ≠ e₀ := by
          intro he
          have hk := congrArg (fun z : OUSpace 0 ↦ ⟪e₀, z⟫_ℝ) he
          rw [real_inner_smul_right, show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], mul_one] at hk
          have hlt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          exact hlt.ne hk
        exact Equiv.swap_apply_of_ne_of_ne hne0 hnee
      simp_rw [hseq]
      exact hlim_seq
    have heq0 : Φ 0 = 0 := tendsto_nhds_unique hlim1 hlim2
    simp only [Φ, Equiv.swap_apply_left] at heq0
    exact he₀_ne heq0.symm
  exact ⟨Φ.bijective, hΦ_meas, hΦ_symm_meas, hmp, hconj, hnot_cont⟩

end MeasurableBijectionDiscrepancy

/-! ### 4. Sign discrepancy in the information dissipation identity (`\eqref{eq:ID-identity}`) -/

section IDIdentitySignDiscrepancy

private lemma ouMeasure_map_coord0 :
    (ouMeasure 0).map (fun x : OUSpace 0 ↦ x 0) = gaussianReal 0 1 := by
  have hmp_eval : MeasurePreserving (Function.eval (0 : Fin 2))
      (Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) 0
  have hcoord : (fun x : OUSpace 0 ↦ x 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := rfl
  have hmap : ((Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map
      (WithLp.toLp 2)).map (fun x : OUSpace 0 ↦ x 0) =
      (Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map (Function.eval 0) := by
    rw [hcoord, Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
    rfl
  have hstd : (stdGaussian (OUSpace 0)).map (fun x : OUSpace 0 ↦ x 0) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, hmap, hmp_eval.map_eq]
  exact hstd

private lemma integral_comp_coord0 {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal 0 1)) :
    ∫ x : OUSpace 0, g (x 0) ∂(ouMeasure 0) = ∫ u : ℝ, g u ∂(gaussianReal 0 1) := by
  have hcoord : (fun x : OUSpace 0 ↦ x 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := rfl
  have hg' :
      AEStronglyMeasurable g ((ouMeasure 0).map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) := by
    rwa [← hcoord, ouMeasure_map_coord0]
  calc ∫ x : OUSpace 0, g (x 0) ∂(ouMeasure 0)
      = ∫ x : OUSpace 0, g (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ∂(ouMeasure 0) := rfl
    _ = ∫ u : ℝ, g u ∂((ouMeasure 0).map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) :=
        (integral_map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable
          hg').symm
    _ = ∫ u : ℝ, g u ∂(gaussianReal 0 1) := by rw [← hcoord, ouMeasure_map_coord0]

private lemma ouSemigroup_halfspace_eq_cdf {t : ℝ} (ht : 0 < t) (x : OUSpace 0) :
    ouSemigroup 0 t ({z : OUSpace 0 | 0 ≤ z 0}.indicator (fun _ ↦ (1 : ℝ))) x =
      cdf (gaussianReal 0 1) (Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) * x 0) := by
  set a := Real.exp (-t)
  set b := Real.sqrt (1 - Real.exp (-2 * t))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let c := a / b
  have hfx : (fun y : OUSpace 0 ↦
      ({z : OUSpace 0 | 0 ≤ z 0}.indicator (fun _ ↦ (1 : ℝ))) (a • x + b • y)) =
      fun y : OUSpace 0 ↦ if -(c * x 0) ≤ y 0 then (1 : ℝ) else 0 := by
    ext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hiff : 0 ≤ a * x 0 + b * y 0 ↔ -(c * x 0) ≤ y 0 := by
      have h_eq : a * x 0 + b * y 0 = b * (y 0 + c * x 0) := by
        dsimp only [c]
        field_simp [hb_pos.ne']
        ring
      rw [h_eq, mul_nonneg_iff_of_pos_left hb_pos, neg_le_iff_add_nonneg]
    simp only [hiff]
  rw [ouSemigroup_apply, hfx]
  have hint_aes :
      AEStronglyMeasurable (fun u : ℝ ↦ if -(c * x 0) ≤ u then (1 : ℝ) else 0)
        (gaussianReal 0 1) :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
  rw [integral_comp_coord0 hint_aes]
  have hneg : MeasurePreserving Neg.neg (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    rw [gaussianReal_map_neg]
    simp
  have hind : (fun u : ℝ ↦ if -(c * x 0) ≤ u then (1 : ℝ) else 0) =
      ((Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ))) ∘ Neg.neg := by
    ext u
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_Iic]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (neg_le.mp h1)).elim
    · exact (h1 (neg_le.mp h2)).elim
    · rfl
  have hneg_int :
      ∫ u : ℝ, ((Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ))) (-u) ∂(gaussianReal 0 1) =
        ∫ u : ℝ, (Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ)) u ∂(gaussianReal 0 1) := by
    calc ∫ u : ℝ, ((Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ))) (-u) ∂(gaussianReal 0 1)
        = ∫ u : ℝ, (Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ)) u
            ∂((gaussianReal 0 1).map Neg.neg) :=
          (integral_map measurable_neg.aemeasurable
            ((measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)).symm
      _ = ∫ u : ℝ, (Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ)) u ∂(gaussianReal 0 1) := by
          rw [hneg.map_eq]
  rw [hind]
  change ∫ u : ℝ, ((Set.Iic (c * x 0)).indicator (fun _ ↦ (1 : ℝ))) (-u) ∂(gaussianReal 0 1) = _
  rw [hneg_int, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    mul_one, ← cdf_eq_real]

private lemma abs_log_one_sub_div_cdf_mul_pdf_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ,
      |Real.log ((1 - cdf (gaussianReal 0 1) u) / cdf (gaussianReal 0 1) u)| *
        gaussianPDFReal 0 1 u ≤ K := by
  let Φ := cdf (gaussianReal 0 1)
  let φ := gaussianPDFReal 0 1
  let B₀ : ℝ := max (Real.log 2) (|Real.log (Real.sqrt (2 * π))⁻¹| + 1)
  have hB₀ : 0 ≤ B₀ := le_max_of_le_left (Real.log_nonneg (by norm_num))
  have hlog_bd (u : ℝ) :
      |Real.log ((1 - Φ u) / Φ u)| ≤ B₀ + u ^ 2 := by
    have hnonneg (w : ℝ) (hw : 0 ≤ w) :
        |Real.log ((1 - Φ w) / Φ w)| ≤ B₀ + w ^ 2 := by
      have hΦ_ge : 1 / 2 ≤ Φ w := by
        rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw
      have hΦ_lt1 : Φ w < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w
      have hΦ_pos : 0 < Φ w := by linarith
      have hq_le : (1 - Φ w) / Φ w ≤ 2 := by
        rw [div_le_iff₀ hΦ_pos]
        linarith
      have htail := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) (v := 1) (s := w) (t := 1) hw
      rw [one_mul, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero w,
        zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at htail
      have hφ_pos : 0 < φ (w + 1) := gaussianPDFReal_pos 0 1 (w + 1) one_ne_zero
      have hq_ge : φ (w + 1) ≤ (1 - Φ w) / Φ w := by
        have hden : Φ w ≤ 1 := hΦ_lt1.le
        exact htail.trans (le_div_self (sub_nonneg.mpr hden) hΦ_pos hden)
      have hq_pos : 0 < (1 - Φ w) / Φ w := div_pos (sub_pos.mpr hΦ_lt1) hΦ_pos
      have hupper : Real.log ((1 - Φ w) / Φ w) ≤ B₀ + w ^ 2 := by
        have h1 : Real.log ((1 - Φ w) / Φ w) ≤ Real.log 2 := Real.log_le_log hq_pos hq_le
        exact h1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (sq_nonneg w)))
      have hlower : -(B₀ + w ^ 2) ≤ Real.log ((1 - Φ w) / Φ w) := by
        have h1 : Real.log (φ (w + 1)) ≤ Real.log ((1 - Φ w) / Φ w) :=
          Real.log_le_log hφ_pos hq_ge
        have hlogφ : Real.log (φ (w + 1)) =
            Real.log (Real.sqrt (2 * π))⁻¹ - (w + 1) ^ 2 / 2 := by
          dsimp only [φ]
          rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.log_mul
            (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_ne_zero _),
            Real.log_exp]
          ring
        have hsq : (w + 1) ^ 2 / 2 ≤ w ^ 2 + 1 := by
          nlinarith [sq_nonneg (w - 1)]
        have hbound : -(B₀ + w ^ 2) ≤ Real.log (φ (w + 1)) := by
          rw [hlogφ]
          have hB1 : |Real.log (Real.sqrt (2 * π))⁻¹| + 1 ≤ B₀ := le_max_right _ _
          linarith [neg_abs_le (Real.log (Real.sqrt (2 * π))⁻¹)]
        exact hbound.trans h1
      exact abs_le.mpr ⟨hlower, hupper⟩
    rcases le_or_gt 0 u with hu | hu
    · exact hnonneg u hu
    · have hsymm : (1 - Φ u) / Φ u = ((1 - Φ (-u)) / Φ (-u))⁻¹ := by
        have hs : Φ u = 1 - Φ (-u) := by
          simpa using TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-u)
        rw [hs, inv_div]
        ring_nf
      rw [hsymm, Real.log_inv, abs_neg]
      simpa only [neg_sq] using hnonneg (-u) (neg_nonneg.mpr hu.le)
  have hpoly_exp (u : ℝ) : (B₀ + u ^ 2) * Real.exp (-(u ^ 2 / 2)) ≤ B₀ + 2 := by
    have hexp_ge : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) :=
      (add_comm 1 (u ^ 2 / 2)).trans_le (Real.add_one_le_exp (u ^ 2 / 2))
    have hexp_pos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have h1 : B₀ + u ^ 2 ≤ (B₀ + 2) * (1 + u ^ 2 / 2) := by
      have hquad : 0 ≤ B₀ * u ^ 2 / 2 := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  refine ⟨(Real.sqrt (2 * π))⁻¹ * (B₀ + 2), by positivity, fun u ↦ ?_⟩
  have hφ_nn : 0 ≤ φ u := gaussianPDFReal_nonneg 0 1 u
  calc |Real.log ((1 - Φ u) / Φ u)| * φ u
      ≤ (B₀ + u ^ 2) * φ u := mul_le_mul_of_nonneg_right (hlog_bd u) hφ_nn
    _ = (Real.sqrt (2 * π))⁻¹ * ((B₀ + u ^ 2) * Real.exp (-(u ^ 2 / 2))) := by
        dsimp only [φ]
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        ring
    _ ≤ (Real.sqrt (2 * π))⁻¹ * (B₀ + 2) :=
        mul_le_mul_of_nonneg_left (hpoly_exp u) (by positivity)

private lemma hasDerivAt_c_ou (t : ℝ) (ht : 0 < t) :
    let c : ℝ → ℝ := fun s ↦ Real.exp (-s) / Real.sqrt (1 - Real.exp (-2 * s))
    HasDerivAt c (-c t * (1 + c t ^ 2)) t := by
  intro c
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb_sq_pos : 0 < 1 - Real.exp (-2 * t) := sub_pos.mpr hexp_lt
  have hb_pos : 0 < Real.sqrt (1 - Real.exp (-2 * t)) := Real.sqrt_pos.mpr hb_sq_pos
  have hd_num : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hd_inner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    refine (h2.exp.const_sub 1).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s)))
      (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) t := by
    refine (hd_inner.sqrt hb_sq_pos.ne').congr_deriv ?_
    field_simp [hb_pos.ne']
  have he2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hb_pos' : 0 < Real.sqrt (1 - Real.exp (-t) ^ 2) := by
    rwa [← he2]
  refine (hd_num.div hd_den hb_pos.ne').congr_deriv ?_
  dsimp only [c]
  rw [he2]
  field_simp [hb_pos'.ne']
  ring

private lemma id_integral_finite_and_pos (c : ℝ) (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ (c * gaussianPDFReal 0 1 (c * u)) ^ 2 /
        (cdf (gaussianReal 0 1) (c * u) * (1 - cdf (gaussianReal 0 1) (c * u))))
      (gaussianReal 0 1) ∧
    0 < ∫ u : ℝ, (c * gaussianPDFReal 0 1 (c * u)) ^ 2 /
        (cdf (gaussianReal 0 1) (c * u) * (1 - cdf (gaussianReal 0 1) (c * u)))
      ∂(gaussianReal 0 1) := by
  let Φ := cdf (gaussianReal 0 1)
  let φ := gaussianPDFReal 0 1
  let h : ℝ → ℝ := fun u ↦ (c * φ (c * u)) ^ 2 / (Φ (c * u) * (1 - Φ (c * u)))
  have hmeas : AEStronglyMeasurable h (gaussianReal 0 1) := by
    have hcont : Continuous h := by
      have hΦ_cont : Continuous Φ :=
        (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
      have hφ_cont : Continuous φ :=
        (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (1 : ℕ∞))).continuous
      refine (((continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_id))).pow
        2).div ((hΦ_cont.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.sub (hΦ_cont.comp (continuous_const.mul continuous_id))))
        fun u ↦ ?_)
      exact (mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
        (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _))).ne'
    exact hcont.aestronglyMeasurable
  have hbound : ∀ u : ℝ, ‖h u‖ ≤
      2 * c ^ 2 * (Real.sqrt (2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp (c * |u|) := by
    intro u
    have hΦ_pos : 0 < Φ (c * u) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hΦ_lt1 : Φ (c * u) < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
    have hnn : 0 ≤ h u := div_nonneg (sq_nonneg _) (mul_pos hΦ_pos (sub_pos.mpr hΦ_lt1)).le
    rw [Real.norm_of_nonneg hnn]
    have htail_bd (w : ℝ) (hw : 0 ≤ w) :
        (c * φ w) ^ 2 / (Φ w * (1 - Φ w)) ≤
          2 * c ^ 2 * (Real.sqrt (2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp w := by
      have hΦ_ge : 1 / 2 ≤ Φ w := by
        rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw
      have htail := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) (v := 1) (s := w) (t := 1) hw
      rw [one_mul, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero w,
        zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at htail
      have hφ1_pos : 0 < φ (w + 1) := gaussianPDFReal_pos 0 1 (w + 1) one_ne_zero
      have hden_ge : (1 / 2 : ℝ) * φ (w + 1) ≤ Φ w * (1 - Φ w) :=
        mul_le_mul hΦ_ge htail hφ1_pos.le (by positivity)
      have hratio : φ w ^ 2 / φ (w + 1) =
          (Real.sqrt (2 * π))⁻¹ * Real.exp (-(w ^ 2 / 2)) * Real.exp (w + 1 / 2) := by
        dsimp only [φ]
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one]
        have hsq : (Real.sqrt (2 * π))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [mul_pow, ← Real.exp_nat_mul, mul_div_mul_comm, sq, mul_div_cancel_right₀ _ hsq,
          ← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hexp1 : Real.exp (-(w ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc (c * φ w) ^ 2 / (Φ w * (1 - Φ w))
          ≤ (c * φ w) ^ 2 / ((1 / 2 : ℝ) * φ (w + 1)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
        _ = 2 * c ^ 2 * (φ w ^ 2 / φ (w + 1)) := by ring
        _ = 2 * c ^ 2 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(w ^ 2 / 2)) *
              Real.exp (w + 1 / 2)) := by rw [hratio]
        _ ≤ 2 * c ^ 2 * ((Real.sqrt (2 * π))⁻¹ * 1 * Real.exp (w + 1 / 2)) := by gcongr
        _ = 2 * c ^ 2 * (Real.sqrt (2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp w := by
            rw [mul_one, add_comm w (1 / 2), Real.exp_add]; ring
    rcases le_or_gt 0 u with hu | hu
    · have hcu : 0 ≤ c * u := mul_nonneg hc.le hu
      simpa [abs_of_nonneg hu] using htail_bd (c * u) hcu
    · have hcu_neg : 0 ≤ -(c * u) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hu.le)
      have hsymm : h u = (c * φ (-(c * u))) ^ 2 / (Φ (-(c * u)) * (1 - Φ (-(c * u)))) := by
        dsimp only [h]
        have hφ_even : φ (c * u) = φ (-(c * u)) :=
          (TauCeti.Probability.gaussianPDFReal_zero_neg 1 (c * u)).symm
        have hΦ_sym : Φ (-(c * u)) = 1 - Φ (c * u) :=
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg (c * u)
        rw [hφ_even, hΦ_sym]
        ring
      rw [hsymm, abs_of_neg hu, mul_neg]
      exact htail_bd (-(c * u)) hcu_neg
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (c * |u|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have hint : Integrable h (gaussianReal 0 1) :=
    (hint_exp.const_mul (2 * c ^ 2 * (Real.sqrt (2 * π))⁻¹ * Real.exp (1 / 2))).mono' hmeas
      (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hpos_pt : ∀ u : ℝ, 0 < h u := fun u ↦ div_pos
    (sq_pos_of_pos (mul_pos hc (gaussianPDFReal_pos 0 1 (c * u) one_ne_zero)))
    (mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)))
  exact (integral_pos_iff_support_of_nonneg (fun u ↦ (hpos_pt u).le) hint).mpr <| by
    have hsupp : Function.support h = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ (hpos_pt u).ne'
    simp [hsupp]

/-- **Counterexample for Discrepancy 4 (`\eqref{eq:ID-identity}`, Section 2.5):** for the half-space
`E = {x : OUSpace 0 | 0 ≤ x₀}` and `u_t = P_t 1_E`, at `t₀ = 1` the time derivative
`(d/dt) H(B | Y_t)` equals `+ ∫ Γ(u₁) / (u₁ (1 - u₁)) dμ > 0`, contradicting the negated
sign `- ∫ Γ(u₁) / (u₁ (1 - u₁)) dμ < 0` in `main.tex` lines 554–559. -/
theorem id_identity_sign_counterexample :
    let P := ouDiffusionSemigroup 0
    let C := ouFirstOrderDiffusionCalculus 0
    let μ := ouMeasure 0
    let E : Set (OUSpace 0) := {x | 0 ≤ x 0}
    let indE : OUSpace 0 → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    let t₀ : ℝ := 1
    let rhs : ℝ := ∫ x, C.gamma (P.semigroup t₀ indE) (P.semigroup t₀ indE) x /
      (P.semigroup t₀ indE x * (1 - P.semigroup t₀ indE x)) ∂μ
    MeasurableSet E ∧
    (∀ t > 0, (∀ x : OUSpace 0, P.semigroup t indE x ∈ Ioo (0 : ℝ) 1) ∧
      ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ (P.semigroup t indE)) ∧
    Integrable (fun x ↦ C.gamma (P.semigroup t₀ indE) (P.semigroup t₀ indE) x /
      (P.semigroup t₀ indE x * (1 - P.semigroup t₀ indE x))) μ ∧
    0 < rhs ∧
    HasDerivAt (fun t : ℝ ↦ ∫ x, binaryEntropy (P.semigroup t indE x) ∂μ) rhs t₀ ∧
    rhs ≠ -rhs := by
  intro P C μ E indE t₀ rhs
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  let Φ := cdf (gaussianReal 0 1)
  let φ := gaussianPDFReal 0 1
  let c : ℝ → ℝ := fun t ↦ Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t))
  have hc_pos {t : ℝ} (ht : 0 < t) : 0 < c t := div_pos (Real.exp_pos _)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
  have hc_sm : ContDiffOn ℝ 1 c (Ioi 0) := by
    have hnum : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
      (contDiff_id.neg.exp).contDiffOn
    have hden : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * t))) (Ioi 0) := by
      refine ContDiffOn.sqrt ?_ fun t ht ↦ ?_
      · exact (contDiff_const.sub ((contDiff_const.mul contDiff_id).exp)).contDiffOn
      · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht]))).ne'
    exact hnum.div hden fun t ht ↦
      (Real.sqrt_pos.mpr
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])))).ne'
  have hrange_sm : ∀ t > 0, (∀ x : OUSpace 0, P.semigroup t indE x ∈ Ioo (0 : ℝ) 1) ∧
      ContMDiff 𝓘(ℝ, OUSpace 0) 𝓘(ℝ) ∞ (P.semigroup t indE) := by
    intro t ht
    have hfun : P.semigroup t indE = fun x ↦ Φ (c t * x 0) := funext fun x ↦ by
      dsimp only [P]
      rw [ouDiffusionSemigroup_semigroup, ouSemigroup_halfspace_eq_cdf ht x]
    rw [hfun]
    refine ⟨fun x ↦ ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩, ?_⟩
    exact contMDiff_iff_contDiff.mpr <|
      (TauCeti.Probability.contDiff_cdf_gaussianReal (n := (⊤ : ℕ∞)) 0 one_ne_zero).comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : OUSpace 0 →L[ℝ] ℝ).contDiff)
  have hγ_eq {t : ℝ} (ht : 0 < t) (x : OUSpace 0) :
      C.gamma (P.semigroup t indE) (P.semigroup t indE) x = (c t * φ (c t * x 0)) ^ 2 := by
    let e₀ : OUSpace 0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hfun : P.semigroup t indE = fun y ↦ Φ (c t * ⟪e₀, y⟫_ℝ) := funext fun y ↦ by
      dsimp only [P]
      rw [ouDiffusionSemigroup_semigroup, ouSemigroup_halfspace_eq_cdf ht y]
      dsimp only [c, e₀]
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hd : HasFDerivAt (fun y : OUSpace 0 ↦ Φ (c t * ⟪e₀, y⟫_ℝ))
        ((c t * φ (c t * x 0)) • InnerProductSpace.toDual ℝ (OUSpace 0) e₀) x := by
      have hl : HasFDerivAt (fun y : OUSpace 0 ↦ c t * ⟪e₀, y⟫_ℝ)
          (c t • InnerProductSpace.toDual ℝ (OUSpace 0) e₀) x := by
        simpa [smul_eq_mul] using
          (InnerProductSpace.toDual ℝ (OUSpace 0) e₀).hasFDerivAt.const_mul (c t)
      have hΦd : HasDerivAt Φ (φ (c t * x 0)) (c t * ⟪e₀, x⟫_ℝ) := by
        simpa [e₀, EuclideanSpace.inner_single_left] using
          TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c t * x 0)
      have hcomp := hΦd.comp_hasFDerivAt x hl
      rw [smul_smul, mul_comm (φ (c t * x 0)) (c t)] at hcomp
      exact hcomp
    have hgr : gradient (P.semigroup t indE) x = (c t * φ (c t * x 0)) • e₀ := by
      rw [gradient, hfun, hd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
    dsimp only [C]
    rw [ouFirstOrderDiffusionCalculus_gamma, ouGamma_apply, hgr, real_inner_smul_left,
      real_inner_smul_right]
    simp [e₀, sq, mul_assoc]
  have hrhs_fn : (fun x : OUSpace 0 ↦ C.gamma (P.semigroup t₀ indE) (P.semigroup t₀ indE) x /
        (P.semigroup t₀ indE x * (1 - P.semigroup t₀ indE x))) =
      (fun u : ℝ ↦ (c t₀ * φ (c t₀ * u)) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) ∘
        (fun x : OUSpace 0 ↦ x 0) := by
    ext x
    simp only [Function.comp_apply, hγ_eq (by norm_num : (0 : ℝ) < t₀) x]
    dsimp only [P]
    rw [ouDiffusionSemigroup_semigroup, ouSemigroup_halfspace_eq_cdf (by norm_num : (0 : ℝ) < t₀) x]
  obtain ⟨hint_1d, hpos_1d⟩ := id_integral_finite_and_pos (c t₀) (hc_pos (by norm_num))
  have hmp_coord : MeasurePreserving (fun x : OUSpace 0 ↦ x 0) μ (gaussianReal 0 1) :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable, ouMeasure_map_coord0⟩
  have hint_rhs : Integrable (fun x : OUSpace 0 ↦ C.gamma (P.semigroup t₀ indE)
        (P.semigroup t₀ indE) x / (P.semigroup t₀ indE x * (1 - P.semigroup t₀ indE x))) μ := by
    rw [hrhs_fn]
    exact hmp_coord.integrable_comp_of_integrable hint_1d
  have hrhs_eq : rhs = ∫ u : ℝ, (c t₀ * φ (c t₀ * u)) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))
      ∂(gaussianReal 0 1) := by
    dsimp only [rhs]
    rw [hrhs_fn]
    exact integral_comp_coord0 hint_1d.aestronglyMeasurable
  have hpos_rhs : 0 < rhs := hrhs_eq.symm ▸ hpos_1d
  have hint_ent {t : ℝ} (ht : 0 < t) :
      Integrable (fun u : ℝ ↦ binaryEntropy (Φ (c t * u))) (gaussianReal 0 1) := by
    have hcont : Continuous (fun u : ℝ ↦ binaryEntropy (Φ (c t * u))) :=
      (contDiffOn_binaryEntropy (n := (1 : ℕ∞))).continuousOn.comp_continuous
        ((TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous.comp
          (continuous_const.mul continuous_id))
        fun u ↦ ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
          TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
    have hbd : ∀ u : ℝ, ‖binaryEntropy (Φ (c t * u))‖ ≤ Real.log 2 := fun u ↦ by
      have hp0 := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (c t * u)
      have hp1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (c t * u)
      have hq0 : 0 < 1 - Φ (c t * u) := sub_pos.mpr hp1
      have hnn : 0 ≤ binaryEntropy (Φ (c t * u)) := by
        rw [binaryEntropy_apply]
        have h1 : Φ (c t * u) * Real.log (Φ (c t * u)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hp0.le (Real.log_nonpos hp0.le hp1.le)
        have h2 : (1 - Φ (c t * u)) * Real.log (1 - Φ (c t * u)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hq0.le (Real.log_nonpos hq0.le (by linarith))
        linarith
      have hle_log2 : binaryEntropy (Φ (c t * u)) ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp0)
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hq0)
        rw [Real.log_div (by norm_num) hp0.ne', one_div, Real.log_inv] at h1
        rw [Real.log_div (by norm_num) hq0.ne', one_div, Real.log_inv] at h2
        have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
        have hm2 := mul_le_mul_of_nonneg_left h2 hq0.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp0.ne'] at hm1
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hq0.ne'] at hm2
        rw [binaryEntropy_apply]
        linarith
      rw [Real.norm_of_nonneg hnn]
      exact hle_log2
    exact (integrable_const (Real.log 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hH_eq : (fun t : ℝ ↦ ∫ x, binaryEntropy (P.semigroup t indE x) ∂μ) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ ∫ u : ℝ, binaryEntropy (Φ (c t * u)) ∂(gaussianReal 0 1) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < t₀)] with t ht
    have heq : (fun x : OUSpace 0 ↦ binaryEntropy (P.semigroup t indE x)) =
        (fun u : ℝ ↦ binaryEntropy (Φ (c t * u))) ∘ (fun x : OUSpace 0 ↦ x 0) :=
      funext fun x ↦ by
        dsimp only [Function.comp_apply, P]
        rw [ouDiffusionSemigroup_semigroup, ouSemigroup_halfspace_eq_cdf ht x]
    rw [heq]
    exact integral_comp_coord0 (hint_ent ht).aestronglyMeasurable
  obtain ⟨K, hK_nn, hK_bd⟩ := abs_log_one_sub_div_cdf_mul_pdf_le
  have hs_ball : Metric.ball t₀ (1 / 2) ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    rw [Set.mem_Ioi]
    dsimp only [t₀] at ht
    linarith
  have hc'_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.ball t₀ (1 / 2),
      |(-c t * (1 + c t ^ 2))| ≤ M := by
    have hcont_d : ContinuousOn (fun t : ℝ ↦ -c t * (1 + c t ^ 2)) (Icc (1 / 2) (3 / 2)) := by
      have hc_cont : ContinuousOn c (Icc (1 / 2) (3 / 2)) :=
        hc_sm.continuousOn.mono fun t ht ↦ Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1])
      exact hc_cont.neg.mul (continuousOn_const.add (hc_cont.pow 2))
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.continuousOn.comp hcont_d (mapsTo_image _ _))
    refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    dsimp only [t₀] at ht
    have ht_icc : t ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
    exact (hM (mem_image_of_mem _ ht_icc)).trans (le_max_left M 0)
  obtain ⟨M, hM_nn, hM_bd⟩ := hc'_bd
  let F : ℝ → ℝ → ℝ := fun t u ↦ binaryEntropy (Φ (c t * u))
  let F' : ℝ → ℝ → ℝ := fun t u ↦
    Real.log ((1 - Φ (c t * u)) / Φ (c t * u)) * φ (c t * u) * ((-c t * (1 + c t ^ 2)) * u)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (gaussianReal 0 1) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < t₀)] with t ht
    exact (hint_ent ht).aestronglyMeasurable
  have hF_diff : ∀ t ∈ Metric.ball t₀ (1 / 2), ∀ u : ℝ, HasDerivAt (F · u) (F' t u) t := by
    intro t ht u
    have ht_pos : 0 < t := hs_ball ht
    have hdc : HasDerivAt c (-c t * (1 + c t ^ 2)) t := hasDerivAt_c_ou t ht_pos
    have hlin : HasDerivAt (fun s : ℝ ↦ c s * u) ((-c t * (1 + c t ^ 2)) * u) t :=
      hdc.mul_const u
    have hΦ : HasDerivAt (fun s : ℝ ↦ Φ (c s * u))
        (φ (c t * u) * ((-c t * (1 + c t ^ 2)) * u)) t :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c t * u)).comp t hlin
    have hent := (hasDerivAt_binaryEntropy
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (c t * u))
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (c t * u))).comp t hΦ
    refine hent.congr_deriv ?_
    dsimp only [F', Φ, φ]
    ring
  have hF'_bound : ∀ u : ℝ, ∀ t ∈ Metric.ball t₀ (1 / 2),
      ‖F' t u‖ ≤ (K * M) * |u| := fun u t ht ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |Real.log ((1 - Φ (c t * u)) / Φ (c t * u))| * |φ (c t * u)| *
          (|-c t * (1 + c t ^ 2)| * |u|)
        = (|Real.log ((1 - Φ (c t * u)) / Φ (c t * u))| * φ (c t * u)) *
            (|-c t * (1 + c t ^ 2)| * |u|) := by
          rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      _ ≤ K * (M * |u|) := mul_le_mul (hK_bd (c t * u))
          (mul_le_mul_of_nonneg_right (hM_bd t ht) (abs_nonneg u)) (by positivity) hK_nn
      _ = (K * M) * |u| := by ring
  have hbound_int : Integrable (fun u : ℝ ↦ (K * M) * |u|) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (K * M)
  have hF'_meas : AEStronglyMeasurable (F' t₀) (gaussianReal 0 1) := by
    have hcont : Continuous (F' t₀) := by
      have hΦ_cont : Continuous Φ :=
        (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
      have hφ_cont : Continuous φ :=
        (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (1 : ℕ∞))).continuous
      have hlog_cont : Continuous (fun u : ℝ ↦ Real.log ((1 - Φ (c t₀ * u)) / Φ (c t₀ * u))) := by
        refine Continuous.log (((continuous_const.sub (hΦ_cont.comp
          (continuous_const.mul continuous_id))).div (hΦ_cont.comp
            (continuous_const.mul continuous_id))) fun u ↦
              (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne') fun u ↦ ?_
        exact (div_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _))
          (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)).ne'
      exact (hlog_cont.mul (hφ_cont.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.mul continuous_id)
    exact hcont.aestronglyMeasurable
  obtain ⟨-, hderiv_1d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1 / 2)) hF_meas
    (hint_ent (by norm_num)) hF'_meas (Eventually.of_forall hF'_bound) hbound_int
    (Eventually.of_forall fun u t ht ↦ hF_diff t ht u)
  let g : ℝ → ℝ := fun u ↦ Real.log ((1 - Φ (c t₀ * u)) / Φ (c t₀ * u)) * φ (c t₀ * u)
  have hg_deriv (u : ℝ) : HasDerivAt g (-(c t₀ * φ (c t₀ * u) ^ 2 /
      (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) - c t₀ ^ 2 * (u * g u)) u := by
    have hmul_u : HasDerivAt (fun v : ℝ ↦ c t₀ * v) (c t₀) u :=
      ((hasDerivAt_id u).const_mul (c t₀)).congr_deriv (mul_one (c t₀))
    have hΦ_u : HasDerivAt (fun v : ℝ ↦ Φ (c t₀ * v)) (φ (c t₀ * u) * c t₀) u :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c t₀ * u)).comp u hmul_u
    have hq_u : HasDerivAt (fun v : ℝ ↦ (1 - Φ (c t₀ * v)) / Φ (c t₀ * v))
        (((-(φ (c t₀ * u) * c t₀)) * Φ (c t₀ * u) -
          (1 - Φ (c t₀ * u)) * (φ (c t₀ * u) * c t₀)) / Φ (c t₀ * u) ^ 2) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub hΦ_u).congr_deriv (zero_sub _)).div hΦ_u
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
    have hq_pos : 0 < (1 - Φ (c t₀ * u)) / Φ (c t₀ * u) :=
      div_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _))
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
    have hlog_u := hq_u.log hq_pos.ne'
    have hφ_u : HasDerivAt (fun v : ℝ ↦ φ (c t₀ * v)) (-(c t₀ * u) * φ (c t₀ * u) * c t₀) u := by
      refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (c t₀ * u)).comp u
        hmul_u).congr_deriv ?_
      dsimp only [φ]
      rw [sub_zero, NNReal.coe_one, div_one]
    have hprod := hlog_u.mul hφ_u
    convert hprod using 1
    dsimp only [g]
    have hp0 : Φ (c t₀ * u) ≠ 0 :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
    have hq0 : 1 - Φ (c t₀ * u) ≠ 0 :=
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)).ne'
    field_simp [hp0, hq0]
    ring
  have hug_int : Integrable (fun u : ℝ ↦ u * g u) (gaussianReal 0 1) := by
    have hm : AEStronglyMeasurable (fun u : ℝ ↦ u * g u) (gaussianReal 0 1) := by
      have hg_cont : Continuous g := by
        have hΦ_cont : Continuous Φ :=
          (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
        have hφ_cont : Continuous φ :=
          (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (1 : ℕ∞))).continuous
        refine (Continuous.log (((continuous_const.sub (hΦ_cont.comp
          (continuous_const.mul continuous_id))).div (hΦ_cont.comp
            (continuous_const.mul continuous_id))) fun u ↦
              (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne') fun u ↦
                (div_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _))
                  (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)).ne').mul
          (hφ_cont.comp (continuous_const.mul continuous_id))
      exact (continuous_id.mul hg_cont).aestronglyMeasurable
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul K).mono' hm
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      mul_comm K |u|]
    exact mul_le_mul_of_nonneg_left (hK_bd (c t₀ * u)) (abs_nonneg u)
  have hderiv_g_eq : deriv g = fun u : ℝ ↦
      -(c t₀ * φ (c t₀ * u) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) - c t₀ ^ 2 * (u * g u) :=
    funext fun u ↦ (hg_deriv u).deriv
  have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
    rw [hderiv_g_eq]
    have h1 : Integrable (fun u : ℝ ↦
        c t₀ * φ (c t₀ * u) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) (gaussianReal 0 1) := by
      have heq : (fun u : ℝ ↦ c t₀ * φ (c t₀ * u) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) =
          fun u : ℝ ↦ (c t₀)⁻¹ * ((c t₀ * φ (c t₀ * u)) ^ 2 /
            (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) := funext fun u ↦ by
        have hc0 : c t₀ ≠ 0 := (hc_pos (by norm_num)).ne'
        field_simp [hc0]
      rw [heq]
      exact hint_1d.const_mul (c t₀)⁻¹
    exact (h1.neg).sub (hug_int.const_mul (c t₀ ^ 2))
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
    (fun u ↦ (hg_deriv u).differentiableAt) hug_int hdg_int
  have hterm1_int : Integrable (fun u : ℝ ↦
      -(c t₀ * φ (c t₀ * u) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u))))) (gaussianReal 0 1) := by
    have heq : (fun u : ℝ ↦ -(c t₀ * φ (c t₀ * u) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u))))) =
        fun u : ℝ ↦ -(c t₀)⁻¹ * ((c t₀ * φ (c t₀ * u)) ^ 2 /
          (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) := funext fun u ↦ by
      have hc0 : c t₀ ≠ 0 := (hc_pos (by norm_num)).ne'
      field_simp [hc0]
    rw [heq]
    exact hint_1d.const_mul (-(c t₀)⁻¹)
  rw [hderiv_g_eq, integral_sub hterm1_int (hug_int.const_mul (c t₀ ^ 2)),
    integral_const_mul] at hstein
  have hstein_alg :
      (1 + c t₀ ^ 2) * ∫ u : ℝ, u * g u ∂(gaussianReal 0 1) =
        ∫ u : ℝ, -(c t₀ * φ (c t₀ * u) ^ 2 /
          (Φ (c t₀ * u) * (1 - Φ (c t₀ * u)))) ∂(gaussianReal 0 1) := by
    linarith
  have hF'_eq : (fun u : ℝ ↦ F' t₀ u) =
      fun u : ℝ ↦ (-c t₀ * (1 + c t₀ ^ 2)) * (u * g u) := by
    ext u; dsimp only [F', g]; ring
  have hderiv_val : ∫ u : ℝ, F' t₀ u ∂(gaussianReal 0 1) = rhs := by
    rw [hF'_eq, integral_const_mul, hrhs_eq]
    have hmul : (-c t₀ * (1 + c t₀ ^ 2)) * ∫ u : ℝ, u * g u ∂(gaussianReal 0 1) =
        -c t₀ * ((1 + c t₀ ^ 2) * ∫ u : ℝ, u * g u ∂(gaussianReal 0 1)) := by ring
    rw [hmul, hstein_alg]
    have heq_integrand : (fun u : ℝ ↦ -c t₀ * -(c t₀ * φ (c t₀ * u) ^ 2 /
          (Φ (c t₀ * u) * (1 - Φ (c t₀ * u))))) =
        fun u : ℝ ↦ (c t₀ * φ (c t₀ * u)) ^ 2 / (Φ (c t₀ * u) * (1 - Φ (c t₀ * u))) := by
      ext u; ring
    rw [← integral_const_mul, heq_integrand]
  rw [hderiv_val] at hderiv_1d
  refine ⟨hE_meas, hrange_sm, ?_, hpos_rhs, hderiv_1d.congr_of_eventuallyEq hH_eq,
    ne_of_gt (by linarith)⟩
  rw [hrhs_fn]
  exact hmp_coord.integrable_comp_of_integrable hint_1d

end IDIdentitySignDiscrepancy

end Papers.arxiv_2601_17166

end

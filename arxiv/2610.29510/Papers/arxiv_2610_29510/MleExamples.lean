module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator
public import Papers.arxiv_2610_29510.WeightedIntegralExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Integral Operator and Maximum Likelihood Estimation

This module formalizes the unweighted integral operator and maximum likelihood estimation (MLE)
from Section 5.5 and Appendix C.4 of Nagai and Yano (2026), "A unified approach for estimation of
unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.mleL`, `Papers.arxiv_2610_29510.mleLStar`,
  `Papers.arxiv_2610_29510.mleH`: unweighted integral operator, self-adjoint counterpart, and
  logarithmic generator.
- `Papers.arxiv_2610_29510.mle_scoringRule_eq`, `Papers.arxiv_2610_29510.mle_steinOp_eq`,
  `Papers.arxiv_2610_29510.mle_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.mle_dirichletForm_eq`: log score, centered Stein operator, KL
  divergence, and covariance Dirichlet form.
- `Papers.arxiv_2610_29510.hasDKernel_mle`,
  `Papers.arxiv_2610_29510.isSteinPair_mle_of_indicator_mem`,
  `Papers.arxiv_2610_29510.mle_isSteinScore`: kernel, Stein pair, and coincidence of Stein and
  Fisher score functions.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`): Section 5.5 and Appendix C.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_29510

private lemma partialDeriv_mul_log {X : Type*} {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (j : Fin d) {z : X} (hpz : p θ z ≠ 0)
    (hp_diff : DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ) :
    p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ =
      partialDeriv j (fun ϑ ↦ p ϑ z) θ := by
  rw [partialDeriv_def, ((hp_diff).hasFDerivAt.log hpz).fderiv, smul_apply, smul_eq_mul,
    ← partialDeriv_def]
  field_simp [hpz]

private lemma integrable_of_integral_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {q : X → ℝ} (hq : ∫ x, q x ∂μ = 1) : Integrable q μ := by
  by_contra hnot; rw [integral_undef hnot] at hq; norm_num at hq


section CoordCalculus

private lemma hasGradientAt_comp_proj {m : ℕ} (k : Fin m) {φ : ℝ → ℝ} {φ' : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : HasDerivAt φ φ' (y k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ φ (w k)) (EuclideanSpace.single k φ') y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let pk : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
      (EuclideanSpace.single k φ') = φ' • pk := by
    ext v; change ⟪EuclideanSpace.single k φ', v⟫_ℝ = φ' * v k
    simp [EuclideanSpace.inner_single_left]
  rw [hdual]; exact hφ.comp_hasFDerivAt y pk.hasFDerivAt

private lemma yGrad_comp_proj {X : Type*} {m : ℕ} (k : Fin m) (φ : ℝ → ℝ) {φ' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hφ : HasDerivAt φ φ' (y k)) :
    yGrad (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ φ (w k)) x y =
      EuclideanSpace.single k φ' := by
  rw [yGrad_def, (hasGradientAt_comp_proj k hφ).gradient]

private lemma comp_proj0_eq (φ' : ℝ → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) =
      fun w ↦ (φ' ∘ EuclideanSpace.proj (0 : Fin 1)) w • EuclideanSpace.single (0 : Fin 1) 1 := by
  ext w i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]

private lemma yHess_comp_proj {X : Type*} (φ φ' : ℝ → ℝ) {φ'' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hEv : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        yGrad (fun (_ : X) (u : EuclideanSpace ℝ (Fin 1)) ↦ φ (u 0)) x w) =ᶠ[𝓝 y]
      fun w ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) (hφ' : HasDerivAt φ' φ'' (y 0)) :
    yHess (fun (_ : X) (w : EuclideanSpace ℝ (Fin 1)) ↦ φ (w 0)) x y =
      φ'' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [yHess_def, hEv.fderiv_eq, comp_proj0_eq φ',
    ((hφ'.comp_hasFDerivAt y p0.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) 1)).fderiv]
  ext v i; obtain rfl : i = 0 := Fin.eq_zero i; simp [p0, EuclideanSpace.single]

private lemma differentiableAt_yGrad_comp_proj0 {X : Type*} (φ φ' : ℝ → ℝ) {φ'' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hEv : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        yGrad (fun (_ : X) (u : EuclideanSpace ℝ (Fin 1)) ↦ φ (u 0)) x w) =ᶠ[𝓝 y]
      fun w ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) (hφ' : HasDerivAt φ' φ'' (y 0)) :
    DifferentiableAt ℝ (yGrad (fun (_ : X) (w : EuclideanSpace ℝ (Fin 1)) ↦ φ (w 0)) x) y := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [hEv.differentiableAt_iff, comp_proj0_eq φ']
  exact ((hφ'.comp_hasFDerivAt y p0.hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 1) 1)).differentiableAt

private lemma strictConcaveOn_comp_proj0 {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) φ) :
    StrictConcaveOn ℝ {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) :=
  ⟨(convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap,
   fun _ hx _ hy hne ↦ hφ.2 hx hy fun h0 ↦
     hne (by ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact h0)⟩

end CoordCalculus

/-! ### Integral Operator and Maximum Likelihood Estimation (Section 5.5) -/

section MLEExample

/-- Positive half-line domain `{y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}` for MLE. -/
def mleDomain : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < y 0}

@[simp] theorem mem_mleDomain (y : EuclideanSpace ℝ (Fin 1)) : y ∈ mleDomain ↔ 0 < y 0 := Iff.rfl

theorem isOpen_mleDomain : IsOpen mleDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Logarithmic concave generator `h(x, y) = log y_0` for MLE. -/
def mleH {X : Type*} (_ : X) (y : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.log (y 0)

theorem mleH_def {X : Type*} (x : X) (y : EuclideanSpace ℝ (Fin 1)) :
    mleH x y = Real.log (y 0) := rfl

theorem differentiableAt_mleH {X : Type*} (x : X) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ mleDomain) : DifferentiableAt ℝ (mleH x) y :=
  (hasGradientAt_comp_proj (0 : Fin 1) (Real.hasDerivAt_log hy.ne')).differentiableAt

theorem yGrad_mleH {X : Type*} (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ mleDomain) :
    yGrad mleH x y = EuclideanSpace.single (0 : Fin 1) (y 0)⁻¹ :=
  yGrad_comp_proj (0 : Fin 1) Real.log x (Real.hasDerivAt_log hy.ne')

theorem yHess_mleH {X : Type*} (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ mleDomain) :
    yHess mleH x y = -(y 0 ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  yHess_comp_proj Real.log Inv.inv x
    (eventually_of_mem (isOpen_mleDomain.mem_nhds hy) fun _ hw ↦ yGrad_mleH x hw)
    (hasDerivAt_inv hy.ne')

theorem differentiableAt_yGrad_mleH {X : Type*} (x : X) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ mleDomain) : DifferentiableAt ℝ (yGrad mleH x) y :=
  differentiableAt_yGrad_comp_proj0 Real.log Inv.inv x
    (eventually_of_mem (isOpen_mleDomain.mem_nhds hy) fun _ hw ↦ yGrad_mleH x hw)
    (hasDerivAt_inv hy.ne')

theorem isNegDef_mleH {X : Type*} : IsNegDef (mleH (X := X)) mleDomain := fun x y hy v hv ↦ by
  rw [yHess_mleH x hy, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, real_inner_self_eq_norm_sq]
  have hy0 : 0 < y 0 := hy
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hy0)))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))

theorem strictConcaveOn_mleH {X : Type*} (x : X) : StrictConcaveOn ℝ mleDomain (mleH x) :=
  strictConcaveOn_comp_proj0 (φ := Real.log) strictConcaveOn_log_Ioi

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- Unweighted integral operator `L f(x) = ∫ z, f(z) dμ(z)` for MLE. -/
def mleL (μ : Measure X) (f : X → ℝ) (x : X) : EuclideanSpace ℝ (Fin 1) :=
  weightedIntegralL μ (fun _ ↦ 1) (fun _ ↦ 1) f x

theorem mleL_def (μ : Measure X) (f : X → ℝ) (x : X) :
    mleL μ f x = EuclideanSpace.single (0 : Fin 1) (∫ z, f z ∂μ) := by
  simp [mleL, weightedIntegralL_def]

/-- Formal adjoint `LStar V(x) = ∫ z, V_0(z) dμ(z)` for MLE. -/
def mleLStar (μ : Measure X) (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) : ℝ :=
  weightedIntegralLStar μ (fun _ ↦ 1) (fun _ ↦ 1) V x

theorem mleLStar_def (μ : Measure X) (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) :
    mleLStar μ V x = ∫ z, V z 0 ∂μ := by simp [mleLStar, weightedIntegralLStar_def]

private lemma mle_u_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (x : X) :
    (p θ x)⁻¹ • mleL μ (p θ) x = EuclideanSpace.single (0 : Fin 1) (p θ x)⁻¹ := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i
  simp [mleL, weightedIntegralL_apply, hp.integral_eq_one hθ, EuclideanSpace.single]

private lemma mle_u_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (x : X) :
    (p θ x)⁻¹ • mleL μ (p θ) x ∈ mleDomain := by
  rw [mle_u_eq hp hθ x, mem_mleDomain]; simp [EuclideanSpace.single, hp.pos hθ x]

private lemma mle_steinDiff_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (f : X → ℝ) (z : X) :
    steinDiff (mleL μ) p θ f z =
      EuclideanSpace.single (0 : Fin 1) ((p θ z)⁻¹ * (densityExpect μ (p θ) f - f z)) := by
  change steinDiff (weightedIntegralL μ (fun _ ↦ 1) (fun _ ↦ 1)) p θ f z = _
  rw [steinDiff_weightedIntegral μ (fun _ ↦ 1) (fun _ ↦ 1) p θ f (hp.pos hθ z).ne']
  simp_rw [mul_one, one_div, mul_comm _ (p θ _)]
  rw [hp.integral_eq_one hθ, mul_one, ← densityExpect_def]

/-- Explicit MLE scoring rule formula (Section 5.5): `S(x, p_θ) = -log p_θ(x)`. -/
theorem mle_scoringRule_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (x : X) :
    unifiedScoringRule (mleL μ) (mleLStar μ) mleH x (p θ) = -Real.log (p θ x) := by
  have hgrad : ∀ z, yGrad mleH z ((p θ z)⁻¹ • mleL μ (p θ) z) =
      EuclideanSpace.single (0 : Fin 1) (p θ z) := fun z ↦ by
    rw [yGrad_mleH z (mle_u_mem hp hθ z), mle_u_eq hp hθ z]; simp [EuclideanSpace.single]
  rw [unifiedScoringRule_def, hgrad x, show mleLStar μ
    (fun z ↦ yGrad mleH z ((p θ z)⁻¹ • mleL μ (p θ) z)) x = 1 from by
    simp_rw [hgrad]; rw [mleLStar_def]; simpa [EuclideanSpace.single] using hp.integral_eq_one hθ,
    mle_u_eq hp hθ x, mleH_def, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single, Real.log_inv, mul_inv_cancel₀ (hp.pos hθ x).ne']

/-- Explicit MLE Stein operator formula (Section 5.5): `A_θ f(x) = E_θ[f(X)] - f(x)`. -/
theorem mle_steinOp_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {f : X → ℝ}
    (hf : Integrable (fun z ↦ p θ z * f z) μ) (x : X) :
    steinOp (mleL μ) (mleLStar μ) mleH p θ f x = densityExpect μ (p θ) f - f x := by
  have hV : ∀ z, yHess mleH z ((p θ z)⁻¹ • mleL μ (p θ) z) (steinDiff (mleL μ) p θ f z) =
      EuclideanSpace.single (0 : Fin 1) (-p θ z * (densityExpect μ (p θ) f - f z)) := fun z ↦ by
    rw [yHess_mleH z (mle_u_mem hp hθ z), smul_apply, ContinuousLinearMap.id_apply,
      mle_steinDiff_eq hp hθ f z, mle_u_eq hp hθ z]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp [EuclideanSpace.single]; field_simp [(hp.pos hθ z).ne']
  rw [steinOp_def, show mleLStar μ (fun z ↦ yHess mleH z ((p θ z)⁻¹ • mleL μ (p θ) z)
    (steinDiff (mleL μ) p θ f z)) x = 0 from by
    rw [mleLStar_def, show (fun z ↦ (yHess mleH z ((p θ z)⁻¹ • mleL μ (p θ) z)
      (steinDiff (mleL μ) p θ f z)) 0) = fun z ↦ p θ z * f z - densityExpect μ (p θ) f * p θ z
        from funext fun z ↦ by rw [hV z]; simp [EuclideanSpace.single]; ring,
      integral_sub hf ((integrable_of_integral_eq_one (hp.integral_eq_one hθ)).const_mul _),
      integral_const_mul, hp.integral_eq_one hθ, mul_one, ← densityExpect_def, sub_self],
    hV x, mle_u_eq hp hθ x, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]; field_simp [(hp.pos hθ x).ne']

/-- Explicit MLE statistical divergence formula (Section 5.5):
`D(p_{θ*} ‖ p_θ) = E_{θ*}[log(p_{θ*}(X) / p_θ(X))]` (Kullback-Leibler divergence). -/
theorem mle_scoringDivergence_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ)
    (hint1 : Integrable (fun x ↦ p θStar x * Real.log (p θStar x)) μ)
    (hint2 : Integrable (fun x ↦ p θStar x * Real.log (p θ x)) μ) :
    scoringDivergence μ (unifiedScoringRule (mleL μ) (mleLStar μ) mleH) (p θStar) (p θ) =
      densityExpect μ (p θStar) (fun x ↦ Real.log (p θStar x / p θ x)) := by
  rw [scoringDivergence_def, show densityExpect μ (p θStar) (fun x ↦ unifiedScoringRule (mleL μ)
      (mleLStar μ) mleH x (p θ)) = -densityExpect μ (p θStar) (fun x ↦ Real.log (p θ x)) from by
        simp_rw [mle_scoringRule_eq hp hθ, densityExpect_neg],
    show densityExpect μ (p θStar) (fun x ↦ unifiedScoringRule (mleL μ) (mleLStar μ) mleH x
      (p θStar)) = -densityExpect μ (p θStar) (fun x ↦ Real.log (p θStar x)) from by
        simp_rw [mle_scoringRule_eq hp hθStar, densityExpect_neg]]
  simp only [densityExpect_def, show (fun x ↦ p θStar x * Real.log (p θStar x / p θ x)) =
    fun x ↦ p θStar x * Real.log (p θStar x) - p θStar x * Real.log (p θ x) from funext fun x ↦ by
      rw [Real.log_div (hp.pos hθStar x).ne' (hp.pos hθ x).ne', mul_sub],
    integral_sub hint1 hint2]; ring

/-- Explicit MLE Dirichlet form formula (Section 5.5):
`E_θ(f, g) = E_θ[(f(X) - E_θ[f(X)])(g(X) - E_θ[g(X)])]`. -/
theorem mle_dirichletForm_eq_densityExpect {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (f g : X → ℝ) :
    dirichletForm μ (mleL μ) mleH p θ f g = densityExpect μ (p θ) (fun x ↦
      (f x - densityExpect μ (p θ) f) * (g x - densityExpect μ (p θ) g)) := by
  rw [dirichletForm_def, ← densityExpect_neg]
  refine congrArg (densityExpect μ (p θ)) (funext fun x ↦ ?_)
  rw [yHess_mleH x (mle_u_mem hp hθ x), smul_apply, ContinuousLinearMap.id_apply,
    mle_steinDiff_eq hp hθ f x, mle_steinDiff_eq hp hθ g x, mle_u_eq hp hθ x,
    inner_smul_left, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]; field_simp [(hp.pos hθ x).ne']; ring

/-- Explicit MLE Dirichlet form equals covariance `cov[f, g; modelMeasure μ (p θ)]`
(Section 5.5). -/
theorem mle_dirichletForm_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (f g : X → ℝ) :
    dirichletForm μ (mleL μ) mleH p θ f g = cov[f, g; modelMeasure μ (p θ)] := by
  have hint : ∀ q : X → ℝ, (∫ x, q x ∂(modelMeasure μ (p θ))) = densityExpect μ (p θ) q :=
    fun q ↦ integral_modelMeasure_eq_densityExpect (hp.measurable hθ) (hp.pos hθ) q
  rw [mle_dirichletForm_eq_densityExpect hp hθ f g, ← hint]; simp_rw [← hint]; rfl

/-- **Proposition.** The unweighted integral operator
`mleL` satisfies `HasDKernel`. -/
theorem hasDKernel_mle {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p) :
    HasDKernel μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1)) (mleL μ) :=
  hasDKernel_weightedIntegral hp (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) fun θ hθ ↦ by
    simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hθ)

/-- **Proposition.** If `h_{yy}(x, y) < 0` on `Y` and
`1_{\{p_{\theta*} / p_\theta > 1\}} \in F_\theta` for all `θ*, θ ∈ Θ`, then `(A_\theta, F_\theta)`
is a Stein pair for the MLE integral operator. -/
theorem isSteinPair_mle_of_indicator_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {Y : Set (EuclideanSpace ℝ (Fin 1))} {h : X → EuclideanSpace ℝ (Fin 1) → ℝ}
    (huY : ∀ θ ∈ Θ, ∀ x, (p θ x)⁻¹ • mleL μ (p θ) x ∈ Y) (hNegDef : IsNegDef h Y)
    (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ θ ∈ Θ, IsSteinClass μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1))
      (mleL μ) (weightedIntegralDomLStar μ (fun _ ↦ 1)) (mleLStar μ) h θ (F θ))
    (hInd : ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      Set.indicator {x | (1 : ℝ) < p θStar x / p θ x} (fun _ ↦ (1 : ℝ)) ∈ F θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ (mleL μ) (mleLStar μ) h p θ (F θ) := by
  refine isSteinPair_weightedIntegral_of_indicator_mem hp (fun _ ↦ zero_lt_one)
    (fun _ ↦ zero_lt_one) (fun ϑ hϑ ↦ by
      simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hϑ))
    huY hNegDef F hClass (fun θStar hθStar ϑ hϑ ↦ ?_) hθ
  simp only [mul_one, hp.integral_eq_one hθStar, hp.integral_eq_one hϑ, div_one]
  exact hInd θStar hθStar ϑ hϑ

/-- Specialization of Proposition `\label{prp:SteinFormContractionMLE}` to `mleH`. -/
theorem isSteinPair_mleH_of_indicator_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ θ ∈ Θ, IsSteinClass μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1))
      (mleL μ) (weightedIntegralDomLStar μ (fun _ ↦ 1)) (mleLStar μ) mleH θ (F θ))
    (hInd : ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      Set.indicator {x | (1 : ℝ) < p θStar x / p θ x} (fun _ ↦ (1 : ℝ)) ∈ F θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ (mleL μ) (mleLStar μ) mleH p θ (F θ) :=
  isSteinPair_mle_of_indicator_mem hp (fun _ hϑ ↦ mle_u_mem hp hϑ) isNegDef_mleH F hClass hInd hθ

/-- For MLE, the Fisher score `∂_{θ_j} log p_θ` is directly a Stein score function
(Section 5.5). -/
theorem mle_isSteinScore {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {j : Fin d}
    (hp_diff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ)
    (hFisher_int : Integrable (fun z ↦ p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) μ)
    (hFisher_mean : densityExpect μ (p θ) (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) = 0)
    (hDom : (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) ∈
      domSteinOp μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (mleL μ)
        (weightedIntegralDomLStar μ (fun _ ↦ 1)) (mleLStar μ) mleH θ) :
    IsSteinScore μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (mleL μ)
      (weightedIntegralDomLStar μ (fun _ ↦ 1)) (mleLStar μ) mleH θ j
      (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) := by
  have hI1 : (∫ w, p θ w * (1 : ℝ) ∂μ) = 1 := by simp [hp.integral_eq_one hθ]
  have hyy_eq : ∀ z, weightedIntegralHyy μ mleH (fun _ ↦ 1) (fun _ ↦ 1) p θ z =
      -(p θ z ^ 2) := fun z ↦ by
    change ⟪yHess mleH z ((p θ z)⁻¹ • mleL μ (p θ) z) (EuclideanSpace.single (0 : Fin 1) 1),
      EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ = -(p θ z ^ 2)
    rw [yHess_mleH z (mle_u_mem hp hθ z), mle_u_eq hp hθ z, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [inv_pow]
  have hnum_pt : (fun z ↦ (partialDeriv j (fun ϑ ↦ p ϑ z) θ /
        weightedIntegralHyy μ mleH (fun _ ↦ 1) (fun _ ↦ 1) p θ z) *
        (p θ z / ((1 : ℝ) * ∫ w, p θ w * (1 : ℝ) ∂μ)) ^ 2 * (1 : ℝ)) =
      fun z ↦ -(p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) := funext fun z ↦ by
    have hpz := (hp.pos hθ z).ne'
    rw [hyy_eq z, hI1, ← partialDeriv_mul_log j hpz (hp_diff z)]; field_simp [hpz]
  have hScore_eq : weightedIntegralSteinScore μ mleH (fun _ ↦ 1) (fun _ ↦ 1) p θ j =
      fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ := funext fun x ↦ by
    rw [weightedIntegralSteinScore_def, show weightedIntegralPsiTilde μ mleH (fun _ ↦ 1)
      (fun _ ↦ 1) p θ j = fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ w)) θ from funext fun w ↦
        by rw [weightedIntegralPsiTilde_def, show weightedIntegralScoreConst μ mleH (fun _ ↦ 1)
          (fun _ ↦ 1) p θ j = 0 from by rw [weightedIntegralScoreConst_def, hnum_pt, integral_neg,
            ← densityExpect_def, hFisher_mean, neg_zero, zero_mul], hyy_eq w, hI1]
           field_simp [(hp.pos hθ w).ne']; ring, hFisher_mean, sub_zero]
  rw [← hScore_eq]
  exact weightedIntegral_isSteinScore hp hθ (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    (by simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hθ))
    (fun z ↦ by rw [hyy_eq z]; exact neg_neg_of_pos (sq_pos_of_pos (hp.pos hθ z)))
    hp_diff hFisher_int hFisher_mean (hnum_pt ▸ hFisher_int.neg)
    ((show (fun z ↦ (p θ z * (1 : ℝ) / weightedIntegralHyy μ mleH (fun _ ↦ 1) (fun _ ↦ 1) p θ z) *
      (p θ z / ((1 : ℝ) * ∫ w, p θ w * (1 : ℝ) ∂μ)) ^ 2 * (1 : ℝ)) = fun z ↦ -p θ z from
      funext fun z ↦ by have hpz := (hp.pos hθ z).ne'; rw [hyy_eq z, hI1]; field_simp [hpz]) ▸
      (integrable_of_integral_eq_one (hp.integral_eq_one hθ)).neg)
    (hScore_eq ▸ hDom)

end MLEExample

end Papers.arxiv_2610_29510

end

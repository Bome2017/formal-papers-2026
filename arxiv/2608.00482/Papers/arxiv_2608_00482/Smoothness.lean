module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2608_00482.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generalized Smoothness Classes, Descent Lemma, and Polynomial / Lp Examples

Smoothness classes, Grönwall gradient-increment and generalized descent inequalities, and
polynomially modifiable smoothness with its canonical example classes under standard Lean axioms:

- Global Lipschitz-gradient smoothness (`IsLSmooth`) and local gradient Lipschitzness
  (`HasLocallyLipschitzGrad`), together with the standard quadratic descent inequality.
- Hessian-based `(L₀, L₁)` generalized smoothness (`IsL0L1GenSmooth`), requiring no convexity and
  no `0 ≤ L₀` sign hypothesis, together with the Grönwall gradient increment inequality and the
  generalized descent lemma controlled by `genDescentPhi t = exp t - t - 1`.
- `(L₀, L₁)` polynomially modifiable smoothness (`IsPolyModifiableSmooth`) and three canonical
  instances: `C²` `L`-smooth functions, arbitrary real univariate polynomials on `ℝ¹`, and `ℓ_p^p`
  objectives `(1 / p) ∑_i |x_i|^p` for real `p ≥ 2`.

## Main declarations

- **Lipschitz-gradient & local smoothness**: `IsLSmooth`, `isLSmooth_def`, `isLSmooth_iff`,
  `IsLSmooth.abs_sub_inner_gradient_le`, `HasLocallyLipschitzGrad`, `hasLocallyLipschitzGrad_def`,
  `hasLocallyLipschitzGrad_iff`, `IsLSmooth.hasLocallyLipschitzGrad`.
- **`(L₀, L₁)` generalized smoothness & descent**: `IsL0L1GenSmooth`, `isL0L1GenSmooth_def`,
  `isL0L1GenSmooth_iff`, `IsL0L1GenSmooth.hasLocallyLipschitzGrad`,
  `isL0L1GenSmooth_of_contDiff_two_of_isLSmooth`,
  `isL0L1GenSmooth_of_contDiff_two_of_isLSmooth_nonneg`, `genDescentPhi`, `genDescentPhi_def`,
  `genDescentPhi_le_half_sq_mul_exp`, `IsL0L1GenSmooth.norm_gradient_sub_le`,
  `IsL0L1GenSmooth.abs_sub_inner_gradient_le`.
- **Polynomially modifiable smoothness & examples**: `IsPolyModifiableSmooth`,
  `isPolyModifiableSmooth_def`, `isPolyModifiableSmooth_iff`,
  `isPolyModifiableSmooth_of_isLSmooth`, `isPolyModifiableSmooth_polynomial`, `lpNormPowObj`,
  `isPolyModifiableSmooth_lpNormPow`.

## Source correspondence

Anchored to `adagrad_sequence_convergence.tex` and
`appendix.tex` (`arXiv:2608.00482v1`):
- `\label{def:L-smooth}`: `IsLSmooth`, `IsLSmooth.abs_sub_inner_gradient_le`,
  `HasLocallyLipschitzGrad`.
- `\label{def:l0-l1-smooth}`, `\label{eq:gradient-relation}`:
  `IsL0L1GenSmooth`, `genDescentPhi`, `genDescentPhi_le_half_sq_mul_exp`,
  `IsL0L1GenSmooth.norm_gradient_sub_le`, `IsL0L1GenSmooth.abs_sub_inner_gradient_le`.
- `\label{def:smoothness-polynomially-modifiable}`, `\label{ex:Lp-norm-is-good}`:
  `IsPolyModifiableSmooth`, `isPolyModifiableSmooth_of_isLSmooth`,
  `isPolyModifiableSmooth_polynomial`, `lpNormPowObj`, `isPolyModifiableSmooth_lpNormPow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_00482

/-! ### `L`-smoothness and locally Lipschitz gradients -/

/-- **`L`-smoothness**: `f : ℝⁿ → ℝ` is everywhere differentiable and its gradient is globally
`L`-Lipschitz (`‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖`). -/
def IsLSmooth {n : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

theorem isLSmooth_def {n : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L f = (Differentiable ℝ f ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
  rfl

@[simp, grind =]
theorem isLSmooth_iff {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLSmooth L f ↔ Differentiable ℝ f ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Functions whose gradient exists everywhere and is locally Lipschitz. -/
def HasLocallyLipschitzGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Differentiable ℝ f ∧ LocallyLipschitz (gradient f)

theorem hasLocallyLipschitzGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasLocallyLipschitzGrad f = (Differentiable ℝ f ∧ LocallyLipschitz (gradient f)) := by
  rfl

@[simp, grind =]
theorem hasLocallyLipschitzGrad_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasLocallyLipschitzGrad f ↔ Differentiable ℝ f ∧ LocallyLipschitz (gradient f) :=
  Iff.rfl

/-- Every `L`-smooth function has a globally (hence locally) Lipschitz gradient. -/
theorem IsLSmooth.hasLocallyLipschitzGrad {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : HasLocallyLipschitzGrad f := by
  refine ⟨hf.1, LipschitzWith.locallyLipschitz (K := Real.toNNReal (max L 0)) ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (le_max_right L 0), dist_eq_norm, dist_eq_norm]
  exact (hf.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))

/-- Continuity of `gradient f` for an `L`-smooth function. -/
theorem IsLSmooth.continuous_gradient {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : Continuous (gradient f) :=
  hf.hasLocallyLipschitzGrad.2.continuous

/-- **Quadratic descent inequality for `L`-smooth functions**:
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem IsLSmooth.abs_sub_inner_gradient_le {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hL : 0 ≤ L := by
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hlip := hf.2 y x
    have hnn : 0 ≤ L * ‖y - x‖ := (norm_nonneg _).trans hlip
    exact nonneg_of_mul_nonneg_left hnn hpos
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t := fun t ↦ by
    have hγ : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := (hf.1 (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_g : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    hf.continuous_gradient.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hdiff_int : f y - f x - ⟪gradient f x, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub
        ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
        intervalIntegrable_const, hftc]
    simp [γ]
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ‖ ≤ (L * ‖y - x‖ ^ 2) * t := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have hlip := hf.2 (γ t) x
    rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hlip
    calc |⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ|
        ≤ ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = (L * ‖y - x‖ ^ 2) * t := by ring
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((((hcont_g.sub continuous_const).inner continuous_const).norm).intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hpt
  have hEval : ∫ t in (0 : ℝ)..1, (L * ‖y - x‖ ^ 2) * t = (L / 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (hint_le.trans_eq hEval)

/-! ### `(L₀, L₁)` generalized smoothness and generalized descent lemma -/

/-- **`(L₀, L₁)` generalized smoothness**: `f : ℝⁿ → ℝ` is `C²` and its Hessian operator
`fderiv ℝ (gradient f) x` satisfies `‖∇² f x‖ ≤ L₀ + L₁ * ‖∇ f x‖` everywhere. -/
def IsL0L1GenSmooth {n : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x : EuclideanSpace ℝ (Fin n),
    ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖

theorem isL0L1GenSmooth_def {n : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsL0L1GenSmooth L₀ L₁ f = (ContDiff ℝ 2 f ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖) := by
  rfl

@[simp, grind =]
theorem isL0L1GenSmooth_iff {n : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsL0L1GenSmooth L₀ L₁ f ↔ ContDiff ℝ 2 f ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖ :=
  Iff.rfl

/-- Every `(L₀, L₁)`-smooth function is differentiable with locally Lipschitz gradient. -/
theorem IsL0L1GenSmooth.hasLocallyLipschitzGrad {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL0L1GenSmooth L₀ L₁ f) :
    HasLocallyLipschitzGrad f :=
  ⟨hf.1.differentiable (by norm_num),
    (hf.1.gradient_right (m := 1) (by norm_num)).locallyLipschitz⟩

/-- Every `C²` `L`-smooth function is `(max L 0, 0)`-generalized smooth. -/
theorem isL0L1GenSmooth_of_contDiff_two_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC2 : ContDiff ℝ 2 f) (hL : IsLSmooth L f) :
    IsL0L1GenSmooth (max L 0) 0 f := by
  refine ⟨hC2, fun x ↦ ?_⟩
  rw [zero_mul, add_zero]
  have hdiffG : DifferentiableAt ℝ (gradient f) x :=
    (hC2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right L 0) fun v ↦ ?_
  have hline : HasDerivAt (fun h : ℝ ↦ gradient f (x + h • v))
      (fderiv ℝ (gradient f) x v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa [Function.comp_def] using hdiffG.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hlhs : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (gradient f (x + h • v) - gradient f x)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℝ (gradient f) x v‖) := by
    have hcomp := (continuous_norm.tendsto _).comp hline.tendsto_slope_zero_right
    simpa [Function.comp_def, zero_add] using hcomp
  refine le_of_tendsto hlhs ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub := hL.2 (x + h • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hsub
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
  calc h⁻¹ * ‖gradient f (x + h • v) - gradient f x‖
      ≤ h⁻¹ * (max L 0 * (h * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (hsub.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity)))
          (inv_nonneg.2 hh.le)
    _ = max L 0 * ‖v‖ := by field_simp [hh.ne']

/-- Every `C²` `L`-smooth function with `0 ≤ L` is `(L, 0)`-generalized smooth. -/
theorem isL0L1GenSmooth_of_contDiff_two_of_isLSmooth_nonneg {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC2 : ContDiff ℝ 2 f) (hL : IsLSmooth L f)
    (hL0 : 0 ≤ L) : IsL0L1GenSmooth L 0 f := by
  simpa [max_eq_left hL0] using isL0L1GenSmooth_of_contDiff_two_of_isLSmooth hC2 hL

/-- Scalar Bregman / descent growth function `φ(t) = exp t - t - 1`. -/
def genDescentPhi (t : ℝ) : ℝ :=
  Real.exp t - t - 1

theorem genDescentPhi_def (t : ℝ) : genDescentPhi t = Real.exp t - t - 1 := by
  rfl

theorem genDescentPhi_zero : genDescentPhi 0 = 0 := by
  simp [genDescentPhi]

theorem genDescentPhi_nonneg (t : ℝ) : 0 ≤ genDescentPhi t := by
  unfold genDescentPhi
  linarith [Real.add_one_le_exp t]

/-- Upper bound `genDescentPhi t ≤ t ^ 2 * exp t / 2` for all `t ≥ 0`. -/
theorem genDescentPhi_le_half_sq_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    genDescentPhi t ≤ t ^ 2 * Real.exp t / 2 := by
  let u : ℝ → ℝ := fun s ↦ s ^ 2 * Real.exp s / 2 - (Real.exp s - s - 1)
  let u' : ℝ → ℝ := fun s ↦ (s ^ 2 / 2 + s - 1) * Real.exp s + 1
  have hu' : ∀ s, HasDerivAt u (u' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_pow 2 s).fun_mul (Real.hasDerivAt_exp s)).div_const 2
    have h2 := ((Real.hasDerivAt_exp s).fun_sub (hasDerivAt_id s)).sub_const 1
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [u']; ring
  have hu'' : ∀ s, HasDerivAt u' ((s ^ 2 / 2 + 2 * s) * Real.exp s) s := fun s ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 + r - 1) (s + 1) s :=
      (hp.fun_add (hasDerivAt_id s)).sub_const 1
    convert (h1.fun_mul (Real.hasDerivAt_exp s)).add_const 1 using 1; ring
  have hmono' : MonotoneOn u' (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hu'' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hu'' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hu'' s).deriv]
        have hs0 : 0 ≤ s := (interior_Ici (a := (0 : ℝ)) ▸ hs).le
        positivity
  have hmono : MonotoneOn u (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hu' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hu' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hu' s).deriv]
        have hs0 : 0 ≤ s := (interior_Ici (a := (0 : ℝ)) ▸ hs).le
        have h0 : u' 0 = 0 := by simp [u']
        rw [← h0]
        exact hmono' (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs0 hs0
  have hle : u 0 ≤ u t := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  dsimp only [u] at hle
  unfold genDescentPhi
  norm_num at hle
  linarith

/-- **Generalized gradient increment inequality.** For any `(L₀, L₁)`-smooth function `f` with
`0 < L₁` (requiring neither convexity nor `0 ≤ L₀`),
`‖∇ f y - ∇ f x‖ ≤ (L₀ + L₁ * ‖∇ f x‖) * ((exp (L₁ * ‖y - x‖) - 1) / L₁)`. -/
theorem IsL0L1GenSmooth.norm_gradient_sub_le {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL0L1GenSmooth L₀ L₁ f) (hL₁ : 0 < L₁)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f y - gradient f x‖ ≤
      (L₀ + L₁ * ‖gradient f x‖) * ((Real.exp (L₁ * ‖y - x‖) - 1) / L₁) := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ gradient f (γ t)
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ g t - g 0
  let u' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ fderiv ℝ (gradient f) (γ t) (y - x)
  have hdiffG : Differentiable ℝ (gradient f) :=
    (hf.1.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hγ : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg : HasDerivAt g (u' t) t :=
      (hdiffG (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    exact hg.sub_const (g 0)
  have hu'_bound : ∀ t : ℝ, ‖u' t‖ ≤
      (L₁ * ‖y - x‖) * ‖u t‖ + (L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ := fun t ↦ by
    have hH := hf.2 (γ t)
    have htri : ‖g t‖ ≤ ‖g 0‖ + ‖u t‖ := by
      have : g t = g 0 + u t := by simp [u]
      rw [this]
      exact norm_add_le _ _
    have hgx : g 0 = gradient f x := by simp [g, γ]
    calc ‖u' t‖ = ‖fderiv ℝ (gradient f) (γ t) (y - x)‖ := rfl
      _ ≤ ‖fderiv ℝ (gradient f) (γ t)‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L₀ + L₁ * ‖g t‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hH (norm_nonneg _)
      _ ≤ (L₀ + L₁ * (‖g 0‖ + ‖u t‖)) * ‖y - x‖ := by
          gcongr
      _ = (L₁ * ‖y - x‖) * ‖u t‖ + (L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ := by
          rw [hgx]; ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := u) (f' := u') (δ := 0) (K := L₁ * ‖y - x‖)
    (ε := (L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖) (a := 0) (b := 1)
    (fun t _ ↦ (hu_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hu_deriv t).hasDerivWithinAt)
    (by simp [u])
    (fun t _ ↦ hu'_bound t) 1 ⟨zero_le_one, le_rfl⟩
  have hK_ne : L₁ * ‖y - x‖ ≠ 0 := (mul_pos hL₁ hyx_pos).ne'
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_ne] at hgron
  have hu1 : u 1 = gradient f y - gradient f x := by simp [u, g, γ]
  rw [hu1] at hgron
  exact hgron.trans_eq (by field_simp [hL₁.ne', hyx_pos.ne']; ring)

/-- **Generalized descent lemma.** For any `(L₀, L₁)`-smooth function `f` with `0 < L₁`,
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤
  ((L₀ + L₁ * ‖∇ f x‖) / L₁ ^ 2) * genDescentPhi (L₁ * ‖y - x‖)`. -/
theorem IsL0L1GenSmooth.abs_sub_inner_gradient_le {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL0L1GenSmooth L₀ L₁ f) (hL₁ : 0 < L₁)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
      ((L₀ + L₁ * ‖gradient f x‖) / L₁ ^ 2) * genDescentPhi (L₁ * ‖y - x‖) := by
  rcases eq_or_ne y x with rfl | hyx
  · simp [genDescentPhi_zero]
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hdiff : Differentiable ℝ f := hf.1.differentiable (by norm_num)
  have hcont_grad : Continuous (gradient f) :=
    (hf.1.gradient_right (m := 1) (by norm_num)).continuous
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t := fun t ↦ by
    have hγ : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := (hdiff (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_g : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hdiff_int : f y - f x - ⟪gradient f x, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub
        ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
        intervalIntegrable_const, hftc]
    simp [γ]
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ‖ ≤
        ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ / L₁) *
          (Real.exp (L₁ * ‖y - x‖ * t) - 1) := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have hgb := hf.norm_gradient_sub_le hL₁ x (γ t)
    rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, show L₁ * (t * ‖y - x‖) = L₁ * ‖y - x‖ * t by ring] at hgb
    calc |⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ|
        ≤ ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L₀ + L₁ * ‖gradient f x‖) *
            ((Real.exp (L₁ * ‖y - x‖ * t) - 1) / L₁)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
      _ = ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ / L₁) *
            (Real.exp (L₁ * ‖y - x‖ * t) - 1) := by ring
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((((hcont_g.sub continuous_const).inner continuous_const).norm).intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hpt
  have hEval : ∫ t in (0 : ℝ)..1, (Real.exp (L₁ * ‖y - x‖ * t) - 1) =
      (Real.exp (L₁ * ‖y - x‖) - 1) / (L₁ * ‖y - x‖) - 1 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        intervalIntegrable_const,
      intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) (mul_pos hL₁ hyx_pos).ne',
      integral_exp]
    simp [div_eq_inv_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (hint_le.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, hEval]
  unfold genDescentPhi
  field_simp [hL₁.ne', hyx_pos.ne']
  ring

/-! ### `(L₀, L₁)` polynomially modifiable smoothness and canonical examples -/

/-- **`(L₀, L₁)` polynomially modifiable smoothness**: `f` is `C²` and admits a positive sequence
`ℓ_k → 0` and a polynomial `P : Polynomial ℝ` nonnegative on `[0, ∞)` such that `f` is
`(P(1 / ℓ_k), ℓ_k)`-smooth for every `k`. -/
def IsPolyModifiableSmooth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ (ℓ : ℕ → ℝ) (P : Polynomial ℝ),
    (∀ k, 0 < ℓ k) ∧ Tendsto ℓ atTop (𝓝 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ P.eval t) ∧
    ∀ k, IsL0L1GenSmooth (P.eval (1 / ℓ k)) (ℓ k) f

theorem isPolyModifiableSmooth_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPolyModifiableSmooth f = (ContDiff ℝ 2 f ∧ ∃ (ℓ : ℕ → ℝ) (P : Polynomial ℝ),
      (∀ k, 0 < ℓ k) ∧ Tendsto ℓ atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ P.eval t) ∧
      ∀ k, IsL0L1GenSmooth (P.eval (1 / ℓ k)) (ℓ k) f) := by
  rfl

@[simp, grind =]
theorem isPolyModifiableSmooth_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPolyModifiableSmooth f ↔ ContDiff ℝ 2 f ∧ ∃ (ℓ : ℕ → ℝ) (P : Polynomial ℝ),
      (∀ k, 0 < ℓ k) ∧ Tendsto ℓ atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ P.eval t) ∧
      ∀ k, IsL0L1GenSmooth (P.eval (1 / ℓ k)) (ℓ k) f :=
  Iff.rfl

/-- Every `C²` `L`-smooth function is `(L₀, L₁)` polynomially modifiable smooth. -/
theorem isPolyModifiableSmooth_of_isLSmooth {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC2 : ContDiff ℝ 2 f) (hL : IsLSmooth L f) : IsPolyModifiableSmooth f := by
  have hgen := isL0L1GenSmooth_of_contDiff_two_of_isLSmooth hC2 hL
  refine ⟨hC2, fun k ↦ 1 / ((k : ℝ) + 1), Polynomial.C (max L 0),
    fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun t _ ↦ by simp, fun k ↦ ⟨hC2, fun x ↦ ?_⟩⟩
  simp only [Polynomial.eval_C]
  have hx := hgen.2 x
  have hpos : 0 ≤ (1 / ((k : ℝ) + 1)) * ‖gradient f x‖ := by positivity
  linarith

/-! #### Univariate polynomials are polynomially modifiable smooth -/

private theorem eval_abs_coeff_poly_nonneg (Q : Polynomial ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * r ^ i :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

private theorem abs_eval_le_sum_abs_coeff_mul_pow (Q : Polynomial ℝ) (x : ℝ) :
    |Q.eval x| ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * |x| ^ i := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_pow]

private theorem exists_leading_lower_bound (Q : Polynomial ℝ) (hQ : 1 ≤ Q.natDegree) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ t : ℝ, R₀ ≤ |t| →
      (|Q.leadingCoeff| / 2) * |t| ^ Q.natDegree ≤ |Q.eval t| := by
  set m := Q.natDegree
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h, m] at hQ
  have ha_pos : 0 < |Q.leadingCoeff| := abs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 hQ_ne)
  set S := ∑ i ∈ Finset.range m, |Q.coeff i|
  refine ⟨max 1 (2 * S / |Q.leadingCoeff| + 1), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have ht_pos : 0 < |t| := by linarith
  have htS : 2 * S / |Q.leadingCoeff| ≤ |t| := by
    have hle : 2 * S / |Q.leadingCoeff| ≤ max 1 (2 * S / |Q.leadingCoeff| + 1) :=
      le_trans (by linarith) (le_max_right 1 _)
    exact hle.trans ht
  have hdecomp : Q.eval t = Q.leadingCoeff * t ^ m +
      ∑ i ∈ Finset.range m, Q.coeff i * t ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
  have hrem : |∑ i ∈ Finset.range m, Q.coeff i * t ^ i| ≤ S * |t| ^ (m - 1) := by
    calc |∑ i ∈ Finset.range m, Q.coeff i * t ^ i|
        ≤ ∑ i ∈ Finset.range m, |Q.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, |Q.coeff i| * |t| ^ (m - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_pow]
          have hi_le : i ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hi_le) (abs_nonneg _)
      _ = S * |t| ^ (m - 1) := by rw [← Finset.sum_mul]
  have hpow_m : |t| ^ (m - 1) * |t| = |t| ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hQ]
  have hrem_half : S * |t| ^ (m - 1) ≤ (|Q.leadingCoeff| / 2) * |t| ^ m := by
    have h1 : 2 * S ≤ |Q.leadingCoeff| * |t| := by
      have := (div_le_iff₀ ha_pos).1 htS
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht_pos.le (m - 1))
    calc S * |t| ^ (m - 1) = (2 * S * |t| ^ (m - 1)) / 2 := by ring
      _ ≤ (|Q.leadingCoeff| * |t| * |t| ^ (m - 1)) / 2 := by linarith
      _ = (|Q.leadingCoeff| / 2) * (|t| ^ (m - 1) * |t|) := by ring
      _ = (|Q.leadingCoeff| / 2) * |t| ^ m := by rw [hpow_m]
  have hmain : |Q.leadingCoeff * t ^ m| = |Q.leadingCoeff| * |t| ^ m := by
    rw [abs_mul, abs_pow]
  have htri : |Q.leadingCoeff * t ^ m| - |∑ i ∈ Finset.range m, Q.coeff i * t ^ i| ≤
      |Q.eval t| := by
    have h := abs_add_le (Q.eval t) (-(∑ i ∈ Finset.range m, Q.coeff i * t ^ i))
    have hcancel : Q.eval t + -(∑ i ∈ Finset.range m, Q.coeff i * t ^ i) =
        Q.leadingCoeff * t ^ m := by linarith
    rw [hcancel, abs_neg] at h
    linarith
  linarith

/-- Euclidean gradient on `ℝ¹` (`EuclideanSpace ℝ (Fin 1)`) of a scalar function composed with the
unique coordinate projection. -/
theorem hasGradientAt_fin1_comp {φ φ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hd : HasDerivAt φ (φ' (x 0)) (x 0)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0))
      (EuclideanSpace.single 0 (φ' (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := hd.comp_hasFDerivAt x hproj
  refine hcomp.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Operator norm of the Fréchet derivative of a single-coordinate map on `ℝ¹` equals the absolute
value of its scalar derivative. -/
theorem norm_fderiv_fin1_single {ψ ψ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hd : HasDerivAt ψ (ψ' (x 0)) (x 0)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (ψ (z 0))) x‖ =
      |ψ' (x 0)| := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hψ_fderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ψ (z 0))
      (ψ' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    hd.comp_hasFDerivAt x hproj
  have hsmul := hψ_fderiv.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      ψ (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      fun z ↦ EuclideanSpace.single (0 : Fin 1) (ψ (z 0)) := by
    ext z i
    fin_cases i
    simp
  rw [hfun] at hsmul
  have hfderiv : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (ψ (z 0)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (ψ' (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
    refine hsmul.congr_fderiv ?_
    ext v i
    fin_cases i
    simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  rw [hfderiv.fderiv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    have hv : |v 0| = ‖v‖ := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    simp [ContinuousLinearMap.smulRight_apply, norm_smul, hv, mul_comm]
  · have hle := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
      (ψ' (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).le_opNorm
        (EuclideanSpace.single 0 1)
    simpa [ContinuousLinearMap.smulRight_apply, norm_smul] using hle

/-- **Every real univariate polynomial is `(L₀, L₁)` polynomially modifiable smooth** on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isPolyModifiableSmooth_polynomial (R : Polynomial ℝ) :
    IsPolyModifiableSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ R.eval (x 0)) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ R.eval (x 0)
  let Q := R.derivative
  let Q' := Q.derivative
  have hC_smooth : ∀ m : ℕ∞, ContDiff ℝ m f := fun m ↦ by
    have hR : ContDiff ℝ m (fun t : ℝ ↦ R.eval t) := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
        R.contDiff_aeval (𝕜 := ℝ) (n := m)
    exact hR.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient f x = EuclideanSpace.single 0 (Q.eval (x 0)) := fun x ↦
    (hasGradientAt_fin1_comp (φ := fun t ↦ R.eval t) (φ' := fun t ↦ Q.eval t)
      (R.hasDerivAt (x 0))).gradient
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖gradient f x‖ = |Q.eval (x 0)| := fun x ↦ by
    rw [hgrad x]
    simp
  have hhess_norm : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (gradient f) x‖ = |Q'.eval (x 0)| := fun x ↦ by
    have hfun : gradient f = fun z ↦ EuclideanSpace.single 0 (Q.eval (z 0)) :=
      funext hgrad
    rw [hfun]
    exact norm_fderiv_fin1_single (ψ := fun t ↦ Q.eval t) (ψ' := fun t ↦ Q'.eval t)
      (Q.hasDerivAt (x 0))
  by_cases hdeg : Q.natDegree = 0
  · have hQ'0 : Q' = 0 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      change Q.derivative = 0
      rw [hC, Polynomial.derivative_C]
    refine ⟨hC_smooth 2, fun k ↦ 1 / ((k : ℝ) + 1), 0,
      fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun _ _ ↦ by simp, fun k ↦ ⟨hC_smooth 2, fun x ↦ ?_⟩⟩
    rw [hhess_norm x, hQ'0]
    simp only [Polynomial.eval_zero, abs_zero]
    positivity
  · have hQ1 : 1 ≤ Q.natDegree := Nat.one_le_iff_ne_zero.2 hdeg
    obtain ⟨R₀, hR₀1, hR₀⟩ := exists_leading_lower_bound Q hQ1
    have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ1
    have ha_pos : 0 < |Q.leadingCoeff| := abs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 hQ_ne)
    set M := ∑ i ∈ Finset.range (Q'.natDegree + 1), |Q'.coeff i|
    have hQ'_deg : Q'.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
    have hQ'_upper : ∀ t : ℝ, 1 ≤ |t| → |Q'.eval t| ≤ M * |t| ^ (Q.natDegree - 1) :=
      fun t ht1 ↦ by
        calc |Q'.eval t|
            ≤ ∑ i ∈ Finset.range (Q'.natDegree + 1), |Q'.coeff i| * |t| ^ i :=
              abs_eval_le_sum_abs_coeff_mul_pow Q' t
          _ ≤ ∑ i ∈ Finset.range (Q'.natDegree + 1), |Q'.coeff i| * |t| ^ (Q.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_le : i ≤ Q.natDegree - 1 :=
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hQ'_deg
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hi_le) (abs_nonneg _)
          _ = M * |t| ^ (Q.natDegree - 1) := by rw [← Finset.sum_mul]
    let B : Polynomial ℝ :=
      Polynomial.C R₀ + Polynomial.C (2 * M / |Q.leadingCoeff|) * Polynomial.X
    let P : Polynomial ℝ :=
      ∑ i ∈ Finset.range (Q'.natDegree + 1), Polynomial.C |Q'.coeff i| * B ^ i
    have hB_eval : ∀ s : ℝ, B.eval s = R₀ + (2 * M / |Q.leadingCoeff|) * s := fun s ↦ by
      simp [B]
    have hP_eval : ∀ s : ℝ, P.eval s =
        ∑ i ∈ Finset.range (Q'.natDegree + 1), |Q'.coeff i| * (B.eval s) ^ i := fun s ↦ by
      dsimp only [P]
      induction Finset.range (Q'.natDegree + 1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, ih]
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨hC_smooth 2, fun k ↦ 1 / ((k : ℝ) + 1), P,
      fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun s hs ↦ ?_, fun k ↦ ⟨hC_smooth 2, fun x ↦ ?_⟩⟩
    · rw [hP_eval s]
      have hBs : 0 ≤ B.eval s := by
        rw [hB_eval s]
        positivity
      exact eval_abs_coeff_poly_nonneg Q' hBs
    · set ℓ := (1 : ℝ) / ((k : ℝ) + 1)
      have hℓ_pos : 0 < ℓ := by positivity
      rw [hhess_norm x, hgrad_norm x]
      set t := x 0
      set rad := B.eval (1 / ℓ)
      have hrad_eq : rad = R₀ + (2 * M / |Q.leadingCoeff|) * (1 / ℓ) := hB_eval (1 / ℓ)
      have hrad_ge_R₀ : R₀ ≤ rad := by
        rw [hrad_eq]
        have : 0 ≤ (2 * M / |Q.leadingCoeff|) * (1 / ℓ) := by positivity
        linarith
      by_cases ht : |t| ≤ rad
      · have hP_nn : 0 ≤ ℓ * |Q.eval t| := by positivity
        have hle_P : |Q'.eval t| ≤ P.eval (1 / ℓ) := by
          rw [hP_eval (1 / ℓ)]
          refine (abs_eval_le_sum_abs_coeff_mul_pow Q' t).trans ?_
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht i) (abs_nonneg _)
        linarith
      · push Not at ht
        have ht_R₀ : R₀ ≤ |t| := hrad_ge_R₀.trans ht.le
        have ht1 : 1 ≤ |t| := hR₀1.trans ht_R₀
        have ht_pos : 0 < |t| := by linarith
        have ht_M : (2 * M / |Q.leadingCoeff|) * (1 / ℓ) ≤ |t| := by
          linarith [show 0 ≤ R₀ by linarith]
        have hQ_lo := hR₀ t ht_R₀
        have hQ'_hi := hQ'_upper t ht1
        have hP_nn : 0 ≤ P.eval (1 / ℓ) := by
          rw [hP_eval (1 / ℓ)]
          exact eval_abs_coeff_poly_nonneg Q' (by linarith)
        have hpow_m : |t| ^ (Q.natDegree - 1) * |t| = |t| ^ Q.natDegree := by
          rw [← pow_succ, Nat.sub_add_cancel hQ1]
        have hratio : M * |t| ^ (Q.natDegree - 1) ≤
            ℓ * ((|Q.leadingCoeff| / 2) * |t| ^ Q.natDegree) := by
          have h1 : 2 * M ≤ ℓ * |Q.leadingCoeff| * |t| := by
            have h2 := (div_le_iff₀ ha_pos).1
              (show 2 * M / |Q.leadingCoeff| ≤ |t| * ℓ by
                have hm := mul_le_mul_of_nonneg_right ht_M hℓ_pos.le
                have hcancel : (2 * M / |Q.leadingCoeff|) * (1 / ℓ) * ℓ =
                    2 * M / |Q.leadingCoeff| := by field_simp [hℓ_pos.ne']
                linarith)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht_pos.le (Q.natDegree - 1))
          calc M * |t| ^ (Q.natDegree - 1)
              = (2 * M * |t| ^ (Q.natDegree - 1)) / 2 := by ring
            _ ≤ (ℓ * |Q.leadingCoeff| * |t| * |t| ^ (Q.natDegree - 1)) / 2 := by linarith
            _ = ℓ * ((|Q.leadingCoeff| / 2) * (|t| ^ (Q.natDegree - 1) * |t|)) := by ring
            _ = ℓ * ((|Q.leadingCoeff| / 2) * |t| ^ Q.natDegree) := by rw [hpow_m]
        have hle_ℓ : |Q'.eval t| ≤ ℓ * |Q.eval t| :=
          hQ'_hi.trans (hratio.trans (mul_le_mul_of_nonneg_left hQ_lo hℓ_pos.le))
        linarith

/-! #### `ℓ_p^p` norm powers `(1 / p) ∑_i |x_i|^p` are polynomially modifiable smooth -/

/-- The `ℓ_p^p` objective `f(x) = (1 / p) * ∑_{i=1}^n |x_i| ^ p` on `EuclideanSpace ℝ (Fin n)` for
real exponent `p : ℝ`. -/
def lpNormPowObj (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / p) * ∑ i : Fin n, |x i| ^ p

/-- Definitional unfolding of `lpNormPowObj`. -/
theorem lpNormPowObj_def (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNormPowObj n p x = (1 / p) * ∑ i : Fin n, |x i| ^ p := by
  rfl

private theorem hasDerivAt_mul_abs_rpow {q : ℝ} (hq : 0 ≤ q) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r * |r| ^ q) ((q + 1) * |s| ^ q) s := by
  rcases eq_or_lt_of_le hq with h0 | hq_pos
  · subst h0
    simpa using hasDerivAt_id' s
  · rcases lt_trichotomy s 0 with hs | rfl | hs
    · have heq : (fun r : ℝ ↦ r * |r| ^ q) =ᶠ[𝓝 s] fun r ↦ -((-r) ^ (q + 1)) := by
        filter_upwards [gt_mem_nhds hs] with r hr
        have hnr : 0 ≤ -r := (neg_pos.2 hr).le
        have hpow : (-r) ^ (q + 1) = (-r) * (-r) ^ q := by
          rw [add_comm, Real.rpow_one_add' hnr (by linarith)]
        rw [abs_of_neg hr, hpow]
        ring
      have hd := (((hasDerivAt_id s).neg.rpow_const
        (Or.inl (neg_pos.2 hs).ne')).neg).congr_of_eventuallyEq heq
      refine hd.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq, add_sub_cancel_right]
      rw [abs_of_neg hs]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add, sub_zero, abs_zero, Real.zero_rpow hq_pos.ne', mul_zero, smul_eq_mul]
      have htend : Tendsto (fun t : ℝ ↦ |t| ^ q) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ q) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le
        simpa [Real.zero_rpow hq_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    · have heq : (fun r : ℝ ↦ r * |r| ^ q) =ᶠ[𝓝 s] fun r ↦ r ^ (q + 1) := by
        filter_upwards [lt_mem_nhds hs] with r hr
        rw [abs_of_pos hr, add_comm q 1, Real.rpow_one_add' hr.le (by linarith)]
      have hd := ((hasDerivAt_id s).rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq heq
      refine hd.congr_deriv ?_
      simp only [id_eq, add_sub_cancel_right, one_mul]
      rw [abs_of_pos hs]

private theorem contDiff_two_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun r : ℝ ↦ |r| ^ p) := by
  have hp1 : 1 < p := by linarith
  have hq : 0 ≤ p - 2 := by linarith
  have hd1 : ∀ s, HasDerivAt (fun r : ℝ ↦ |r| ^ p) (p * (s * |s| ^ (p - 2))) s := fun s ↦
    (hasDerivAt_abs_rpow s hp1).congr_deriv (by ring)
  have hd2 : ∀ s, HasDerivAt (fun r : ℝ ↦ p * (r * |r| ^ (p - 2)))
      (p * ((p - 1) * |s| ^ (p - 2))) s := fun s ↦ by
    refine ((hasDerivAt_mul_abs_rpow hq s).const_mul p).congr_deriv ?_
    have hsub : p - 2 + 1 = p - 1 := by ring
    rw [hsub]
  have hderiv1 : deriv (fun r : ℝ ↦ |r| ^ p) =
      fun r ↦ p * (r * |r| ^ (p - 2)) := funext fun s ↦ (hd1 s).deriv
  have hderiv2 : deriv (fun r : ℝ ↦ p * (r * |r| ^ (p - 2))) =
      fun r ↦ p * ((p - 1) * |r| ^ (p - 2)) := funext fun s ↦ (hd2 s).deriv
  have hc1 : ContDiff ℝ 1 (fun r : ℝ ↦ p * (r * |r| ^ (p - 2))) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hd2 s).differentiableAt, by simp, ?_⟩
    rw [hderiv2, contDiff_zero]
    exact continuous_const.mul (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq))
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (hd1 s).differentiableAt, by simp, hderiv1 ▸ hc1⟩

private theorem rpow_le_one_add_pow_ceil {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) :
    u ^ q ≤ 1 + u ^ ⌈q⌉₊ := by
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ q ≤ 1 := by
      calc u ^ q ≤ 1 ^ q := Real.rpow_le_rpow hu hu1 hq
        _ = 1 := Real.one_rpow q
    linarith [pow_nonneg hu ⌈q⌉₊]
  · push Not at hu1
    have h1 : u ^ q ≤ u ^ ⌈q⌉₊ := by
      rw [← Real.rpow_natCast u ⌈q⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil q)
    linarith

/-- Operator norm bound for a diagonal continuous linear map on `EuclideanSpace ℝ (Fin n)` with
diagonal weights bounded in absolute value by `B ≥ 0`. -/
theorem norm_diagonal_clm_le {n : ℕ} {w : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, |w i| ≤ B) :
    ‖∑ i : Fin n, (w i) •
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hv_apply : (∑ i : Fin n, (w i) •
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))) v =
      WithLp.toLp 2 (fun j : Fin n ↦ w j * v j) := by
    ext j
    simp [ContinuousLinearMap.smulRight_apply, Pi.single_apply, mul_comm]
  rw [hv_apply]
  have hsq : ‖WithLp.toLp 2 (fun j : Fin n ↦ w j * v j)‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin n ↦ w j * v j)),
    mul_nonneg hB (norm_nonneg v)]

/-- **The `ℓ_p^p` objective `lpNormPowObj n p` is `(L₀, L₁)` polynomially modifiable smooth** for
every dimension `n` and real exponent `p ≥ 2`. -/
theorem isPolyModifiableSmooth_lpNormPow (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    IsPolyModifiableSmooth (lpNormPowObj n p) := by
  have hp_pos : 0 < p := by linarith
  have hp1_lt : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hq : 0 ≤ p - 2 := by linarith
  have hC2_1d : ContDiff ℝ 2 (fun r : ℝ ↦ (1 / p) * |r| ^ p) :=
    contDiff_const.mul (contDiff_two_abs_rpow hp)
  have hC2 : ContDiff ℝ 2 (lpNormPowObj n p) := by
    have heq : lpNormPowObj n p = fun x ↦ ∑ i : Fin n, (1 / p) * |x i| ^ p := by
      ext x; simp [lpNormPowObj, Finset.mul_sum]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ hC2_1d.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  have hgrad_at : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (lpNormPowObj n p)
        (WithLp.toLp 2 (fun i : Fin n ↦ x i * |x i| ^ (p - 2))) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (1 / p) * |z i| ^ p)
        (∑ i : Fin n, (x i * |x i| ^ (p - 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hd1 := (hasDerivAt_abs_rpow (x i) hp1_lt).const_mul (1 / p)
      have hd1' : HasDerivAt (fun r : ℝ ↦ (1 / p) * |r| ^ p)
          (x i * |x i| ^ (p - 2)) (x i) := by
        refine hd1.congr_deriv ?_
        field_simp [hp_pos.ne']
      have hcomp := hd1'.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext v
      simp
    have hf_eq : lpNormPowObj n p = fun z ↦ ∑ i : Fin n, (1 / p) * |z i| ^ p := by
      ext z; simp [lpNormPowObj, Finset.mul_sum]
    rw [hf_eq]
    refine hsum.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
  have hgrad : gradient (lpNormPowObj n p) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i * |x i| ^ (p - 2)) :=
    funext fun x ↦ (hgrad_at x).gradient
  have hhess_at : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (gradient (lpNormPowObj n p))
        (∑ i : Fin n, ((p - 1) * |x i| ^ (p - 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i 1))) x := fun x ↦ by
    have hgrad_sum : gradient (lpNormPowObj n p) = fun z ↦
        ∑ i : Fin n, (z i * |z i| ^ (p - 2)) • EuclideanSpace.single i (1 : ℝ) := by
      ext z j
      rw [hgrad]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hgrad_sum]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hd2_1d : HasDerivAt (fun r : ℝ ↦ r * |r| ^ (p - 2))
        ((p - 1) * |x i| ^ (p - 2)) (x i) := by
      refine (hasDerivAt_mul_abs_rpow hq (x i)).congr_deriv ?_
      have hsub : p - 2 + 1 = p - 1 := by ring
      rw [hsub]
    have hd2 := hd2_1d.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hsmul := hd2.smul_const (EuclideanSpace.single i (1 : ℝ))
    refine hsmul.congr_fderiv ?_
    ext v j
    simp [ContinuousLinearMap.smulRight_apply, mul_assoc, mul_comm]
  let d : ℕ := ⌈p - 2⌉₊
  let P : Polynomial ℝ :=
    Polynomial.C (p - 1) * (1 + (Polynomial.C (p - 1) * Polynomial.X) ^ d)
  have hP_eval : ∀ s : ℝ, P.eval s = (p - 1) * (1 + ((p - 1) * s) ^ d) := fun s ↦ by
    simp [P]
  refine ⟨hC2, fun m ↦ 1 / ((m : ℝ) + 1), P,
    fun m ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun s hs ↦ by rw [hP_eval]; positivity,
    fun m ↦ ⟨hC2, fun x ↦ ?_⟩⟩
  set ℓ := (1 : ℝ) / ((m : ℝ) + 1)
  have hℓ_pos : 0 < ℓ := by positivity
  rw [(hhess_at x).fderiv, hP_eval (1 / ℓ)]
  set B := (p - 1) * (1 + ((p - 1) * (1 / ℓ)) ^ d) + ℓ * ‖gradient (lpNormPowObj n p) x‖
  refine norm_diagonal_clm_le (by positivity : 0 ≤ B) fun i ↦ ?_
  have hw_nn : 0 ≤ (p - 1) * |x i| ^ (p - 2) :=
    mul_nonneg hp1_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg hw_nn]
  by_cases hxi : |x i| ≤ (p - 1) * (1 / ℓ)
  · have hrpow : |x i| ^ (p - 2) ≤ ((p - 1) * (1 / ℓ)) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg _) hxi hq
    have hceil : ((p - 1) * (1 / ℓ)) ^ (p - 2) ≤ 1 + ((p - 1) * (1 / ℓ)) ^ d :=
      rpow_le_one_add_pow_ceil (by positivity) hq
    have hp1_le : (p - 1) * |x i| ^ (p - 2) ≤ (p - 1) * (1 + ((p - 1) * (1 / ℓ)) ^ d) :=
      mul_le_mul_of_nonneg_left (hrpow.trans hceil) hp1_pos.le
    have hnn : 0 ≤ ℓ * ‖gradient (lpNormPowObj n p) x‖ := by positivity
    linarith
  · push Not at hxi
    have hxi_pos : 0 < |x i| := lt_of_le_of_lt (by positivity) hxi
    have hk_le : p - 1 ≤ ℓ * |x i| := by
      have hm := mul_le_mul_of_nonneg_left hxi.le hℓ_pos.le
      have hc : ℓ * ((p - 1) * (1 / ℓ)) = p - 1 := by field_simp [hℓ_pos.ne']
      linarith
    have hpow_id : |x i| * |x i| ^ (p - 2) = |x i| ^ (p - 1) := by
      have h := (Real.rpow_one_add' hxi_pos.le (by linarith : 1 + (p - 2) ≠ 0)).symm
      simpa [show 1 + (p - 2) = p - 1 by ring] using h
    have hcoord_grad : |x i| ^ (p - 1) ≤ ‖gradient (lpNormPowObj n p) x‖ := by
      have hsq : (|x i| ^ (p - 1)) ^ 2 ≤ ‖gradient (lpNormPowObj n p) x‖ ^ 2 := by
        rw [hgrad, EuclideanSpace.norm_sq_eq]
        have hterm : (|x i| ^ (p - 1)) ^ 2 = ‖x i * |x i| ^ (p - 2)‖ ^ 2 := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            hpow_id]
        rw [hterm]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖x j * |x j| ^ (p - 2)‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [← Real.sqrt_sq (Real.rpow_nonneg (abs_nonneg _) _), ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have h1 : (p - 1) * |x i| ^ (p - 2) ≤ ℓ * |x i| ^ (p - 1) := by
      calc (p - 1) * |x i| ^ (p - 2)
          ≤ (ℓ * |x i|) * |x i| ^ (p - 2) :=
            mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg (abs_nonneg _) _)
        _ = ℓ * (|x i| * |x i| ^ (p - 2)) := by ring
        _ = ℓ * |x i| ^ (p - 1) := by rw [hpow_id]
    have h2 : ℓ * |x i| ^ (p - 1) ≤ ℓ * ‖gradient (lpNormPowObj n p) x‖ :=
      mul_le_mul_of_nonneg_left hcoord_grad hℓ_pos.le
    have hP_nn : 0 ≤ (p - 1) * (1 + ((p - 1) * (1 / ℓ)) ^ d) := by positivity
    linarith

end Papers.arxiv_2608_00482

end

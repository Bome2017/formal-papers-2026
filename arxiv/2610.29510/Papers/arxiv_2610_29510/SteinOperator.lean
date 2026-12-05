module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2610_29510.ScoringRule

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Stein Operators Induced by Proper Scoring Rules

This module formalizes Stein operators induced by operator-generated proper scoring rules, their
domains, Stein's identity, Stein pairs, and the Gaussian contraction counterexample (Section 2.3,
Section 3.2, and Appendix A.2 of `arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.steinDiff`: the difference operator
  `D_θ f(x) = (p θ x)⁻¹ • (L (f * p θ) x - f x • L (p θ) x)` and its algebraic properties.
- `Papers.arxiv_2610_29510.yHess`,
  `Papers.arxiv_2610_29510.IsNegDefAt`,
  `Papers.arxiv_2610_29510.IsNegDef`: the Hessian `h_{yy}(x, y)` of `y ↦ h x y` and pointwise
  negative definiteness.
- `Papers.arxiv_2610_29510.steinOp`,
  `Papers.arxiv_2610_29510.IsAEEqCongr`: the induced Stein operator `A_θ`, its subspace
  linearity, and almost-everywhere congruence.
- `Papers.arxiv_2610_29510.modelMeasure`,
  `Papers.arxiv_2610_29510.domSteinOp`,
  `Papers.arxiv_2610_29510.IsSteinClass`,
  `Papers.arxiv_2610_29510.IsSteinPair`: model probability measures, the `L²(p_θ)` domain
  `Dom A_θ`, Stein classes `F_θ`, and Stein pairs `(A_θ, F_θ)`.
- `Papers.arxiv_2610_29510.HasCommutation`,
  `Papers.arxiv_2610_29510.partialDeriv_unifiedScoringRule_eq_steinOp`,
  `Papers.arxiv_2610_29510.densityExpect_steinOp_eq_zero`: commutation of parameter
  differentiation with `L` and `LStar`, first-order score identity
  `∂_{θ_j} S = A_θ ∂_{θ_j} log p_θ`, and Stein's identity `E_θ[A_θ f(X)] = 0`.
- `Papers.arxiv_2610_29510.densityExpect_steinOp_densityRatio_eq`,
  `Papers.arxiv_2610_29510.isSteinPair_of_densityRatio_mem`: Stein pair criterion via density
  ratios `p_{θ*} / p_θ ∈ F_θ`.
- `Papers.arxiv_2610_29510.normalDensity`,
  `Papers.arxiv_2610_29510.isParametricDensityModel_normal`,
  `Papers.arxiv_2610_29510.not_integrable_normal_steinOp_densityRatio`,
  `Papers.arxiv_2610_29510.integrable_normal_steinOp_log_densityRatio`: zero-mean univariate
  normal example showing failure of `p_{θ*} / p_θ ∈ F_θ` and recovery via `log (p_{θ*} / p_θ)`.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 2.3: `IsSteinClass`, `IsSteinPair`.
  - Section 3.2: `steinDiff`, `steinOp` (`eq:SteinOperator`), `HasCommutation`
    (`assumption:Commutation`), `partialDeriv_unifiedScoringRule_eq_steinOp` and
    `densityExpect_steinOp_eq_zero` (`thm:ScoringRuleStein`),
    `densityExpect_steinOp_densityRatio_eq` and `isSteinPair_of_densityRatio_mem`
    (`prp:SteinFormContraction`), and `normalDensity` (`exm:SteinFormContractionExampleNormal`).
  - Appendix A.2: `domSteinOp`, `IsSteinClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29510

open MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! ### Difference Operator `D_θ` -/

section SteinDifferential

variable {X : Type*} {d m : ℕ}
  {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
  {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}

/-- Difference operator `D_θ f(x) = (p θ x)⁻¹ • (L (f * p θ) x - f x • L (p θ) x)` associated
with a linear operator `L` and parametric density `p θ`. -/
noncomputable def steinDiff
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin m) :=
  (p θ x)⁻¹ • (L (fun z ↦ f z * p θ z) x - f x • L (p θ) x)

theorem steinDiff_def
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : X → ℝ) (x : X) :
    steinDiff L p θ f x =
      (p θ x)⁻¹ • (L (fun z ↦ f z * p θ z) x - f x • L (p θ) x) := rfl

theorem steinDiff_const {domL : Set (X → ℝ)} (hL : IsLinearOp domL L)
    (hpθ : p θ ∈ domL) (c : ℝ) (x : X) :
    steinDiff L p θ (fun _ ↦ c) x = 0 := by
  rw [steinDiff_def]
  have hsmul : (fun z ↦ c * p θ z) = c • p θ := rfl
  rw [hsmul, hL.map_smul c hpθ, Pi.smul_apply, sub_self, smul_zero]

theorem steinDiff_add {domL : Set (X → ℝ)} (hL : IsLinearOp domL L) {f g : X → ℝ}
    (hf : (fun z ↦ f z * p θ z) ∈ domL) (hg : (fun z ↦ g z * p θ z) ∈ domL) (x : X) :
    steinDiff L p θ (fun z ↦ f z + g z) x =
      steinDiff L p θ f x + steinDiff L p θ g x := by
  rw [steinDiff_def, steinDiff_def, steinDiff_def]
  have hadd : (fun z ↦ (f z + g z) * p θ z) =
      (fun z ↦ f z * p θ z) + (fun z ↦ g z * p θ z) :=
    funext fun z ↦ add_mul (f z) (g z) (p θ z)
  rw [hadd, hL.map_add hf hg, Pi.add_apply, add_smul, ← smul_add]
  congr 1
  abel

theorem steinDiff_smul {domL : Set (X → ℝ)} (hL : IsLinearOp domL L) (c : ℝ) {f : X → ℝ}
    (hf : (fun z ↦ f z * p θ z) ∈ domL) (x : X) :
    steinDiff L p θ (fun z ↦ c * f z) x = c • steinDiff L p θ f x := by
  rw [steinDiff_def, steinDiff_def]
  have hsmul : (fun z ↦ (c * f z) * p θ z) = c • (fun z ↦ f z * p θ z) :=
    funext fun z ↦ mul_assoc c (f z) (p θ z)
  rw [hsmul, hL.map_smul c hf, Pi.smul_apply, mul_smul, ← smul_sub, smul_comm]

theorem steinDiff_neg {domL : Set (X → ℝ)} (hL : IsLinearOp domL L) {f : X → ℝ}
    (hf : (fun z ↦ f z * p θ z) ∈ domL) (x : X) :
    steinDiff L p θ (fun z ↦ -f z) x = -steinDiff L p θ f x := by
  have hneg : (fun z ↦ -f z) = (fun z ↦ (-1 : ℝ) * f z) := funext fun z ↦ by ring
  rw [hneg, steinDiff_smul hL (-1 : ℝ) hf x, neg_one_smul]

theorem steinDiff_sub {domL : Set (X → ℝ)} (hL : IsLinearOp domL L) {f g : X → ℝ}
    (hf : (fun z ↦ f z * p θ z) ∈ domL) (hg : (fun z ↦ g z * p θ z) ∈ domL) (x : X) :
    steinDiff L p θ (fun z ↦ f z - g z) x =
      steinDiff L p θ f x - steinDiff L p θ g x := by
  have hsub : (fun z ↦ f z - g z) = (fun z ↦ f z + -g z) := funext fun z ↦ sub_eq_add_neg _ _
  have hgNeg : (fun z ↦ (-g z) * p θ z) ∈ domL := by
    have hEq : (fun z ↦ (-g z) * p θ z) = -(fun z ↦ g z * p θ z) :=
      funext fun z ↦ neg_mul (g z) (p θ z)
    rw [hEq]
    exact hL.neg_mem hg
  rw [hsub, steinDiff_add hL hf hgNeg x, steinDiff_neg hL hg x, ← sub_eq_add_neg]

/-- Identity `D_θ (p_{θ*} / p_θ)(x) = (p_{θ*}(x) / p_θ(x)) • (u_{θ*}(x) - u_θ(x))` where
`u_ϑ(x) = (p_ϑ(x))⁻¹ • L (p_ϑ) x`. -/
theorem steinDiff_densityRatio
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    {θ θStar : EuclideanSpace ℝ (Fin d)}
    (hpθ : ∀ z, p θ z ≠ 0) (hpθStar : ∀ z, p θStar z ≠ 0) (x : X) :
    steinDiff L p θ (fun z ↦ p θStar z / p θ z) x =
      (p θStar x / p θ x) •
        ((p θStar x)⁻¹ • L (p θStar) x - (p θ x)⁻¹ • L (p θ) x) := by
  rw [steinDiff_def]
  have hmul : (fun z ↦ (p θStar z / p θ z) * p θ z) = p θStar :=
    funext fun z ↦ div_mul_cancel₀ _ (hpθ z)
  rw [hmul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  have h1 : (p θStar x / p θ x) * (p θStar x)⁻¹ = (p θ x)⁻¹ := by
    field_simp [hpθ x, hpθStar x]
  rw [h1, mul_comm (p θ x)⁻¹ (p θStar x / p θ x)]

end SteinDifferential

/-! ### Hessian `h_{yy}` and Negative Definiteness -/

section HessianAndNegDef

variable {X : Type*} {m : ℕ}

/-- Second derivative `h_{yy}(x, y)` of `y ↦ h x y` on `EuclideanSpace ℝ (Fin m)` realized as the
Fréchet derivative of `yGrad h x` at `y`. -/
noncomputable def yHess (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ (yGrad h x) y

theorem yHess_def (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin m)) :
    yHess h x y = fderiv ℝ (yGrad h x) y := rfl

theorem yHess_neg_norm_sq (x : X) (y : EuclideanSpace ℝ (Fin m)) :
    yHess (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) x y =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  have hGrad : yGrad (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) x =
      fun w ↦ -w := by
    ext w
    have hEq : (fun u : EuclideanSpace ℝ (Fin m) ↦ -(1 / 2 : ℝ) * ‖u‖ ^ 2) =
        fun u ↦ ((-1 : ℝ) / 2) * ‖u‖ ^ 2 + 0 := funext fun u ↦ by ring
    rw [yGrad_def, hEq, TauCeti.gradient_mul_norm_sq_add]
    simp
  rw [yHess_def, hGrad]
  exact (hasFDerivAt_id y).neg.fderiv

theorem yHess_neg_norm_sq_apply (x : X) (y v : EuclideanSpace ℝ (Fin m)) :
    yHess (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) x y v = -v := by
  rw [yHess_neg_norm_sq, neg_apply, ContinuousLinearMap.id_apply]

/-- Pointwise negative definiteness of `h_{yy}(x, y)` at `(x, y)`. -/
def IsNegDefAt (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 → ⟪yHess h x y v, v⟫_ℝ < 0

lemma IsNegDefAt.lt_zero_of_ne_zero {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : X} {y v : EuclideanSpace ℝ (Fin m)} (hnd : IsNegDefAt h x y) (hv : v ≠ 0) :
    ⟪yHess h x y v, v⟫_ℝ < 0 :=
  hnd v hv

lemma IsNegDefAt.nonpos {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : X} {y : EuclideanSpace ℝ (Fin m)} (hnd : IsNegDefAt h x y)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪yHess h x y v, v⟫_ℝ ≤ 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hnd v hv).le

lemma IsNegDefAt.eq_zero_iff {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : X} {y : EuclideanSpace ℝ (Fin m)} (hnd : IsNegDefAt h x y)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪yHess h x y v, v⟫_ℝ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by subst hv; simp⟩
  by_contra hv
  exact (hnd v hv).ne h0

/-- Negative definiteness of `h_{yy}(x, y)` across `X × Y`. -/
def IsNegDef (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x, ∀ y ∈ Y, IsNegDefAt h x y

theorem isNegDef_neg_norm_sq (Y : Set (EuclideanSpace ℝ (Fin m))) :
    IsNegDef (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) Y := by
  intro x y _ v hv
  rw [yHess_neg_norm_sq_apply, inner_neg_left, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  linarith

private lemma concaveOn_yHess_nonpos {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ConcaveOn ℝ Y φ)
    (hDiff : ∀ y ∈ Y, DifferentiableAt ℝ φ y)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y) (hy' : DifferentiableAt ℝ (gradient φ) y)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ ≤ 0 := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hY y hy
  set r : ℝ := δ / (‖v‖ + 1)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hmem : ∀ t ∈ Set.Ioo (-r) r, y + t • v ∈ Y := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |t| < r := abs_lt.mpr ht
    calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
      _ < r * (‖v‖ + 1) := by gcongr
      _ = δ := div_mul_cancel₀ δ (by positivity)
  let g : ℝ → ℝ := fun t ↦ -φ (y + t • v)
  let g' : ℝ → ℝ := fun t ↦ -⟪gradient φ (y + t • v), v⟫_ℝ
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hgDeriv : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt g (g' t) t := by
    intro t ht
    have hcomp := (hDiff _ (hmem t ht)).hasGradientAt.hasFDerivAt.neg.comp_hasDerivAt t (hline t)
    change HasDerivAt g
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient φ (y + t • v)) v)) t
      at hcomp
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hgConv : ConvexOn ℝ (Set.Ioo (-r) r) g := by
    refine ⟨convex_Ioo (-r) r, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hlin : y + (a * s + b * t) • v = a • (y + s • v) + b • (y + t • v) := by
      calc y + (a * s + b * t) • v
          = (a + b) • y + (a * s + b * t) • v := by rw [hab, one_smul]
        _ = (a • y + b • y) + (a • (s • v) + b • (t • v)) := by
              rw [add_smul, add_smul, mul_smul, mul_smul]
        _ = a • (y + s • v) + b • (y + t • v) := by
              rw [smul_add, smul_add]; abel
    simp only [smul_eq_mul]
    change -φ (y + (a * s + b * t) • v) ≤ a * -φ (y + s • v) + b * -φ (y + t • v)
    rw [hlin]
    exact hφ.neg.2 (hmem s hs) (hmem t ht) ha hb hab
  have hgMono : MonotoneOn g' (Set.Ioo (-r) r) := by
    have hderiv_eq : Set.EqOn (deriv g) g' (Set.Ioo (-r) r) :=
      fun t ht ↦ (hgDeriv t ht).deriv
    exact (hgConv.monotoneOn_deriv fun t ht ↦ (hgDeriv t ht).differentiableAt).congr hderiv_eq
  have hg'Deriv : HasDerivAt g' (-⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ) 0 := by
    have hy0 : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hy'.hasFDerivAt
    have h1 : HasDerivAt (gradient φ ∘ fun s : ℝ ↦ y + s • v)
        (fderiv ℝ (gradient φ) y v) 0 :=
      hy0.comp_hasDerivAt 0 (hline 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ ⟪gradient φ (y + t • v), v⟫_ℝ)
        ⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ 0 := by
      simpa using HasDerivAt.inner ℝ h1 (hasDerivAt_const 0 v)
    exact h2.neg
  have hnonneg : 0 ≤ -⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ := by
    have htend := hg'Deriv.tendsto_slope_zero_right
    have hfreq : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (g' (0 + t) - g' 0) := by
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
      have htmem : 0 + t ∈ Set.Ioo (-r) r := by
        rw [zero_add]
        exact ⟨(neg_lt_zero.mpr hr_pos).trans ht.1, ht.2⟩
      have hle : g' 0 ≤ g' (0 + t) := hgMono h0mem htmem (by linarith [ht.1])
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
    exact ge_of_tendsto htend hfreq
  linarith

end HessianAndNegDef

/-! ### Induced Stein Operator `A_θ` and Almost-Everywhere Congruence -/

section SteinOperatorDef

variable {X : Type*} {d m : ℕ}

/-- Stein operator `A_θ` induced by `(L, LStar, h)` and parametric model `p`:
`A_θ f(x) = LStar(h_{yy}(·, u_θ) D_θ f)(x) - ⟪h_{yy}(x, u_θ(x)) D_θ f(x), u_θ(x)⟫` where
`u_θ(x) = (p θ x)⁻¹ • L (p θ) x`. -/
noncomputable def steinOp
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : X → ℝ) (x : X) : ℝ :=
  LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) x -
    ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x),
      (p θ x)⁻¹ • L (p θ) x⟫_ℝ

theorem steinOp_def
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : X → ℝ) (x : X) :
    steinOp L LStar h p θ f x =
      LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) x -
        ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x),
          (p θ x)⁻¹ • L (p θ) x⟫_ℝ := rfl

section Linearity

variable {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
  {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
  {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
  {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
  {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}

theorem steinOp_const (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hpθ : p θ ∈ domL) (c : ℝ) (x : X) :
    steinOp L LStar h p θ (fun _ ↦ c) x = 0 := by
  rw [steinOp_def]
  have hzero : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun _ ↦ c) z)) = 0 := by
    ext z
    rw [steinDiff_const hL hpθ c z, map_zero, Pi.zero_apply]
  rw [hzero, hLStar.map_zero, Pi.zero_apply, steinDiff_const hL hpθ c x, map_zero,
    inner_zero_left, sub_zero]

theorem steinOp_add (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    {f g : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL) (hgL : (fun z ↦ g z * p θ z) ∈ domL)
    (hfLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar)
    (hgLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) ∈ domLStar)
    (x : X) :
    steinOp L LStar h p θ (fun z ↦ f z + g z) x =
      steinOp L LStar h p θ f x + steinOp L LStar h p θ g x := by
  rw [steinOp_def, steinOp_def, steinOp_def]
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ f w + g w) z)) =
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) +
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) := by
    ext z
    rw [steinDiff_add hL hfL hgL z, map_add, Pi.add_apply]
  rw [hV, hLStar.map_add hfLStar hgLStar, Pi.add_apply, steinDiff_add hL hfL hgL x, map_add,
    inner_add_left]
  ring

theorem steinOp_smul (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (c : ℝ) {f : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL)
    (hfLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar)
    (x : X) :
    steinOp L LStar h p θ (fun z ↦ c * f z) x = c * steinOp L LStar h p θ f x := by
  rw [steinOp_def, steinOp_def]
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ c * f w) z)) =
      c • (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) := by
    ext z
    rw [steinDiff_smul hL c hfL z, map_smul, Pi.smul_apply]
  have hstar : starRingEnd ℝ c = c := rfl
  rw [hV, hLStar.map_smul c hfLStar, Pi.smul_apply, smul_eq_mul,
    steinDiff_smul hL c hfL x, map_smul, inner_smul_left, hstar]
  ring

theorem steinOp_neg (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    {f : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL)
    (hfLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar)
    (x : X) :
    steinOp L LStar h p θ (fun z ↦ -f z) x = -steinOp L LStar h p θ f x := by
  have hneg : (fun z ↦ -f z) = (fun z ↦ (-1 : ℝ) * f z) := funext fun z ↦ by ring
  rw [hneg, steinOp_smul hL hLStar (-1 : ℝ) hfL hfLStar x]
  ring

theorem steinOp_sub (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    {f g : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL) (hgL : (fun z ↦ g z * p θ z) ∈ domL)
    (hfLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar)
    (hgLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) ∈ domLStar)
    (x : X) :
    steinOp L LStar h p θ (fun z ↦ f z - g z) x =
      steinOp L LStar h p θ f x - steinOp L LStar h p θ g x := by
  have hsub : (fun z ↦ f z - g z) = (fun z ↦ f z + -g z) := funext fun z ↦ sub_eq_add_neg _ _
  have hgNegL : (fun z ↦ (-g z) * p θ z) ∈ domL := by
    have hEq : (fun z ↦ (-g z) * p θ z) = -(fun z ↦ g z * p θ z) :=
      funext fun z ↦ neg_mul (g z) (p θ z)
    rw [hEq]
    exact hL.neg_mem hgL
  have hgNegLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ -g w) z)) ∈ domLStar := by
    have hEq : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun w ↦ -g w) z)) =
        -(fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) := by
      ext z
      rw [steinDiff_neg hL hgL z, map_neg, Pi.neg_apply]
    rw [hEq]
    exact hLStar.neg_mem hgLStar
  rw [hsub, steinOp_add hL hLStar hfL hgNegL hfLStar hgNegLStar x,
    steinOp_neg hL hLStar hgL hgLStar x, sub_eq_add_neg]

end Linearity

/-- Almost-everywhere congruence of an operator `T : (X → E) → (X → F)` on domain `dom` with
respect to measure `μ`. -/
def IsAEEqCongr {E F : Type*} [MeasurableSpace X] (μ : Measure X)
    (dom : Set (X → E)) (T : (X → E) → (X → F)) : Prop :=
  ∀ {f g}, f ∈ dom → g ∈ dom → f =ᵐ[μ] g → T f =ᵐ[μ] T g

private lemma steinDiff_ae_eq_of_isAEEqCongr [MeasurableSpace X] {μ : Measure X}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    (hLCongr : IsAEEqCongr μ domL L)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) {f g : X → ℝ}
    (hfL : (fun z ↦ f z * p θ z) ∈ domL) (hgL : (fun z ↦ g z * p θ z) ∈ domL)
    (hfg : f =ᵐ[μ] g) :
    steinDiff L p θ f =ᵐ[μ] steinDiff L p θ g := by
  have hmul : (fun z ↦ f z * p θ z) =ᵐ[μ] (fun z ↦ g z * p θ z) :=
    hfg.mono fun z hz ↦ by dsimp only; rw [hz]
  have hL : L (fun z ↦ f z * p θ z) =ᵐ[μ] L (fun z ↦ g z * p θ z) :=
    hLCongr hfL hgL hmul
  filter_upwards [hfg, hL] with z hfz hLz
  simp only [steinDiff_def, hfz, hLz]

theorem steinOp_ae_eq_of_isAEEqCongr [MeasurableSpace X] {μ : Measure X}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) {f g : X → ℝ}
    (hfL : (fun z ↦ f z * p θ z) ∈ domL) (hgL : (fun z ↦ g z * p θ z) ∈ domL)
    (hfLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar)
    (hgLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) ∈ domLStar)
    (hfg : f =ᵐ[μ] g) :
    steinOp L LStar h p θ f =ᵐ[μ] steinOp L LStar h p θ g := by
  have hdf : steinDiff L p θ f =ᵐ[μ] steinDiff L p θ g :=
    steinDiff_ae_eq_of_isAEEqCongr hLCongr p θ hfL hgL hfg
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) =ᵐ[μ]
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) :=
    hdf.mono fun z hz ↦ by dsimp only; rw [hz]
  have hLStar : LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) =ᵐ[μ]
      LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) :=
    hLStarCongr hfLStar hgLStar hV
  filter_upwards [hLStar, hdf] with x hx1 hx2
  simp only [steinOp_def, hx1, hx2]

end SteinOperatorDef

/-! ### Model Measures and Appendix A.2 Domains -/

section ModelMeasureAndDomains

variable {X : Type*} [MeasurableSpace X] {d m : ℕ}

/-- Probability measure `P_q` induced by a nonnegative density `q` with respect to `μ`. -/
noncomputable def modelMeasure (μ : Measure X) (q : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (q x))

theorem modelMeasure_def (μ : Measure X) (q : X → ℝ) :
    modelMeasure μ q = μ.withDensity (fun x ↦ ENNReal.ofReal (q x)) := rfl

theorem isProbabilityMeasure_modelMeasure {μ : Measure X} {q : X → ℝ}
    (hq_meas : AEMeasurable q μ) (hq_nn : 0 ≤ᵐ[μ] q) (hq_int : ∫ x, q x ∂μ = 1) :
    IsProbabilityMeasure (modelMeasure μ q) := by
  have hq : Integrable q μ := by
    by_contra hnot
    rw [integral_undef hnot] at hq_int
    norm_num at hq_int
  have h1_int : Integrable (fun _ : X ↦ (1 : ℝ)) (modelMeasure μ q) := by
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hq_meas hq_nn]
    simpa using hq
  have hfin : IsFiniteMeasure (modelMeasure μ q) := by
    rcases integrable_const_iff.mp h1_int with h0 | hlt
    · norm_num at h0
    · exact hlt
  have hreal : (modelMeasure μ q).real Set.univ = 1 := by
    have hint1 : ∫ _ : X, (1 : ℝ) ∂(modelMeasure μ q) = 1 := by
      rw [modelMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hq_meas hq_nn]
      simpa using hq_int
    simpa using hint1
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (modelMeasure μ q) Set.univ),
    ← measureReal_def, hreal, ENNReal.ofReal_one]

theorem isProbabilityMeasure_modelMeasure_of_isParametricDensityModel
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsProbabilityMeasure (modelMeasure μ (p θ)) :=
  isProbabilityMeasure_modelMeasure (hp.measurable hθ).aemeasurable
    (Eventually.of_forall fun x ↦ (hp.pos hθ x).le) (hp.integral_eq_one hθ)

private lemma ae_eq_modelMeasure_of_ae_eq {μ : Measure X} {q : X → ℝ}
    (hq_meas : Measurable q) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    f =ᵐ[modelMeasure μ q] g := by
  rw [EventuallyEq, modelMeasure_def, ae_withDensity_iff hq_meas.ennreal_ofReal]
  filter_upwards [hfg] with x hx _
  exact hx

private lemma aestronglyMeasurable_of_memLp_modelMeasure {μ : Measure X} {q : X → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x)
    (hprob : IsProbabilityMeasure (modelMeasure μ q)) {f : X → ℝ}
    (hf : MemLp f 2 (modelMeasure μ q)) :
    AEStronglyMeasurable f μ := by
  have hf1 : Integrable f (modelMeasure μ q) := hf.integrable one_le_two
  rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hq_meas.aemeasurable (Eventually.of_forall fun x ↦ (hq_pos x).le)] at hf1
  have hinv : AEStronglyMeasurable (fun x ↦ (q x)⁻¹ * (q x * f x)) μ :=
    hq_meas.aemeasurable.inv.aestronglyMeasurable.mul hf1.aestronglyMeasurable
  exact hinv.congr (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ (hq_pos x).ne' (f x))

/-- Appendix A.2 domain `Dom A_θ ⊂ L²(p_θ)` of the induced Stein operator `A_θ`. -/
def domSteinOp (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Set (X → ℝ) :=
  {f : X → ℝ |
    MemLp f 2 (modelMeasure μ (p θ)) ∧
    (fun z ↦ f z * p θ z) ∈ domL ∧
    (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) ∈ domLStar ∧
    MemLp (LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)))
      2 (modelMeasure μ (p θ)) ∧
    MemLp (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z),
      (p θ z)⁻¹ • L (p θ) z⟫_ℝ) 2 (modelMeasure μ (p θ)) ∧
    Integrable (fun z ↦ p θ z *
      ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z),
        steinDiff L p θ f z⟫_ℝ) μ}

private lemma parallelogram_linear_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E →L[ℝ] E) (u v : E) :
    ⟪H (u + v), u + v⟫_ℝ + ⟪H (u - v), u - v⟫_ℝ = 2 * ⟪H u, u⟫_ℝ + 2 * ⟪H v, v⟫_ℝ := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

section DomSteinOpClosure

variable {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
  {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
  {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
  {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
  {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
  {h : X → EuclideanSpace ℝ (Fin m) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}

theorem domSteinOp.const_mem (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hpθ : p θ ∈ domL) (c : ℝ) :
    (fun _ ↦ c) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have : IsProbabilityMeasure (modelMeasure μ (p θ)) :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hV0 : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun _ ↦ c) z)) = 0 := by
    ext z
    rw [steinDiff_const hL hpθ c z, map_zero, Pi.zero_apply]
  refine ⟨memLp_const c, hL.smul_mem c hpθ, ?_, ?_, ?_, ?_⟩
  · rw [hV0]
    exact hLStar.zero_mem
  · rw [hV0, hLStar.map_zero]
    exact MemLp.zero
  · have hz : (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun _ ↦ c) z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) = 0 := by
      ext z
      rw [steinDiff_const hL hpθ c z, map_zero, inner_zero_left, Pi.zero_apply]
    rw [hz]
    exact MemLp.zero
  · simp only [steinDiff_const hL hpθ c, map_zero, inner_zero_left, mul_zero]
    exact integrable_zero _ _ μ

theorem domSteinOp.zero_mem (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hpθ : p θ ∈ domL) :
    (0 : X → ℝ) ∈ domSteinOp μ p domL L domLStar LStar h θ :=
  domSteinOp.const_mem hp hθ hL hLStar hpθ 0

theorem domSteinOp.smul_mem (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (c : ℝ) {f : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ c * f z) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ c * f w) z)) =
      c • (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) := by
    ext z
    rw [steinDiff_smul hL c hf.2.1 z, map_smul, Pi.smul_apply]
  have hstar : starRingEnd ℝ c = c := rfl
  refine ⟨hf.1.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : (fun z ↦ (c * f z) * p θ z) = c • (fun z ↦ f z * p θ z) :=
      funext fun z ↦ mul_assoc c (f z) (p θ z)
    rw [hmul]
    exact hL.smul_mem c hf.2.1
  · rw [hV]
    exact hLStar.smul_mem c hf.2.2.1
  · rw [hV, hLStar.map_smul c hf.2.2.1]
    exact hf.2.2.2.1.const_smul c
  · have hin : (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun w ↦ c * f w) z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) =
        c • (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ f z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) := by
      ext z
      rw [steinDiff_smul hL c hf.2.1 z, map_smul, inner_smul_left, hstar,
        Pi.smul_apply, smul_eq_mul]
    rw [hin]
    exact hf.2.2.2.2.1.const_smul c
  · have hquad : (fun z ↦ p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun w ↦ c * f w) z),
        steinDiff L p θ (fun w ↦ c * f w) z⟫_ℝ) =
        fun z ↦ (c * c) * (p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ f z), steinDiff L p θ f z⟫_ℝ) := by
      ext z
      rw [steinDiff_smul hL c hf.2.1 z, map_smul, inner_smul_left, inner_smul_right, hstar]
      ring
    rw [hquad]
    exact hf.2.2.2.2.2.const_mul (c * c)

theorem domSteinOp.neg_mem (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    {f : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ -f z) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have hneg : (fun z ↦ -f z) = (fun z ↦ (-1 : ℝ) * f z) := funext fun z ↦ by ring
  rw [hneg]
  exact domSteinOp.smul_mem hL hLStar (-1 : ℝ) hf

theorem domSteinOp.add_mem (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    (hNegSemi : ∀ z v, ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) v, v⟫_ℝ ≤ 0)
    {f g : X → ℝ}
    (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ f z + g z) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have hprob : IsProbabilityMeasure (modelMeasure μ (p θ)) :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ f w + g w) z)) =
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) +
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) := by
    ext z
    rw [steinDiff_add hL hf.2.1 hg.2.1 z, map_add, Pi.add_apply]
  refine ⟨hf.1.add hg.1, ?_, ?_, ?_, ?_, ?_⟩
  · have hadd : (fun z ↦ (f z + g z) * p θ z) =
        (fun z ↦ f z * p θ z) + (fun z ↦ g z * p θ z) :=
      funext fun z ↦ add_mul (f z) (g z) (p θ z)
    rw [hadd]
    exact hL.add_mem hf.2.1 hg.2.1
  · rw [hV]
    exact hLStar.add_mem hf.2.2.1 hg.2.2.1
  · rw [hV, hLStar.map_add hf.2.2.1 hg.2.2.1]
    exact hf.2.2.2.1.add hg.2.2.2.1
  · have hin : (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun w ↦ f w + g w) z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) =
        (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ f z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) +
        (fun z ↦ ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ g z), (p θ z)⁻¹ • L (p θ) z⟫_ℝ) := by
      ext z
      rw [steinDiff_add hL hf.2.1 hg.2.1 z, map_add, inner_add_left, Pi.add_apply]
    rw [hin]
    exact hf.2.2.2.2.1.add hg.2.2.2.2.1
  · have hp_meas := hp.measurable hθ
    have hp_pos := hp.pos hθ
    have hdf_meas : AEStronglyMeasurable (steinDiff L p θ f) μ :=
      hp_meas.aemeasurable.inv.aestronglyMeasurable.smul ((hL_meas _ hf.2.1).sub
        ((aestronglyMeasurable_of_memLp_modelMeasure hp_meas hp_pos hprob hf.1).smul
          (hL_meas _ hpθ)))
    have hdg_meas : AEStronglyMeasurable (steinDiff L p θ g) μ :=
      hp_meas.aemeasurable.inv.aestronglyMeasurable.smul ((hL_meas _ hg.2.1).sub
        ((aestronglyMeasurable_of_memLp_modelMeasure hp_meas hp_pos hprob hg.1).smul
          (hL_meas _ hpθ)))
    have hsum_meas : AEStronglyMeasurable
        (fun z ↦ steinDiff L p θ (fun w ↦ f w + g w) z) μ :=
      (hdf_meas.add hdg_meas).congr
        (Eventually.of_forall fun z ↦ (steinDiff_add hL hf.2.1 hg.2.1 z).symm)
    have happly_meas : AEStronglyMeasurable
        (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ (fun w ↦ f w + g w) z)) μ :=
      (ContinuousLinearMap.apply ℝ
        (EuclideanSpace ℝ (Fin m))).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hsum_meas.prodMk hH_meas)
    have hmeas : AEStronglyMeasurable
        (fun z ↦ p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ (fun w ↦ f w + g w) z),
          steinDiff L p θ (fun w ↦ f w + g w) z⟫_ℝ) μ :=
      hp_meas.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable (happly_meas.prodMk hsum_meas))
    have hdom : Integrable
        (fun z ↦ (-2 : ℝ) * (p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
          (steinDiff L p θ f z), steinDiff L p θ f z⟫_ℝ) +
          (-2 : ℝ) * (p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
            (steinDiff L p θ g z), steinDiff L p θ g z⟫_ℝ)) μ :=
      (hf.2.2.2.2.2.const_mul (-2 : ℝ)).add (hg.2.2.2.2.2.const_mul (-2 : ℝ))
    refine hdom.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    rw [steinDiff_add hL hf.2.1 hg.2.1 z, Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos z)]
    set H := yHess h z ((p θ z)⁻¹ • L (p θ) z)
    set df := steinDiff L p θ f z
    set dg := steinDiff L p θ g z
    have h1 : ⟪H (df + dg), df + dg⟫_ℝ ≤ 0 := hNegSemi z (df + dg)
    have h2 : ⟪H (df - dg), df - dg⟫_ℝ ≤ 0 := hNegSemi z (df - dg)
    have hpara := parallelogram_linear_inner H df dg
    rw [abs_of_nonpos h1]
    nlinarith [hp_pos z]

theorem domSteinOp.add_mem_of_concaveOn (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ f z + g z) ∈ domSteinOp μ p domL L domLStar LStar h θ :=
  domSteinOp.add_mem hp hθ hL hLStar hL_meas hpθ hH_meas
    (fun z v ↦ concaveOn_yHess_nonpos hY (hConcave z) (hDiff z) (huY z) (hyGradDiff z) v)
    hf hg

theorem domSteinOp.sub_mem (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    (hNegSemi : ∀ z v, ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) v, v⟫_ℝ ≤ 0)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ f z - g z) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have hsub : (fun z ↦ f z - g z) = (fun z ↦ f z + -g z) := funext fun z ↦ sub_eq_add_neg _ _
  rw [hsub]
  exact domSteinOp.add_mem hp hθ hL hLStar hL_meas hpθ hH_meas hNegSemi hf
    (domSteinOp.neg_mem hL hLStar hg)

theorem domSteinOp.sub_mem_of_concaveOn (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ f z - g z) ∈ domSteinOp μ p domL L domLStar LStar h θ :=
  domSteinOp.sub_mem hp hθ hL hLStar hL_meas hpθ hH_meas
    (fun z v ↦ concaveOn_yHess_nonpos hY (hConcave z) (hDiff z) (huY z) (hyGradDiff z) v)
    hf hg

theorem domSteinOp.ae_eq_mem (hp : IsParametricDensityModel μ Θ p) (hθ : θ ∈ Θ)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) (hfg : f =ᵐ[μ] g)
    (hgL : (fun z ↦ g z * p θ z) ∈ domL)
    (hgLStar : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) ∈ domLStar) :
    g ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  have hfg_m : f =ᵐ[modelMeasure μ (p θ)] g :=
    ae_eq_modelMeasure_of_ae_eq (hp.measurable hθ) hfg
  have hdf : steinDiff L p θ f =ᵐ[μ] steinDiff L p θ g :=
    steinDiff_ae_eq_of_isAEEqCongr hLCongr p θ hf.2.1 hgL hfg
  have hV : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) =ᵐ[μ]
      (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) :=
    hdf.mono fun z hz ↦ by dsimp only; rw [hz]
  have hLStar_ae : LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) =ᵐ[μ]
      LStar (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ g z)) :=
    hLStarCongr hf.2.2.1 hgLStar hV
  refine ⟨hf.1.ae_eq hfg_m, hgL, hgLStar, ?_, ?_, ?_⟩
  · exact hf.2.2.2.1.ae_eq (ae_eq_modelMeasure_of_ae_eq (hp.measurable hθ) hLStar_ae)
  · refine hf.2.2.2.2.1.ae_eq (ae_eq_modelMeasure_of_ae_eq (hp.measurable hθ) ?_)
    filter_upwards [hV] with z hz
    exact congrArg (fun v ↦ ⟪v, (p θ z)⁻¹ • L (p θ) z⟫_ℝ) hz
  · refine hf.2.2.2.2.2.congr ?_
    filter_upwards [hV, hdf] with z hVz hdfz
    rw [hVz, hdfz]

end DomSteinOpClosure

/-- Appendix A.2 Stein class condition for `F_θ ⊆ Dom A_θ`: every `f ∈ F_θ` lies in
`Dom A_θ` and satisfies `A_θ f ∈ L¹(P)` via integrability of both operator terms under every
`p_{θ*}` (`θ* ∈ Θ`). -/
def IsSteinClass (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (Fθ : Set (X → ℝ)) : Prop :=
  Fθ ⊆ domSteinOp μ p domL L domLStar LStar h θ ∧
  (∀ f ∈ Fθ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦
      p θStar x * LStar (fun z ↦
        yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z)) x) μ) ∧
  (∀ f ∈ Fθ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦
      p θStar x * ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x),
        (p θ x)⁻¹ • L (p θ) x⟫_ℝ) μ)

lemma IsSteinClass.integrable_steinOp {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {Fθ : Set (X → ℝ)}
    (hClass : IsSteinClass μ Θ p domL L domLStar LStar h θ Fθ)
    {f : X → ℝ} (hf : f ∈ Fθ) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) :
    Integrable (fun x ↦ p θStar x * steinOp L LStar h p θ f x) μ := by
  simp only [steinOp_def, mul_sub]
  exact (hClass.2.1 f hf θStar hθStar).sub (hClass.2.2 f hf θStar hθStar)

/-- Stein pair condition (Section 2.3): `(A_θ, F_θ)` characterizes `θ` via
`(∀ f ∈ F_θ, E_{θ*}[A_θ f(X)] = 0) ↔ θ = θ*` for all `θ* ∈ Θ`. -/
def IsSteinPair (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (Fθ : Set (X → ℝ)) : Prop :=
  ∀ θStar ∈ Θ,
    (∀ f ∈ Fθ, densityExpect μ (p θStar) (steinOp L LStar h p θ f) = 0) ↔
      θ = θStar

end ModelMeasureAndDomains

/-! ### Commutation Assumption and Theorem `thm:ScoringRuleStein` -/

section CommutationAndSteinTheorem

variable {X : Type*} {d m : ℕ}
  {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
  {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
  {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
  {h : X → EuclideanSpace ℝ (Fin m) → ℝ}

/-- Commutation of parameter differentiation `∂_{θ_j}` with `L` and `LStar` on `Θ`. -/
def HasCommutation (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ (j : Fin d), ∀ θ ∈ Θ, ∀ x : X,
    partialDeriv j (fun ϑ ↦ L (p ϑ) x) θ =
      L (fun z ↦ partialDeriv j (fun ϑ ↦ p ϑ z) θ) x) ∧
  (∀ (j : Fin d), ∀ θ ∈ Θ, ∀ x : X,
    partialDeriv j (fun ϑ ↦ LStar (fun z ↦ yGrad h z ((p ϑ z)⁻¹ • L (p ϑ) z)) x) θ =
      LStar (fun z ↦ partialDeriv j (fun ϑ ↦ yGrad h z ((p ϑ z)⁻¹ • L (p ϑ) z)) θ) x)

/-- First part of Theorem `thm:ScoringRuleStein`:
`∂_{θ_j} S(x, p_θ) = A_θ ∂_{θ_j} log p_θ(x)`. -/
theorem partialDeriv_unifiedScoringRule_eq_steinOp [MeasurableSpace X] {μ : Measure X}
    (hp : IsParametricDensityModel μ Θ p) (hComm : HasCommutation Θ p L LStar h)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (j : Fin d) (x : X)
    (hpDiff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ)
    (hLpDiff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ L (p ϑ) z) θ)
    (hLStarDiff : DifferentiableAt ℝ
      (fun ϑ ↦ LStar (fun z ↦ yGrad h z ((p ϑ z)⁻¹ • L (p ϑ) z)) x) θ)
    (hhDiff : DifferentiableAt ℝ (h x) ((p θ x)⁻¹ • L (p θ) x))
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z)) :
    partialDeriv j (fun ϑ ↦ unifiedScoringRule L LStar h x (p ϑ)) θ =
      steinOp L LStar h p θ (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) x := by
  let u : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin m) :=
    fun ϑ z ↦ (p ϑ z)⁻¹ • L (p ϑ) z
  have hlog_mul : ∀ z, partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ * p θ z =
      partialDeriv j (fun ϑ ↦ p ϑ z) θ := by
    intro z
    have hpz : p θ z ≠ 0 := (hp.pos hθ z).ne'
    have hlog := (hpDiff z).hasFDerivAt.log hpz
    rw [partialDeriv_def, hlog.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_def]
    field_simp [hpz]
  have hu_fderiv : ∀ z, HasFDerivAt (fun ϑ ↦ u ϑ z)
      ((p θ z)⁻¹ • fderiv ℝ (fun ϑ ↦ L (p ϑ) z) θ +
        (-(p θ z ^ 2)⁻¹ • fderiv ℝ (fun ϑ ↦ p ϑ z) θ).smulRight (L (p θ) z)) θ := by
    intro z
    have hpz : p θ z ≠ 0 := (hp.pos hθ z).ne'
    exact ((hasDerivAt_inv hpz).comp_hasFDerivAt θ (hpDiff z).hasFDerivAt).smul
      (hLpDiff z).hasFDerivAt
  have huDiff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ u ϑ z) θ := fun z ↦
    (hu_fderiv z).differentiableAt
  have hdu_eq : ∀ z, partialDeriv j (fun ϑ ↦ u ϑ z) θ =
      steinDiff L p θ (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ w)) θ) z := by
    intro z
    have hpz : p θ z ≠ 0 := (hp.pos hθ z).ne'
    rw [partialDeriv_def, (hu_fderiv z).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ← partialDeriv_def]
    rw [steinDiff_def]
    have hL_comm : L (fun w ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ w)) θ * p θ w) z =
        partialDeriv j (fun ϑ ↦ L (p ϑ) z) θ := by
      simp_rw [hlog_mul]
      exact (hComm.1 j θ hθ z).symm
    have hlog_z : partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ =
        (p θ z)⁻¹ * partialDeriv j (fun ϑ ↦ p ϑ z) θ := by
      rw [← hlog_mul z, mul_comm (partialDeriv j _ θ) (p θ z), inv_mul_cancel_left₀ hpz]
    rw [hL_comm, hlog_z]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpz]
    ring
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun ϑ ↦ h x (u ϑ x)
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun ϑ ↦ LStar (fun z ↦ yGrad h z (u ϑ z)) x
  let f3 : EuclideanSpace ℝ (Fin d) → ℝ := fun ϑ ↦ ⟪yGrad h x (u ϑ x), u ϑ x⟫_ℝ
  have hf1_fderiv : HasFDerivAt f1
      ((fderiv ℝ (h x) (u θ x)).comp (fderiv ℝ (fun ϑ ↦ u ϑ x) θ)) θ :=
    hhDiff.hasFDerivAt.comp θ (huDiff x).hasFDerivAt
  have hf1_diff : DifferentiableAt ℝ f1 θ := hf1_fderiv.differentiableAt
  have hf1_val : partialDeriv j f1 θ =
      ⟪yGrad h x (u θ x), partialDeriv j (fun ϑ ↦ u ϑ x) θ⟫_ℝ := by
    have hgrad : fderiv ℝ (h x) (u θ x) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (yGrad h x (u θ x)) :=
      hhDiff.hasGradientAt.hasFDerivAt.fderiv
    rw [partialDeriv_def, hf1_fderiv.fderiv, ContinuousLinearMap.comp_apply, ← partialDeriv_def,
      hgrad, InnerProductSpace.toDual_apply_apply]
  have hf2_val : partialDeriv j f2 θ =
      LStar (fun z ↦ yHess h z (u θ z) (partialDeriv j (fun ϑ ↦ u ϑ z) θ)) x := by
    have hcomm2 := hComm.2 j θ hθ x
    change partialDeriv j f2 θ = _
    rw [hcomm2]
    congr 1
    ext z
    have hcomp : HasFDerivAt (fun ϑ ↦ yGrad h z (u ϑ z))
        ((fderiv ℝ (yGrad h z) (u θ z)).comp (fderiv ℝ (fun ϑ ↦ u ϑ z) θ)) θ :=
      (hyGradDiff z).hasFDerivAt.comp θ (huDiff z).hasFDerivAt
    rw [partialDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← partialDeriv_def,
      yHess_def]
  have hg_fderiv : HasFDerivAt (fun ϑ ↦ yGrad h x (u ϑ x))
      ((yHess h x (u θ x)).comp (fderiv ℝ (fun ϑ ↦ u ϑ x) θ)) θ :=
    (hyGradDiff x).hasFDerivAt.comp θ (huDiff x).hasFDerivAt
  have hf3_fderiv := HasFDerivAt.inner ℝ hg_fderiv (huDiff x).hasFDerivAt
  have hf3_diff : DifferentiableAt ℝ f3 θ := hf3_fderiv.differentiableAt
  have hf3_val : partialDeriv j f3 θ =
      ⟪yHess h x (u θ x) (partialDeriv j (fun ϑ ↦ u ϑ x) θ), u θ x⟫_ℝ +
        ⟪yGrad h x (u θ x), partialDeriv j (fun ϑ ↦ u ϑ x) θ⟫_ℝ := by
    rw [partialDeriv_def, hf3_fderiv.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    simp only [ContinuousLinearMap.comp_apply, ← partialDeriv_def]
    ring
  have hf12_diff : DifferentiableAt ℝ (fun ϑ ↦ f1 ϑ + f2 ϑ) θ := hf1_diff.add hLStarDiff
  have hS_eq : (fun ϑ ↦ unifiedScoringRule L LStar h x (p ϑ)) =
      fun ϑ ↦ (f1 ϑ + f2 ϑ) - f3 ϑ := funext fun ϑ ↦ unifiedScoringRule_def L LStar h x (p ϑ)
  rw [hS_eq, partialDeriv_sub hf12_diff hf3_diff, partialDeriv_add hf1_diff hLStarDiff,
    hf1_val, hf2_val, hf3_val]
  simp only [hdu_eq]
  rw [steinOp_def]
  dsimp only [u]
  ring

/-- Second part of Theorem `thm:ScoringRuleStein` (Stein's identity):
`E_θ[A_θ f(X)] = 0` for any `f ∈ Dom A_θ`. -/
theorem densityExpect_steinOp_eq_zero [MeasurableSpace X] {μ : Measure X}
    {domL : Set (X → ℝ)} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    (hp : IsParametricDensityModel μ Θ p) (hAdj : IsAdjointPair μ domL L domLStar LStar)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hpθ : p θ ∈ domL)
    {f : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    densityExpect μ (p θ) (steinOp L LStar h p θ f) = 0 := by
  have : IsProbabilityMeasure (modelMeasure μ (p θ)) :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  let u : X → EuclideanSpace ℝ (Fin m) := fun z ↦ (p θ z)⁻¹ • L (p θ) z
  let V : X → EuclideanSpace ℝ (Fin m) := fun z ↦ yHess h z (u z) (steinDiff L p θ f z)
  have hp_meas : AEMeasurable (p θ) μ := (hp.measurable hθ).aemeasurable
  have hp_nn : 0 ≤ᵐ[μ] p θ := Eventually.of_forall fun z ↦ (hp.pos hθ z).le
  have h1 : Integrable (fun x ↦ p θ x * LStar V x) μ := by
    have hL1 : Integrable (LStar V) (modelMeasure μ (p θ)) := hf.2.2.2.1.integrable one_le_two
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_meas hp_nn]
      at hL1
    simpa [V, u] using hL1
  have h2 : Integrable (fun x ↦ p θ x * ⟪V x, u x⟫_ℝ) μ := by
    have hL1 : Integrable (fun z ↦ ⟪V z, u z⟫_ℝ) (modelMeasure μ (p θ)) :=
      hf.2.2.2.2.1.integrable one_le_two
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_meas hp_nn]
      at hL1
    simpa [V, u] using hL1
  have hInner_eq : ∀ z, p θ z * ⟪V z, u z⟫_ℝ = ⟪V z, L (p θ) z⟫_ℝ := by
    intro z
    have hpz : p θ z ≠ 0 := (hp.pos hθ z).ne'
    rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ hpz, one_smul]
  have h2' : Integrable (fun x ↦ ⟪V x, L (p θ) x⟫_ℝ) μ := by
    simpa only [← hInner_eq] using h2
  have hadj := hAdj (p θ) hpθ V hf.2.2.1 h1 h2'
  simp only [densityExpect_def, steinOp_def, mul_sub]
  rw [integral_sub h1 h2, hadj]
  simp only [← hInner_eq, sub_self]

end CommutationAndSteinTheorem

/-! ### Stein Pairs via Density Ratios (`prp:SteinFormContraction`) -/

section SteinContraction

variable {X : Type*} [MeasurableSpace X] {d m : ℕ}
  {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
  {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
  {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
  {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
  {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
  {h : X → EuclideanSpace ℝ (Fin m) → ℝ}

/-- Expectation identity in Proposition `prp:SteinFormContraction`:
`E_{θ*}[A_θ (p_{θ*} / p_θ)(X)]` equals
`E_{θ*}[(p_{θ*}(X) / p_θ(X)) * ⟪h_{yy}(X, u_θ(X))(u_{θ*}(X) - u_θ(X)), u_{θ*}(X) - u_θ(X)⟫]`. -/
theorem densityExpect_steinOp_densityRatio_eq
    (hp : IsParametricDensityModel μ Θ p) (hAdj : IsAdjointPair μ domL L domLStar LStar)
    {θ θStar : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθStar : θStar ∈ Θ)
    (hpθStar : p θStar ∈ domL)
    (hVDom : (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ p θStar w / p θ w) z)) ∈ domLStar)
    (hIntLStar : Integrable (fun x ↦ p θStar x * LStar (fun z ↦
      yHess h z ((p θ z)⁻¹ • L (p θ) z)
        (steinDiff L p θ (fun w ↦ p θStar w / p θ w) z)) x) μ)
    (hIntInner : Integrable (fun x ↦ p θStar x * ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
      (steinDiff L p θ (fun w ↦ p θStar w / p θ w) x),
      (p θ x)⁻¹ • L (p θ) x⟫_ℝ) μ)
    (hIntQuad : Integrable (fun z ↦ p θ z * ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z)
      (steinDiff L p θ (fun w ↦ p θStar w / p θ w) z),
      steinDiff L p θ (fun w ↦ p θStar w / p θ w) z⟫_ℝ) μ) :
    densityExpect μ (p θStar) (steinOp L LStar h p θ (fun x ↦ p θStar x / p θ x)) =
      densityExpect μ (p θStar) fun x ↦
        (p θStar x / p θ x) *
          ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
              ((p θStar x)⁻¹ • L (p θStar) x - (p θ x)⁻¹ • L (p θ) x),
            (p θStar x)⁻¹ • L (p θStar) x - (p θ x)⁻¹ • L (p θ) x⟫_ℝ := by
  let u : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin m) :=
    fun ϑ z ↦ (p ϑ z)⁻¹ • L (p ϑ) z
  let f : X → ℝ := fun z ↦ p θStar z / p θ z
  let df : X → EuclideanSpace ℝ (Fin m) := steinDiff L p θ f
  let V : X → EuclideanSpace ℝ (Fin m) := fun z ↦ yHess h z (u θ z) (df z)
  have hdf_eq : ∀ z, df z = (p θStar z / p θ z) • (u θStar z - u θ z) := fun z ↦
    steinDiff_densityRatio L p (fun w ↦ (hp.pos hθ w).ne') (fun w ↦ (hp.pos hθStar w).ne') z
  have hquad_eq : ∀ z, p θ z * ⟪V z, df z⟫_ℝ = p θStar z * ⟪V z, u θStar z - u θ z⟫_ℝ := by
    intro z
    have hpz : p θ z ≠ 0 := (hp.pos hθ z).ne'
    rw [hdf_eq z, inner_smul_right, ← mul_assoc, mul_div_cancel₀ _ hpz]
  have hDiffInt : Integrable (fun z ↦ p θStar z * ⟪V z, u θStar z - u θ z⟫_ℝ) μ := by
    simpa only [← hquad_eq] using hIntQuad
  have hCrossInt : Integrable (fun z ↦ p θStar z * ⟪V z, u θStar z⟫_ℝ) μ := by
    have hEq : (fun z ↦ p θStar z * ⟪V z, u θStar z⟫_ℝ) =
        (fun z ↦ p θStar z * ⟪V z, u θStar z - u θ z⟫_ℝ) +
        (fun z ↦ p θStar z * ⟪V z, u θ z⟫_ℝ) := by
      ext z
      rw [Pi.add_apply, inner_sub_right]
      ring
    rw [hEq]
    exact hDiffInt.add hIntInner
  have hInnerStar : ∀ z, p θStar z * ⟪V z, u θStar z⟫_ℝ = ⟪V z, L (p θStar) z⟫_ℝ := by
    intro z
    have hpz : p θStar z ≠ 0 := (hp.pos hθStar z).ne'
    rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ hpz, one_smul]
  have hCrossInt' : Integrable (fun z ↦ ⟪V z, L (p θStar) z⟫_ℝ) μ := by
    simpa only [← hInnerStar] using hCrossInt
  have hadj := hAdj (p θStar) hpθStar V hVDom hIntLStar hCrossInt'
  simp only [densityExpect_def, steinOp_def, mul_sub]
  rw [integral_sub hIntLStar hIntInner, hadj]
  simp only [← hInnerStar]
  rw [← integral_sub hCrossInt hIntInner]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hV_eq : V x = (p θStar x / p θ x) • yHess h x (u θ x) (u θStar x - u θ x) := by
    simp only [V, hdf_eq x, map_smul]
  have hstar : starRingEnd ℝ (p θStar x / p θ x) = p θStar x / p θ x := rfl
  change p θStar x * ⟪V x, u θStar x⟫_ℝ - p θStar x * ⟪V x, u θ x⟫_ℝ =
    p θStar x * ((p θStar x / p θ x) *
      ⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ)
  rw [← mul_sub, ← inner_sub_right, hV_eq, inner_smul_left, hstar]

theorem densityExpect_steinOp_densityRatio_eq_of_isSteinClass
    (hp : IsParametricDensityModel μ Θ p) (hAdj : IsAdjointPair μ domL L domLStar LStar)
    {θ θStar : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθStar : θStar ∈ Θ)
    (hpθStar : p θStar ∈ domL) {Fθ : Set (X → ℝ)}
    (hClass : IsSteinClass μ Θ p domL L domLStar LStar h θ Fθ)
    (hfMem : (fun x ↦ p θStar x / p θ x) ∈ Fθ) :
    densityExpect μ (p θStar) (steinOp L LStar h p θ (fun x ↦ p θStar x / p θ x)) =
      densityExpect μ (p θStar) fun x ↦
        (p θStar x / p θ x) *
          ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
              ((p θStar x)⁻¹ • L (p θStar) x - (p θ x)⁻¹ • L (p θ) x),
            (p θStar x)⁻¹ • L (p θStar) x - (p θ x)⁻¹ • L (p θ) x⟫_ℝ :=
  densityExpect_steinOp_densityRatio_eq hp hAdj hθ hθStar hpθStar
    (hClass.1 hfMem).2.2.1 (hClass.2.1 _ hfMem θStar hθStar)
    (hClass.2.2 _ hfMem θStar hθStar) (hClass.1 hfMem).2.2.2.2.2

theorem isSteinPair_of_densityRatio_mem_at
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hp : IsParametricDensityModel μ Θ p)
    (hAdj : IsAdjointPair μ domL L domLStar LStar) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ ϑ ∈ Θ, ∀ x, (p ϑ x)⁻¹ • L (p ϑ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (hIdent : HasLIdentifiability μ Θ p L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {Fθ : Set (X → ℝ)}
    (hClass : IsSteinClass μ Θ p domL L domLStar LStar h θ Fθ)
    (hRatio : ∀ θStar ∈ Θ, (fun x ↦ p θStar x / p θ x) ∈ Fθ) :
    IsSteinPair μ Θ L LStar h p θ Fθ := by
  intro θStar hθStar
  refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let fRatio : X → ℝ := fun x ↦ p θStar x / p θ x
    have hfMem : fRatio ∈ Fθ := hRatio θStar hθStar
    have hExpZero : densityExpect μ (p θStar) (steinOp L LStar h p θ fRatio) = 0 :=
      hZero fRatio hfMem
    rw [densityExpect_steinOp_densityRatio_eq_of_isSteinClass
      hp hAdj hθ hθStar (hpDom θStar hθStar) hClass hfMem] at hExpZero
    let u : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin m) :=
      fun ϑ z ↦ (p ϑ z)⁻¹ • L (p ϑ) z
    let Δ : X → ℝ := fun x ↦
      (p θStar x / p θ x) * (-⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ)
    have hΔZero : densityExpect μ (p θStar) Δ = 0 := by
      have hNeg : Δ = fun x ↦ -((p θStar x / p θ x) *
          ⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ) :=
        funext fun x ↦ by simp [Δ]
      rw [hNeg, densityExpect_neg, hExpZero, neg_zero]
    have hΔ_nn : ∀ x, 0 ≤ Δ x := fun x ↦
      mul_nonneg (div_nonneg (hp.pos hθStar x).le (hp.pos hθ x).le)
        (neg_nonneg.mpr ((hNegDef x (u θ x) (huY θ hθ x)).nonpos _))
    have hΔ_int : Integrable (fun x ↦ p θStar x * Δ x) μ := by
      have h6 := (hClass.1 hfMem).2.2.2.2.2
      have hEqInt : (fun x ↦ p θStar x * Δ x) =
          fun x ↦ -(p θ x * ⟪yHess h x (u θ x) (steinDiff L p θ fRatio x),
            steinDiff L p θ fRatio x⟫_ℝ) := by
        ext x
        have hpθx : p θ x ≠ 0 := (hp.pos hθ x).ne'
        have hdf_eq : steinDiff L p θ fRatio x =
            (p θStar x / p θ x) • (u θStar x - u θ x) :=
          steinDiff_densityRatio L p (fun w ↦ (hp.pos hθ w).ne')
            (fun w ↦ (hp.pos hθStar w).ne') x
        rw [hdf_eq, map_smul, inner_smul_left, inner_smul_right]
        change p θStar x * ((p θStar x / p θ x) *
            (-⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ)) =
          -(p θ x * ((p θStar x / p θ x) * ((p θStar x / p θ x) *
            ⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ)))
        field_simp [hpθx]
      rw [hEqInt]
      exact h6.neg
    have hΔ_ae : Δ =ᵐ[μ] 0 :=
      (densityExpect_eq_zero_iff_of_nonneg (hp.pos hθStar) hΔ_int hΔ_nn).mp hΔZero
    have hu_ae : u θ =ᵐ[μ] u θStar := by
      filter_upwards [hΔ_ae] with x hx
      have hratio_ne : p θStar x / p θ x ≠ 0 :=
        div_ne_zero (hp.pos hθStar x).ne' (hp.pos hθ x).ne'
      have hinner_zero : ⟪yHess h x (u θ x) (u θStar x - u θ x), u θStar x - u θ x⟫_ℝ = 0 := by
        rcases mul_eq_zero.mp (hx : Δ x = 0) with h0 | h0
        · exact absurd h0 hratio_ne
        · linarith
      exact (sub_eq_zero.mp (((hNegDef x (u θ x) (huY θ hθ x)).eq_zero_iff _).mp
        hinner_zero)).symm
    exact (hIdent θ hθ θStar hθStar).mp hu_ae
  · subst hEq
    exact densityExpect_steinOp_eq_zero hp hAdj hθ (hpDom θ hθ) (hClass.1 hf)

/-- Proposition `prp:SteinFormContraction`: if `p_{θ*} / p_θ ∈ F_θ` for all `θ*, θ ∈ Θ`,
`h_{yy}` is negative definite on `Y`, `HasLIdentifiability` holds, and `F_θ` is a Stein class
for each `θ ∈ Θ`, then `(A_θ, F_θ)` is a Stein pair. -/
theorem isSteinPair_of_densityRatio_mem
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hp : IsParametricDensityModel μ Θ p)
    (hAdj : IsAdjointPair μ domL L domLStar LStar) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ ϑ ∈ Θ, ∀ x, (p ϑ x)⁻¹ • L (p ϑ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (hIdent : HasLIdentifiability μ Θ p L)
    (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ ϑ ∈ Θ, IsSteinClass μ Θ p domL L domLStar LStar h ϑ (F ϑ))
    (hRatio : ∀ θStar ∈ Θ, ∀ ϑ ∈ Θ, (fun x ↦ p θStar x / p ϑ x) ∈ F ϑ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ L LStar h p θ (F θ) :=
  isSteinPair_of_densityRatio_mem_at hp hAdj hpDom huY hNegDef hIdent hθ
    (hClass θ hθ) (fun θStar hθStar ↦ hRatio θStar hθStar θ hθ)

end SteinContraction

/-! ### Univariate Zero-Mean Normal Example (`exm:SteinFormContractionExampleNormal`) -/

section NormalExample

/-- Zero-mean univariate Gaussian density `p_θ(x) = exp(-x² / (2θ²)) / √(2πθ²)`. -/
noncomputable def normalDensity (θ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * θ ^ 2)) / Real.sqrt (2 * Real.pi * θ ^ 2)

theorem normalDensity_def (θ x : ℝ) :
    normalDensity θ x = Real.exp (-x ^ 2 / (2 * θ ^ 2)) / Real.sqrt (2 * Real.pi * θ ^ 2) := rfl

theorem normalDensity_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 < normalDensity θ x := by
  rw [normalDensity_def]
  positivity

theorem normalDensity_integral_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, normalDensity θ x = 1 := by
  have hrewrite : (fun x : ℝ ↦ normalDensity θ x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * θ ^ 2))⁻¹ *
        Real.exp (-(2 * θ ^ 2)⁻¹ * x ^ 2) :=
    funext fun x ↦ by rw [normalDensity_def, div_eq_inv_mul]; congr 2; ring
  have hpi : Real.pi / (2 * θ ^ 2)⁻¹ = 2 * Real.pi * θ ^ 2 := by
    field_simp [hθ.ne']
  rw [hrewrite, integral_const_mul, integral_gaussian (2 * θ ^ 2)⁻¹, hpi,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma normalDensity_ae_eq_iff {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') :
    normalDensity θ =ᵐ[volume] normalDensity θ' ↔ θ = θ' := by
  refine ⟨fun hae ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hfn : ∀ r : ℝ, normalDensity r = fun x : ℝ ↦
      Real.exp (-x ^ 2 / (2 * r ^ 2)) / Real.sqrt (2 * Real.pi * r ^ 2) := fun _ ↦ rfl
  have heq : normalDensity θ = normalDensity θ' :=
    (Continuous.ae_eq_iff_eq volume (by rw [hfn θ]; fun_prop) (by rw [hfn θ']; fun_prop)).mp hae
  have h0 := congrFun heq 0
  simp only [normalDensity_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, one_div, inv_inj] at h0
  have hsq : Real.sqrt (2 * Real.pi * θ ^ 2) ^ 2 = Real.sqrt (2 * Real.pi * θ' ^ 2) ^ 2 := by
    rw [h0]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  exact (sq_eq_sq₀ hθ.le hθ'.le).mp (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hsq)

/-- The zero-mean univariate normal family `{p_θ : θ > 0}` forms a parametric density model
with respect to Lebesgue measure. -/
theorem isParametricDensityModel_normal :
    IsParametricDensityModel (volume : Measure ℝ)
      {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ 0}
      (fun θ x ↦ normalDensity (θ 0) x) := by
  refine ⟨fun θ _ ↦ ?_, fun θ hθ x ↦ normalDensity_pos hθ x,
    fun θ hθ ↦ normalDensity_integral_eq_one hθ, fun θ hθ θ' hθ' ↦ ?_⟩
  · dsimp only
    have hfn : (fun x : ℝ ↦ normalDensity (θ 0) x) = fun x : ℝ ↦
        Real.exp (-x ^ 2 / (2 * (θ 0) ^ 2)) / Real.sqrt (2 * Real.pi * (θ 0) ^ 2) := rfl
    rw [hfn]
    fun_prop
  · rw [normalDensity_ae_eq_iff hθ hθ']
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact h

private lemma hasDerivAt_normalDensity {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (normalDensity θ) ((-x / θ ^ 2) * normalDensity θ x) x := by
  have hquad : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * θ ^ 2)) (-x / θ ^ 2) x :=
    ((hasDerivAt_pow 2 x).neg.div_const (2 * θ ^ 2)).congr_deriv
      (by field_simp [hθ.ne']; ring)
  refine (hquad.exp.div_const (Real.sqrt (2 * Real.pi * θ ^ 2))).congr_deriv ?_
  rw [normalDensity_def]
  ring

private lemma steinOp_scoreMatching_normal_eq {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) {x : ℝ} :
    steinOp
      (fun (q : ℝ → ℝ) (z : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q z))
      (fun (V : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ -deriv (fun w ↦ V w 0) z)
      (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ normalDensity (ϑ 0) z)
      (EuclideanSpace.single (0 : Fin 1) θ) f x =
      deriv (deriv f) x - (x / θ ^ 2) * deriv f x := by
  have hp_eq : (fun z ↦ normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) z) =
      normalDensity θ := funext fun z ↦ by simp [EuclideanSpace.single]
  have hp_deriv : ∀ z, deriv (normalDensity θ) z = (-z / θ ^ 2) * normalDensity θ z :=
    fun z ↦ (hasDerivAt_normalDensity hθ z).deriv
  have hu_eq : ∀ z,
      (normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) z)⁻¹ •
        EuclideanSpace.single (0 : Fin 1)
          (deriv (fun w ↦ normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) w) z) =
        EuclideanSpace.single (0 : Fin 1) (-z / θ ^ 2) := by
    intro z
    have hpz : normalDensity θ z ≠ 0 := (normalDensity_pos hθ z).ne'
    rw [hp_eq, hp_deriv]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    field_simp [hpz]
  have hdf_eq : ∀ z,
      steinDiff
        (fun (q : ℝ → ℝ) (w : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q w))
        (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (w : ℝ) ↦ normalDensity (ϑ 0) w)
        (EuclideanSpace.single (0 : Fin 1) θ) f z =
        EuclideanSpace.single (0 : Fin 1) (deriv f z) := by
    intro z
    have hpz : normalDensity θ z ≠ 0 := (normalDensity_pos hθ z).ne'
    have hmul : HasDerivAt (fun w ↦ f w * normalDensity θ w)
        (deriv f z * normalDensity θ z + f z * ((-z / θ ^ 2) * normalDensity θ z)) z :=
      (hf1 z).hasDerivAt.mul (hasDerivAt_normalDensity hθ z)
    rw [steinDiff_def]; simp_rw [hp_eq]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, hmul.deriv, hp_deriv]
    field_simp [hpz]; ring
  have hV_eq : ∀ z,
      yHess (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) z
        ((normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) z)⁻¹ •
          EuclideanSpace.single (0 : Fin 1)
            (deriv (fun w ↦ normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) w) z))
        (steinDiff
          (fun (q : ℝ → ℝ) (w : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q w))
          (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (w : ℝ) ↦ normalDensity (ϑ 0) w)
          (EuclideanSpace.single (0 : Fin 1) θ) f z) =
        -EuclideanSpace.single (0 : Fin 1) (deriv f z) :=
    fun z ↦ by rw [hdf_eq z, yHess_neg_norm_sq_apply]
  rw [steinOp_def]
  simp_rw [hV_eq, hu_eq]
  rw [inner_neg_left, EuclideanSpace.inner_single_left]
  change -deriv (-(deriv f)) x - -((deriv f x) * (-x / θ ^ 2)) =
    deriv (deriv f) x - (x / θ ^ 2) * deriv f x
  rw [deriv.neg, neg_neg]; ring

private lemma normalDensity_ratio_eq {θ θStar : ℝ} (hθ : 0 < θ) (hθStar : 0 < θStar) (z : ℝ) :
    normalDensity θStar z / normalDensity θ z =
      (θ / θStar) * Real.exp ((1 / (2 * θ ^ 2) - 1 / (2 * θStar ^ 2)) * z ^ 2) := by
  have hsq1 : Real.sqrt (2 * Real.pi * θ ^ 2) = Real.sqrt (2 * Real.pi) * θ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hθ.le]
  have hsq2 : Real.sqrt (2 * Real.pi * θStar ^ 2) = Real.sqrt (2 * Real.pi) * θStar := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hθStar.le]
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-z ^ 2 / (2 * θStar ^ 2)) / Real.exp (-z ^ 2 / (2 * θ ^ 2)) =
      Real.exp ((1 / (2 * θ ^ 2) - 1 / (2 * θStar ^ 2)) * z ^ 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [normalDensity_def, normalDensity_def, hsq1, hsq2, div_div_div_eq,
    mul_comm (Real.exp _) _, ← div_mul_div_comm, hexp]
  congr 1; field_simp [hpi_ne, hθ.ne', hθStar.ne']

/-- Failure of `p_{θ*} / p_θ ∈ F_θ` in Example `exm:SteinFormContractionExampleNormal`:
when `1 / (2θ²) - 1 / θ*² ≥ 0`, `A_θ (p_{θ*} / p_θ)` is not integrable under `p_{θ*}`. -/
theorem not_integrable_normal_steinOp_densityRatio
    {θ θStar : ℝ} (hθ : 0 < θ) (hθStar : 0 < θStar)
    (hle : 0 ≤ 1 / (2 * θ ^ 2) - 1 / θStar ^ 2) :
    ¬ Integrable (fun x : ℝ ↦
      normalDensity θStar x *
        steinOp
          (fun (q : ℝ → ℝ) (z : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q z))
          (fun (V : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ -deriv (fun w ↦ V w 0) z)
          (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
          (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ normalDensity (ϑ 0) z)
          (EuclideanSpace.single (0 : Fin 1) θ)
          (fun z ↦ normalDensity θStar z / normalDensity θ z) x) volume := by
  let a : ℝ := 1 / (2 * θ ^ 2) - 1 / (2 * θStar ^ 2)
  let f : ℝ → ℝ := fun z ↦ (θ / θStar) * Real.exp (a * z ^ 2)
  have hf' : ∀ z, HasDerivAt f (2 * a * z * f z) z := fun z ↦
    (((hasDerivAt_pow 2 z).const_mul a).exp.const_mul (θ / θStar)).congr_deriv
      (by simp only [f]; ring)
  have hf1 : Differentiable ℝ f := fun z ↦ (hf' z).differentiableAt
  have hf'' : ∀ z, HasDerivAt (deriv f) ((2 * a + 4 * a ^ 2 * z ^ 2) * f z) z := fun z ↦ by
    rw [show deriv f = fun w ↦ 2 * a * w * f w from funext fun w ↦ (hf' w).deriv]
    exact (((hasDerivAt_id z).const_mul (2 * a)).mul (hf' z)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [show (fun z ↦ normalDensity θStar z / normalDensity θ z) = f from
    funext fun z ↦ normalDensity_ratio_eq hθ hθStar z]
  have hintegrand : (fun x : ℝ ↦ normalDensity θStar x *
      steinOp
        (fun (q : ℝ → ℝ) (z : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q z))
        (fun (V : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ -deriv (fun w ↦ V w 0) z)
        (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
        (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ normalDensity (ϑ 0) z)
        (EuclideanSpace.single (0 : Fin 1) θ) f x) =
      fun x : ℝ ↦ ((θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) *
        (1 / θ ^ 2 - 1 / θStar ^ 2) * (1 - x ^ 2 / θStar ^ 2) *
        Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) := by
    ext x
    rw [steinOp_scoreMatching_normal_eq hθ hf1, (hf'' x).deriv, (hf' x).deriv, normalDensity_def]
    have hexp : Real.exp (-x ^ 2 / (2 * θStar ^ 2)) * Real.exp (a * x ^ 2) =
        Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [a]; ring
    simp only [f]
    calc (Real.exp (-x ^ 2 / (2 * θStar ^ 2)) / Real.sqrt (2 * Real.pi * θStar ^ 2)) *
          ((2 * a + 4 * a ^ 2 * x ^ 2) * ((θ / θStar) * Real.exp (a * x ^ 2)) -
            (x / θ ^ 2) * (2 * a * x * ((θ / θStar) * Real.exp (a * x ^ 2))))
        = ((θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) *
            ((2 * a + 4 * a ^ 2 * x ^ 2) - (x / θ ^ 2) * (2 * a * x)) *
            (Real.exp (-x ^ 2 / (2 * θStar ^ 2)) * Real.exp (a * x ^ 2)) := by ring
      _ = ((θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) *
            (1 / θ ^ 2 - 1 / θStar ^ 2) * (1 - x ^ 2 / θStar ^ 2) *
            Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) := by
          rw [hexp]; simp only [a]; field_simp [hθ.ne', hθStar.ne']; ring
  rw [hintegrand]
  intro hint
  let c : ℝ := ((θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) * (1 / θ ^ 2 - 1 / θStar ^ 2)
  have hdiff_pos : 0 < 1 / θ ^ 2 - 1 / θStar ^ 2 := by
    have hinv : 0 < 1 / θStar ^ 2 := by positivity
    linarith [show 1 / θ ^ 2 - 1 / θStar ^ 2 =
      2 * (1 / (2 * θ ^ 2) - 1 / θStar ^ 2) + 1 / θStar ^ 2 by ring]
  have hc_pos : 0 < c :=
    mul_pos (by positivity : 0 < (θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) hdiff_pos
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ 3 * c) (Set.Ioi (2 * θStar)) volume := by
    refine Integrable.mono hint.integrableOn aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : 2 * θStar < x := hx
    have hx_sq : 4 < x ^ 2 / θStar ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hθStar)]; nlinarith
    have habs_poly : 3 ≤ |1 - x ^ 2 / θStar ^ 2| := by rw [abs_of_neg (by linarith)]; linarith
    have hexp_ge : 1 ≤ Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) :=
      Real.one_le_exp (mul_nonneg hle (sq_nonneg x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hc_pos),
      show ((θ / θStar) / Real.sqrt (2 * Real.pi * θStar ^ 2)) * (1 / θ ^ 2 - 1 / θStar ^ 2) *
        (1 - x ^ 2 / θStar ^ 2) * Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) =
        c * (1 - x ^ 2 / θStar ^ 2) *
          Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) from rfl,
      abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
    calc 3 * c = c * 3 * 1 := by ring
      _ ≤ c * |1 - x ^ 2 / θStar ^ 2| *
            Real.exp ((1 / (2 * θ ^ 2) - 1 / θStar ^ 2) * x ^ 2) := by gcongr
  rcases (integrable_const_iff (μ := volume.restrict (Set.Ioi (2 * θStar)))
      (c := 3 * c)).mp hconst_int with hzero | hvol
  · linarith
  · have hlt := hvol.measure_univ_lt_top; simp at hlt

/-- Recovery via `log (p_{θ*} / p_θ)` in Example `exm:SteinFormContractionExampleNormal`:
for all `θ, θ* > 0`, `A_θ log(p_{θ*} / p_θ)` is integrable under `p_{θ*}`. -/
theorem integrable_normal_steinOp_log_densityRatio
    {θ θStar : ℝ} (hθ : 0 < θ) (hθStar : 0 < θStar) :
    Integrable (fun x : ℝ ↦
      normalDensity θStar x *
        steinOp
          (fun (q : ℝ → ℝ) (z : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q z))
          (fun (V : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ -deriv (fun w ↦ V w 0) z)
          (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
          (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ normalDensity (ϑ 0) z)
          (EuclideanSpace.single (0 : Fin 1) θ)
          (fun z ↦ Real.log (normalDensity θStar z / normalDensity θ z)) x) volume := by
  let a : ℝ := 1 / (2 * θ ^ 2) - 1 / (2 * θStar ^ 2)
  let g : ℝ → ℝ := fun z ↦ Real.log (θ / θStar) + a * z ^ 2
  have hg' : ∀ z, HasDerivAt g (2 * a * z) z := fun z ↦
    (((hasDerivAt_pow 2 z).const_mul a).const_add (Real.log (θ / θStar))).congr_deriv (by ring)
  have hg1 : Differentiable ℝ g := fun z ↦ (hg' z).differentiableAt
  have hg'' : ∀ z, HasDerivAt (deriv g) (2 * a) z := fun z ↦ by
    rw [show deriv g = fun w ↦ 2 * a * w from funext fun w ↦ (hg' w).deriv]
    exact ((hasDerivAt_id z).const_mul (2 * a)).congr_deriv (by ring)
  rw [show (fun z ↦ Real.log (normalDensity θStar z / normalDensity θ z)) = g from
    funext fun z ↦ by
      rw [normalDensity_ratio_eq hθ hθStar z, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp]]
  have hintegrand : (fun x : ℝ ↦ normalDensity θStar x *
      steinOp
        (fun (q : ℝ → ℝ) (z : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (deriv q z))
        (fun (V : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ -deriv (fun w ↦ V w 0) z)
        (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
        (fun (ϑ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) ↦ normalDensity (ϑ 0) z)
        (EuclideanSpace.single (0 : Fin 1) θ) g x) =
      fun x : ℝ ↦ ((1 / θ ^ 2 - 1 / θStar ^ 2) / Real.sqrt (2 * Real.pi * θStar ^ 2)) *
        Real.exp (-(2 * θStar ^ 2)⁻¹ * x ^ 2) -
        ((1 / θ ^ 2 - 1 / θStar ^ 2) / (θ ^ 2 * Real.sqrt (2 * Real.pi * θStar ^ 2))) *
        (x ^ 2 * Real.exp (-(2 * θStar ^ 2)⁻¹ * x ^ 2)) := by
    ext x
    rw [steinOp_scoreMatching_normal_eq hθ hg1, (hg'' x).deriv, (hg' x).deriv, normalDensity_def,
      show Real.exp (-x ^ 2 / (2 * θStar ^ 2)) = Real.exp (-(2 * θStar ^ 2)⁻¹ * x ^ 2) from by
        congr 1; ring]
    simp only [a]
    field_simp [hθ.ne', hθStar.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * θStar ^ 2)).ne']
  rw [hintegrand]
  have hb : (0 : ℝ) < (2 * θStar ^ 2)⁻¹ := by positivity
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-(2 * θStar ^ 2)⁻¹ * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(2 * θStar ^ 2)⁻¹ * x ^ 2)) volume := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  exact (hint0.const_mul _).sub (hint2.const_mul _)

end NormalExample

end Papers.arxiv_2610_29510

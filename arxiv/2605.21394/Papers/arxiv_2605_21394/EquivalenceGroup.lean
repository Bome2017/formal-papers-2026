module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21394.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence Group of the Flux-Limited Keller--Segel Class

Formalization of the equivalence group of the `(1+1)`-dimensional flux-limited Keller--Segel (FLKS)
class with fixed `(D, τ, r, K)` and arbitrary `κ(t)`, covering Sections 2.2 and 4.4 of
Al-Furaiji, Haghighatdoost, and Bazghandi (`arXiv:2605.21394v2`) under standard Lean axioms.

## Source correspondence

`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`):
Section 2.2 (`\eqref{eq:equivalence-group}`, `\eqref{eq:kappa-equivalence}`),
Section 4.4 (equivalence of the classified constant-decay cases and Table 1).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology ContinuousLinearMap
open scoped ContDiff

namespace Papers.arxiv_2605_21394

/-! ### 1. Equivalence group carrier, group structure, and covariant actions -/

/-- Point equivalence transformation `(x, t, u, v) ↦ (ε x + δ, t + β, u, v)` of the flux-limited
Keller--Segel class, with sign `ε ∈ {-1, 1}` (`ε² = 1`) and spacetime shifts `δ, β ∈ ℝ`. -/
@[ext]
structure EquivTransform where
  /-- Spatial reflection/orientation sign `ε ∈ {-1, 1}`. -/
  ε : ℝ
  /-- Spatial translation shift `δ ∈ ℝ`. -/
  δ : ℝ
  /-- Temporal translation shift `β ∈ ℝ`. -/
  β : ℝ
  /-- Sign relation `ε² = 1`. -/
  hε : ε ^ 2 = 1

namespace EquivTransform

/-- Every `g : EquivTransform` has `g.ε = 1` or `g.ε = -1`. -/
lemma ε_eq_one_or_neg_one (g : EquivTransform) : g.ε = 1 ∨ g.ε = -1 := sq_eq_one_iff.mp g.hε
/-- `g.ε` is nonzero for every `g : EquivTransform`. -/
lemma ε_ne_zero (g : EquivTransform) : g.ε ≠ 0 :=
  fun h ↦ by have := g.hε; rw [h] at this; norm_num at this
/-- Product identity `g.ε * g.ε = 1`. -/
@[simp] lemma ε_mul_self (g : EquivTransform) : g.ε * g.ε = 1 := by simpa [sq] using g.hε
/-- Identity equivalence transformation `(x, t) ↦ (x, t)`. -/
instance instOne : One EquivTransform := ⟨⟨1, 0, 0, by norm_num⟩⟩
/-- Composition `g₂ * g₁` applying `g₁` followed by `g₂`. -/
instance instMul : Mul EquivTransform := ⟨fun g₂ g₁ ↦ ⟨g₂.ε * g₁.ε, g₂.ε * g₁.δ + g₂.δ,
  g₂.β + g₁.β, by rw [mul_pow, g₂.hε, g₁.hε, mul_one]⟩⟩
/-- Inverse equivalence transformation `(x', t') ↦ (ε (x' - δ), t' - β)`. -/
instance instInv : Inv EquivTransform := ⟨fun g ↦ ⟨g.ε, -g.ε * g.δ, -g.β, g.hε⟩⟩
@[simp] private lemma one_ε : (1 : EquivTransform).ε = 1 := by rfl
@[simp] private lemma one_δ : (1 : EquivTransform).δ = 0 := by rfl
@[simp] private lemma one_β : (1 : EquivTransform).β = 0 := by rfl
@[simp] private lemma mul_ε (g₂ g₁ : EquivTransform) : (g₂ * g₁).ε = g₂.ε * g₁.ε := by rfl
@[simp] private lemma mul_δ (g₂ g₁ : EquivTransform) : (g₂ * g₁).δ = g₂.ε * g₁.δ + g₂.δ := by rfl
@[simp] private lemma mul_β (g₂ g₁ : EquivTransform) : (g₂ * g₁).β = g₂.β + g₁.β := by rfl
@[simp] private lemma inv_ε (g : EquivTransform) : g⁻¹.ε = g.ε := by rfl
@[simp] private lemma inv_δ (g : EquivTransform) : g⁻¹.δ = -g.ε * g.δ := by rfl
@[simp] private lemma inv_β (g : EquivTransform) : g⁻¹.β = -g.β := by rfl
/-- `EquivTransform` forms a genuine group under transformation composition. -/
instance instGroup : Group EquivTransform where
  mul_assoc g₃ g₂ g₁ := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp [g.ε_mul_self]
/-- Pure spatial translation `(x, t) ↦ (x + δ, t)` in `EquivTransform`. -/
def spaceShift (δ : ℝ) : EquivTransform := ⟨1, δ, 0, by norm_num⟩
/-- Pure temporal translation `(x, t) ↦ (x, t + β)` in `EquivTransform`. -/
def timeShift (β : ℝ) : EquivTransform := ⟨1, 0, β, by norm_num⟩
/-- Spatial reflection `(x, t) ↦ (-x, t)` in `EquivTransform`. -/
def spaceReflect : EquivTransform := ⟨-1, 0, 0, by norm_num⟩
/-- Spatial reflection is an involution (`spaceReflect * spaceReflect = 1`). -/
@[simp] lemma spaceReflect_mul_self : spaceReflect * spaceReflect = 1 := by
  ext <;> simp [spaceReflect]
/-- Forward action of `g : EquivTransform` on the spatial coordinate `x`. -/
def actX (g : EquivTransform) (x : ℝ) : ℝ := g.ε * x + g.δ
/-- Forward action of `g : EquivTransform` on the temporal coordinate `t`. -/
def actT (g : EquivTransform) (t : ℝ) : ℝ := t + g.β
/-- Definitional unfolding of `actX`. -/
lemma actX_def (g : EquivTransform) (x : ℝ) : g.actX x = g.ε * x + g.δ := by rfl
/-- Definitional unfolding of `actT`. -/
lemma actT_def (g : EquivTransform) (t : ℝ) : g.actT t = t + g.β := by rfl
/-- Identity action on `x`. -/
@[simp] lemma actX_one (x : ℝ) : (1 : EquivTransform).actX x = x := by simp [actX_def]
/-- Identity action on `t`. -/
@[simp] lemma actT_one (t : ℝ) : (1 : EquivTransform).actT t = t := by simp [actT_def]
/-- Multiplicative action law on `x`. -/
@[simp] lemma actX_mul (g₂ g₁ : EquivTransform) (x : ℝ) :
    (g₂ * g₁).actX x = g₂.actX (g₁.actX x) := by simp [actX_def]; ring
/-- Multiplicative action law on `t`. -/
@[simp] lemma actT_mul (g₂ g₁ : EquivTransform) (t : ℝ) :
    (g₂ * g₁).actT t = g₂.actT (g₁.actT t) := by simp [actT_def]; ring
/-- Explicit formula for `g⁻¹.actX`. -/
lemma actX_inv_apply (g : EquivTransform) (x' : ℝ) :
    g⁻¹.actX x' = g.ε * (x' - g.δ) := by simp [actX_def]; ring
/-- Explicit formula for `g⁻¹.actT`. -/
lemma actT_inv_apply (g : EquivTransform) (t' : ℝ) :
    g⁻¹.actT t' = t' - g.β := by simp [actT_def]; ring
/-- Right cancellation `g.actX (g⁻¹.actX x') = x'`. -/
@[simp] lemma actX_apply_inv (g : EquivTransform) (x' : ℝ) :
    g.actX (g⁻¹.actX x') = x' := by rw [← actX_mul, mul_inv_cancel, actX_one]
/-- Right cancellation `g.actT (g⁻¹.actT t') = t'`. -/
@[simp] lemma actT_apply_inv (g : EquivTransform) (t' : ℝ) :
    g.actT (g⁻¹.actT t') = t' := by rw [← actT_mul, mul_inv_cancel, actT_one]
end EquivTransform
/-- Transformed chemical decay rate `t' ↦ κ(t' - g.β)` induced by `g : EquivTransform`. -/
def transformedKappa (g : EquivTransform) (κ : ℝ → ℝ) : ℝ → ℝ := fun t' ↦ κ (t' - g.β)
/-- Evaluation of `transformedKappa`. -/
@[simp] lemma transformedKappa_apply (g : EquivTransform) (κ : ℝ → ℝ) (t' : ℝ) :
    transformedKappa g κ t' = κ (t' - g.β) := by rfl
/-- Identity action of `transformedKappa`. -/
@[simp] lemma transformedKappa_one (κ : ℝ → ℝ) : transformedKappa 1 κ = κ := by
  funext t'; simp [EquivTransform.one_β]
/-- Multiplicative action law of `transformedKappa`. -/
@[simp] lemma transformedKappa_mul (g₂ g₁ : EquivTransform) (κ : ℝ → ℝ) :
    transformedKappa (g₂ * g₁) κ = transformedKappa g₂ (transformedKappa g₁ κ) := by
  funext t'; simp [EquivTransform.mul_β, sub_sub]
/-- Left inverse cancellation for `transformedKappa`. -/
@[simp] lemma transformedKappa_inv_cancel (g : EquivTransform) (κ : ℝ → ℝ) :
    transformedKappa g⁻¹ (transformedKappa g κ) = κ := by
  rw [← transformedKappa_mul, inv_mul_cancel, transformedKappa_one]
/-- Right inverse cancellation for `transformedKappa`. -/
@[simp] lemma transformedKappa_cancel_inv (g : EquivTransform) (κ : ℝ → ℝ) :
    transformedKappa g (transformedKappa g⁻¹ κ) = κ := by
  rw [← transformedKappa_mul, mul_inv_cancel, transformedKappa_one]
/-- Pushforward `(x', t') ↦ u(g.ε * (x' - g.δ), t' - g.β)` of `u` by `g : EquivTransform`. -/
def transformedField (g : EquivTransform) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x' t' ↦ u (g.ε * (x' - g.δ)) (t' - g.β)
/-- Evaluation of `transformedField`. -/
@[simp] lemma transformedField_apply (g : EquivTransform) (u : ℝ → ℝ → ℝ) (x' t' : ℝ) :
    transformedField g u x' t' = u (g.ε * (x' - g.δ)) (t' - g.β) := by rfl
/-- `transformedField g u` evaluated at `(g.actX x, g.actT t)` recovers `u x t`. -/
lemma transformedField_act (g : EquivTransform) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    transformedField g u (g.actX x) (g.actT t) = u x t := by
  rw [transformedField_apply, EquivTransform.actX_def, EquivTransform.actT_def,
    add_sub_cancel_right, add_sub_cancel_right, ← mul_assoc, g.ε_mul_self, one_mul]
/-- Identity action of `transformedField`. -/
@[simp] lemma transformedField_one (u : ℝ → ℝ → ℝ) : transformedField 1 u = u := by
  funext x' t'; simp [EquivTransform.one_ε, EquivTransform.one_δ, EquivTransform.one_β]
/-- Multiplicative action law of `transformedField`. -/
@[simp] lemma transformedField_mul (g₂ g₁ : EquivTransform) (u : ℝ → ℝ → ℝ) :
    transformedField (g₂ * g₁) u = transformedField g₂ (transformedField g₁ u) := by
  funext x' t'; simp only [transformedField_apply, EquivTransform.mul_ε, EquivTransform.mul_δ,
    EquivTransform.mul_β]
  refine congrArg₂ u ?_ (by ring)
  calc (g₂.ε * g₁.ε) * (x' - (g₂.ε * g₁.δ + g₂.δ))
      = g₁.ε * (g₂.ε * (x' - g₂.δ) - (g₂.ε * g₂.ε) * g₁.δ) := by ring
    _ = g₁.ε * (g₂.ε * (x' - g₂.δ) - g₁.δ) := by rw [g₂.ε_mul_self, one_mul]
/-- Left inverse cancellation for `transformedField`. -/
@[simp] lemma transformedField_inv_cancel (g : EquivTransform) (u : ℝ → ℝ → ℝ) :
    transformedField g⁻¹ (transformedField g u) = u := by
  rw [← transformedField_mul, inv_mul_cancel, transformedField_one]
/-! ### 2. Exact preservation of classical FLKS solutions and 2-jet equations -/
/-- Oddness of `fluxLimiter` yields `fluxLimiter (g.ε * p) = g.ε * fluxLimiter p`. -/
@[simp] lemma fluxLimiter_mul_ε (g : EquivTransform) (p : ℝ) :
    fluxLimiter (g.ε * p) = g.ε * fluxLimiter p := by
  rcases g.ε_eq_one_or_neg_one with h | h <;> simp [h]
private lemma deriv_comp_affine_uncond (f : ℝ → ℝ) (a b x : ℝ) :
    deriv (fun y ↦ f (a * y + b)) x = a * deriv f (a * x + b) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hf : DifferentiableAt ℝ f (a * x + b)
    · simpa [Function.comp_def, mul_comm] using
        (hf.hasDerivAt.comp x (((hasDerivAt_id' x).const_mul a).add_const b)).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ f (a * y + b)) x := fun hg ↦ hf <| by
        let φ : ℝ → ℝ := fun z ↦ a⁻¹ * (z - b)
        have hpt : φ (a * x + b) = x := by dsimp [φ]; field_simp [ha]; ring
        have hfeq : ((fun y ↦ f (a * y + b)) ∘ φ) = f := by
          funext z; dsimp [φ]; congr 1; field_simp [ha]; ring
        exact hfeq ▸ (hpt.symm ▸ hg).comp (a * x + b)
          ((differentiableAt_id.sub_const b).const_mul a⁻¹)
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma transformedField_partials (g : EquivTransform) (w : ℝ → ℝ → ℝ) (x' t' : ℝ) :
    deriv (fun s ↦ transformedField g w s t') x' =
      g.ε * deriv (fun s ↦ w s (t' - g.β)) (g.ε * (x' - g.δ)) ∧
    deriv (fun y ↦ deriv (fun s ↦ transformedField g w s t') y) x' =
      deriv (fun y ↦ deriv (fun s ↦ w s (t' - g.β)) y) (g.ε * (x' - g.δ)) ∧
    deriv (fun s ↦ transformedField g w x' s) t' =
      deriv (fun s ↦ w (g.ε * (x' - g.δ)) s) (t' - g.β) := by
  have h1 : ∀ y, deriv (fun s ↦ transformedField g w s t') y =
      g.ε * deriv (fun s ↦ w s (t' - g.β)) (g.ε * (y - g.δ)) := fun y ↦ by
    rw [show (fun s ↦ transformedField g w s t') = fun s ↦ w (g.ε * s + (-g.ε * g.δ)) (t' - g.β)
      by funext s; simp only [transformedField_apply]; congr 1; ring,
      deriv_comp_affine_uncond (fun s ↦ w s (t' - g.β)) g.ε (-g.ε * g.δ) y]; congr 2; ring
  refine ⟨h1 x', ?_, ?_⟩
  · rw [show (fun y ↦ deriv (fun s ↦ transformedField g w s t') y) =
      fun y ↦ g.ε * deriv (fun s ↦ w s (t' - g.β)) (g.ε * y + (-g.ε * g.δ))
      by funext y; rw [h1 y]; congr 2; ring, deriv_const_mul_field,
      deriv_comp_affine_uncond (fun y ↦ deriv (fun s ↦ w s (t' - g.β)) y) g.ε (-g.ε * g.δ) x',
      ← mul_assoc, g.ε_mul_self, one_mul]; congr 1; ring
  · rw [show (fun s ↦ transformedField g w x' s) = fun s ↦ w (g.ε * (x' - g.δ)) (1 * s + (-g.β))
      by funext s; simp only [transformedField_apply]; congr 1; ring,
      deriv_comp_affine_uncond (fun s ↦ w (g.ε * (x' - g.δ)) s) 1 (-g.β) t', one_mul]; congr 1; ring

/-- Every `g : EquivTransform` maps any classical solution `(u, v)` of
`IsClassicalFlksSolution D τ r K κ u v` to a classical solution with transformed decay rate
`transformedKappa g κ`. -/
theorem isClassicalFlksSolution_transformedField (D τ r K : ℝ) (κ : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (g : EquivTransform) (hsol : IsClassicalFlksSolution D τ r K κ u v) :
    IsClassicalFlksSolution D τ r K (transformedKappa g κ)
      (transformedField g u) (transformedField g v) := by
  rw [isClassicalFlksSolution_def] at hsol ⊢; rcases hsol with ⟨hu_eq, hv_eq⟩
  refine ⟨fun x' t' ↦ ?_, fun x' t' ↦ ?_⟩
  · rcases transformedField_partials g u x' t' with ⟨_, huxx, hut⟩
    let H : ℝ → ℝ := fun y ↦ u y (t' - g.β) * fluxLimiter (deriv (fun s ↦ v s (t' - g.β)) y)
    have hflux : deriv (fun y ↦ transformedField g u y t' *
        fluxLimiter (deriv (fun s ↦ transformedField g v s t') y)) x' =
        deriv H (g.ε * (x' - g.δ)) := by
      have heq : (fun y ↦ transformedField g u y t' *
          fluxLimiter (deriv (fun s ↦ transformedField g v s t') y)) =
          fun y ↦ g.ε * H (g.ε * y + (-g.ε * g.δ)) := by
        funext y; rw [(transformedField_partials g v y t').1, fluxLimiter_mul_ε]
        simp only [transformedField_apply, H]
        rw [show g.ε * (y - g.δ) = g.ε * y + (-g.ε * g.δ) by ring]; ring
      rw [heq, deriv_const_mul_field, deriv_comp_affine_uncond H g.ε (-g.ε * g.δ) x',
        ← mul_assoc, g.ε_mul_self, one_mul]; congr 1; ring
    rw [hut, huxx, hflux]; exact hu_eq (g.ε * (x' - g.δ)) (t' - g.β)
  · rcases transformedField_partials g v x' t' with ⟨_, hvxx, hvt⟩
    rw [hvt, hvxx, transformedKappa_apply, transformedField_apply, transformedField_apply]
    exact hv_eq (g.ε * (x' - g.δ)) (t' - g.β)

/-- Equivalence (`iff`) of classical FLKS solutions under `g : EquivTransform`. -/
theorem isClassicalFlksSolution_transformedField_iff (D τ r K : ℝ) (κ : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (g : EquivTransform) :
    IsClassicalFlksSolution D τ r K (transformedKappa g κ)
      (transformedField g u) (transformedField g v) ↔
      IsClassicalFlksSolution D τ r K κ u v :=
  ⟨fun h ↦ by
    simpa using isClassicalFlksSolution_transformedField D τ r K (transformedKappa g κ)
      (transformedField g u) (transformedField g v) g⁻¹ h,
    isClassicalFlksSolution_transformedField D τ r K κ u v g⟩

private lemma sp0 (w : ℝ → ℝ → ℝ) (a b : ℝ) :
    Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) ![a, b] =
      deriv (fun s ↦ w s b) a := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![a, b]; let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have heq : (fun τ : ℝ ↦ w ((z₀ + τ • e₀) 0) ((z₀ + τ • e₀) 1)) = fun τ ↦ w (a + τ) b := by
    funext s; simp [z₀, e₀]
  rw [show (fun τ : ℝ ↦ (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) (z₀ + τ • e₀)) =
    fun τ ↦ w (a + τ) b from heq, deriv_comp_const_add (fun s ↦ w s b) a 0, add_zero]

private lemma sp1 (w : ℝ → ℝ → ℝ) (a b : ℝ) :
    Manifold.spatialPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) ![a, b] =
      deriv (fun s ↦ w a s) b := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![a, b]; let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have heq : (fun τ : ℝ ↦ w ((z₀ + τ • e₁) 0) ((z₀ + τ • e₁) 1)) = fun τ ↦ w a (b + τ) := by
    funext s; simp [z₀, e₁]
  rw [show (fun τ : ℝ ↦ (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) (z₀ + τ • e₁)) =
    fun τ ↦ w a (b + τ) from heq, deriv_comp_const_add (fun s ↦ w a s) b 0, add_zero]

private lemma flksJet2_at_point_eq (D τ r K : ℝ) (κ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) ![x, t]) 0 =
      deriv (fun s ↦ u x s) t - D * deriv (deriv (fun y ↦ u y t)) x +
        fluxLimiter (deriv (fun y ↦ v y t) x) * deriv (fun y ↦ u y t) x +
        u x t * fluxLimiterDeriv (deriv (fun y ↦ v y t) x) *
          deriv (deriv (fun y ↦ v y t)) x - r * u x t * (1 - u x t / K) ∧
    flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) ![x, t]) 1 =
      τ * deriv (fun s ↦ v x s) t - deriv (deriv (fun y ↦ v y t)) x + κ t * v x t - u x t := by
  have hsp00 : ∀ (w : ℝ → ℝ → ℝ) (a b : ℝ),
      Manifold.spatialPartial (0 : Fin 2)
        (Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1))) ![a, b] =
        deriv (deriv (fun s ↦ w s b)) a := fun w a b ↦ by
    rw [show Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) =
      fun z : Fin 2 → ℝ ↦ deriv (fun s ↦ w s (z 1)) (z 0) from funext fun z ↦ by
      conv_lhs => rw [show z = ![z 0, z 1] by ext i; fin_cases i <;> rfl]
      exact sp0 w (z 0) (z 1), sp0 (fun y s ↦ deriv (fun q ↦ w q s) y) a b]
  exact ⟨by simp [flksJet2_zero_apply, Manifold.sysJet2Ext_def, sp0, sp1, hsp00],
    by simp [flksJet2_one_apply, Manifold.sysJet2Ext_def, sp1, hsp00]⟩

/-- Pointwise invariance of the 2-jet FLKS operator `flksJet2` under `g : EquivTransform`. -/
theorem flksJet2_sysJet2Ext_transformedField (D τ r K : ℝ) (κ : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (g : EquivTransform) (x t : ℝ) :
    flksJet2 D τ r K (transformedKappa g κ)
      (Manifold.sysJet2Ext (pairField (transformedField g u) (transformedField g v))
        ![g.actX x, g.actT t]) =
      flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) ![x, t]) := by
  rcases flksJet2_at_point_eq D τ r K (transformedKappa g κ)
    (transformedField g u) (transformedField g v) (g.actX x) (g.actT t) with ⟨h0', h1'⟩
  rcases flksJet2_at_point_eq D τ r K κ u v x t with ⟨h0, h1⟩
  rcases transformedField_partials g u (g.actX x) (g.actT t) with ⟨hux, huxx, hut⟩
  rcases transformedField_partials g v (g.actX x) (g.actT t) with ⟨hvx, hvxx, hvt⟩
  have hx_inv : g.ε * (g.actX x - g.δ) = x := by
    rw [EquivTransform.actX_def, add_sub_cancel_right, ← mul_assoc, g.ε_mul_self, one_mul]
  have ht_inv : g.actT t - g.β = t := by simp [EquivTransform.actT_def]
  have hfeven : fluxLimiterDeriv (g.ε * deriv (fun s ↦ v s t) x) =
      fluxLimiterDeriv (deriv (fun s ↦ v s t) x) := by
    rcases g.ε_eq_one_or_neg_one with h | h <;> simp [h]
  funext a; match a with
  | 0 =>
    rw [h0', h0, hut, huxx, hux, hvx, hvxx, transformedField_act, hx_inv, ht_inv,
      fluxLimiter_mul_ε, hfeven]
    linear_combination fluxLimiter (deriv (fun s ↦ v s t) x) * deriv (fun s ↦ u s t) x *
      g.ε_mul_self
  | 1 =>
    rw [h1', h1, hvt, hvxx, transformedField_act, transformedField_act, transformedKappa_apply,
      hx_inv, ht_inv]
/-! ### 3. Flux-limiter scaling rigidity and derivation of the equivalence group -/
/-- **Flux-limiter scaling rigidity**: `F(α p) = β F(p)` with `α ≠ 0` holds iff `β = α` and
`α² = 1`. -/
theorem fluxLimiter_scaling_rigidity {α β : ℝ} (hα : α ≠ 0) :
    (∀ p : ℝ, fluxLimiter (α * p) = β * fluxLimiter p) ↔ β = α ∧ α ^ 2 = 1 := by
  constructor
  · intro h
    have hd := ((hasDerivAt_fluxLimiter (α * 0)).comp 0 ((hasDerivAt_id 0).const_mul α)).deriv
    have hd' := ((hasDerivAt_fluxLimiter 0).const_mul β).deriv
    change deriv (fun p ↦ fluxLimiter (α * p)) 0 = _ at hd
    rw [funext h, hd'] at hd; simp only [mul_zero, fluxLimiterDeriv_zero, one_mul, mul_one] at hd
    refine ⟨hd, ?_⟩
    have hs34 : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
      rw [show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h34 := h (3 / 4); rw [hd, fluxLimiter_def, fluxLimiter_def, hs34] at h34
    have hinv := mul_left_cancel₀ (mul_ne_zero hα (by norm_num : (3 / 4 : ℝ) ≠ 0))
      (show α * (3 / 4) * (√(1 + (α * (3 / 4)) ^ 2))⁻¹ = α * (3 / 4) * (5 / 4 : ℝ)⁻¹ by
        simpa [div_eq_mul_inv] using (by linear_combination h34 :
          (α * (3 / 4)) / √(1 + (α * (3 / 4)) ^ 2) = (α * (3 / 4)) / (5 / 4)))
    have hsq := congrArg (· ^ 2) (inv_injective hinv); rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  · rintro ⟨rfl, hα2⟩ p; rcases sq_eq_one_iff.mp hα2 with rfl | rfl <;> simp
private def MapsFlksJet2 (D τ r K : ℝ) (X : ℝ → ℝ → ℝ) (T U V κ κ' : ℝ → ℝ) : Prop :=
  ∀ u v u' v' : ℝ → ℝ → ℝ,
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 p.2) → ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v p.1 p.2) →
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u' p.1 p.2) → ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v' p.1 p.2) →
    (∀ x t, u' (X x t) (T t) = U (u x t)) → (∀ x t, v' (X x t) (T t) = V (v x t)) →
    ∀ x t : ℝ, flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) ![x, t]) = 0 →
      flksJet2 D τ r K κ' (Manifold.sysJet2Ext (pairField u' v') ![X x t, T t]) = 0
/-- Pointwise 2-jet equivalence transformation of the FLKS class for fixed `(D, τ, r, K)`: for
every `κ : ℝ → ℝ`, some `κ' : ℝ → ℝ` makes every `C²` intertwined pair `(u, v)` and `(u', v')`
with `u' (X x t) (T t) = U (u x t)` and `v' (X x t) (T t) = V (v x t)` carry 2-jet solutions of
`flksJet2 D τ r K κ` at `(x, t)` to 2-jet solutions of `flksJet2 D τ r K κ'` at `(X x t, T t)`. -/
def IsFlksEquivalenceTransform (D τ r K : ℝ) (X : ℝ → ℝ → ℝ) (T U V : ℝ → ℝ) : Prop :=
  ∀ κ : ℝ → ℝ, ∃ κ' : ℝ → ℝ, MapsFlksJet2 D τ r K X T U V κ κ'
/-- Definitional unfolding of `IsFlksEquivalenceTransform`. -/
lemma isFlksEquivalenceTransform_def (D τ r K : ℝ) (X : ℝ → ℝ → ℝ) (T U V : ℝ → ℝ) :
    IsFlksEquivalenceTransform D τ r K X T U V ↔
      ∀ κ : ℝ → ℝ, ∃ κ' : ℝ → ℝ, ∀ u v u' v' : ℝ → ℝ → ℝ,
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 p.2) → ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v p.1 p.2) →
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u' p.1 p.2) → ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v' p.1 p.2) →
        (∀ x t, u' (X x t) (T t) = U (u x t)) → (∀ x t, v' (X x t) (T t) = V (v x t)) →
        ∀ x t : ℝ, flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) ![x, t]) = 0 →
          flksJet2 D τ r K κ' (Manifold.sysJet2Ext (pairField u' v') ![X x t, T t]) = 0 := by rfl
/-- Every `g : EquivTransform` defines an FLKS equivalence transformation. -/
theorem EquivTransform.isFlksEquivalenceTransform (D τ r K : ℝ) (g : EquivTransform) :
    IsFlksEquivalenceTransform D τ r K (fun x _ ↦ g.actX x) g.actT id id := by
  intro κ; refine ⟨transformedKappa g κ, fun u v u' v' _ _ _ _ hu hv x t hjet ↦ ?_⟩
  have heq : ∀ (w w' : ℝ → ℝ → ℝ), (∀ a b, w' (g.actX a) (g.actT b) = w a b) →
      w' = transformedField g w := fun w w' hw ↦ by
    funext x' t'; have h := hw (g⁻¹.actX x') (g⁻¹.actT t')
    rw [EquivTransform.actX_apply_inv, EquivTransform.actT_apply_inv,
      EquivTransform.actX_inv_apply, EquivTransform.actT_inv_apply] at h; exact h
  rw [heq u u' hu, heq v v' hv, flksJet2_sysJet2Ext_transformedField, hjet]
private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) f from hf)).2.2

private lemma contDiff_inv_of_projectable {X : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2)) (hT : ContDiff ℝ 2 T)
    (hbij : Function.Bijective (fun p : ℝ × ℝ ↦ (X p.1 p.2, T p.2)))
    (hXx : ∀ x t, deriv (fun y ↦ X y t) x ≠ 0) (hTt : ∀ t, deriv T t ≠ 0) :
    ContDiff ℝ 2 (Equiv.ofBijective (fun p : ℝ × ℝ ↦ (X p.1 p.2, T p.2)) hbij).symm := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (X p.1 p.2, T p.2); let e := Equiv.ofBijective Φ hbij
  have hΦ : ContDiff ℝ 2 Φ := hX.prodMk (hT.comp contDiff_snd)
  rw [contDiff_iff_contDiffAt]; intro q; let p := e.symm q
  have hLX := ((hX.contDiffAt (x := p)).differentiableAt (by norm_num)).hasFDerivAt
  let Lx := fderiv ℝ (fun r : ℝ × ℝ ↦ X r.1 r.2) p
  have ha : Lx (1, 0) ≠ 0 := by
    have hline : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    rw [show Lx (1, 0) = deriv (fun y ↦ X y p.2) p.1 from
      (hLX.comp_hasDerivAt_of_eq p.1 hline Prod.mk.eta).deriv.symm]; exact hXx p.1 p.2
  have hLx_apply : ∀ v : ℝ × ℝ, Lx v = Lx (1, 0) * v.1 + Lx (0, 1) * v.2 := fun v ↦ by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  have hc : deriv T p.2 ≠ 0 := hTt p.2
  have hLT : HasFDerivAt (fun r : ℝ × ℝ ↦ T r.2) ((deriv T p.2) • snd ℝ ℝ ℝ) p :=
    ((((hT.contDiffAt (x := p.2)).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt).comp p
      (snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [mul_comm])
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((Lx (1, 0))⁻¹ • fst ℝ ℝ ℝ - (Lx (0, 1) / (Lx (1, 0) * deriv T p.2)) • snd ℝ ℝ ℝ).prod
      ((deriv T p.2)⁻¹ • snd ℝ ℝ ℝ)
  let cle : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (Lx.prod ((deriv T p.2) • snd ℝ ℝ ℝ)) M
      (fun ⟨u, v⟩ ↦ Prod.ext (by
        change (Lx (1, 0))⁻¹ * Lx (u, v) - (Lx (0, 1) / (Lx (1, 0) * deriv T p.2)) *
          (deriv T p.2 * v) = u; rw [hLx_apply (u, v)]; field_simp [ha, hc]; ring)
        (by change (deriv T p.2)⁻¹ * (deriv T p.2 * v) = v; field_simp [hc]))
      (fun ⟨u, v⟩ ↦ Prod.ext (by
        change Lx ((Lx (1, 0))⁻¹ * u - (Lx (0, 1) / (Lx (1, 0) * deriv T p.2)) * v,
          (deriv T p.2)⁻¹ * v) = u; rw [hLx_apply]; field_simp [ha, hc]; ring)
        (by change deriv T p.2 * ((deriv T p.2)⁻¹ * v) = v; field_simp [hc]))
  have hcle : HasFDerivAt Φ (cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hLX.prodMk hLT
  have hf_at : ContDiffAt ℝ 2 Φ p := hΦ.contDiffAt; have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  rw [← e.apply_symm_apply q]
  exact (hf_at.to_localInverse hcle hn).congr_of_eventuallyEq
    ((hf_at.hasStrictFDerivAt hcle hn).localInverse_unique (Filter.Eventually.of_forall e.left_inv))

private lemma chain_rule_intertwined {X : ℝ → ℝ → ℝ} {T W : ℝ → ℝ} {w w' : ℝ → ℝ → ℝ}
    (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2)) (hT : ContDiff ℝ 2 T) (hW : ContDiff ℝ 2 W)
    (hw : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ w p.1 p.2))
    (hw' : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ w' p.1 p.2))
    (hinter : ∀ x t, w' (X x t) (T t) = W (w x t))
    (x₀ t₀ : ℝ) (hXx : deriv (fun y ↦ X y t₀) x₀ ≠ 0) (hTt : deriv T t₀ ≠ 0) :
    deriv (fun y ↦ w' y (T t₀)) (X x₀ t₀) =
      deriv W (w x₀ t₀) * deriv (fun y ↦ w y t₀) x₀ / deriv (fun y ↦ X y t₀) x₀ ∧
    deriv (deriv (fun y ↦ w' y (T t₀))) (X x₀ t₀) =
      (deriv W (w x₀ t₀) * deriv (deriv (fun y ↦ w y t₀)) x₀ +
        deriv (deriv W) (w x₀ t₀) * deriv (fun y ↦ w y t₀) x₀ ^ 2 -
        (deriv W (w x₀ t₀) * deriv (fun y ↦ w y t₀) x₀ / deriv (fun y ↦ X y t₀) x₀) *
          deriv (deriv (fun y ↦ X y t₀)) x₀) / deriv (fun y ↦ X y t₀) x₀ ^ 2 ∧
    deriv (fun s ↦ w' (X x₀ t₀) s) (T t₀) =
      (deriv W (w x₀ t₀) * deriv (fun s ↦ w x₀ s) t₀ -
        (deriv W (w x₀ t₀) * deriv (fun y ↦ w y t₀) x₀ / deriv (fun y ↦ X y t₀) x₀) *
          deriv (fun s ↦ X x₀ s) t₀) / deriv T t₀ := by
  let g : ℝ → ℝ := fun y ↦ w' y (T t₀); let ξ : ℝ → ℝ := fun x ↦ X x t₀
  let f : ℝ → ℝ := fun x ↦ w x t₀
  have hg_c2 : ContDiff ℝ 2 g := hw'.comp (contDiff_id.prodMk contDiff_const)
  have hξ_c2 : ContDiff ℝ 2 ξ := hX.comp (contDiff_id.prodMk contDiff_const)
  have hf_c2 : ContDiff ℝ 2 f := hw.comp (contDiff_id.prodMk contDiff_const)
  have hd_g := hg_c2.differentiable (by norm_num); have hd_ξ := hξ_c2.differentiable (by norm_num)
  have hd_f := hf_c2.differentiable (by norm_num); have hd_W := hW.differentiable (by norm_num)
  have h1_all : ∀ x, deriv g (ξ x) * deriv ξ x = deriv W (f x) * deriv f x := fun x ↦ by
    have hl := ((hd_g (ξ x)).hasDerivAt.comp x (hd_ξ x).hasDerivAt).deriv
    have hr := ((hd_W (f x)).hasDerivAt.comp x (hd_f x).hasDerivAt).deriv
    change deriv (fun y ↦ g (ξ y)) x = _ at hl
    rw [show (fun y ↦ g (ξ y)) = fun y ↦ W (f y) from funext fun y ↦ hinter y t₀] at hl
    exact hl.symm.trans hr
  have h1 : deriv g (X x₀ t₀) = deriv W (f x₀) * deriv f x₀ / deriv ξ x₀ :=
    (eq_div_iff hXx).mpr (h1_all x₀)
  refine ⟨h1, ?_, ?_⟩
  · have hl_d := ((((contDiff_one_deriv hg_c2).differentiable (by norm_num) (ξ x₀)).hasDerivAt.comp
      x₀ (hd_ξ x₀).hasDerivAt).mul
      ((contDiff_one_deriv hξ_c2).differentiable (by norm_num) x₀).hasDerivAt).deriv
    have hr_d := ((((contDiff_one_deriv hW).differentiable (by norm_num) (f x₀)).hasDerivAt.comp
      x₀ (hd_f x₀).hasDerivAt).mul
      ((contDiff_one_deriv hf_c2).differentiable (by norm_num) x₀).hasDerivAt).deriv
    change deriv (fun x ↦ deriv g (ξ x) * deriv ξ x) x₀ =
      deriv (deriv g) (ξ x₀) * deriv ξ x₀ * deriv ξ x₀ + deriv g (ξ x₀) * deriv (deriv ξ) x₀ at hl_d
    change deriv (fun x ↦ deriv W (f x) * deriv f x) x₀ =
      deriv (deriv W) (f x₀) * deriv f x₀ * deriv f x₀ + deriv W (f x₀) * deriv (deriv f) x₀ at hr_d
    rw [funext h1_all, hr_d] at hl_d; change deriv (deriv g) (ξ x₀) = _
    rw [show deriv g (ξ x₀) = deriv W (f x₀) * deriv f x₀ / deriv ξ x₀ from h1] at hl_d
    exact (eq_div_iff (pow_ne_zero 2 hXx)).mpr (by linear_combination -hl_d)
  · have hLw' :=
      ((hw'.contDiffAt (x := (X x₀ t₀, T t₀))).differentiableAt (by norm_num)).hasFDerivAt
    let Lw' := fderiv ℝ (fun r : ℝ × ℝ ↦ w' r.1 r.2) (X x₀ t₀, T t₀)
    have hline1 : HasDerivAt (fun y : ℝ ↦ (y, T t₀)) (1, 0) (X x₀ t₀) :=
      (hasDerivAt_id' (X x₀ t₀)).prodMk (hasDerivAt_const (X x₀ t₀) (T t₀))
    have hline2 : HasDerivAt (fun s : ℝ ↦ (X x₀ t₀, s)) (0, 1) (T t₀) :=
      (hasDerivAt_const (T t₀) (X x₀ t₀)).prodMk (hasDerivAt_id' (T t₀))
    have hcurve : HasDerivAt (fun s ↦ (X x₀ s, T s))
        (deriv (fun s ↦ X x₀ s) t₀, deriv T t₀) t₀ :=
      (((hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) t₀).hasDerivAt
        |>.prodMk ((hT.differentiable (by norm_num)) t₀).hasDerivAt
    have hl_t := (hLw'.comp_hasDerivAt_of_eq t₀ hcurve rfl).deriv
    have hr_t := ((hd_W (f x₀)).hasDerivAt.comp t₀
      (((hw.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by norm_num)) t₀).hasDerivAt).deriv
    change deriv (fun s ↦ w' (X x₀ s) (T s)) t₀ = _ at hl_t
    change deriv (fun s ↦ W (w x₀ s)) t₀ = deriv W (f x₀) * deriv (fun s ↦ w x₀ s) t₀ at hr_t
    have hdecomp : Lw' (deriv (fun s ↦ X x₀ s) t₀, deriv T t₀) =
        Lw' (1, 0) * deriv (fun s ↦ X x₀ s) t₀ + Lw' (0, 1) * deriv T t₀ := by
      conv_lhs => rw [show (deriv (fun s ↦ X x₀ s) t₀, deriv T t₀) =
        deriv (fun s ↦ X x₀ s) t₀ • ((1 : ℝ), (0 : ℝ)) + deriv T t₀ • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp]
      rw [map_add, map_smul, map_smul]; simp [mul_comm]
    have hLw'1 : Lw' (1, 0) = deriv g (X x₀ t₀) :=
      (hLw'.comp_hasDerivAt_of_eq (X x₀ t₀) hline1 rfl).deriv.symm
    have hLw'2 : Lw' (0, 1) = deriv (fun s ↦ w' (X x₀ t₀) s) (T t₀) :=
      (hLw'.comp_hasDerivAt_of_eq (T t₀) hline2 rfl).deriv.symm
    rw [show (fun s ↦ w' (X x₀ s) (T s)) = fun s ↦ W (w x₀ s) from funext (hinter x₀), hr_t,
      hdecomp, hLw'1, h1, hLw'2] at hl_t
    exact (eq_div_iff hTt).mpr (by linear_combination -hl_t)

private noncomputable def quadPoly (x₀ t₀ w₀ p q r₂ x t : ℝ) : ℝ :=
  w₀ + p * (x - x₀) + q * (t - t₀) + (1 / 2) * r₂ * (x - x₀) ^ 2

private lemma quadPoly_jet (x₀ t₀ w₀ p q r₂ : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ quadPoly x₀ t₀ w₀ p q r₂ z.1 z.2) ∧
    quadPoly x₀ t₀ w₀ p q r₂ x₀ t₀ = w₀ ∧
    deriv (fun y ↦ quadPoly x₀ t₀ w₀ p q r₂ y t₀) x₀ = p ∧
    deriv (deriv (fun y ↦ quadPoly x₀ t₀ w₀ p q r₂ y t₀)) x₀ = r₂ ∧
    deriv (fun s ↦ quadPoly x₀ t₀ w₀ p q r₂ x₀ s) t₀ = q := by
  have hc2 : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ quadPoly x₀ t₀ w₀ p q r₂ z.1 z.2) :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2)))
  have hwx : ∀ x, HasDerivAt (fun y ↦ quadPoly x₀ t₀ w₀ p q r₂ y t₀) (p + r₂ * (x - x₀)) x :=
    fun x ↦ by
      have hsub := (hasDerivAt_id' x).sub_const x₀
      change HasDerivAt
        (fun y ↦ w₀ + p * (y - x₀) + q * (t₀ - t₀) + (1 / 2) * r₂ * (y - x₀) ^ 2) _ x
      convert (((hsub.const_mul p).const_add w₀).add_const (q * (t₀ - t₀))).add
        ((hsub.pow 2).const_mul ((1 / 2) * r₂)) using 1; ring
  have hwxx : HasDerivAt (deriv (fun y ↦ quadPoly x₀ t₀ w₀ p q r₂ y t₀)) r₂ x₀ := by
    rw [show deriv (fun y ↦ quadPoly x₀ t₀ w₀ p q r₂ y t₀) = fun x ↦ p + r₂ * (x - x₀) from
      funext fun x ↦ (hwx x).deriv]
    simpa using (((hasDerivAt_id' x₀).sub_const x₀).const_mul r₂).const_add p
  have hwt : HasDerivAt (fun s ↦ quadPoly x₀ t₀ w₀ p q r₂ x₀ s) q t₀ := by
    rw [show (fun s ↦ quadPoly x₀ t₀ w₀ p q r₂ x₀ s) = fun s ↦ w₀ + q * (s - t₀) by
      funext s; simp [quadPoly]]
    simpa using (((hasDerivAt_id' t₀).sub_const t₀).const_mul q).const_add w₀
  exact ⟨hc2, by simp [quadPoly], by simpa using (hwx x₀).deriv, hwxx.deriv, hwt.deriv⟩

private lemma eq_affine_of_deriv_const {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hd : ∀ x, deriv f x = c) (x : ℝ) : f x = c * x + f 0 := by
  have hconst := is_const_of_deriv_eq_zero (hf.sub (differentiable_id.const_mul c)) (fun y ↦ by
    have h1 := ((hf y).hasDerivAt.sub ((hasDerivAt_id' y).const_mul c)).deriv
    change deriv (f - fun y ↦ c * id y) y = _ at h1; rw [h1, hd y, mul_one, sub_self]) x 0
  change f x - c * id x = f 0 - c * id 0 at hconst; dsimp only [id] at hconst; linarith

private lemma quad_coeffs_eq_zero {c₀ c₁ c₂ : ℝ}
    (h : ∀ p : ℝ, c₀ + c₁ * p + c₂ * p ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); exact ⟨by linarith, by linarith, by linarith⟩

/-- **Classification and uniqueness of the FLKS equivalence group**: let `D, τ, r, K > 0`, and let
`(x, t, u, v) ↦ (X(x, t), T(t), U(u), V(v))` be any `C²` projectable point transformation such that
`(x, t) ↦ (X(x, t), T(t))` is bijective and `X_x, T', U'` never vanish. Then `(X, T, U, V)` is an
equivalence transformation of the FLKS class (`IsFlksEquivalenceTransform D τ r K X T U V`) if and
only if it is induced by an element `g : EquivTransform`, i.e., `X(x, t) = g.ε * x + g.δ`,
`T(t) = t + g.β`, `U(u) = u`, and `V(v) = v`. -/
theorem isFlksEquivalenceTransform_iff_exists_equivTransform
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K)
    {X : ℝ → ℝ → ℝ} {T U V : ℝ → ℝ}
    (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2)) (hT : ContDiff ℝ 2 T)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hbij : Function.Bijective (fun p : ℝ × ℝ ↦ (X p.1 p.2, T p.2)))
    (hXx : ∀ x t, deriv (fun y ↦ X y t) x ≠ 0) (hTt : ∀ t, deriv T t ≠ 0)
    (hUu : ∀ u, deriv U u ≠ 0) :
    IsFlksEquivalenceTransform D τ r K X T U V ↔
      ∃ g : EquivTransform, (∀ x t, X x t = g.ε * x + g.δ) ∧ (∀ t, T t = t + g.β) ∧
        (∀ u, U u = u) ∧ (∀ v, V v = v) := by
  constructor
  · intro hequiv
    let e := Equiv.ofBijective (fun p : ℝ × ℝ ↦ (X p.1 p.2, T p.2)) hbij
    have he_symm_c2 := contDiff_inv_of_projectable hX hT hbij hXx hTt
    have hprobe : ∀ {κ κ' : ℝ → ℝ}, MapsFlksJet2 D τ r K X T U V κ κ' →
        ∀ (x₀ t₀ u₀ v₀ p_u r_u : ℝ),
        ((deriv U u₀ * (D * r_u + r * u₀ * (1 - u₀ / K)) -
            (deriv U u₀ * p_u / deriv (fun y ↦ X y t₀) x₀) *
              deriv (fun s ↦ X x₀ s) t₀) / deriv T t₀ -
          D * ((deriv U u₀ * r_u + deriv (deriv U) u₀ * p_u ^ 2 -
            (deriv U u₀ * p_u / deriv (fun y ↦ X y t₀) x₀) *
              deriv (deriv (fun y ↦ X y t₀)) x₀) / deriv (fun y ↦ X y t₀) x₀ ^ 2) -
          r * U u₀ * (1 - U u₀ / K) = 0) ∧
        (τ * (deriv V v₀ * ((-κ t₀ * v₀ + u₀) / τ) / deriv T t₀) +
          κ' (T t₀) * V v₀ - U u₀ = 0) := by
      intro κ κ' hκ x₀ t₀ u₀ v₀ p_u r_u
      let q_u := D * r_u + r * u₀ * (1 - u₀ / K); let q_v := (-κ t₀ * v₀ + u₀) / τ
      rcases quadPoly_jet x₀ t₀ u₀ p_u q_u r_u with ⟨hu_c2, hu0, hux, huxx, hut⟩
      rcases quadPoly_jet x₀ t₀ v₀ 0 q_v 0 with ⟨hv_c2, hv0, hvx, hvxx, hvt⟩
      let u' : ℝ → ℝ → ℝ := fun x' t' ↦
        U (quadPoly x₀ t₀ u₀ p_u q_u r_u (e.symm (x', t')).1 (e.symm (x', t')).2)
      let v' : ℝ → ℝ → ℝ := fun x' t' ↦
        V (quadPoly x₀ t₀ v₀ 0 q_v 0 (e.symm (x', t')).1 (e.symm (x', t')).2)
      have hu_inter : ∀ x t, u' (X x t) (T t) = U (quadPoly x₀ t₀ u₀ p_u q_u r_u x t) :=
        fun x t ↦ by dsimp [u']; rw [show (X x t, T t) = e (x, t) from rfl, e.symm_apply_apply]
      have hv_inter : ∀ x t, v' (X x t) (T t) = V (quadPoly x₀ t₀ v₀ 0 q_v 0 x t) :=
        fun x t ↦ by dsimp [v']; rw [show (X x t, T t) = e (x, t) from rfl, e.symm_apply_apply]
      have hsol : flksJet2 D τ r K κ (Manifold.sysJet2Ext
          (pairField (quadPoly x₀ t₀ u₀ p_u q_u r_u) (quadPoly x₀ t₀ v₀ 0 q_v 0)) ![x₀, t₀]) = 0 :=
        (flksJet2_eq_zero_iff _ _ _ _ _ _).mpr <| by
          rcases flksJet2_at_point_eq D τ r K κ (quadPoly x₀ t₀ u₀ p_u q_u r_u)
            (quadPoly x₀ t₀ v₀ 0 q_v 0) x₀ t₀ with ⟨h0, h1⟩
          rw [h0, h1, hu0, hux, huxx, hut, hv0, hvx, hvxx, hvt, fluxLimiter_zero]
          exact ⟨by dsimp [q_u]; ring, by dsimp [q_v]; field_simp [hτ.ne']; ring⟩
      have hsol' := (flksJet2_eq_zero_iff _ _ _ _ _ _).mp
        (hκ _ _ u' v' hu_c2 hv_c2 (hU.comp (hu_c2.comp he_symm_c2))
          (hV.comp (hv_c2.comp he_symm_c2)) hu_inter hv_inter x₀ t₀ hsol)
      rcases flksJet2_at_point_eq D τ r K κ' u' v' (X x₀ t₀) (T t₀) with ⟨h0', h1'⟩
      rcases chain_rule_intertwined hX hT hU hu_c2 (hU.comp (hu_c2.comp he_symm_c2))
        hu_inter x₀ t₀ (hXx x₀ t₀) (hTt t₀) with ⟨hdu_x, hdu_xx, hdu_t⟩
      rcases chain_rule_intertwined hX hT hV hv_c2 (hV.comp (hv_c2.comp he_symm_c2))
        hv_inter x₀ t₀ (hXx x₀ t₀) (hTt t₀) with ⟨hdv_x, hdv_xx, hdv_t⟩
      rw [h0', h1', hu_inter x₀ t₀, hv_inter x₀ t₀, hdu_x, hdu_xx, hdu_t, hdv_x, hdv_xx, hdv_t,
        hu0, hux, huxx, hut, hv0, hvx, hvxx, hvt] at hsol'
      dsimp only [q_u, q_v] at hsol'; simp only [mul_zero, zero_div, fluxLimiter_zero] at hsol'
      exact ⟨by linear_combination hsol'.1, by linear_combination hsol'.2⟩
    obtain ⟨κ'₀, hκ₀⟩ := hequiv (fun _ ↦ 0); obtain ⟨κ'₁, hκ₁⟩ := hequiv (fun _ ↦ 1)
    have hXx_sq : ∀ x₀ t₀, deriv (fun y ↦ X y t₀) x₀ ^ 2 = deriv T t₀ := fun x₀ t₀ ↦ by
      have hp1 := (hprobe hκ₀ x₀ t₀ 0 0 0 1).1; have hp0 := (hprobe hκ₀ x₀ t₀ 0 0 0 0).1
      simp only [sq, mul_zero, zero_mul, sub_zero, add_zero, zero_div, mul_one] at hp1 hp0
      have hdiff : deriv U 0 * D / deriv T t₀ =
          D * (deriv U 0 / (deriv (fun y ↦ X y t₀) x₀ * deriv (fun y ↦ X y t₀) x₀)) := by linarith
      rw [← mul_div_assoc, div_eq_div_iff (hTt t₀) (mul_ne_zero (hXx x₀ t₀) (hXx x₀ t₀)),
        mul_comm D (deriv U 0)] at hdiff
      simpa [sq] using mul_left_cancel₀ (mul_ne_zero (hUu 0) hD.ne') hdiff
    have hXx_indep : ∀ t₀ x, deriv (fun y ↦ X y t₀) x = deriv (fun y ↦ X y t₀) 0 := fun t₀ x ↦ by
      let ξ : ℝ → ℝ := fun y ↦ X y t₀
      have hcont :=
        (contDiff_one_deriv (hX.comp (contDiff_id.prodMk (contDiff_const (c := t₀))))).continuous
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hXx_sq x t₀).trans (hXx_sq 0 t₀).symm) with h | hneg
      · exact h
      · exfalso
        have h0_mem : (0 : ℝ) ∈ Set.uIcc (deriv ξ 0) (deriv ξ x) := by
          rw [hneg, Set.mem_uIcc]; rcases le_total (deriv ξ 0) 0 with hle | hge
          · exact Or.inl ⟨hle, by linarith⟩
          · exact Or.inr ⟨by linarith, hge⟩
        obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem; exact hXx z t₀ hz
    have hXxx_zero : ∀ x₀ t₀, deriv (deriv (fun y ↦ X y t₀)) x₀ = 0 := fun x₀ t₀ ↦ by
      rw [funext (hXx_indep t₀), deriv_const]
    have hstep2 : ∀ x₀ t₀ u₀, deriv (fun s ↦ X x₀ s) t₀ = 0 ∧ deriv (deriv U) u₀ = 0 ∧
        deriv U u₀ * (r * u₀ * (1 - u₀ / K)) / deriv T t₀ = r * U u₀ * (1 - U u₀ / K) :=
      fun x₀ t₀ u₀ ↦ by
        have ha := hXx x₀ t₀; have hc := hTt t₀
        have hq : ∀ p_u : ℝ,
            (deriv U u₀ * (r * u₀ * (1 - u₀ / K)) / deriv T t₀ - r * U u₀ * (1 - U u₀ / K)) +
              (-(deriv U u₀ * deriv (fun s ↦ X x₀ s) t₀ /
                (deriv (fun y ↦ X y t₀) x₀ * deriv T t₀))) * p_u +
              (-(D * deriv (deriv U) u₀ / deriv (fun y ↦ X y t₀) x₀ ^ 2)) * p_u ^ 2 = 0 :=
          fun p_u ↦ by
            have h := (hprobe hκ₀ x₀ t₀ u₀ 0 p_u 0).1
            simp only [hXxx_zero x₀ t₀, mul_zero, zero_add, sub_zero] at h
            field_simp [ha, hc] at h ⊢; linear_combination h
        rcases quad_coeffs_eq_zero hq with ⟨hc0, hc1, hc2⟩
        rw [neg_eq_zero, div_eq_zero_iff] at hc1 hc2
        exact ⟨(mul_eq_zero.mp (hc1.resolve_right (mul_ne_zero ha hc))).resolve_left (hUu u₀),
          (mul_eq_zero.mp (hc2.resolve_right (pow_ne_zero 2 ha))).resolve_left hD.ne',
          sub_eq_zero.mp hc0⟩
    have hdU_const : ∀ u, deriv U u = deriv U 0 := fun u ↦
      is_const_of_deriv_eq_zero ((contDiff_one_deriv hU).differentiable (by norm_num))
        (fun z ↦ (hstep2 0 0 z).2.1) u 0
    have hU_aff : ∀ u, U u = deriv U 0 * u + U 0 :=
      eq_affine_of_deriv_const (hU.differentiable (by norm_num)) hdU_const
    let γ := deriv U 0; let μ := U 0; have hγ_ne : γ ≠ 0 := hUu 0
    have hlog_poly : ∀ t₀ u₀, (deriv T t₀ * μ * (K - μ)) +
        (deriv T t₀ * γ * (K - 2 * μ) - γ * K) * u₀ + (γ * (1 - deriv T t₀ * γ)) * u₀ ^ 2 = 0 :=
      fun t₀ u₀ ↦ by
        have h := (hstep2 0 t₀ u₀).2.2; rw [hdU_const u₀, hU_aff u₀] at h
        change γ * (r * u₀ * (1 - u₀ / K)) / deriv T t₀ = r * (γ * u₀ + μ) * (1 - (γ * u₀ + μ) / K)
          at h
        field_simp [hTt t₀, hK.ne', hr.ne'] at h; linear_combination -h
    have hU_and_T : μ = 0 ∧ γ = 1 ∧ ∀ t₀, deriv T t₀ = 1 := by
      have hpos : ∀ t₀, 0 < deriv T t₀ := fun t₀ ↦ (hXx_sq 0 t₀) ▸ sq_pos_of_ne_zero (hXx 0 t₀)
      rcases quad_coeffs_eq_zero (hlog_poly 0) with ⟨hc0, hc1, hc2⟩
      have hdTγ : deriv T 0 * γ = 1 := by linarith [(mul_eq_zero.mp hc2).resolve_left hγ_ne]
      have hγ_pos : 0 < γ := by nlinarith [hpos 0]
      have hμ_zero : μ = 0 := by
        rcases mul_eq_zero.mp hc0 with h | _
        · exact (mul_eq_zero.mp h).resolve_left (hpos 0).ne'
        · exfalso; nlinarith [hc1, hdTγ]
      have hγ_one : γ = 1 := by nlinarith [hc1, hdTγ, hμ_zero]
      refine ⟨hμ_zero, hγ_one, fun t₀ ↦ by
        have hc := (quad_coeffs_eq_zero (hlog_poly t₀)).2.2
        rw [hγ_one, one_mul] at hc; linarith⟩
    rcases hU_and_T with ⟨hμ_zero, hγ_one, hdT_one⟩
    have hU_id : ∀ u, U u = u := fun u ↦ by
      rw [hU_aff u]; change γ * u + μ = u; rw [hγ_one, hμ_zero]; ring
    have hT_eq : ∀ t, T t = t + T 0 := fun t ↦ by
      simpa using eq_affine_of_deriv_const (hT.differentiable (by norm_num)) hdT_one t
    let ε := deriv (fun y ↦ X y 0) 0
    have hε_sq : ε ^ 2 = 1 := (hXx_sq 0 0).trans (hdT_one 0)
    have hX_eq : ∀ x t, X x t = ε * x + X 0 0 := fun x t ↦
      (is_const_of_deriv_eq_zero
        (hX.comp (contDiff_const.prodMk contDiff_id) |>.differentiable (by norm_num))
        (fun s ↦ (hstep2 x s 0).1) t 0).trans
        (eq_affine_of_deriv_const
          (hX.comp (contDiff_id.prodMk contDiff_const) |>.differentiable (by norm_num))
          (hXx_indep 0) x)
    have hdV_one : ∀ v₀, deriv V v₀ = 1 := fun v₀ ↦ by
      have hv1 := (hprobe hκ₀ 0 0 1 v₀ 0 0).2; have hv0 := (hprobe hκ₀ 0 0 0 v₀ 0 0).2
      simp only [neg_zero, zero_mul, zero_add, hU_id, hdT_one 0, div_one, zero_div, mul_zero]
        at hv1 hv0
      have hdiff : τ * (deriv V v₀ * (1 / τ)) - 1 = 0 := by linarith
      field_simp [hτ.ne'] at hdiff; linarith
    have hV_aff : ∀ v, V v = v + V 0 := fun v ↦ by
      simpa using eq_affine_of_deriv_const (hV.differentiable (by norm_num)) hdV_one v
    have hV0_zero : V 0 = 0 := by
      have hw1 := (hprobe hκ₁ 0 0 0 1 0 0).2; have hw0 := (hprobe hκ₁ 0 0 0 0 0 0).2
      simp only [mul_one, mul_zero, add_zero, hU_id, hdT_one 0, div_one, hdV_one, one_mul,
        zero_div, sub_zero] at hw1 hw0
      rw [hV_aff 1] at hw1
      have hw1' : -1 + κ'₁ (T 0) * (1 + V 0) = 0 := by field_simp [hτ.ne'] at hw1; linarith
      have hκ1_eq : κ'₁ (T 0) = 1 := by linarith
      rw [hκ1_eq] at hw0; linarith
    exact ⟨⟨ε, X 0 0, T 0, hε_sq⟩, hX_eq, hT_eq, hU_id,
      fun v ↦ by rw [hV_aff v, hV0_zero, add_zero]⟩
  · rintro ⟨g, hX_eq, hT_eq, hU_eq, hV_eq⟩
    rw [show X = fun x _ ↦ g.actX x from funext fun x ↦ funext (hX_eq x),
      show T = g.actT from funext hT_eq, show U = id from funext hU_eq,
      show V = id from funext hV_eq]
    exact g.isFlksEquivalenceTransform D τ r K

/-- **Diagonal projectable form of the equivalence group**: specialization of
`isFlksEquivalenceTransform_iff_exists_equivTransform` to `(x, t, u, v) ↦ (X(x), T(t), U(u), V(v))`
with bijective `X, T` and nonzero `X', T', U'`. -/
theorem isFlksDiagonalEquivalence_iff_exists_equivTransform
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K)
    {X T U V : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hT : ContDiff ℝ 2 T)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hXbij : Function.Bijective X) (hTbij : Function.Bijective T)
    (hXx : ∀ x, deriv X x ≠ 0) (hTt : ∀ t, deriv T t ≠ 0) (hUu : ∀ u, deriv U u ≠ 0) :
    IsFlksEquivalenceTransform D τ r K (fun x _ ↦ X x) T U V ↔
      ∃ g : EquivTransform, (∀ x, X x = g.ε * x + g.δ) ∧ (∀ t, T t = t + g.β) ∧
        (∀ u, U u = u) ∧ (∀ v, V v = v) := by
  have hbij : Function.Bijective (fun p : ℝ × ℝ ↦ (X p.1, T p.2)) :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hXbij.1 (Prod.mk.inj h).1) (hTbij.1 (Prod.mk.inj h).2),
      fun ⟨x', t'⟩ ↦ let ⟨x, hx⟩ := hXbij.2 x'; let ⟨t, ht⟩ := hTbij.2 t'
        ⟨(x, t), Prod.ext hx ht⟩⟩
  rw [isFlksEquivalenceTransform_iff_exists_equivTransform hD hτ hr hK (hX.comp contDiff_fst)
    hT hU hV hbij (fun x _ ↦ hXx x) hTt hUu]
  exact ⟨fun ⟨g, h1, h2, h3, h4⟩ ↦ ⟨g, fun x ↦ h1 x 0, h2, h3, h4⟩,
    fun ⟨g, h1, h2, h3, h4⟩ ↦ ⟨g, fun x _ ↦ h1 x, h2, h3, h4⟩⟩

/-- **Uniqueness of `transformedKappa g κ`**: for any `g : EquivTransform`, `τ ≠ 0`, and continuous
`κ : ℝ → ℝ`, if `κ'` makes `transformedField g` map solutions of `IsClassicalFlksSolution D τ r K κ`
to solutions of `IsClassicalFlksSolution D τ r K κ'`, then `κ' = transformedKappa g κ`. -/
theorem transformedKappa_unique_of_preserves_solutions {D τ r K : ℝ} (hτ : τ ≠ 0)
    {κ κ' : ℝ → ℝ} (hκ : Continuous κ) (g : EquivTransform)
    (hpres : ∀ u v : ℝ → ℝ → ℝ, IsClassicalFlksSolution D τ r K κ u v →
      IsClassicalFlksSolution D τ r K κ' (transformedField g u) (transformedField g v)) :
    κ' = transformedKappa g κ := by
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let v : ℝ → ℝ → ℝ := fun _ t ↦ decayFactor τ κ 0 t
  have hsol : IsClassicalFlksSolution D τ r K κ u v := by
    rw [isClassicalFlksSolution_def]; refine ⟨fun x t ↦ by simp [u], fun x t ↦ ?_⟩
    have hvx : deriv (fun y ↦ deriv (fun s ↦ v s t) y) x = 0 := by simp [v]
    have hvt : τ * deriv (fun s ↦ v x s) t = -κ t * decayFactor τ κ 0 t := by
      have h := decayFactor_ode hτ hκ 0 t; dsimp only [v]; linarith
    rw [hvt, hvx]; dsimp only [u, v]; ring
  have hsol' := ((isClassicalFlksSolution_def _ _ _ _ _ _ _).mp (hpres u v hsol)).2 0
  have hexact := ((isClassicalFlksSolution_def _ _ _ _ _ _ _).mp
    (isClassicalFlksSolution_transformedField D τ r K κ u v g hsol)).2 0
  funext t'; have h1 := hsol' t'; have h2 := hexact t'
  have hsub : (κ' t' - transformedKappa g κ t') * decayFactor τ κ 0 (t' - g.β) = 0 := by
    simp only [transformedField_apply, u, v] at h1 h2; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (decayFactor_ne_zero τ κ 0 (t' - g.β)))

/-! ### 4. Action on constant decay rates and inequivalence of distinct constants -/

/-- Every equivalence transformation leaves any constant decay rate `κ ≡ κ₀` unchanged. -/
@[simp] theorem transformedKappa_const (g : EquivTransform) (κ₀ : ℝ) :
    transformedKappa g (fun _ ↦ κ₀) = fun _ ↦ κ₀ := by funext t'; rfl
/-- `transformedKappa g` is a bijection on `ℝ → ℝ`. -/
theorem transformedKappa_bijective (g : EquivTransform) : Function.Bijective (transformedKappa g) :=
  ⟨fun κ₁ κ₂ h ↦ by rw [← transformedKappa_inv_cancel g κ₁, h, transformedKappa_inv_cancel],
    fun κ' ↦ ⟨transformedKappa g⁻¹ κ', transformedKappa_cancel_inv g κ'⟩⟩
/-- `transformedKappa g` is injective on `ℝ → ℝ`. -/
theorem transformedKappa_injective (g : EquivTransform) : Function.Injective (transformedKappa g) :=
  (transformedKappa_bijective g).1
/-- `transformedKappa g κ` equals the constant `κ₀` if and only if `κ` equals the constant `κ₀`. -/
@[simp] theorem transformedKappa_eq_const_iff (g : EquivTransform) (κ : ℝ → ℝ) (κ₀ : ℝ) :
    transformedKappa g κ = (fun _ ↦ κ₀) ↔ κ = fun _ ↦ κ₀ :=
  ⟨fun h ↦ by rw [← transformedKappa_inv_cancel g κ, h, transformedKappa_const],
    fun h ↦ by rw [h, transformedKappa_const]⟩
/-- `transformedKappa g κ` is a constant function if and only if `κ` is a constant function. -/
theorem exists_const_transformedKappa_iff (g : EquivTransform) (κ : ℝ → ℝ) :
    (∃ c : ℝ, transformedKappa g κ = fun _ ↦ c) ↔ ∃ c : ℝ, κ = fun _ ↦ c :=
  exists_congr fun c ↦ transformedKappa_eq_const_iff g κ c
/-- **Inequivalence of distinct constant decay rates**: if `κ₁ ≠ κ₂`, no element of the equivalence
group `EquivTransform` maps the constant decay profile `fun _ ↦ κ₁` to `fun _ ↦ κ₂`. -/
theorem not_exists_equivTransform_const_ne {κ₁ κ₂ : ℝ} (hne : κ₁ ≠ κ₂) :
    ¬ ∃ g : EquivTransform, transformedKappa g (fun _ ↦ κ₁) = fun _ ↦ κ₂ := by
  rintro ⟨g, hg⟩; rw [transformedKappa_const] at hg; exact hne (congrFun hg 0)
/-- In particular, a nonzero constant decay rate `κ₀ ≠ 0` is inequivalent under `EquivTransform` to
the zero-decay limiting model `κ ≡ 0`. -/
theorem not_exists_equivTransform_const_zero {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    ¬ ∃ g : EquivTransform, transformedKappa g (fun _ ↦ κ₀) = fun _ ↦ 0 :=
  not_exists_equivTransform_const_ne hκ₀
end Papers.arxiv_2605_21394

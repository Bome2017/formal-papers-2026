module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyang Zhang, Kenneth W. Shum,
   "Formalization of Line Search Methods by Lean", arXiv:2606.25412,
   https://arxiv.org/abs/2606.25412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mathematical Foundations for Line Search Methods in $\mathbb{R}^n$

Formalization of Section 2 and Section 3.1 of Yiyang Zhang and
Kenneth W. Shum, *Formalization of Line Search Methods by Lean* (`arXiv:2606.25412`).

We model $\mathbb{R}^n$ directly on Mathlib's canonical Euclidean inner-product space
`EuclideanSpace ℝ (Fin n)` (rather than the sup-norm function type `Fin n → ℝ`), establish the
basic inner-product, norm, and Cauchy–Schwarz identities, define gradient Lipschitz continuity and
the first-order Armijo approximation property, bridge both to `TauCeti.HasLipschitzGrad`, and
prove that every descent direction admits a strictly decreasing positive step size.

## Main declarations

- **Euclidean inner product & norm** (Section 2.1): `inner_eq_sum`, `norm_eq_sqrt_inner`,
  `inner_self_nonneg`, `norm_sq_eq_inner`, `inner_le_norm_mul_norm`.
- **Gradient Lipschitz continuity & first-order approximation** (Section 2.2):
  `gradLipschitz`, `gradLipschitz_def`, `gradLipschitz_iff`,
  `gradLipschitz_of_hasLipschitzGrad`, `hasLipschitzGrad_iff_gradLipschitz`,
  `firstOrderApprox`, `firstOrderApprox_def`, `firstOrderApprox_iff`,
  `firstOrderApprox_of_hasFDerivAt`, `firstOrderApprox_of_hasLipschitzGrad`.
- **Descent directions** (Section 3.1): `isDescentDirection`, `isDescentDirection_def`,
  `isDescentDirection_iff`, `isDescentDirection_neg_grad`, `descentImpliesDecrease`.

## Source correspondence

- `linesearch_arxiv.tex` (`arXiv:2606.25412`):
  - Section 2.1 (`lines 121–210`): `inner_eq_sum`, `norm_eq_sqrt_inner`, `inner_self_nonneg`
    (`innerproSelfNonneg`), `norm_sq_eq_inner` (`vnorm_sq`), `inner_le_norm_mul_norm`
    (`cauchySchwarz`).
  - Section 2.2 (`lines 212–280`, ): `gradLipschitz`
    (`GradLipschitz`), `firstOrderApprox` (`FirstOrderApprox`), plus bridges to
    `TauCeti.HasLipschitzGrad`.
  - Section 3.1 (`lines 288–333`): `isDescentDirection`, `isDescentDirection_neg_grad`,
    `descentImpliesDecrease`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25412

section EuclideanFoundations

variable {n : ℕ}

/-- Coordinate sum formula for the Euclidean inner product on `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Euclidean norm expressed as the square root of the self inner product. -/
theorem norm_eq_sqrt_inner (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt ⟪x, x⟫ :=
  norm_eq_sqrt_real_inner x

/-- Positive semi-definiteness of the Euclidean inner product (`innerproSelfNonneg`). -/
theorem inner_self_nonneg (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, x⟫ :=
  real_inner_self_nonneg

/-- Squared Euclidean norm equals the self inner product (`vnorm_sq`). -/
theorem norm_sq_eq_inner (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ⟪x, x⟫ :=
  (real_inner_self_eq_norm_sq x).symm

/-- Cauchy–Schwarz inequality on `EuclideanSpace ℝ (Fin n)` (`cauchySchwarz`). -/
theorem inner_le_norm_mul_norm (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ :=
  real_inner_le_norm x y

end EuclideanFoundations

section SmoothnessAndApprox

variable {n : ℕ}

/-- Global `L`-Lipschitz continuity of a gradient map `g : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)` with respect to the Euclidean norm (`GradLipschitz`). -/
def gradLipschitz (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `gradLipschitz`. -/
theorem gradLipschitz_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    gradLipschitz g L = ∀ x y : EuclideanSpace ℝ (Fin n), ‖g x - g y‖ ≤ L * ‖x - y‖ := rfl

/-- Characterization of `gradLipschitz`. -/
@[simp, grind =]
theorem gradLipschitz_iff (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    gradLipschitz g L ↔ ∀ x y : EuclideanSpace ℝ (Fin n), ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Bridge from coordinate-free `TauCeti.HasLipschitzGrad` to `gradLipschitz`. -/
theorem gradLipschitz_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : TauCeti.HasLipschitzGrad L f g) : gradLipschitz g L :=
  h.lipschitz

/-- Characterization of `TauCeti.HasLipschitzGrad` in terms of `gradLipschitz` and Fréchet
differentiability. -/
theorem hasLipschitzGrad_iff_gradLipschitz {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    TauCeti.HasLipschitzGrad L f g ↔
      0 ≤ L ∧ (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ gradLipschitz g L :=
  TauCeti.hasLipschitzGrad_iff

/-- First-order Armijo approximation property (`FirstOrderApprox`): along every descent direction
`d` at `x` and every `c₁ ∈ (0, 1)`, there exists `ε > 0` such that `f (x + α • d) ≤
f x + c₁ * α * ⟪g x, d⟫` for all `α ∈ (0, ε)`. -/
def firstOrderApprox (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (x d : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ), 0 < c₁ → c₁ < 1 →
    ⟪g x, d⟫ < 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (0 : ℝ) ε,
      f (x + α • d) ≤ f x + c₁ * α * ⟪g x, d⟫

/-- Definitional unfolding of `firstOrderApprox`. -/
theorem firstOrderApprox_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    firstOrderApprox f g =
      (∀ (x d : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ), 0 < c₁ → c₁ < 1 →
        ⟪g x, d⟫ < 0 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (0 : ℝ) ε,
          f (x + α • d) ≤ f x + c₁ * α * ⟪g x, d⟫) := rfl

/-- Characterization of `firstOrderApprox`. -/
@[simp, grind =]
theorem firstOrderApprox_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    firstOrderApprox f g ↔
      ∀ (x d : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ), 0 < c₁ → c₁ < 1 →
        ⟪g x, d⟫ < 0 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (0 : ℝ) ε,
          f (x + α • d) ≤ f x + c₁ * α * ⟪g x, d⟫ := Iff.rfl

/-- Every Fréchet-differentiable function `f` with gradient `g` satisfies `firstOrderApprox`. -/
theorem firstOrderApprox_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) :
    firstOrderApprox f g := by
  intro x d c₁ _ hc₁ hdesc
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hray : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g x, d⟫ 0 := by
    have hfx : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • d) := by
      simpa using hf x
    simpa only [Function.comp_def, innerSL_apply_apply] using hfx.comp_hasDerivAt 0 hpath
  have hsl : Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 ⟪g x, d⟫) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hray).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (fun _ ht ↦ ne_of_gt ht))
    simpa [slope_def_field, div_eq_inv_mul] using h0
  have hlt : ⟪g x, d⟫ < c₁ * ⟪g x, d⟫ := by nlinarith
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 0, (f (x + α • d) - f x) / α < c₁ * ⟪g x, d⟫ :=
    hsl.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hmem⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨ε, hε, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hdiv : (f (x + α • d) - f x) / α < c₁ * ⟪g x, d⟫ := hmem hα
  have hmul : f (x + α • d) - f x < c₁ * ⟪g x, d⟫ * α := (div_lt_iff₀ hα_pos).mp hdiv
  linarith

/-- Every `L`-smooth function (`TauCeti.HasLipschitzGrad L f g`) satisfies `firstOrderApprox`. -/
theorem firstOrderApprox_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : TauCeti.HasLipschitzGrad L f g) :
    firstOrderApprox f g :=
  firstOrderApprox_of_hasFDerivAt h.hasFDerivAt

end SmoothnessAndApprox

section DescentDirection

variable {n : ℕ}

/-- Descent direction predicate (`isDescentDirection`): `d` is a descent direction for `grad`
at `x` iff `⟪grad x, d⟫ < 0`. -/
def isDescentDirection
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ⟪grad x, d⟫ < 0

/-- Definitional unfolding of `isDescentDirection`. -/
theorem isDescentDirection_def
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    isDescentDirection grad x d = (⟪grad x, d⟫ < 0) := rfl

/-- Characterization of `isDescentDirection`. -/
@[simp, grind =]
theorem isDescentDirection_iff
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    isDescentDirection grad x d ↔ ⟪grad x, d⟫ < 0 := Iff.rfl

/-- Whenever `grad x ≠ 0`, the negative gradient `-grad x` is a descent direction at `x`. -/
theorem isDescentDirection_neg_grad
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : grad x ≠ 0) :
    isDescentDirection grad x (-grad x) := by
  rw [isDescentDirection_iff, inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)

/-- A descent direction at `x` admits a positive step size `α > 0` yielding strict objective
decrease `f (x + α • d) < f x` (`descentImpliesDecrease`). -/
theorem descentImpliesDecrease
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n))
    (hdesc : isDescentDirection grad x d)
    (hfo : firstOrderApprox f grad) :
    ∃ α > (0 : ℝ), f (x + α • d) < f x := by
  obtain ⟨ε, hε, happrox⟩ := hfo x d (1 / 2) (by norm_num) (by norm_num) hdesc
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hmem : ε / 2 ∈ Set.Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have hle := happrox (ε / 2) hmem
  have hneg : (1 / 2 : ℝ) * (ε / 2) * ⟪grad x, d⟫ < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hdesc
  linarith

end DescentDirection

end Papers.arxiv_2606_25412

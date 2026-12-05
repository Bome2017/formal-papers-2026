module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2605_15512.BasicSubroutines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2605_15512.ActiveSet
import TauCeti.Analysis.Convex.Combination

/-!
# Acceleration under the Closed-Loop Frank-Wolfe Subroutine

Formalization of Section 4.1 (`\label{sec:acc:FW}`, `unified.tex` lines 1029–1360) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`):

- Strongly convex domain assumption `IsStronglyConvexSet` (`\label{ass:sc-X}`), together with the
  concrete Euclidean ball witness `isStronglyConvexSet_closedBall` (`α = 1 / R` on
  `Metric.closedBall c R`).
- Nonzero gradient assumption `HasNonzeroGradOn` (`\label{ass:grad}`).
- First-order strong convexity tangent inequality `strongConvexOn_univ_tangent_le`
  (`\label{ass:sc-f}`) and constrained optimality gradient growth `strongConvexOn_grad_norm_ge`
  (`unified.tex:1199-1203`).
- One-step significant-descent recursions `cfw_intermediate_identity_grad` and
  `cfw_intermediate_identity_strongConvex` (`\label{lemma:intermediate-identity}`).
- Algorithm 1 initialization gap bound `cfw_init_gap_le` (`\label{eq:initial}`) and accelerated
  $\mathcal{O}(1 / t^2)$ sublinear and $\mathcal{O}(\rho^t)$ linear rates
  `cfw_accelerate_sublinear` and `cfw_accelerate_linear` (`\label{thm:accelerate}`).

## Main declarations

- `Papers.«arxiv-2605.15512».IsStronglyConvexSet`,
  `Papers.«arxiv-2605.15512».isStronglyConvexSet_closedBall`: `\label{ass:sc-X}` and Euclidean
  closed-ball instantiation.
- `Papers.«arxiv-2605.15512».HasNonzeroGradOn`: `\label{ass:grad}`.
- `Papers.«arxiv-2605.15512».strongConvexOn_univ_tangent_le`,
  `Papers.«arxiv-2605.15512».strongConvexOn_grad_norm_ge`: `\label{ass:sc-f}` and constrained
  gradient lower bound.
- `Papers.«arxiv-2605.15512».cfw_intermediate_identity_grad`,
  `Papers.«arxiv-2605.15512».cfw_intermediate_identity_strongConvex`:
  `\label{lemma:intermediate-identity}`.
- `Papers.«arxiv-2605.15512».cfw_init_gap_le`,
  `Papers.«arxiv-2605.15512».cfw_accelerate_sublinear`,
  `Papers.«arxiv-2605.15512».cfw_accelerate_linear`: `\label{thm:accelerate}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{ass:sc-X}`, `\label{ass:sc-f}`, `\label{ass:grad}`,
  `\label{thm:accelerate}`, `\label{thm:accelerate:sublinear}`, `\label{thm:accelerate:linear}`,
  `\label{lemma:intermediate-identity}`, `\label{eq:induction:sc}`, `\label{eq:initial}`,
  `\label{eq:induction:linear}`.

## Formalization notes

The `0 < L₀` and `L₀ ≤ L` initialization hypotheses follow `\label{lemma:index}` as in
`Papers/arxiv-2605.15512/Framework.lean`, ensuring `0 < L`.
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Set Topology
open scoped RealInnerProductSpace

section AssumptionsAndGeometry

/-- **Assumption (`\label{ass:sc-X}`, Strongly convex domain):** a subset `X ⊆ E` is `α`-strongly
convex (`0 < α`) if for all `ρ ∈ [0, 1]`, `x, y ∈ X`, and `z : E` with `‖z‖ ≤ 1`,
`ρ • x + (1 - ρ) • y + (ρ * (1 - ρ) * α * ‖x - y‖ ^ 2 / 2) • z ∈ X`. -/
def IsStronglyConvexSet {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (α : ℝ) (X : Set E) : Prop :=
  0 < α ∧ ∀ ⦃ρ : ℝ⦄, ρ ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
    ∀ ⦃z : E⦄, ‖z‖ ≤ 1 →
      ρ • x + (1 - ρ) • y + (ρ * (1 - ρ) * α * ‖x - y‖ ^ 2 / 2) • z ∈ X

@[simp]
theorem isStronglyConvexSet_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {α : ℝ} {X : Set E} :
    IsStronglyConvexSet α X ↔
      0 < α ∧ ∀ ⦃ρ : ℝ⦄, ρ ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
        ∀ ⦃z : E⦄, ‖z‖ ≤ 1 →
          ρ • x + (1 - ρ) • y + (ρ * (1 - ρ) * α * ‖x - y‖ ^ 2 / 2) • z ∈ X := by
  simp [IsStronglyConvexSet]

/-- Every `α`-strongly convex set is convex. -/
theorem IsStronglyConvexSet.convex {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {α : ℝ} {X : Set E} (hX : IsStronglyConvexSet α X) : Convex ℝ X := by
  rw [isStronglyConvexSet_iff] at hX
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  simpa [hb_eq] using hX.2 ⟨ha, by linarith⟩ hx hy (z := 0) (by simp)

/-- Concrete geometric instantiation of `\label{ass:sc-X}`: in any real inner product space `E`,
every closed ball `Metric.closedBall c R` of positive radius `0 < R` is `(1 / R)`-strongly
convex. -/
theorem isStronglyConvexSet_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {R : ℝ} (hR : 0 < R) :
    IsStronglyConvexSet (1 / R) (Metric.closedBall c R) := by
  rw [isStronglyConvexSet_iff]
  refine ⟨one_div_pos.mpr hR, fun ρ ⟨hρ0, hρ1⟩ x hx y hy z hz ↦ ?_⟩
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  rw [mem_closedBall_iff_norm] at hx hy ⊢
  set x' : E := x - c
  set y' : E := y - c
  set w : E := ρ • x' + (1 - ρ) • y'
  set u : ℝ := ρ * (1 - ρ) * ‖x' - y'‖ ^ 2
  have hu_nonneg : 0 ≤ u := by positivity
  have hshift :
      ρ • x + (1 - ρ) • y + (ρ * (1 - ρ) * (1 / R) * ‖x - y‖ ^ 2 / 2) • z - c =
        w + (u / (2 * R)) • z := by
    rw [show x - y = x' - y' by simp [x', y'],
      show ρ * (1 - ρ) * (1 / R) * ‖x' - y'‖ ^ 2 / 2 = u / (2 * R) by dsimp [u]; ring]
    dsimp [w, x', y']
    module
  rw [hshift]
  have hw_sq : ‖w‖ ^ 2 = ρ * ‖x'‖ ^ 2 + (1 - ρ) * ‖y'‖ ^ 2 - u := by
    have h1 := norm_add_sq_real (ρ • x') ((1 - ρ) • y')
    have h2 := norm_sub_sq_real x' y'
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0, Real.norm_of_nonneg h1ρ,
      real_inner_smul_left, real_inner_smul_right] at h1
    rw [h1]; dsimp [u]; rw [h2]; ring
  have hx_sq : ‖x'‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x']) hx
  have hy_sq : ‖y'‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg y']) hy
  have hw_le : ‖w‖ ^ 2 ≤ R ^ 2 - u := by
    nlinarith [mul_le_mul_of_nonneg_left hx_sq hρ0, mul_le_mul_of_nonneg_left hy_sq h1ρ]
  have hu_le : u ≤ R ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have hrad_nonneg : 0 ≤ R - u / (2 * R) := by
    have hdiv : u / (2 * R) ≤ R ^ 2 / (2 * R) :=
      div_le_div_of_nonneg_right hu_le (by positivity)
    have hhalf : R ^ 2 / (2 * R) = R / 2 := by field_simp [hR.ne']
    linarith
  have hw_rad_sq : ‖w‖ ^ 2 ≤ (R - u / (2 * R)) ^ 2 := by
    have hexp : (R - u / (2 * R)) ^ 2 = R ^ 2 - u + (u / (2 * R)) ^ 2 := by
      field_simp [hR.ne']; ring
    nlinarith [sq_nonneg (u / (2 * R))]
  have hw_norm : ‖w‖ ≤ R - u / (2 * R) := by
    by_contra! hgt; nlinarith [norm_nonneg w]
  have hz_term : ‖(u / (2 * R)) • z‖ ≤ u / (2 * R) := by
    have hc_nonneg : 0 ≤ u / (2 * R) := div_nonneg hu_nonneg (by positivity)
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
    exact mul_le_of_le_one_right hc_nonneg hz
  exact (norm_add_le w ((u / (2 * R)) • z)).trans (by linarith)

/-- **Assumption (`\label{ass:grad}`, Nonzero gradient):** there exists `g > 0` such that
`g ≤ ‖gradf x‖` for every `x ∈ X`. -/
def HasNonzeroGradOn {E : Type*} [NormedAddCommGroup E]
    (g : ℝ) (X : Set E) (gradf : E → E) : Prop :=
  0 < g ∧ ∀ x ∈ X, g ≤ ‖gradf x‖

@[simp]
theorem hasNonzeroGradOn_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℝ} {X : Set E} {gradf : E → E} :
    HasNonzeroGradOn g X gradf ↔ 0 < g ∧ ∀ x ∈ X, g ≤ ‖gradf x‖ := by
  simp [HasNonzeroGradOn]

end AssumptionsAndGeometry

section StrongConvexityFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `μ`-strongly convex function on `Set.univ` with `0 ≤ μ` is convex on `Set.univ`. -/
theorem strongConvexOn_univ_convexOn {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ f := by
  rw [← strongConvexOn_zero]
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab
  have hnonneg : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  simp only [zero_div, zero_mul, mul_zero, sub_zero]
  linarith

/-- **First-order strong convexity inequality (`\label{ass:sc-f}`):** if `f` is `μ`-strongly convex
on `Set.univ` with gradient `gradf`, then
`f x + ⟪gradf x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : E`. -/
theorem strongConvexOn_univ_tangent_le {μ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn Set.univ μ f)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) (x y : E) :
    f x + ⟪gradf x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
  hf.add_inner_add_half_le_of_hasFDerivAt (hgrad x) y

/-- First-order variational optimality on a convex feasible set `X`: if `xStar ∈ X` minimizes a
differentiable objective `f` over `X`, then `0 ≤ ⟪gradf xStar, y - xStar⟫` for all `y ∈ X`. -/
theorem firstOrder_optimality_convex {f : E → ℝ} {gradf : E → E} {X : Set E} {xStar : E}
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hX : Convex ℝ X) (hxStar : xStar ∈ X) (hopt : ∀ y ∈ X, f xStar ≤ f y)
    {y : E} (hy : y ∈ X) :
    0 ≤ ⟪gradf xStar, y - xStar⟫ := by
  let φ : ℝ → ℝ := fun τ ↦ f (xStar + τ • (y - xStar))
  have hpath : HasDerivAt (fun τ : ℝ ↦ xStar + τ • (y - xStar)) (y - xStar) 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (y - xStar)).const_add xStar
  have hd : HasDerivAt φ ⟪gradf xStar, y - xStar⟫ 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (gradf xStar)) (xStar + (0 : ℝ) • (y - xStar)) := by
      simpa using hgrad xStar
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (φ (0 + τ) - φ 0)) (𝓝[>] 0)
      (𝓝 ⟪gradf xStar, y - xStar⟫) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 ≤ τ⁻¹ • (φ (0 + τ) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have hmem : xStar + τ • (y - xStar) ∈ X := by
      rw [show xStar + τ • (y - xStar) = (1 - τ) • xStar + τ • y by module]
      exact hX hxStar hy (sub_nonneg.mpr hτ.2.le) hτ.1.le (sub_add_cancel 1 τ)
    exact smul_nonneg (inv_nonneg.mpr hτ.1.le) (sub_nonneg.mpr (by simpa [φ] using hopt _ hmem))
  exact ge_of_tendsto hlim hev

/-- Constrained quadratic growth around a minimizer `xStar ∈ X` (`unified.tex:1200`):
`(μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar` for every `y ∈ X`. -/
theorem strongConvexOn_quad_growth_on {μ : ℝ} {f : E → ℝ} {gradf : E → E} {X : Set E} {xStar : E}
    (hf : StrongConvexOn Set.univ μ f)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hX : Convex ℝ X) (hxStar : xStar ∈ X) (hopt : ∀ y ∈ X, f xStar ≤ f y)
    {y : E} (hy : y ∈ X) :
    (μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  linarith [firstOrder_optimality_convex hgrad hX hxStar hopt hy,
    strongConvexOn_univ_tangent_le hf hgrad xStar y]

/-- Constrained gradient growth under `μ`-strong convexity (`unified.tex:1199-1203`): if `xStar`
minimizes `f` over a convex set `X`, then `Real.sqrt ((μ / 2) * (f y - f xStar)) ≤ ‖gradf y‖` for
every `y ∈ X`. -/
theorem strongConvexOn_grad_norm_ge {μ : ℝ} {f : E → ℝ} {gradf : E → E} {X : Set E} {xStar : E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hX : Convex ℝ X) (hxStar : xStar ∈ X) (hopt : ∀ y ∈ X, f xStar ≤ f y)
    {y : E} (hy : y ∈ X) :
    Real.sqrt ((μ / 2) * (f y - f xStar)) ≤ ‖gradf y‖ := by
  have hquad := strongConvexOn_quad_growth_on hf hgrad hX hxStar hopt hy
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_univ_convexOn hf hμ.le
  have hsup := hconv.add_inner_le_of_hasFDerivAt (hgrad y) xStar
  have hgap_le : f y - f xStar ≤ ‖gradf y‖ * ‖y - xStar‖ := by
    rw [show xStar - y = -(y - xStar) by abel, inner_neg_right] at hsup
    exact (by linarith : f y - f xStar ≤ ⟪gradf y, y - xStar⟫).trans
      (real_inner_le_norm (gradf y) (y - xStar))
  have hgap_nonneg : 0 ≤ f y - f xStar := sub_nonneg.mpr (hopt y hy)
  refine (Real.sqrt_le_left (norm_nonneg (gradf y))).mpr ?_
  by_cases hgap0 : f y - f xStar = 0
  · rw [hgap0, mul_zero]; exact sq_nonneg _
  · have hgap_pos : 0 < f y - f xStar := lt_of_le_of_ne hgap_nonneg (Ne.symm hgap0)
    have hsq : (f y - f xStar) ^ 2 ≤ ‖gradf y‖ ^ 2 * ‖y - xStar‖ ^ 2 := by
      have hprod_nonneg : 0 ≤ ‖gradf y‖ * ‖y - xStar‖ := by positivity
      exact (sq_le_sq' (by linarith) hgap_le).trans_eq (mul_pow _ _ 2)
    have hmul1 : (μ / 2) * (f y - f xStar) ^ 2 ≤
        ‖gradf y‖ ^ 2 * ((μ / 2) * ‖y - xStar‖ ^ 2) := by
      calc (μ / 2) * (f y - f xStar) ^ 2
          ≤ (μ / 2) * (‖gradf y‖ ^ 2 * ‖y - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ‖gradf y‖ ^ 2 * ((μ / 2) * ‖y - xStar‖ ^ 2) := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hquad (sq_nonneg ‖gradf y‖)
    nlinarith

end StrongConvexityFirstOrder

section IntermediateIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong-convexity directional alignment (`unified.tex:1122-1155`): if `convexHull ℝ A` is
`α`-strongly convex, `x ∈ convexHull ℝ A`, and `v ∈ A` minimizes `⟪gradf x, ·⟫` over `A`, then
`(α / 8) * ‖x - v‖ ^ 2 * ‖gradf x‖ ≤ ⟪gradf x, x - v⟫`. -/
theorem cfw_strongConvexSet_dir_lower {α : ℝ} {A : Set E} {gradf : E → E} {x v : E}
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hx : x ∈ convexHull ℝ A) (hv : v ∈ A)
    (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    (α / 8) * ‖x - v‖ ^ 2 * ‖gradf x‖ ≤ ⟪gradf x, x - v⟫ := by
  classical
  rw [isStronglyConvexSet_iff] at hscX
  let z : E := if gradf x = 0 then 0 else -(‖gradf x‖⁻¹ • gradf x)
  have hz_norm : ‖z‖ ≤ 1 := by
    dsimp [z]; split_ifs with hg
    · simp
    · have hpos : 0 < ‖gradf x‖ := norm_pos_iff.mpr hg
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  have hz_inner : ⟪gradf x, z⟫ = -‖gradf x‖ := by
    dsimp [z]; split_ifs with hg
    · simp [hg]
    · have hpos : 0 < ‖gradf x‖ := norm_pos_iff.mpr hg
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hmid_mem :=
    hscX.2 (ρ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (subset_convexHull ℝ A hv) hx hz_norm
  have hineq : ⟪gradf x, v⟫ ≤
      ⟪gradf x, (1 / 2 : ℝ) • v + (1 - 1 / 2 : ℝ) • x +
        ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * α * ‖v - x‖ ^ 2 / 2) • z⟫ := by
    have hw_sub := lmo_inner_sub_nonneg (gradf := fun _ ↦ gradf x) hmid_mem hmin
    rw [inner_sub_right] at hw_sub
    linarith
  have hcoef : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * α * ‖v - x‖ ^ 2 / 2 =
      (α / 8) * ‖x - v‖ ^ 2 := by rw [norm_sub_rev v x]; ring
  rw [hcoef, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hz_inner] at hineq
  have hhalf : (α / 8) * ‖x - v‖ ^ 2 * ‖gradf x‖ ≤ (1 / 2) * ⟪gradf x, x - v⟫ := by
    rw [inner_sub_right]; linarith
  have hα : 0 < α := hscX.1
  have hnonneg : 0 ≤ (α / 8) * ‖x - v‖ ^ 2 * ‖gradf x‖ := by positivity
  linarith

/-- Because `goodIterSet = Set.univ` for `cfwSubroutine` (`unified.tex:1095`), the `t`-th element
`h_t` of `goodIterSet ∩ sigDescentSet` coincides with the `t`-th element of `sigDescentSet`. -/
theorem cfw_goodSigIndex_eq_sigIndex (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) (t : ℕ) :
    Nat.nth (· ∈ goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ ∩
      sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) t =
      Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) t := by
  rw [cfw_goodIterSet_eq_univ, Set.univ_inter]

private lemma cfw_iter_mem_convexHull (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (lmo : ℕ → E → E) {x₀ : E} {L₀ : ℝ} {A : Set E}
    (hx₀ : x₀ ∈ convexHull ℝ A) (hL₀ : 0 ≤ L₀)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x)) (t : ℕ) :
    acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t ∈ convexHull ℝ A := by
  induction t with
  | zero => simpa [acFwX_zero] using hx₀
  | succ k ih =>
    rw [acFwX_succ]
    split_ifs
    · rw [acFwXBar_def, cfwSubroutine_dir, acFwV_def]
      set x_k := acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k
      have hdir : 0 ≤ ⟪gradf x_k, acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k⟫ := by
        rw [cfwSubroutine_dir, acFwV_def]; exact lmo_inner_sub_nonneg ih (hlmo k x_k).2
      have hγ0 : 0 ≤ acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k := by
        rw [acFwGamma_def]
        exact cappedStep_nonneg (div_nonneg hdir
          (mul_nonneg (acFwL_nonneg f gradf rSeq (cfwSubroutine E) lmo x₀ hL₀ k) (sq_nonneg _)))
          (by simp)
      have hγ1 : acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k ≤ 1 := by
        have htop : (acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k : WithTop ℝ) ≤
            acFwGammaMax f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k := by
          rw [acFwGamma_def]; exact cappedStep_le_right _ _
        rw [cfwSubroutine_gammaMax] at htop; exact_mod_cast htop
      set γ_k := acFwGamma f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k
      rw [show x_k - γ_k • (x_k - lmo k x_k) = (1 - γ_k) • x_k + γ_k • lmo k x_k by module]
      exact (convex_convexHull ℝ A) ih (subset_convexHull ℝ A (hlmo k x_k).1)
        (sub_nonneg.mpr hγ1) hγ0 (sub_add_cancel 1 _)
    · exact ih

/-- **Lemma 10, part 1 (`\label{lemma:intermediate-identity}`, `unified.tex:1098-1108`):**
under `cfwSubroutine`, smooth convex `f`, admissible damping `rSeq`, `η ∈ (1, 2)`, and
`α`-strong convexity of `convexHull ℝ A`, the significant-descent subsequence
`h_t = Nat.nth (· ∈ sigDescentSet ...) t` satisfies
`f(x_{h_{t+1}}) - f(x^\star) ≤ max (η / 2) (1 - (1 - η / 2) * (α * ‖gradf(x_{h_t})‖ / (8 * L))) *`
`(f(x_{h_t}) - f(x^\star))`. -/
theorem cfw_intermediate_identity_grad {L α : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (lmo : ℕ → E → E) {x₀ xStar : E} {L₀ η : ℝ} {A : Set E}
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    let h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h (t + 1))) - f xStar ≤
      max (η / 2)
        (1 - (1 - η / 2) *
          (α * ‖gradf (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t))‖ / (8 * L))) *
        (f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)) - f xStar) := by
  classical
  obtain ⟨hr_bounds, r, hr_mem, hr_prod⟩ := isAdmissibleDamping_iff.mp hdamp
  have hα_pos : 0 < α := (isStronglyConvexSet_iff.mp hscX).1
  have hinf : (sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η).Infinite :=
    sigDescentSet_infinite hsmooth ⟨hr_bounds, hr_mem, hr_prod⟩ (cfwSubroutine E) lmo x₀
      hη1 hL₀_pos hL₀_le
  intro h
  have hh_mem : h t ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η :=
    Nat.nth_mem_of_infinite hinf t
  have hh_lt : h t < h (t + 1) := Nat.nth_strictMono hinf (Nat.lt_succ_self t)
  have hmono_next :
      f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h (t + 1))) ≤
        f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t + 1)) :=
    acFw_apply_antitone f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (Nat.succ_le_of_lt hh_lt)
  set x_ht := acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)
  set v_ht := lmo (h t) x_ht
  set d_ht := acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)
  set L_ht := acFwL f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)
  have hx_mem : x_ht ∈ convexHull ℝ A :=
    cfw_iter_mem_convexHull f gradf rSeq lmo hx₀ hL₀_pos.le hlmo (h t)
  have hgap_nonneg : 0 ≤ f x_ht - f xStar := sub_nonneg.mpr (hopt x_ht hx_mem)
  have hd_eq : d_ht = x_ht - v_ht := by
    dsimp [d_ht, x_ht, v_ht]; rw [cfwSubroutine_dir, acFwV_def]
  have hfw : f x_ht - f xStar ≤ ⟪gradf x_ht, d_ht⟫ := by
    rw [hd_eq]; exact frankWolfeGap_convex_ge hf hsmooth.hasFDerivAt hxStar (hlmo (h t) x_ht).2
  by_cases hd0 : d_ht = 0
  · have hgap0 : f x_ht - f xStar = 0 := by
      linarith [show f x_ht - f xStar ≤ 0 by simpa [hd0] using hfw]
    have hnext_le := hmono_next.trans
      (acFw_apply_succ_le f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t))
    rw [hgap0, mul_zero]; linarith
  · have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
    have hLht_pos : 0 < L_ht :=
      acFwL_pos f gradf rSeq (cfwSubroutine E) lmo x₀ hL₀_pos (fun k ↦ (hr_bounds k).1) (h t)
    have hLht_le : L_ht ≤ L :=
      acFwL_le_L hsmooth (fun k ↦ (hr_bounds k).2) (cfwSubroutine E) lmo hL₀_pos.le hL₀_le (h t)
    have hdir_lb : (α / 8) * ‖d_ht‖ ^ 2 * ‖gradf x_ht‖ ≤ ⟪gradf x_ht, d_ht⟫ := by
      rw [hd_eq]; exact cfw_strongConvexSet_dir_lower hscX hx_mem (hlmo (h t) x_ht).1
        (hlmo (h t) x_ht).2
    have hnorm_pos : 0 < ‖d_ht‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    have hratio_lb :
        α * ‖gradf x_ht‖ / (8 * L) ≤ ⟪gradf x_ht, d_ht⟫ / (L_ht * ‖d_ht‖ ^ 2) := by
      have h1 : α * ‖gradf x_ht‖ / (8 * L) ≤ α * ‖gradf x_ht‖ / (8 * L_ht) :=
        div_le_div_of_nonneg_left (mul_nonneg hα_pos.le (norm_nonneg _))
          (by positivity) (by linarith)
      have h2 : α * ‖gradf x_ht‖ / (8 * L_ht) ≤ ⟪gradf x_ht, d_ht⟫ / (L_ht * ‖d_ht‖ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos hLht_pos hnorm_pos)]; nlinarith
      exact h1.trans h2
    have hmin_le := min_le_min_left 1 hratio_lb
    have hG_mem : h t ∈ goodIterSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ := by
      rw [cfw_goodIterSet_eq_univ]; exact Set.mem_univ _
    have hdesc := acFw_descent_good_sig f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η
      hη2 hLht_pos (by simp) (hgap_nonneg.trans hfw) hG_mem hh_mem
    have hmin_nonneg : 0 ≤ min 1 (α * ‖gradf x_ht‖ / (8 * L)) :=
      le_min zero_le_one (div_nonneg (mul_nonneg hα_pos.le (norm_nonneg _)) (by positivity))
    have hprod_le := mul_le_mul hmin_le hfw hgap_nonneg (hmin_nonneg.trans hmin_le)
    have hstep_gap :
        f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h (t + 1))) - f xStar ≤
          (1 - (1 - η / 2) * min 1 (α * ‖gradf x_ht‖ / (8 * L))) * (f x_ht - f xStar) := by
      nlinarith [mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 1 - η / 2 by linarith)]
    have hmax_eq :
        1 - (1 - η / 2) * min 1 (α * ‖gradf x_ht‖ / (8 * L)) =
          max (η / 2) (1 - (1 - η / 2) * (α * ‖gradf x_ht‖ / (8 * L))) := by
      rcases le_total 1 (α * ‖gradf x_ht‖ / (8 * L)) with hge1 | hle1
      · rw [min_eq_left hge1, max_eq_left] <;> nlinarith
      · rw [min_eq_right hle1, max_eq_right]; nlinarith
    rwa [hmax_eq] at hstep_gap

/-- **Lemma 10, part 2 (`\label{lemma:intermediate-identity}`, `unified.tex:1109-1118`):**
if additionally `f` is `μ`-strongly convex (`0 < μ`), then
`f(x_{h_{t+1}}) - f(x^\star) ≤ max (η / 2) (1 - (1 - η / 2) * (α * √(μ * Δ_t) / (8 * √2 * L)))`
`* Δ_t`, where `Δ_t = f(x_{h_t}) - f(x^\star)`. -/
theorem cfw_intermediate_identity_strongConvex {L α μ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (lmo : ℕ → E → E) {x₀ xStar : E} {L₀ η : ℝ} {A : Set E}
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    let h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h (t + 1))) - f xStar ≤
      max (η / 2)
        (1 - (1 - η / 2) *
          (α * Real.sqrt
            (μ * (f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)) - f xStar)) /
            (8 * Real.sqrt 2 * L))) *
        (f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)) - f xStar) := by
  have hα_pos : 0 < α := (isStronglyConvexSet_iff.mp hscX).1
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_univ_convexOn hf hμ.le
  have h1 := cfw_intermediate_identity_grad hsmooth hconv hdamp lmo hlmo hx₀ hxStar hopt hscX
    hη1 hη2 hL₀_pos hL₀_le t
  set h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
  set x_ht := acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)
  have hx_mem : x_ht ∈ convexHull ℝ A :=
    cfw_iter_mem_convexHull f gradf rSeq lmo hx₀ hL₀_pos.le hlmo (h t)
  have hgap_nonneg : 0 ≤ f x_ht - f xStar := sub_nonneg.mpr (hopt x_ht hx_mem)
  have hgrad_lb := strongConvexOn_grad_norm_ge hf hμ hsmooth.hasFDerivAt
    (convex_convexHull ℝ A) hxStar hopt hx_mem
  have hsqrt_eq :
      Real.sqrt ((μ / 2) * (f x_ht - f xStar)) =
        Real.sqrt (μ * (f x_ht - f xStar)) / Real.sqrt 2 := by
    rw [show (μ / 2) * (f x_ht - f xStar) = μ * (f x_ht - f xStar) / 2 by ring,
      Real.sqrt_div (mul_nonneg hμ.le hgap_nonneg)]
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
  have hfrac_le :
      α * Real.sqrt (μ * (f x_ht - f xStar)) / (8 * Real.sqrt 2 * L) ≤
        α * ‖gradf x_ht‖ / (8 * L) := by
    have hrew : α * Real.sqrt (μ * (f x_ht - f xStar)) / (8 * Real.sqrt 2 * L) =
        α * (Real.sqrt (μ * (f x_ht - f xStar)) / Real.sqrt 2) / (8 * L) := by ring
    rw [hrew, ← hsqrt_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_lb hα_pos.le) (by positivity)
  have hmax_le :
      max (η / 2) (1 - (1 - η / 2) * (α * ‖gradf x_ht‖ / (8 * L))) ≤
        max (η / 2) (1 - (1 - η / 2) *
          (α * Real.sqrt (μ * (f x_ht - f xStar)) / (8 * Real.sqrt 2 * L))) :=
    max_le_max_left (η / 2) (by nlinarith)
  exact h1.trans (mul_le_mul_of_nonneg_right hmax_le hgap_nonneg)

end IntermediateIdentity

section AccelerationRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Initialization gap bound (`\label{eq:initial}`, `unified.tex:1225-1244`):**
for Algorithm 1 initialized at `xNeg1 ∈ A` and `x₀ ∈ argmin_{v ∈ A} ⟪gradf xNeg1, v⟫`,
`f x₀ - f xStar ≤ L * D_A ^ 2 / 2`. -/
theorem cfw_init_gap_le {L D_A : ℝ} {f : E → ℝ} {gradf : E → E} {A : Set E}
    {xNeg1 x₀ xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hxNeg1 : xNeg1 ∈ A) (hx₀ : x₀ ∈ A)
    (hx₀_min : IsMinOn (fun v ↦ ⟪gradf xNeg1, v⟫) A x₀)
    (hxStar : xStar ∈ convexHull ℝ A) :
    f x₀ - f xStar ≤ L * D_A ^ 2 / 2 := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq xNeg1 x₀
  have hfw := frankWolfeGap_convex_ge hf hsmooth.hasFDerivAt hxStar hx₀_min
  rw [show x₀ - xNeg1 = -(xNeg1 - x₀) by abel, inner_neg_right, norm_neg] at hdesc
  have h1 : f x₀ - f xStar ≤ (L / 2) * ‖xNeg1 - x₀‖ ^ 2 := by linarith
  have hnorm_le : ‖xNeg1 - x₀‖ ≤ D_A := hAdiam xNeg1 hxNeg1 x₀ hx₀
  have hsq_le : ‖xNeg1 - x₀‖ ^ 2 ≤ D_A ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (xNeg1 - x₀)]) hnorm_le
  have hL_nonneg : 0 ≤ L := hsmooth.nonneg
  calc f x₀ - f xStar ≤ (L / 2) * ‖xNeg1 - x₀‖ ^ 2 := h1
    _ ≤ (L / 2) * D_A ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = L * D_A ^ 2 / 2 := by ring

/-- Scalar inductive recursion (`\label{eq:induction:sc}`, `unified.tex:1209-1310`) driving
Theorem 3(i). -/
private lemma sublinear_scalar_recursion {Δ : ℕ → ℝ} {η K B₀ : ℝ}
    (hη1 : 1 < η) (hη2 : η < 2) (hK : 0 < K)
    (hΔ0 : Δ 0 ≤ B₀) (hmono : ∀ k, Δ (k + 1) ≤ Δ k)
    (hrec : ∀ k, Δ (k + 1) ≤ max (η / 2) (1 - (1 - η / 2) * K * Real.sqrt (Δ k)) * Δ k)
    (t : ℕ) :
    Δ t ≤
      (max B₀ (18 * (1 / (1 + Real.sqrt (η / 2))) ^ 2 * K ^ (-2 : ℤ)) *
        (1 / (1 - Real.sqrt (η / 2))) ^ 2) /
        ((t : ℝ) + 1 / (1 - Real.sqrt (η / 2))) ^ 2 := by
  set s : ℝ := Real.sqrt (η / 2)
  have hs_sq : s ^ 2 = η / 2 := Real.sq_sqrt (by linarith)
  have hs_gt : (2 / 3 : ℝ) < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hs_lt : s < 1 := by
    simpa [s] using Real.sqrt_lt_sqrt (by linarith) (show η / 2 < 1 by linarith)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have h1ps_pos : 0 < 1 + s := by linarith
  set δ : ℝ := 1 / (1 - s) - 3
  have hδ_pos : 0 < δ := sub_pos.mpr ((lt_div_iff₀ h1s_pos).mpr (by linarith))
  set M : ℝ := (1 - η / 2) * K
  have hM_pos : 0 < M := mul_pos (by linarith) hK
  set C : ℝ := max B₀ (18 * (1 / (1 + s)) ^ 2 * K ^ (-2 : ℤ)) * (1 / (1 - s)) ^ 2
  have hC_eq : C = max ((1 / (1 - s)) ^ 2 * B₀) (18 / M ^ 2) := by
    have h1ms2 : 1 - η / 2 = (1 - s) * (1 + s) := by nlinarith only [hs_sq]
    have h2 : 18 * (1 / (1 + s)) ^ 2 * K ^ (-2 : ℤ) * (1 / (1 - s)) ^ 2 = 18 / M ^ 2 := by
      have hzpow : K ^ (-2 : ℤ) = (K ^ 2)⁻¹ := zpow_neg K 2 ▸ rfl
      rw [hzpow]; dsimp [M]; rw [h1ms2]
      field_simp [h1s_pos.ne', h1ps_pos.ne', hK.ne']
    dsimp [C]
    rw [max_mul_of_nonneg _ _ (sq_nonneg _), mul_comm B₀ _, h2]
  have hC_pos : 0 < C := by
    rw [hC_eq]; exact lt_of_lt_of_le (by positivity : 0 < 18 / M ^ 2) (le_max_right _ _)
  have hMC_ge_three : 3 ≤ M * Real.sqrt (C / 2) := by
    have hC2_ge : (3 / M) ^ 2 ≤ C / 2 := by
      have h18 : 18 / M ^ 2 ≤ C := by rw [hC_eq]; exact le_max_right _ _
      linarith [show (3 / M) ^ 2 = (18 / M ^ 2) / 2 by ring]
    have hsqrt_ge : 3 / M ≤ Real.sqrt (C / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 / M)]; exact Real.sqrt_le_sqrt hC2_ge
    simpa [mul_div_cancel₀ 3 hM_pos.ne'] using mul_le_mul_of_nonneg_left hsqrt_ge hM_pos.le
  suffices hind : ∀ n : ℕ, Δ n ≤ C / ((n : ℝ) + δ + 3) ^ 2 by
    have hden : (t : ℝ) + δ + 3 = (t : ℝ) + 1 / (1 - s) := by dsimp [δ]; ring
    simpa [C, s, hden] using hind t
  intro n
  induction n with
  | zero =>
    have hden0 : ((0 : ℕ) : ℝ) + δ + 3 = 1 / (1 - s) := by dsimp [δ]; ring
    rw [hden0, hC_eq, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hΔ0 (sq_nonneg _)).trans
      ((mul_comm _ _).le.trans (le_max_left _ _))
  | succ k ih =>
    set u : ℝ := (k : ℝ) + δ
    have hu_pos : 0 < u := by positivity
    have hden_succ : ((k + 1 : ℕ) : ℝ) + δ + 3 = u + 4 := by dsimp [u]; push_cast; ring
    change Δ k ≤ C / (u + 3) ^ 2 at ih
    rw [hden_succ]
    have hu3_pos : 0 < u + 3 := by linarith
    have hu4_pos : 0 < u + 4 := by linarith
    by_cases hsmall : Δ k ≤ C / (2 * (u + 3) ^ 2)
    · refine (hmono k).trans (hsmall.trans ?_)
      refine div_le_div_of_nonneg_left hC_pos.le (by positivity) ?_
      nlinarith only [hu_pos]
    · push Not at hsmall
      have hrec_k : Δ (k + 1) ≤ max (η / 2) (1 - M * Real.sqrt (Δ k)) * Δ k := hrec k
      rcases le_or_gt (1 - M * Real.sqrt (Δ k)) (η / 2) with hbranch1 | hbranch2
      · rw [max_eq_left hbranch1] at hrec_k
        refine (hrec_k.trans (mul_le_mul_of_nonneg_left ih (by linarith))).trans ?_
        have hbase_eq : (1 - s) * (δ + 3) = 1 := by dsimp [δ]; field_simp [h1s_pos.ne']; ring
        have hu4_ge : δ + 3 ≤ u + 4 := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1ms_u4 : 1 ≤ (1 - s) * (u + 4) := by
          linarith [mul_le_mul_of_nonneg_left hu4_ge h1s_pos.le]
        have hs_u4_le : s * (u + 4) ≤ u + 3 := by linarith
        have hsq_eta : (η / 2) * (u + 4) ^ 2 ≤ (u + 3) ^ 2 := by
          have hs0 : 0 ≤ s * (u + 4) := mul_nonneg (Real.sqrt_nonneg _) hu4_pos.le
          have hsq := sq_le_sq' (by linarith) hs_u4_le
          rwa [mul_pow, hs_sq] at hsq
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (η / 2) * C * (u + 4) ^ 2 = C * ((η / 2) * (u + 4) ^ 2) := by ring
          _ ≤ C * (u + 3) ^ 2 := mul_le_mul_of_nonneg_left hsq_eta hC_pos.le
      · rw [max_eq_right hbranch2.le] at hrec_k
        have h1M_pos : 0 < 1 - M * Real.sqrt (Δ k) := lt_trans (by positivity) hbranch2
        have hsqrt_lb : Real.sqrt (C / 2) / (u + 3) ≤ Real.sqrt (Δ k) := by
          have heq : Real.sqrt (C / 2) / (u + 3) = Real.sqrt (C / (2 * (u + 3) ^ 2)) := by
            rw [← div_div, Real.sqrt_div (div_nonneg hC_pos.le zero_le_two) ((u + 3) ^ 2),
              Real.sqrt_sq hu3_pos.le]
          rw [heq]; exact (Real.sqrt_lt_sqrt (by positivity) hsmall).le
        have hfac_le : 1 - M * Real.sqrt (Δ k) ≤ u / (u + 3) := by
          have h1 : 3 / (u + 3) ≤ M * (Real.sqrt (C / 2) / (u + 3)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMC_ge_three hu3_pos.le
          have h2 := mul_le_mul_of_nonneg_left hsqrt_lb hM_pos.le
          have h3 : 1 - 3 / (u + 3) = u / (u + 3) := by field_simp [hu3_pos.ne']; ring
          linarith
        have hstep1 := hrec_k.trans (mul_le_mul_of_nonneg_left ih h1M_pos.le)
        have hstep2 := mul_le_mul_of_nonneg_right hfac_le (show 0 ≤ C / (u + 3) ^ 2 by positivity)
        refine hstep1.trans (hstep2.trans ?_)
        rw [div_mul_div_comm, show (u + 3) * (u + 3) ^ 2 = (u + 3) ^ 3 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcubic : u * (u + 4) ^ 2 ≤ (u + 3) ^ 3 := by nlinarith only [hu_pos]
        calc u * C * (u + 4) ^ 2 = C * (u * (u + 4) ^ 2) := by ring
          _ ≤ C * (u + 3) ^ 3 := mul_le_mul_of_nonneg_left hcubic hC_pos.le

/-- **Theorem 3(i) (`\label{thm:accelerate:sublinear}`, `unified.tex:1063-1079`):**
under `cfwSubroutine`, `ass:X-compact`, `ass:smooth-functions`, `ass:sc-X`, `ass:sc-f`, and
`cond:r_t`, the subsequence `x_{h_t}` achieves the accelerated $\mathcal{O}(1 / t^2)$ sublinear
convergence bound. -/
theorem cfw_accelerate_sublinear {L D_A α μ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (lmo : ℕ → E → E) {xNeg1 x₀ xStar : E} {L₀ η : ℝ} {A : Set E}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hxNeg1 : xNeg1 ∈ A) (hx₀ : x₀ ∈ A)
    (hx₀_min : IsMinOn (fun v ↦ ⟪gradf xNeg1, v⟫) A x₀)
    (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    let h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)) - f xStar ≤
      (max (L * D_A ^ 2 / 2)
        (18 * (1 / (1 + Real.sqrt (η / 2))) ^ 2 *
          ((α * Real.sqrt μ) / (8 * Real.sqrt 2 * L)) ^ (-2 : ℤ)) *
        (1 / (1 - Real.sqrt (η / 2))) ^ 2) /
        ((t : ℝ) + 1 / (1 - Real.sqrt (η / 2))) ^ 2 := by
  classical
  intro h
  obtain ⟨hr_bounds, r, hr_mem, hr_prod⟩ := isAdmissibleDamping_iff.mp hdamp
  have hinf : (sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η).Infinite :=
    sigDescentSet_infinite hsmooth ⟨hr_bounds, hr_mem, hr_prod⟩ (cfwSubroutine E) lmo x₀
      hη1 hL₀_pos hL₀_le
  let Δ : ℕ → ℝ := fun k ↦ f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h k)) - f xStar
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
  have hα_pos : 0 < α := (isStronglyConvexSet_iff.mp hscX).1
  have hK_pos : 0 < (α * Real.sqrt μ) / (8 * Real.sqrt 2 * L) := by positivity
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_univ_convexOn hf hμ.le
  have hx₀_hull : x₀ ∈ convexHull ℝ A := subset_convexHull ℝ A hx₀
  have hΔ0 : Δ 0 ≤ L * D_A ^ 2 / 2 := by
    have h0_le : f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h 0)) ≤ f x₀ := by
      simpa [acFwX_zero] using
        acFw_apply_antitone f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (Nat.zero_le (h 0))
    linarith [cfw_init_gap_le hsmooth hconv hAdiam hxNeg1 hx₀ hx₀_min hxStar]
  have hmono : ∀ k, Δ (k + 1) ≤ Δ k := fun k ↦ by
    have hh_lt : h k < h (k + 1) := Nat.nth_strictMono hinf (Nat.lt_succ_self k)
    linarith [acFw_apply_antitone f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ hh_lt.le]
  have hrec : ∀ k, Δ (k + 1) ≤
      max (η / 2)
        (1 - (1 - η / 2) * ((α * Real.sqrt μ) / (8 * Real.sqrt 2 * L)) * Real.sqrt (Δ k)) *
        Δ k := fun k ↦ by
    have hid : Δ (k + 1) ≤
        max (η / 2) (1 - (1 - η / 2) * (α * Real.sqrt (μ * Δ k) / (8 * Real.sqrt 2 * L))) * Δ k :=
      cfw_intermediate_identity_strongConvex hsmooth hf hμ hdamp lmo hlmo
        hx₀_hull hxStar hopt hscX hη1 hη2 hL₀_pos hL₀_le k
    have hrew : (1 - η / 2) * (α * Real.sqrt (μ * Δ k) / (8 * Real.sqrt 2 * L)) =
        (1 - η / 2) * ((α * Real.sqrt μ) / (8 * Real.sqrt 2 * L)) * Real.sqrt (Δ k) := by
      rw [Real.sqrt_mul hμ.le]; ring
    rwa [hrew] at hid
  exact sublinear_scalar_recursion hη1 hη2 hK_pos hΔ0 hmono hrec t

/-- The geometric contraction factor in `\label{thm:accelerate:linear}` lies strictly in `(0, 1)`
whenever `η ∈ (1, 2)`, `0 < α`, `0 < g`, and `0 < L` (`unified.tex:1057, 1331`). -/
theorem cfw_linear_rate_mem_Ioo {η α g L : ℝ}
    (hη1 : 1 < η) (hη2 : η < 2) (hα : 0 < α) (hg : 0 < g) (hL : 0 < L) :
    max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L))) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) ?_⟩
  linarith [mul_pos (show 0 < 1 - η / 2 by linarith)
    (div_pos (mul_pos hα hg) (by positivity : 0 < 8 * L))]

/-- **Theorem 3(ii) (`\label{thm:accelerate:linear}`, `unified.tex:1080-1091`):**
under `cfwSubroutine`, `ass:X-compact`, `ass:convex-functions`, `ass:smooth-functions`, `ass:sc-X`,
`ass:grad`, and `cond:r_t`, the subsequence `x_{h_t}` converges linearly with rate
`ρ = max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L))) ∈ (0, 1)`. -/
theorem cfw_accelerate_linear {L D_A α g : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (lmo : ℕ → E → E) {xNeg1 x₀ xStar : E} {L₀ η : ℝ} {A : Set E}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hxNeg1 : xNeg1 ∈ A) (hx₀ : x₀ ∈ A)
    (hx₀_min : IsMinOn (fun v ↦ ⟪gradf xNeg1, v⟫) A x₀)
    (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hgrad_nz : HasNonzeroGradOn g (convexHull ℝ A) gradf)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    let h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h t)) - f xStar ≤
      (L * D_A ^ 2 / 2) *
        (max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L)))) ^ t := by
  classical
  have hα_pos : 0 < α := (isStronglyConvexSet_iff.mp hscX).1
  have hg_all : ∀ x ∈ convexHull ℝ A, g ≤ ‖gradf x‖ := (hasNonzeroGradOn_iff.mp hgrad_nz).2
  set h := fun k ↦ Nat.nth (· ∈ sigDescentSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η) k
  set ρ : ℝ := max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L)))
  have hρ_nonneg : 0 ≤ ρ := le_trans (by linarith) (le_max_left _ _)
  have hx₀_hull : x₀ ∈ convexHull ℝ A := subset_convexHull ℝ A hx₀
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
  induction t with
  | zero =>
    have h0_le : f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h 0)) ≤ f x₀ := by
      simpa [acFwX_zero] using
        acFw_apply_antitone f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (Nat.zero_le (h 0))
    simp only [pow_zero, mul_one]
    linarith [cfw_init_gap_le hsmooth hf hAdiam hxNeg1 hx₀ hx₀_min hxStar]
  | succ k ih =>
    have hrec := cfw_intermediate_identity_grad hsmooth hf hdamp lmo hlmo hx₀_hull hxStar hopt
      hscX hη1 hη2 hL₀_pos hL₀_le k
    set x_hk := acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h k)
    have hx_mem : x_hk ∈ convexHull ℝ A :=
      cfw_iter_mem_convexHull f gradf rSeq lmo hx₀_hull hL₀_pos.le hlmo (h k)
    have hgap_nonneg : 0 ≤ f x_hk - f xStar := sub_nonneg.mpr (hopt x_hk hx_mem)
    have hfrac_ge : α * g / (8 * L) ≤ α * ‖gradf x_hk‖ / (8 * L) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg_all x_hk hx_mem) hα_pos.le) (by positivity)
    have hmax_le :
        max (η / 2) (1 - (1 - η / 2) * (α * ‖gradf x_hk‖ / (8 * L))) ≤ ρ :=
      max_le_max_left (η / 2) (by nlinarith)
    calc f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ (h (k + 1))) - f xStar
        ≤ ρ * (f x_hk - f xStar) :=
          hrec.trans (mul_le_mul_of_nonneg_right hmax_le hgap_nonneg)
      _ ≤ ρ * ((L * D_A ^ 2 / 2) * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = (L * D_A ^ 2 / 2) * ρ ^ (k + 1) := by ring

end AccelerationRates

end Papers.arxiv_2605_15512

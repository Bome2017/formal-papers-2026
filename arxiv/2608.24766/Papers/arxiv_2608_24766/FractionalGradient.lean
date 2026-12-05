module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw, Md Abu Talhamainuddin Ansary,
   Soundararajan Ganesan, Minvydas Ragulskis, "A Novel Fractional-Order Accelerated Gradient
   Descent Method for Nonlinear Optimization with Application to Posture Recognition",
   arXiv:2608.24766, https://arxiv.org/abs/2608.24766. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Caputo Fractional Gradients and Second-Order Taylor Bounds

Formalizes the fractional-calculus preliminaries from Section 2 of
`arXiv:2608.24766` on real Euclidean and inner product spaces under standard Lean axioms:

- Coordinate-wise multivariate Caputo fractional gradient `caputoGrad` on `EuclideanSpace ℝ (Fin n)`
  built on `MeasureTheory.caputoDeriv`, including vanishing on constants, vanishing at the
  anchor point, and vanishing in the lower-left orthant.
- The fractional Taylor scaling coefficient `caputoTaylorCoeff α β₁` and its Gamma-recurrence
  simplification `(2 - α)⁻¹ + β₁`.
- The modified Caputo fractional gradient operator `modifiedCaputoGrad` (`\eqref{cfdk}`), with
  strictly positive diagonal denominators and exact agreement with the classical gradient at the
  basepoint.
- Second-order Taylor-type expansions (`\eqref{Taylor1}`, `\eqref{Taylor2}`) and two-sided
  quadratic bounds derived both from Hessian eigenvalue bounds and directly from second
  directional derivatives along line segments.

## Main declarations

- `Papers.arxiv_2608_24766.caputoTaylorCoeff`: Taylor scaling factor
  $\Gamma(2 - \alpha)\Gamma(2) / \Gamma(3 - \alpha) + \beta_1$.
- `Papers.arxiv_2608_24766.coordSlice`, `Papers.arxiv_2608_24766.caputoGrad`: multivariate
  Caputo fractional gradient on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2608_24766.modifiedCaputoGrad`: modified Caputo fractional gradient
  (`\eqref{cfdk}`).
- `Papers.arxiv_2608_24766.HasCaputoTaylorExpansionOn`,
  `Papers.arxiv_2608_24766.HasTwoSidedQuadBoundOn`: second-order Taylor-type expansion and
  two-sided quadratic Taylor bounds.

## Source correspondence

- `main.tex` (`\label{sec1}`, lines 108–163):
  - Scalar and multivariate Caputo fractional gradient (`main.tex:108-123`): `coordSlice`,
    `caputoGrad`, `caputoGrad_const`, `caputoGrad_self`, `caputoGrad_of_le`.
  - Modified Caputo Taylor formulation (`\label{thm1}`,
    `main.tex:130-156`): `caputoTaylorCoeff`, `caputoTaylorCoeff_eq_inv_two_sub_add`,
    `modifiedCaputoGrad`, `modifiedCaputoGrad_at_basepoint`, `HasCaputoTaylorExpansionOn`,
    `hasTwoSidedQuadBoundOn_of_taylor`, `hasTwoSidedQuadBoundOn_of_deriv2`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_24766

/-! ### Fractional Taylor Coefficient -/

/-- Taylor scaling coefficient
$C_{\alpha,\beta_1} = \frac{\Gamma(2-\alpha)\Gamma(2)}{\Gamma(3-\alpha)} + \beta_1$
appearing in the modified Caputo Taylor expansion. -/
noncomputable def caputoTaylorCoeff (α β₁ : ℝ) : ℝ :=
  Real.Gamma (2 - α) * Real.Gamma 2 / Real.Gamma (3 - α) + β₁

/-- Definitional unfolding of `caputoTaylorCoeff`. -/
lemma caputoTaylorCoeff_def (α β₁ : ℝ) :
    caputoTaylorCoeff α β₁ =
      Real.Gamma (2 - α) * Real.Gamma 2 / Real.Gamma (3 - α) + β₁ := rfl

/-- Gamma-recurrence simplification $C_{\alpha,\beta_1} = (2 - \alpha)^{-1} + \beta_1$ whenever
$\alpha \neq 2$ and $\Gamma(2 - \alpha) \neq 0$. -/
theorem caputoTaylorCoeff_eq_inv_two_sub_add {α : ℝ} (hα : α ≠ 2)
    (hG : Real.Gamma (2 - α) ≠ 0) (β₁ : ℝ) :
    caputoTaylorCoeff α β₁ = (2 - α)⁻¹ + β₁ := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h3 : 3 - α = (2 - α) + 1 := by ring
  have hG2 : Real.Gamma 2 = 1 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [caputoTaylorCoeff_def, hG2, mul_one, h3, Real.Gamma_add_one h2α]
  congr 1
  field_simp [hG, h2α]

/-- Gamma-recurrence simplification $C_{\alpha,\beta_1} = (2 - \alpha)^{-1} + \beta_1$ for all
$\alpha < 2$. -/
theorem caputoTaylorCoeff_eq_inv_two_sub_add_of_lt {α : ℝ} (hα : α < 2) (β₁ : ℝ) :
    caputoTaylorCoeff α β₁ = (2 - α)⁻¹ + β₁ :=
  caputoTaylorCoeff_eq_inv_two_sub_add hα.ne
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne' β₁

/-- Positivity of $C_{\alpha,\beta_1}$ when $\alpha < 2$ and $0 \le \beta_1$. -/
theorem caputoTaylorCoeff_pos {α β₁ : ℝ} (hα : α < 2) (hβ : 0 ≤ β₁) :
    0 < caputoTaylorCoeff α β₁ := by
  rw [caputoTaylorCoeff_eq_inv_two_sub_add_of_lt hα β₁]
  have h1 : 0 < (2 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα)
  linarith

/-- At $\alpha = 1$ and $\beta_1 = 0$, the fractional Taylor coefficient equals $1$. -/
@[simp]
theorem caputoTaylorCoeff_one_zero : caputoTaylorCoeff 1 0 = 1 := by
  rw [caputoTaylorCoeff_eq_inv_two_sub_add_of_lt (by norm_num) 0]
  norm_num

/-! ### Multivariate Caputo Fractional Gradient -/

/-- One-dimensional slice $t \mapsto f(x_1, \dots, x_{i-1}, t, x_{i+1}, \dots, x_n)$ along
coordinate `i` at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSlice {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) : ℝ :=
  f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))

/-- Definitional unfolding of `coordSlice`. -/
lemma coordSlice_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordSlice f x i t = f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) := rfl

/-- Evaluation of `coordSlice` at `t`. -/
@[simp]
theorem coordSlice_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordSlice f x i t = f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) := rfl

/-- Evaluating `coordSlice` at the base coordinate `x i` recovers `f x`. -/
theorem coordSlice_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice f x i (x i) = f x := by
  rw [coordSlice_def, Function.update_eq_self, WithLp.toLp_ofLp]

/-- Slicing a constant function produces a constant function. -/
@[simp]
theorem coordSlice_const {n : ℕ} (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice (fun _ ↦ k) x i = fun _ ↦ k := rfl

/-- Multivariate left-sided Caputo fractional gradient
${}^C_c \bar{\nabla}^\alpha_x f(x) = ({}^C_{c_1} D^\alpha_{x_1} f(x), \dots,
{}^C_{c_n} D^\alpha_{x_n} f(x))^\top$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def caputoGrad {n : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ MeasureTheory.caputoDeriv α (c i) (coordSlice f x i) (x i)

/-- Definitional unfolding of `caputoGrad`. -/
lemma caputoGrad_def {n : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    caputoGrad α c f x =
      WithLp.toLp 2 fun i : Fin n ↦
        MeasureTheory.caputoDeriv α (c i) (coordSlice f x i) (x i) := rfl

/-- Coordinate evaluation of `caputoGrad`. -/
@[simp]
theorem caputoGrad_apply {n : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    caputoGrad α c f x i = MeasureTheory.caputoDeriv α (c i) (coordSlice f x i) (x i) := rfl

/-- The multivariate Caputo fractional gradient of a constant function is zero. -/
@[simp]
theorem caputoGrad_const {n : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin n)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    caputoGrad α c (fun _ ↦ k) x = 0 := by
  ext i
  simp [MeasureTheory.caputoDeriv_const]

/-- The multivariate Caputo fractional gradient vanishes at the anchor point `x = c`. -/
@[simp]
theorem caputoGrad_self {n : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    caputoGrad α c f c = 0 := by
  ext i
  simp only [caputoGrad_apply, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← MeasureTheory.caputoDerivOrder_one]
  exact MeasureTheory.caputoDerivOrder_same 1 α (c i) (coordSlice f c i)

/-- Whenever `x i ≤ c i` for every coordinate `i`, `caputoGrad α c f x = 0`. -/
theorem caputoGrad_of_le {n : ℕ} (α : ℝ) {c x : EuclideanSpace ℝ (Fin n)}
    (hxc : ∀ i, x i ≤ c i) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    caputoGrad α c f x = 0 := by
  ext i
  simp only [caputoGrad_apply, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← MeasureTheory.caputoDerivOrder_one]
  exact MeasureTheory.caputoDerivOrder_of_le (hxc i) (coordSlice f x i)

/-! ### Modified Caputo Fractional Gradient -/

/-- Modified Caputo fractional gradient operator
${}^C_c \nabla^\alpha_x f(x) = \mathrm{diag}(1 + |\beta| |{}^C_c \nabla^\alpha_x I(x)|)^{-1}
({}^C_c \nabla^\alpha_x f_{\alpha,\beta}(x) + \mathrm{diag}(\beta |x - c|)
{}^C_c \nabla^{1+\alpha}_x f_{\alpha,\beta}(x))$
from `\eqref{cfdk}` (`main.tex:146-154`). -/
noncomputable def modifiedCaputoGrad {n : ℕ}
    (c x β cGradF cGradId cGradHigher : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (1 + |β i| * |cGradId i|)⁻¹ * (cGradF i + β i * |x i - c i| * cGradHigher i)

/-- Definitional unfolding of `modifiedCaputoGrad`. -/
lemma modifiedCaputoGrad_def {n : ℕ}
    (c x β cGradF cGradId cGradHigher : EuclideanSpace ℝ (Fin n)) :
    modifiedCaputoGrad c x β cGradF cGradId cGradHigher =
      WithLp.toLp 2 fun i : Fin n ↦
        (1 + |β i| * |cGradId i|)⁻¹ * (cGradF i + β i * |x i - c i| * cGradHigher i) := rfl

/-- Coordinate evaluation of `modifiedCaputoGrad`. -/
@[simp]
theorem modifiedCaputoGrad_apply {n : ℕ}
    (c x β cGradF cGradId cGradHigher : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    modifiedCaputoGrad c x β cGradF cGradId cGradHigher i =
      (1 + |β i| * |cGradId i|)⁻¹ * (cGradF i + β i * |x i - c i| * cGradHigher i) := rfl

/-- Every diagonal denominator `1 + |β i| * |cGradId i|` in `modifiedCaputoGrad` is strictly
positive (`≥ 1`). -/
theorem modifiedCaputoGrad_denom_pos {n : ℕ} (β cGradId : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < 1 + |β i| * |cGradId i| := by
  have hnonneg : 0 ≤ |β i| * |cGradId i| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- At the anchor `x = c` (where the Caputo gradient of the identity vanishes), if `cGradF` equals
`gradF`, then `modifiedCaputoGrad` coincides with `gradF`. -/
theorem modifiedCaputoGrad_at_basepoint {n : ℕ}
    (c β gradF cGradHigher : EuclideanSpace ℝ (Fin n)) :
    modifiedCaputoGrad c c β gradF 0 cGradHigher = gradF := by
  ext i
  simp

/-- When `β = 0`, `modifiedCaputoGrad` reduces to `cGradF`. -/
theorem modifiedCaputoGrad_eq_of_beta_zero {n : ℕ}
    (c x cGradF cGradId cGradHigher : EuclideanSpace ℝ (Fin n)) :
    modifiedCaputoGrad c x 0 cGradF cGradId cGradHigher = cGradF := by
  ext i
  simp

/-! ### Second-Order Taylor-Type Expansions and Quadratic Bounds -/

section TaylorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Taylor-type expansion (`\eqref{Taylor1}`, `\eqref{Taylor2}`) on a set `s` with
gradient map `g`, scaling coefficient `C`, and Hessian operator field `H`: for every `x, y ∈ s`,
there exists `t ∈ [0, 1]` with
`f y = f x + ⟪g x, y - x⟫_ℝ + (1 / 2) * C * ⟪H (x + t • (y - x)) (y - x), y - x⟫_ℝ`. -/
def HasCaputoTaylorExpansionOn (f : E → ℝ) (g : E → E) (C : ℝ)
    (H : E → E →L[ℝ] E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ t ∈ Icc (0 : ℝ) 1,
    f y = f x + ⟪g x, y - x⟫_ℝ + (1 / 2) * C * ⟪H (x + t • (y - x)) (y - x), y - x⟫_ℝ

/-- Two-sided second-order quadratic bounds on a set `s`: for all `x, y ∈ s`,
`f x + ⟪g x, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ f y` and
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2`. -/
def HasTwoSidedQuadBoundOn (f : E → ℝ) (g : E → E) (m M : ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    f x + ⟪g x, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ f y ∧
      f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2

/-- Derives `HasTwoSidedQuadBoundOn` from a second-order Taylor-type expansion on a convex set `s`
when `C * ⟪H z v, v⟫_ℝ` is sandwiched between `m * ‖v‖ ^ 2` and `M * ‖v‖ ^ 2`. -/
theorem hasTwoSidedQuadBoundOn_of_taylor {f : E → ℝ} {g : E → E} {C m M : ℝ}
    {H : E → E →L[ℝ] E} {s : Set E} (hs : Convex ℝ s)
    (htaylor : HasCaputoTaylorExpansionOn f g C H s)
    (hH : ∀ z ∈ s, ∀ v : E, m * ‖v‖ ^ 2 ≤ C * ⟪H z v, v⟫_ℝ ∧ C * ⟪H z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    HasTwoSidedQuadBoundOn f g m M s := by
  intro x hx y hy
  obtain ⟨t, ht, hEq⟩ := htaylor x hx y hy
  have hz : x + t • (y - x) ∈ s := by
    have hcomb : (1 - t) • x + t • y ∈ s :=
      hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hcomb using 1
    rw [smul_sub, sub_smul, one_smul]
    abel
  obtain ⟨hlow, hhigh⟩ := hH (x + t • (y - x)) hz (y - x)
  constructor
  · linarith
  · linarith

/-- Second-order Lagrange bound along `[0, 1]`: if `φ` has derivative `φ'` on `[0, 1]` and `φ'` has
derivative `φ''` on `(0, 1)` with `a ≤ φ'' t ≤ b`, then
`φ 0 + φ' 0 + a / 2 ≤ φ 1 ≤ φ 0 + φ' 0 + b / 2`. -/
private theorem lagrange_second_order_unit {φ φ' φ'' : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1))
    (hbnd : ∀ t ∈ Ioo (0 : ℝ) 1, a ≤ φ'' t ∧ φ'' t ≤ b) :
    φ 0 + φ' 0 + a / 2 ≤ φ 1 ∧ φ 1 ≤ φ 0 + φ' 0 + b / 2 := by
  have hlower_aux : φ 0 + φ' 0 + a / 2 ≤ φ 1 := by
    let ψ : ℝ → ℝ := fun t ↦ φ t - (φ 0 + φ' 0 * t + a / 2 * t ^ 2)
    let ψ' : ℝ → ℝ := fun t ↦ φ' t - (φ' 0 + a * t)
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ φ 0 + φ' 0 * s + a / 2 * s ^ 2)
          (0 + φ' 0 * 1 + a / 2 * (2 * t ^ 1)) t :=
        ((hasDerivAt_const t (φ 0)).add ((hasDerivAt_id t).const_mul (φ' 0))).add
          ((hasDerivAt_pow 2 t).const_mul (a / 2))
      convert (hφ t ht).sub h1 using 1
      dsimp [ψ']; ring
    have hψ'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ' (φ'' t - a) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ φ' 0 + a * s) (0 + a * 1) t :=
        (hasDerivAt_const t (φ' 0)).add ((hasDerivAt_id t).const_mul a)
      convert (hφ' t ht).sub h1 using 1
      ring
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' (by norm_num : (0 : ℝ) < 1) hψ_cont
      (fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht))
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    have hψ'_nonneg : 0 ≤ ψ' c := by
      rcases eq_or_lt_of_le hc.1.le with rfl | hc0
      · simp [hψ'0]
      · have hψ'_cont : ContinuousOn ψ' (Icc 0 c) := by
          refine (hφ'_cont.mono (Icc_subset_Icc_right hc.2.le)).sub ?_
          exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        obtain ⟨d, hd, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' (fun t ↦ φ'' t - a) hc0 hψ'_cont
          (fun t ht ↦ hψ'_deriv t ⟨ht.1, ht.2.trans hc.2⟩)
        have hd_mem : d ∈ Ioo (0 : ℝ) 1 := ⟨hd.1, hd.2.trans hc.2⟩
        have hda : 0 ≤ φ'' d - a := sub_nonneg.mpr (hbnd d hd_mem).1
        rw [hψ'0, sub_zero, sub_zero, eq_div_iff hc0.ne'] at hslope2
        rw [← hslope2]
        exact mul_nonneg hda hc0.le
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero, div_one] at hslope1
    have hψ1 : 0 ≤ ψ 1 := hslope1 ▸ hψ'_nonneg
    dsimp [ψ] at hψ1
    linarith
  have hupper_aux : φ 1 ≤ φ 0 + φ' 0 + b / 2 := by
    let ψ : ℝ → ℝ := fun t ↦ (φ 0 + φ' 0 * t + b / 2 * t ^ 2) - φ t
    let ψ' : ℝ → ℝ := fun t ↦ (φ' 0 + b * t) - φ' t
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ φ 0 + φ' 0 * s + b / 2 * s ^ 2)
          (0 + φ' 0 * 1 + b / 2 * (2 * t ^ 1)) t :=
        ((hasDerivAt_const t (φ 0)).add ((hasDerivAt_id t).const_mul (φ' 0))).add
          ((hasDerivAt_pow 2 t).const_mul (b / 2))
      convert h1.sub (hφ t ht) using 1
      dsimp [ψ']; ring
    have hψ'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ' (b - φ'' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ φ' 0 + b * s) (0 + b * 1) t :=
        (hasDerivAt_const t (φ' 0)).add ((hasDerivAt_id t).const_mul b)
      convert h1.sub (hφ' t ht) using 1
      ring
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' (by norm_num : (0 : ℝ) < 1) hψ_cont
      (fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht))
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    have hψ'_nonneg : 0 ≤ ψ' c := by
      rcases eq_or_lt_of_le hc.1.le with rfl | hc0
      · simp [hψ'0]
      · have hψ'_cont : ContinuousOn ψ' (Icc 0 c) := by
          refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub ?_
          exact hφ'_cont.mono (Icc_subset_Icc_right hc.2.le)
        obtain ⟨d, hd, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' (fun t ↦ b - φ'' t) hc0 hψ'_cont
          (fun t ht ↦ hψ'_deriv t ⟨ht.1, ht.2.trans hc.2⟩)
        have hd_mem : d ∈ Ioo (0 : ℝ) 1 := ⟨hd.1, hd.2.trans hc.2⟩
        have hbd : 0 ≤ b - φ'' d := sub_nonneg.mpr (hbnd d hd_mem).2
        rw [hψ'0, sub_zero, sub_zero, eq_div_iff hc0.ne'] at hslope2
        rw [← hslope2]
        exact mul_nonneg hbd hc0.le
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero, div_one] at hslope1
    have hψ1 : 0 ≤ ψ 1 := hslope1 ▸ hψ'_nonneg
    dsimp [ψ] at hψ1
    linarith
  exact ⟨hlower_aux, hupper_aux⟩

/-- Derives `HasTwoSidedQuadBoundOn` directly from first and second directional derivatives along
line segments `[x, y]`. -/
theorem hasTwoSidedQuadBoundOn_of_deriv2 {f : E → ℝ} {g : E → E} {m M : ℝ} {s : Set E}
    (hderiv1 : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ f (x + r • (y - x))) ⟪g (x + t • (y - x)), y - x⟫_ℝ t)
    (hderiv2 : ∀ x ∈ s, ∀ y ∈ s, ∃ φ'' : ℝ → ℝ,
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ ⟪g (x + r • (y - x)), y - x⟫_ℝ) (φ'' t) t) ∧
      ContinuousOn (fun r : ℝ ↦ ⟪g (x + r • (y - x)), y - x⟫_ℝ) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, m * ‖y - x‖ ^ 2 ≤ φ'' t ∧ φ'' t ≤ M * ‖y - x‖ ^ 2)) :
    HasTwoSidedQuadBoundOn f g m M s := by
  intro x hx y hy
  obtain ⟨φ'', hφ', hcont, hbnd⟩ := hderiv2 x hx y hy
  have hunit := lagrange_second_order_unit
    (φ := fun r : ℝ ↦ f (x + r • (y - x)))
    (φ' := fun r : ℝ ↦ ⟪g (x + r • (y - x)), y - x⟫_ℝ)
    (hderiv1 x hx y hy) hφ' hcont hbnd
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hunit
  exact ⟨by linarith [hunit.1], by linarith [hunit.2]⟩

/-- Stepwise upper and lower quadratic bounds along `y = x + η • d`. -/
theorem HasTwoSidedQuadBoundOn.step_bounds {f : E → ℝ} {g : E → E} {m M : ℝ} {s : Set E}
    (h : HasTwoSidedQuadBoundOn f g m M s) {x d : E} {η : ℝ}
    (hx : x ∈ s) (hxy : x + η • d ∈ s) :
    f x + η * ⟪g x, d⟫_ℝ + (m / 2) * η ^ 2 * ‖d‖ ^ 2 ≤ f (x + η • d) ∧
      f (x + η • d) ≤ f x + η * ⟪g x, d⟫_ℝ + (M / 2) * η ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨hlow, hhigh⟩ := h x hx (x + η • d) hxy
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hlow hhigh
  constructor <;> linarith

end TaylorBounds

end Papers.arxiv_2608_24766

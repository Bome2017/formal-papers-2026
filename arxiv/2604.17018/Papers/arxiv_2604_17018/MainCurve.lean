module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, "On Regular Higher Power
   Rational Diophantine Triples", arXiv:2604.17018, https://arxiv.org/abs/2604.17018. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2604_17018.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
public import TauCeti.FieldTheory.RatFunc.NumDenom

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2: Weierstrass Form of the Main Equation, Torsion Subgroup, and Denominator Structure

This module formalizes the curve $E_r$, its derivation, transformation
formulas, $r = 337$ witness, torsion translation laws, Remark 2,
explicit $8$-element subgroup $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \hookrightarrow
E_r(\mathbb{Q}(r))$, non-vanishing of `ratFunc_X_ne_zero`, and polynomial denominator structure
over $\mathbb{Q}[r]$ from Section 2.2 of Alen Andrašek, *On Regular Higher Power Rational
Diophantine Triples* (`arXiv:2604.17018v2`), under standard Lean axioms. The rank-zero and full
Mordell--Weil proof of Proposition 2 is completed in `MainCurveRank.lean`.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### Definition of $E_r$ and derivation identities -/

/-- The Weierstrass curve $E_r : y^2 = x^3 - (r^4 + 1) x^2 - 4 r^4 x + 4 r^4 (r^4 + 1)
= (x + 2r^2)(x - 2r^2)(x - r^4 - 1)$ (`\label{Weierstrass}`, line 232) over any commutative ring
`R`. -/
@[expose]
def mainCurveOver {R : Type*} [CommRing R] (r : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(r ^ 4 + 1)
  a₃ := 0
  a₄ := -4 * r ^ 4
  a₆ := 4 * r ^ 4 * (r ^ 4 + 1)

instance mainCurveOver_isCharNeTwoNF {R : Type*} [CommRing R] (r : R) :
    (mainCurveOver r).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

@[simp] theorem mainCurveOver_a₁ {R : Type*} [CommRing R] (r : R) : (mainCurveOver r).a₁ = 0 := rfl
@[simp] theorem mainCurveOver_a₂ {R : Type*} [CommRing R] (r : R) :
    (mainCurveOver r).a₂ = -(r ^ 4 + 1) := rfl
@[simp] theorem mainCurveOver_a₃ {R : Type*} [CommRing R] (r : R) : (mainCurveOver r).a₃ = 0 := rfl
@[simp] theorem mainCurveOver_a₄ {R : Type*} [CommRing R] (r : R) :
    (mainCurveOver r).a₄ = -4 * r ^ 4 := rfl
@[simp] theorem mainCurveOver_a₆ {R : Type*} [CommRing R] (r : R) :
    (mainCurveOver r).a₆ = 4 * r ^ 4 * (r ^ 4 + 1) := rfl

/-- Factored cubic characterization of the affine equation of `mainCurveOver r`
(`\label{Weierstrass}`, line 232). -/
theorem mainCurveOver_equation_iff {R : Type*} [CommRing R] (r x y : R) :
    (mainCurveOver r).toAffine.Equation x y ↔
      y ^ 2 = (x + 2 * r ^ 2) * (x - 2 * r ^ 2) * (x - r ^ 4 - 1) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [mainCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Discriminant of `mainCurveOver r`: $\Delta(E_r) = 256 r^4 (r^4 - 1)^4$. -/
theorem mainCurveOver_Δ {R : Type*} [CommRing R] (r : R) :
    (mainCurveOver r).Δ = 256 * r ^ 4 * (r ^ 4 - 1) ^ 4 := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [mainCurveOver]
  ring

/-- Specialization of $E_r$ at a rational parameter $r \in \mathbb{Q}$. -/
abbrev mainCurveAt (r : ℚ) : WeierstrassCurve ℚ := mainCurveOver r

theorem mainCurveAt_def (r : ℚ) : mainCurveAt r = mainCurveOver r := rfl

/-- For $r \in \mathbb{Q} \setminus \{0, 1, -1\}$, `mainCurveAt r` is an elliptic curve. -/
theorem mainCurveAt_isElliptic {r : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1) :
    (mainCurveAt r).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [mainCurveOver_Δ]
  have hr4 : r ^ 4 - 1 ≠ 0 := by
    have hfac : r ^ 4 - 1 = (r - 1) * (r + 1) * (r ^ 2 + 1) := by ring
    rw [hfac]
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr1) ?_) (by positivity)
    intro h
    exact hrn1 (by linarith)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hr0)) (pow_ne_zero 4 hr4)

/-- Intermediate quartic-to-cubic derivation step (from Eq. 5, to Eq. 7,
lines 205--217): setting $x = \alpha r$ and $y = r \alpha (2r + \alpha) t$ turns
$\frac{r^2(r+\alpha)^2 - 1}{\alpha(2r+\alpha)} = t^2$ into
$y^2 = (x + r^2 - 1)(x + r^2 + 1) x (x + 2r^2)$. -/
theorem mainCurve_step_back_to_quartic {r α t : ℚ} (hα : α ≠ 0) (h2rα : 2 * r + α ≠ 0)
    (ht : (r ^ 2 * (r + α) ^ 2 - 1) / (α * (2 * r + α)) = t ^ 2) :
    let x := α * r
    let y := r * α * (2 * r + α) * t
    y ^ 2 = (x + r ^ 2 - 1) * (x + r ^ 2 + 1) * x * (x + 2 * r ^ 2) := by
  intro x y
  have hden : α * (2 * r + α) ≠ 0 := mul_ne_zero hα h2rα
  have hclear : r ^ 2 * (r + α) ^ 2 - 1 = t ^ 2 * (α * (2 * r + α)) :=
    (div_eq_iff hden).mp ht
  dsimp only [x, y]
  linear_combination -r ^ 2 * α * (2 * r + α) * hclear

/-- Footnote 2 identity (line 209): substituting $x' = \alpha r + r^2$ turns Eq. (7) (line 216) into
the symmetric quartic $y^2 = (x'^2 - 1)(x'^2 - r^4)$. -/
theorem mainCurve_footnote2_form (r α : ℚ) :
    let x := α * r
    let x' := α * r + r ^ 2
    (x + r ^ 2 - 1) * (x + r ^ 2 + 1) * x * (x + 2 * r ^ 2) =
      (x' ^ 2 - 1) * (x' ^ 2 - r ^ 4) := by
  dsimp only
  ring

/-- Repaired pre-translation Weierstrass cubic on `.tex:225`: before the final shift
$x \mapsto x - 2r^4$, setting $x_0 = 2 r^2 (r^4 - 1) u$ and $y_0 = 2 (r^4 - 1) r^2 v$ in
$v^2 = (u(r^2-1)+1)(u(r^2+1)+1)(2r^2 u + 1)$ gives the linear middle factor
$(x_0 + 2 r^2 (r^2 - 1))$, which shifts via $x_0 = x - 2r^4$ to `mainCurveOver r`. -/
theorem mainCurve_pretranslation_repaired {r u v : ℚ}
    (hv : v ^ 2 = (u * (r ^ 2 - 1) + 1) * (u * (r ^ 2 + 1) + 1) * (2 * r ^ 2 * u + 1)) :
    let x₀ := 2 * r ^ 2 * (r ^ 4 - 1) * u
    let y₀ := 2 * (r ^ 4 - 1) * r ^ 2 * v
    y₀ ^ 2 = (x₀ + 2 * r ^ 2 * (r ^ 2 + 1)) * (x₀ + 2 * r ^ 2 * (r ^ 2 - 1)) *
      (x₀ + r ^ 4 - 1) ∧
    (mainCurveOver r).toAffine.Equation (x₀ + 2 * r ^ 4) y₀ := by
  intro x₀ y₀
  have hy₀ : y₀ ^ 2 = (x₀ + 2 * r ^ 2 * (r ^ 2 + 1)) * (x₀ + 2 * r ^ 2 * (r ^ 2 - 1)) *
      (x₀ + r ^ 4 - 1) := by
    dsimp only [x₀, y₀]
    linear_combination 4 * r ^ 4 * (r ^ 4 - 1) ^ 2 * hv
  refine ⟨hy₀, (mainCurveOver_equation_iff r (x₀ + 2 * r ^ 4) y₀).mpr ?_⟩
  linear_combination hy₀

/-- Typographical discrepancy witness for `.tex:225`: the literal middle factor
$(x_0^2 + 2r^2(r^2-1))$ printed in the unnumbered display on line 225 disagrees with the true
linear factor $(x_0 + 2r^2(r^2-1))$ (for instance at $r = 2, u = -1/5, v = 0$, where $x_0 = -24$
gives $y_0 = 0$ on the true equation while the literal display evaluates to $-86400 \neq 0$). -/
theorem erratum_line225_x_sq_typo :
    let r : ℚ := 2
    let u : ℚ := -1 / 5
    let v : ℚ := 0
    let x₀ := 2 * r ^ 2 * (r ^ 4 - 1) * u
    let y₀ := 2 * (r ^ 4 - 1) * r ^ 2 * v
    v ^ 2 = (u * (r ^ 2 - 1) + 1) * (u * (r ^ 2 + 1) + 1) * (2 * r ^ 2 * u + 1) ∧
    y₀ ^ 2 ≠ (x₀ + 2 * r ^ 2 * (r ^ 2 + 1)) * (x₀ ^ 2 + 2 * r ^ 2 * (r ^ 2 - 1)) *
      (x₀ + r ^ 4 - 1) := by
  dsimp only
  norm_num

/-! ### Transformation formulas, witness, and torsion action -/

/-- Rational transformation formula $\alpha = \frac{2r(r^4 - 1)}{x - 2r^4}$
(`\label{transformation_formula}`, line 236). -/
@[expose]
def mainCurveAlpha {K : Type*} [Field K] (r x : K) : K :=
  2 * r * (r ^ 4 - 1) / (x - 2 * r ^ 4)

/-- Rational transformation formula $s = \frac{r(x - 2)}{x - 2r^4}$ (line 240). -/
@[expose]
def mainCurveS {K : Type*} [Field K] (r x : K) : K :=
  r * (x - 2) / (x - 2 * r ^ 4)

theorem mainCurveS_def {K : Type*} [Field K] (r x : K) :
    mainCurveS r x = r * (x - 2) / (x - 2 * r ^ 4) := rfl

/-- Companion rational transformation formula $t = \frac{y}{2r(x - r^4 - 1)}$ recovering the
square root $t$ in $\frac{s^2 r^2 - 1}{s^2 - r^2} = t^2$ from $(x, y) \in E_r$. -/
@[expose]
def mainCurveT {K : Type*} [Field K] (r x y : K) : K :=
  y / (2 * r * (x - r ^ 4 - 1))

theorem mainCurveT_def {K : Type*} [Field K] (r x y : K) :
    mainCurveT r x y = y / (2 * r * (x - r ^ 4 - 1)) := rfl

/-- Every affine point $(x, y)$ on `mainCurveOver r` away from the degenerate $x$-values
$2r^4, r^4 + 1, \pm 2r^2$ transforms via $(\text{mainCurveAlpha}, \text{mainCurveS},
\text{mainCurveT})$ to a solution of $s = r + \alpha$, $s^2 - r^2 \neq 0$,
$\frac{s^2 r^2 - 1}{s^2 - r^2} = t^2$, and $t \neq 0$. -/
theorem mainCurve_transformation_spec {K : Type*} [Field K] [CharZero K] {r x y : K}
    (hr0 : r ≠ 0) (hr4 : r ^ 4 - 1 ≠ 0) (hx1 : x ≠ 2 * r ^ 4) (hx2 : x ≠ r ^ 4 + 1)
    (hx3 : x ≠ 2 * r ^ 2) (hx4 : x ≠ -(2 * r ^ 2))
    (heq : (mainCurveOver r).toAffine.Equation x y) :
    let α := mainCurveAlpha r x
    let s := mainCurveS r x
    let t := mainCurveT r x y
    s = r + α ∧ s ^ 2 - r ^ 2 ≠ 0 ∧ (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 ∧ t ≠ 0 := by
  intro α s t
  rw [mainCurveOver_equation_iff] at heq
  have hden1 : x - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hx1
  have hden2 : x - r ^ 4 - 1 ≠ 0 := fun h ↦ hx2 (by linear_combination h)
  have hx_add : x + 2 * r ^ 2 ≠ 0 := fun h ↦ hx4 (by linear_combination h)
  have hx_sub : x - 2 * r ^ 2 ≠ 0 := sub_ne_zero.mpr hx3
  have hy2_ne : y ^ 2 ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hx_add hx_sub) hden2
  have hy_ne : y ≠ 0 := fun h ↦ hy2_ne (by simp [h])
  have hs_eq : s = r + α := by
    dsimp only [s, α, mainCurveS, mainCurveAlpha]
    rw [add_div' _ _ _ hden1, div_eq_div_iff hden1 hden1]
    ring
  have hs2_sub : s ^ 2 - r ^ 2 =
      4 * r ^ 2 * (r ^ 4 - 1) * (x - r ^ 4 - 1) / (x - 2 * r ^ 4) ^ 2 := by
    dsimp only [s, mainCurveS]
    rw [div_pow, div_sub' (pow_ne_zero 2 hden1),
      div_eq_div_iff (pow_ne_zero 2 hden1) (pow_ne_zero 2 hden1)]
    ring
  have hs2_ne : s ^ 2 - r ^ 2 ≠ 0 := by
    rw [hs2_sub]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))
      hr4) hden2) (pow_ne_zero 2 hden1)
  have h2r_den : 2 * r * (x - r ^ 4 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hr0) hden2
  refine ⟨hs_eq, hs2_ne, ?_, div_ne_zero hy_ne h2r_den⟩
  have hnum : s ^ 2 * r ^ 2 - 1 =
      (r ^ 4 - 1) * (x + 2 * r ^ 2) * (x - 2 * r ^ 2) / (x - 2 * r ^ 4) ^ 2 := by
    dsimp only [s, mainCurveS]
    rw [div_pow, div_mul_eq_mul_div, div_sub' (pow_ne_zero 2 hden1),
      div_eq_div_iff (pow_ne_zero 2 hden1) (pow_ne_zero 2 hden1)]
    ring
  rw [div_eq_iff hs2_ne, hnum, hs2_sub]
  dsimp only [t, mainCurveT]
  have hrhs : (y / (2 * r * (x - r ^ 4 - 1))) ^ 2 *
      (4 * r ^ 2 * (r ^ 4 - 1) * (x - r ^ 4 - 1) / (x - 2 * r ^ 4) ^ 2) =
      y ^ 2 * (4 * r ^ 2 * (r ^ 4 - 1) * (x - r ^ 4 - 1)) /
        ((2 * r * (x - r ^ 4 - 1)) ^ 2 * (x - 2 * r ^ 4) ^ 2) := by
    rw [div_pow, div_mul_div_comm]
  rw [hrhs, div_eq_div_iff (pow_ne_zero 2 hden1)
    (mul_ne_zero (pow_ne_zero 2 h2r_den) (pow_ne_zero 2 hden1))]
  linear_combination -4 * r ^ 2 * (r ^ 4 - 1) * (x - r ^ 4 - 1) * (x - 2 * r ^ 4) ^ 2 * heq

/-- Concrete witness at $r = 337$ (line 243): $x = 4372394120642$ lies on $E_{337}(\mathbb{Q})$
(with $y = 9129299469382659840$) and transforms to $\alpha = 2$, $s = 339$, and $t = 3107$. -/
theorem mainCurve_r337_witness :
    (mainCurveAt 337).toAffine.Nonsingular 4372394120642 9129299469382659840 ∧
    mainCurveAlpha (337 : ℚ) 4372394120642 = 2 ∧
    mainCurveS (337 : ℚ) 4372394120642 = 339 ∧
    mainCurveT (337 : ℚ) 4372394120642 9129299469382659840 = 3107 := by
  have : (mainCurveAt 337).IsElliptic :=
    mainCurveAt_isElliptic (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(WeierstrassCurve.Affine.equation_iff_nonsingular).mp ?_,
    by unfold mainCurveAlpha; norm_num,
    by unfold mainCurveS; norm_num,
    by unfold mainCurveT; norm_num⟩
  rw [mainCurveOver_equation_iff]
  norm_num

/-- Torsion translation action on $s$ and $t$ (line 245):
1. Adding $(r^4 + 1, 0)$ (order $2$) negates $s \mapsto -s$.
2. Adding $(-2r^2, 0)$ (order $2$) reciprocates $s \mapsto 1/s$.
3. Adding $(2r^2, 0)$ (order $2$) sends $s \mapsto -1/s$.
4. Adding $(2r^4, -2r^2(r^4 - 1))$ (order $4$) maps $s \mapsto t$. -/
theorem mainCurve_torsion_action_on_s_and_t {r x y : ℚ}
    (hr0 : r ≠ 0) (hx_e3 : x ≠ r ^ 4 + 1) (hx_e2 : x ≠ 2 * r ^ 2) (hx_e1 : x ≠ -(2 * r ^ 2))
    (hx_2 : x ≠ 2) (hx_2r4 : x ≠ 2 * r ^ 4)
    (heq : (mainCurveOver r).toAffine.Equation x y) :
    let x_e3 := (y / (x - r ^ 4 - 1)) ^ 2 - x
    let x_e1 := (y / (x + 2 * r ^ 2)) ^ 2 + (r ^ 4 + 1) - x + 2 * r ^ 2
    let x_e2 := (y / (x - 2 * r ^ 2)) ^ 2 + (r ^ 4 + 1) - x - 2 * r ^ 2
    let lam4 := (y + 2 * r ^ 2 * (r ^ 4 - 1)) / (x - 2 * r ^ 4)
    let x_q4 := lam4 ^ 2 + (r ^ 4 + 1) - x - 2 * r ^ 4
    (x_e3 ≠ 2 * r ^ 4 → mainCurveS r x_e3 = -mainCurveS r x) ∧
    (x_e1 ≠ 2 * r ^ 4 → mainCurveS r x_e1 = 1 / mainCurveS r x) ∧
    (x_e2 ≠ 2 * r ^ 4 → mainCurveS r x_e2 = -1 / mainCurveS r x) ∧
    (x_q4 ≠ 2 * r ^ 4 → mainCurveS r x_q4 = mainCurveT r x y) := by
  intro x_e3 x_e1 x_e2 lam4 x_q4
  have hden_e3 : x - r ^ 4 - 1 ≠ 0 := fun h ↦ hx_e3 (by linear_combination h)
  have hden_e2 : x - 2 * r ^ 2 ≠ 0 := sub_ne_zero.mpr hx_e2
  have hden_e1 : x + 2 * r ^ 2 ≠ 0 := fun h ↦ hx_e1 (by linear_combination h)
  have hden_2 : x - 2 ≠ 0 := sub_ne_zero.mpr hx_2
  have hden_2r4 : x - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hx_2r4
  rw [mainCurveOver_equation_iff] at heq
  have hx_e3_eq : x_e3 = ((r ^ 4 + 1) * x - 4 * r ^ 4) / (x - r ^ 4 - 1) := by
    dsimp only [x_e3]
    rw [div_pow, div_sub' (pow_ne_zero 2 hden_e3),
      div_eq_div_iff (pow_ne_zero 2 hden_e3) hden_e3]
    linear_combination (x - r ^ 4 - 1) * heq
  have hx_e1_eq : x_e1 = (-2 * r ^ 2 * x + 4 * r ^ 2 * (r ^ 4 + r ^ 2 + 1)) / (x + 2 * r ^ 2) := by
    dsimp only [x_e1]
    have hsum : (y / (x + 2 * r ^ 2)) ^ 2 + (r ^ 4 + 1) - x + 2 * r ^ 2 =
        (y ^ 2 + (r ^ 4 + 2 * r ^ 2 + 1 - x) * (x + 2 * r ^ 2) ^ 2) / (x + 2 * r ^ 2) ^ 2 := by
      rw [div_pow, show y ^ 2 / (x + 2 * r ^ 2) ^ 2 + (r ^ 4 + 1) - x + 2 * r ^ 2 =
        y ^ 2 / (x + 2 * r ^ 2) ^ 2 + (r ^ 4 + 2 * r ^ 2 + 1 - x) by ring,
        div_add' _ _ _ (pow_ne_zero 2 hden_e1)]
    rw [hsum, div_eq_div_iff (pow_ne_zero 2 hden_e1) hden_e1]
    linear_combination (x + 2 * r ^ 2) * heq
  have hx_e2_eq : x_e2 = (2 * r ^ 2 * x - 4 * r ^ 2 * (r ^ 4 - r ^ 2 + 1)) / (x - 2 * r ^ 2) := by
    dsimp only [x_e2]
    have hsum : (y / (x - 2 * r ^ 2)) ^ 2 + (r ^ 4 + 1) - x - 2 * r ^ 2 =
        (y ^ 2 + (r ^ 4 - 2 * r ^ 2 + 1 - x) * (x - 2 * r ^ 2) ^ 2) / (x - 2 * r ^ 2) ^ 2 := by
      rw [div_pow, show y ^ 2 / (x - 2 * r ^ 2) ^ 2 + (r ^ 4 + 1) - x - 2 * r ^ 2 =
        y ^ 2 / (x - 2 * r ^ 2) ^ 2 + (r ^ 4 - 2 * r ^ 2 + 1 - x) by ring,
        div_add' _ _ _ (pow_ne_zero 2 hden_e2)]
    rw [hsum, div_eq_div_iff (pow_ne_zero 2 hden_e2) hden_e2]
    linear_combination (x - 2 * r ^ 2) * heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx3_ne
    have hd : x_e3 - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hx3_ne
    have hnum : x_e3 - 2 = (r ^ 4 - 1) * (x - 2) / (x - r ^ 4 - 1) := by
      rw [hx_e3_eq, div_sub' hden_e3, div_eq_div_iff hden_e3 hden_e3]; ring
    have hden : x_e3 - 2 * r ^ 4 = -(r ^ 4 - 1) * (x - 2 * r ^ 4) / (x - r ^ 4 - 1) := by
      rw [hx_e3_eq, div_sub' hden_e3, div_eq_div_iff hden_e3 hden_e3]; ring
    have hd_num : -(r ^ 4 - 1) * (x - 2 * r ^ 4) ≠ 0 := fun h ↦ hd (by rw [hden, h, zero_div])
    unfold mainCurveS
    rw [hnum, hden, mul_div_assoc', div_div_div_cancel_right₀ hden_e3, ← neg_div,
      div_eq_div_iff hd_num hden_2r4]
    ring
  · intro hx1_ne
    have hd : x_e1 - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hx1_ne
    have hnum : x_e1 - 2 = -2 * (r ^ 2 + 1) * (x - 2 * r ^ 4) / (x + 2 * r ^ 2) := by
      rw [hx_e1_eq, div_sub' hden_e1, div_eq_div_iff hden_e1 hden_e1]; ring
    have hden : x_e1 - 2 * r ^ 4 = -2 * r ^ 2 * (r ^ 2 + 1) * (x - 2) / (x + 2 * r ^ 2) := by
      rw [hx_e1_eq, div_sub' hden_e1, div_eq_div_iff hden_e1 hden_e1]; ring
    have hd_num : -2 * r ^ 2 * (r ^ 2 + 1) * (x - 2) ≠ 0 := fun h ↦ hd (by rw [hden, h, zero_div])
    unfold mainCurveS
    rw [hnum, hden, mul_div_assoc', div_div_div_cancel_right₀ hden_e1, one_div_div,
      div_eq_div_iff hd_num (mul_ne_zero hr0 hden_2)]
    ring
  · intro hx2_ne
    have hd : x_e2 - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hx2_ne
    have hnum : x_e2 - 2 = 2 * (r ^ 2 - 1) * (x - 2 * r ^ 4) / (x - 2 * r ^ 2) := by
      rw [hx_e2_eq, div_sub' hden_e2, div_eq_div_iff hden_e2 hden_e2]; ring
    have hden : x_e2 - 2 * r ^ 4 = -2 * r ^ 2 * (r ^ 2 - 1) * (x - 2) / (x - 2 * r ^ 2) := by
      rw [hx_e2_eq, div_sub' hden_e2, div_eq_div_iff hden_e2 hden_e2]; ring
    have hd_num : -2 * r ^ 2 * (r ^ 2 - 1) * (x - 2) ≠ 0 := fun h ↦ hd (by rw [hden, h, zero_div])
    have hrhs : -1 / (r * (x - 2) / (x - 2 * r ^ 4)) = -(x - 2 * r ^ 4) / (r * (x - 2)) := by
      rw [neg_div, one_div_div, ← neg_div]
    unfold mainCurveS
    rw [hrhs, hnum, hden, mul_div_assoc', div_div_div_cancel_right₀ hden_e2,
      div_eq_div_iff hd_num (mul_ne_zero hr0 hden_2)]
    ring
  · intro hxq4_ne
    have hd4 : x_q4 - 2 * r ^ 4 ≠ 0 := sub_ne_zero.mpr hxq4_ne
    have h2r_e3 : 2 * r * (x - r ^ 4 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hr0) hden_e3
    have hq4_num : x_q4 - 2 =
        ((y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 + (-r ^ 4 - 1 - x) * (x - 2 * r ^ 4) ^ 2) /
          (x - 2 * r ^ 4) ^ 2 := by
      dsimp only [x_q4, lam4]
      rw [div_pow, show (y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 / (x - 2 * r ^ 4) ^ 2 + (r ^ 4 + 1) -
          x - 2 * r ^ 4 - 2 =
        (y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 / (x - 2 * r ^ 4) ^ 2 + (-r ^ 4 - 1 - x) by ring,
        div_add' _ _ _ (pow_ne_zero 2 hden_2r4)]
    have hq4_den : x_q4 - 2 * r ^ 4 =
        ((y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 + (-3 * r ^ 4 + 1 - x) * (x - 2 * r ^ 4) ^ 2) /
          (x - 2 * r ^ 4) ^ 2 := by
      dsimp only [x_q4, lam4]
      rw [div_pow, show (y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 / (x - 2 * r ^ 4) ^ 2 + (r ^ 4 + 1) -
          x - 2 * r ^ 4 - 2 * r ^ 4 =
        (y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 / (x - 2 * r ^ 4) ^ 2 + (-3 * r ^ 4 + 1 - x) by ring,
        div_add' _ _ _ (pow_ne_zero 2 hden_2r4)]
    have hden_big :
        (y + 2 * r ^ 2 * (r ^ 4 - 1)) ^ 2 + (-3 * r ^ 4 + 1 - x) * (x - 2 * r ^ 4) ^ 2 ≠ 0 :=
      fun h ↦ hd4 (by rw [hq4_den, h, zero_div])
    unfold mainCurveS mainCurveT
    rw [hq4_num, hq4_den, mul_div_assoc', div_div_div_cancel_right₀ (pow_ne_zero 2 hden_2r4),
      div_eq_div_iff hden_big h2r_e3]
    linear_combination (2 * r ^ 2 * (x - 3 * r ^ 4 + 1) - y) * heq

/-- Footnote 3 & Remark 2 slice equivalence (lines 229, 260--262, 397):
1. Over $\mathbb{Q}(r)$, the substitution $x = (r^4 - 1) u + 2$, $y = (r^4 - 1) v$ identifies
   `mainCurveOver r` with Footnote 3's curve $v^2 = ((r^2 - 1) u + 2)((r^2 + 1) u - 2)(u - 1)$.
2. Viewing Footnote 3's equation in $(r, v)$ with parameter $u = \frac{2\alpha}{\alpha - 1}$
   ($\alpha \neq 1$) transforms it directly into $\left(\frac{2}{(\alpha - 1)^2}\right)^2
   (\alpha^2 - 1)(\alpha^2 r^4 - 1)$, the defining quartic of Section 4. -/
theorem mainCurve_footnote3_and_remark2 {r u α : ℚ} (hα : α ≠ 1) (hu : u = 2 * α / (α - 1)) :
    let x := (r ^ 4 - 1) * u + 2
    (x + 2 * r ^ 2) * (x - 2 * r ^ 2) * (x - r ^ 4 - 1) =
      (r ^ 4 - 1) ^ 2 * (((r ^ 2 - 1) * u + 2) * ((r ^ 2 + 1) * u - 2) * (u - 1)) ∧
    ((r ^ 2 - 1) * u + 2) * ((r ^ 2 + 1) * u - 2) * (u - 1) =
      (2 / (α - 1) ^ 2) ^ 2 * (α ^ 2 - 1) * (α ^ 2 * r ^ 4 - 1) := by
  intro x
  refine ⟨by dsimp only [x]; ring, ?_⟩
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [hu]
  field

/-! ### $E_r$ over $\mathbb{Q}(r)$ (`RatFunc ℚ`) and its explicit $8$-element subgroup $G_8$ -/

/-- The generic curve $E_r$ over the rational function field $\mathbb{Q}(r)$ (`RatFunc ℚ`), where
$r = \text{RatFunc.X}$. -/
noncomputable abbrev mainCurve : WeierstrassCurve (RatFunc ℚ) :=
  mainCurveOver (RatFunc.X : RatFunc ℚ)

theorem mainCurve_def : mainCurve = mainCurveOver (RatFunc.X : RatFunc ℚ) := rfl

/-- The indeterminate $r = \text{RatFunc.X}$ is nonzero in `RatFunc ℚ`. -/
theorem ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero

/-- The polynomial $r^4 - 1$ is nonzero in `RatFunc ℚ`. -/
theorem ratFunc_X_pow_four_sub_one_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 4 - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  have hmap : ((algebraMap ℚ[X] (RatFunc ℚ) X) ^ 4 - 1 : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (X ^ 4 - 1) := by simp
  rw [hmap]
  refine (RatFunc.algebraMap_ne_zero ?_)
  intro h
  have hev := congrArg (Polynomial.eval (2 : ℚ)) h
  norm_num at hev

noncomputable instance mainCurve_isElliptic : mainCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [mainCurveOver_Δ]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ratFunc_X_ne_zero))
    (pow_ne_zero 4 ratFunc_X_pow_four_sub_one_ne_zero)

/-- First $2$-torsion root $e_1 = -2r^2$ of `mainCurve` in `RatFunc ℚ`. -/
@[expose]
noncomputable def mainRoot1 : RatFunc ℚ := -(2 * (RatFunc.X : RatFunc ℚ) ^ 2)

theorem mainRoot1_def : mainRoot1 = -(2 * (RatFunc.X : RatFunc ℚ) ^ 2) := rfl

/-- Second $2$-torsion root $e_2 = 2r^2$ of `mainCurve` in `RatFunc ℚ`. -/
@[expose]
noncomputable def mainRoot2 : RatFunc ℚ := 2 * (RatFunc.X : RatFunc ℚ) ^ 2

theorem mainRoot2_def : mainRoot2 = 2 * (RatFunc.X : RatFunc ℚ) ^ 2 := rfl

/-- Third $2$-torsion root $e_3 = r^4 + 1$ of `mainCurve` in `RatFunc ℚ`. -/
@[expose]
noncomputable def mainRoot3 : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ 4 + 1

theorem mainRoot3_def : mainRoot3 = (RatFunc.X : RatFunc ℚ) ^ 4 + 1 := rfl

/-- Pairwise distinctness of the three $2$-torsion roots $e_1, e_2, e_3$ of `mainCurve`. -/
theorem mainRoot_pairwise_ne :
    mainRoot1 ≠ mainRoot2 ∧ mainRoot1 ≠ mainRoot3 ∧ mainRoot2 ≠ mainRoot3 := by
  have h12 : mainRoot1 ≠ mainRoot2 := by
    intro h
    have h0 : (4 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ 2 = 0 := by
      dsimp [mainRoot1, mainRoot2] at h; linear_combination -h
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ratFunc_X_ne_zero) h0
  have h13 : mainRoot1 ≠ mainRoot3 := by
    intro h
    have h0 : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 = 0 := by
      dsimp [mainRoot1, mainRoot3] at h; linear_combination -h
    rw [← RatFunc.algebraMap_X] at h0
    have hm : (((algebraMap ℚ[X] (RatFunc ℚ) X) ^ 2 + 1) ^ 2 : RatFunc ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) ((X ^ 2 + 1) ^ 2) := by simp
    rw [hm] at h0
    have hp := (injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)) _ h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hp
    norm_num at hev
  have h23 : mainRoot2 ≠ mainRoot3 := by
    intro h
    have h0 : ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) ^ 2 = 0 := by
      dsimp [mainRoot2, mainRoot3] at h; linear_combination -h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h0
    exact ratFunc_X_pow_four_sub_one_ne_zero
      (by linear_combination ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * h1)
  exact ⟨h12, h13, h23⟩

/-- Full linear factorization of `mainCurve.toAffine.f` over `RatFunc ℚ`. -/
theorem mainCurve_f_eq_prod :
    mainCurve.toAffine.f =
      (X - C mainRoot1) * (X - C mainRoot2) * (X - C mainRoot3) := by
  change X ^ 3 + C mainCurve.a₂ * X ^ 2 + C mainCurve.a₄ * X + C mainCurve.a₆ = _
  simp only [mainCurve_def, mainCurveOver_a₂, mainCurveOver_a₄, mainCurveOver_a₆,
    mainRoot1_def, mainRoot2_def, mainRoot3_def,
    C_eq_algebraMap, map_neg, map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- Nonsingularity characterization of affine points on `mainCurve`. -/
theorem mainCurve_nonsingular_iff (x y : RatFunc ℚ) :
    mainCurve.toAffine.Nonsingular x y ↔
      y ^ 2 = (x - mainRoot1) * (x - mainRoot2) * (x - mainRoot3) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, mainCurveOver_equation_iff]
  simp only [mainRoot1, mainRoot2, mainRoot3, sub_neg_eq_add]
  constructor <;> intro h <;> linear_combination h

/-- The $2$-torsion point $(-2r^2, 0)$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointNegTwoR2 : mainCurve.toAffine.Point :=
  .some mainRoot1 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring))

theorem mainPointNegTwoR2_def :
    mainPointNegTwoR2 = .some mainRoot1 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring)) := rfl

/-- The $2$-torsion generator $T = (2r^2, 0)$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointTwoR2 : mainCurve.toAffine.Point :=
  .some mainRoot2 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring))

theorem mainPointTwoR2_def :
    mainPointTwoR2 = .some mainRoot2 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring)) := rfl

/-- The $2$-torsion point $(r^4 + 1, 0)$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointR4Add1 : mainCurve.toAffine.Point :=
  .some mainRoot3 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring))

theorem mainPointR4Add1_def :
    mainPointR4Add1 = .some mainRoot3 0 ((mainCurve_nonsingular_iff _ _).mpr (by ring)) := rfl

/-- The $4$-torsion generator $P_4 = (2, 2(r^4 - 1))$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointTwoPos : mainCurve.toAffine.Point :=
  .some 2 (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) ((mainCurve_nonsingular_iff _ _).mpr (by
    dsimp [mainRoot1, mainRoot2, mainRoot3]; ring))

theorem mainPointTwoPos_def :
    mainPointTwoPos = .some 2 (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1))
      ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring)) :=
  rfl

/-- The $4$-torsion point $-P_4 = (2, -2(r^4 - 1))$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointTwoNeg : mainCurve.toAffine.Point :=
  .some 2 (-(2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1))) ((mainCurve_nonsingular_iff _ _).mpr (by
    dsimp [mainRoot1, mainRoot2, mainRoot3]; ring))

theorem mainPointTwoNeg_def :
    mainPointTwoNeg = .some 2 (-(2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)))
      ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring)) :=
  rfl

/-- The $4$-torsion point $T + P_4 = (2r^4, 2r^2(r^4 - 1))$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointTwoR4Pos : mainCurve.toAffine.Point :=
  .some (2 * (RatFunc.X : RatFunc ℚ) ^ 4)
    (2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1))
    ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring))

theorem mainPointTwoR4Pos_def :
    mainPointTwoR4Pos = .some (2 * (RatFunc.X : RatFunc ℚ) ^ 4)
      (2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1))
      ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring)) :=
  rfl

/-- The $4$-torsion point $T - P_4 = (2r^4, -2r^2(r^4 - 1))$ on `mainCurve`. -/
@[expose]
noncomputable def mainPointTwoR4Neg : mainCurve.toAffine.Point :=
  .some (2 * (RatFunc.X : RatFunc ℚ) ^ 4)
    (-(2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)))
    ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring))

theorem mainPointTwoR4Neg_def :
    mainPointTwoR4Neg = .some (2 * (RatFunc.X : RatFunc ℚ) ^ 4)
      (-(2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)))
      ((mainCurve_nonsingular_iff _ _).mpr (by dsimp [mainRoot1, mainRoot2, mainRoot3]; ring)) :=
  rfl

/-- The explicit $8$-element torsion `Finset` of `mainCurve` (`\label{torsion}`, lines 251--252). -/
@[expose]
noncomputable def mainTorsionFinset : Finset mainCurve.toAffine.Point := by
  classical
  exact {0, mainPointNegTwoR2, mainPointTwoR2, mainPointR4Add1,
    mainPointTwoR4Pos, mainPointTwoR4Neg, mainPointTwoPos, mainPointTwoNeg}

theorem coe_mainTorsionFinset :
    (mainTorsionFinset : Set mainCurve.toAffine.Point) =
      {0, mainPointNegTwoR2, mainPointTwoR2, mainPointR4Add1,
        mainPointTwoR4Pos, mainPointTwoR4Neg, mainPointTwoPos, mainPointTwoNeg} := by
  classical
  simp [mainTorsionFinset]

@[simp]
theorem mem_mainTorsionFinset_iff (P : mainCurve.toAffine.Point) :
    P ∈ mainTorsionFinset ↔
      P = 0 ∨ P = mainPointNegTwoR2 ∨ P = mainPointTwoR2 ∨ P = mainPointR4Add1 ∨
        P = mainPointTwoR4Pos ∨ P = mainPointTwoR4Neg ∨ P = mainPointTwoPos ∨
        P = mainPointTwoNeg := by
  rw [← Finset.mem_coe, coe_mainTorsionFinset]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Negation of `mainPointTwoPos`. -/
theorem mainPointTwoPos_neg : -mainPointTwoPos = mainPointTwoNeg := by
  simp [mainPointTwoPos, mainPointTwoNeg, WeierstrassCurve.Affine.Point.neg_some]

/-- Negation of `mainPointTwoR4Pos`. -/
theorem mainPointTwoR4Pos_neg : -mainPointTwoR4Pos = mainPointTwoR4Neg := by
  simp [mainPointTwoR4Pos, mainPointTwoR4Neg, WeierstrassCurve.Affine.Point.neg_some]

/-- `mainPointTwoR2` is $2$-torsion. -/
theorem mainPointTwoR2_two_nsmul [DecidableEq (RatFunc ℚ)] :
    (2 : ℕ) • mainPointTwoR2 = 0 := by
  rw [two_nsmul, mainPointTwoR2, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp

/-- `mainPointR4Add1` is $2$-torsion. -/
theorem mainPointR4Add1_two_nsmul [DecidableEq (RatFunc ℚ)] :
    (2 : ℕ) • mainPointR4Add1 = 0 := by
  rw [two_nsmul, mainPointR4Add1, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp

/-- `mainPointNegTwoR2` is $2$-torsion. -/
theorem mainPointNegTwoR2_two_nsmul [DecidableEq (RatFunc ℚ)] :
    (2 : ℕ) • mainPointNegTwoR2 = 0 := by
  rw [two_nsmul, mainPointNegTwoR2, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp

/-- Doubling `mainPointTwoPos` yields `mainPointR4Add1`. -/
theorem mainPointTwoPos_two_nsmul [DecidableEq (RatFunc ℚ)] :
    (2 : ℕ) • mainPointTwoPos = mainPointR4Add1 := by
  have hy2 : (2 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ≠ 0 :=
    mul_ne_zero two_ne_zero ratFunc_X_pow_four_sub_one_ne_zero
  have hy : (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) : RatFunc ℚ) ≠
      mainCurve.toAffine.negY 2 (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy2 (CharZero.eq_neg_self_iff.mp h)
  rw [two_nsmul, mainPointTwoPos, mainPointR4Add1,
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have h4y : (4 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ≠ 0 :=
    mul_ne_zero (by norm_num) ratFunc_X_pow_four_sub_one_ne_zero
  have hsl : mainCurve.toAffine.slope 2 2 (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1))
      (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) = -2 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [mainCurve, mainCurveOver, WeierstrassCurve.Affine.negY]
    rw [div_eq_iff (fun h0 ↦ h4y (by linear_combination h0))]
    ring
  rw [hsl]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, mainCurve, mainCurveOver,
    mainRoot3]
  constructor <;> ring

/-- `mainPointTwoPos` is killed by $4$. -/
theorem mainPointTwoPos_four_nsmul [DecidableEq (RatFunc ℚ)] :
    (4 : ℕ) • mainPointTwoPos = 0 := by
  calc (4 : ℕ) • mainPointTwoPos = 2 • (2 • mainPointTwoPos) := by rw [← mul_nsmul]
    _ = 2 • mainPointR4Add1 := by rw [mainPointTwoPos_two_nsmul]
    _ = 0 := mainPointR4Add1_two_nsmul

private lemma mainPointTwoR2_add_R4Add1 [DecidableEq (RatFunc ℚ)] :
    mainPointTwoR2 + mainPointR4Add1 = mainPointNegTwoR2 := by
  have hx : mainRoot2 ≠ mainRoot3 := mainRoot_pairwise_ne.2.2
  rw [mainPointTwoR2, mainPointR4Add1, mainPointNegTwoR2,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : mainCurve.toAffine.slope mainRoot2 mainRoot3 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp
  rw [hsl]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, mainCurve, mainCurveOver,
    mainRoot1, mainRoot2, mainRoot3]
  constructor <;> ring

private lemma mainPointTwoR2_add_TwoPos [DecidableEq (RatFunc ℚ)] :
    mainPointTwoR2 + mainPointTwoPos = mainPointTwoR4Pos := by
  have hx : mainRoot2 ≠ (2 : RatFunc ℚ) := by
    intro h
    have h0 : (2 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) = 0 := by
      dsimp [mainRoot2] at h; linear_combination h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by norm_num)
    exact ratFunc_X_pow_four_sub_one_ne_zero
      (by linear_combination ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * h1)
  rw [mainPointTwoR2, mainPointTwoPos, mainPointTwoR4Pos,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hx_sub : mainRoot2 - 2 ≠ 0 := sub_ne_zero.mpr hx
  have hsl : mainCurve.toAffine.slope mainRoot2 2 0 (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) =
      -((RatFunc.X : RatFunc ℚ) ^ 2 + 1) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_iff hx_sub]
    dsimp [mainRoot2]
    ring
  rw [hsl]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, mainCurve, mainCurveOver,
    mainRoot2]
  constructor <;> ring

/-- Explicit group homomorphism
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \to E_r(\mathbb{Q}(r))$ sending
$(a, b) \mapsto a \cdot T + b \cdot P_4$. -/
noncomputable def mainTorsionHom [DecidableEq (RatFunc ℚ)] :
    (ZMod 2 × ZMod 4) →+ mainCurve.toAffine.Point where
  toFun g := g.1.val • mainPointTwoR2 + g.2.val • mainPointTwoPos
  map_zero' := by simp
  map_add' g h := by
    change (g.1 + h.1).val • mainPointTwoR2 + (g.2 + h.2).val • mainPointTwoPos =
      (g.1.val • mainPointTwoR2 + g.2.val • mainPointTwoPos) +
      (h.1.val • mainPointTwoR2 + h.2.val • mainPointTwoPos)
    have h1 : (g.1 + h.1).val • mainPointTwoR2 = (g.1.val + h.1.val) • mainPointTwoR2 := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod (g.1.val + h.1.val) 2]
      rw [add_nsmul, mul_comm 2, mul_smul, mainPointTwoR2_two_nsmul, smul_zero, zero_add]
    have h2 : (g.2 + h.2).val • mainPointTwoPos = (g.2.val + h.2.val) • mainPointTwoPos := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod (g.2.val + h.2.val) 4]
      rw [add_nsmul, mul_comm 4, mul_smul, mainPointTwoPos_four_nsmul, smul_zero, zero_add]
    rw [h1, h2, add_nsmul, add_nsmul]
    abel

/-- Values of `mainTorsionHom` on all $8$ elements of `ZMod 2 × ZMod 4`. -/
theorem mainTorsionHom_values [DecidableEq (RatFunc ℚ)] :
    mainTorsionHom (0, 0) = 0 ∧
    mainTorsionHom (0, 1) = mainPointTwoPos ∧
    mainTorsionHom (0, 2) = mainPointR4Add1 ∧
    mainTorsionHom (0, 3) = mainPointTwoNeg ∧
    mainTorsionHom (1, 0) = mainPointTwoR2 ∧
    mainTorsionHom (1, 1) = mainPointTwoR4Pos ∧
    mainTorsionHom (1, 2) = mainPointNegTwoR2 ∧
    mainTorsionHom (1, 3) = mainPointTwoR4Neg := by
  have h3P : (3 : ℕ) • mainPointTwoPos = mainPointTwoNeg := by
    have h4 := mainPointTwoPos_four_nsmul
    rw [succ_nsmul _ 3] at h4
    rw [← mainPointTwoPos_neg]
    exact eq_neg_of_add_eq_zero_left h4
  have h13 : mainPointTwoR2 + mainPointTwoNeg = mainPointTwoR4Neg := by
    have h := congrArg (- ·) mainPointTwoR2_add_TwoPos
    have hnegT : -mainPointTwoR2 = mainPointTwoR2 := by
      have h2 := mainPointTwoR2_two_nsmul
      rw [two_nsmul] at h2
      exact (eq_neg_of_add_eq_zero_left h2).symm
    rw [neg_add, hnegT, mainPointTwoPos_neg, mainPointTwoR4Pos_neg] at h
    exact h
  refine ⟨map_zero mainTorsionHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℕ) • mainPointTwoR2 + (1 : ℕ) • mainPointTwoPos = mainPointTwoPos
    rw [zero_nsmul, zero_add, one_nsmul]
  · change (0 : ℕ) • mainPointTwoR2 + (2 : ℕ) • mainPointTwoPos = mainPointR4Add1
    rw [zero_nsmul, zero_add, mainPointTwoPos_two_nsmul]
  · change (0 : ℕ) • mainPointTwoR2 + (3 : ℕ) • mainPointTwoPos = mainPointTwoNeg
    rw [zero_nsmul, zero_add, h3P]
  · change (1 : ℕ) • mainPointTwoR2 + (0 : ℕ) • mainPointTwoPos = mainPointTwoR2
    rw [one_nsmul, zero_nsmul, add_zero]
  · change (1 : ℕ) • mainPointTwoR2 + (1 : ℕ) • mainPointTwoPos = mainPointTwoR4Pos
    rw [one_nsmul, one_nsmul, mainPointTwoR2_add_TwoPos]
  · change (1 : ℕ) • mainPointTwoR2 + (2 : ℕ) • mainPointTwoPos = mainPointNegTwoR2
    rw [one_nsmul, mainPointTwoPos_two_nsmul, mainPointTwoR2_add_R4Add1]
  · change (1 : ℕ) • mainPointTwoR2 + (3 : ℕ) • mainPointTwoPos = mainPointTwoR4Neg
    rw [one_nsmul, h3P, h13]

/-- `mainTorsionHom` is injective onto the $8$ distinct torsion points of `mainCurve`. -/
theorem mainTorsionHom_injective [DecidableEq (RatFunc ℚ)] :
    Function.Injective mainTorsionHom := by
  obtain ⟨_, h01, h02, h03, h10, h11, h12, h13⟩ := mainTorsionHom_values
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ heq
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq ⊢
  · rfl
  · erw [h01] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h02] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h03] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h10] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h11] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h12] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · erw [h13] at heq; exact absurd heq (WeierstrassCurve.Affine.Point.some_ne_zero _)

/-- The image of `mainTorsionHom` is `mainTorsionFinset`. -/
theorem range_mainTorsionHom_eq_finset [DecidableEq (RatFunc ℚ)] :
    (Set.range mainTorsionHom) = (mainTorsionFinset : Set mainCurve.toAffine.Point) := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ := mainTorsionHom_values
  ext P
  rw [coe_mainTorsionFinset]
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · erw [h00]; simp
    · erw [h01]; simp
    · erw [h02]; simp
    · erw [h03]; simp
    · erw [h10]; simp
    · erw [h11]; simp
    · erw [h12]; simp
    · erw [h13]; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 0), h00⟩
    · exact ⟨(1, 2), h12⟩
    · exact ⟨(1, 0), h10⟩
    · exact ⟨(0, 2), h02⟩
    · exact ⟨(1, 1), h11⟩
    · exact ⟨(1, 3), h13⟩
    · exact ⟨(0, 1), h01⟩
    · exact ⟨(0, 3), h03⟩

/-! ### Step 1 of Proposition 2: Denominator structure $x = A/D^2, y = B/D^3$ in `ℚ[X]` -/

/-- Denominator structure of affine $\mathbb{Q}(r)$-points on `mainCurve`: every point $(x, y)$
has $x = A / D^2$ and $y = B / D^3$ for polynomials $A, B, D \in \mathbb{Q}[X]$ with $D$ monic and
$\gcd(A, D) = 1$. -/
theorem ratFunc_point_denom_structure {x y : RatFunc ℚ}
    (heq : (mainCurveOver (RatFunc.X : RatFunc ℚ)).toAffine.Equation x y) :
    ∃ A B D : ℚ[X], D.Monic ∧ IsCoprime A D ∧
      x = algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) (D ^ 2) ∧
      y = algebraMap ℚ[X] (RatFunc ℚ) B / algebraMap ℚ[X] (RatFunc ℚ) (D ^ 3) ∧
      B ^ 2 = (A + 2 * X ^ 2 * D ^ 2) * (A - 2 * X ^ 2 * D ^ 2) * (A - (X ^ 4 + 1) * D ^ 2) := by
  rw [mainCurveOver_equation_iff] at heq
  set A := x.num
  set Qx := x.denom
  set B₀ := y.num
  set Qy := y.denom
  have hQx_mon : Qx.Monic := RatFunc.monic_denom x
  have hQy_mon : Qy.Monic := RatFunc.monic_denom y
  have hAQx : IsCoprime A Qx := RatFunc.isCoprime_num_denom x
  have hBQy : IsCoprime B₀ Qy := RatFunc.isCoprime_num_denom y
  have hx_eq : x = algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) Qx :=
    (RatFunc.num_div_denom x).symm
  have hy_eq : y = algebraMap ℚ[X] (RatFunc ℚ) B₀ / algebraMap ℚ[X] (RatFunc ℚ) Qy :=
    (RatFunc.num_div_denom y).symm
  set Pnum : ℚ[X] := (A + 2 * X ^ 2 * Qx) * (A - 2 * X ^ 2 * Qx) * (A - (X ^ 4 + 1) * Qx)
  have hQx_map_ne : algebraMap ℚ[X] (RatFunc ℚ) Qx ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQx_mon.ne_zero
  have hQy_map_ne : algebraMap ℚ[X] (RatFunc ℚ) Qy ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQy_mon.ne_zero
  have hpoly_rat : algebraMap ℚ[X] (RatFunc ℚ) (B₀ ^ 2 * Qx ^ 3) =
      algebraMap ℚ[X] (RatFunc ℚ) (Qy ^ 2 * Pnum) := by
    simp only [Pnum, map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, RatFunc.algebraMap_X]
    rw [hx_eq, hy_eq] at heq
    rw [div_pow, eq_comm] at heq
    have hd1 : (algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) Qx +
        2 * (RatFunc.X : RatFunc ℚ) ^ 2) *
        (algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) Qx -
          2 * (RatFunc.X : RatFunc ℚ) ^ 2) *
        (algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) Qx -
          (RatFunc.X : RatFunc ℚ) ^ 4 - 1) =
        (algebraMap ℚ[X] (RatFunc ℚ) A + 2 * (RatFunc.X : RatFunc ℚ) ^ 2 *
          algebraMap ℚ[X] (RatFunc ℚ) Qx) *
        (algebraMap ℚ[X] (RatFunc ℚ) A - 2 * (RatFunc.X : RatFunc ℚ) ^ 2 *
          algebraMap ℚ[X] (RatFunc ℚ) Qx) *
        (algebraMap ℚ[X] (RatFunc ℚ) A - ((RatFunc.X : RatFunc ℚ) ^ 4 + 1) *
          algebraMap ℚ[X] (RatFunc ℚ) Qx) / (algebraMap ℚ[X] (RatFunc ℚ) Qx) ^ 3 := by field
    rw [hd1, div_eq_div_iff (pow_ne_zero 3 hQx_map_ne) (pow_ne_zero 2 hQy_map_ne)] at heq
    linear_combination -heq
  have hpoly : B₀ ^ 2 * Qx ^ 3 = Qy ^ 2 * Pnum :=
    FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) hpoly_rat
  by_cases hB₀ : B₀ = 0
  · have hPnum0 : Pnum = 0 := by
      have h0 : Qy ^ 2 * Pnum = 0 := by rw [← hpoly, hB₀, zero_pow two_ne_zero, zero_mul]
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hQy_mon.ne_zero)
    have hQx_eq_one : Qx = 1 := by
      have hcopP : IsCoprime Pnum Qx := by
        dsimp only [Pnum]
        have hc1 : IsCoprime (A + Qx * (2 * X ^ 2)) Qx := hAQx.add_mul_left_left _
        have hc2 : IsCoprime (A + Qx * (-(2 * X ^ 2))) Qx := hAQx.add_mul_left_left _
        have hc3 : IsCoprime (A + Qx * (-(X ^ 4 + 1))) Qx := hAQx.add_mul_left_left _
        exact ((by convert hc1 using 1; ring : IsCoprime (A + 2 * X ^ 2 * Qx) Qx).mul_left
          (by convert hc2 using 1; ring)).mul_left (by convert hc3 using 1; ring)
      rw [hPnum0, isCoprime_zero_left] at hcopP
      exact eq_of_monic_of_associated hQx_mon monic_one (associated_one_iff_isUnit.mpr hcopP)
    refine ⟨A, 0, 1, monic_one, isCoprime_one_right, ?_, ?_, ?_⟩
    · rw [hx_eq, hQx_eq_one, one_pow]
    · rw [hy_eq, hB₀]; simp
    · dsimp only [Pnum] at hPnum0
      rw [hQx_eq_one] at hPnum0
      rw [one_pow, zero_pow two_ne_zero]
      exact hPnum0.symm
  · have hcopP : IsCoprime Pnum Qx := by
      dsimp only [Pnum]
      have hc1 : IsCoprime (A + Qx * (2 * X ^ 2)) Qx := hAQx.add_mul_left_left _
      have hc2 : IsCoprime (A + Qx * (-(2 * X ^ 2))) Qx := hAQx.add_mul_left_left _
      have hc3 : IsCoprime (A + Qx * (-(X ^ 4 + 1))) Qx := hAQx.add_mul_left_left _
      exact ((by convert hc1 using 1; ring : IsCoprime (A + 2 * X ^ 2 * Qx) Qx).mul_left
        (by convert hc2 using 1; ring)).mul_left (by convert hc3 using 1; ring)
    have hdvd1 : Qx ^ 3 ∣ Qy ^ 2 :=
      (hcopP.symm.pow_left).dvd_of_dvd_mul_right ⟨B₀ ^ 2, by linear_combination -hpoly⟩
    have hBQy_pow : IsCoprime (Qy ^ 2) (B₀ ^ 2) := (hBQy.symm.pow_left).pow_right
    have hdvd2 : Qy ^ 2 ∣ Qx ^ 3 :=
      hBQy_pow.dvd_of_dvd_mul_left ⟨Pnum, by linear_combination hpoly⟩
    have hQx_eq_Qy2 : Qx ^ 3 = Qy ^ 2 :=
      eq_of_monic_of_associated (hQx_mon.pow 3) (hQy_mon.pow 2) (associated_of_dvd_dvd hdvd1 hdvd2)
    have hQx2_dvd_Qy2 : Qx ^ 2 ∣ Qy ^ 2 := by
      rw [← hQx_eq_Qy2]
      exact ⟨Qx, by ring⟩
    obtain ⟨D₀, hD₀⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp hQx2_dvd_Qy2
    set D := C D₀.leadingCoeff⁻¹ * D₀
    have hD₀_ne : D₀ ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hD₀
      exact hQy_mon.ne_zero hD₀
    have hQy_D : Qy = Qx * D := by
      have hlead : (Qx * D₀).leadingCoeff = 1 := by
        rw [← hD₀]; exact hQy_mon.leadingCoeff
      rw [leadingCoeff_mul, hQx_mon.leadingCoeff, one_mul] at hlead
      dsimp only [D]
      rw [hlead, inv_one, map_one, one_mul, hD₀]
    have hD_mon : D.Monic := by
      have hlead : (Qx * D).leadingCoeff = 1 := by rw [← hQy_D]; exact hQy_mon.leadingCoeff
      rw [leadingCoeff_mul, hQx_mon.leadingCoeff, one_mul] at hlead
      exact hlead
    have hQx_D2 : Qx = D ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hQx_mon.ne_zero)
      calc Qx ^ 2 * Qx = Qx ^ 3 := by ring
        _ = Qy ^ 2 := hQx_eq_Qy2
        _ = (Qx * D) ^ 2 := by rw [hQy_D]
        _ = Qx ^ 2 * D ^ 2 := by ring
    have hQy_D3 : Qy = D ^ 3 := by rw [hQy_D, hQx_D2]; ring
    have hAD : IsCoprime A D :=
      IsCoprime.of_mul_right_left (by rw [← sq, ← hQx_D2]; exact hAQx)
    refine ⟨A, B₀, D, hD_mon, hAD, ?_, ?_, ?_⟩
    · rw [hx_eq, hQx_D2]
    · rw [hy_eq, hQy_D3]
    · apply mul_left_cancel₀ (pow_ne_zero 2 hQy_mon.ne_zero)
      calc Qy ^ 2 * B₀ ^ 2 = B₀ ^ 2 * Qx ^ 3 := by rw [← hQx_eq_Qy2, mul_comm]
        _ = Qy ^ 2 * Pnum := hpoly
        _ = Qy ^ 2 * ((A + 2 * X ^ 2 * D ^ 2) * (A - 2 * X ^ 2 * D ^ 2) *
              (A - (X ^ 4 + 1) * D ^ 2)) := by
            dsimp only [Pnum]
            rw [hQx_D2]

end Papers.arxiv_2604_17018

end

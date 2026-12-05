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

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2604_17018.MainCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Curve and Proposition 3

This module formalizes polynomial Nagell--Lutz integrality over `ℚ(X)` and the elliptic-curve
portion of Section 3 (Proposition 3 and the `.tex:308--311` sign-swap discrepancy) of Alen
Andrašek, *On Regular Higher Power Rational Diophantine Triples* (`arXiv:2604.17018v2`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### General polynomial Nagell--Lutz integrality over `ℚ[X]` and `RatFunc ℚ` -/

/-- Every rational prime cast to `ℚ[X]` is a nonzero constant polynomial, hence squarefree. -/
theorem squarefree_intCast_ratPoly {p : ℕ} (hp : p.Prime) :
    Squarefree ((p : ℤ) : ℚ[X]) := by
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu : IsUnit (C (p : ℚ) : ℚ[X]) := (IsUnit.mk0 (p : ℚ) hp_q).map C
  have hcast : ((p : ℤ) : ℚ[X]) = C (p : ℚ) := by simp
  rw [hcast]
  exact hu.squarefree

/-- **Polynomial Nagell--Lutz over `ℚ(X)`**: for any polynomial Weierstrass model
`W : WeierstrassCurve ℚ[X]`, every nonzero torsion point on `(W.baseChange (RatFunc ℚ))` has
polynomial coordinates `x = algebraMap A`, `y = algebraMap B` with `A, B ∈ ℚ[X]`. -/
theorem poly_ratFunc_coords_of_torsion [DecidableEq (RatFunc ℚ)] (W : WeierstrassCurve ℚ[X])
    {x y : RatFunc ℚ}
    (hns : (W.baseChange (RatFunc ℚ)).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns)) :
    ∃ A B : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) A = x ∧ algebraMap ℚ[X] (RatFunc ℚ) B = y := by
  have hnl := W.isInteger_or_order_two_of_torsion_of_squarefree hns htor
    fun _ p hp _ ↦ squarefree_intCast_ratPoly hp
  rcases hnl with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ | ⟨_, ⟨A₄, hA₄⟩, ⟨B₈, hB₈⟩⟩
  · exact ⟨A, B, hA, hB⟩
  · refine ⟨C (1 / 4 : ℚ) * A₄, C (1 / 8 : ℚ) * B₈, ?_, ?_⟩
    · have hc4 : algebraMap ℚ[X] (RatFunc ℚ) (C (1 / 4 : ℚ)) = (1 / 4 : RatFunc ℚ) := by
        simp [RatFunc.algebraMap_C]
      rw [map_mul, hc4, hA₄]
      ring
    · have hc8 : algebraMap ℚ[X] (RatFunc ℚ) (C (1 / 8 : ℚ)) = (1 / 8 : RatFunc ℚ) := by
        simp [RatFunc.algebraMap_C]
      rw [map_mul, hc8, hB₈]
      ring

/-! ### Section 3: Curve (\ref{s^2-r^2 equation_Weierstrass_form}) and Proposition 3 -/

/-- Quartic reduction (`\label{s^2-r^2 equation_quartic_form}`, lines 268--271): setting
$s = \frac{u^2+1}{u^2-1} r$ makes $a = s^2 - r^2 = \left(\frac{2ur}{u^2-1}\right)^2$ a rational
square and reduces $\frac{s^2 r^2 - 1}{s^2 - r^2} = t^2$ to
$(u^2 + 1)^2 r^4 - (u^2 - 1)^2 = (2 u r t)^2$. -/
theorem firstFamily_quartic_reduction {u r t : ℚ} (hu1 : u ≠ 1) (hun1 : u ≠ -1)
    (hu0 : u ≠ 0) (hr0 : r ≠ 0) :
    let s := (u ^ 2 + 1) / (u ^ 2 - 1) * r
    s ^ 2 - r ^ 2 = (2 * u * r / (u ^ 2 - 1)) ^ 2 ∧
      ((s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 ↔
        (u ^ 2 + 1) ^ 2 * r ^ 4 - (u ^ 2 - 1) ^ 2 = (2 * u * r * t) ^ 2) := by
  intro s
  have hden : u ^ 2 - 1 ≠ 0 := by
    have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hu1) (fun h ↦ hun1 (by linarith))
  have ha_sq : s ^ 2 - r ^ 2 = (2 * u * r / (u ^ 2 - 1)) ^ 2 := by
    dsimp only [s]
    field
  refine ⟨ha_sq, ?_⟩
  have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
    rw [ha_sq]
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hr0) hden)
  rw [div_eq_iff ha_ne]
  have hnum : s ^ 2 * r ^ 2 - 1 =
      ((u ^ 2 + 1) ^ 2 * r ^ 4 - (u ^ 2 - 1) ^ 2) / (u ^ 2 - 1) ^ 2 := by
    dsimp only [s]
    field
  rw [hnum, ha_sq, div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  have hrhs : t ^ 2 * ((2 * u * r) ^ 2 / (u ^ 2 - 1) ^ 2) * (u ^ 2 - 1) ^ 2 =
      (2 * u * r * t) ^ 2 := by
    field_simp [hden]
  rw [hrhs]

/-- The short Weierstrass curve $y^2 = x^3 + 4(u^4 - 1)^2 x$
(`\label{s^2-r^2 equation_Weierstrass_form}`, line 275) over any commutative ring `R`. -/
@[expose]
def firstFamilyCurveOver {R : Type*} [CommRing R] (u : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 4 * (u ^ 4 - 1) ^ 2
  a₆ := 0

instance firstFamilyCurveOver_isCharNeTwoNF {R : Type*} [CommRing R] (u : R) :
    (firstFamilyCurveOver u).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

/-- Polynomial model of $y^2 = x^3 + 4(X^4 - 1)^2 x$ over `ℚ[X]`. -/
@[expose]
noncomputable def firstFamilyPolyCurve : WeierstrassCurve ℚ[X] :=
  firstFamilyCurveOver (X : ℚ[X])

/-- Generic curve $y^2 = x^3 + 4(u^4 - 1)^2 x$ over $\mathbb{Q}(u)$ (`RatFunc ℚ`), defined as the
base change of `firstFamilyPolyCurve`. -/
@[expose]
noncomputable def firstFamilyCurve : WeierstrassCurve (RatFunc ℚ) :=
  firstFamilyPolyCurve.baseChange (RatFunc ℚ)

/-- Base change of `firstFamilyPolyCurve` agrees with `firstFamilyCurveOver RatFunc.X`. -/
theorem firstFamilyCurve_eq_over :
    firstFamilyCurve = firstFamilyCurveOver (RatFunc.X : RatFunc ℚ) := by
  ext <;> simp [firstFamilyCurve, firstFamilyPolyCurve, firstFamilyCurveOver,
    RatFunc.algebraMap_X, map_ofNat]

instance firstFamilyCurve_isCharNeTwoNF : firstFamilyCurve.IsCharNeTwoNF where
  a₁ := by simp [firstFamilyCurve, firstFamilyPolyCurve, firstFamilyCurveOver]
  a₃ := by simp [firstFamilyCurve, firstFamilyPolyCurve, firstFamilyCurveOver]

/-- Discriminant $\Delta = -4096 (u^4 - 1)^6$ of `firstFamilyCurveOver u`. -/
theorem firstFamilyCurveOver_Δ {R : Type*} [CommRing R] (u : R) :
    (firstFamilyCurveOver u).Δ = -4096 * (u ^ 4 - 1) ^ 6 := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [firstFamilyCurveOver]
  ring

/-- `X ^ 4 - 1 ≠ 0` in `ℚ[X]`. -/
theorem ratPoly_X_pow_four_sub_one_ne_zero : (X ^ 4 - 1 : ℚ[X]) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 2) h
  norm_num at hev

/-- `firstFamilyCurve` is an elliptic curve over `RatFunc ℚ`. -/
instance firstFamilyCurve_isElliptic : firstFamilyCurve.IsElliptic := by
  rw [firstFamilyCurve_eq_over]
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [firstFamilyCurveOver_Δ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 ratFunc_X_pow_four_sub_one_ne_zero)

/-- Affine equation of `firstFamilyCurveOver u`. -/
theorem firstFamilyCurveOver_equation_iff {R : Type*} [CommRing R] (u x y : R) :
    (firstFamilyCurveOver u).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 4 * (u ^ 4 - 1) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [firstFamilyCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Step-by-step Weierstrass derivation in the proof of Proposition 3 (lines 280--303):
starting from $r^4 - \alpha^2 = w^2$ with $\alpha = \frac{u^2-1}{u^2+1}$, setting $W = w - r^2$,
$z = W r$, $X = -2 W$, $Z = 4 z$, $x = (u^2+1)^2 X$, and $y = (u^2+1)^3 Z$ yields
$y^2 = x^3 + 4(u^4 - 1)^2 x$, and when $W \neq 0$, recovers $r = \frac{-y}{2x(u^2+1)}$. -/
theorem prop3_weierstrass_derivation {u r w : ℚ}
    (hw : r ^ 4 - ((u ^ 2 - 1) / (u ^ 2 + 1)) ^ 2 = w ^ 2) :
    let W := w - r ^ 2
    let z := W * r
    let X_c := -2 * W
    let Z_c := 4 * z
    let x := (u ^ 2 + 1) ^ 2 * X_c
    let y := (u ^ 2 + 1) ^ 3 * Z_c
    (firstFamilyCurveOver u).toAffine.Equation x y ∧
      (W ≠ 0 → r = -y / (2 * x * (u ^ 2 + 1))) := by
  intro W z X_c Z_c x y
  have hu2_pos : u ^ 2 + 1 ≠ 0 := by positivity
  have hclear : (u ^ 2 + 1) ^ 2 * (r ^ 4 - w ^ 2) = (u ^ 2 - 1) ^ 2 := by
    have h1 : r ^ 4 - w ^ 2 = ((u ^ 2 - 1) / (u ^ 2 + 1)) ^ 2 := by linear_combination hw
    rw [h1, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hu2_pos)]
  refine ⟨(firstFamilyCurveOver_equation_iff u x y).mpr ?_, fun hW ↦ ?_⟩
  · dsimp only [y, x, Z_c, X_c, z, W]
    linear_combination -8 * (u ^ 2 + 1) ^ 4 * (w - r ^ 2) * hclear
  · dsimp only [y, x, Z_c, X_c, z]
    field

/-- Map $r = \frac{-y}{2x(u^2+1)}$ from Proposition 3 (line 278). -/
@[expose]
def firstFamilyMapR {K : Type*} [Field K] (u x y : K) : K :=
  -y / (2 * x * (u ^ 2 + 1))

/-- Map $s = \frac{-y}{2x(u^2-1)}$ from Proposition 3 (line 278). -/
@[expose]
def firstFamilyMapS {K : Type*} [Field K] (u x y : K) : K :=
  -y / (2 * x * (u ^ 2 - 1))

/-- Companion root $t = \frac{x^2 - 4(u^4 - 1)^2}{4 u y}$ satisfying
$\frac{s^2 r^2 - 1}{s^2 - r^2} = t^2$ in Proposition 3. -/
@[expose]
def firstFamilyMapT {K : Type*} [Field K] (u x y : K) : K :=
  (x ^ 2 - 4 * (u ^ 4 - 1) ^ 2) / (4 * u * y)

/-- Third part of Proposition 3 (line 278): any point $(x, y)$ on $y^2 = x^3 + 4(u^4 - 1)^2 x$
over $\mathbb{Q}$ with $u \notin \{0, 1, -1\}$, $x \neq 0$, $y \neq 0$, and nondegenerate $r, s \neq
\pm 1$ produces a regular rational quartic Diophantine triple via
$(r, s) = \left(\frac{-y}{2x(u^2+1)}, \frac{-y}{2x(u^2-1)}\right)$. -/
theorem prop3_point_gives_regular_triple {u x y : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hun1 : u ≠ -1) (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : (firstFamilyCurveOver u).toAffine.Equation x y)
    (hr1 : firstFamilyMapR u x y ≠ 1) (hrn1 : firstFamilyMapR u x y ≠ -1)
    (hs1 : firstFamilyMapS u x y ≠ 1) (hsn1 : firstFamilyMapS u x y ≠ -1) :
    let r := firstFamilyMapR u x y
    let s := firstFamilyMapS u x y
    let t := firstFamilyMapT u x y
    IsRegularQuarticTripleOrdered (regTripleA r s) (regTripleB r t) (regTripleC s t) := by
  intro r s t
  rw [firstFamilyCurveOver_equation_iff] at heq
  have hu2p : u ^ 2 + 1 ≠ 0 := by positivity
  have hu2m : u ^ 2 - 1 ≠ 0 := by
    have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hu1) (fun h ↦ hun1 (by linarith))
  have hsr : s ≠ r := by
    intro h
    have hdiff : s - r = 0 := sub_eq_zero.mpr h
    dsimp only [s, r, firstFamilyMapS, firstFamilyMapR] at hdiff
    have hsimp : -y / (2 * x * (u ^ 2 - 1)) - -y / (2 * x * (u ^ 2 + 1)) =
        -y / (x * (u ^ 2 - 1) * (u ^ 2 + 1)) := by field
    rw [hsimp, div_eq_zero_iff] at hdiff
    rcases hdiff with hy0 | hden0
    · exact hy (neg_eq_zero.mp hy0)
    · exact mul_ne_zero (mul_ne_zero hx hu2m) hu2p hden0
  have hs_negr : s ≠ -r := by
    intro h
    have hsum : s + r = 0 := add_eq_zero_iff_eq_neg.mpr h
    dsimp only [s, r, firstFamilyMapS, firstFamilyMapR] at hsum
    have hsimp : -y / (2 * x * (u ^ 2 - 1)) + -y / (2 * x * (u ^ 2 + 1)) =
        -(u ^ 2 * y) / (x * (u ^ 2 - 1) * (u ^ 2 + 1)) := by field
    rw [hsimp, div_eq_zero_iff] at hsum
    rcases hsum with hnum0 | hden0
    · exact mul_ne_zero (pow_ne_zero 2 hu0) hy (neg_eq_zero.mp hnum0)
    · exact mul_ne_zero (mul_ne_zero hx hu2m) hu2p hden0
  have ht_eq : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 := by
    have ha_eq : s ^ 2 - r ^ 2 =
        u ^ 2 * y ^ 2 / (x ^ 2 * (u ^ 2 - 1) ^ 2 * (u ^ 2 + 1) ^ 2) := by
      dsimp only [s, r, firstFamilyMapS, firstFamilyMapR]
      field
    have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
      rw [ha_eq]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 hy))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hu2m)) (pow_ne_zero 2 hu2p))
    rw [div_eq_iff ha_ne, ha_eq]
    dsimp only [s, r, t, firstFamilyMapS, firstFamilyMapR, firstFamilyMapT]
    have h4uy : 4 * u * y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu0) hy
    have h2xp : 2 * x * (u ^ 2 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hu2p
    have h2xm : 2 * x * (u ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hu2m
    field_simp
    linear_combination 16 * (y ^ 2 + x ^ 3 + 4 * (u ^ 4 - 1) ^ 2 * x) * heq
  exact (prop_abc_definition hr1 hrn1 hs1 hsn1 hsr hs_negr ht_eq).2.2

/-- The $2$-torsion point $(0, 0)$ on `firstFamilyCurve`. -/
@[expose]
noncomputable def firstFamilyZeroTwo : firstFamilyCurve.toAffine.Point :=
  .some 0 0 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff]
    ring)

/-- $(0, 0)$ has exact additive order $2$ on `firstFamilyCurve`. -/
theorem addOrderOf_firstFamilyZeroTwo [DecidableEq (RatFunc ℚ)] :
    addOrderOf firstFamilyZeroTwo = 2 := by
  refine addOrderOf_eq_prime ?_ (by intro h; simp [firstFamilyZeroTwo] at h)
  rw [two_nsmul]
  dsimp [firstFamilyZeroTwo]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; ring)

/-- The point $P = (2(u^2+1)(u-1)^2, 4(u^2+1)^2(u-1)^2)$ on `firstFamilyCurve`
(Proposition 3, line 277). -/
@[expose]
noncomputable def firstFamilyGen : firstFamilyCurve.toAffine.Point :=
  .some (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
    (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
    (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
        firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff]
      ring)

/-- Explicit doubling formula $2P = (4u^2, -4u(u^4+1))$ on `firstFamilyCurve` (line 314). -/
@[expose]
noncomputable def firstFamilyTwoGen : firstFamilyCurve.toAffine.Point :=
  .some (4 * (RatFunc.X : RatFunc ℚ) ^ 2)
    (-4 * (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 4 + 1))
    (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
        firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff]
      ring)

theorem firstFamily_two_nsmul_gen [DecidableEq (RatFunc ℚ)] :
    (2 : ℕ) • firstFamilyGen = firstFamilyTwoGen := by
  have h1 : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have h2 : ((RatFunc.X : RatFunc ℚ) - 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) - 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X - 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hy_ne : (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 *
      ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)) (pow_ne_zero 2 h2)
  have hy_not_neg :
      (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) ≠
        firstFamilyCurve.toAffine.negY
          (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
          (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy_ne (by linear_combination h / 2)
  rw [two_nsmul]
  dsimp only [firstFamilyGen]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg]
  dsimp only [firstFamilyTwoGen]
  have hsl : firstFamilyCurve.toAffine.slope
      (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
      (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
      (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2)
      (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) =
      2 * (RatFunc.X : RatFunc ℚ) ^ 2 - 2 * (RatFunc.X : RatFunc ℚ) + 2 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, firstFamilyCurve_eq_over]
    simp only [firstFamilyCurveOver]
    field
  rw [WeierstrassCurve.Affine.Point.some.injEq, hsl, firstFamilyCurve_eq_over]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, firstFamilyCurveOver]
  exact ⟨by ring, by ring⟩

/-- Explicit addition $P + (0, 0) = (2(u^2+1)(u+1)^2, -4(u^2+1)^2(u+1)^2)$ on `firstFamilyCurve`
(Section 3, line 311). -/
theorem firstFamily_gen_add_zeroTwo [DecidableEq (RatFunc ℚ)] :
    firstFamilyGen + firstFamilyZeroTwo =
      .some (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) + 1) ^ 2)
        (-4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) + 1) ^ 2)
        (by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
            firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff]
          ring) := by
  have h1 : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have h2 : ((RatFunc.X : RatFunc ℚ) - 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) - 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X - 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hx_ne : 2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero 2 h2)
  dsimp only [firstFamilyGen, firstFamilyZeroTwo]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
  have hsl : firstFamilyCurve.toAffine.slope
      (2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) 0
      (4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) 0 =
      2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, div_eq_iff (sub_ne_zero.mpr hx_ne)]
    ring
  rw [WeierstrassCurve.Affine.Point.some.injEq, hsl, firstFamilyCurve_eq_over]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, firstFamilyCurveOver]
  exact ⟨by ring, by ring⟩

/-- $P = (2(u^2+1)(u-1)^2, 4(u^2+1)^2(u-1)^2)$ has infinite order in
`firstFamilyCurve.toAffine.Point` (Proposition 3, line 277). -/
theorem firstFamilyGen_infinite_order [DecidableEq (RatFunc ℚ)] :
    ¬ IsOfFinAddOrder firstFamilyGen := by
  intro htor
  have htor4 : IsOfFinAddOrder ((4 : ℕ) • firstFamilyGen) := htor.nsmul
  have h4_eq : (4 : ℕ) • firstFamilyGen = (2 : ℕ) • firstFamilyTwoGen := by
    rw [← firstFamily_two_nsmul_gen, ← mul_smul]; rfl
  rw [h4_eq] at htor4
  set y₂ : RatFunc ℚ := -4 * (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 4 + 1)
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX4 : ((RatFunc.X : RatFunc ℚ) ^ 4 + 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) ^ 4 + 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 4 + 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hy₂_ne : y₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hX) hX4
  have hy₂_not_neg : y₂ ≠ firstFamilyCurve.toAffine.negY (4 * (RatFunc.X : RatFunc ℚ) ^ 2) y₂ := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy₂_ne (by linear_combination h / 2)
  rw [two_nsmul] at htor4
  dsimp only [firstFamilyTwoGen] at htor4
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₂_not_neg] at htor4
  obtain ⟨A, _, hA, _⟩ := poly_ratFunc_coords_of_torsion firstFamilyPolyCurve _ htor4
  have hx4 : firstFamilyCurve.toAffine.addX (4 * (RatFunc.X : RatFunc ℚ) ^ 2)
      (4 * (RatFunc.X : RatFunc ℚ) ^ 2)
      (firstFamilyCurve.toAffine.slope (4 * (RatFunc.X : RatFunc ℚ) ^ 2)
        (4 * (RatFunc.X : RatFunc ℚ) ^ 2) y₂ y₂) =
      algebraMap ℚ[X] (RatFunc ℚ) ((X ^ 8 - 6 * X ^ 4 + 1) ^ 2) /
        algebraMap ℚ[X] (RatFunc ℚ) (4 * X ^ 2 * (X ^ 4 + 1) ^ 2) := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₂_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, firstFamilyCurve_eq_over]
    simp only [firstFamilyCurveOver, y₂, map_mul, map_ofNat, map_pow, map_sub, map_add,
      map_one, RatFunc.algebraMap_X]
    field
  rw [hx4] at hA
  have hden_ne : (4 * X ^ 2 * (X ^ 4 + 1) ^ 2 : ℚ[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 X_ne_zero)) (pow_ne_zero 2 ?_)
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hmul : algebraMap ℚ[X] (RatFunc ℚ) (A * (4 * X ^ 2 * (X ^ 4 + 1) ^ 2)) =
      algebraMap ℚ[X] (RatFunc ℚ) ((X ^ 8 - 6 * X ^ 4 + 1) ^ 2) := by
    rw [map_mul, hA, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hden_ne)]
  have hpoly := IsFractionRing.injective ℚ[X] (RatFunc ℚ) hmul
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp at hev

/-! #### Torsion subgroup of `firstFamilyCurve` over `ℚ(u)` -/

private lemma firstFamily_eq_zeroTwo_of_two_nsmul_eq_zero [DecidableEq (RatFunc ℚ)]
    {P : firstFamilyCurve.toAffine.Point}
    (hP : P ≠ 0) (h2 : (2 : ℕ) • P = 0) : P = firstFamilyZeroTwo := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hns =>
    have hy0 : y = 0 := by
      by_contra hy_ne
      have hy_not_neg : y ≠ firstFamilyCurve.toAffine.negY x y := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
        intro h
        exact hy_ne (by linear_combination h / 2)
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg] at h2
      simp at h2
    have htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by positivity, h2⟩
    obtain ⟨A, _, hA, _⟩ := poly_ratFunc_coords_of_torsion firstFamilyPolyCurve hns htor
    have heq := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns
    rw [firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff, hy0, ← hA] at heq
    have hmap : algebraMap ℚ[X] (RatFunc ℚ) 0 =
        algebraMap ℚ[X] (RatFunc ℚ) (A * (A ^ 2 + 4 * (X ^ 4 - 1) ^ 2)) := by
      simp only [map_zero, map_mul, map_add, map_pow, map_ofNat, map_sub, map_one,
        RatFunc.algebraMap_X]
      linear_combination heq
    have hpoly : A * (A ^ 2 + 4 * (X ^ 4 - 1) ^ 2) = 0 :=
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hmap).symm
    rcases mul_eq_zero.mp hpoly with rfl | hquad
    · simp [firstFamilyZeroTwo, ← hA, hy0]
    · exfalso
      have hev := congrArg (Polynomial.eval 2) hquad
      simp at hev
      nlinarith [sq_nonneg (A.eval 2)]

private lemma firstFamily_no_order_four [DecidableEq (RatFunc ℚ)]
    {Q : firstFamilyCurve.toAffine.Point} :
    addOrderOf Q ≠ 4 := by
  intro hord
  have htor : IsOfFinAddOrder Q := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨(4 : ℕ), by norm_num, hord ▸ addOrderOf_nsmul_eq_zero Q⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hord; omega
  have h2Q_ord : addOrderOf ((2 : ℕ) • Q) = 2 := by
    rw [addOrderOf_nsmul' Q (by norm_num : (2 : ℕ) ≠ 0), hord]
    norm_num
  have h2Q_ne : (2 : ℕ) • Q ≠ 0 := fun h0 ↦ by simp [h0] at h2Q_ord
  have h4Q : (2 : ℕ) • ((2 : ℕ) • Q) = 0 := by
    nth_rw 1 [← h2Q_ord]
    exact addOrderOf_nsmul_eq_zero ((2 : ℕ) • Q)
  have h2Q_eq : (2 : ℕ) • Q = firstFamilyZeroTwo :=
    firstFamily_eq_zeroTwo_of_two_nsmul_eq_zero h2Q_ne h4Q
  cases Q with
  | zero => exact hQ_ne rfl
  | some x y hns =>
    obtain ⟨A, B, hA, hB⟩ := poly_ratFunc_coords_of_torsion firstFamilyPolyCurve hns htor
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h20 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns = 0 := by
        rw [two_nsmul]
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
          rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, hy0]; ring)
      exact h2Q_ne h20
    have hy_not_neg : y ≠ firstFamilyCurve.toAffine.negY x y := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      intro h
      exact hy_ne (by linear_combination h / 2)
    have hx2_zero : firstFamilyCurve.toAffine.addX x x (firstFamilyCurve.toAffine.slope x x y y) =
        0 := by
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg] at h2Q_eq
      dsimp [firstFamilyZeroTwo] at h2Q_eq
      exact (WeierstrassCurve.Affine.Point.some.inj h2Q_eq).1
    have heq := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns
    rw [firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff] at heq
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, WeierstrassCurve.Affine.addX,
      firstFamilyCurve_eq_over] at hx2_zero
    simp only [firstFamilyCurveOver] at hx2_zero
    have hx_id : (x ^ 2 - 4 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2) ^ 2 = 0 := by
      have h2y : (2 : RatFunc ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy_ne
      have hclear : (3 * x ^ 2 + 4 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2) ^ 2 -
          2 * x * (2 * y) ^ 2 = 0 := by
        have h1 := congrArg (· * (2 * y) ^ 2) hx2_zero
        field_simp [h2y] at h1
        linear_combination h1
      linear_combination hclear + 8 * x * heq
    have hmap_sq : algebraMap ℚ[X] (RatFunc ℚ) ((A ^ 2 - 4 * (X ^ 4 - 1) ^ 2) ^ 2) = 0 := by
      simp only [map_pow, map_sub, map_mul, map_ofNat, map_one, RatFunc.algebraMap_X, hA]
      exact hx_id
    have hpoly_sq : (A ^ 2 - 4 * (X ^ 4 - 1) ^ 2) ^ 2 = 0 :=
      IsFractionRing.injective ℚ[X] (RatFunc ℚ) (hmap_sq.trans (map_zero _).symm)
    have hA_sq : A ^ 2 = (2 * (X ^ 4 - 1)) ^ 2 := by
      have h0 := sq_eq_zero_iff.mp hpoly_sq
      linear_combination h0
    have hB_poly : B ^ 2 = A ^ 3 + 4 * (X ^ 4 - 1) ^ 2 * A := by
      apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
      simp only [map_pow, map_add, map_mul, map_ofNat, map_sub, map_one, RatFunc.algebraMap_X,
        hA, hB]
      exact heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hA_sq with rfl | rfl
    · have hev := congrArg (Polynomial.eval 0) hB_poly
      simp at hev
      nlinarith [sq_nonneg (B.eval 0)]
    · have hev := congrArg (Polynomial.eval 2) hB_poly
      simp at hev
      nlinarith [sq_nonneg (B.eval 2)]

private def specCurveZeroInt : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 4
  a₆ := 0

private def specCurveZeroRat : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 4
  a₆ := 0

private lemma specCurveZeroRat_eq :
    specCurveZeroInt.baseChange ℚ = specCurveZeroRat := by
  ext <;> simp [specCurveZeroInt, specCurveZeroRat]

private instance specCurveZeroInt_isCharNeTwoNF : specCurveZeroInt.IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

private instance specCurveZeroRat_isCharNeTwoNF :
    (specCurveZeroInt.baseChange ℚ).IsCharNeTwoNF where
  a₁ := by simp [specCurveZeroInt]
  a₃ := by simp [specCurveZeroInt]

private instance specCurveZeroRat_isElliptic : (specCurveZeroInt.baseChange ℚ).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp [specCurveZeroInt]

private lemma firstFamily_no_odd_prime_order [DecidableEq (RatFunc ℚ)]
    {Q₀ : firstFamilyCurve.toAffine.Point} {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) : addOrderOf Q₀ ≠ p := by
  intro hord
  have hp_ge3 : 3 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    have := hp.two_le
    omega
  let Q : ℕ → firstFamilyCurve.toAffine.Point := fun k ↦ (2 ^ k : ℕ) • Q₀
  have hQ_ord : ∀ k, addOrderOf (Q k) = p := by
    intro k
    dsimp [Q]
    rw [addOrderOf_nsmul' Q₀ (by positivity), hord]
    have hcop : Nat.Coprime (2 ^ k) p :=
      (Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat))
    rw [hcop.symm.gcd_eq_one, Nat.div_one]
  have hQ_ne : ∀ k, Q k ≠ 0 := fun k h0 ↦ by
    have := hQ_ord k; rw [h0, addOrderOf_zero] at this; omega
  have hQ_tor : ∀ k, IsOfFinAddOrder (Q k) := fun k ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, (hQ_ord k) ▸ addOrderOf_nsmul_eq_zero (Q k)⟩
  have hQ_step : ∀ k, (2 : ℕ) • Q k = Q (k + 1) := fun k ↦ by
    dsimp [Q]
    rw [← mul_smul, pow_succ']
  have hQ_poly : ∀ k, ∃ A B : ℚ[X],
      (Q k).xCoord = algebraMap ℚ[X] (RatFunc ℚ) A ∧
      B ≠ 0 ∧ B ^ 2 = A ^ 3 + 4 * (X ^ 4 - 1) ^ 2 * A ∧
      ∃ hns, Q k = .some (algebraMap ℚ[X] (RatFunc ℚ) A) (algebraMap ℚ[X] (RatFunc ℚ) B) hns := by
    intro k
    cases hQk : Q k with
    | zero => exact absurd hQk (hQ_ne k)
    | some x y hns =>
      have htor_k : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns) :=
        hQk ▸ hQ_tor k
      obtain ⟨A, B, hA, hB⟩ := poly_ratFunc_coords_of_torsion firstFamilyPolyCurve hns htor_k
      have hy_ne : y ≠ 0 := by
        intro hy0
        have h20 : (2 : ℕ) • Q k = 0 := by
          rw [hQk, two_nsmul]
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
            rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, hy0]; ring)
        exact hQ_ne (k + 1) (by rw [← hQ_step k, h20])
      have hB_ne : B ≠ 0 := fun h0 ↦ hy_ne (by rw [← hB, h0, map_zero])
      have heq := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns
      rw [firstFamilyCurve_eq_over, firstFamilyCurveOver_equation_iff, ← hA, ← hB] at heq
      have hB_sq : B ^ 2 = A ^ 3 + 4 * (X ^ 4 - 1) ^ 2 * A := by
        apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
        simp only [map_pow, map_add, map_mul, map_ofNat, map_sub, map_one, RatFunc.algebraMap_X]
        exact heq
      refine ⟨A, B, ?_, hB_ne, hB_sq, ?_⟩
      · rw [WeierstrassCurve.Affine.Point.xCoord_some, hA]
      · refine ⟨by rw [hA, hB]; exact hns, ?_⟩
        simp [hA, hB]
  choose A B hA_xc hB_ne hB_sq hQ_some using hQ_poly
  have hA_step : ∀ k, A (k + 1) * (4 * B k ^ 2) = (A k ^ 2 - 4 * (X ^ 4 - 1) ^ 2) ^ 2 := by
    intro k
    obtain ⟨hns_k, hQk_eq⟩ := hQ_some k
    have hy_ne : algebraMap ℚ[X] (RatFunc ℚ) (B k) ≠ 0 := RatFunc.algebraMap_ne_zero (hB_ne k)
    have hy_not_neg : algebraMap ℚ[X] (RatFunc ℚ) (B k) ≠
        firstFamilyCurve.toAffine.negY (algebraMap ℚ[X] (RatFunc ℚ) (A k))
          (algebraMap ℚ[X] (RatFunc ℚ) (B k)) := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      intro h
      exact hy_ne (by linear_combination h / 2)
    have hxc : (Q (k + 1)).xCoord =
        firstFamilyCurve.toAffine.addX (algebraMap ℚ[X] (RatFunc ℚ) (A k))
          (algebraMap ℚ[X] (RatFunc ℚ) (A k))
          (firstFamilyCurve.toAffine.slope (algebraMap ℚ[X] (RatFunc ℚ) (A k))
            (algebraMap ℚ[X] (RatFunc ℚ) (A k))
            (algebraMap ℚ[X] (RatFunc ℚ) (B k))
            (algebraMap ℚ[X] (RatFunc ℚ) (B k))) := by
      rw [← hQ_step k, hQk_eq, two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg,
        WeierstrassCurve.Affine.Point.xCoord_some]
    rw [hA_xc (k + 1), WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, WeierstrassCurve.Affine.addX,
      firstFamilyCurve_eq_over] at hxc
    simp only [firstFamilyCurveOver] at hxc
    have h2y : 2 * algebraMap ℚ[X] (RatFunc ℚ) (B k) ≠ 0 := mul_ne_zero two_ne_zero hy_ne
    have hclear := congrArg (· * (2 * algebraMap ℚ[X] (RatFunc ℚ) (B k)) ^ 2) hxc
    field_simp [h2y] at hclear
    have heq_rf : (algebraMap ℚ[X] (RatFunc ℚ) (B k)) ^ 2 =
        (algebraMap ℚ[X] (RatFunc ℚ) (A k)) ^ 3 +
          4 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2 * algebraMap ℚ[X] (RatFunc ℚ) (A k) := by
      have hm := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (hB_sq k)
      simpa [RatFunc.algebraMap_X, map_ofNat] using hm
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    simp only [map_mul, map_ofNat, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
    linear_combination hclear - 8 * algebraMap ℚ[X] (RatFunc ℚ) (A k) * heq_rf
  let a : ℕ → ℚ := fun k ↦ (A k).eval 0
  let b : ℕ → ℚ := fun k ↦ (B k).eval 0
  have hb_sq : ∀ k, b k ^ 2 = a k ^ 3 + 4 * a k := by
    intro k
    have hev := congrArg (Polynomial.eval 0) (hB_sq k)
    dsimp [a, b]
    simpa using hev
  have ha_step : ∀ k, a (k + 1) * (4 * b k ^ 2) = (a k ^ 2 - 4) ^ 2 := by
    intro k
    have hev := congrArg (Polynomial.eval 0) (hA_step k)
    dsimp [a, b]
    simpa using hev
  have hb_ne : ∀ k, b k ≠ 0 := by
    intro k hb0
    have hs := ha_step k
    rw [hb0] at hs
    have ha2 : a k ^ 2 = 2 ^ 2 := by
      have h0 : (a k ^ 2 - 4) ^ 2 = 0 := by linear_combination -hs
      linear_combination sq_eq_zero_iff.mp h0
    have hbs := hb_sq k
    rw [hb0] at hbs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha_pos | ha_neg
    · rw [ha_pos] at hbs; norm_num at hbs
    · rw [ha_neg] at hbs; norm_num at hbs
  have hns0 : ∀ k, (specCurveZeroInt.baseChange ℚ).toAffine.Nonsingular (a k) (b k) := by
    intro k
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, specCurveZeroRat_eq,
      WeierstrassCurve.Affine.equation_iff]
    simp only [specCurveZeroRat]
    linear_combination hb_sq k
  let P₀ : ℕ → (specCurveZeroInt.baseChange ℚ).toAffine.Point :=
    fun k ↦ .some (a k) (b k) (hns0 k)
  have hP0_step : ∀ k, (2 : ℕ) • P₀ k = P₀ (k + 1) ∨ (2 : ℕ) • P₀ k = -P₀ (k + 1) := by
    intro k
    have hy_not_neg : b k ≠ (specCurveZeroInt.baseChange ℚ).toAffine.negY (a k) (b k) := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      intro h
      exact hb_ne k (by linear_combination h / 2)
    have h2_raw := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns0 k) hy_not_neg
    set x' := (specCurveZeroInt.baseChange ℚ).toAffine.addX (a k) (a k)
      ((specCurveZeroInt.baseChange ℚ).toAffine.slope (a k) (a k) (b k) (b k))
    set y' := (specCurveZeroInt.baseChange ℚ).toAffine.addY (a k) (a k) (b k)
      ((specCurveZeroInt.baseChange ℚ).toAffine.slope (a k) (a k) (b k) (b k))
    have hx'_eq : x' = a (k + 1) := by
      dsimp only [x']
      rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
        WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      have ha1_z : (specCurveZeroInt.baseChange ℚ).a₁ = 0 := by simp [specCurveZeroInt]
      have ha2_z : (specCurveZeroInt.baseChange ℚ).a₂ = 0 := by simp [specCurveZeroInt]
      have ha4_z : (specCurveZeroInt.baseChange ℚ).a₄ = 4 := by simp [specCurveZeroInt]
      change ((3 * a k ^ 2 + 2 * (specCurveZeroInt.baseChange ℚ).a₂ * a k +
          (specCurveZeroInt.baseChange ℚ).a₄ - (specCurveZeroInt.baseChange ℚ).a₁ * b k) /
          (b k - -b k)) ^ 2 +
          (specCurveZeroInt.baseChange ℚ).a₁ *
            ((3 * a k ^ 2 + 2 * (specCurveZeroInt.baseChange ℚ).a₂ * a k +
              (specCurveZeroInt.baseChange ℚ).a₄ - (specCurveZeroInt.baseChange ℚ).a₁ * b k) /
              (b k - -b k)) -
          (specCurveZeroInt.baseChange ℚ).a₂ - a k - a k = a (k + 1)
      rw [ha1_z, ha2_z, ha4_z]
      have h4b : 4 * b k ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hb_ne k))
      apply mul_right_cancel₀ h4b
      have hlhs : (((3 * a k ^ 2 + 2 * 0 * a k + 4 - 0 * b k) / (b k - -b k)) ^ 2 +
          0 * ((3 * a k ^ 2 + 2 * 0 * a k + 4 - 0 * b k) / (b k - -b k)) - 0 - a k - a k) *
          (4 * b k ^ 2) =
          (3 * a k ^ 2 + 4) ^ 2 - 8 * a k * b k ^ 2 := by
        have hbk := hb_ne k
        field
      rw [hlhs, ha_step k]
      linear_combination -8 * a k * hb_sq k
    have hy'_sq : y' ^ 2 = b (k + 1) ^ 2 := by
      have h2_eq := (two_nsmul (P₀ k)).trans h2_raw
      cases h2_pt : (2 : ℕ) • P₀ k with
      | zero =>
        rw [h2_pt] at h2_eq
        simp at h2_eq
      | some x₂ y₂ hns₂ =>
        rw [h2_pt] at h2_eq
        obtain ⟨hx2, hy2⟩ := WeierstrassCurve.Affine.Point.some.inj h2_eq
        have hx2' : x₂ = x' := hx2
        have hy2' : y₂ = y' := hy2
        rw [hx2', hy2'] at hns₂
        have heq' := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns₂
        rw [specCurveZeroRat_eq, WeierstrassCurve.Affine.equation_iff] at heq'
        simp only [specCurveZeroRat] at heq'
        rw [hx'_eq] at heq'
        linear_combination heq' - hb_sq (k + 1)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy'_sq with hy_pos | hy_neg
    · left
      dsimp [P₀]
      rw [two_nsmul, h2_raw, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx'_eq, hy_pos⟩
    · right
      dsimp [P₀]
      rw [two_nsmul, h2_raw, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨hx'_eq, ?_⟩
      change y' = -b (k + 1) - (specCurveZeroInt.baseChange ℚ).toAffine.a₁ * a (k + 1) -
        (specCurveZeroInt.baseChange ℚ).toAffine.a₃
      rw [hy_neg]
      simp [specCurveZeroInt]
  have hP0_pow : ∀ m, (2 ^ m : ℕ) • P₀ 0 = P₀ m ∨ (2 ^ m : ℕ) • P₀ 0 = -P₀ m := by
    intro m
    induction m with
    | zero => left; simp
    | succ m ih =>
      have hmul : (2 ^ (m + 1) : ℕ) • P₀ 0 = (2 : ℕ) • ((2 ^ m : ℕ) • P₀ 0) := by
        rw [← mul_smul, pow_succ']
      rw [hmul]
      rcases ih with hm_pos | hm_neg
      · rw [hm_pos]; exact hP0_step m
      · rw [hm_neg, smul_neg]
        rcases hP0_step m with hs_pos | hs_neg
        · right; rw [hs_pos]
        · left; rw [hs_neg, neg_neg]
  -- Pigeonhole on (2^k % p) ∈ Fin p for k ∈ Fin (p + 1)
  let f : Fin (p + 1) → Fin p := fun k ↦ ⟨2 ^ (k : ℕ) % p, Nat.mod_lt _ hp.pos⟩
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hfij.symm (Nat.lt_of_le_of_ne (le_of_not_gt hlt)
      (fun h ↦ hij (Fin.ext h.symm)))
  have hmod : 2 ^ (i : ℕ) % p = 2 ^ (j : ℕ) % p := congrArg Fin.val hfij
  set m := 2 * ((j : ℕ) - (i : ℕ))
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  have hQm_eq_Q0 : Q m = Q 0 := by
    have hdvd_diff : p ∣ 2 ^ (j : ℕ) - 2 ^ (i : ℕ) := by
      have hle_pow : 2 ^ (i : ℕ) ≤ 2 ^ (j : ℕ) :=
        Nat.pow_le_pow_right (by positivity) hlt.le
      rw [← Nat.modEq_iff_dvd' hle_pow]
      exact hmod
    have hfac_pow : 2 ^ (j : ℕ) - 2 ^ (i : ℕ) = 2 ^ (i : ℕ) * (2 ^ ((j : ℕ) - (i : ℕ)) - 1) := by
      have hj_eq : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
      nth_rw 1 [hj_eq]
      rw [pow_add, Nat.mul_sub_one]
    rw [hfac_pow] at hdvd_diff
    have hcop_i : Nat.Coprime p (2 ^ (i : ℕ)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm.pow_right _
    have hdvd1 : p ∣ 2 ^ ((j : ℕ) - (i : ℕ)) - 1 := hcop_i.dvd_of_dvd_mul_left hdvd_diff
    have hdvd_m : p ∣ 2 ^ m - 1 := by
      set d := (j : ℕ) - (i : ℕ)
      have hm_pow : 2 ^ m - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
        have hm_sq : 2 ^ m = (2 ^ d) ^ 2 := by
          dsimp [m, d]
          rw [mul_comm 2 d, pow_mul]
        rw [hm_sq]
        have hpos_d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num : 0 < 2)
        have hpos_sq : 1 ≤ (2 ^ d) ^ 2 := by nlinarith
        zify [hpos_d, hpos_sq]
        ring
      rw [hm_pow]
      exact dvd_mul_of_dvd_left hdvd1 _
    obtain ⟨q, hq⟩ := hdvd_m
    have h2m_eq : 2 ^ m = p * q + 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num : 0 < 2)
      omega
    have hpQ0 : p • Q₀ = 0 := hord ▸ addOrderOf_nsmul_eq_zero Q₀
    dsimp [Q]
    rw [h2m_eq, add_smul, one_smul, mul_comm p q, mul_smul, hpQ0, smul_zero, zero_add]
  have hA_eq : A m = A 0 := by
    have hxc : algebraMap ℚ[X] (RatFunc ℚ) (A m) = algebraMap ℚ[X] (RatFunc ℚ) (A 0) := by
      rw [← hA_xc m, ← hA_xc 0, hQm_eq_Q0]
    exact IsFractionRing.injective ℚ[X] (RatFunc ℚ) hxc
  have hB_eq : B m = B 0 := by
    obtain ⟨_, hQm_s⟩ := hQ_some m
    obtain ⟨_, hQ0_s⟩ := hQ_some 0
    rw [hQm_eq_Q0, hQ0_s] at hQm_s
    have hyc := (WeierstrassCurve.Affine.Point.some.inj hQm_s).2
    exact IsFractionRing.injective ℚ[X] (RatFunc ℚ) hyc.symm
  have hPm_eq : P₀ m = P₀ 0 := by
    dsimp [P₀, a, b]
    simp [hA_eq, hB_eq]
  have hP0_tor : IsOfFinAddOrder (P₀ 0) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rcases hP0_pow m with hpos | hneg
    · refine ⟨(2 ^ m - 1 : ℕ), ?_, ?_⟩
      · have : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm_ge2
        omega
      · rw [hPm_eq] at hpos
        have hpos1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num : 0 < 2)
        have hsplit : (2 ^ m : ℕ) • P₀ 0 = (2 ^ m - 1 : ℕ) • P₀ 0 + P₀ 0 := by
          calc (2 ^ m : ℕ) • P₀ 0 = ((2 ^ m - 1) + 1 : ℕ) • P₀ 0 := by
                rw [Nat.sub_add_cancel hpos1]
            _ = (2 ^ m - 1 : ℕ) • P₀ 0 + P₀ 0 := by rw [add_smul, one_smul]
        rw [hsplit] at hpos
        exact add_right_cancel (hpos.trans (zero_add _).symm)
    · refine ⟨(2 ^ m + 1 : ℕ), Nat.succ_pos _, ?_⟩
      rw [hPm_eq] at hneg
      rw [add_smul, one_smul, hneg, neg_add_cancel]
  have hP1_tor : IsOfFinAddOrder (P₀ 1) := by
    rcases hP0_step 0 with hs_pos | hs_neg
    · rw [← hs_pos]; exact hP0_tor.nsmul
    · change (2 : ℕ) • P₀ 0 = -P₀ 1 at hs_neg
      have hneg_eq : P₀ 1 = -((2 : ℕ) • P₀ 0) := by rw [hs_neg, neg_neg]
      rw [hneg_eq]
      exact hP0_tor.nsmul.neg
  have hord0_ne2 : addOrderOf (P₀ 0) ≠ 2 := by
    intro h2
    have h2z : (2 : ℕ) • P₀ 0 = 0 := h2 ▸ addOrderOf_nsmul_eq_zero (P₀ 0)
    rcases hP0_step 0 with hs | hs <;> rw [h2z] at hs
    · simp [P₀] at hs
    · have := neg_eq_zero.mp hs.symm; simp [P₀] at this
  have hord1_ne2 : addOrderOf (P₀ 1) ≠ 2 := by
    intro h2
    have h2z : (2 : ℕ) • P₀ 1 = 0 := h2 ▸ addOrderOf_nsmul_eq_zero (P₀ 1)
    rcases hP0_step 1 with hs | hs <;> rw [h2z] at hs
    · simp [P₀] at hs
    · have := neg_eq_zero.mp hs.symm; simp [P₀] at this
  have hnl0 :=
    (WeierstrassCurve.isInteger_or_order_two_of_torsion_rat (hns0 0) hP0_tor).resolve_right
      fun h ↦ hord0_ne2 h.1
  have hnl1 :=
    (WeierstrassCurve.isInteger_or_order_two_of_torsion_rat (hns0 1) hP1_tor).resolve_right
      fun h ↦ hord1_ne2 h.1
  obtain ⟨z₀, hz₀⟩ := hnl0.1
  obtain ⟨z₁, hz₁⟩ := hnl1.1
  have ha0_eq : a 0 = (z₀ : ℚ) := hz₀.symm
  have ha1_eq : a 1 = (z₁ : ℚ) := hz₁.symm
  have hz₀_pos : 0 < z₀ := by
    have hb0_pos : 0 < b 0 ^ 2 := sq_pos_of_ne_zero (hb_ne 0)
    rw [hb_sq 0, ha0_eq] at hb0_pos
    have hfac : (z₀ : ℚ) ^ 3 + 4 * (z₀ : ℚ) = (z₀ : ℚ) * ((z₀ : ℚ) ^ 2 + 4) := by ring
    rw [hfac] at hb0_pos
    have hq_pos : (0 : ℚ) < (z₀ : ℚ) := pos_of_mul_pos_left hb0_pos (by positivity)
    exact_mod_cast hq_pos
  have hz₁_ne0 : z₁ ≠ 0 := by
    intro hz10
    have ha1_0 : a 1 = 0 := by rw [ha1_eq, hz10, Int.cast_zero]
    have hb1_0 : b 1 ^ 2 = 0 := by rw [hb_sq 1, ha1_0]; ring
    exact hb_ne 1 (sq_eq_zero_iff.mp hb1_0)
  have hz_step_q : (z₁ : ℚ) * (4 * (z₀ : ℚ) * ((z₀ : ℚ) ^ 2 + 4)) = ((z₀ : ℚ) ^ 2 - 4) ^ 2 := by
    have hs := ha_step 0
    rw [hb_sq 0, ha0_eq, ha1_eq] at hs
    linear_combination hs
  have hz_step : z₁ * (4 * z₀ * (z₀ ^ 2 + 4)) = (z₀ ^ 2 - 4) ^ 2 := by exact_mod_cast hz_step_q
  have hz₀_dvd_16 : z₀ ∣ 16 := by
    refine ⟨4 * z₁ * (z₀ ^ 2 + 4) - z₀ ^ 3 + 8 * z₀, ?_⟩
    linear_combination -hz_step
  have hz₀_le_16 : z₀ ≤ 16 := Int.le_of_dvd (by positivity) hz₀_dvd_16
  interval_cases z₀ <;> omega

/-- **Proposition 3 (torsion part, line 277)**: the torsion subgroup of
`firstFamilyCurve.toAffine.Point` over $\mathbb{Q}(u)$ consists of exact elements
$\{0, (0, 0)\}$. -/
theorem firstFamily_torsion_eq [DecidableEq (RatFunc ℚ)] :
    (AddCommGroup.torsion firstFamilyCurve.toAffine.Point : Set _) =
      {0, firstFamilyZeroTwo} := by
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsOfFinAddOrder P ↔ P = 0 ∨ P = firstFamilyZeroTwo
  constructor
  · intro htor
    by_cases hP0 : P = 0
    · exact Or.inl hP0
    · right
      set n := addOrderOf P
      have hn_pos : 0 < n := addOrderOf_pos_iff.mpr htor
      have hn_ne1 : n ≠ 1 := by
        intro h1
        have hz := addOrderOf_nsmul_eq_zero P
        change n • P = 0 at hz
        rw [h1, one_smul] at hz
        exact hP0 hz
      by_cases hn2 : n = 2
      · exact firstFamily_eq_zeroTwo_of_two_nsmul_eq_zero hP0 (hn2 ▸ addOrderOf_nsmul_eq_zero P)
      · exfalso
        have hn_gt2 : 2 < n := by omega
        rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn_gt2 with
          ⟨k, hk⟩ | ⟨p, hp_pr, ⟨k, hk⟩, hp_odd⟩
        · have hk_pos : 0 < k := by omega
          have hg4 : n.gcd k = k := Nat.gcd_eq_right ⟨4, by omega⟩
          have hord4 : addOrderOf (k • P) = 4 := by
            rw [addOrderOf_nsmul' P hk_pos.ne']
            change n / n.gcd k = 4
            rw [hg4]
            exact Nat.div_eq_of_eq_mul_left hk_pos hk
          exact firstFamily_no_order_four hord4
        · have hk_pos : 0 < k := by nlinarith [hp_pr.pos]
          have hgp : n.gcd k = k := Nat.gcd_eq_right ⟨p, by linarith⟩
          have hord_p : addOrderOf (k • P) = p := by
            rw [addOrderOf_nsmul' P hk_pos.ne']
            change n / n.gcd k = p
            rw [hgp]
            exact Nat.div_eq_of_eq_mul_left hk_pos hk
          exact firstFamily_no_odd_prime_order hp_pr hp_odd hord_p
  · rintro (rfl | rfl)
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, smul_zero 1⟩
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨(2 : ℕ), by norm_num, addOrderOf_firstFamilyZeroTwo ▸
          addOrderOf_nsmul_eq_zero firstFamilyZeroTwo⟩

/-- Group isomorphism `AddCommGroup.torsion firstFamilyCurve.toAffine.Point ≃+ ZMod 2`
(Proposition 3, line 277). -/
noncomputable def firstFamilyTorsionEquiv [DecidableEq (RatFunc ℚ)] :
    AddCommGroup.torsion firstFamilyCurve.toAffine.Point ≃+ ZMod 2 where
  toFun P := match P.1 with | .zero => 0 | .some _ _ _ => 1
  invFun x := if x = 0 then 0 else
    ⟨firstFamilyZeroTwo, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨(2 : ℕ), by norm_num, addOrderOf_firstFamilyZeroTwo ▸
        addOrderOf_nsmul_eq_zero firstFamilyZeroTwo⟩⟩
  left_inv := by
    rintro ⟨P, hP⟩
    have hmem : P ∈ ({0, firstFamilyZeroTwo} : Set _) := firstFamily_torsion_eq ▸ hP
    rcases hmem with rfl | rfl
    · rfl
    · rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl
  map_add' := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩
    have hmemP : P ∈ ({0, firstFamilyZeroTwo} : Set _) := firstFamily_torsion_eq ▸ hP
    have hmemQ : Q ∈ ({0, firstFamilyZeroTwo} : Set _) := firstFamily_torsion_eq ▸ hQ
    have h2 : firstFamilyZeroTwo + firstFamilyZeroTwo = 0 := by
      rw [← two_nsmul]
      exact addOrderOf_firstFamilyZeroTwo ▸ addOrderOf_nsmul_eq_zero firstFamilyZeroTwo
    rcases hmemP with rfl | rfl <;> rcases hmemQ with rfl | rfl
    · rw [show (⟨0, hP⟩ : AddCommGroup.torsion _) = 0 from rfl, zero_add]; rfl
    · rw [show (⟨0, hP⟩ : AddCommGroup.torsion _) = 0 from rfl, zero_add]; rfl
    · rw [show (⟨0, hQ⟩ : AddCommGroup.torsion _) = 0 from rfl, add_zero]; rfl
    · change (match (⟨firstFamilyZeroTwo, hP⟩ + ⟨firstFamilyZeroTwo, hQ⟩ :
          AddCommGroup.torsion _).1 with
        | .zero => (0 : ZMod 2) | .some _ _ _ => 1) = 1 + 1
      rw [AddSubgroup.coe_add, h2]; rfl

/-- Typographical sign-swap discrepancy on `.tex:308--311`, plus verification of the $2P$
formula on `.tex:314--319`:
1. Under the paper's defined formula $r = \frac{-y}{2x(u^2+1)}$ (line 299), $P = (2(u^2+1)(u-1)^2,
   4(u^2+1)^2(u-1)^2)$ maps to $r = -1$ (line 308 dropped the minus sign to print $r = 1$), while
   $P + (0, 0) = (2(u^2+1)(u+1)^2, -4(u^2+1)^2(u+1)^2)$ maps to $r = 1$ (so the two degenerate
   signs $\pm 1$ on lines 309 and 311 are swapped, both still giving $ab = 0$).
2. Meanwhile $2P = (4u^2, -4u(u^4+1))$ has negative $y$-coordinate, so $-y > 0$ gives
   $r = +\frac{u^4+1}{2u(u^2+1)}$ and $s = +\frac{u^4+1}{2u(u^2-1)}$ exactly as stated on
   lines 318--319. -/
theorem erratum_lines308_311_r_sign_swap {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hun1 : u ≠ -1) :
    let xP := 2 * (u ^ 2 + 1) * (u - 1) ^ 2
    let yP := 4 * (u ^ 2 + 1) ^ 2 * (u - 1) ^ 2
    let xP_tor := 2 * (u ^ 2 + 1) * (u + 1) ^ 2
    let yP_tor := -4 * (u ^ 2 + 1) ^ 2 * (u + 1) ^ 2
    let x2P := 4 * u ^ 2
    let y2P := -4 * u * (u ^ 4 + 1)
    (∃ (hP : (firstFamilyCurveOver u).toAffine.Nonsingular xP yP)
       (hT : (firstFamilyCurveOver u).toAffine.Nonsingular 0 0)
       (hP_tor : (firstFamilyCurveOver u).toAffine.Nonsingular xP_tor yP_tor)
       (h2P : (firstFamilyCurveOver u).toAffine.Nonsingular x2P y2P),
      (.some xP yP hP : (firstFamilyCurveOver u).toAffine.Point) + .some 0 0 hT =
          .some xP_tor yP_tor hP_tor ∧
        (2 : ℕ) • (.some xP yP hP : (firstFamilyCurveOver u).toAffine.Point) =
          .some x2P y2P h2P) ∧
      firstFamilyMapR u xP yP = -1 ∧
      firstFamilyMapR u xP_tor yP_tor = 1 ∧
      firstFamilyMapR u x2P y2P = (u ^ 4 + 1) / (2 * u * (u ^ 2 + 1)) ∧
      firstFamilyMapS u x2P y2P = (u ^ 4 + 1) / (2 * u * (u ^ 2 - 1)) := by
  intro xP yP xP_tor yP_tor x2P y2P
  have hu2p : u ^ 2 + 1 ≠ 0 := by positivity
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hup1 : u + 1 ≠ 0 := fun h ↦ hun1 (by linarith)
  have hu2m : u ^ 2 - 1 ≠ 0 := by
    have : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [this]; exact mul_ne_zero hum1 hup1
  have : (firstFamilyCurveOver u).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [firstFamilyCurveOver_Δ]
    have hu4 : u ^ 4 - 1 ≠ 0 := by
      have hfac : u ^ 4 - 1 = (u ^ 2 - 1) * (u ^ 2 + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hu2m hu2p
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hu4)
  have hP : (firstFamilyCurveOver u).toAffine.Nonsingular xP yP := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, firstFamilyCurveOver_equation_iff]
    dsimp only [xP, yP]
    ring
  have hT : (firstFamilyCurveOver u).toAffine.Nonsingular 0 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, firstFamilyCurveOver_equation_iff]
    ring
  have hP_tor : (firstFamilyCurveOver u).toAffine.Nonsingular xP_tor yP_tor := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, firstFamilyCurveOver_equation_iff]
    dsimp only [xP_tor, yP_tor]
    ring
  have h2P : (firstFamilyCurveOver u).toAffine.Nonsingular x2P y2P := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, firstFamilyCurveOver_equation_iff]
    dsimp only [x2P, y2P]
    ring
  have hxP_ne : xP ≠ 0 := by
    dsimp only [xP]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hu2p) (pow_ne_zero 2 hum1)
  have hyP_ne : yP ≠ 0 := by
    dsimp only [yP]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu2p)) (pow_ne_zero 2 hum1)
  have hyP_not_neg : yP ≠ (firstFamilyCurveOver u).toAffine.negY xP yP := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hyP_ne (by linear_combination h / 2)
  have hadd : (.some xP yP hP : (firstFamilyCurveOver u).toAffine.Point) + .some 0 0 hT =
      .some xP_tor yP_tor hP_tor := by
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxP_ne,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : (firstFamilyCurveOver u).toAffine.slope xP 0 yP 0 = 2 * (u ^ 2 + 1) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxP_ne, div_eq_iff (sub_ne_zero.mpr hxP_ne)]
      dsimp only [xP, yP]
      ring
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, firstFamilyCurveOver]
    dsimp only [xP, yP, xP_tor, yP_tor]
    exact ⟨by ring, by ring⟩
  have h2mul : (2 : ℕ) • (.some xP yP hP : (firstFamilyCurveOver u).toAffine.Point) =
      .some x2P y2P h2P := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyP_not_neg,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : (firstFamilyCurveOver u).toAffine.slope xP xP yP yP =
        2 * u ^ 2 - 2 * u + 2 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyP_not_neg,
        WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      have hden : yP - -yP ≠ 0 := by
        intro h
        exact hyP_ne (by linear_combination h / 2)
      rw [div_eq_iff hden]
      simp only [firstFamilyCurveOver]
      dsimp only [xP, yP]
      ring
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, firstFamilyCurveOver]
    dsimp only [xP, yP, x2P, y2P]
    exact ⟨by ring, by ring⟩
  refine ⟨⟨hP, hT, hP_tor, h2P, hadd, h2mul⟩, ?_⟩
  dsimp only [xP, yP, xP_tor, yP_tor, x2P, y2P, firstFamilyMapR, firstFamilyMapS]
  refine ⟨by field, by field, by field, by field⟩


end Papers.arxiv_2604_17018

end

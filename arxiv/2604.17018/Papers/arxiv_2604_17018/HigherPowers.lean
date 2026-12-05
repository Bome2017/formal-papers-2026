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

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2604_17018.ThirdFamily

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 6 and 6.1: Higher-Power Diophantine Triples and Sextic Curves

This module formalizes Section 6 (general $2k$-th power equations, Remark 7) and Section 6.1
(sextic Diophantine triples with Propositions 8 and 9) of Alen Andrašek, *On Regular Higher
Power Rational Diophantine Triples* (`arXiv:2604.17018v2`), under standard Lean axioms (concrete
sextic witnesses, Section 6.2 octic triples, and Section 7 further remarks are formalized in
`FurtherRemarks.lean`):

* **General $2k$-th power correspondence (`\label{xyz_equation}`, Remark 7, lines 504--555)**:
  equivalence between $r^k s^k + r^k t^k = s^k t^k + 1$ and $x^k + y^k = z^k + 1$ with
  $xyz = \square$, construction of `IsRegularEvenPowerTripleOrdered k`, projective homogenization
  $X^k + Y^k = Z^k + W^k$ with $XYZW = \square$, and the genus-4 sextic curve
  $x^3 + y^3 = 1 + q^6 x^3 y^3$.
* **Proposition 8 (lines 560--575) and sign discrepancy on `.tex:569`**: birational transformation
  between $x^3 + y^3 = z^3 + 1$ and $Y^2 - 9(z^3+1)Y = X^3 - 27(z^3+1)^2$, triviality of torsion
  over $\mathbb{Q}(z)$, infinite order of $P = (3(z^2-z+1), 9(z^2-z+1))$, exact pullback of $2P$
  to $(x, y) = \left(-\frac{2z^3+1}{z^3-1}, \frac{z(z^3+2)}{z^3-1}\right)$ with
  $xyz = -\frac{z^2(2z^3+1)(z^3+2)}{(z^3-1)^2}$, and `erratum_line569_twoP_x_sign`.
* **Proposition 9 (lines 579--589)**: birational transformation under $x + y = k$ to
  $Y^2 = X^3 - \frac{27}{4} k^3(k^3-4)$, triviality of torsion over $\mathbb{Q}(k)$,
  $\mathbb{Z}$-linear independence of $P$ and $Q$, and rank bound
  $2 \le \mathrm{rank}_{\mathbb{Z}}\, E_k(\mathbb{Q}(k))$.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### General $2k$-th Power Correspondence and Remark 7 -/

/-- Algebraic reduction for regular $2k$-th power Diophantine triples (lines 504--516): setting
$a = s^k - r^k$, $b = \frac{r^{2k} - 1}{a}$, and $c = \frac{s^{2k} - 1}{a}$ gives
$bc + 1 = \left(\frac{r^k s^k - 1}{s^k - r^k}\right)^2$, and $\frac{r^k s^k - 1}{s^k - r^k} = t^k$
is equivalent to $r^k s^k + r^k t^k = s^k t^k + 1$. -/
theorem evenPower_rst_algebraic {k : ℕ} {r s t : ℚ} (hsr : s ^ k - r ^ k ≠ 0) :
    let a := s ^ k - r ^ k
    let b := (r ^ (2 * k) - 1) / a
    let c := (s ^ (2 * k) - 1) / a
    a * b + 1 = r ^ (2 * k) ∧
      a * c + 1 = s ^ (2 * k) ∧
      b * c + 1 = ((r ^ k * s ^ k - 1) / (s ^ k - r ^ k)) ^ 2 ∧
      ((r ^ k * s ^ k - 1) / (s ^ k - r ^ k) = t ^ k ↔
        r ^ k * s ^ k + r ^ k * t ^ k = s ^ k * t ^ k + 1) := by
  intro a b c
  have hr2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hs2 : s ^ (2 * k) = (s ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  refine ⟨by dsimp [a, b]; field_simp [hsr]; ring,
    by dsimp [a, c]; field_simp [hsr]; ring, ?_, ?_⟩
  · dsimp [a, b, c]
    rw [hr2, hs2]
    field_simp [hsr]; ring
  · rw [div_eq_iff hsr]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Forward map $(r, s, t) \mapsto (rs, rt, st)$ from $r^k s^k + r^k t^k = s^k t^k + 1$ to
Eq. (`\label{xyz_equation}`, lines 517--523). -/
theorem evenPower_xyz_from_rst {k : ℕ} {r s t : ℚ}
    (h : r ^ k * s ^ k + r ^ k * t ^ k = s ^ k * t ^ k + 1) :
    (r * s) ^ k + (r * t) ^ k = (s * t) ^ k + 1 ∧
      (r * s) * (r * t) * (s * t) = (r * s * t) ^ 2 := by
  rw [mul_pow, mul_pow, mul_pow]
  exact ⟨h, by ring⟩

/-- Inverse map $(x, y, z, w) \mapsto (xy/w, w/y, w/x)$ from Eq. (`\label{xyz_equation}`,
lines 519--524) $x^k + y^k = z^k + 1$ and $xyz = w^2$ ($w \neq 0$) back to $(r, s, t)$. -/
theorem evenPower_rst_from_xyz {k : ℕ} {x y z w : ℚ}
    (hpow : x ^ k + y ^ k = z ^ k + 1) (hprod : x * y * z = w ^ 2) (hw : w ≠ 0) :
    let r := x * y / w
    let s := w / y
    let t := w / x
    r * s = x ∧ r * t = y ∧ s * t = z ∧ r * s * t = w ∧ r ^ 2 = x * y / z ∧
      r ^ k * s ^ k + r ^ k * t ^ k = s ^ k * t ^ k + 1 := by
  intro r s t
  have hxyz_ne : x * y * z ≠ 0 := by rw [hprod]; exact pow_ne_zero 2 hw
  have hxy_ne : x * y ≠ 0 := left_ne_zero_of_mul hxyz_ne
  have hx : x ≠ 0 := left_ne_zero_of_mul hxy_ne
  have hy : y ≠ 0 := right_ne_zero_of_mul hxy_ne
  have hz : z ≠ 0 := right_ne_zero_of_mul hxyz_ne
  have hrs : r * s = x := by dsimp [r, s]; field_simp [hw, hy]
  have hrt : r * t = y := by dsimp [r, t]; field_simp [hw, hx]
  have hst : s * t = z := by
    dsimp [s, t]
    rw [div_mul_div_comm, ← sq, ← hprod]
    field_simp [hx, hy]
  have hrst : r * s * t = w := by rw [hrs]; dsimp [t]; field_simp [hx]
  have hr2 : r ^ 2 = x * y / z := by
    dsimp [r]
    rw [div_pow, ← hprod]
    field_simp [hx, hy, hz]
  refine ⟨hrs, hrt, hst, hrst, hr2, ?_⟩
  rw [← mul_pow, ← mul_pow, ← mul_pow, hrs, hrt, hst]
  exact hpow

/-- General regular $2k$-th power triple constructor from any solution to
$r^k s^k + r^k t^k = s^k t^k + 1$: setting $a = s^k - r^k$, $b = t^k - r^k$, and $c = s^k + t^k$
gives $b = \frac{r^{2k}-1}{a}$, $c = \frac{s^{2k}-1}{a}$, and an ordered regular $2k$-th power
Diophantine triple whenever $a, b, c$ are nonzero and pairwise distinct. -/
theorem evenPower_regular_triple_of_rst {k : ℕ} {r s t : ℚ}
    (heq : r ^ k * s ^ k + r ^ k * t ^ k = s ^ k * t ^ k + 1)
    (ha : s ^ k - r ^ k ≠ 0) (hb : t ^ k - r ^ k ≠ 0) (hc : s ^ k + t ^ k ≠ 0)
    (hab : s ^ k - r ^ k ≠ t ^ k - r ^ k) (hac : s ^ k - r ^ k ≠ s ^ k + t ^ k)
    (hbc : t ^ k - r ^ k ≠ s ^ k + t ^ k) :
    let a := s ^ k - r ^ k
    let b := t ^ k - r ^ k
    let c := s ^ k + t ^ k
    b = (r ^ (2 * k) - 1) / a ∧
      c = (s ^ (2 * k) - 1) / a ∧
      IsRegularEvenPowerTripleOrdered k a b c := by
  intro a b c
  have hr2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hs2 : s ^ (2 * k) = (s ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have ht2 : t ^ (2 * k) = (t ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hab1 : a * b + 1 = r ^ (2 * k) := by
    dsimp [a, b]; rw [hr2]; linear_combination -heq
  have hac1 : a * c + 1 = s ^ (2 * k) := by
    dsimp [a, c]; rw [hs2]; linear_combination -heq
  have hbc1 : b * c + 1 = t ^ (2 * k) := by
    dsimp [b, c]; rw [ht2]; linear_combination -heq
  refine ⟨?_, ?_, isRegularEvenPowerTripleOrdered_iff.mpr
    ⟨ha, hb, hc, hab, hac, hbc, r, s, t, hab1, hac1, hbc1, rfl⟩⟩
  · rw [eq_div_iff ha]; linear_combination hab1
  · rw [eq_div_iff ha]; linear_combination hac1

/-- **Remark 7 (lines 525--533) and Section 6.1 sextic reduction (lines 552--555)**:
1. Dehomogenizing $X^k + Y^k = Z^k + W^k$ and $XYZW = u^2$ ($W \neq 0$) via
   $(x, y, z) = (X/W, Y/W, Z/W)$ yields $x^k + y^k = z^k + 1$ and $xyz = (u / W^2)^2$.
2. For $k = 3$, substituting $z = q^2 x y$ into $x^3 + y^3 = z^3 + 1$ yields the genus-4 curve
   $x^3 + y^3 = 1 + q^6 x^3 y^3$. -/
theorem remark7_homogenization_and_sextic_curve :
    (∀ (k : ℕ) (X_v Y_v Z_v W_v u : ℚ), W_v ≠ 0 →
      X_v ^ k + Y_v ^ k = Z_v ^ k + W_v ^ k →
      X_v * Y_v * Z_v * W_v = u ^ 2 →
      (X_v / W_v) ^ k + (Y_v / W_v) ^ k = (Z_v / W_v) ^ k + 1 ∧
        (X_v / W_v) * (Y_v / W_v) * (Z_v / W_v) = (u / W_v ^ 2) ^ 2) ∧
    (∀ x y z q : ℚ, x ^ 3 + y ^ 3 = z ^ 3 + 1 → z = q ^ 2 * x * y →
      x ^ 3 + y ^ 3 = 1 + q ^ 6 * x ^ 3 * y ^ 3) := by
  refine ⟨fun k X_v Y_v Z_v W_v u hW hsum hprod ↦ ⟨?_, ?_⟩, fun x y z q h3 hz ↦ ?_⟩
  · have hWk : W_v ^ k ≠ 0 := pow_ne_zero k hW
    rw [div_pow, div_pow, div_pow]
    field_simp [hWk]
    linear_combination hsum
  · have h1 : u ^ 2 = X_v * Y_v * Z_v * W_v := hprod.symm
    rw [div_pow, h1]
    field_simp [hW]
  · rw [hz] at h3
    linear_combination h3

/-! ### Reusable Mordell-Curve-over-`ℚ[X]` Torsion & 2-Descent Infrastructure -/

/-- `2` is not a cube in `ℚ`. -/
theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnd : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hdiv : (q.num : ℚ) ^ 3 / (q.den : ℚ) ^ 3 = 2 := by
      rw [← div_pow, Rat.num_div_den, hq]
    exact (div_eq_iff (pow_ne_zero 3 hd_ne)).mp hdiv
  have hz : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnd
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hd_num : (2 : ℤ) ∣ q.num := hp2.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 3, hz⟩
  have ⟨m, hm⟩ := hd_num
  have hd_den3 : (2 : ℤ) ∣ (q.den : ℤ) ^ 3 :=
    ⟨2 * m ^ 3, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
      (by rw [hm] at hz; linear_combination -hz)⟩
  have hd_den : (2 : ℤ) ∣ (q.den : ℤ) := hp2.dvd_of_dvd_pow hd_den3
  have hg : 2 ∣ q.num.natAbs.gcd q.den :=
    Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd_num)) (Int.ofNat_dvd.mp hd_den)
  rw [q.reduced] at hg
  omega

/-- `4` is not a cube in `ℚ`. -/
theorem rat_cube_ne_four (q : ℚ) : q ^ 3 ≠ 4 := by
  intro hq
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0] at hq; norm_num at hq
  apply rat_cube_ne_two (2 / q)
  rw [div_pow, hq]
  norm_num

/-- Short Mordell Weierstrass curve $y^2 = x^3 + c$ over any commutative ring `R`. -/
@[expose]
def mordellCurveOver {R : Type*} [CommRing R] (c : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := c

instance mordellCurveOver_isCharNeTwoNF {R : Type*} [CommRing R] (c : R) :
    (mordellCurveOver c).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

theorem mordellCurveOver_baseChange_eq (c : ℚ[X]) :
    (mordellCurveOver c).baseChange (RatFunc ℚ) =
      mordellCurveOver (algebraMap ℚ[X] (RatFunc ℚ) c) := by
  ext <;> simp [mordellCurveOver]

instance mordellPolyCurve_baseChange_isCharNeTwoNF (c : ℚ[X]) :
    ((mordellCurveOver c).baseChange (RatFunc ℚ)).IsCharNeTwoNF where
  a₁ := by simp [mordellCurveOver]
  a₃ := by simp [mordellCurveOver]

lemma mordellPolyCurve_isElliptic {c : ℚ[X]} (hc : c ≠ 0) :
    ((mordellCurveOver c).baseChange (RatFunc ℚ)).IsElliptic := by
  rw [mordellCurveOver_baseChange_eq]
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hc_rf : algebraMap ℚ[X] (RatFunc ℚ) c ≠ 0 := RatFunc.algebraMap_ne_zero hc
  have hΔ : (mordellCurveOver (algebraMap ℚ[X] (RatFunc ℚ) c)).Δ =
      -432 * (algebraMap ℚ[X] (RatFunc ℚ) c) ^ 2 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
    simp only [mordellCurveOver]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc_rf)

/-- Degree-pinning theorem for nonzero torsion points on $y^2 = x^3 + c(X)$ over $\mathbb{Q}(X)$
whenever $\deg(c) = 6$ and $\mathrm{lc}(c) = -432$: any nonzero torsion point has polynomial
coordinates $(A, B) \in \mathbb{Q}[X]^2$ with $\deg A = 2$, $\deg B = 3$, $B^2 = A^3 + c$, and a
nonzero polynomial $F \in \mathbb{Q}[X]$ of degree $2$ satisfying $F B^2 = 9 c A$. -/
private lemma mordellPolyCurve_torsion_deg_two [DecidableEq (RatFunc ℚ)]
    {c : ℚ[X]} (hc_deg : c.natDegree = 6)
    (hc_lc : c.leadingCoeff = -432) {x y : RatFunc ℚ}
    (hns : ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns)) :
    ∃ A B F : ℚ[X], A ≠ 0 ∧ B ≠ 0 ∧ F ≠ 0 ∧
      A.natDegree = 2 ∧ B.natDegree = 3 ∧ F.natDegree = 2 ∧
      B ^ 2 = A ^ 3 + c ∧ F * B ^ 2 = 9 * c * A := by
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, leadingCoeff_zero] at hc_lc; norm_num at hc_lc
  have : ((mordellCurveOver c).baseChange (RatFunc ℚ)).IsElliptic :=
    mordellPolyCurve_isElliptic hc_ne
  obtain ⟨A, B, hA, hB⟩ := poly_ratFunc_coords_of_torsion (mordellCurveOver c) hns htor
  have heq_rf := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns
  rw [mordellCurveOver_baseChange_eq, WeierstrassCurve.Affine.equation_iff] at heq_rf
  simp only [mordellCurveOver, ← hA, ← hB] at heq_rf
  have hB_sq : B ^ 2 = A ^ 3 + c := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    simp only [map_pow, map_add]
    linear_combination heq_rf
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hA3 : A ^ 3 = -c := by rw [hB0] at hB_sq; linear_combination -hB_sq
    have hlc := congrArg leadingCoeff hA3
    rw [leadingCoeff_pow, leadingCoeff_neg, hc_lc] at hlc
    apply rat_cube_ne_two (A.leadingCoeff / 6)
    rw [div_pow]
    linear_combination hlc / 216
  have hA_deg_ge2 : 2 ≤ A.natDegree := by
    by_contra hlt
    have hA3_deg : (A ^ 3).natDegree < 6 := by
      have hle := Polynomial.natDegree_pow_le (p := A) (n := 3)
      omega
    have hcoeff6 : (A ^ 3 + c).coeff 6 = -432 := by
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt hA3_deg, zero_add, ← hc_deg]
      exact hc_lc
    have hdeg_sum : (A ^ 3 + c).natDegree = 6 := by
      apply le_antisymm
      · exact (natDegree_add_le _ _).trans (by omega)
      · exact le_natDegree_of_ne_zero (by rw [hcoeff6]; norm_num)
    have hlc_neg : (A ^ 3 + c).leadingCoeff = -432 := by
      rw [leadingCoeff, hdeg_sum, hcoeff6]
    have hlc_pos : 0 ≤ (B ^ 2).leadingCoeff := by
      rw [leadingCoeff_pow]
      exact sq_nonneg _
    rw [hB_sq, hlc_neg] at hlc_pos
    norm_num at hlc_pos
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hA_deg_ge2; omega
  have hsum_deg : (A ^ 3 + c).natDegree = 3 * A.natDegree := by
    have hA3_deg : (A ^ 3).natDegree = 3 * A.natDegree := natDegree_pow A 3
    by_cases hgt2 : 2 < A.natDegree
    · have h6_lt : 6 < (A ^ 3).natDegree := by omega
      have hc_zero : c.coeff (A ^ 3).natDegree = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hcoeff : (A ^ 3 + c).coeff (A ^ 3).natDegree = (A ^ 3).leadingCoeff := by
        rw [coeff_add, hc_zero, add_zero]
        rfl
      have hne_lc : (A ^ 3).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (pow_ne_zero 3 hA_ne)
      have h1 : (A ^ 3).natDegree ≤ (A ^ 3 + c).natDegree :=
        le_natDegree_of_ne_zero (hcoeff ▸ hne_lc)
      have h2 : (A ^ 3 + c).natDegree ≤ (A ^ 3).natDegree :=
        (natDegree_add_le _ _).trans (by omega)
      omega
    · have hA2 : A.natDegree = 2 := by omega
      have hA3_6 : (A ^ 3).natDegree = 6 := by omega
      have hcoeff6 : (A ^ 3 + c).coeff 6 ≠ 0 := by
        have hlcA3 : (A ^ 3).coeff (A ^ 3).natDegree = (A ^ 3).leadingCoeff := rfl
        have hlcC : c.coeff c.natDegree = c.leadingCoeff := rfl
        rw [coeff_add, ← hA3_6, hlcA3, hA3_6, ← hc_deg, hlcC, leadingCoeff_pow, hc_lc]
        intro h0
        apply rat_cube_ne_two (A.leadingCoeff / 6)
        rw [div_pow]
        linear_combination h0 / 216
      have h1 : 6 ≤ (A ^ 3 + c).natDegree := le_natDegree_of_ne_zero hcoeff6
      have h2 : (A ^ 3 + c).natDegree ≤ 6 := (natDegree_add_le _ _).trans (by omega)
      omega
  have hB2_deg : 2 * B.natDegree = 3 * A.natDegree := by
    have h1 := congrArg natDegree hB_sq
    rw [natDegree_pow, hsum_deg] at h1
    exact h1
  have hy_ne : y ≠ 0 := by rw [← hB]; exact RatFunc.algebraMap_ne_zero hB_ne
  have hy_not_neg : y ≠ ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.negY x y := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy_ne (by linear_combination h / 2)
  have htor2 : IsOfFinAddOrder ((2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns) :=
    htor.nsmul
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg] at htor2
  obtain ⟨E, _, hE, _⟩ := poly_ratFunc_coords_of_torsion (mordellCurveOver c) _ htor2
  have hE_rel : E * (4 * B ^ 2) = 9 * A ^ 4 - 8 * A * B ^ 2 := by
    have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy_ne
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, mordellCurveOver_baseChange_eq] at hE
    simp only [mordellCurveOver, ← hA, ← hB] at hE
    have hB_rf : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := RatFunc.algebraMap_ne_zero hB_ne
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    simp only [map_mul, map_ofNat, map_pow, map_sub]
    rw [hE]
    field_simp [hB_rf]; ring
  set F : ℚ[X] := A - 4 * E
  have hF_rel : F * B ^ 2 = 9 * c * A := by
    dsimp [F]
    calc (A - 4 * E) * B ^ 2 = A * B ^ 2 - E * (4 * B ^ 2) := by ring
      _ = A * (A ^ 3 + c) - (9 * A ^ 4 - 8 * A * (A ^ 3 + c)) := by rw [hE_rel, hB_sq]
      _ = 9 * c * A := by ring
  have h9c_ne : (9 * c : ℚ[X]) ≠ 0 := by
    have h9 : (9 : ℚ[X]) = C 9 := (map_ofNat C 9).symm
    rw [h9]
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) hc_ne
  have hF_ne : F ≠ 0 := fun hF0 ↦ by
    rw [hF0, zero_mul] at hF_rel
    exact mul_ne_zero h9c_ne hA_ne hF_rel.symm
  have hdeg_eq : F.natDegree + 2 * B.natDegree = 6 + A.natDegree := by
    have hd := congrArg natDegree hF_rel
    rw [natDegree_mul hF_ne (pow_ne_zero 2 hB_ne), natDegree_pow,
      natDegree_mul h9c_ne hA_ne] at hd
    have h9c_deg : (9 * c : ℚ[X]).natDegree = 6 := by
      have h9 : (9 * c : ℚ[X]) = C 9 * c := by rw [map_ofNat]
      rw [h9, natDegree_C_mul (by norm_num), hc_deg]
    rw [h9c_deg] at hd
    exact hd
  refine ⟨A, B, F, hA_ne, hB_ne, hF_ne, by omega, by omega, by omega, hB_sq, hF_rel⟩

/-- Pure `ZMod p` obstruction to rational roots of $\alpha^4 - 4 u_0 \alpha^3 - 8 c_0 \alpha -
4 u_0 c_0 = 0$. -/
private lemma no_rat_quartic_root_of_zmod {p : ℕ} (hp : p.Prime) {u₀ c₀ : ℤ} {α : ℚ}
    (hquart : α ^ 4 - 4 * (u₀ : ℚ) * α ^ 3 - 8 * (c₀ : ℚ) * α - 4 * (u₀ : ℚ) * (c₀ : ℚ) = 0)
    {u_mod c_mod : ZMod p} (hu_mod : (u₀ : ZMod p) = u_mod) (hc_mod : (c₀ : ZMod p) = c_mod)
    (hmod : ∀ a e : ZMod p, ¬ (a = 0 ∧ e = 0) →
      a ^ 4 - 4 * u_mod * a ^ 3 * e - 8 * c_mod * a * e ^ 3 -
        4 * u_mod * c_mod * e ^ 4 ≠ 0) :
    False := by
  set a : ℤ := α.num
  set e : ℤ := (α.den : ℤ)
  have he_ne : (e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_pos.mpr α.den_pos).ne'
  have hα_eq : α = (a : ℚ) / (e : ℚ) := (Rat.num_div_den α).symm
  have hclear_q : (a : ℚ) ^ 4 - 4 * (u₀ : ℚ) * (a : ℚ) ^ 3 * (e : ℚ) -
      8 * (c₀ : ℚ) * (a : ℚ) * (e : ℚ) ^ 3 - 4 * (u₀ : ℚ) * (c₀ : ℚ) * (e : ℚ) ^ 4 = 0 := by
    calc (a : ℚ) ^ 4 - 4 * (u₀ : ℚ) * (a : ℚ) ^ 3 * (e : ℚ) -
          8 * (c₀ : ℚ) * (a : ℚ) * (e : ℚ) ^ 3 - 4 * (u₀ : ℚ) * (c₀ : ℚ) * (e : ℚ) ^ 4
        = (α ^ 4 - 4 * (u₀ : ℚ) * α ^ 3 - 8 * (c₀ : ℚ) * α - 4 * (u₀ : ℚ) * (c₀ : ℚ)) *
            (e : ℚ) ^ 4 := by rw [hα_eq]; field_simp [he_ne]
      _ = 0 := by rw [hquart, zero_mul]
  have hclear_z : a ^ 4 - 4 * u₀ * a ^ 3 * e - 8 * c₀ * a * e ^ 3 - 4 * u₀ * c₀ * e ^ 4 = 0 := by
    exact_mod_cast hclear_q
  have hnot_both : ¬ ((a : ZMod p) = 0 ∧ (e : ZMod p) = 0) := by
    rintro ⟨ha0, he0⟩
    have hda : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hde : (p : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he0
    have hg : p ∣ α.num.natAbs.gcd α.den :=
      Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hda)) (Int.ofNat_dvd.mp hde)
    rw [α.reduced] at hg
    exact hp.not_dvd_one hg
  have hzmod := congrArg (Int.cast : ℤ → ZMod p) hclear_z
  push_cast at hzmod
  rw [hu_mod, hc_mod] at hzmod
  exact hmod (a : ZMod p) (e : ZMod p) hnot_both hzmod

/-- Specialization + mod-$p$ obstruction showing a point $W$ on $y^2 = x^3 + c(X)$ over
$\mathbb{Q}(X)$ is not in $2 \cdot E(\mathbb{Q}(X))$. -/
private lemma not_two_nsmul_of_mod_quartic [DecidableEq (RatFunc ℚ)] {c Nw Dw : ℚ[X]} (hc : c ≠ 0)
    {xW yW : RatFunc ℚ}
    (hnsW : ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.Nonsingular xW yW)
    (hxW : xW = algebraMap ℚ[X] (RatFunc ℚ) Nw / algebraMap ℚ[X] (RatFunc ℚ) Dw)
    {k₀ u₀ c₀ : ℤ} {p : ℕ} (hp : p.Prime)
    (hDw_ev : Dw.eval (k₀ : ℚ) ≠ 0)
    (hu₀ : Nw.eval (k₀ : ℚ) / Dw.eval (k₀ : ℚ) = (u₀ : ℚ))
    (hc₀ : c.eval (k₀ : ℚ) = (c₀ : ℚ))
    {u_mod c_mod : ZMod p} (hu_mod : (u₀ : ZMod p) = u_mod) (hc_mod : (c₀ : ZMod p) = c_mod)
    (hmod : ∀ a e : ZMod p, ¬ (a = 0 ∧ e = 0) →
      a ^ 4 - 4 * u_mod * a ^ 3 * e - 8 * c_mod * a * e ^ 3 -
        4 * u_mod * c_mod * e ^ 4 ≠ 0) :
    ∀ Z : ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.Point,
      WeierstrassCurve.Affine.Point.some xW yW hnsW ≠ (2 : ℕ) • Z := by
  have : ((mordellCurveOver c).baseChange (RatFunc ℚ)).IsElliptic :=
    mordellPolyCurve_isElliptic hc
  intro Z hZ
  cases Z with
  | zero =>
    change _ = (2 : ℕ) • (0 : _) at hZ
    rw [nsmul_zero] at hZ
    nomatch hZ
  | some xZ yZ hnsZ =>
    have hyZ_ne : yZ ≠ 0 := by
      intro hy0
      have hneg : yZ = ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.negY xZ yZ := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, hy0]; ring
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg] at hZ
      nomatch hZ
    have hyZ_not_neg : yZ ≠ ((mordellCurveOver c).baseChange (RatFunc ℚ)).toAffine.negY xZ yZ := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
      intro h; exact hyZ_ne (by linear_combination h / 2)
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyZ_not_neg] at hZ
    have hx_eq := (WeierstrassCurve.Affine.Point.some.inj hZ).1
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyZ_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, mordellCurveOver_baseChange_eq] at hx_eq
    simp only [mordellCurveOver] at hx_eq
    have heqZ := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hnsZ
    rw [mordellCurveOver_baseChange_eq, WeierstrassCurve.Affine.equation_iff] at heqZ
    simp only [mordellCurveOver] at heqZ
    have hquart_rf : 4 * xW * (xZ ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) c) =
        xZ ^ 4 - 8 * algebraMap ℚ[X] (RatFunc ℚ) c * xZ := by
      have hclear : xW * (4 * yZ ^ 2) = 9 * xZ ^ 4 - 8 * xZ * yZ ^ 2 := by
        rw [hx_eq]
        field_simp [hyZ_ne]; ring
      have hyZ2 : yZ ^ 2 = xZ ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) c := by linear_combination heqZ
      calc 4 * xW * (xZ ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) c)
          = xW * (4 * yZ ^ 2) := by rw [hyZ2]; ring
        _ = 9 * xZ ^ 4 - 8 * xZ * (xZ ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) c) := by
            rw [hclear, hyZ2]
        _ = xZ ^ 4 - 8 * algebraMap ℚ[X] (RatFunc ℚ) c * xZ := by ring
    set Pz := xZ.num
    set Qz := xZ.denom
    have hQz_mon : Qz.Monic := RatFunc.monic_denom xZ
    have hPQz : IsCoprime Pz Qz := RatFunc.isCoprime_num_denom xZ
    have hxZ_eq : xZ = algebraMap ℚ[X] (RatFunc ℚ) Pz / algebraMap ℚ[X] (RatFunc ℚ) Qz :=
      (RatFunc.num_div_denom xZ).symm
    have hDw_ne : Dw ≠ 0 := fun h0 ↦ hDw_ev (by rw [h0]; simp)
    have hDw_rf : algebraMap ℚ[X] (RatFunc ℚ) Dw ≠ 0 := RatFunc.algebraMap_ne_zero hDw_ne
    have hQz_rf : algebraMap ℚ[X] (RatFunc ℚ) Qz ≠ 0 := RatFunc.algebraMap_ne_zero hQz_mon.ne_zero
    have hpoly : 4 * Nw * Qz * (Pz ^ 3 + c * Qz ^ 3) =
        Dw * (Pz * (Pz ^ 3 - 8 * c * Qz ^ 3)) := by
      apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
      simp only [map_mul, map_ofNat, map_add, map_sub, map_pow]
      calc 4 * algebraMap ℚ[X] (RatFunc ℚ) Nw * algebraMap ℚ[X] (RatFunc ℚ) Qz *
            (algebraMap ℚ[X] (RatFunc ℚ) Pz ^ 3 +
              algebraMap ℚ[X] (RatFunc ℚ) c * algebraMap ℚ[X] (RatFunc ℚ) Qz ^ 3)
          = 4 * xW * (xZ ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) c) *
              (algebraMap ℚ[X] (RatFunc ℚ) Dw * algebraMap ℚ[X] (RatFunc ℚ) Qz ^ 4) := by
            rw [hxW, hxZ_eq]; field_simp [hDw_rf, hQz_rf]
        _ = (xZ ^ 4 - 8 * algebraMap ℚ[X] (RatFunc ℚ) c * xZ) *
              (algebraMap ℚ[X] (RatFunc ℚ) Dw * algebraMap ℚ[X] (RatFunc ℚ) Qz ^ 4) := by
            rw [hquart_rf]
        _ = algebraMap ℚ[X] (RatFunc ℚ) Dw *
              (algebraMap ℚ[X] (RatFunc ℚ) Pz *
                (algebraMap ℚ[X] (RatFunc ℚ) Pz ^ 3 -
                  8 * algebraMap ℚ[X] (RatFunc ℚ) c * algebraMap ℚ[X] (RatFunc ℚ) Qz ^ 3)) := by
            rw [hxZ_eq]; field_simp [hQz_rf]
    have hcop_factor : IsCoprime (Pz * (Pz ^ 3 - 8 * c * Qz ^ 3)) Qz := by
      have hc1 : IsCoprime (Pz ^ 3 + Qz * (-8 * c * Qz ^ 2)) Qz :=
        hPQz.pow_left.add_mul_left_left (-8 * c * Qz ^ 2)
      have hc1' : IsCoprime (Pz ^ 3 - 8 * c * Qz ^ 3) Qz := by
        convert hc1 using 1; ring
      exact hPQz.mul_left hc1'
    have hQz_dvd_Dw : Qz ∣ Dw := by
      refine hcop_factor.symm.dvd_of_dvd_mul_right ?_
      exact ⟨4 * Nw * (Pz ^ 3 + c * Qz ^ 3), by linear_combination -hpoly⟩
    have hQz_ev : Qz.eval (k₀ : ℚ) ≠ 0 := by
      obtain ⟨R, hR⟩ := hQz_dvd_Dw
      intro h0
      apply hDw_ev
      rw [hR, eval_mul, h0, zero_mul]
    set α : ℚ := Pz.eval (k₀ : ℚ) / Qz.eval (k₀ : ℚ)
    have hev := congrArg (Polynomial.eval (k₀ : ℚ)) hpoly
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat] at hev
    have hquart : α ^ 4 - 4 * (u₀ : ℚ) * α ^ 3 - 8 * (c₀ : ℚ) * α -
        4 * (u₀ : ℚ) * (c₀ : ℚ) = 0 := by
      dsimp [α]
      rw [← hu₀, ← hc₀]
      field_simp [hDw_ev, hQz_ev]
      linear_combination -hev
    exact no_rat_quartic_root_of_zmod hp hquart hu_mod hc_mod hmod

/-- Parity-descent lemma: in a $2$-torsion-free abelian group $G$, if $P, Q, P + Q \notin 2 G$,
then $P$ and $Q$ are $\mathbb{Z}$-linearly independent. -/
private lemma linearIndependent_int_of_not_two_nsmul {G : Type*} [AddCommGroup G]
    (htor2 : ∀ g : G, (2 : ℕ) • g = 0 → g = 0) {P Q : G}
    (hP : ∀ Z : G, P ≠ (2 : ℕ) • Z) (hQ : ∀ Z : G, Q ≠ (2 : ℕ) • Z)
    (hPQ : ∀ Z : G, P + Q ≠ (2 : ℕ) • Z) :
    LinearIndependent ℤ ![P, Q] := by
  have hmain : ∀ k : ℕ, ∀ m n : ℤ, m.natAbs + n.natAbs ≤ k →
      m • P + n • Q = 0 → m = 0 ∧ n = 0 := by
    intro k
    induction k with
    | zero =>
      intro m n hle _
      exact ⟨by omega, by omega⟩
    | succ k ih =>
      intro m n hle hsum
      set m' : ℤ := m / 2
      set n' : ℤ := n / 2
      rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1 <;>
        rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
      · have hm_eq : m = 2 * m' := by omega
        have hn_eq : n = 2 * n' := by omega
        have h2_zero : (2 : ℕ) • (m' • P + n' • Q) = 0 := by
          have hz : (2 : ℤ) • (m' • P + n' • Q) = m • P + n • Q := by
            rw [hm_eq, hn_eq, smul_add, ← mul_smul, ← mul_smul]
          have hcast : ((2 : ℕ) : ℤ) • (m' • P + n' • Q) = 0 := hz.trans hsum
          rwa [natCast_zsmul] at hcast
        have hinner := htor2 _ h2_zero
        by_cases hboth0 : m = 0 ∧ n = 0
        · exact hboth0
        · have hlt : m'.natAbs + n'.natAbs ≤ k := by omega
          obtain ⟨hm'0, hn'0⟩ := ih m' n' hlt hinner
          exact ⟨by omega, by omega⟩
      · exfalso
        have hm_eq : m = 2 * m' := by omega
        have hn_eq : n = 2 * n' + 1 := by omega
        apply hQ (-(m' • P + n' • Q))
        have h1 : Q + (2 : ℤ) • (m' • P + n' • Q) = 0 := by
          calc Q + (2 : ℤ) • (m' • P + n' • Q)
              = (2 * m') • P + (2 * n' + 1) • Q := by
                rw [smul_add, ← mul_smul, ← mul_smul, add_smul, one_smul]; abel
            _ = m • P + n • Q := by rw [← hm_eq, ← hn_eq]
            _ = 0 := hsum
        have h2 : (2 : ℕ) • (-(m' • P + n' • Q)) = -((2 : ℤ) • (m' • P + n' • Q)) := by
          rw [smul_neg, ← natCast_zsmul]; rfl
        rw [h2]
        exact eq_neg_of_add_eq_zero_left h1
      · exfalso
        have hm_eq : m = 2 * m' + 1 := by omega
        have hn_eq : n = 2 * n' := by omega
        apply hP (-(m' • P + n' • Q))
        have h1 : P + (2 : ℤ) • (m' • P + n' • Q) = 0 := by
          calc P + (2 : ℤ) • (m' • P + n' • Q)
              = (2 * m' + 1) • P + (2 * n') • Q := by
                rw [smul_add, ← mul_smul, ← mul_smul, add_smul, one_smul]; abel
            _ = m • P + n • Q := by rw [← hm_eq, ← hn_eq]
            _ = 0 := hsum
        have h2 : (2 : ℕ) • (-(m' • P + n' • Q)) = -((2 : ℤ) • (m' • P + n' • Q)) := by
          rw [smul_neg, ← natCast_zsmul]; rfl
        rw [h2]
        exact eq_neg_of_add_eq_zero_left h1
      · exfalso
        have hm_eq : m = 2 * m' + 1 := by omega
        have hn_eq : n = 2 * n' + 1 := by omega
        apply hPQ (-(m' • P + n' • Q))
        have h1 : (P + Q) + (2 : ℤ) • (m' • P + n' • Q) = 0 := by
          calc (P + Q) + (2 : ℤ) • (m' • P + n' • Q)
              = (2 * m' + 1) • P + (2 * n' + 1) • Q := by
                rw [smul_add, ← mul_smul, ← mul_smul, add_smul, add_smul, one_smul, one_smul]
                abel
            _ = m • P + n • Q := by rw [← hm_eq, ← hn_eq]
            _ = 0 := hsum
        have h2 : (2 : ℕ) • (-(m' • P + n' • Q)) = -((2 : ℤ) • (m' • P + n' • Q)) := by
          rw [smul_neg, ← natCast_zsmul]; rfl
        rw [h2]
        exact eq_neg_of_add_eq_zero_left h1
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  obtain ⟨hg0, hg1⟩ := hmain ((g 0).natAbs + (g 1).natAbs) (g 0) (g 1) le_rfl hg
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-! ### Section 6.1: Sextic Diophantine Triples — Proposition 8 and `.tex:569` Sign Discrepancy -/

/-- Long Weierstrass curve $Y^2 - 9(z^3 + 1) Y = X^3 - 27(z^3 + 1)^2$ of Proposition 8
(lines 560--566) over any commutative ring `R`. -/
@[expose]
def prop8CurveOver {R : Type*} [CommRing R] (z : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := -9 * (z ^ 3 + 1)
  a₄ := 0
  a₆ := -27 * (z ^ 3 + 1) ^ 2

/-- Generic curve of Proposition 8 over $\mathbb{Q}(z)$ (`RatFunc ℚ`). -/
@[expose]
noncomputable def prop8Curve : WeierstrassCurve (RatFunc ℚ) :=
  prop8CurveOver (RatFunc.X : RatFunc ℚ)

/-- Polynomial $c_8(X) = -432 (X^3 + 1)^2 \in \mathbb{Q}[X]$ of the short Mordell model isomorphic
to `prop8Curve`. -/
@[expose]
noncomputable def prop8ShortPoly : ℚ[X] :=
  -432 * (X ^ 3 + 1) ^ 2

private lemma prop8ShortPoly_deg_lc :
    prop8ShortPoly.natDegree = 6 ∧ prop8ShortPoly.leadingCoeff = -432 := by
  have heq : prop8ShortPoly = -432 * X ^ 6 - 864 * X ^ 3 - 432 := by
    dsimp [prop8ShortPoly]; ring
  rw [heq]
  have hd : (-432 * X ^ 6 - 864 * X ^ 3 - 432 : ℚ[X]).natDegree = 6 := by compute_degree!
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd]
  simp [coeff_X_pow]

/-- Admissible change of variables `C_8 = ⟨2, 0, 0, -36(z^3 + 1)⟩` carrying the short Mordell model
$v^2 = u^3 - 432(z^3 + 1)^2$ onto `prop8Curve`. -/
@[expose]
noncomputable def prop8VarChange : WeierstrassCurve.VariableChange (RatFunc ℚ) :=
  ⟨Units.mk0 2 two_ne_zero, 0, 0, -36 * ((RatFunc.X : RatFunc ℚ) ^ 3 + 1)⟩

theorem prop8VarChange_smul :
    prop8VarChange • (mordellCurveOver prop8ShortPoly).baseChange (RatFunc ℚ) = prop8Curve := by
  rw [mordellCurveOver_baseChange_eq]
  ext <;>
    simp only [prop8VarChange, mordellCurveOver, prop8ShortPoly, prop8Curve, prop8CurveOver,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
      map_mul, map_neg, map_ofNat, map_pow, map_add, map_one, RatFunc.algebraMap_X] <;>
    norm_num <;> ring

instance prop8Curve_isElliptic : prop8Curve.IsElliptic := by
  have hc_ne : prop8ShortPoly ≠ 0 := by
    intro h0
    have := (prop8ShortPoly_deg_lc).2
    rw [h0, leadingCoeff_zero] at this
    norm_num at this
  have : ((mordellCurveOver prop8ShortPoly).baseChange (RatFunc ℚ)).IsElliptic :=
    mordellPolyCurve_isElliptic hc_ne
  rw [← prop8VarChange_smul]
  infer_instance

/-- **Proposition 8 (birational equivalence part, lines 560--564)**:
1. If $x^3 + y^3 = z^3 + 1$ and $x + y \neq 0$, then
   $(X_0, Y_0) = \left(\frac{3(z^3+1)}{x+y}, \frac{9(z^3+1)y}{x+y}\right)$ lies on
   `prop8CurveOver z`.
2. Conversely, if $(X_0, Y_0)$ lies on `prop8CurveOver z` with $X_0 \neq 0$, then
   $(x, y) = \left(\frac{9(z^3+1) - Y_0}{3 X_0}, \frac{Y_0}{3 X_0}\right)$ satisfies
   $x^3 + y^3 = z^3 + 1$. -/
theorem prop8_birational {x y z X₀ Y₀ : ℚ} :
    (x ^ 3 + y ^ 3 = z ^ 3 + 1 → x + y ≠ 0 →
      (prop8CurveOver z).toAffine.Equation (3 * (z ^ 3 + 1) / (x + y))
        (9 * (z ^ 3 + 1) * y / (x + y))) ∧
    ((prop8CurveOver z).toAffine.Equation X₀ Y₀ → X₀ ≠ 0 →
      ((9 * (z ^ 3 + 1) - Y₀) / (3 * X₀)) ^ 3 + (Y₀ / (3 * X₀)) ^ 3 = z ^ 3 + 1) := by
  refine ⟨fun hcub hxy ↦ ?_, fun heq hX0 ↦ ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [prop8CurveOver]
    have hcz : z ^ 3 + 1 = x ^ 3 + y ^ 3 := hcub.symm
    rw [hcz]
    field_simp [hxy]; ring
  · rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [prop8CurveOver] at heq
    field_simp [hX0]
    linear_combination 27 * (z ^ 3 + 1) * heq

private lemma irreducible_X2_sub_X_add_1 : Irreducible (X ^ 2 - X + 1 : ℚ[X]) := by
  set p : ℚ[X] := X ^ 2 - X + 1
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_not_unit : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hp_not_unit, fun f g hfg ↦ ?_⟩
  by_contra! hboth
  obtain ⟨hf_nu, hg_nu⟩ := hboth
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfg; rw [hfg, natDegree_zero] at hp_deg; omega
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfg; rw [hfg, natDegree_zero] at hp_deg; omega
  have hf_pos : 0 < f.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hf_ne hf_nu)
  have hg_pos : 0 < g.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hg_nu)
  have hsum : f.natDegree + g.natDegree = 2 := by
    rw [← natDegree_mul hf_ne hg_ne, ← hfg, hp_deg]
  have hf1 : f.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hf1
  have hp_r : p.eval r = 0 := by rw [hfg, eval_mul, hr.eq_zero, zero_mul]
  dsimp [p] at hp_r
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at hp_r
  nlinarith [sq_nonneg (2 * r - 1)]

/-- **Proposition 8 (trivial torsion part, line 565)**: `prop8Curve` has trivial torsion over
$\mathbb{Q}(z)$. -/
theorem prop8Curve_torsion_subsingleton [DecidableEq (RatFunc ℚ)] :
    Subsingleton (AddCommGroup.torsion prop8Curve.toAffine.Point) := by
  have hshort : Subsingleton
      (AddCommGroup.torsion
        ((mordellCurveOver prop8ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point) := by
    refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ ?_⟩
    suffices hzero :
        ∀ R : ((mordellCurveOver prop8ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point,
          IsOfFinAddOrder R → R = 0 by
      exact Subtype.ext ((hzero P hP).trans (hzero Q hQ).symm)
    intro R hR
    cases R with
    | zero => rfl
    | some x y hns =>
      exfalso
      obtain ⟨hc_deg, hc_lc⟩ := prop8ShortPoly_deg_lc
      obtain ⟨A, B, F, hA_ne, hB_ne, hF_ne, hA_deg, hB_deg, hF_deg, hB_sq, hF_rel⟩ :=
        mordellPolyCurve_torsion_deg_two hc_deg hc_lc hns hR
      set p : ℚ[X] := X ^ 2 - X + 1
      have hp_irr : Irreducible p := irreducible_X2_sub_X_add_1
      have hp_prime : Prime p := irreducible_iff_prime.mp hp_irr
      have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
      have hc_fac : prop8ShortPoly = -432 * (X + 1) ^ 2 * p ^ 2 := by
        dsimp [prop8ShortPoly, p]; ring
      by_cases hpA : p ∣ A
      · obtain ⟨K, hK⟩ := hpA
        have hK_ne : K ≠ 0 := fun h0 ↦ hA_ne (by rw [hK, h0, mul_zero])
        have hK_deg : K.natDegree = 0 := by
          have := natDegree_mul hp_prime.ne_zero hK_ne
          rw [← hK, hA_deg, hp_deg] at this
          omega
        set a₂ : ℚ := K.coeff 0
        have hK_C : K = C a₂ := Polynomial.eq_C_of_natDegree_eq_zero hK_deg
        have ha₂_ne : a₂ ≠ 0 := fun h0 ↦ hK_ne (by rw [hK_C, h0, map_zero])
        have hp_dvd_B2 : p ∣ B ^ 2 := by
          rw [hB_sq, hc_fac, hK]
          exact ⟨p ^ 2 * K ^ 3 - 432 * (X + 1) ^ 2 * p, by ring⟩
        obtain ⟨L, hL⟩ := hp_prime.dvd_of_dvd_pow hp_dvd_B2
        have hL_ne : L ≠ 0 := fun h0 ↦ hB_ne (by rw [hL, h0, mul_zero])
        have hL_deg : L.natDegree = 1 := by
          have := natDegree_mul hp_prime.ne_zero hL_ne
          rw [← hL, hB_deg, hp_deg] at this
          omega
        have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_prime.ne_zero
        have hL_sq : L ^ 2 = C (a₂ ^ 3) * p - 432 * (X + 1) ^ 2 := by
          apply mul_left_cancel₀ hp2_ne
          have h1 : p ^ 2 * L ^ 2 = B ^ 2 := by rw [hL]; ring
          rw [h1, hB_sq, hc_fac, hK, hK_C, map_pow]
          ring
        have hFL_rel : F * L ^ 2 = -3888 * C a₂ * (X + 1) ^ 2 * p := by
          apply mul_left_cancel₀ hp2_ne
          have h1 : p ^ 2 * (F * L ^ 2) = F * B ^ 2 := by rw [hL]; ring
          rw [h1, hF_rel, hc_fac, hK, hK_C]
          ring
        have hnot_p_L : ¬ p ∣ L := fun hdvd ↦ by
          have := Polynomial.natDegree_le_of_dvd hdvd hL_ne
          omega
        have hcop_p_L2 : IsCoprime p (L ^ 2) :=
          ((hp_irr.coprime_iff_not_dvd.mpr hnot_p_L)).pow_right
        have hp_dvd_F : p ∣ F :=
          hcop_p_L2.dvd_of_dvd_mul_right
            ⟨-3888 * C a₂ * (X + 1) ^ 2, by linear_combination hFL_rel⟩
        obtain ⟨M, hM⟩ := hp_dvd_F
        have hM_ne : M ≠ 0 := fun h0 ↦ hF_ne (by rw [hM, h0, mul_zero])
        have hM_deg : M.natDegree = 0 := by
          have := natDegree_mul hp_prime.ne_zero hM_ne
          rw [← hM, hF_deg, hp_deg] at this
          omega
        set m : ℚ := M.coeff 0
        have hM_C : M = C m := Polynomial.eq_C_of_natDegree_eq_zero hM_deg
        have hm_ne : m ≠ 0 := fun h0 ↦ hM_ne (by rw [hM_C, h0, map_zero])
        have hML : C m * L ^ 2 = -3888 * C a₂ * (X + 1) ^ 2 := by
          apply mul_left_cancel₀ hp_prime.ne_zero
          rw [hM, hM_C] at hFL_rel
          linear_combination hFL_rel
        have hev_ML := congrArg (Polynomial.eval (-1 : ℚ)) hML
        simp only [eval_mul, eval_pow, eval_C, eval_add, eval_X, eval_one, eval_neg,
          eval_ofNat] at hev_ML
        have hL_ev0 : L.eval (-1 : ℚ) = 0 := by
          have h0 : L.eval (-1 : ℚ) ^ 2 = 0 :=
            mul_left_cancel₀ hm_ne (by linear_combination hev_ML)
          exact sq_eq_zero_iff.mp h0
        have hev_L2 := congrArg (Polynomial.eval (-1 : ℚ)) hL_sq
        simp only [p, eval_sub, eval_mul, eval_pow, eval_C, eval_add, eval_X, eval_one,
          eval_ofNat, hL_ev0] at hev_L2
        have ha₂3 : a₂ ^ 3 = 0 := by linarith
        exact pow_ne_zero 3 ha₂_ne ha₂3
      · have hnot_p_B : ¬ p ∣ B := by
          intro hpB
          obtain ⟨L, hL⟩ := hpB
          have hp_A3 : p ∣ A ^ 3 := by
            refine ⟨p * L ^ 2 + 432 * (X + 1) ^ 2 * p, ?_⟩
            rw [hc_fac, hL] at hB_sq
            linear_combination -hB_sq
          exact hpA (hp_prime.dvd_of_dvd_pow hp_A3)
        have hcop_p2_B2 : IsCoprime (p ^ 2) (B ^ 2) :=
          ((hp_irr.coprime_iff_not_dvd.mpr hnot_p_B).pow_left).pow_right
        have hp2_dvd_F : p ^ 2 ∣ F := by
          refine hcop_p2_B2.dvd_of_dvd_mul_right ?_
          exact ⟨-3888 * (X + 1) ^ 2 * A, by rw [hc_fac] at hF_rel; linear_combination hF_rel⟩
        have hdeg_le := Polynomial.natDegree_le_of_dvd hp2_dvd_F hF_ne
        have hp2_deg : (p ^ 2).natDegree = 4 := by rw [natDegree_pow, hp_deg]
        omega
  exact subsingleton_torsion_of_variableChange prop8VarChange prop8VarChange_smul hshort

/-- Nonsingularity of $P = (3(z^2 - z + 1), 9(z^2 - z + 1))$ on `prop8Curve` (Proposition 8,
line 565). -/
theorem prop8Gen_nonsingular :
    prop8Curve.toAffine.Nonsingular
      (3 * ((RatFunc.X : RatFunc ℚ) ^ 2 - (RatFunc.X : RatFunc ℚ) + 1))
      (9 * ((RatFunc.X : RatFunc ℚ) ^ 2 - (RatFunc.X : RatFunc ℚ) + 1)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp only [prop8Curve, prop8CurveOver]
  ring

/-- The infinite-order point $P = (3(z^2 - z + 1), 9(z^2 - z + 1))$ on `prop8Curve`
(Proposition 8, line 565). -/
@[expose]
noncomputable def prop8Gen : prop8Curve.toAffine.Point :=
  .some _ _ prop8Gen_nonsingular

/-- **Proposition 8 (infinite order part, line 565)**: $P = (3(z^2 - z + 1), 9(z^2 - z + 1))$ has
infinite order on `prop8Curve` over $\mathbb{Q}(z)$. -/
theorem prop8Gen_infinite_order [DecidableEq (RatFunc ℚ)] : ¬ IsOfFinAddOrder prop8Gen := by
  intro htor
  have hEq : (⟨prop8Gen, htor⟩ : AddCommGroup.torsion prop8Curve.toAffine.Point) = 0 :=
    prop8Curve_torsion_subsingleton.elim _ _
  have hval : prop8Gen = 0 := congrArg Subtype.val hEq
  simp [prop8Gen] at hval

/-- Exact pullback of $2P$ on `prop8CurveOver z` ($z \neq 1, z^3 \neq -1$) to
$(x, y) = \left(-\frac{2z^3 + 1}{z^3 - 1}, \frac{z(z^3 + 2)}{z^3 - 1}\right)$ satisfying
$x^3 + y^3 = z^3 + 1$ and $xyz = -\frac{z^2(2z^3 + 1)(z^3 + 2)}{(z^3 - 1)^2}$ (lines 568--575,
with `.tex:569` sign typo repaired). -/
theorem prop8_twoP_pullback {z : ℚ} (hz1 : z ≠ 1) :
    let X_P := 3 * (z ^ 2 - z + 1)
    let Y_P := 9 * (z ^ 2 - z + 1)
    let a₃ := -9 * (z ^ 3 + 1)
    let lam := 3 * X_P ^ 2 / (2 * Y_P + a₃)
    let X₂ := lam ^ 2 - 2 * X_P
    let Y₂ := -lam * (X₂ - X_P) - Y_P - a₃
    let x := (9 * (z ^ 3 + 1) - Y₂) / (3 * X₂)
    let y := Y₂ / (3 * X₂)
    X₂ = 3 * (z ^ 4 + z ^ 2 + 1) / (z - 1) ^ 2 ∧
      Y₂ = 9 * z * (z ^ 3 + 2) * (z ^ 2 - z + 1) / (z - 1) ^ 3 ∧
      x = -(2 * z ^ 3 + 1) / (z ^ 3 - 1) ∧
      y = z * (z ^ 3 + 2) / (z ^ 3 - 1) ∧
      x ^ 3 + y ^ 3 = z ^ 3 + 1 ∧
      x * y * z = -(z ^ 2 * (2 * z ^ 3 + 1) * (z ^ 3 + 2)) / (z ^ 3 - 1) ^ 2 := by
  intro X_P Y_P a₃ lam X₂ Y₂ x y
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hz2_pos : 0 < z ^ 2 - z + 1 := by nlinarith [sq_nonneg (2 * z - 1)]
  have hz2_ne : z ^ 2 - z + 1 ≠ 0 := hz2_pos.ne'
  have hz2_p_pos : 0 < z ^ 2 + z + 1 := by nlinarith [sq_nonneg (2 * z + 1)]
  have hz3_m1 : z ^ 3 - 1 ≠ 0 := by
    have : z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
    rw [this]; exact mul_ne_zero hzm1 hz2_p_pos.ne'
  have hz4_pos : 0 < z ^ 4 + z ^ 2 + 1 := by positivity
  have hden_lam : 2 * Y_P + a₃ = -9 * (z - 1) * (z ^ 2 - z + 1) := by
    dsimp [Y_P, a₃]; ring
  have hlam : lam = -3 * (z ^ 2 - z + 1) / (z - 1) := by
    dsimp [lam]
    rw [hden_lam]
    dsimp [X_P]
    field_simp [hzm1, hz2_ne]; ring
  have hX2 : X₂ = 3 * (z ^ 4 + z ^ 2 + 1) / (z - 1) ^ 2 := by
    dsimp [X₂]
    rw [hlam]
    dsimp [X_P]
    field_simp [hzm1]; ring
  have hY2 : Y₂ = 9 * z * (z ^ 3 + 2) * (z ^ 2 - z + 1) / (z - 1) ^ 3 := by
    dsimp [Y₂]
    rw [hlam, hX2]
    dsimp [X_P, Y_P, a₃]
    field_simp [hzm1]; ring
  have hx_eq : x = -(2 * z ^ 3 + 1) / (z ^ 3 - 1) := by
    dsimp [x]
    rw [hX2, hY2]
    have hz4_ne : z ^ 4 + z ^ 2 + 1 ≠ 0 := hz4_pos.ne'
    generalize hd3 : z ^ 3 - 1 = d3 at hz3_m1 ⊢
    generalize hd4 : z ^ 4 + z ^ 2 + 1 = d4 at hz4_ne ⊢
    field_simp; subst hd3 hd4; ring
  have hy_eq : y = z * (z ^ 3 + 2) / (z ^ 3 - 1) := by
    dsimp [y]
    rw [hX2, hY2]
    have hz4_ne : z ^ 4 + z ^ 2 + 1 ≠ 0 := hz4_pos.ne'
    generalize hd3 : z ^ 3 - 1 = d3 at hz3_m1 ⊢
    generalize hd4 : z ^ 4 + z ^ 2 + 1 = d4 at hz4_ne ⊢
    field_simp; subst hd3 hd4; ring
  refine ⟨hX2, hY2, hx_eq, hy_eq, ?_, ?_⟩
  · rw [hx_eq, hy_eq]
    generalize hd3 : z ^ 3 - 1 = d3 at hz3_m1 ⊢
    field_simp; subst hd3; ring
  · rw [hx_eq, hy_eq]
    generalize hd3 : z ^ 3 - 1 = d3 at hz3_m1 ⊢
    field_simp

/-- Typographical sign discrepancy on `.tex:569`: the printed formula
$x = -\frac{2z^3 - 1}{z^3 - 1}$ for the $x$-coordinate of $2P$ fails $x^3 + y^3 = z^3 + 1$
(e.g. at $z = 2$), whereas $x = -\frac{2z^3 + 1}{z^3 - 1}$ matches both $x^3 + y^3 = z^3 + 1$
and the paper's own product formula `.tex:574`. -/
theorem erratum_line569_twoP_x_sign :
    (-((2 : ℚ) * 2 ^ 3 - 1) / (2 ^ 3 - 1)) ^ 3 +
      ((2 : ℚ) * (2 ^ 3 + 2) / (2 ^ 3 - 1)) ^ 3 ≠ 2 ^ 3 + 1 := by
  norm_num

/-! ### Section 6.1: Sextic Diophantine Triples — Proposition 9 (Rank $\ge 2$) -/

/-- Short Weierstrass curve $Y^2 = X^3 - \frac{27}{4} k^3 (k^3 - 4)$ of Proposition 9
(lines 579--589) over any field `F`. -/
@[expose]
def prop9CurveOver {F : Type*} [Field F] (k : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := -(27 / 4 : F) * k ^ 3 * (k ^ 3 - 4)

instance prop9CurveOver_isCharNeTwoNF {F : Type*} [Field F] (k : F) :
    (prop9CurveOver k).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

/-- Generic curve of Proposition 9 over $\mathbb{Q}(k)$ (`RatFunc ℚ`). -/
@[expose]
noncomputable def prop9Curve : WeierstrassCurve (RatFunc ℚ) :=
  prop9CurveOver (RatFunc.X : RatFunc ℚ)

/-- Polynomial $c_9(X) = -432 X^3 (X^3 - 4) \in \mathbb{Q}[X]$ of the integral short Mordell model
isomorphic to `prop9Curve`. -/
@[expose]
noncomputable def prop9ShortPoly : ℚ[X] :=
  -432 * X ^ 3 * (X ^ 3 - 4)

private lemma prop9ShortPoly_deg_lc :
    prop9ShortPoly.natDegree = 6 ∧ prop9ShortPoly.leadingCoeff = -432 := by
  have heq : prop9ShortPoly = -432 * X ^ 6 + 1728 * X ^ 3 := by
    dsimp [prop9ShortPoly]; ring
  rw [heq]
  have hd : (-432 * X ^ 6 + 1728 * X ^ 3 : ℚ[X]).natDegree = 6 := by compute_degree!
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd]
  simp [coeff_X_pow]

/-- Admissible change of variables `C_9 = ⟨2, 0, 0, 0⟩` carrying $v^2 = u^3 - 432 k^3(k^3 - 4)$
onto `prop9Curve`. -/
@[expose]
noncomputable def prop9VarChange : WeierstrassCurve.VariableChange (RatFunc ℚ) :=
  ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

theorem prop9VarChange_smul :
    prop9VarChange • (mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ) = prop9Curve := by
  rw [mordellCurveOver_baseChange_eq]
  (ext <;>
    simp only [prop9VarChange, mordellCurveOver, prop9ShortPoly, prop9Curve, prop9CurveOver,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
      map_mul, map_neg, map_ofNat, map_pow, map_sub, RatFunc.algebraMap_X] <;>
    norm_num)
  ring

instance prop9Curve_isElliptic : prop9Curve.IsElliptic := by
  have hc_ne : prop9ShortPoly ≠ 0 := by
    intro h0
    have := (prop9ShortPoly_deg_lc).2
    rw [h0, leadingCoeff_zero] at this
    norm_num at this
  have : ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).IsElliptic :=
    mordellPolyCurve_isElliptic hc_ne
  rw [← prop9VarChange_smul]
  infer_instance

/-- **Proposition 9 (birational equivalence part, lines 579--583)** for $x + y = k$ ($k \neq 0$):
1. If $x^3 + y^3 = z^3 + 1$ and $x + y = k$, then
   $(X_0, Y_0) = \left(3 k z, \frac{9}{2} k^2 (2x - k)\right)$ lies on `prop9CurveOver k`.
2. Conversely, if $(X_0, Y_0)$ lies on `prop9CurveOver k` ($k \neq 0$), then
   $x = \frac{k}{2} + \frac{Y_0}{9 k^2}$, $y = \frac{k}{2} - \frac{Y_0}{9 k^2}$, and
   $z = \frac{X_0}{3k}$ satisfy $x + y = k$ and $x^3 + y^3 = z^3 + 1$. -/
theorem prop9_birational {x y z k X₀ Y₀ : ℚ} (hk : k ≠ 0) :
    (x ^ 3 + y ^ 3 = z ^ 3 + 1 → x + y = k →
      (prop9CurveOver k).toAffine.Equation (3 * k * z) (9 / 2 * k ^ 2 * (2 * x - k))) ∧
    ((prop9CurveOver k).toAffine.Equation X₀ Y₀ →
      (k / 2 + Y₀ / (9 * k ^ 2)) + (k / 2 - Y₀ / (9 * k ^ 2)) = k ∧
        (k / 2 + Y₀ / (9 * k ^ 2)) ^ 3 + (k / 2 - Y₀ / (9 * k ^ 2)) ^ 3 =
          (X₀ / (3 * k)) ^ 3 + 1) := by
  refine ⟨fun hcub hsum ↦ ?_, fun heq ↦ ⟨by ring, ?_⟩⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [prop9CurveOver]
    have hy : y = k - x := by linarith
    rw [hy] at hcub
    linear_combination 27 * k ^ 3 * hcub
  · rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [prop9CurveOver] at heq
    field_simp [hk]
    linear_combination 5832 * k ^ 3 * heq

private lemma irreducible_X3_sub_4 : Irreducible (X ^ 3 - 4 : ℚ[X]) := by
  set q : ℚ[X] := X ^ 3 - 4
  have hq_deg : q.natDegree = 3 := by dsimp [q]; compute_degree!
  have hq_not_unit : ¬ IsUnit q := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hq_not_unit, fun f g hfg ↦ ?_⟩
  by_contra! hboth
  obtain ⟨hf_nu, hg_nu⟩ := hboth
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfg; rw [hfg, natDegree_zero] at hq_deg; omega
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfg; rw [hfg, natDegree_zero] at hq_deg; omega
  have hf_pos : 0 < f.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hf_ne hf_nu)
  have hg_pos : 0 < g.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hg_nu)
  have hsum : f.natDegree + g.natDegree = 3 := by
    rw [← natDegree_mul hf_ne hg_ne, ← hfg, hq_deg]
  have hdeg1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
  rcases hdeg1 with hf1 | hg1
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hf1
    have hq_r : q.eval r = 0 := by rw [hfg, eval_mul, hr.eq_zero, zero_mul]
    dsimp [q] at hq_r
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat] at hq_r
    exact rat_cube_ne_four r (by linarith)
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hg1
    have hq_r : q.eval r = 0 := by rw [hfg, eval_mul, hr.eq_zero, mul_zero]
    dsimp [q] at hq_r
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat] at hq_r
    exact rat_cube_ne_four r (by linarith)

/-- Triviality of torsion on the integral short Mordell model $v^2 = u^3 - 432 X^3 (X^3 - 4)$. -/
private lemma prop9ShortCurve_torsion_subsingleton [DecidableEq (RatFunc ℚ)] :
    Subsingleton
      (AddCommGroup.torsion
        ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point) := by
  refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ ?_⟩
  suffices hzero : ∀ R : ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point,
      IsOfFinAddOrder R → R = 0 by
    exact Subtype.ext ((hzero P hP).trans (hzero Q hQ).symm)
  intro R hR
  cases R with
  | zero => rfl
  | some x y hns =>
    exfalso
    obtain ⟨hc_deg, hc_lc⟩ := prop9ShortPoly_deg_lc
    obtain ⟨A, B, F, hA_ne, _, hF_ne, hA_deg, _, hF_deg, hB_sq, hF_rel⟩ :=
      mordellPolyCurve_torsion_deg_two hc_deg hc_lc hns hR
    set q : ℚ[X] := X ^ 3 - 4
    have hq_irr : Irreducible q := irreducible_X3_sub_4
    have hq_prime : Prime q := irreducible_iff_prime.mp hq_irr
    have hq_deg : q.natDegree = 3 := by dsimp [q]; compute_degree!
    have hnot_q_F : ¬ q ∣ F := fun hd ↦ by
      have := Polynomial.natDegree_le_of_dvd hd hF_ne; omega
    have hnot_q_A : ¬ q ∣ A := fun hd ↦ by
      have := Polynomial.natDegree_le_of_dvd hd hA_ne; omega
    have hq_dvd_FB2 : q ∣ F * B ^ 2 := by
      rw [hF_rel]
      dsimp [prop9ShortPoly]
      exact ⟨-3888 * X ^ 3 * A, by ring⟩
    have hq_dvd_B2 : q ∣ B ^ 2 := (hq_prime.dvd_or_dvd hq_dvd_FB2).resolve_left hnot_q_F
    obtain ⟨L, hL⟩ := hq_dvd_B2
    have hq_dvd_A3 : q ∣ A ^ 3 := by
      refine ⟨L + 432 * X ^ 3, ?_⟩
      dsimp [prop9ShortPoly] at hB_sq
      linear_combination -hB_sq + hL
    exact hnot_q_A (hq_prime.dvd_of_dvd_pow hq_dvd_A3)

/-- **Proposition 9 (trivial torsion part, line 584)**: `prop9Curve` has trivial torsion over
$\mathbb{Q}(k)$. -/
theorem prop9Curve_torsion_subsingleton [DecidableEq (RatFunc ℚ)] :
    Subsingleton (AddCommGroup.torsion prop9Curve.toAffine.Point) :=
  subsingleton_torsion_of_variableChange prop9VarChange prop9VarChange_smul
    prop9ShortCurve_torsion_subsingleton

/-- Nonsingularity of $P = \left(3k^2 - 3k, \frac{9}{2} k^2 (k - 2)\right)$ on `prop9Curve`
(Proposition 9, line 586). -/
theorem prop9PointP_nonsingular :
    prop9Curve.toAffine.Nonsingular
      (3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 3 * (RatFunc.X : RatFunc ℚ))
      ((9 / 2 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ 2 *
        ((RatFunc.X : RatFunc ℚ) - 2)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp only [prop9Curve, prop9CurveOver]
  ring

/-- Nonsingularity of $Q = \left(3k^2 + 6k + 9, \frac{9}{2}(k^3 + 4k^2 + 6k + 6)\right)$ on
`prop9Curve` (Proposition 9, line 587). -/
theorem prop9PointQ_nonsingular :
    prop9Curve.toAffine.Nonsingular
      (3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 9)
      ((9 / 2 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 3 +
        4 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 6)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp only [prop9Curve, prop9CurveOver]
  ring

/-- Point $P$ of Proposition 9 (line 586) on `prop9Curve`. -/
@[expose]
noncomputable def prop9PointP : prop9Curve.toAffine.Point :=
  .some _ _ prop9PointP_nonsingular

/-- Point $Q$ of Proposition 9 (line 587) on `prop9Curve`. -/
@[expose]
noncomputable def prop9PointQ : prop9Curve.toAffine.Point :=
  .some _ _ prop9PointQ_nonsingular

/-- Finite-field mod-$p$ certificates verifying that none of the three specialized quartics for
$P'$, $Q'$, and $P' + Q'$ on $v^2 = u^3 - 432 k^3(k^3 - 4)$ has a projective root. -/
private lemma prop9_zmod_certificates :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧
    (∀ a e : ZMod 7, ¬ (a = 0 ∧ e = 0) →
      a ^ 4 - 4 * (3 : ZMod 7) * a ^ 3 * e - 8 * (1 : ZMod 7) * a * e ^ 3 -
        4 * (3 : ZMod 7) * (1 : ZMod 7) * e ^ 4 ≠ 0) ∧
    (∀ a e : ZMod 7, ¬ (a = 0 ∧ e = 0) →
      a ^ 4 - 4 * (6 : ZMod 7) * a ^ 3 * e - 8 * (1 : ZMod 7) * a * e ^ 3 -
        4 * (6 : ZMod 7) * (1 : ZMod 7) * e ^ 4 ≠ 0) ∧
    (∀ a e : ZMod 5, ¬ (a = 0 ∧ e = 0) →
      a ^ 4 - 4 * (4 : ZMod 5) * a ^ 3 * e - 8 * (1 : ZMod 5) * a * e ^ 3 -
        4 * (4 : ZMod 5) * (1 : ZMod 5) * e ^ 4 ≠ 0) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Transport of $\mathbb{Z}$-linear independence of two affine points along `C • W = W'`. -/
private lemma linearIndependent_pair_of_variableChange {F : Type*} [Field F] [DecidableEq F]
    {W W' : WeierstrassCurve F} (C : WeierstrassCurve.VariableChange F) (hC : C • W = W')
    {xP yP xQ yQ : F} (hnsP' : W'.toAffine.Nonsingular xP yP)
    (hnsQ' : W'.toAffine.Nonsingular xQ yQ)
    (hnsP : W.toAffine.Nonsingular ((C.u : F) ^ 2 * xP + C.r)
      ((C.u : F) ^ 3 * yP + (C.u : F) ^ 2 * C.s * xP + C.t))
    (hnsQ : W.toAffine.Nonsingular ((C.u : F) ^ 2 * xQ + C.r)
      ((C.u : F) ^ 3 * yQ + (C.u : F) ^ 2 * C.s * xQ + C.t))
    (hlin : LinearIndependent ℤ
      ![WeierstrassCurve.Affine.Point.some _ _ hnsP,
        WeierstrassCurve.Affine.Point.some _ _ hnsQ]) :
    LinearIndependent ℤ
      ![WeierstrassCurve.Affine.Point.some xP yP hnsP',
        WeierstrassCurve.Affine.Point.some xQ yQ hnsQ'] := by
  subst hC
  let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W C
  have heP : e (.some xP yP hnsP') = .some _ _ hnsP := by simp [e]
  have heQ : e (.some xQ yQ hnsQ') = .some _ _ hnsQ := by simp [e]
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  apply hlin g
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← heP, ← heQ, ← map_zsmul, ← map_add, hg,
    map_zero]

private lemma affine_point_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve R}
    {x₁ y₁ x₂ y₂ : R} {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = .some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private lemma prop9ShortPoly_ne_zero : prop9ShortPoly ≠ 0 := by
  intro h0
  have h := prop9ShortPoly_deg_lc.2
  rw [h0, leadingCoeff_zero] at h
  norm_num at h

private instance prop9ShortCurve_isElliptic :
    ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).IsElliptic :=
  mordellPolyCurve_isElliptic prop9ShortPoly_ne_zero

private noncomputable def prop9ShortX_P : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (12 * X * (X - 1)) / algebraMap ℚ[X] (RatFunc ℚ) 1

private noncomputable def prop9ShortY_P : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (36 * X ^ 2 * (X - 2))

private lemma prop9ShortP_nonsingular :
    ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Nonsingular
      prop9ShortX_P prop9ShortY_P := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, mordellCurveOver_baseChange_eq,
    WeierstrassCurve.Affine.equation_iff]
  simp only [mordellCurveOver, prop9ShortPoly, prop9ShortX_P, prop9ShortY_P, map_mul, map_neg,
    map_ofNat, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
  ring

private noncomputable def prop9ShortX_Q : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (12 * (X ^ 2 + 2 * X + 3)) / algebraMap ℚ[X] (RatFunc ℚ) 1

private noncomputable def prop9ShortY_Q : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (36 * (X ^ 3 + 4 * X ^ 2 + 6 * X + 6))

private lemma prop9ShortQ_nonsingular :
    ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Nonsingular
      prop9ShortX_Q prop9ShortY_Q := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, mordellCurveOver_baseChange_eq,
    WeierstrassCurve.Affine.equation_iff]
  simp only [mordellCurveOver, prop9ShortPoly, prop9ShortX_Q, prop9ShortY_Q, map_mul, map_neg,
    map_ofNat, map_pow, map_sub, map_add, map_one, RatFunc.algebraMap_X]
  ring

private noncomputable def prop9ShortP :
    ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point :=
  .some prop9ShortX_P prop9ShortY_P prop9ShortP_nonsingular

private noncomputable def prop9ShortQ :
    ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point :=
  .some prop9ShortX_Q prop9ShortY_Q prop9ShortQ_nonsingular

private lemma intCast_zmod_eq_of_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) :
    (a : ZMod p) = (b : ZMod p) := by
  apply sub_eq_zero.mp
  rw [← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mpr h

private lemma prop9Short_add_not_two_nsmul [DecidableEq (RatFunc ℚ)] :
    ∀ Z, prop9ShortP + prop9ShortQ ≠ (2 : ℕ) • Z := by
  have hxPQ_ne : prop9ShortX_P ≠ prop9ShortX_Q := by
    intro h
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (12 * X * (X - 1)) =
        algebraMap ℚ[X] (RatFunc ℚ) (12 * (X ^ 2 + 2 * X + 3)) := by
      simpa [prop9ShortX_P, prop9ShortX_Q] using h
    have hp := IsFractionRing.injective ℚ[X] (RatFunc ℚ) h1
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hp
    norm_num at hev
  have hXp1_ne : ((RatFunc.X : RatFunc ℚ) + 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) + 1) = algebraMap ℚ[X] (RatFunc ℚ) (X + 1) := by
      simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    norm_num at hev
  have hsl_PQ' :
      ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.slope
          prop9ShortX_P prop9ShortX_Q prop9ShortY_P prop9ShortY_Q =
        algebraMap ℚ[X] (RatFunc ℚ) (6 * (X ^ 2 + X + 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) (X + 1) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxPQ_ne]
    simp only [prop9ShortX_P, prop9ShortY_P, prop9ShortX_Q, prop9ShortY_Q, map_mul, map_ofNat,
      map_pow, map_add, map_sub, map_one, RatFunc.algebraMap_X]
    have hd_sub : 12 * (RatFunc.X : RatFunc ℚ) * (RatFunc.X - 1) / 1 -
        12 * (RatFunc.X ^ 2 + 2 * RatFunc.X + 3) / 1 = -36 * (RatFunc.X + 1) := by ring
    rw [hd_sub]
    generalize hd : (RatFunc.X : RatFunc ℚ) + 1 = d at hXp1_ne ⊢
    field_simp; subst hd; ring
  have hxPQ'_eq :
      ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.addX
          prop9ShortX_P prop9ShortX_Q
          (((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.slope
            prop9ShortX_P prop9ShortX_Q prop9ShortY_P prop9ShortY_Q) =
        algebraMap ℚ[X] (RatFunc ℚ) (12 * X * (X ^ 3 + X ^ 2 + 2 * X - 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) ((X + 1) ^ 2) := by
    rw [WeierstrassCurve.Affine.addX, hsl_PQ', mordellCurveOver_baseChange_eq]
    simp only [mordellCurveOver, prop9ShortX_P, prop9ShortX_Q, map_mul, map_ofNat, map_pow,
      map_add, map_sub, map_one, RatFunc.algebraMap_X]
    generalize hd : (RatFunc.X : RatFunc ℚ) + 1 = d at hXp1_ne ⊢
    field_simp; subst hd; ring
  rw [prop9ShortP, prop9ShortQ,
    WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := prop9ShortP_nonsingular)
      (h₂ := prop9ShortQ_nonsingular) hxPQ_ne]
  obtain ⟨hp5, _, _, _, hcertPQ⟩ := prop9_zmod_certificates
  exact not_two_nsmul_of_mod_quartic prop9ShortPoly_ne_zero _ hxPQ'_eq
    (k₀ := -4) (u₀ := 304) (c₀ := -1880064) (p := 5) hp5
    (by simp; norm_num) (by simp; norm_num) (by simp [prop9ShortPoly]; norm_num)
    (u_mod := 4) (c_mod := 1)
    ((intCast_zmod_eq_of_dvd (b := 4) (by norm_num)).trans (Int.cast_ofNat _))
    ((intCast_zmod_eq_of_dvd (b := 1) (by norm_num)).trans Int.cast_one)
    hcertPQ

private lemma prop9Short_linearIndependent [DecidableEq (RatFunc ℚ)] :
    LinearIndependent ℤ ![prop9ShortP, prop9ShortQ] := by
  obtain ⟨_, hp7, hcertP, hcertQ, _⟩ := prop9_zmod_certificates
  have hc_mod7 : ((-6966000 : ℤ) : ZMod 7) = 1 :=
    (intCast_zmod_eq_of_dvd (b := 1) (by norm_num)).trans Int.cast_one
  have hP'_not2 : ∀ Z, prop9ShortP ≠ (2 : ℕ) • Z :=
    not_two_nsmul_of_mod_quartic prop9ShortPoly_ne_zero prop9ShortP_nonsingular rfl
      (k₀ := -5) (u₀ := 360) (c₀ := -6966000) (p := 7) hp7
      (by simp) (by simp; norm_num) (by simp [prop9ShortPoly]; norm_num)
      (u_mod := 3) (c_mod := 1)
      ((intCast_zmod_eq_of_dvd (b := 3) (by norm_num)).trans (Int.cast_ofNat _))
      hc_mod7 hcertP
  have hQ'_not2 : ∀ Z, prop9ShortQ ≠ (2 : ℕ) • Z :=
    not_two_nsmul_of_mod_quartic prop9ShortPoly_ne_zero prop9ShortQ_nonsingular rfl
      (k₀ := -5) (u₀ := 216) (c₀ := -6966000) (p := 7) hp7
      (by simp) (by simp; norm_num) (by simp [prop9ShortPoly]; norm_num)
      (u_mod := 6) (c_mod := 1)
      ((intCast_zmod_eq_of_dvd (b := 6) (by norm_num)).trans (Int.cast_ofNat _))
      hc_mod7 hcertQ
  have htor2_free :
      ∀ g : ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Point,
        (2 : ℕ) • g = 0 → g = 0 := fun g hg ↦ by
    have htor : IsOfFinAddOrder g := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, hg⟩
    have hEq : (⟨g, htor⟩ : AddCommGroup.torsion _) = 0 :=
      prop9ShortCurve_torsion_subsingleton.elim _ _
    exact congrArg Subtype.val hEq
  exact linearIndependent_int_of_not_two_nsmul htor2_free hP'_not2 hQ'_not2
    prop9Short_add_not_two_nsmul

private lemma prop9_points_linearIndependent [DecidableEq (RatFunc ℚ)] :
    LinearIndependent ℤ ![prop9PointP, prop9PointQ] := by
  have hxP_map : (prop9VarChange.u : RatFunc ℚ) ^ 2 *
      (3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 3 * (RatFunc.X : RatFunc ℚ)) +
      prop9VarChange.r = prop9ShortX_P := by
    simp only [prop9VarChange, Units.val_mk0, prop9ShortX_P, map_mul, map_ofNat, map_sub,
      map_one, RatFunc.algebraMap_X]
    ring
  have hyP_map : (prop9VarChange.u : RatFunc ℚ) ^ 3 *
      ((9 / 2 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 2)) +
      (prop9VarChange.u : RatFunc ℚ) ^ 2 * prop9VarChange.s *
        (3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 3 * (RatFunc.X : RatFunc ℚ)) +
      prop9VarChange.t = prop9ShortY_P := by
    simp only [prop9VarChange, Units.val_mk0, prop9ShortY_P, map_mul, map_ofNat, map_pow,
      map_sub, RatFunc.algebraMap_X]
    ring
  have hxQ_map : (prop9VarChange.u : RatFunc ℚ) ^ 2 *
      (3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 9) +
      prop9VarChange.r = prop9ShortX_Q := by
    simp only [prop9VarChange, Units.val_mk0, prop9ShortX_Q, map_mul, map_ofNat, map_add,
      map_pow, map_one, RatFunc.algebraMap_X]
    ring
  have hyQ_map : (prop9VarChange.u : RatFunc ℚ) ^ 3 *
      ((9 / 2 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 3 +
        4 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 6)) +
      (prop9VarChange.u : RatFunc ℚ) ^ 2 * prop9VarChange.s *
        (3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 9) +
      prop9VarChange.t = prop9ShortY_Q := by
    simp only [prop9VarChange, Units.val_mk0, prop9ShortY_Q, map_mul, map_ofNat, map_add,
      map_pow, RatFunc.algebraMap_X]
    ring
  have hnsP_map : ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Nonsingular
      ((prop9VarChange.u : RatFunc ℚ) ^ 2 *
        (3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 3 * (RatFunc.X : RatFunc ℚ)) + prop9VarChange.r)
      ((prop9VarChange.u : RatFunc ℚ) ^ 3 *
        ((9 / 2 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) - 2)) +
        (prop9VarChange.u : RatFunc ℚ) ^ 2 * prop9VarChange.s *
          (3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 3 * (RatFunc.X : RatFunc ℚ)) +
        prop9VarChange.t) := by
    rw [hxP_map, hyP_map]; exact prop9ShortP_nonsingular
  have hnsQ_map : ((mordellCurveOver prop9ShortPoly).baseChange (RatFunc ℚ)).toAffine.Nonsingular
      ((prop9VarChange.u : RatFunc ℚ) ^ 2 *
        (3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 9) + prop9VarChange.r)
      ((prop9VarChange.u : RatFunc ℚ) ^ 3 *
        ((9 / 2 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 3 +
          4 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 6)) +
        (prop9VarChange.u : RatFunc ℚ) ^ 2 * prop9VarChange.s *
          (3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 6 * (RatFunc.X : RatFunc ℚ) + 9) +
        prop9VarChange.t) := by
    rw [hxQ_map, hyQ_map]; exact prop9ShortQ_nonsingular
  have hlin_map : LinearIndependent ℤ
      ![WeierstrassCurve.Affine.Point.some _ _ hnsP_map,
        WeierstrassCurve.Affine.Point.some _ _ hnsQ_map] := by
    have h1 : WeierstrassCurve.Affine.Point.some _ _ hnsP_map = prop9ShortP :=
      affine_point_some_eq hxP_map hyP_map
    have h2 : WeierstrassCurve.Affine.Point.some _ _ hnsQ_map = prop9ShortQ :=
      affine_point_some_eq hxQ_map hyQ_map
    rw [h1, h2]
    exact prop9Short_linearIndependent
  exact linearIndependent_pair_of_variableChange prop9VarChange prop9VarChange_smul
    prop9PointP_nonsingular prop9PointQ_nonsingular hnsP_map hnsQ_map hlin_map

/-- **Proposition 9 (independence & rank $\ge 2$ part, lines 584--588)**: $P$ and $Q$ are
$\mathbb{Z}$-linearly independent points of infinite order on `prop9Curve`, so
$\mathrm{rank}_{\mathbb{Z}}\, E_k(\mathbb{Q}(k)) \ge 2$. -/
theorem prop9_points_linearIndependent_and_rank_ge_two [DecidableEq (RatFunc ℚ)] :
    ¬ IsOfFinAddOrder prop9PointP ∧
      ¬ IsOfFinAddOrder prop9PointQ ∧
      LinearIndependent ℤ ![prop9PointP, prop9PointQ] ∧
      (2 : Cardinal) ≤ Module.rank ℤ prop9Curve.toAffine.Point := by
  have hlin := prop9_points_linearIndependent
  have hP_inf : ¬ IsOfFinAddOrder prop9PointP := fun htor ↦ by
    obtain ⟨n, hn_pos, hn_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    have hrel := Fintype.linearIndependent_iff.mp hlin ![((n : ℤ)), 0] (by
      rw [Fin.sum_univ_two]
      simp [natCast_zsmul, hn_zero]) 0
    simp only [Matrix.cons_val_zero, Int.natCast_eq_zero] at hrel
    omega
  have hQ_inf : ¬ IsOfFinAddOrder prop9PointQ := fun htor ↦ by
    obtain ⟨n, hn_pos, hn_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    have hrel := Fintype.linearIndependent_iff.mp hlin ![0, ((n : ℤ))] (by
      rw [Fin.sum_univ_two]
      simp [natCast_zsmul, hn_zero]) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.natCast_eq_zero] at hrel
    omega
  have hrank : (2 : Cardinal) ≤ Module.rank ℤ prop9Curve.toAffine.Point := by
    have hcard := hlin.cardinal_le_rank
    have h2 : ((Fintype.card (Fin 2) : ℕ) : Cardinal) = 2 := by simp
    rwa [Cardinal.mk_fintype, h2] at hcard
  exact ⟨hP_inf, hQ_inf, hlin, hrank⟩

end Papers.arxiv_2604_17018

end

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

public import Papers.arxiv_2604_17018.FirstSecondFamilies
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Third Parametric Family (from a Pell Equation), Propositions 5--7, and Remarks 4--5

This module formalizes Section 5 (lines 400--483) of Alen Andrašek, *On Regular Higher Power
Rational Diophantine Triples* (`arXiv:2604.17018v2`), under standard Lean axioms:

* **Reusable change-of-variables group helpers** (`isOfFinAddOrder_iff_of_variableChange` and
  `subsingleton_torsion_of_variableChange`).
* **Proposition 5 (`prop_pell_infinite_order`, lines 415--428)**: for any $r, p \in \mathbb{Q}$
  with $r \notin \{0, 1, -1\}$ and $p^2 - 3r^2 = 1$, the point
  $P = (r^2 + 1, p r (1 - r^2))$ is a nonsingular point of infinite order on $E_r(\mathbb{Q})$.
* **Section 5 / Remark 4 Pell witnesses** (`pell_convergent_witnesses`, lines 404--413 and
  430--432): $r = 2911$ ($p = 5042$), $r = 10864$ ($p = 18817$, $\alpha = -440480880/18817$), and
  $r = 40545$ ($p = 70226$, $\alpha = -3067553610/35113$).
* **Rational Pell parametrization and the $8$ torsion-translate $s$-expressions** (lines 434--444).
* **Proposition 6 (`\label{sqrt_3 parametrizacija 1}`, `prop_third_family_one`) and Proposition 7
  (`\label{sqrt_3 parametrizacija 2}`, `prop_third_family_two`)**, explicit quartic factorizations
  (lines 471--472), sign distinction ($b < 0$ everywhere in Proposition 7 vs. all-positive triples
  for $u \in (1, 3)$ in Proposition 6).
* **Remark 5 (lines 477--483)**: $r = \frac{2u}{3 - u^2} = \square$ transforms via $x = -2u$ to the
  elliptic curve $y^2 = x^3 - 12x$ over $\mathbb{Q}$, $P = (-2, 4)$ has infinite order, $2P =
  (4, -4)$ gives $u = -2, r = 4 = 2^2$ ($ab + 1 = 2^8$), and produces the positive regular quartic
  witness $(240/49, 833/16, 69745/784)$.
-/

public section

namespace Papers.arxiv_2604_17018

/-! ### Reusable admissible change-of-variables group transport lemmas -/

/-- Transport of finite additive order (`IsOfFinAddOrder`) along an admissible change of variables
`C • W = W'` over a field `F`. -/
theorem isOfFinAddOrder_iff_of_variableChange {F : Type*} [Field F] [DecidableEq F]
    {W W' : WeierstrassCurve F} (C : WeierstrassCurve.VariableChange F) (hC : C • W = W')
    {x y : F} (hns' : W'.toAffine.Nonsingular x y)
    (hns : W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)) :
    IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns') ↔
      IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns) := by
  subst hC
  let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W C
  have he : e (.some x y hns') = .some _ _ hns := by
    simp [e]
  rw [← he]
  simp only [isOfFinAddOrder_iff_nsmul_eq_zero, ← map_nsmul]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.injective (h.trans (map_zero e).symm)⟩

/-- If `W` has trivial torsion over `F` and `C • W = W'`, then `W'` also has trivial torsion over
`F`. -/
theorem subsingleton_torsion_of_variableChange {F : Type*} [Field F] [DecidableEq F]
    {W W' : WeierstrassCurve F} (C : WeierstrassCurve.VariableChange F) (hC : C • W = W')
    (hsub : Subsingleton (AddCommGroup.torsion W.toAffine.Point)) :
    Subsingleton (AddCommGroup.torsion W'.toAffine.Point) := by
  subst hC
  let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W C
  refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ ?_⟩
  have heP : e P ∈ AddCommGroup.torsion W.toAffine.Point := by
    change IsOfFinAddOrder P at hP
    change IsOfFinAddOrder (e P)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
    obtain ⟨n, hn, h0⟩ := hP
    exact ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩
  have heQ : e Q ∈ AddCommGroup.torsion W.toAffine.Point := by
    change IsOfFinAddOrder Q at hQ
    change IsOfFinAddOrder (e Q)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hQ ⊢
    obtain ⟨n, hn, h0⟩ := hQ
    exact ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩
  have hEq : (⟨e P, heP⟩ : AddCommGroup.torsion W.toAffine.Point) = ⟨e Q, heQ⟩ :=
    hsub.elim _ _
  ext
  exact e.injective (congrArg Subtype.val hEq)

/-! ### Proposition 5 (`\label{sqrt3_pell}`, lines 415--428) -/

/-- Integral Weierstrass model `pellIntCurve a b` obtained from `mainCurveAt (a / b)` via
`(x', y') = (b^4 x, b^6 y)`. -/
@[expose]
def pellIntCurve (a b : ℤ) : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := -(b ^ 4 + a ^ 4)
  a₃ := 0
  a₄ := -4 * a ^ 4 * b ^ 4
  a₆ := 4 * a ^ 4 * b ^ 4 * (a ^ 4 + b ^ 4)

/-- Rational Weierstrass model matching `(pellIntCurve a b).baseChange ℚ`. -/
@[expose]
def pellRatCurve (a b : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -((b : ℚ) ^ 4 + (a : ℚ) ^ 4)
  a₃ := 0
  a₄ := -4 * (a : ℚ) ^ 4 * (b : ℚ) ^ 4
  a₆ := 4 * (a : ℚ) ^ 4 * (b : ℚ) ^ 4 * ((a : ℚ) ^ 4 + (b : ℚ) ^ 4)

theorem pellIntCurve_baseChange_eq (a b : ℤ) :
    (pellIntCurve a b).baseChange ℚ = pellRatCurve a b := by
  ext <;> simp [pellIntCurve, pellRatCurve]

instance pellIntCurve_isCharNeTwoNF (a b : ℤ) : (pellIntCurve a b).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

instance pellRatCurve_isCharNeTwoNF (a b : ℤ) : (pellRatCurve a b).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

instance pellIntCurve_baseChange_isCharNeTwoNF (a b : ℤ) :
    ((pellIntCurve a b).baseChange ℚ).IsCharNeTwoNF where
  a₁ := by simp [pellIntCurve]
  a₃ := by simp [pellIntCurve]

private lemma pellIntCurve_isElliptic {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hanb : a ≠ -b) : ((pellIntCurve a b).baseChange ℚ).IsElliptic := by
  rw [pellIntCurve_baseChange_eq]
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hcalc : (pellRatCurve a b).Δ =
      256 * (a : ℚ) ^ 4 * (b : ℚ) ^ 4 * ((a : ℚ) ^ 4 - (b : ℚ) ^ 4) ^ 4 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
    simp only [pellRatCurve]
    ring
  rw [hcalc]
  have ha_q : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hab_diff : (a : ℚ) ^ 4 - (b : ℚ) ^ 4 ≠ 0 := by
    have hfac : (a : ℚ) ^ 4 - (b : ℚ) ^ 4 =
        ((a : ℚ) - (b : ℚ)) * ((a : ℚ) + (b : ℚ)) * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) := by ring
    rw [hfac]
    have h1 : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have h2 : (a : ℚ) + (b : ℚ) ≠ 0 := by
      intro h0
      apply hanb
      exact Int.cast_injective (α := ℚ) (by push_cast; linarith)
    have h3 : 0 < (a : ℚ) ^ 2 + (b : ℚ) ^ 2 :=
      add_pos (sq_pos_of_ne_zero ha_q) (sq_pos_of_ne_zero hb_q)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha_q))
    (pow_ne_zero 4 hb_q)) (pow_ne_zero 4 hab_diff)

/-- Nonsingularity of $P = (r^2 + 1, p r (1 - r^2))$ on `mainCurveAt r` whenever
$p^2 - 3r^2 = 1$ and $r \notin \{0, 1, -1\}$ (Proposition 5, lines 421--428). -/
theorem pellPoint_nonsingular {r p : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hpell : p ^ 2 - 3 * r ^ 2 = 1) :
    (mainCurveAt r).toAffine.Nonsingular (r ^ 2 + 1) (p * r * (1 - r ^ 2)) := by
  have : (mainCurveAt r).IsElliptic := mainCurveAt_isElliptic hr0 hr1 hrn1
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, mainCurveOver_equation_iff]
  linear_combination r ^ 2 * (1 - r ^ 2) ^ 2 * hpell

/-- Point $P = (r^2 + 1, p r (1 - r^2))$ on `mainCurveAt r` (Proposition 5, line 416). -/
@[expose]
noncomputable def pellPoint {r p : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hpell : p ^ 2 - 3 * r ^ 2 = 1) : (mainCurveAt r).toAffine.Point :=
  .some (r ^ 2 + 1) (p * r * (1 - r ^ 2)) (pellPoint_nonsingular hr0 hr1 hrn1 hpell)

/-- **Proposition 5 (`prop_pell_infinite_order`, lines 415--428)**: for any $r, p \in \mathbb{Q}$
with $r \notin \{0, 1, -1\}$ and $p^2 - 3r^2 = 1$, the point $P = (r^2 + 1, p r (1 - r^2))$ has
infinite order on $E_r(\mathbb{Q})$. -/
theorem prop_pell_infinite_order {r p : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hpell : p ^ 2 - 3 * r ^ 2 = 1) :
    ¬ IsOfFinAddOrder (pellPoint hr0 hr1 hrn1 hpell) := by
  set a : ℤ := r.num
  set b : ℤ := (r.den : ℤ)
  have hb_pos : 0 < b := Int.natCast_pos.mpr r.den_pos
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
  have ha_ne : a ≠ 0 := fun h0 ↦ hr0 (by rw [hr_eq, h0]; simp)
  have hab : a ≠ b := fun h ↦ hr1 (by rw [hr_eq, h, div_self hb_q])
  have hanb : a ≠ -b := fun h ↦ hrn1 (by rw [hr_eq, h, Int.cast_neg, neg_div, div_self hb_q])
  have hcop_ab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr r.reduced
  -- Write p = c / b with c ∈ ℤ and c^2 = 3 a^2 + b^2
  have hp2_b2 : (p * (b : ℚ)) ^ 2 = (3 * a ^ 2 + b ^ 2 : ℤ) := by
    have h1 : p ^ 2 = 3 * ((a : ℚ) / (b : ℚ)) ^ 2 + 1 := by
      rw [← hr_eq]; linear_combination hpell
    push_cast
    field_simp [hb_q] at h1 ⊢
    linear_combination h1
  set pb := p * (b : ℚ)
  have hpb_int : pb.den = 1 := by
    by_contra hden_gt
    have hgt1 : 1 < pb.den := by have := pb.den_pos; omega
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    have hnd : (pb.num : ℚ) ^ 2 = (3 * a ^ 2 + b ^ 2 : ℤ) * (pb.den : ℚ) ^ 2 := by
      have hdiv : (pb.num : ℚ) ^ 2 / (pb.den : ℚ) ^ 2 = (3 * a ^ 2 + b ^ 2 : ℤ) := by
        rw [← div_pow, Rat.num_div_den, hp2_b2]
      exact (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr pb.den_pos.ne'))).mp hdiv
    have hz : pb.num ^ 2 = (3 * a ^ 2 + b ^ 2) * (pb.den : ℤ) ^ 2 := by exact_mod_cast hnd
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_pr
    have hq_den : (q : ℤ) ∣ (pb.den : ℤ) := Int.natCast_dvd_natCast.mpr hq_dvd
    have hq_num : (q : ℤ) ∣ pb.num :=
      hq_int.dvd_of_dvd_pow (n := 2) (dvd_trans hq_den
        ⟨(3 * a ^ 2 + b ^ 2) * (pb.den : ℤ), by linear_combination hz⟩)
    have hg : q ∣ pb.num.natAbs.gcd pb.den :=
      Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hq_num)) hq_dvd
    rw [pb.reduced] at hg
    exact hq_pr.not_dvd_one hg
  set c : ℤ := pb.num
  have hpb_eq : pb = (c : ℚ) := by
    have := Rat.num_div_den pb
    rw [hpb_int, Nat.cast_one, div_one] at this
    exact this.symm
  have hp_eq : p = (c : ℚ) / (b : ℚ) := by
    have : p * (b : ℚ) = (c : ℚ) := hpb_eq
    exact (eq_div_iff hb_q).mpr this
  have hc_sq : c ^ 2 = 3 * a ^ 2 + b ^ 2 := by
    have hq : (c : ℚ) ^ 2 = (3 * a ^ 2 + b ^ 2 : ℤ) := by rw [← hpb_eq, hp2_b2]
    exact_mod_cast hq
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0] at hc_sq
    have : 0 < 3 * a ^ 2 + b ^ 2 :=
      add_pos (mul_pos (by positivity) (sq_pos_of_ne_zero ha_ne)) (sq_pos_of_pos hb_pos)
    linarith
  -- Variable change C : u = b^2 sending mainCurveAt r -> (pellIntCurve a b).baseChange ℚ
  have : ((pellIntCurve a b).baseChange ℚ).IsElliptic :=
    pellIntCurve_isElliptic ha_ne hb_ne hab hanb
  let u_unit : ℚˣ := Units.mk0 ((b : ℚ) ^ 2) (pow_ne_zero 2 hb_q)
  let C : WeierstrassCurve.VariableChange ℚ := ⟨u_unit, 0, 0, 0⟩
  have hC : C • ((pellIntCurve a b).baseChange ℚ) = mainCurveAt r := by
    rw [pellIntCurve_baseChange_eq]
    ext <;>
      simp only [C, u_unit, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
        pellRatCurve, mainCurveAt_def, mainCurveOver_a₁, mainCurveOver_a₂, mainCurveOver_a₃,
        mainCurveOver_a₄, mainCurveOver_a₆, hr_eq] <;>
      field
  set x' : ℚ := (b : ℚ) ^ 2 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)
  set y' : ℚ := (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * ((b : ℚ) ^ 2 - (a : ℚ) ^ 2)
  have hx'_map : ((C.u : ℚ) ^ 2 * (r ^ 2 + 1) + C.r) = x' := by
    dsimp [C, u_unit, x']
    rw [hr_eq]
    field
  have hy'_map : ((C.u : ℚ) ^ 3 * (p * r * (1 - r ^ 2)) + (C.u : ℚ) ^ 2 * C.s * (r ^ 2 + 1) +
      C.t) = y' := by
    dsimp [C, u_unit, y']
    rw [hr_eq, hp_eq]
    field
  have hns_int : ((pellIntCurve a b).baseChange ℚ).toAffine.Nonsingular x' y' := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, pellIntCurve_baseChange_eq,
      WeierstrassCurve.Affine.equation_iff]
    simp only [pellRatCurve, x', y']
    have hcq : (c : ℚ) ^ 2 = 3 * (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by exact_mod_cast hc_sq
    linear_combination (a : ℚ) ^ 2 * (b : ℚ) ^ 4 * ((b : ℚ) ^ 2 - (a : ℚ) ^ 2) ^ 2 * hcq
  have hns_map : ((pellIntCurve a b).baseChange ℚ).toAffine.Nonsingular
      ((C.u : ℚ) ^ 2 * (r ^ 2 + 1) + C.r)
      ((C.u : ℚ) ^ 3 * (p * r * (1 - r ^ 2)) + (C.u : ℚ) ^ 2 * C.s * (r ^ 2 + 1) + C.t) := by
    rwa [hx'_map, hy'_map]
  intro htor_P
  have htor_int : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x' y' hns_int) := by
    have h1 := (isOfFinAddOrder_iff_of_variableChange C hC
      (pellPoint_nonsingular hr0 hr1 hrn1 hpell) hns_map).mp htor_P
    convert h1 using 2
    · exact hx'_map.symm
    · exact hy'_map.symm
  have htor_2P' : IsOfFinAddOrder
      ((2 : ℕ) • WeierstrassCurve.Affine.Point.some x' y' hns_int) := htor_int.nsmul
  have hb2_a2 : (b : ℚ) ^ 2 - (a : ℚ) ^ 2 ≠ 0 := by
    have hfac : (b : ℚ) ^ 2 - (a : ℚ) ^ 2 = ((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ)) := by ring
    rw [hfac]
    have hsub_ne : (b : ℚ) - (a : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hab (Int.cast_injective h.symm))
    have hadd_ne : (b : ℚ) + (a : ℚ) ≠ 0 :=
      fun h0 ↦ hanb (Int.cast_injective (α := ℚ) (by push_cast; linarith))
    exact mul_ne_zero hsub_ne hadd_ne
  have ha_q : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  have hc_q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  have hy'_ne : y' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha_q (pow_ne_zero 2 hb_q)) hc_q) hb2_a2
  have hy'_not_neg : y' ≠ ((pellIntCurve a b).baseChange ℚ).toAffine.negY x' y' := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy'_ne (by linear_combination h / 2)
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy'_not_neg] at htor_2P'
  set x₂ := ((pellIntCurve a b).baseChange ℚ).toAffine.addX x' x'
    (((pellIntCurve a b).baseChange ℚ).toAffine.slope x' x' y' y')
  have h4x2_int : ∃ z : ℤ, (z : ℚ) = 4 * x₂ := by
    rcases WeierstrassCurve.isInteger_or_order_two_of_torsion_rat _ htor_2P' with
      ⟨⟨z, hz⟩, _⟩ | ⟨_, ⟨z, hz⟩, _⟩
    · refine ⟨4 * z, ?_⟩
      push_cast
      exact congrArg (4 * ·) hz
    · exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := h4x2_int
  set N : ℤ := (b ^ 4 + 5 * a ^ 2 * b ^ 2 + 2 * a ^ 4) ^ 2 +
    4 * a ^ 2 * c ^ 2 * (a ^ 4 - 2 * a ^ 2 * b ^ 2 - b ^ 4)
  have hsl_eq : ((pellIntCurve a b).baseChange ℚ).toAffine.slope x' x' y' y' =
      ((b : ℚ) ^ 4 + 5 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 2 * (a : ℚ) ^ 4) /
        (2 * (a : ℚ) * (c : ℚ)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy'_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, pellIntCurve_baseChange_eq]
    simp only [pellRatCurve, x', y']
    have hfac_num : 3 * ((b : ℚ) ^ 2 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) ^ 2 +
        2 * -((b : ℚ) ^ 4 + (a : ℚ) ^ 4) * ((b : ℚ) ^ 2 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) +
        -4 * (a : ℚ) ^ 4 * (b : ℚ) ^ 4 - 0 * ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) *
          ((b : ℚ) ^ 2 - (a : ℚ) ^ 2)) =
        (b : ℚ) ^ 2 * ((b : ℚ) ^ 2 - (a : ℚ) ^ 2) *
          ((b : ℚ) ^ 4 + 5 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 2 * (a : ℚ) ^ 4) := by ring
    rw [hfac_num]
    generalize hd : (b : ℚ) ^ 2 - (a : ℚ) ^ 2 = d at hb2_a2 ⊢
    field_simp; ring
  have hx2_formula : (a : ℚ) ^ 2 * (c : ℚ) ^ 2 * (4 * x₂) = (N : ℚ) := by
    dsimp only [x₂]
    rw [WeierstrassCurve.Affine.addX, hsl_eq, pellIntCurve_baseChange_eq]
    simp only [pellRatCurve, x', N]
    push_cast
    field_simp; ring
  rw [← hz] at hx2_formula
  have hz_eq : a ^ 2 * c ^ 2 * z = N := by exact_mod_cast hx2_formula
  have ha2_dvd_b8 : a ^ 2 ∣ b ^ 8 := by
    refine ⟨c ^ 2 * z - (10 * b ^ 6 + 29 * a ^ 2 * b ^ 4 + 20 * a ^ 4 * b ^ 2 + 4 * a ^ 6 +
      4 * c ^ 2 * (a ^ 4 - 2 * a ^ 2 * b ^ 2 - b ^ 4)), ?_⟩
    dsimp [N] at hz_eq
    linear_combination -hz_eq
  have ha2_unit : IsUnit (a ^ 2) :=
    (hcop_ab.pow (m := 2) (n := 8)).isUnit_of_dvd' (dvd_refl _) ha2_dvd_b8
  have ha2_eq1 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp ha2_unit with h1 | hm1
    · exact h1
    · exfalso; linarith [sq_nonneg a]
  have hc2_b2 : b ^ 2 = c ^ 2 - 3 := by linarith [hc_sq, ha2_eq1]
  have hc2_dvd_16 : c ^ 2 ∣ 16 := by
    have hN_c : N - 16 = c ^ 2 * (c ^ 2 * (c ^ 2 - 3) ^ 2) := by
      dsimp [N]
      have ha4 : a ^ 4 = 1 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2_eq1]; ring
      have hb4 : b ^ 4 = (c ^ 2 - 3) ^ 2 := by
        rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hc2_b2]
      rw [ha4, ha2_eq1, hb4, hc2_b2]; ring
    refine ⟨a ^ 2 * z - c ^ 2 * (c ^ 2 - 3) ^ 2, ?_⟩
    linear_combination -hz_eq - hN_c
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hc_abs_le : |c| ≤ 4 := by
    have hc2_le : c ^ 2 ≤ 16 := Int.le_of_dvd (by positivity) hc2_dvd_16
    nlinarith [sq_abs c, abs_nonneg c]
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
  set ca := |c|
  have hca_sq : ca ^ 2 = c ^ 2 := sq_abs c
  rw [← hca_sq] at hc2_dvd_16 hc2_b2
  have hca_ge1 : 1 ≤ ca := hc_abs_pos
  have hca_le4 : ca ≤ 4 := hc_abs_le
  interval_cases ca
  · nlinarith [sq_nonneg b]
  · have hb2_eq1 : b ^ 2 = 1 := by linarith
    have hb_eq1 : b = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha2_eq1 with ha1 | han1
    · exact hab (ha1.trans hb_eq1.symm)
    · exact hanb (by linarith)
  · norm_num at hc2_dvd_16
  · have hb2_13 : b ^ 2 = 13 := by linarith
    have hb_gt3 : 3 < b := by nlinarith
    have hb_lt4 : b < 4 := by nlinarith
    omega

/-! ### Section 5 / Remark 4 Pell Convergent Witnesses (lines 404--413, 430--432) -/

/-- Explicit integer solutions to $p^2 - 3r^2 = 1$ highlighted in Section 5
and Remark 4:
1. $r = 2911, p = 5042$ (Remark 4, line 431), giving an infinite-order point on
   $E_{2911}(\mathbb{Q})$;
2. $r = 10864, p = 18817$ (line 404), with torsion-translate parameter $\alpha = -440480880/18817$;
3. $r = 40545, p = 70226 = 2 \cdot 35113$ (line 404), with torsion-translate parameter
   $\alpha = -3067553610/35113$. -/
theorem pell_convergent_witnesses :
    ((5042 : ℚ) ^ 2 - 3 * (2911 : ℚ) ^ 2 = 1 ∧
      ¬ IsOfFinAddOrder (pellPoint (r := 2911) (p := 5042)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))) ∧
    ((18817 : ℚ) ^ 2 - 3 * (10864 : ℚ) ^ 2 = 1 ∧
      -1 / mainCurveT (10864 : ℚ) ((10864 : ℚ) ^ 2 + 1)
        ((18817 : ℚ) * 10864 * (1 - (10864 : ℚ) ^ 2)) - 10864 = -440480880 / 18817) ∧
    ((70226 : ℚ) ^ 2 - 3 * (40545 : ℚ) ^ 2 = 1 ∧
      -1 / mainCurveT (40545 : ℚ) ((40545 : ℚ) ^ 2 + 1)
        ((70226 : ℚ) * 40545 * (1 - (40545 : ℚ) ^ 2)) - 40545 = -3067553610 / 35113) := by
  refine ⟨⟨by norm_num, prop_pell_infinite_order _ _ _ _⟩,
    ⟨by norm_num, by rw [mainCurveT_def]; norm_num⟩,
    ⟨by norm_num, by rw [mainCurveT_def]; norm_num⟩⟩

/-! ### Rational Pell Parametrization, 8 Torsion $s$-Values, and Propositions 6 & 7 -/

private lemma rat_sq_sub_sq_ne_zero {u c : ℚ} (h1 : u ≠ c) (h2 : u ≠ -c) :
    u ^ 2 - c ^ 2 ≠ 0 := by
  have hfac : u ^ 2 - c ^ 2 = (u - c) * (u + c) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (fun h ↦ h2 (by linarith))

private lemma rat_sq_sub_nine_ne_zero {u : ℚ} (hu3 : u ≠ 3) (hun3 : u ≠ -3) :
    u ^ 2 - 9 ≠ 0 := by
  have h := rat_sq_sub_sq_ne_zero hu3 hun3
  norm_num at h
  exact h

/-- Rational parametrization $(r, p) = \left(\frac{2u}{3 - u^2}, \frac{3 + u^2}{3 - u^2}\right)$
of $p^2 - 3r^2 = 1$, together with the explicit $s$- and $t$-formulas on `.tex:435--443` generating
the $8$ torsion-translate $s$-values
$\left\{\pm\frac{u^4-9}{8u^2}, \pm\frac{8u^2}{u^4-9}, \pm\frac{2u(u^2-3)}{u^4+2u^2+9},
\pm\frac{u^4+2u^2+9}{2u(u^2-3)}\right\}$. -/
theorem pell_rational_parametrization_and_eight_s {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hun1 : u ≠ -1) (hu3 : u ≠ 3) (hun3 : u ≠ -3) :
    let r := 2 * u / (3 - u ^ 2)
    let p := (3 + u ^ 2) / (3 - u ^ 2)
    let x := r ^ 2 + 1
    let y := p * r * (1 - r ^ 2)
    p ^ 2 - 3 * r ^ 2 = 1 ∧
      mainCurveS r x = 2 * u * (u ^ 2 - 3) / (u ^ 4 + 2 * u ^ 2 + 9) ∧
      mainCurveT r x y = -(u ^ 4 - 9) / (8 * u ^ 2) := by
  intro r p x y
  have h3_u2 : 3 - u ^ 2 ≠ 0 := by
    intro h
    apply rat_not_isSquare_three
    exact ⟨u, by linear_combination h⟩
  have hu4_2u2_9 : u ^ 4 + 2 * u ^ 2 + 9 ≠ 0 := by positivity
  have hum1 : u ^ 2 - 1 ≠ 0 := by simpa using rat_sq_sub_sq_ne_zero hu1 hun1
  have hum9 : u ^ 2 - 9 ≠ 0 := rat_sq_sub_nine_ne_zero hu3 hun3
  have hx_m_2r4 : x - 2 * r ^ 4 ≠ 0 := by
    dsimp [x, r]
    have hsim : (2 * u / (3 - u ^ 2)) ^ 2 + 1 - 2 * (2 * u / (3 - u ^ 2)) ^ 4 =
        (u ^ 2 - 1) * (u ^ 2 - 9) * (u ^ 4 + 2 * u ^ 2 + 9) / (3 - u ^ 2) ^ 4 := by
      field_simp [h3_u2]; ring
    rw [hsim]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hum1 hum9) hu4_2u2_9)
      (pow_ne_zero 4 h3_u2)
  have hx_m_r4_1 : x - r ^ 4 - 1 ≠ 0 := by
    dsimp [x, r]
    have hsim : (2 * u / (3 - u ^ 2)) ^ 2 + 1 - (2 * u / (3 - u ^ 2)) ^ 4 - 1 =
        4 * u ^ 2 * (u ^ 2 - 1) * (u ^ 2 - 9) / (3 - u ^ 2) ^ 4 := by
      field_simp [h3_u2]; ring
    rw [hsim]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0))
      hum1) hum9) (pow_ne_zero 4 h3_u2)
  refine ⟨by dsimp [p, r]; generalize hd : 3 - u ^ 2 = d at h3_u2 ⊢; field_simp; subst hd; ring,
    ?_, ?_⟩
  · rw [mainCurveS_def, div_eq_div_iff hx_m_2r4 hu4_2u2_9]
    dsimp [x, r]
    generalize hd : 3 - u ^ 2 = d at h3_u2 ⊢
    field_simp; subst hd; ring
  · have hr_ne : r ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hu0) h3_u2
    rw [mainCurveT_def, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hr_ne) hx_m_r4_1)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0))]
    dsimp [y, x, p, r]
    generalize hd : 3 - u ^ 2 = d at h3_u2 ⊢
    field_simp; subst hd; ring

/-- Explicit quartic factorizations noted below Proposition 7 (lines 471--472). -/
theorem thirdFamily_quartic_factorizations (u : ℚ) :
    u ^ 4 + 2 * u ^ 2 + 9 = (u ^ 2 + 2 * u + 3) * (u ^ 2 - 2 * u + 3) ∧
      u ^ 8 + 46 * u ^ 4 + 81 =
        (u ^ 4 + 2 * u ^ 3 + 2 * u ^ 2 - 6 * u + 9) *
          (u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 6 * u + 9) :=
  ⟨by ring, by ring⟩

/-- First element $a(u)$ of Proposition 6 (`\label{sqrt_3 parametrizacija 1}`, line 449). -/
@[expose]
def thirdFamilyOneA (u : ℚ) : ℚ :=
  -4 * (u ^ 2 - 9) * (u ^ 2 - 1) * u ^ 2 / (u ^ 4 - 9) ^ 2

/-- Second element $b(u)$ of Proposition 6 (`\label{sqrt_3 parametrizacija 1}`, line 450). -/
@[expose]
def thirdFamilyOneB (u : ℚ) : ℚ :=
  (u ^ 4 - 2 * u ^ 2 + 9) * (u ^ 2 + 3) ^ 2 / (4 * (u ^ 2 - 3) ^ 2 * u ^ 2)

/-- Third element $c(u)$ of Proposition 6 (`\label{sqrt_3 parametrizacija 1}`, line 451). -/
@[expose]
def thirdFamilyOneC (u : ℚ) : ℚ :=
  (u ^ 8 + 46 * u ^ 4 + 81) * (u ^ 2 + 9) * (u ^ 2 + 1) / (4 * (u ^ 4 - 9) ^ 2 * u ^ 2)

/-- First element $a(u)$ of Proposition 7 (`\label{sqrt_3 parametrizacija 2}`, line 461). -/
@[expose]
def thirdFamilyTwoA (u : ℚ) : ℚ :=
  (u ^ 4 + 2 * u ^ 2 + 9) ^ 2 * (u ^ 2 - 1) * (u ^ 2 - 9) / (64 * (u ^ 2 - 3) ^ 2 * u ^ 4)

/-- Second element $b(u)$ of Proposition 7 (`\label{sqrt_3 parametrizacija 2}`, line 462). -/
@[expose]
def thirdFamilyTwoB (u : ℚ) : ℚ :=
  -64 * (u ^ 4 - 2 * u ^ 2 + 9) * u ^ 4 / ((u ^ 4 + 2 * u ^ 2 + 9) ^ 2 * (u ^ 2 - 3) ^ 2)

/-- Third element $c(u)$ of Proposition 7 (`\label{sqrt_3 parametrizacija 2}`, line 463). -/
@[expose]
def thirdFamilyTwoC (u : ℚ) : ℚ :=
  (u ^ 8 + 46 * u ^ 4 + 81) * (u ^ 2 + 9) * (u ^ 2 + 1) * (u ^ 2 - 3) ^ 2 /
    (64 * (u ^ 4 + 2 * u ^ 2 + 9) ^ 2 * u ^ 4)

/-- **Proposition 6 (`\label{sqrt_3 parametrizacija 1}`, lines 445--455)**: for every
$u \in \mathbb{Q} \setminus \{0, 1, -1, 3, -3\}$, setting $(r, s) = \left(\frac{2u}{3 - u^2},
\frac{8u^2}{u^4 - 9}\right)$ yields `(thirdFamilyOneA u, thirdFamilyOneB u, thirdFamilyOneC u)`,
which is an ordered regular rational quartic Diophantine triple. -/
theorem prop_third_family_one {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hun1 : u ≠ -1)
    (hu3 : u ≠ 3) (hun3 : u ≠ -3) :
    let r := 2 * u / (3 - u ^ 2)
    let s := 8 * u ^ 2 / (u ^ 4 - 9)
    regTripleA r s = thirdFamilyOneA u ∧
      (r ^ 4 - 1) / regTripleA r s = thirdFamilyOneB u ∧
      (s ^ 4 - 1) / regTripleA r s = thirdFamilyOneC u ∧
      IsRegularQuarticTripleOrdered (thirdFamilyOneA u) (thirdFamilyOneB u)
        (thirdFamilyOneC u) := by
  intro r s
  have h3_u2 : 3 - u ^ 2 ≠ 0 := fun h ↦ rat_not_isSquare_three ⟨u, by linear_combination h⟩
  have hu2_m3 : u ^ 2 - 3 ≠ 0 := fun h ↦ h3_u2 (by linarith)
  have hu4_m9 : u ^ 4 - 9 ≠ 0 := by
    have : u ^ 4 - 9 = (u ^ 2 - 3) * (u ^ 2 + 3) := by ring
    rw [this]; exact mul_ne_zero hu2_m3 (by positivity)
  have hum1 : u ^ 2 - 1 ≠ 0 := by simpa using rat_sq_sub_sq_ne_zero hu1 hun1
  have hum9 : u ^ 2 - 9 ≠ 0 := rat_sq_sub_nine_ne_zero hu3 hun3
  have hr1 : r ≠ 1 := by
    intro h
    have hc : 2 * u = 3 - u ^ 2 := (div_eq_one_iff_eq h3_u2).mp h
    have hf : (u - 1) * (u + 3) = 0 := by linear_combination hc
    exact mul_ne_zero (sub_ne_zero.mpr hu1) (fun h0 ↦ hun3 (by linarith)) hf
  have hrn1 : r ≠ -1 := by
    intro h
    have hc : 2 * u = -(3 - u ^ 2) := by linear_combination (div_eq_iff h3_u2).mp h
    have hf : (u + 1) * (u - 3) = 0 := by linear_combination -hc
    exact mul_ne_zero (fun h0 ↦ hun1 (by linarith)) (sub_ne_zero.mpr hu3) hf
  have hs1 : s ≠ 1 := by
    intro h
    have hc : 8 * u ^ 2 = u ^ 4 - 9 := (div_eq_one_iff_eq hu4_m9).mp h
    have hf : (u ^ 2 + 1) * (u ^ 2 - 9) = 0 := by linear_combination -hc
    exact mul_ne_zero (by positivity) hum9 hf
  have hsn1 : s ≠ -1 := by
    intro h
    have hc : 8 * u ^ 2 = -(u ^ 4 - 9) := by linear_combination (div_eq_iff hu4_m9).mp h
    have hf : (u ^ 2 + 9) * (u ^ 2 - 1) = 0 := by linear_combination hc
    exact mul_ne_zero (by positivity) hum1 hf
  have ha_eq : s ^ 2 - r ^ 2 = thirdFamilyOneA u := by
    dsimp [s, r, thirdFamilyOneA]; field_simp [h3_u2, hu4_m9]; ring
  have ha_ne : thirdFamilyOneA u ≠ 0 := by
    dsimp [thirdFamilyOneA]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hum9) hum1)
      (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hu4_m9)
  have hsr : s ≠ r := fun h ↦ ha_ne (by rw [← ha_eq, h, sub_self])
  have hs_negr : s ≠ -r := fun h ↦ ha_ne (by rw [← ha_eq, h, neg_sq, sub_self])
  set t := (u ^ 4 + 2 * u ^ 2 + 9) / (2 * u * (u ^ 2 - 3))
  have ht_eq : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 := by
    rw [ha_eq, div_eq_iff ha_ne]
    dsimp [s, r, t, thirdFamilyOneA]
    field_simp [h3_u2, hu2_m3, hu4_m9, hu0]; ring
  obtain ⟨hb_div, hc_div, hreg⟩ := prop_abc_definition hr1 hrn1 hs1 hsn1 hsr hs_negr ht_eq
  have hb_match : (r ^ 4 - 1) / regTripleA r s = thirdFamilyOneB u := by
    rw [regTripleA_def, ha_eq]
    dsimp [thirdFamilyOneA, thirdFamilyOneB, r]
    field_simp [h3_u2, hu2_m3, hu4_m9, hu0, hum9, hum1]; ring
  have hc_match : (s ^ 4 - 1) / regTripleA r s = thirdFamilyOneC u := by
    rw [regTripleA_def, ha_eq]
    dsimp [thirdFamilyOneA, thirdFamilyOneC, s]
    field_simp [hu4_m9, hu0, hum9, hum1]; ring
  refine ⟨ha_eq, hb_match, hc_match, ?_⟩
  rw [← ha_eq, ← hb_match, ← hc_match, ← regTripleA_def, ← hb_div, ← hc_div]
  exact hreg

/-- **Proposition 7 (`\label{sqrt_3 parametrizacija 2}`, lines 457--467)**: for every
$u \in \mathbb{Q} \setminus \{0, 1, -1, 3, -3\}$, setting $(r, s) = \left(\frac{2u}{3 - u^2},
\frac{u^4 - 9}{8u^2}\right)$ yields `(thirdFamilyTwoA u, thirdFamilyTwoB u, thirdFamilyTwoC u)`,
which is an ordered regular rational quartic Diophantine triple. -/
theorem prop_third_family_two {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hun1 : u ≠ -1)
    (hu3 : u ≠ 3) (hun3 : u ≠ -3) :
    let r := 2 * u / (3 - u ^ 2)
    let s := (u ^ 4 - 9) / (8 * u ^ 2)
    regTripleA r s = thirdFamilyTwoA u ∧
      (r ^ 4 - 1) / regTripleA r s = thirdFamilyTwoB u ∧
      (s ^ 4 - 1) / regTripleA r s = thirdFamilyTwoC u ∧
      IsRegularQuarticTripleOrdered (thirdFamilyTwoA u) (thirdFamilyTwoB u)
        (thirdFamilyTwoC u) := by
  intro r s
  have h3_u2 : 3 - u ^ 2 ≠ 0 := fun h ↦ rat_not_isSquare_three ⟨u, by linear_combination h⟩
  have hu2_m3 : u ^ 2 - 3 ≠ 0 := fun h ↦ h3_u2 (by linarith)
  have hum1 : u ^ 2 - 1 ≠ 0 := by simpa using rat_sq_sub_sq_ne_zero hu1 hun1
  have hum9 : u ^ 2 - 9 ≠ 0 := rat_sq_sub_nine_ne_zero hu3 hun3
  have hr1 : r ≠ 1 := by
    intro h
    have hc : 2 * u = 3 - u ^ 2 := (div_eq_one_iff_eq h3_u2).mp h
    have hf : (u - 1) * (u + 3) = 0 := by linear_combination hc
    exact mul_ne_zero (sub_ne_zero.mpr hu1) (fun h0 ↦ hun3 (by linarith)) hf
  have hrn1 : r ≠ -1 := by
    intro h
    have hc : 2 * u = -(3 - u ^ 2) := by linear_combination (div_eq_iff h3_u2).mp h
    have hf : (u + 1) * (u - 3) = 0 := by linear_combination -hc
    exact mul_ne_zero (fun h0 ↦ hun1 (by linarith)) (sub_ne_zero.mpr hu3) hf
  have h8u2 : 8 * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)
  have hs1 : s ≠ 1 := by
    intro h
    have hc : u ^ 4 - 9 = 8 * u ^ 2 := (div_eq_one_iff_eq h8u2).mp h
    have hf : (u ^ 2 + 1) * (u ^ 2 - 9) = 0 := by linear_combination hc
    exact mul_ne_zero (by positivity) hum9 hf
  have hsn1 : s ≠ -1 := by
    intro h
    have hc : u ^ 4 - 9 = -(8 * u ^ 2) := by linear_combination (div_eq_iff h8u2).mp h
    have hf : (u ^ 2 + 9) * (u ^ 2 - 1) = 0 := by linear_combination hc
    exact mul_ne_zero (by positivity) hum1 hf
  have ha_eq : s ^ 2 - r ^ 2 = thirdFamilyTwoA u := by
    dsimp [s, r, thirdFamilyTwoA]; field_simp [h3_u2, hu2_m3, hu0]; ring
  have ha_ne : thirdFamilyTwoA u ≠ 0 := by
    dsimp [thirdFamilyTwoA]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hum1) hum9)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu2_m3)) (pow_ne_zero 4 hu0))
  have hsr : s ≠ r := fun h ↦ ha_ne (by rw [← ha_eq, h, sub_self])
  have hs_negr : s ≠ -r := fun h ↦ ha_ne (by rw [← ha_eq, h, neg_sq, sub_self])
  set t := 2 * u * (u ^ 2 - 3) / (u ^ 4 + 2 * u ^ 2 + 9)
  have hu4_2u2_9 : u ^ 4 + 2 * u ^ 2 + 9 ≠ 0 := by positivity
  have ht_eq : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 := by
    rw [ha_eq, div_eq_iff ha_ne]
    dsimp [s, r, t, thirdFamilyTwoA]
    field_simp [h3_u2, hu2_m3, hu0, hu4_2u2_9]; ring
  obtain ⟨hb_div, hc_div, hreg⟩ := prop_abc_definition hr1 hrn1 hs1 hsn1 hsr hs_negr ht_eq
  have hb_match : (r ^ 4 - 1) / regTripleA r s = thirdFamilyTwoB u := by
    rw [regTripleA_def, ha_eq]
    dsimp [thirdFamilyTwoA, thirdFamilyTwoB, r]
    field_simp [h3_u2, hu2_m3, hu0, hu4_2u2_9, hum1, hum9]; ring
  have hc_match : (s ^ 4 - 1) / regTripleA r s = thirdFamilyTwoC u := by
    rw [regTripleA_def, ha_eq]
    dsimp [thirdFamilyTwoA, thirdFamilyTwoC, s]
    field_simp [hu2_m3, hu0, hu4_2u2_9, hum1, hum9]; ring
  refine ⟨ha_eq, hb_match, hc_match, ?_⟩
  rw [← ha_eq, ← hb_match, ← hc_match, ← regTripleA_def, ← hb_div, ← hc_div]
  exact hreg

/-- Sign distinction between Propositions 6 and 7 (lines 474--475):
1. In Proposition 7, `thirdFamilyTwoB u < 0` for every $u \in \mathbb{Q} \setminus \{0\}$.
2. In Proposition 6, choosing any $u \in \mathbb{Q}$ with $1 < |u| < 3$ makes all three entries
   `(thirdFamilyOneA u, thirdFamilyOneB u, thirdFamilyOneC u)` strictly positive. -/
theorem thirdFamily_sign_distinction :
    (∀ u : ℚ, u ≠ 0 → thirdFamilyTwoB u < 0) ∧
    (∀ u : ℚ, 1 < u ^ 2 → u ^ 2 < 9 →
      0 < thirdFamilyOneA u ∧ 0 < thirdFamilyOneB u ∧ 0 < thirdFamilyOneC u) := by
  have hquad_pos : ∀ u : ℚ, 0 < u ^ 4 - 2 * u ^ 2 + 9 := fun u ↦ by
    have : u ^ 4 - 2 * u ^ 2 + 9 = (u ^ 2 - 1) ^ 2 + 8 := by ring
    rw [this]; positivity
  refine ⟨fun u hu0 ↦ ?_, fun u hu1 hu9 ↦ ?_⟩
  · have hu2_m3 : u ^ 2 - 3 ≠ 0 := fun h ↦ rat_not_isSquare_three ⟨u, by linear_combination -h⟩
    dsimp [thirdFamilyTwoB]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hquad_pos u))
        (Even.pow_pos (by decide) hu0))
      (mul_pos (by positivity) (sq_pos_of_ne_zero hu2_m3))
  · have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hu1; norm_num at hu1
    have hu2_m3 : u ^ 2 - 3 ≠ 0 := fun h ↦ rat_not_isSquare_three ⟨u, by linear_combination -h⟩
    have hu4_m9 : u ^ 4 - 9 ≠ 0 := by
      have : u ^ 4 - 9 = (u ^ 2 - 3) * (u ^ 2 + 3) := by ring
      rw [this]; exact mul_ne_zero hu2_m3 (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · dsimp [thirdFamilyOneA]
      have hnum : 0 < -4 * (u ^ 2 - 9) * (u ^ 2 - 1) * u ^ 2 := by
        have : -4 * (u ^ 2 - 9) * (u ^ 2 - 1) * u ^ 2 =
            4 * (9 - u ^ 2) * (u ^ 2 - 1) * u ^ 2 := by ring
        rw [this]
        exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
          (sq_pos_of_ne_zero hu0)
      exact div_pos hnum (sq_pos_of_ne_zero hu4_m9)
    · dsimp [thirdFamilyOneB]
      exact div_pos (mul_pos (hquad_pos u) (by positivity))
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu2_m3)) (sq_pos_of_ne_zero hu0))
    · dsimp [thirdFamilyOneC]
      exact div_pos (by positivity)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu4_m9)) (sq_pos_of_ne_zero hu0))

/-! ### Remark 5: $r = \frac{2u}{3 - u^2} = \square$, Curve $y^2 = x^3 - 12x$, and Witness -/

/-- Integral Weierstrass model $y^2 = x^3 - 12x$ of Remark 5 (line 478). -/
@[expose]
def remark5IntCurve : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -12
  a₆ := 0

/-- Rational Weierstrass model $y^2 = x^3 - 12x$ matching `remark5IntCurve.baseChange ℚ`. -/
@[expose]
def remark5RatCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -12
  a₆ := 0

theorem remark5IntCurve_baseChange_eq : remark5IntCurve.baseChange ℚ = remark5RatCurve := by
  ext <;> simp [remark5IntCurve, remark5RatCurve]

instance remark5IntCurve_isCharNeTwoNF : remark5IntCurve.IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

instance remark5RatCurve_isCharNeTwoNF : remark5RatCurve.IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

instance remark5Curve_isCharNeTwoNF : (remark5IntCurve.baseChange ℚ).IsCharNeTwoNF where
  a₁ := by simp [remark5IntCurve]
  a₃ := by simp [remark5IntCurve]

instance remark5Curve_isElliptic : (remark5IntCurve.baseChange ℚ).IsElliptic := by
  rw [remark5IntCurve_baseChange_eq]
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp [remark5RatCurve]

/-- Transformation between $r = \frac{2u}{3 - u^2} = w^2$ and $y^2 = x^3 - 12x$ (Remark 5,
line 478): setting $x = -2u$ and $y = 2(3 - u^2) w$ satisfies $y^2 = x^3 - 12x$, with inverse
$u = -x / 2$ and $r = \left(\frac{y}{2(3 - u^2)}\right)^2$. -/
theorem remark5_curve_transformation {u w : ℚ}
    (hw : 2 * u / (3 - u ^ 2) = w ^ 2) :
    let x := -2 * u
    let y := 2 * (3 - u ^ 2) * w
    (remark5IntCurve.baseChange ℚ).toAffine.Equation x y ∧
      u = -x / 2 ∧ 2 * u / (3 - u ^ 2) = (y / (2 * (3 - u ^ 2))) ^ 2 := by
  intro x y
  have h3_u2 : 3 - u ^ 2 ≠ 0 := fun h ↦ rat_not_isSquare_three ⟨u, by linear_combination h⟩
  have hclear : 2 * u = w ^ 2 * (3 - u ^ 2) := (div_eq_iff h3_u2).mp hw
  refine ⟨?_, by dsimp [x]; ring, ?_⟩
  · rw [remark5IntCurve_baseChange_eq, WeierstrassCurve.Affine.equation_iff]
    simp only [remark5RatCurve]
    dsimp [x, y]
    linear_combination -4 * (3 - u ^ 2) * hclear
  · dsimp [y]
    rw [hw]
    field_simp [h3_u2]

/-- The generator $P = (-2, 4)$ on $y^2 = x^3 - 12x$ (Remark 5, line 478). -/
@[expose]
noncomputable def remark5Gen : (remark5IntCurve.baseChange ℚ).toAffine.Point :=
  .some (-2) 4 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, remark5IntCurve_baseChange_eq,
      WeierstrassCurve.Affine.equation_iff]
    simp [remark5RatCurve]; norm_num)

/-- **Remark 5 (`remark5_gen_infinite_order_and_witness`, lines 477--483)**:
1. $P = (-2, 4)$ has infinite order on $y^2 = x^3 - 12x$ over $\mathbb{Q}$ (via $2P = (4, -4)$ and
   $4P = (49/4, 329/8) \notin \mathbb{Z}^2$ by Nagell--Lutz).
2. While $P$ gives the degenerate parameter $u = 1$, $2P = (4, -4)$ gives $u = -2$ and
   $r = 4 = 2^2$,
   producing the positive regular quartic triple $(240/49, 833/16, 69745/784)$ in which
   $ab + 1 = 2^8 = 256$ is an $8$-th power and all $r, s, t$ are nonzero. -/
theorem remark5_gen_infinite_order_and_witness :
    ¬ IsOfFinAddOrder remark5Gen ∧
      thirdFamilyOneA (-2) = 240 / 49 ∧
      thirdFamilyOneB (-2) = 833 / 16 ∧
      thirdFamilyOneC (-2) = 69745 / 784 ∧
      (240 / 49 : ℚ) * (833 / 16) + 1 = (2 : ℚ) ^ 8 ∧
      IsRegularQuarticTripleOrdered (240 / 49) (833 / 16) (69745 / 784) := by
  have h2P_ns : (remark5IntCurve.baseChange ℚ).toAffine.Nonsingular 4 (-4) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, remark5IntCurve_baseChange_eq,
      WeierstrassCurve.Affine.equation_iff]
    simp [remark5RatCurve]; norm_num
  have h4P_ns : (remark5IntCurve.baseChange ℚ).toAffine.Nonsingular (49 / 4) (329 / 8) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, remark5IntCurve_baseChange_eq,
      WeierstrassCurve.Affine.equation_iff]
    simp [remark5RatCurve]; norm_num
  have h2P : (2 : ℕ) • remark5Gen = .some 4 (-4) h2P_ns := by
    have hy_ne : (4 : ℚ) ≠ (remark5IntCurve.baseChange ℚ).toAffine.negY (-2) 4 := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num
    rw [two_nsmul]
    dsimp [remark5Gen]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, remark5IntCurve_baseChange_eq]
    simp only [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, remark5RatCurve]
    norm_num
  have h4P : (4 : ℕ) • remark5Gen = .some (49 / 4) (329 / 8) h4P_ns := by
    have hmul : (4 : ℕ) • remark5Gen = (2 : ℕ) • ((2 : ℕ) • remark5Gen) := by
      rw [← mul_smul]; rfl
    have hy_ne : (-4 : ℚ) ≠ (remark5IntCurve.baseChange ℚ).toAffine.negY 4 (-4) := by
      rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num
    rw [hmul, h2P, two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, remark5IntCurve_baseChange_eq]
    simp only [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, remark5RatCurve]
    norm_num
  have hinf : ¬ IsOfFinAddOrder remark5Gen := by
    intro htor
    have htor4 : IsOfFinAddOrder ((4 : ℕ) • remark5Gen) := htor.nsmul
    rw [h4P] at htor4
    rcases WeierstrassCurve.isInteger_or_order_two_of_torsion_rat h4P_ns htor4 with
      ⟨⟨z, hz⟩, _⟩ | ⟨hord2, _⟩
    · have h4z : (4 * z : ℚ) = 49 := by
        have h1 : (z : ℚ) = 49 / 4 := hz
        linarith
      have h4z_int : 4 * z = 49 := by exact_mod_cast h4z
      omega
    · have h2_zero : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (49 / 4) (329 / 8) h4P_ns = 0 :=
        hord2 ▸ addOrderOf_nsmul_eq_zero _
      have hy_ne : (329 / 8 : ℚ) ≠
          (remark5IntCurve.baseChange ℚ).toAffine.negY (49 / 4) (329 / 8) := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at h2_zero
      simp at h2_zero
  have ha : thirdFamilyOneA (-2) = 240 / 49 := by unfold thirdFamilyOneA; norm_num
  have hb : thirdFamilyOneB (-2) = 833 / 16 := by unfold thirdFamilyOneB; norm_num
  have hc : thirdFamilyOneC (-2) = 69745 / 784 := by unfold thirdFamilyOneC; norm_num
  have hreg := (prop_third_family_one (u := -2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  rw [ha, hb, hc] at hreg
  exact ⟨hinf, ha, hb, hc, by norm_num, hreg⟩

end Papers.arxiv_2604_17018

end

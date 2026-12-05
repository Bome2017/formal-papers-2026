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

public import Papers.arxiv_2604_17018.HigherPowers

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 6.1 (Witnesses), 6.2, and 7: Sextic Witnesses, Octic Analysis, and Further Remarks

This module formalizes the concrete sextic Diophantine triples and two-way $x^6 + h^3 y^6$
identities (Section 6.1, lines 593--626), Section 6.2 (Euler's octic family and hyperelliptic
reduction, lines 630--657, including typographical discrepancies on `.tex:623, 648, 652`),
and Section 7 ("GH from MO" parametric family and $2$-isogeny, lines 661--673) of Alen
Andrašek, *On Regular Higher Power Rational Diophantine Triples* (`arXiv:2604.17018v2`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_17018

/-! ### Concrete Sextic Triples & Two-Way $x^6 + h^3 y^6$ Identities (lines 593--626) -/

/-- Taxicab-with-square-product identities (lines 594--597) and two-way $x^6 + h^3 y^6$
identities (`\label{sum_of_two_sectic_forms}`, lines 613--615). -/
theorem sextic_taxicab_and_sectic_form_identities :
    (243 : ℤ) ^ 3 + 1600 ^ 3 = 484 ^ 3 + 1587 ^ 3 ∧
      (243 : ℤ) * 1600 * 484 * 1587 = 546480 ^ 2 ∧
      (78 : ℤ) ^ 3 + 2809 ^ 3 = 289 ^ 3 + 2808 ^ 3 ∧
      (78 : ℤ) * 2809 * 289 * 2808 = 421668 ^ 2 ∧
      (40 : ℤ) ^ 6 + 3 ^ 3 * 9 ^ 6 = 22 ^ 6 + 3 ^ 3 * 23 ^ 6 ∧
      (53 : ℤ) ^ 6 + 78 ^ 3 * 1 ^ 6 = 17 ^ 6 + 78 ^ 3 * 6 ^ 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Both concrete all-positive rational sextic triples on lines 599--608 are regular $6$-th power
Diophantine triples (`IsRegularEvenPowerFinset 3`). -/
theorem sextic_positive_regular_triples :
    (let a : ℚ := 28041978419 / 287496000
     let b : ℚ := 32882791256000 / 318751954191
     let c : ℚ := 131810257007 / 1915864488000
     0 < a ∧ 0 < b ∧ 0 < c ∧ IsRegularEvenPowerFinset 3 ({a, b, c} : Finset ℚ)) ∧
    (let a : ℚ := 116256402521 / 15260373670464
     let b : ℚ := 3299834241680237 / 503598378816
     let c : ℚ := 4782288288960 / 731432701
     0 < a ∧ 0 < b ∧ 0 < c ∧ IsRegularEvenPowerFinset 3 ({a, b, c} : Finset ℚ)) := by
  constructor
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rw [(isRegularEvenPowerFinset_tfae (by omega)).2]
    refine ⟨isEvenPowerDiophantineFinset_iff.mpr
      (isRingPowerDiophantineTuple_triple_iff.mpr (isRingPowerDiophantineTriple_iff.mpr
        ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          ⟨460 / 99, by norm_num⟩, ⟨253 / 180, by norm_num⟩, ⟨880 / 621, by norm_num⟩⟩)), ?_⟩
    rw [regularityPoly_def]; norm_num
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rw [(isRegularEvenPowerFinset_tfae (by omega)).2]
    refine ⟨isEvenPowerDiophantineFinset_iff.mpr
      (isRingPowerDiophantineTuple_triple_iff.mpr (isRingPowerDiophantineTriple_iff.mpr
        ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          ⟨901 / 468, by norm_num⟩, ⟨102 / 53, by norm_num⟩, ⟨318 / 17, by norm_num⟩⟩)), ?_⟩
    rw [regularityPoly_def]; norm_num

/-- Square-$x$ reduction (`(k^6 - 1) y^3 = \chi^6 - 1`) and general two-way $A^6 + h^3 B^6$
decomposition whenever $x = \chi^2$ in $x^3 + y^3 = z^3 + 1$ with $xyz = w^2$ (lines 621--625). -/
theorem sextic_square_x_reduction {χ k y z w : ℚ} :
    ((χ ^ 2) ^ 3 + y ^ 3 = (k ^ 2 * y) ^ 3 + 1 → (k ^ 6 - 1) * y ^ 3 = χ ^ 6 - 1) ∧
    (χ ≠ 0 → (χ ^ 2) ^ 3 + y ^ 3 = z ^ 3 + 1 → χ ^ 2 * y * z = w ^ 2 → y ≠ 0 →
      χ ^ 6 + y ^ 3 * 1 ^ 6 = 1 ^ 6 + y ^ 3 * (w / (χ * y)) ^ 6) := by
  refine ⟨fun h ↦ by linear_combination -h, fun hχ hsum hprod hy ↦ ?_⟩
  have h1 : w ^ 2 = χ ^ 2 * y * z := hprod.symm
  have hw6 : (w / (χ * y)) ^ 6 * y ^ 3 = z ^ 3 := by
    rw [div_pow]
    have hw6_eq : w ^ 6 = (w ^ 2) ^ 3 := by ring
    rw [hw6_eq, h1]
    field_simp [hχ, hy]
  linear_combination hsum - hw6

/-! ### Section 6.2: Octic Diophantine Triples & Euler Family (lines 630--657) -/

/-- First polynomial $X(a, b)$ of Euler's two-parameter solution to $X^4 + Y^4 = Z^4 + W^4$
(line 638). -/
@[expose]
def eulerQuarticX (a b : ℚ) : ℚ :=
  a ^ 7 + a ^ 5 * b ^ 2 - 2 * a ^ 3 * b ^ 4 + 3 * a ^ 2 * b ^ 5 + a * b ^ 6

/-- Second polynomial $Y(a, b)$ of Euler's two-parameter solution to $X^4 + Y^4 = Z^4 + W^4$
(line 639). -/
@[expose]
def eulerQuarticY (a b : ℚ) : ℚ :=
  a ^ 6 * b - 3 * a ^ 5 * b ^ 2 - 2 * a ^ 4 * b ^ 3 + a ^ 2 * b ^ 5 + b ^ 7

/-- Third polynomial $Z(a, b)$ of Euler's two-parameter solution to $X^4 + Y^4 = Z^4 + W^4$
(line 640). -/
@[expose]
def eulerQuarticZ (a b : ℚ) : ℚ :=
  a ^ 7 + a ^ 5 * b ^ 2 - 2 * a ^ 3 * b ^ 4 - 3 * a ^ 2 * b ^ 5 + a * b ^ 6

/-- Fourth polynomial $W(a, b)$ of Euler's two-parameter solution to $X^4 + Y^4 = Z^4 + W^4$
(line 641). -/
@[expose]
def eulerQuarticW (a b : ℚ) : ℚ :=
  a ^ 6 * b + 3 * a ^ 5 * b ^ 2 - 2 * a ^ 4 * b ^ 3 + a ^ 2 * b ^ 5 + b ^ 7

/-- Reciprocal polynomial $f(a) = Y(a, 1) W(a, 1)$ of `.tex:646--648`. -/
@[expose]
def eulerReciprocalF (a : ℚ) : ℚ :=
  a ^ 12 - 13 * a ^ 10 + 6 * a ^ 8 - 2 * a ^ 6 - 3 * a ^ 4 + 2 * a ^ 2 + 1

/-- Full algebraic verification of Section 6.2 (lines 637--655), with the homogeneous scaling
factor $a^{14}$ on `.tex:648, 650` and substitution $t = u^2$ on `.tex:652` made explicit. -/
theorem euler_octic_family_identities (a b : ℚ) :
    eulerQuarticX a b ^ 4 + eulerQuarticY a b ^ 4 =
      eulerQuarticZ a b ^ 4 + eulerQuarticW a b ^ 4 ∧
    eulerQuarticX a 1 * eulerQuarticZ a 1 =
      (a ^ 12 + 2 * a ^ 10 - 3 * a ^ 8 - 2 * a ^ 6 + 6 * a ^ 4 - 13 * a ^ 2 + 1) * a ^ 2 ∧
    eulerQuarticY a 1 * eulerQuarticW a 1 = eulerReciprocalF a ∧
    (a ≠ 0 → eulerQuarticX a 1 * eulerQuarticZ a 1 = a ^ 14 * eulerReciprocalF (1 / a)) ∧
    (a ≠ 0 →
      let u := a + 1 / a
      let t := u ^ 2
      eulerQuarticX a 1 * eulerQuarticY a 1 * eulerQuarticZ a 1 * eulerQuarticW a 1 / a ^ 14 =
        u ^ 12 - 23 * u ^ 10 + 141 * u ^ 8 - 266 * u ^ 6 - 80 * u ^ 4 + 351 * u ^ 2 + 324 ∧
      u ^ 12 - 23 * u ^ 10 + 141 * u ^ 8 - 266 * u ^ 6 - 80 * u ^ 4 + 351 * u ^ 2 + 324 =
        t ^ 6 - 23 * t ^ 5 + 141 * t ^ 4 - 266 * t ^ 3 - 80 * t ^ 2 + 351 * t + 324) := by
  refine ⟨?_, ?_, ?_, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · dsimp [eulerQuarticX, eulerQuarticY, eulerQuarticZ, eulerQuarticW]; ring
  · dsimp [eulerQuarticX, eulerQuarticZ]; ring
  · dsimp [eulerQuarticY, eulerQuarticW, eulerReciprocalF]; ring
  · dsimp [eulerQuarticX, eulerQuarticZ, eulerReciprocalF]
    field_simp [ha]; ring
  · dsimp [eulerQuarticX, eulerQuarticY, eulerQuarticZ, eulerQuarticW]
    exact ⟨by field_simp [ha]; ring, by ring⟩

/-- Typographical discrepancy witnesses for `.tex:623`, `.tex:648`, and `.tex:652`:
1. On `.tex:623`, $(χ^2)^3 + y^3 = (k^2 y)^3 + 1$ gives $y^3 = \frac{χ^6 - 1}{k^6 - 1}$ (reciprocal
   of the printed $\frac{k^6 - 1}{χ^6 - 1}$, witnessed at $χ = 2, k = 3$).
2. On `.tex:648`, $XZ = a^{14} f(1/a)$ rather than $a^2 f(1/a)$ (witnessed at $a = 2$).
3. On `.tex:652`, reducing degree $12 \to 6$ substitutes $t = u^2$ (i.e. $u^2 = t$), not $u = t^2$
   (witnessed at $t = 2$). -/
theorem errata_sextic_and_octic_typos :
    (let χ : ℚ := 2; let k : ℚ := 3; let y_lit : ℚ := (k ^ 6 - 1) / (χ ^ 6 - 1)
     (χ ^ 2) ^ 3 + y_lit ≠ (k ^ 2) ^ 3 * y_lit + 1) ∧
    eulerQuarticX 2 1 * eulerQuarticZ 2 1 ≠ 2 ^ 2 * eulerReciprocalF (1 / 2) ∧
    (let t : ℚ := 2; let u_lit : ℚ := t ^ 2
     u_lit ^ 12 - 23 * u_lit ^ 10 + 141 * u_lit ^ 8 - 266 * u_lit ^ 6 - 80 * u_lit ^ 4 +
       351 * u_lit ^ 2 + 324 ≠
     t ^ 6 - 23 * t ^ 5 + 141 * t ^ 4 - 266 * t ^ 3 - 80 * t ^ 2 + 351 * t + 324) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  unfold eulerQuarticX eulerQuarticZ eulerReciprocalF
  norm_num

/-! ### Section 7: Further Remarks — "GH from MO" Family & 2-Isogeny (lines 661--673) -/

/-- Parameter $t(u)$ of the "GH from MO" family (Section 7, line 664). -/
@[expose]
def ghFamilyT (u : ℚ) : ℚ :=
  (u - 1) * (3 * u + 1) / (2 * (3 * u ^ 2 + 1))

/-- Parameter $s(u)$ of the "GH from MO" family (Section 7, line 665). -/
@[expose]
def ghFamilyS (u : ℚ) : ℚ :=
  (u + 1) * (3 * u - 1) / (4 * u)

/-- Parameter $r(u)$ of the "GH from MO" family (Section 7, line 666). -/
@[expose]
def ghFamilyR (u : ℚ) : ℚ :=
  (9 * u ^ 4 + 22 * u ^ 2 + 1) / (2 * (9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1))

private lemma gh_zmod5_certificates :
    (∀ a e : ZMod 5, ¬ (a = 0 ∧ e = 0) →
      27 * a ^ 6 + 54 * a ^ 5 * e + 9 * a ^ 4 * e ^ 2 + 36 * a ^ 3 * e ^ 3 -
        3 * a ^ 2 * e ^ 4 + 6 * a * e ^ 5 - e ^ 6 ≠ 0) ∧
    (∀ a e : ZMod 5, ¬ (a = 0 ∧ e = 0) →
      9 * a ^ 4 + 4 * a ^ 2 * e ^ 2 + 4 * a * e ^ 3 - e ^ 4 ≠ 0) ∧
    (∀ a e : ZMod 5, ¬ (a = 0 ∧ e = 0) →
      9 * a ^ 4 + 12 * a ^ 3 * e - 4 * a ^ 2 * e ^ 2 - e ^ 4 ≠ 0) :=
  ⟨by decide, by decide, by decide⟩

private lemma gh_no_rat_roots (u : ℚ) :
    27 * u ^ 6 + 54 * u ^ 5 + 9 * u ^ 4 + 36 * u ^ 3 - 3 * u ^ 2 + 6 * u - 1 ≠ 0 ∧
      9 * u ^ 4 + 4 * u ^ 2 + 4 * u - 1 ≠ 0 ∧
      9 * u ^ 4 + 12 * u ^ 3 - 4 * u ^ 2 - 1 ≠ 0 := by
  obtain ⟨hc1, hc2, hc3⟩ := gh_zmod5_certificates
  set a : ℤ := u.num
  set e : ℤ := (u.den : ℤ)
  have he_ne : (e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_pos.mpr u.den_pos).ne'
  have hu_eq : u = (a : ℚ) / (e : ℚ) := (Rat.num_div_den u).symm
  have hnot_both : ¬ ((a : ZMod 5) = 0 ∧ (e : ZMod 5) = 0) := by
    rintro ⟨ha0, he0⟩
    have hda : (5 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0
    have hde : (5 : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e 5).mp he0
    have hg : 5 ∣ u.num.natAbs.gcd u.den :=
      Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hda)) (Int.ofNat_dvd.mp hde)
    rw [u.reduced] at hg
    omega
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hq : 27 * (a : ℚ) ^ 6 + 54 * (a : ℚ) ^ 5 * (e : ℚ) + 9 * (a : ℚ) ^ 4 * (e : ℚ) ^ 2 +
        36 * (a : ℚ) ^ 3 * (e : ℚ) ^ 3 - 3 * (a : ℚ) ^ 2 * (e : ℚ) ^ 4 +
        6 * (a : ℚ) * (e : ℚ) ^ 5 - (e : ℚ) ^ 6 = 0 := by
      calc 27 * (a : ℚ) ^ 6 + 54 * (a : ℚ) ^ 5 * (e : ℚ) + 9 * (a : ℚ) ^ 4 * (e : ℚ) ^ 2 +
            36 * (a : ℚ) ^ 3 * (e : ℚ) ^ 3 - 3 * (a : ℚ) ^ 2 * (e : ℚ) ^ 4 +
            6 * (a : ℚ) * (e : ℚ) ^ 5 - (e : ℚ) ^ 6
          = (27 * u ^ 6 + 54 * u ^ 5 + 9 * u ^ 4 + 36 * u ^ 3 - 3 * u ^ 2 + 6 * u - 1) *
              (e : ℚ) ^ 6 := by rw [hu_eq]; field_simp [he_ne]
        _ = 0 := by rw [h1, zero_mul]
    have hz : 27 * a ^ 6 + 54 * a ^ 5 * e + 9 * a ^ 4 * e ^ 2 + 36 * a ^ 3 * e ^ 3 -
        3 * a ^ 2 * e ^ 4 + 6 * a * e ^ 5 - e ^ 6 = 0 := by exact_mod_cast hq
    have hm5 := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at hm5
    exact hc1 (a : ZMod 5) (e : ZMod 5) hnot_both hm5
  · have hq : 9 * (a : ℚ) ^ 4 + 4 * (a : ℚ) ^ 2 * (e : ℚ) ^ 2 +
        4 * (a : ℚ) * (e : ℚ) ^ 3 - (e : ℚ) ^ 4 = 0 := by
      calc 9 * (a : ℚ) ^ 4 + 4 * (a : ℚ) ^ 2 * (e : ℚ) ^ 2 +
            4 * (a : ℚ) * (e : ℚ) ^ 3 - (e : ℚ) ^ 4
          = (9 * u ^ 4 + 4 * u ^ 2 + 4 * u - 1) * (e : ℚ) ^ 4 := by
            rw [hu_eq]; field_simp [he_ne]
        _ = 0 := by rw [h2, zero_mul]
    have hz : 9 * a ^ 4 + 4 * a ^ 2 * e ^ 2 + 4 * a * e ^ 3 - e ^ 4 = 0 := by exact_mod_cast hq
    have hm5 := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at hm5
    exact hc2 (a : ZMod 5) (e : ZMod 5) hnot_both hm5
  · have hq : 9 * (a : ℚ) ^ 4 + 12 * (a : ℚ) ^ 3 * (e : ℚ) -
        4 * (a : ℚ) ^ 2 * (e : ℚ) ^ 2 - (e : ℚ) ^ 4 = 0 := by
      calc 9 * (a : ℚ) ^ 4 + 12 * (a : ℚ) ^ 3 * (e : ℚ) -
            4 * (a : ℚ) ^ 2 * (e : ℚ) ^ 2 - (e : ℚ) ^ 4
          = (9 * u ^ 4 + 12 * u ^ 3 - 4 * u ^ 2 - 1) * (e : ℚ) ^ 4 := by
            rw [hu_eq]; field_simp [he_ne]
        _ = 0 := by rw [h3, zero_mul]
    have hz : 9 * a ^ 4 + 12 * a ^ 3 * e - 4 * a ^ 2 * e ^ 2 - e ^ 4 = 0 := by exact_mod_cast hq
    have hm5 := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at hm5
    exact hc3 (a : ZMod 5) (e : ZMod 5) hnot_both hm5

/-- **"GH from MO" parametric family (Section 7, lines 662--668)**: for every
$u \in \mathbb{Q} \setminus \{0, 1, -1/3\}$, $(r, s, t) = (\text{ghFamilyR } u,
\text{ghFamilyS } u, \text{ghFamilyT } u)$ has strictly positive denominator in $r(u)$, satisfies
$r^2 s^2 + r^2 t^2 = s^2 t^2 + 1$, makes $c(u) = s^2 + t^2$ a perfect square in $\mathbb{Q}(u)$,
and yields an ordered regular rational quartic Diophantine triple
$(s^2 - r^2, t^2 - r^2, s^2 + t^2)$. -/
theorem ghFamily_isRegularQuarticTriple {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hun3 : u ≠ -1 / 3) :
    let r := ghFamilyR u
    let s := ghFamilyS u
    let t := ghFamilyT u
    0 < 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 ∧
      r ^ 2 * s ^ 2 + r ^ 2 * t ^ 2 = s ^ 2 * t ^ 2 + 1 ∧
      s ^ 2 + t ^ 2 =
        ((9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1) /
          (4 * u * (3 * u ^ 2 + 1))) ^ 2 ∧
      IsRegularQuarticTripleOrdered (s ^ 2 - r ^ 2) (t ^ 2 - r ^ 2) (s ^ 2 + t ^ 2) := by
  intro r s t
  have hD_pos : 0 < 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 := by
    have hsq : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 =
        (3 * u ^ 2 + u) ^ 2 + (u - 1) ^ 2 := by ring
    rw [hsq]
    have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hne)
  have hD_ne : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 ≠ 0 := hD_pos.ne'
  have h3u2 : 3 * u ^ 2 + 1 ≠ 0 := by positivity
  have heq : r ^ 2 * s ^ 2 + r ^ 2 * t ^ 2 = s ^ 2 * t ^ 2 + 1 := by
    dsimp [r, s, t, ghFamilyR, ghFamilyS, ghFamilyT]
    generalize hD : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 = D at hD_ne ⊢
    field_simp; subst hD; ring
  have hc_sq : s ^ 2 + t ^ 2 =
      ((9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1) / (4 * u * (3 * u ^ 2 + 1))) ^ 2 := by
    dsimp [s, t, ghFamilyS, ghFamilyT]
    field_simp; ring
  obtain ⟨hspr_ne, hsmt_ne, hspt_ne⟩ := gh_no_rat_roots u
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h3up1 : 3 * u + 1 ≠ 0 := fun h ↦ hun3 (by linarith)
  have hq4_pos : 0 < 9 * u ^ 4 + 12 * u ^ 3 + 14 * u ^ 2 - 4 * u + 1 := by
    have hsq : 9 * u ^ 4 + 12 * u ^ 3 + 14 * u ^ 2 - 4 * u + 1 =
        (3 * u ^ 2 + 2 * u) ^ 2 + 6 * u ^ 2 + (2 * u - 1) ^ 2 := by ring
    rw [hsq]; positivity
  have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
    have hfac : s ^ 2 - r ^ 2 =
        (u - 1) * (3 * u + 1) * (9 * u ^ 4 + 12 * u ^ 3 + 14 * u ^ 2 - 4 * u + 1) *
        (27 * u ^ 6 + 54 * u ^ 5 + 9 * u ^ 4 + 36 * u ^ 3 - 3 * u ^ 2 + 6 * u - 1) /
        (16 * u ^ 2 * (9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1) ^ 2) := by
      dsimp [s, r, ghFamilyS, ghFamilyR]
      generalize hD : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 = D at hD_ne ⊢
      field_simp; subst hD; ring
    rw [hfac]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hum1 h3up1) hq4_pos.ne') hspr_ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hD_ne))
  have hb_neg : t ^ 2 - r ^ 2 < 0 := by
    have htmr : t - r = -(45 * u ^ 4 + 8 * u ^ 3 + 10 * u ^ 2 + 1) /
        ((3 * u ^ 2 + 1) * (9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1)) := by
      dsimp [t, r, ghFamilyT, ghFamilyR]
      generalize hD : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 = D at hD_ne ⊢
      field_simp; subst hD; ring
    have htpr : t + r = u ^ 2 * (27 * u ^ 4 + 30 * u ^ 2 - 8 * u + 15) /
        ((3 * u ^ 2 + 1) * (9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1)) := by
      dsimp [t, r, ghFamilyT, ghFamilyR]
      generalize hD : 9 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 - 2 * u + 1 = D at hD_ne ⊢
      field_simp; subst hD; ring
    have hp1 : 0 < 45 * u ^ 4 + 8 * u ^ 3 + 10 * u ^ 2 + 1 := by
      have : 45 * u ^ 4 + 8 * u ^ 3 + 10 * u ^ 2 + 1 =
          41 * u ^ 4 + (2 * u ^ 2 + 2 * u) ^ 2 + 6 * u ^ 2 + 1 := by ring
      rw [this]; positivity
    have hp2 : 0 < 27 * u ^ 4 + 30 * u ^ 2 - 8 * u + 15 := by
      have : 27 * u ^ 4 + 30 * u ^ 2 - 8 * u + 15 =
          27 * u ^ 4 + 26 * u ^ 2 + (2 * u - 2) ^ 2 + 11 := by ring
      rw [this]; positivity
    have h1 : t - r < 0 := by
      rw [htmr]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hp1) (mul_pos (by positivity) hD_pos)
    have h2 : 0 < t + r := by
      rw [htpr]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hu0) hp2) (mul_pos (by positivity) hD_pos)
    have hsq_diff : t ^ 2 - r ^ 2 = (t - r) * (t + r) := by ring
    rw [hsq_diff]
    exact mul_neg_of_neg_of_pos h1 h2
  have hc_pos : 0 < s ^ 2 + t ^ 2 := by
    rw [hc_sq]
    exact sq_pos_of_ne_zero
      (div_ne_zero hD_ne (mul_ne_zero (mul_ne_zero (by norm_num) hu0) h3u2))
  have hr_pos : 0 < r := by
    dsimp [r, ghFamilyR]
    exact div_pos (by positivity) (mul_pos (by norm_num) hD_pos)
  have hab : s ^ 2 - r ^ 2 ≠ t ^ 2 - r ^ 2 := by
    intro h
    have hst : s ^ 2 - t ^ 2 = 0 := by linarith
    have hfac : s ^ 2 - t ^ 2 =
        (9 * u ^ 4 + 4 * u ^ 2 + 4 * u - 1) * (9 * u ^ 4 + 12 * u ^ 3 - 4 * u ^ 2 - 1) /
        (16 * u ^ 2 * (3 * u ^ 2 + 1) ^ 2) := by
      dsimp [s, t, ghFamilyS, ghFamilyT]; field_simp; ring
    rw [hfac] at hst
    exact div_ne_zero (mul_ne_zero hsmt_ne hspt_ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 h3u2)) hst
  have hac : s ^ 2 - r ^ 2 ≠ s ^ 2 + t ^ 2 := by
    intro h
    have : r ^ 2 + t ^ 2 = 0 := by linarith
    have : 0 < r ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) (sq_nonneg t)
    linarith
  have hbc : t ^ 2 - r ^ 2 ≠ s ^ 2 + t ^ 2 := by linarith
  have hreg := isRegularQuarticTripleOrdered_iff.mpr
    ((evenPower_regular_triple_of_rst (k := 2) heq ha_ne hb_neg.ne hc_pos.ne'
      hab hac hbc).2.2)
  exact ⟨hD_pos, heq, hc_sq, hreg⟩

/-- Explicit $2$-isogeny between the Section 7 curve $y^2 = x^3 - u^2(u^2 - 1)^2 x$ (line 670) and
`secondFamilyCurveOver u` ($Y^2 = X^3 + 4 u^2 (u^2 - 1)^2 X$, line 382):
$(x, y) \mapsto \left(\frac{y^2}{x^2}, \frac{y(x^2 + u^2(u^2 - 1)^2)}{x^2}\right)$ ($x \neq 0$). -/
theorem ghCurve_two_isogeny_to_secondFamily {u x y : ℚ} (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 - u ^ 2 * (u ^ 2 - 1) ^ 2 * x) :
    (secondFamilyCurveOver u).toAffine.Equation (y ^ 2 / x ^ 2)
      (y * (x ^ 2 + u ^ 2 * (u ^ 2 - 1) ^ 2) / x ^ 2) := by
  rw [secondFamilyCurveOver_equation_iff]
  have lhs_eq : (y * (x ^ 2 + u ^ 2 * (u ^ 2 - 1) ^ 2) / x ^ 2) ^ 2 =
      y ^ 2 * (x ^ 2 + u ^ 2 * (u ^ 2 - 1) ^ 2) ^ 2 / x ^ 4 := by ring
  rw [lhs_eq, hy]
  field_simp [hx]; ring

end Papers.arxiv_2604_17018

end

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

public import Papers.arxiv_2604_17018.FirstFamilyCurve

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2) & Section 4: Eq. (12), Theorem 1, Remark 3, and Proposition 4

This module formalizes the explicit first parametric family,
Theorem 1, the $u = 3$ witness, Remark 3, and all of
Section 4 (`\label{s^2-r^2 = k*kvadrat}`, Proposition 4) of
Alen Andrašek, *On Regular Higher Power Rational Diophantine Triples* (`arXiv:2604.17018v2`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### Eq. (12), Theorem 1, $u = 3$ Witness, and Remark 3 -/

/-- Element $a(u)$ of the first parametric family (`\label{a,b,c parametrizacija 1}`, line 323). -/
@[expose]
def firstFamilyA (u : ℚ) : ℚ :=
  (u ^ 4 + 1) ^ 2 / (u ^ 4 - 1) ^ 2

/-- Element $b(u)$ of the first parametric family (`\label{a,b,c parametrizacija 1}`, line 324). -/
@[expose]
def firstFamilyB (u : ℚ) : ℚ :=
  (u ^ 8 - 4 * u ^ 6 - 6 * u ^ 4 - 4 * u ^ 2 + 1) *
    (u ^ 8 + 4 * u ^ 6 + 10 * u ^ 4 + 4 * u ^ 2 + 1) * (u ^ 2 - 1) ^ 2 /
    (16 * (u ^ 4 + 1) ^ 2 * (u ^ 2 + 1) ^ 2 * u ^ 4)

/-- Element $c(u)$ of the first parametric family (`\label{a,b,c parametrizacija 1}`, line 325). -/
@[expose]
def firstFamilyC (u : ℚ) : ℚ :=
  (u ^ 8 + 4 * u ^ 6 - 6 * u ^ 4 + 4 * u ^ 2 + 1) *
    (u ^ 8 - 4 * u ^ 6 + 10 * u ^ 4 - 4 * u ^ 2 + 1) * (u ^ 2 + 1) ^ 2 /
    (16 * (u ^ 4 + 1) ^ 2 * (u ^ 2 - 1) ^ 2 * u ^ 4)

/-- `3` is not a square in `ℚ`. -/
theorem rat_not_isSquare_three : ¬ IsSquare (3 : ℚ) := by
  rintro ⟨q, hq⟩
  have hnum_den : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = 3 := by
    rw [← div_pow, Rat.num_div_den, sq, ← hq]
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hclear_q : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hd_ne)] at hnum_den
    linear_combination hnum_den
  have hclear : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by exact_mod_cast hclear_q
  have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have hdvd_num : (3 : ℤ) ∣ q.num := hp3.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hclear⟩
  have ⟨m, hm⟩ := hdvd_num
  have hdvd_den2 : (3 : ℤ) ∣ (q.den : ℤ) ^ 2 :=
    ⟨m ^ 2, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
      (by rw [hm] at hclear; linear_combination -hclear)⟩
  have hdvd_den : (3 : ℤ) ∣ (q.den : ℤ) := hp3.dvd_of_dvd_pow hdvd_den2
  have hg : 3 ∣ q.num.natAbs.gcd q.den :=
    Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_num))
      (Int.ofNat_dvd.mp hdvd_den)
  rw [q.reduced] at hg
  omega

/-- Quartic factorizations of the three reducible octic factors in $b(u)$ and $c(u)$
(lines 329--330 and 337). -/
theorem firstFamily_octic_factorizations (u : ℚ) :
    u ^ 8 - 4 * u ^ 6 - 6 * u ^ 4 - 4 * u ^ 2 + 1 =
      (u ^ 4 + 2 * u ^ 3 + 2 * u + 1) * (u ^ 4 - 2 * u ^ 3 - 2 * u + 1) ∧
    u ^ 8 + 4 * u ^ 6 + 10 * u ^ 4 + 4 * u ^ 2 + 1 =
      (u ^ 4 + 2 * u ^ 3 + 4 * u ^ 2 + 2 * u + 1) *
        (u ^ 4 - 2 * u ^ 3 + 4 * u ^ 2 - 2 * u + 1) ∧
    u ^ 8 - 4 * u ^ 6 + 10 * u ^ 4 - 4 * u ^ 2 + 1 =
      (u ^ 4 + 2 * u ^ 3 - 2 * u + 1) * (u ^ 4 - 2 * u ^ 3 + 2 * u + 1) := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Eq. (12) (`\label{a,b,c parametrizacija 1}`, lines 320--328)**: for every
$u \in \mathbb{Q} \setminus \{0, 1, -1\}$, `(firstFamilyA u, firstFamilyB u, firstFamilyC u)`
agrees with Proposition 1 applied to $r = \frac{u^4+1}{2u(u^2+1)}$, $s = \frac{u^4+1}{2u(u^2-1)}$,
and is an ordered regular rational quartic Diophantine triple. -/
theorem firstFamily_isRegularQuarticTriple {u : ℚ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hun1 : u ≠ -1) :
    IsRegularQuarticTripleOrdered (firstFamilyA u) (firstFamilyB u) (firstFamilyC u) := by
  have hu2p : u ^ 2 + 1 ≠ 0 := by positivity
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hup1 : u + 1 ≠ 0 := fun h ↦ hun1 (by linarith)
  have hu2m : u ^ 2 - 1 ≠ 0 := by
    have : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [this]; exact mul_ne_zero hum1 hup1
  have hu4p : u ^ 4 + 1 ≠ 0 := by positivity
  set r := (u ^ 4 + 1) / (2 * u * (u ^ 2 + 1))
  set s := (u ^ 4 + 1) / (2 * u * (u ^ 2 - 1))
  set t := (u ^ 8 - 6 * u ^ 4 + 1) / (4 * u ^ 2 * (u ^ 4 + 1))
  have hr1 : r ≠ 1 := by
    intro h
    have hc : u ^ 4 + 1 = 2 * u * (u ^ 2 + 1) :=
      (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hu2p)).mp h
    apply rat_not_isSquare_three
    refine ⟨(u ^ 2 - u + 1) / u, ?_⟩
    rw [← sq]
    field_simp [hu0]
    linear_combination -hc
  have hrn1 : r ≠ -1 := by
    intro h
    have hc : u ^ 4 + 1 = -(2 * u * (u ^ 2 + 1)) := by
      have hd := mul_ne_zero (mul_ne_zero two_ne_zero hu0) hu2p
      linear_combination (div_eq_iff hd).mp h
    apply rat_not_isSquare_three
    refine ⟨(u ^ 2 + u + 1) / u, ?_⟩
    rw [← sq]
    field_simp [hu0]
    linear_combination -hc
  have hs1 : s ≠ 1 := by
    intro h
    have hc : u ^ 4 + 1 = 2 * u * (u ^ 2 - 1) :=
      (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hu2m)).mp h
    have hpos : 0 < u ^ 4 - 2 * u ^ 3 + 2 * u + 1 := by
      nlinarith [sq_nonneg (u ^ 2 - u - 1), sq_pos_of_ne_zero hu0]
    linarith
  have hsn1 : s ≠ -1 := by
    intro h
    have hc : u ^ 4 + 1 = -(2 * u * (u ^ 2 - 1)) := by
      have hd := mul_ne_zero (mul_ne_zero two_ne_zero hu0) hu2m
      linear_combination (div_eq_iff hd).mp h
    have hpos : 0 < u ^ 4 + 2 * u ^ 3 - 2 * u + 1 := by
      nlinarith [sq_nonneg (u ^ 2 + u - 1), sq_pos_of_ne_zero hu0]
    linarith
  have hsr : s ≠ r := by
    intro h
    have hdiff : s - r = 0 := sub_eq_zero.mpr h
    dsimp only [s, r] at hdiff
    have hs_eq : (u ^ 4 + 1) / (2 * u * (u ^ 2 - 1)) - (u ^ 4 + 1) / (2 * u * (u ^ 2 + 1)) =
        (u ^ 4 + 1) / (u * (u ^ 2 - 1) * (u ^ 2 + 1)) := by
      field_simp [hu0, hu2m, hu2p]; ring
    rw [hs_eq] at hdiff
    exact div_ne_zero hu4p (mul_ne_zero (mul_ne_zero hu0 hu2m) hu2p) hdiff
  have hs_negr : s ≠ -r := by
    intro h
    have hsum : s + r = 0 := add_eq_zero_iff_eq_neg.mpr h
    dsimp only [s, r] at hsum
    have hs_eq : (u ^ 4 + 1) / (2 * u * (u ^ 2 - 1)) + (u ^ 4 + 1) / (2 * u * (u ^ 2 + 1)) =
        u * (u ^ 4 + 1) / ((u ^ 2 - 1) * (u ^ 2 + 1)) := by
      field_simp [hu0, hu2m, hu2p]; ring
    rw [hs_eq] at hsum
    exact div_ne_zero (mul_ne_zero hu0 hu4p) (mul_ne_zero hu2m hu2p) hsum
  have hu4m : u ^ 4 - 1 ≠ 0 := by
    have : u ^ 4 - 1 = (u ^ 2 - 1) * (u ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero hu2m hu2p
  have ht_eq : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 := by
    have ha_eq : s ^ 2 - r ^ 2 = (u ^ 4 + 1) ^ 2 / (u ^ 4 - 1) ^ 2 := by
      dsimp only [s, r]; field_simp [hu0, hu2m, hu2p, hu4m]; ring
    have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
      rw [ha_eq]; exact div_ne_zero (pow_ne_zero 2 hu4p) (pow_ne_zero 2 hu4m)
    rw [div_eq_iff ha_ne, ha_eq]
    dsimp only [s, r, t]
    field_simp [hu0, hu2m, hu2p, hu4m, hu4p]; ring
  obtain ⟨hb_div, hc_div, hreg⟩ := prop_abc_definition hr1 hrn1 hs1 hsn1 hsr hs_negr ht_eq
  have ha_match : regTripleA r s = firstFamilyA u := by
    rw [regTripleA_def]
    dsimp [firstFamilyA, r, s]
    field_simp [hu0, hu2m, hu2p, hu4m]; ring
  have hb_match : regTripleB r t = firstFamilyB u := by
    rw [hb_div, ha_match]
    dsimp [firstFamilyA, firstFamilyB, r]
    field_simp [hu0, hu2m, hu2p, hu4m, hu4p]; ring
  have hc_match : regTripleC s t = firstFamilyC u := by
    rw [hc_div, ha_match]
    dsimp [firstFamilyA, firstFamilyC, s]
    field_simp [hu0, hu2m, hu2p, hu4m, hu4p]; ring
  rwa [ha_match, hb_match, hc_match] at hreg

/-- Unordered `Finset ℚ` family produced by Eq. (12). -/
@[expose]
def firstFamilyFinset (u : ℚ) : Finset ℚ :=
  {firstFamilyA u, firstFamilyB u, firstFamilyC u}

/-- Positivity of all three entries `(firstFamilyA u, firstFamilyB u, firstFamilyC u)` for every
rational $u \ge 3$ (proof of Theorem 1, lines 335--344). -/
theorem firstFamily_pos_of_three_le {u : ℚ} (hu : 3 ≤ u) :
    0 < firstFamilyA u ∧ 0 < firstFamilyB u ∧ 0 < firstFamilyC u := by
  have hu0 : 0 < u := by linarith
  have hu2m : 0 < u ^ 2 - 1 := by nlinarith
  have hu4m : 0 < u ^ 4 - 1 := by
    have : u ^ 4 - 1 = (u ^ 2 - 1) * (u ^ 2 + 1) := by ring
    rw [this]; positivity
  have ha_pos : 0 < firstFamilyA u := by
    dsimp [firstFamilyA]; positivity
  have hb_f1 : 0 < u ^ 8 - 4 * u ^ 6 - 6 * u ^ 4 - 4 * u ^ 2 + 1 := by
    rw [(firstFamily_octic_factorizations u).1]
    have hf1 : 0 < u ^ 4 + 2 * u ^ 3 + 2 * u + 1 := by positivity
    have hf2 : 0 < u ^ 4 - 2 * u ^ 3 - 2 * u + 1 := by
      have hdecomp : u ^ 4 - 2 * u ^ 3 - 2 * u + 1 =
          (u - 3) * (u ^ 3 + u ^ 2 + 3 * u + 7) + 22 := by ring
      rw [hdecomp]
      have hp1 : 0 ≤ u - 3 := by linarith
      have hp2 : 0 < u ^ 3 + u ^ 2 + 3 * u + 7 := by positivity
      nlinarith
    exact mul_pos hf1 hf2
  have hb_f2 : 0 < u ^ 8 + 4 * u ^ 6 + 10 * u ^ 4 + 4 * u ^ 2 + 1 := by positivity
  have hb_pos : 0 < firstFamilyB u := by
    dsimp [firstFamilyB]
    exact div_pos (mul_pos (mul_pos hb_f1 hb_f2) (sq_pos_of_pos hu2m)) (by positivity)
  have hc_f1 : 0 < u ^ 8 + 4 * u ^ 6 - 6 * u ^ 4 + 4 * u ^ 2 + 1 := by
    have hsq : u ^ 8 + 4 * u ^ 6 - 6 * u ^ 4 + 4 * u ^ 2 + 1 =
        (u ^ 4 - 3) ^ 2 + 4 * u ^ 6 + 4 * u ^ 2 - 8 := by ring
    rw [hsq]
    have hu6 : 4 ≤ u ^ 6 := by
      have : (3 : ℚ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
      linarith
    nlinarith [sq_nonneg (u ^ 4 - 3), sq_nonneg u]
  have hc_f2 : 0 < u ^ 8 - 4 * u ^ 6 + 10 * u ^ 4 - 4 * u ^ 2 + 1 := by
    have hsq : u ^ 8 - 4 * u ^ 6 + 10 * u ^ 4 - 4 * u ^ 2 + 1 =
        (u ^ 4 - 2 * u ^ 2) ^ 2 + 6 * u ^ 4 - 4 * u ^ 2 + 1 := by ring
    rw [hsq]
    have : 6 * u ^ 4 - 4 * u ^ 2 + 1 = (2 * u ^ 2 - 1) ^ 2 + 2 * u ^ 4 := by ring
    nlinarith [sq_nonneg (u ^ 4 - 2 * u ^ 2), sq_nonneg (2 * u ^ 2 - 1)]
  have hc_pos : 0 < firstFamilyC u := by
    dsimp [firstFamilyC]
    exact div_pos (mul_pos (mul_pos hc_f1 hc_f2) (by positivity))
      (mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (sq_pos_of_pos hu2m))
        (by positivity))
  exact ⟨ha_pos, hb_pos, hc_pos⟩

/-- Concrete positive regular quartic Diophantine triple at $u = 3$ (line 348):
$(a, b, c) = \left(\frac{1681}{1600}, \frac{8063044}{3404025}, \frac{62349625}{8714304}\right)$. -/
theorem firstFamily_u3_witness :
    firstFamilyA 3 = 1681 / 1600 ∧
      firstFamilyB 3 = 8063044 / 3404025 ∧
      firstFamilyC 3 = 62349625 / 8714304 ∧
      IsRegularQuarticTripleOrdered (1681 / 1600) (8063044 / 3404025) (62349625 / 8714304) := by
  have h1 : firstFamilyA 3 = 1681 / 1600 := by unfold firstFamilyA; norm_num
  have h2 : firstFamilyB 3 = 8063044 / 3404025 := by unfold firstFamilyB; norm_num
  have h3 : firstFamilyC 3 = 62349625 / 8714304 := by unfold firstFamilyC; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [← h1, ← h2, ← h3]
  exact firstFamily_isRegularQuarticTriple (by norm_num) (by norm_num) (by norm_num)

/-- For $u \ge 3$, `firstFamilyA u < 2`, whereas `2 < firstFamilyB u` and `2 < firstFamilyC u`;
hence `firstFamilyA u` is uniquely recovered as the minimum element of `firstFamilyFinset u`. -/
private lemma firstFamily_min_element_of_three_le {u : ℚ} (hu : 3 ≤ u) :
    firstFamilyA u < 2 ∧ 2 < firstFamilyB u ∧ 2 < firstFamilyC u := by
  have hu0 : 0 < u := by linarith
  have hu4_ge : 81 ≤ u ^ 4 := by
    have : (3 : ℚ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu 4
    linarith
  have ha_lt : firstFamilyA u < 2 := by
    dsimp [firstFamilyA]
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith
  have hb_gt : 2 < firstFamilyB u := by
    dsimp [firstFamilyB]
    have hden_pos : 0 < 16 * (u ^ 4 + 1) ^ 2 * (u ^ 2 + 1) ^ 2 * u ^ 4 := by positivity
    rw [lt_div_iff₀ hden_pos]
    set t := u - 3
    have ht : 0 ≤ t := by linarith
    have hu_eq : u = t + 3 := by ring
    rw [hu_eq]
    have hdiff_full :
        ((t + 3) ^ 8 - 4 * (t + 3) ^ 6 - 6 * (t + 3) ^ 4 - 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 8 + 4 * (t + 3) ^ 6 + 10 * (t + 3) ^ 4 + 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 2 - 1) ^ 2 -
          2 * (16 * ((t + 3) ^ 4 + 1) ^ 2 * ((t + 3) ^ 2 + 1) ^ 2 * (t + 3) ^ 4) =
        t ^ 20 + 60 * t ^ 19 + 1708 * t ^ 18 + 30672 * t ^ 17 + 389648 * t ^ 16 +
          3721344 * t ^ 15 + 27713776 * t ^ 14 + 164717664 * t ^ 13 + 792998552 * t ^ 12 +
          3120092640 * t ^ 11 + 10075963712 * t ^ 10 + 26712793536 * t ^ 9 +
          57916454528 * t ^ 8 + 101840083968 * t ^ 7 + 143225826880 * t ^ 6 +
          157648510080 * t ^ 5 + 131312398736 * t ^ 4 + 78380922048 * t ^ 3 +
          30431116096 * t ^ 2 + 6237657600 * t + 321278464 := by ring
    have hnonneg : 0 <
        ((t + 3) ^ 8 - 4 * (t + 3) ^ 6 - 6 * (t + 3) ^ 4 - 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 8 + 4 * (t + 3) ^ 6 + 10 * (t + 3) ^ 4 + 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 2 - 1) ^ 2 -
          2 * (16 * ((t + 3) ^ 4 + 1) ^ 2 * ((t + 3) ^ 2 + 1) ^ 2 * (t + 3) ^ 4) := by
      rw [hdiff_full]
      positivity
    linarith
  have hc_gt : 2 < firstFamilyC u := by
    dsimp [firstFamilyC]
    have hu2m : 0 < u ^ 2 - 1 := by nlinarith
    have hden_pos : 0 < 16 * (u ^ 4 + 1) ^ 2 * (u ^ 2 - 1) ^ 2 * u ^ 4 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (sq_pos_of_pos hu2m)) (by positivity)
    rw [lt_div_iff₀ hden_pos]
    set t := u - 3
    have ht : 0 ≤ t := by linarith
    have hu_eq : u = t + 3 := by ring
    rw [hu_eq]
    have hdiff_full :
        ((t + 3) ^ 8 + 4 * (t + 3) ^ 6 - 6 * (t + 3) ^ 4 + 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 8 - 4 * (t + 3) ^ 6 + 10 * (t + 3) ^ 4 - 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 2 + 1) ^ 2 -
          2 * (16 * ((t + 3) ^ 4 + 1) ^ 2 * ((t + 3) ^ 2 - 1) ^ 2 * (t + 3) ^ 4) =
        t ^ 20 + 60 * t ^ 19 + 1712 * t ^ 18 + 30888 * t ^ 17 + 395156 * t ^ 16 +
          3809472 * t ^ 15 + 28705424 * t ^ 14 + 173054496 * t ^ 13 + 847301528 * t ^ 12 +
          3400533216 * t ^ 11 + 11241213664 * t ^ 10 + 30641937024 * t ^ 9 +
          68707331552 * t ^ 8 + 125951884032 * t ^ 7 + 186789253568 * t ^ 6 +
          220494775680 * t ^ 5 + 202173711248 * t ^ 4 + 138667911360 * t ^ 3 +
          66879954560 * t ^ 2 + 20208639360 * t + 2874945088 := by ring
    have hnonneg : 0 <
        ((t + 3) ^ 8 + 4 * (t + 3) ^ 6 - 6 * (t + 3) ^ 4 + 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 8 - 4 * (t + 3) ^ 6 + 10 * (t + 3) ^ 4 - 4 * (t + 3) ^ 2 + 1) *
          ((t + 3) ^ 2 + 1) ^ 2 -
          2 * (16 * ((t + 3) ^ 4 + 1) ^ 2 * ((t + 3) ^ 2 - 1) ^ 2 * (t + 3) ^ 4) := by
      rw [hdiff_full]
      positivity
    linarith
  exact ⟨ha_lt, hb_gt, hc_gt⟩

/-- Strict antitonicity of `firstFamilyA` on `(1, ∞)`. -/
theorem firstFamilyA_strictAntiOn : StrictAntiOn firstFamilyA {u : ℚ | 1 < u} := by
  intro u hu v hv huv
  change 1 < u at hu
  change 1 < v at hv
  have hu4 : 0 < u ^ 4 - 1 := by
    have : 1 ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu (by norm_num) (by norm_num)
    linarith
  have hv4 : 0 < v ^ 4 - 1 := by
    have : 1 ^ 4 < v ^ 4 := pow_lt_pow_left₀ hv (by norm_num) (by norm_num)
    linarith
  have huv4 : u ^ 4 < v ^ 4 := pow_lt_pow_left₀ huv (by linarith) (by norm_num)
  have hbase_u : 0 < (u ^ 4 + 1) / (u ^ 4 - 1) := div_pos (by positivity) hu4
  have hbase_v : 0 < (v ^ 4 + 1) / (v ^ 4 - 1) := div_pos (by positivity) hv4
  have hlt_base : (v ^ 4 + 1) / (v ^ 4 - 1) < (u ^ 4 + 1) / (u ^ 4 - 1) := by
    rw [div_lt_div_iff₀ hv4 hu4]
    nlinarith
  dsimp [firstFamilyA]
  rw [← div_pow, ← div_pow]
  exact pow_lt_pow_left₀ hlt_base hbase_v.le (by norm_num)

/-- **Theorem 1 (`\label{inftly many positive triples}`, line 332)**: there are infinitely many
regular rational quartic Diophantine triples (`Finset ℚ`) whose elements are all strictly
positive. -/
theorem thm_infinitely_many_positive :
    {S : Finset ℚ | IsRegularQuarticFinset S ∧ ∀ x ∈ S, 0 < x}.Infinite := by
  let seq : ℕ → Finset ℚ := fun n ↦ firstFamilyFinset ((n : ℚ) + 3)
  refine Set.infinite_of_injective_forall_mem (f := seq) ?_ ?_
  · intro m n hmn
    dsimp [seq, firstFamilyFinset] at hmn
    set u : ℚ := (m : ℚ) + 3
    set v : ℚ := (n : ℚ) + 3
    have hu3 : 3 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℚ) m]
    have hv3 : 3 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℚ) n]
    obtain ⟨hau_lt, hbu_gt, hcu_gt⟩ := firstFamily_min_element_of_three_le hu3
    obtain ⟨hav_lt, hbv_gt, hcv_gt⟩ := firstFamily_min_element_of_three_le hv3
    have hmem : firstFamilyA u ∈ ({firstFamilyA v, firstFamilyB v, firstFamilyC v} : Finset ℚ) := by
      rw [← hmn]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have ha_eq : firstFamilyA u = firstFamilyA v := by
      rcases hmem with h1 | h2 | h3
      · exact h1
      · linarith
      · linarith
    have huv : u = v :=
      firstFamilyA_strictAntiOn.injOn (by change 1 < u; linarith)
        (by change 1 < v; linarith) ha_eq
    have hcast : (m : ℚ) = (n : ℚ) := by dsimp [u, v] at huv; linarith
    exact_mod_cast hcast
  · intro n
    set u : ℚ := (n : ℚ) + 3
    have hu3 : 3 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℚ) n]
    obtain ⟨ha_pos, hb_pos, hc_pos⟩ := firstFamily_pos_of_three_le hu3
    have hreg := firstFamily_isRegularQuarticTriple (u := u)
      (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [isRegularQuarticFinset_iff, isRegularEvenPowerFinset_iff]
      exact ⟨firstFamilyA u, firstFamilyB u, firstFamilyC u, rfl,
        isRegularQuarticTripleOrdered_iff.mp hreg⟩
    · intro x hx
      dsimp [seq, firstFamilyFinset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

/-- **Remark 3a (negation symmetry, line 351)**: if `(a, b, c)` is a `k`-th power Diophantine
triple, then `(-a, -b, -c)` is also a `k`-th power Diophantine triple; for `2k`-th powers,
`Finset` regularity (`regularityPoly = 4`) is also preserved under elementwise negation
`{-a, -b, -c}`. -/
theorem neg_isQuarticDiophantineTriple {a b c : ℚ} (h : IsQuarticDiophantineTriple a b c) :
    IsQuarticDiophantineTriple (-a) (-b) (-c) := by
  rw [isQuarticDiophantineTriple_iff] at h ⊢
  rcases h with ⟨ha, hb, hc, hab, hac, hbc, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
  refine ⟨neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, neg_ne_zero.mpr hc,
    fun h ↦ hab (neg_inj.mp h), fun h ↦ hac (neg_inj.mp h), fun h ↦ hbc (neg_inj.mp h),
    ⟨r, by linear_combination hr⟩, ⟨s, by linear_combination hs⟩,
    ⟨t, by linear_combination ht⟩⟩

theorem neg_isRegularQuarticFinset {a b c : ℚ}
    (h : IsRegularQuarticFinset ({a, b, c} : Finset ℚ)) :
    IsRegularQuarticFinset ({-a, -b, -c} : Finset ℚ) := by
  rw [isRegularQuarticFinset_iff, (isRegularEvenPowerFinset_tfae (by omega)).2] at h ⊢
  rcases h with ⟨hfin, hpoly⟩
  have h4 : IsRingPowerDiophantineTriple 4 a b c :=
    isRingPowerDiophantineTuple_triple_iff.mp (isEvenPowerDiophantineFinset_iff.mp hfin)
  have htr : IsQuarticDiophantineTriple a b c :=
    isQuarticDiophantineTriple_iff.mpr (isRingPowerDiophantineTriple_iff.mp h4)
  have hneg := neg_isQuarticDiophantineTriple htr
  have hneg4 : IsRingPowerDiophantineTriple 4 (-a) (-b) (-c) :=
    isRingPowerDiophantineTriple_iff.mpr (isQuarticDiophantineTriple_iff.mp hneg)
  refine ⟨isEvenPowerDiophantineFinset_iff.mpr (isRingPowerDiophantineTuple_triple_iff.mpr hneg4),
    ?_⟩
  rw [← hpoly, regularityPoly_def, regularityPoly_def]
  ring

/-- **Remark 3b (infinitely many all-negative regular quartic triples, line 351)**. -/
theorem remark3_infinitely_many_negative :
    {S : Finset ℚ | IsRegularQuarticFinset S ∧ ∀ x ∈ S, x < 0}.Infinite := by
  let seq : ℕ → Finset ℚ := fun n ↦
    {-firstFamilyA ((n : ℚ) + 3), -firstFamilyB ((n : ℚ) + 3), -firstFamilyC ((n : ℚ) + 3)}
  refine Set.infinite_of_injective_forall_mem (f := seq) ?_ ?_
  · intro m n hmn
    set u : ℚ := (m : ℚ) + 3
    set v : ℚ := (n : ℚ) + 3
    have hu3 : 3 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℚ) m]
    have hv3 : 3 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℚ) n]
    obtain ⟨hau_lt, hbu_gt, hcu_gt⟩ := firstFamily_min_element_of_three_le hu3
    obtain ⟨hav_lt, hbv_gt, hcv_gt⟩ := firstFamily_min_element_of_three_le hv3
    have hmem : -firstFamilyA u ∈ seq n := by rw [← hmn]; simp [seq, u]
    simp only [seq, Finset.mem_insert, Finset.mem_singleton] at hmem
    have ha_eq : firstFamilyA u = firstFamilyA v := by
      rcases hmem with h1 | h2 | h3
      · dsimp [v]; linarith
      · dsimp [v] at h2 hbv_gt; linarith
      · dsimp [v] at h3 hcv_gt; linarith
    have huv : u = v :=
      firstFamilyA_strictAntiOn.injOn (by change 1 < u; linarith)
        (by change 1 < v; linarith) ha_eq
    have hcast : (m : ℚ) = (n : ℚ) := by dsimp [u, v] at huv; linarith
    exact_mod_cast hcast
  · intro n
    set u : ℚ := (n : ℚ) + 3
    have hu3 : 3 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℚ) n]
    obtain ⟨ha_pos, hb_pos, hc_pos⟩ := firstFamily_pos_of_three_le hu3
    have hreg :
        IsRegularQuarticFinset ({firstFamilyA u, firstFamilyB u, firstFamilyC u} : Finset ℚ) := by
      rw [isRegularQuarticFinset_iff, isRegularEvenPowerFinset_iff]
      exact ⟨firstFamilyA u, firstFamilyB u, firstFamilyC u, rfl,
        isRegularQuarticTripleOrdered_iff.mp
          (firstFamily_isRegularQuarticTriple (u := u) (by linarith) (by linarith) (by linarith))⟩
    refine ⟨neg_isRegularQuarticFinset hreg, ?_⟩
    intro x hx
    simp only [seq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp [u] at ha_pos hb_pos hc_pos <;> linarith

/-- **Remark 3c (infinitely many mixed-sign regular quartic triples, line 352)**: choosing
$u_n = 1 + \frac{1}{n + 2} \in (1, \frac{3}{2}]$ makes $b(u_n) < 0$ while $a(u_n) > 0$ and
$c(u_n) > 0$, producing infinitely many pairwise distinct mixed-sign regular quartic triples. -/
theorem remark3_infinitely_many_mixed_sign :
    {S : Finset ℚ | IsRegularQuarticFinset S ∧ (∃ x ∈ S, 0 < x) ∧ (∃ y ∈ S, y < 0)}.Infinite := by
  let u_seq : ℕ → ℚ := fun n ↦ 1 + 1 / ((n : ℚ) + 2)
  let seq : ℕ → Finset ℚ := fun n ↦ firstFamilyFinset (u_seq n)
  have hu_bounds : ∀ n, 1 < u_seq n ∧ u_seq n ≤ 3 / 2 := by
    intro n
    dsimp [u_seq]
    have hd : (2 : ℚ) ≤ (n : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) n]
    have hpos : 0 < 1 / ((n : ℚ) + 2) := div_pos one_pos (by linarith)
    have hle : 1 / ((n : ℚ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
    exact ⟨by linarith, by linarith⟩
  have hb_neg : ∀ n, firstFamilyB (u_seq n) < 0 := by
    intro n
    obtain ⟨hu_gt1, hu_le⟩ := hu_bounds n
    set u := u_seq n
    have hu2m : 0 < u ^ 2 - 1 := by nlinarith
    have hf1_pos : 0 < u ^ 4 + 2 * u ^ 3 + 2 * u + 1 := by positivity
    have hf2_neg : u ^ 4 - 2 * u ^ 3 - 2 * u + 1 < 0 := by
      have hfac : u ^ 4 - 2 * u ^ 3 - 2 * u + 1 =
          u ^ 3 * (u - 2) - (2 * u - 1) := by ring
      rw [hfac]
      have h1 : u - 2 < 0 := by linarith
      have h2 : 0 < u ^ 3 := by positivity
      have h3 : 0 < 2 * u - 1 := by linarith
      nlinarith
    have hoctic_neg : u ^ 8 - 4 * u ^ 6 - 6 * u ^ 4 - 4 * u ^ 2 + 1 < 0 := by
      rw [(firstFamily_octic_factorizations u).1]
      exact mul_neg_of_pos_of_neg hf1_pos hf2_neg
    have hoctic2_pos : 0 < u ^ 8 + 4 * u ^ 6 + 10 * u ^ 4 + 4 * u ^ 2 + 1 := by positivity
    dsimp [firstFamilyB]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hoctic_neg hoctic2_pos) (sq_pos_of_pos hu2m))
      (by positivity)
  refine Set.infinite_of_injective_forall_mem (f := seq) ?_ ?_
  · -- Injectivity: for u ∈ (1, 3/2], b(u) < 0 while a(u) > 0 and c(u) > 0; wait—recover b or
    intro m n hmn
    have ha_pos : ∀ k, 0 < firstFamilyA (u_seq k) := fun k ↦ by
      obtain ⟨hu1, _⟩ := hu_bounds k
      have hu4m : 0 < (u_seq k) ^ 4 - 1 := by
        have : 1 ^ 4 < (u_seq k) ^ 4 := pow_lt_pow_left₀ hu1 (by norm_num) (by norm_num)
        linarith
      dsimp [firstFamilyA]; positivity
    have ha_lt_c : ∀ k, firstFamilyA (u_seq k) < firstFamilyC (u_seq k) := by
      intro k
      obtain ⟨hu1, _⟩ := hu_bounds k
      set u := u_seq k
      have hu2p : u ^ 2 + 1 ≠ 0 := by positivity
      have hu2m_pos : 0 < u ^ 2 - 1 := by nlinarith
      have hu4m_pos : 0 < u ^ 4 - 1 := by
        have : u ^ 4 - 1 = (u ^ 2 - 1) * (u ^ 2 + 1) := by ring
        rw [this]; positivity
      set r := (u ^ 4 + 1) / (2 * u * (u ^ 2 + 1))
      set t := (u ^ 8 - 6 * u ^ 4 + 1) / (4 * u ^ 2 * (u ^ 4 + 1))
      have hdiff : firstFamilyC u - firstFamilyA u = r ^ 2 + t ^ 2 := by
        dsimp [firstFamilyC, firstFamilyA, r, t]
        have hu0 : u ≠ 0 := by linarith
        have hu2m : u ^ 2 - 1 ≠ 0 := hu2m_pos.ne'
        have hu4m : u ^ 4 - 1 ≠ 0 := hu4m_pos.ne'
        have hu4p : u ^ 4 + 1 ≠ 0 := by positivity
        field_simp [hu0, hu2m, hu2p, hu4m, hu4p]; ring
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hpos_rt : 0 < r ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) (sq_nonneg t)
      linarith
    have hbm := hb_neg m; have hbn := hb_neg n
    have ham := ha_pos m; have han := ha_pos n
    have hacm := ha_lt_c m; have hacn := ha_lt_c n
    have hmem_b : firstFamilyB (u_seq m) ∈ seq n := by rw [← hmn]; simp [seq, firstFamilyFinset]
    have hmem_c : firstFamilyC (u_seq m) ∈ seq n := by rw [← hmn]; simp [seq, firstFamilyFinset]
    have hmem_c' : firstFamilyC (u_seq n) ∈ seq m := by rw [hmn]; simp [seq, firstFamilyFinset]
    have hmem_a : firstFamilyA (u_seq m) ∈ seq n := by rw [← hmn]; simp [seq, firstFamilyFinset]
    have hmem_a' : firstFamilyA (u_seq n) ∈ seq m := by rw [hmn]; simp [seq, firstFamilyFinset]
    simp only [seq, firstFamilyFinset, Finset.mem_insert, Finset.mem_singleton] at hmem_b hmem_c
    simp only [seq, firstFamilyFinset, Finset.mem_insert, Finset.mem_singleton] at hmem_c' hmem_a
    simp only [seq, firstFamilyFinset, Finset.mem_insert, Finset.mem_singleton] at hmem_a'
    have hc_le : firstFamilyC (u_seq m) ≤ firstFamilyC (u_seq n) := by
      rcases hmem_c with h1 | h2 | h3 <;> linarith
    have hc_ge : firstFamilyC (u_seq n) ≤ firstFamilyC (u_seq m) := by
      rcases hmem_c' with h1 | h2 | h3 <;> linarith
    have hc_eq : firstFamilyC (u_seq m) = firstFamilyC (u_seq n) := le_antisymm hc_le hc_ge
    have ha_le : firstFamilyA (u_seq m) ≤ firstFamilyA (u_seq n) := by
      rcases hmem_a with h1 | h2 | h3
      · linarith
      · linarith
      · exfalso; linarith
    have ha_ge : firstFamilyA (u_seq n) ≤ firstFamilyA (u_seq m) := by
      rcases hmem_a' with h1 | h2 | h3
      · linarith
      · linarith
      · exfalso; linarith
    have ha_eq : firstFamilyA (u_seq m) = firstFamilyA (u_seq n) := le_antisymm ha_le ha_ge
    have hu_eq : u_seq m = u_seq n :=
      firstFamilyA_strictAntiOn.injOn (hu_bounds m).1 (hu_bounds n).1 ha_eq
    dsimp [u_seq] at hu_eq
    have hd_m : (m : ℚ) + 2 ≠ 0 := by positivity
    have hd_n : (n : ℚ) + 2 ≠ 0 := by positivity
    have hinv : 1 / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) := by linarith
    have hmn_q : (m : ℚ) + 2 = (n : ℚ) + 2 := by
      rw [div_eq_div_iff hd_m hd_n] at hinv
      linarith
    have hcast : (m : ℚ) = (n : ℚ) := by linarith
    exact_mod_cast hcast
  · intro n
    obtain ⟨hu1, _⟩ := hu_bounds n
    have hreg := firstFamily_isRegularQuarticTriple (u := u_seq n)
      (by linarith) (by linarith) (by linarith)
    have ha_pos : 0 < firstFamilyA (u_seq n) := by
      have hu4m : 0 < (u_seq n) ^ 4 - 1 := by
        have : 1 ^ 4 < (u_seq n) ^ 4 := pow_lt_pow_left₀ hu1 (by norm_num) (by norm_num)
        linarith
      dsimp [firstFamilyA]; positivity
    have hreg_fin : IsRegularQuarticFinset (seq n) := by
      dsimp [seq, firstFamilyFinset]
      rw [isRegularQuarticFinset_iff, isRegularEvenPowerFinset_iff]
      exact ⟨firstFamilyA (u_seq n), firstFamilyB (u_seq n), firstFamilyC (u_seq n), rfl,
        isRegularQuarticTripleOrdered_iff.mp hreg⟩
    exact ⟨hreg_fin,
      ⟨firstFamilyA (u_seq n), by simp [seq, firstFamilyFinset], ha_pos⟩,
      ⟨firstFamilyB (u_seq n), by simp [seq, firstFamilyFinset], hb_neg n⟩⟩

/-! ### Section 4: Second Parametric Family and Proposition 4 -/

/-- Quartic reduction (`\label{s^2-r^2 = k*kvadrat}`, lines 359--365): setting
$s = \frac{ku^2 + 1}{ku^2 - 1} r$ makes $s^2 - r^2 = k \left(\frac{2ur}{ku^2 - 1}\right)^2$,
reduces $\frac{s^2 r^2 - 1}{s^2 - r^2} = t^2$ to $(ku^2 + 1)^2 r^4 - (ku^2 - 1)^2 = k (2urt)^2$,
and admits the rational basepoint $(r, t) = (1, 1)$. -/
theorem secondFamily_k_quartic_reduction {k u r t : ℚ} (hk : k ≠ 0) (hu : u ≠ 0)
    (hden : k * u ^ 2 - 1 ≠ 0) (hr : r ≠ 0) :
    let s := (k * u ^ 2 + 1) / (k * u ^ 2 - 1) * r
    s ^ 2 - r ^ 2 = k * (2 * u * r / (k * u ^ 2 - 1)) ^ 2 ∧
      ((s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 ↔
        (k * u ^ 2 + 1) ^ 2 * r ^ 4 - (k * u ^ 2 - 1) ^ 2 = k * (2 * u * r * t) ^ 2) ∧
      (k * u ^ 2 + 1) ^ 2 * (1 : ℚ) ^ 4 - (k * u ^ 2 - 1) ^ 2 =
        k * (2 * u * 1 * 1) ^ 2 := by
  intro s
  have ha_eq : s ^ 2 - r ^ 2 = k * (2 * u * r / (k * u ^ 2 - 1)) ^ 2 := by
    dsimp only [s]
    generalize hd : k * u ^ 2 - 1 = d at hden ⊢
    field_simp; subst hd; ring
  have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
    rw [ha_eq]
    exact mul_ne_zero hk
      (pow_ne_zero 2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu) hr) hden))
  refine ⟨ha_eq, ?_, by ring⟩
  rw [div_eq_iff ha_ne]
  have hnum : s ^ 2 * r ^ 2 - 1 =
      ((k * u ^ 2 + 1) ^ 2 * r ^ 4 - (k * u ^ 2 - 1) ^ 2) / (k * u ^ 2 - 1) ^ 2 := by
    dsimp only [s]
    generalize hd : k * u ^ 2 - 1 = d at hden ⊢
    field_simp
  rw [hnum, ha_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  have hrhs : t ^ 2 * (k * ((2 * u * r) ^ 2 / (k * u ^ 2 - 1) ^ 2)) * (k * u ^ 2 - 1) ^ 2 =
      k * (2 * u * r * t) ^ 2 := by
    generalize hd : k * u ^ 2 - 1 = d at hden ⊢
    field_simp
  rw [hrhs]

/-- The short Weierstrass curve $y^2 = x^3 + 4 \alpha^2 (\alpha^2 - 1)^2 x$
(`\label{second_parametrization}`, line 382) over any commutative ring `R`. -/
@[expose]
def secondFamilyCurveOver {R : Type*} [CommRing R] (α : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 4 * α ^ 2 * (α ^ 2 - 1) ^ 2
  a₆ := 0

instance secondFamilyCurveOver_isCharNeTwoNF {R : Type*} [CommRing R] (α : R) :
    (secondFamilyCurveOver α).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

theorem secondFamilyCurveOver_equation_iff {R : Type*} [CommRing R] (α x y : R) :
    (secondFamilyCurveOver α).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 4 * α ^ 2 * (α ^ 2 - 1) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [secondFamilyCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Polynomial model of $y^2 = x^3 + 4 X^2 (X^2 - 1)^2 x$ over `ℚ[X]`. -/
@[expose]
noncomputable def secondFamilyPolyCurve : WeierstrassCurve ℚ[X] :=
  secondFamilyCurveOver (X : ℚ[X])

/-- Generic curve $y^2 = x^3 + 4\alpha^2(\alpha^2 - 1)^2 x$ over $\mathbb{Q}(\alpha)$
(`RatFunc ℚ`). -/
@[expose]
noncomputable def secondFamilyCurve : WeierstrassCurve (RatFunc ℚ) :=
  secondFamilyPolyCurve.baseChange (RatFunc ℚ)

theorem secondFamilyCurve_eq_over :
    secondFamilyCurve = secondFamilyCurveOver (RatFunc.X : RatFunc ℚ) := by
  ext <;> simp [secondFamilyCurve, secondFamilyPolyCurve, secondFamilyCurveOver,
    RatFunc.algebraMap_X, map_ofNat]

instance secondFamilyCurve_isCharNeTwoNF : secondFamilyCurve.IsCharNeTwoNF where
  a₁ := by simp [secondFamilyCurve, secondFamilyPolyCurve, secondFamilyCurveOver]
  a₃ := by simp [secondFamilyCurve, secondFamilyPolyCurve, secondFamilyCurveOver]

instance secondFamilyCurve_isElliptic : secondFamilyCurve.IsElliptic := by
  rw [secondFamilyCurve_eq_over]
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (secondFamilyCurveOver (RatFunc.X : RatFunc ℚ)).Δ =
      -4096 * (RatFunc.X : RatFunc ℚ) ^ 6 * ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) ^ 6 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
    simp only [secondFamilyCurveOver]
    ring
  rw [hΔ]
  have hX2_m1 : ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 RatFunc.X_ne_zero))
    (pow_ne_zero 6 hX2_m1)

/-- The point $P_\alpha = (4\alpha^2, 4\alpha^2(\alpha^2 + 1))$ on `secondFamilyCurve`
(line 384). -/
@[expose]
noncomputable def secondFamilyGen : secondFamilyCurve.toAffine.Point :=
  .some (4 * (RatFunc.X : RatFunc ℚ) ^ 2)
    (4 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1))
    (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, secondFamilyCurve_eq_over,
        WeierstrassCurve.Affine.equation_iff]
      simp only [secondFamilyCurveOver]
      ring)

/-- $P_\alpha = (4\alpha^2, 4\alpha^2(\alpha^2 + 1))$ has infinite order on `secondFamilyCurve`
over $\mathbb{Q}(\alpha)$ (line 384). -/
theorem secondFamilyGen_infinite_order [DecidableEq (RatFunc ℚ)] :
    ¬ IsOfFinAddOrder secondFamilyGen := by
  intro htor
  have htor2 : IsOfFinAddOrder ((2 : ℕ) • secondFamilyGen) := htor.nsmul
  set x₁ : RatFunc ℚ := 4 * (RatFunc.X : RatFunc ℚ) ^ 2
  set y₁ : RatFunc ℚ := 4 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1)
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX2p1 : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) ≠ 0 := by
    have hm : ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) := by simp [RatFunc.algebraMap_X]
    rw [hm]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hy₁_ne : y₁ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX)) hX2p1
  have hy₁_not_neg : y₁ ≠ secondFamilyCurve.toAffine.negY x₁ y₁ := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    intro h
    exact hy₁_ne (by linear_combination h / 2)
  rw [two_nsmul] at htor2
  dsimp only [secondFamilyGen] at htor2
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₁_not_neg] at htor2
  obtain ⟨A, _, hA, _⟩ := poly_ratFunc_coords_of_torsion secondFamilyPolyCurve _ htor2
  have hx2 : secondFamilyCurve.toAffine.addX x₁ x₁ (secondFamilyCurve.toAffine.slope x₁ x₁ y₁ y₁) =
      algebraMap ℚ[X] (RatFunc ℚ) ((X ^ 4 - 6 * X ^ 2 + 1) ^ 2) /
        algebraMap ℚ[X] (RatFunc ℚ) (4 * (X ^ 2 + 1) ^ 2) := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF, secondFamilyCurve_eq_over]
    simp only [secondFamilyCurveOver, x₁, y₁, map_mul, map_ofNat, map_pow, map_sub, map_add,
      map_one, RatFunc.algebraMap_X]
    field
  rw [hx2] at hA
  have hden_ne : (4 * (X ^ 2 + 1) ^ 2 : ℚ[X]) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hmul : algebraMap ℚ[X] (RatFunc ℚ) (A * (4 * (X ^ 2 + 1) ^ 2)) =
      algebraMap ℚ[X] (RatFunc ℚ) ((X ^ 4 - 6 * X ^ 2 + 1) ^ 2) := by
    rw [map_mul, hA, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hden_ne)]
  have hpoly := IsFractionRing.injective ℚ[X] (RatFunc ℚ) hmul
  have hrem : ∃ Q : ℚ[X], (X ^ 4 - 6 * X ^ 2 + 1) ^ 2 = (X ^ 2 + 1) * Q + 64 := by
    refine ⟨X ^ 6 - 13 * X ^ 4 + 51 * X ^ 2 - 63, by ring⟩
  obtain ⟨Q, hQ⟩ := hrem
  have hdvd : (X ^ 2 + 1 : ℚ[X]) ∣ 64 := by
    refine ⟨4 * A * (X ^ 2 + 1) - Q, ?_⟩
    linear_combination -hQ - hpoly
  have h64_ne : (64 : ℚ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd h64_ne
  have hdeg2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hdeg64 : (64 : ℚ[X]).natDegree = 0 := by compute_degree!
  omega

/-- Both quartic polynomials $3\alpha^4 - 6\alpha^2 - 1$ and $\alpha^4 + 6\alpha^2 - 3$ appearing
in the denominators of Section 4 / Proposition 4 are strictly nonzero for every $\alpha \in
\mathbb{Q}$. -/
theorem secondFamily_denoms_ne_zero (α : ℚ) :
    3 * α ^ 4 - 6 * α ^ 2 - 1 ≠ 0 ∧ α ^ 4 + 6 * α ^ 2 - 3 ≠ 0 := by
  constructor
  · intro h1
    apply rat_not_isSquare_three
    refine ⟨3 * (α ^ 2 - 1) / 2, ?_⟩
    have hsq : (3 * (α ^ 2 - 1) / 2) ^ 2 = 3 + 3 / 4 * (3 * α ^ 4 - 6 * α ^ 2 - 1) := by ring
    rw [← sq, hsq, h1]
    ring
  · intro h2
    apply rat_not_isSquare_three
    refine ⟨(α ^ 2 + 3) / 2, ?_⟩
    have hsq : ((α ^ 2 + 3) / 2) ^ 2 = 3 + 1 / 4 * (α ^ 4 + 6 * α ^ 2 - 3) := by ring
    rw [← sq, hsq, h2]
    ring

/-- Explicit birational transformation between $(\alpha^2 - 1)(\alpha^2 r^4 - 1) = w^2$ and
`secondFamilyCurveOver α` ($y^2 = x^3 + 4\alpha^2(\alpha^2 - 1)^2 x$):
for $r \neq 1$, setting $U = \frac{\alpha^2 - 1}{r - 1} + \alpha^2$,
$V = \frac{(\alpha^2 - 1) w}{(r - 1)^2}$, $x = 2(U^2 + V) - 2\alpha^2$, and
$y = 2(x - 4\alpha^2) U + 4\alpha^2(\alpha^2 + 1)$ gives an affine point on
`secondFamilyCurveOver α` with inverse $r = 1 + \frac{\alpha^2 - 1}{U - \alpha^2}$ where
$U = \frac{y - 4\alpha^2(\alpha^2 + 1)}{2(x - 4\alpha^2)}$. -/
theorem secondFamily_birational_quartic {α r w : ℚ} (hr1 : r ≠ 1)
    (hw : (α ^ 2 - 1) * (α ^ 2 * r ^ 4 - 1) = w ^ 2) :
    let U := (α ^ 2 - 1) / (r - 1) + α ^ 2
    let V := (α ^ 2 - 1) * w / (r - 1) ^ 2
    let x := 2 * (U ^ 2 + V) - 2 * α ^ 2
    let y := 2 * (x - 4 * α ^ 2) * U + 4 * α ^ 2 * (α ^ 2 + 1)
    (secondFamilyCurveOver α).toAffine.Equation x y ∧
      (x ≠ 4 * α ^ 2 → U = (y - 4 * α ^ 2 * (α ^ 2 + 1)) / (2 * (x - 4 * α ^ 2))) ∧
      (α ≠ 1 → α ≠ -1 → r = 1 + (α ^ 2 - 1) / (U - α ^ 2)) := by
  intro U V x y
  have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hV_eq : V ^ 2 =
      U ^ 4 - 6 * α ^ 2 * U ^ 2 + 4 * α ^ 2 * (α ^ 2 + 1) * U -
        α ^ 2 * (α ^ 4 + α ^ 2 + 1) := by
    dsimp only [U, V]
    have h1 : w ^ 2 = (α ^ 2 - 1) * (α ^ 2 * r ^ 4 - 1) := hw.symm
    field_simp [hrm1]
    linear_combination (α ^ 2 - 1) ^ 2 * h1
  have hx_def : x = 2 * (U ^ 2 + V) - 2 * α ^ 2 := rfl
  have hy_def : y = 2 * (x - 4 * α ^ 2) * U + 4 * α ^ 2 * (α ^ 2 + 1) := rfl
  refine ⟨?_, fun hx ↦ ?_, fun hα1 hαn1 ↦ ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [secondFamilyCurveOver]
    rw [hy_def, hx_def]
    linear_combination -8 * (U ^ 2 + V - 3 * α ^ 2) * hV_eq
  · have hx_sub : x - 4 * α ^ 2 ≠ 0 := sub_ne_zero.mpr hx
    rw [hy_def]
    field_simp [hx_sub]; ring
  · have hα2m1 : α ^ 2 - 1 ≠ 0 := by
      have : α ^ 2 - 1 = (α - 1) * (α + 1) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hα1) (fun h ↦ hαn1 (by linarith))
    have hU_sub : U - α ^ 2 = (α ^ 2 - 1) / (r - 1) := by dsimp only [U]; ring
    rw [hU_sub]
    field_simp [hrm1, hα2m1]; ring

/-- On `secondFamilyCurveOver α`, the double $2P_\alpha$ of $P_\alpha = (4\alpha^2,
4\alpha^2(\alpha^2+1))$ maps back via the inverse formula (on $-2P_\alpha$, i.e. using $-y_2$) to
$r = -\frac{\alpha^4 + 6\alpha^2 - 3}{3\alpha^4 - 6\alpha^2 - 1}$ (line 386), and substituting
$\alpha = \frac{ku^2 + 1}{ku^2 - 1}$ yields the $2P$ parameter formula (line 376) derived from
Eq. (14) (`\label{s^2-r^2 = k*kvadrat Weierstrass}`, line 366):
$r = \frac{(ku^2 + 1)^4 - 12 k^2 u^4}{(ku^2 - 1)^4 - 12 k^2 u^4}$. -/
theorem secondFamily_2P_maps_to_r {α k u : ℚ} :
    let c := 4 * α ^ 2 * (α ^ 2 - 1) ^ 2
    let xP := 4 * α ^ 2
    let yP := 4 * α ^ 2 * (α ^ 2 + 1)
    let lam := (3 * xP ^ 2 + c) / (2 * yP)
    let x2 := lam ^ 2 - 2 * xP
    let y2 := -lam * (x2 - xP) - yP
    let U2 := (-y2 - 4 * α ^ 2 * (α ^ 2 + 1)) / (2 * (x2 - 4 * α ^ 2))
    (α ≠ 0 → x2 ≠ 4 * α ^ 2 →
      1 + (α ^ 2 - 1) / (U2 - α ^ 2) =
        -(α ^ 4 + 6 * α ^ 2 - 3) / (3 * α ^ 4 - 6 * α ^ 2 - 1)) ∧
    (k * u ^ 2 - 1 ≠ 0 → α = (k * u ^ 2 + 1) / (k * u ^ 2 - 1) →
      (k * u ^ 2 - 1) ^ 4 - 12 * k ^ 2 * u ^ 4 ≠ 0 →
      -(α ^ 4 + 6 * α ^ 2 - 3) / (3 * α ^ 4 - 6 * α ^ 2 - 1) =
        ((k * u ^ 2 + 1) ^ 4 - 12 * k ^ 2 * u ^ 4) /
          ((k * u ^ 2 - 1) ^ 4 - 12 * k ^ 2 * u ^ 4)) := by
  intro c xP yP lam x2 y2 U2
  obtain ⟨hden3, _⟩ := secondFamily_denoms_ne_zero α
  refine ⟨fun hα0 hx2_ne ↦ ?_, fun hku hα_ku hden_ku ↦ ?_⟩
  · have hx2_sub : x2 - 4 * α ^ 2 ≠ 0 := sub_ne_zero.mpr hx2_ne
    have hα2p1 : α ^ 2 + 1 ≠ 0 := by positivity
    have hU2_eq : U2 = lam / 2 := by
      have hU2_def : U2 = (-(-lam * (x2 - 4 * α ^ 2) - 4 * α ^ 2 * (α ^ 2 + 1)) -
          4 * α ^ 2 * (α ^ 2 + 1)) / (2 * (x2 - 4 * α ^ 2)) := rfl
      rw [hU2_def]
      field_simp [hx2_sub]; ring
    rw [hU2_eq]
    dsimp only [lam, xP, yP, c]
    have hU_sub : (3 * (4 * α ^ 2) ^ 2 + 4 * α ^ 2 * (α ^ 2 - 1) ^ 2) /
        (2 * (4 * α ^ 2 * (α ^ 2 + 1))) / 2 - α ^ 2 =
        -(3 * α ^ 4 - 6 * α ^ 2 - 1) / (4 * (α ^ 2 + 1)) := by
      field_simp [hα0, hα2p1]; ring
    rw [hU_sub]
    generalize hd3 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d3 at hden3 ⊢
    field_simp; subst hd3; ring
  · rw [hα_ku]
    have hden3' : 3 * ((k * u ^ 2 + 1) / (k * u ^ 2 - 1)) ^ 4 -
        6 * ((k * u ^ 2 + 1) / (k * u ^ 2 - 1)) ^ 2 - 1 ≠ 0 :=
      (secondFamily_denoms_ne_zero _).1
    rw [div_eq_div_iff hden3' hden_ku]
    generalize hku_g : k * u ^ 2 - 1 = d_ku at hku ⊢
    field_simp; subst hku_g; ring

/-- Element $a(\alpha)$ of the second parametric family (Proposition 4, line 392). -/
@[expose]
def secondFamilyA (α : ℚ) : ℚ :=
  (α ^ 4 + 6 * α ^ 2 - 3) ^ 2 * (α + 1) * (α - 1) / (3 * α ^ 4 - 6 * α ^ 2 - 1) ^ 2

/-- Element $b(\alpha)$ of the second parametric family (Proposition 4, line 393). -/
@[expose]
def secondFamilyB (α : ℚ) : ℚ :=
  -16 * (5 * α ^ 4 - 2 * α ^ 2 + 1) * (α ^ 4 - 2 * α ^ 2 + 5) * (α ^ 2 + 2 * α - 1) *
    (α ^ 2 - 2 * α - 1) * (α ^ 2 + 1) /
    ((3 * α ^ 4 - 6 * α ^ 2 - 1) ^ 2 * (α ^ 4 + 6 * α ^ 2 - 3) ^ 2)

/-- Element $c(\alpha)$ of the second parametric family (Proposition 4, line 394). -/
@[expose]
def secondFamilyC (α : ℚ) : ℚ :=
  (((α ^ 2 + 1) ^ 4 + 16 * α ^ 2 * (α ^ 2 - 1) ^ 2) *
    ((α - 1) ^ 4 + 4 * α ^ 2) * ((α + 1) ^ 4 + 4 * α ^ 2) * (α ^ 2 + 1)) /
    ((3 * α ^ 4 - 6 * α ^ 2 - 1) ^ 2 * (α ^ 4 + 6 * α ^ 2 - 3) ^ 2)

/-- **Proposition 4 (lines 389--396)**: for every $\alpha \in \mathbb{Q} \setminus \{1, -1\}$,
setting $r = -\frac{\alpha^4 + 6\alpha^2 - 3}{3\alpha^4 - 6\alpha^2 - 1}$ and $s = r \alpha$ in
Proposition 1 yields `(secondFamilyA α, secondFamilyB α,
secondFamilyC α)`, which is an ordered regular rational quartic Diophantine triple. -/
theorem prop_second_family {α : ℚ} (hα1 : α ≠ 1) (hαn1 : α ≠ -1) :
    let r := -(α ^ 4 + 6 * α ^ 2 - 3) / (3 * α ^ 4 - 6 * α ^ 2 - 1)
    let s := r * α
    regTripleA r s = secondFamilyA α ∧
      (r ^ 4 - 1) / regTripleA r s = secondFamilyB α ∧
      (s ^ 4 - 1) / regTripleA r s = secondFamilyC α ∧
      IsRegularQuarticTripleOrdered (secondFamilyA α) (secondFamilyB α) (secondFamilyC α) := by
  intro r s
  obtain ⟨hden1, hden2⟩ := secondFamily_denoms_ne_zero α
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hαp1 : α + 1 ≠ 0 := fun h ↦ hαn1 (by linarith)
  have hr_ne0 : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hden2) hden1
  have hr1 : r ≠ 1 := by
    intro h
    have hc : -(α ^ 4 + 6 * α ^ 2 - 3) = 3 * α ^ 4 - 6 * α ^ 2 - 1 :=
      (div_eq_one_iff_eq hden1).mp h
    have h0 : 4 * (α ^ 2 + 1) * (α - 1) * (α + 1) = 0 := by
      linear_combination -hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hαm1) hαp1 h0
  have hrn1 : r ≠ -1 := by
    intro h
    have hc : -(α ^ 4 + 6 * α ^ 2 - 3) = -(3 * α ^ 4 - 6 * α ^ 2 - 1) := by
      linear_combination (div_eq_iff hden1).mp h
    have h0 : 2 * α ^ 4 - 12 * α ^ 2 + 2 = 0 := by linear_combination hc
    have hfac : (α ^ 2 - 2 * α - 1) * (α ^ 2 + 2 * α - 1) = 0 := by linear_combination h0 / 2
    have hsq2 : ∃ q : ℚ, q ^ 2 = 2 := by
      rcases mul_eq_zero.mp hfac with hf1 | hf2
      · exact ⟨α - 1, by linear_combination hf1⟩
      · exact ⟨α + 1, by linear_combination hf2⟩
    obtain ⟨q, hq⟩ := hsq2
    have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hnd : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      have hdiv : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = 2 := by
        rw [← div_pow, Rat.num_div_den, hq]
      exact (div_eq_iff (pow_ne_zero 2 hd_ne)).mp hdiv
    have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnd
    have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hd_num : (2 : ℤ) ∣ q.num := hp2.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hz⟩
    have ⟨m, hm⟩ := hd_num
    have hd_den2 : (2 : ℤ) ∣ (q.den : ℤ) ^ 2 :=
      ⟨m ^ 2, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
        (by rw [hm] at hz; linear_combination -hz)⟩
    have hd_den : (2 : ℤ) ∣ (q.den : ℤ) := hp2.dvd_of_dvd_pow hd_den2
    have hg : 2 ∣ q.num.natAbs.gcd q.den :=
      Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd_num)) (Int.ofNat_dvd.mp hd_den)
    rw [q.reduced] at hg
    omega
  have hs1 : s ≠ 1 := by
    intro h
    dsimp only [s, r] at h
    have hc : -(α ^ 4 + 6 * α ^ 2 - 3) * α = 3 * α ^ 4 - 6 * α ^ 2 - 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hden1] at h
      exact h
    have hfac : (α - 1) * ((α + 1) ^ 4 + 4 * α ^ 2) = 0 := by linear_combination -hc
    have hpos : 0 < (α + 1) ^ 4 + 4 * α ^ 2 :=
      add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact mul_ne_zero hαm1 hpos.ne' hfac
  have hsn1 : s ≠ -1 := by
    intro h
    dsimp only [s, r] at h
    have hc : -(α ^ 4 + 6 * α ^ 2 - 3) * α = -(3 * α ^ 4 - 6 * α ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff hden1] at h
      linear_combination h
    have hfac : (α + 1) * ((α - 1) ^ 4 + 4 * α ^ 2) = 0 := by linear_combination -hc
    have hpos : 0 < (α - 1) ^ 4 + 4 * α ^ 2 :=
      add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    exact mul_ne_zero hαp1 hpos.ne' hfac
  have hsr : s ≠ r := fun h ↦ hα1 (mul_left_cancel₀ hr_ne0 (by dsimp [s] at h; linarith))
  have hs_negr : s ≠ -r := fun h ↦ hαn1 (mul_left_cancel₀ hr_ne0 (by dsimp [s] at h; linarith))
  set t := (α ^ 4 - 4 * α ^ 3 - 6 * α ^ 2 - 4 * α + 1) *
    (α ^ 4 + 4 * α ^ 3 - 6 * α ^ 2 + 4 * α + 1) /
    ((α ^ 4 + 6 * α ^ 2 - 3) * (3 * α ^ 4 - 6 * α ^ 2 - 1))
  have ht_eq : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 := by
    have ha_eq : s ^ 2 - r ^ 2 = secondFamilyA α := by
      dsimp only [s, r, secondFamilyA]
      generalize hd1 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d1 at hden1 ⊢
      field_simp; subst hd1; ring
    have ha_ne : s ^ 2 - r ^ 2 ≠ 0 := by
      rw [ha_eq]
      dsimp only [secondFamilyA]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hden2) hαp1) hαm1)
        (pow_ne_zero 2 hden1)
    rw [div_eq_iff ha_ne, ha_eq]
    dsimp only [s, r, t, secondFamilyA]
    generalize hd1 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d1 at hden1 ⊢
    generalize hd2 : α ^ 4 + 6 * α ^ 2 - 3 = d2 at hden2 ⊢
    field_simp; subst hd1 hd2; ring
  obtain ⟨hb_div, hc_div, hreg⟩ := prop_abc_definition hr1 hrn1 hs1 hsn1 hsr hs_negr ht_eq
  have ha_match : regTripleA r s = secondFamilyA α := by
    rw [regTripleA_def]
    dsimp only [secondFamilyA, s, r]
    generalize hd1 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d1 at hden1 ⊢
    field_simp; subst hd1; ring
  have hb_match : (r ^ 4 - 1) / regTripleA r s = secondFamilyB α := by
    rw [ha_match]
    dsimp only [secondFamilyA, secondFamilyB, r]
    generalize hd1 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d1 at hden1 ⊢
    generalize hd2 : α ^ 4 + 6 * α ^ 2 - 3 = d2 at hden2 ⊢
    field_simp; subst hd1 hd2; ring
  have hc_match : (s ^ 4 - 1) / regTripleA r s = secondFamilyC α := by
    rw [ha_match]
    dsimp only [secondFamilyA, secondFamilyC, s, r]
    generalize hd1 : 3 * α ^ 4 - 6 * α ^ 2 - 1 = d1 at hden1 ⊢
    generalize hd2 : α ^ 4 + 6 * α ^ 2 - 3 = d2 at hden2 ⊢
    field_simp; subst hd1 hd2; ring
  refine ⟨ha_match, hb_match, hc_match, ?_⟩
  rw [← ha_match, ← hb_match, ← hc_match, ← hb_div, ← hc_div]
  exact hreg

end Papers.arxiv_2604_17018

end


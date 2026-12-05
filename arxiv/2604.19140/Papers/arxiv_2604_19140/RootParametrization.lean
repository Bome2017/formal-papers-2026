module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, Matija Kazalicki, Domagoj
   Vlah, "Quartic Rational Diophantine Quadruples and the Euler Surface", arXiv:2604.19140v1,
   https://arxiv.org/abs/2604.19140v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19140.EulerSurface

/-!
# Quartic Root Parametrization, Search Reduction, and Computational Quadruples

Algebraic fourth-root parametrization and converse reconstruction for quartic rational Diophantine
quadruples, naive multiplicative height and search-curve reductions from Section 2, explicit
verification of the two computational almost quadruples (with five fourth-power shifted products and
sixth shifted product proved not to be a rational fourth power), and the two genuine quartic
Diophantine quadruples realized as images of Euler-surface points `[158 : 59 : 134 : 133]` and
`[134 : 133 : 158 : 59]`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Quartic root parametrization and search reduction**:
  - `DiophantineTuple.quarticParam_identities_of_pow`,
    `DiophantineTuple.quarticParam_pow_of_compatibility`,
    `DiophantineTuple.isPowerDiophantineTuple_of_quarticParam`.
  - `DiophantineTuple.ratHeight`, `DiophantineTuple.ratHeight_div_of_coprime`,
    `DiophantineTuple.quarticSearch_pair_identities`,
    `DiophantineTuple.quarticSearch_curve_iff`,
    `DiophantineTuple.quarticGenusOneCurve_iff`.
- **Computational almost quadruples and quartic Diophantine quadruples**:
  - `DiophantineTuple.almostQuadrupleOne`, `DiophantineTuple.almostQuadrupleOne_five_pow`,
    `DiophantineTuple.almostQuadrupleOne_not_exists_bd_pow`,
    `DiophantineTuple.not_isPowerDiophantineTuple_almostQuadrupleOne`.
  - `DiophantineTuple.almostQuadrupleTwo`, `DiophantineTuple.almostQuadrupleTwo_five_pow`,
    `DiophantineTuple.almostQuadrupleTwo_not_exists_bd_pow`,
    `DiophantineTuple.not_isPowerDiophantineTuple_almostQuadrupleTwo`.
  - `DiophantineTuple.searchQuadrupleOne`, `DiophantineTuple.searchQuadrupleOne_pow_and_rel`,
    `DiophantineTuple.isPowerDiophantineTuple_searchQuadrupleOne`.
  - `DiophantineTuple.searchQuadrupleTwo`, `DiophantineTuple.searchQuadrupleTwo_pow_and_rel`,
    `DiophantineTuple.isPowerDiophantineTuple_searchQuadrupleTwo`.
- **Euler-surface realization of the computational search quadruples**:
  - `DiophantineTuple.searchQuadrupleOne_eq_eulerMapQuadruple`,
    `DiophantineTuple.searchQuadrupleTwo_eq_eulerMapQuadruple`.

## Source correspondence

- Andrašek, Kazalicki, and Vlah, *Quartic Rational Diophantine Quadruples and the Euler Surface*
  (`arXiv:2604.19140v1`, `main.tex`):
  - Section 2, quartic root parametrization and search reduction (`\label{eq:rstuvw-def}`,
    `\label{eq:abcd-from-rstuvw}`, `\label{eq:compatibility-second}`,
    `\label{eq:compatibility-third}`, `\label{eq:genus-one-curve}`, lines 184–273):
    `quarticParam_identities_of_pow`, `quarticParam_pow_of_compatibility`,
    `isPowerDiophantineTuple_of_quarticParam`, `ratHeight`, `ratHeight_div_of_coprime`,
    `quarticSearch_pair_identities`, `quarticSearch_curve_iff`, `quarticGenusOneCurve_iff`.
  - Section 2, computational almost quadruples and quartic quadruples (`main.tex`, lines 251–292,
    together with Proposition 1.3 realization via `\label{eq:euler-map}`):
    `almostQuadrupleOne`, `almostQuadrupleOne_five_pow`, `almostQuadrupleOne_not_exists_bd_pow`,
    `not_isPowerDiophantineTuple_almostQuadrupleOne`, `almostQuadrupleTwo`,
    `almostQuadrupleTwo_five_pow`, `almostQuadrupleTwo_not_exists_bd_pow`,
    `not_isPowerDiophantineTuple_almostQuadrupleTwo`, `searchQuadrupleOne`,
    `searchQuadrupleOne_pow_and_rel`, `isPowerDiophantineTuple_searchQuadrupleOne`,
    `searchQuadrupleTwo`, `searchQuadrupleTwo_pow_and_rel`,
    `isPowerDiophantineTuple_searchQuadrupleTwo`,
    `searchQuadrupleOne_eq_eulerMapQuadruple`, `searchQuadrupleTwo_eq_eulerMapQuadruple`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2604_19140.DiophantineTuple

/-! ### Part 1: Quartic root parametrization and search reduction -/

section QuarticParametrization

/-- Forward quartic root parametrization: if `a, b, c, d : ℚ` with `a ≠ 0`, `b ≠ 0`, `d ≠ 0` have
shifted pairwise products equal to the fourth powers of `r, s, t, u, v, w`, then `v^4 - 1 ≠ 0`,
`a^2, b, c, d` are expressed rationally in `r, s, u, v` and `a`, the two compatibility relations
`(r^4 - 1)(w^4 - 1) = (t^4 - 1)(u^4 - 1)` and `(r^4 - 1)(w^4 - 1) = (s^4 - 1)(v^4 - 1)` hold, and
`(r^4 - 1)(u^4 - 1)(v^4 - 1) = (a b d)^2`. -/
theorem quarticParam_identities_of_pow {a b c d r s t u v w : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hr : a * b + 1 = r ^ 4) (hs : a * c + 1 = s ^ 4) (ht : b * c + 1 = t ^ 4)
    (hu : a * d + 1 = u ^ 4) (hv : b * d + 1 = v ^ 4) (hw : c * d + 1 = w ^ 4) :
    v ^ 4 - 1 ≠ 0 ∧
      a ^ 2 = (r ^ 4 - 1) * (u ^ 4 - 1) / (v ^ 4 - 1) ∧
      b = (r ^ 4 - 1) / a ∧
      c = (s ^ 4 - 1) / a ∧
      d = (u ^ 4 - 1) / a ∧
      (r ^ 4 - 1) * (w ^ 4 - 1) = (t ^ 4 - 1) * (u ^ 4 - 1) ∧
      (r ^ 4 - 1) * (w ^ 4 - 1) = (s ^ 4 - 1) * (v ^ 4 - 1) ∧
      (r ^ 4 - 1) * (u ^ 4 - 1) * (v ^ 4 - 1) = (a * b * d) ^ 2 := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hr' : r ^ 4 - 1 = a * b := by linear_combination -hr
  have hs' : s ^ 4 - 1 = a * c := by linear_combination -hs
  have ht' : t ^ 4 - 1 = b * c := by linear_combination -ht
  have hu' : u ^ 4 - 1 = a * d := by linear_combination -hu
  have hv' : v ^ 4 - 1 = b * d := by linear_combination -hv
  have hw' : w ^ 4 - 1 = c * d := by linear_combination -hw
  have hv_ne : v ^ 4 - 1 ≠ 0 := hv' ▸ hbd
  refine ⟨hv_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hv_ne, hr', hu', hv']
    ring
  · rw [eq_div_iff ha, hr']
    ring
  · rw [eq_div_iff ha, hs']
    ring
  · rw [eq_div_iff ha, hu']
    ring
  · rw [hr', hw', ht', hu']
    ring
  · rw [hr', hw', hs', hv']
    ring
  · rw [hr', hu', hv']
    ring

/-- Converse quartic root reconstruction: if `a, r, s, t, u, v, w : ℚ` satisfy `a ≠ 0`,
`v^4 - 1 ≠ 0`, `a^2 = (r^4 - 1)(u^4 - 1) / (v^4 - 1)`, and both compatibility equations, then
`b = (r^4 - 1)/a`, `c = (s^4 - 1)/a`, and `d = (u^4 - 1)/a` satisfy `b ≠ 0`, `d ≠ 0`, and all six
shifted product equations `a b + 1 = r^4`, `a c + 1 = s^4`, `b c + 1 = t^4`, `a d + 1 = u^4`,
`b d + 1 = v^4`, `c d + 1 = w^4`. -/
theorem quarticParam_pow_of_compatibility {a r s t u v w : ℚ}
    (ha : a ≠ 0) (hv : v ^ 4 - 1 ≠ 0)
    (ha2 : a ^ 2 = (r ^ 4 - 1) * (u ^ 4 - 1) / (v ^ 4 - 1))
    (hcomp2 : (r ^ 4 - 1) * (w ^ 4 - 1) = (t ^ 4 - 1) * (u ^ 4 - 1))
    (hcomp3 : (r ^ 4 - 1) * (w ^ 4 - 1) = (s ^ 4 - 1) * (v ^ 4 - 1)) :
    let b := (r ^ 4 - 1) / a
    let c := (s ^ 4 - 1) / a
    let d := (u ^ 4 - 1) / a
    b ≠ 0 ∧ d ≠ 0 ∧
      a * b + 1 = r ^ 4 ∧ a * c + 1 = s ^ 4 ∧ b * c + 1 = t ^ 4 ∧
      a * d + 1 = u ^ 4 ∧ b * d + 1 = v ^ 4 ∧ c * d + 1 = w ^ 4 := by
  dsimp only
  have ha_sq : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hprod : (r ^ 4 - 1) * (u ^ 4 - 1) = a ^ 2 * (v ^ 4 - 1) :=
    ((eq_div_iff hv).mp ha2).symm
  have hru_ne : (r ^ 4 - 1) * (u ^ 4 - 1) ≠ 0 := hprod ▸ mul_ne_zero ha_sq hv
  have hb_ne : (r ^ 4 - 1) / a ≠ 0 := div_ne_zero (left_ne_zero_of_mul hru_ne) ha
  have hd_ne : (u ^ 4 - 1) / a ≠ 0 := div_ne_zero (right_ne_zero_of_mul hru_ne) ha
  have hrs : (r ^ 4 - 1) * (s ^ 4 - 1) = a ^ 2 * (t ^ 4 - 1) := by
    apply mul_right_cancel₀ hv
    calc
      (r ^ 4 - 1) * (s ^ 4 - 1) * (v ^ 4 - 1)
        = (r ^ 4 - 1) * ((s ^ 4 - 1) * (v ^ 4 - 1)) := by ring
      _ = (r ^ 4 - 1) * ((r ^ 4 - 1) * (w ^ 4 - 1)) := by rw [← hcomp3]
      _ = (r ^ 4 - 1) * ((t ^ 4 - 1) * (u ^ 4 - 1)) := by rw [hcomp2]
      _ = (t ^ 4 - 1) * ((r ^ 4 - 1) * (u ^ 4 - 1)) := by ring
      _ = a ^ 2 * (t ^ 4 - 1) * (v ^ 4 - 1) := by rw [hprod]; ring
  have hsu : (s ^ 4 - 1) * (u ^ 4 - 1) = a ^ 2 * (w ^ 4 - 1) := by
    apply mul_right_cancel₀ hv
    calc
      (s ^ 4 - 1) * (u ^ 4 - 1) * (v ^ 4 - 1)
        = ((s ^ 4 - 1) * (v ^ 4 - 1)) * (u ^ 4 - 1) := by ring
      _ = ((r ^ 4 - 1) * (w ^ 4 - 1)) * (u ^ 4 - 1) := by rw [← hcomp3]
      _ = (w ^ 4 - 1) * ((r ^ 4 - 1) * (u ^ 4 - 1)) := by ring
      _ = a ^ 2 * (w ^ 4 - 1) * (v ^ 4 - 1) := by rw [hprod]; ring
  refine ⟨hb_ne, hd_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  · rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  · have hbc : (r ^ 4 - 1) / a * ((s ^ 4 - 1) / a) = t ^ 4 - 1 := by
      rw [div_mul_div_comm, show a * a = a ^ 2 by ring, div_eq_iff ha_sq]
      linear_combination hrs
    rw [hbc, sub_add_cancel]
  · rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  · have hbd : (r ^ 4 - 1) / a * ((u ^ 4 - 1) / a) = v ^ 4 - 1 := by
      rw [div_mul_div_comm, show a * a = a ^ 2 by ring, div_eq_iff ha_sq]
      linear_combination hprod
    rw [hbd, sub_add_cancel]
  · have hcd : (s ^ 4 - 1) / a * ((u ^ 4 - 1) / a) = w ^ 4 - 1 := by
      rw [div_mul_div_comm, show a * a = a ^ 2 by ring, div_eq_iff ha_sq]
      linear_combination hsu
    rw [hcd, sub_add_cancel]

/-- When `s^4 - 1 ≠ 0` and the four reconstructed elements `a`, `(r^4 - 1)/a`, `(s^4 - 1)/a`, and
`(u^4 - 1)/a` are pairwise distinct, the converse quartic root parametrization produces a quartic
rational Diophantine quadruple (`IsPowerDiophantineTuple 4 4`). -/
theorem isPowerDiophantineTuple_of_quarticParam {a r s t u v w : ℚ}
    (ha : a ≠ 0) (hs : s ^ 4 - 1 ≠ 0) (hv : v ^ 4 - 1 ≠ 0)
    (ha2 : a ^ 2 = (r ^ 4 - 1) * (u ^ 4 - 1) / (v ^ 4 - 1))
    (hcomp2 : (r ^ 4 - 1) * (w ^ 4 - 1) = (t ^ 4 - 1) * (u ^ 4 - 1))
    (hcomp3 : (r ^ 4 - 1) * (w ^ 4 - 1) = (s ^ 4 - 1) * (v ^ 4 - 1))
    (hab : a ≠ (r ^ 4 - 1) / a) (hac : a ≠ (s ^ 4 - 1) / a) (had : a ≠ (u ^ 4 - 1) / a)
    (hbc : (r ^ 4 - 1) / a ≠ (s ^ 4 - 1) / a)
    (hbd : (r ^ 4 - 1) / a ≠ (u ^ 4 - 1) / a)
    (hcd : (s ^ 4 - 1) / a ≠ (u ^ 4 - 1) / a) :
    IsPowerDiophantineTuple 4 4
      ({a, (r ^ 4 - 1) / a, (s ^ 4 - 1) / a, (u ^ 4 - 1) / a} : Finset ℚ) := by
  obtain ⟨hb_ne, hd_ne, hr, hs_eq, ht, hu, hv_eq, hw⟩ :=
    quarticParam_pow_of_compatibility ha hv ha2 hcomp2 hcomp3
  exact isPowerDiophantineTuple_four_of_pow ha hb_ne (div_ne_zero hs ha) hd_ne
    hab hac had hbc hbd hcd hr hs_eq ht hu hv_eq hw

/-- Naive multiplicative height `h(x) = max(|p|, q)` of a rational number `x = p / q` written in
reduced form `p = x.num`, `q = x.den`. -/
def ratHeight (x : ℚ) : ℕ :=
  max x.num.natAbs x.den

/-- Definitional unfolding of `DiophantineTuple.ratHeight`. -/
theorem ratHeight_def (x : ℚ) :
    ratHeight x = max x.num.natAbs x.den := by
  rfl

@[simp, grind =]
theorem ratHeight_one : ratHeight 1 = 1 := by
  rfl

@[simp, grind =]
theorem ratHeight_zero : ratHeight 0 = 1 := by
  rfl

@[simp, grind =]
theorem ratHeight_neg (x : ℚ) : ratHeight (-x) = ratHeight x := by
  simp [ratHeight_def]

/-- Every rational number has positive naive height `ratHeight x ≥ 1`. -/
theorem ratHeight_pos (x : ℚ) : 0 < ratHeight x :=
  lt_of_lt_of_le x.den_pos (le_max_right _ _)

/-- For a reduced fraction `p / q` (`q > 0` and `gcd(|p|, q) = 1`), `ratHeight (p / q)` equals
`max |p| q`. -/
theorem ratHeight_div_of_coprime {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    ratHeight ((p : ℚ) / q) = max p.natAbs q := by
  let r : ℚ := ⟨p, q, hq.ne', hcop⟩
  have hr : (p : ℚ) / q = r := r.num_div_den
  rw [hr, ratHeight_def]

/-- Search-pair construction identity: for `a = p / q` with `p ≠ 0`, `q ≠ 0`, and `v ≠ 0`, setting
`b = q (u^4 - v^4) / (p v^4)` gives `b = ((u / v)^4 - 1) / a` and `a * b + 1 = (u / v)^4`. -/
theorem quarticSearch_pair_identities {p q u v : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0) :
    let a := p / q
    let b := q * (u ^ 4 - v ^ 4) / (p * v ^ 4)
    b = ((u / v) ^ 4 - 1) / a ∧ a * b + 1 = (u / v) ^ 4 := by
  dsimp only
  have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
  have hpv4 : p * v ^ 4 ≠ 0 := mul_ne_zero hp hv4
  have ha : p / q ≠ 0 := div_ne_zero hp hq
  constructor
  · rw [eq_div_iff ha, div_pow, div_sub_one hv4]
    field_simp
  · rw [div_pow, eq_div_iff hv4]
    have hmul : p / q * (q * (u ^ 4 - v ^ 4) / (p * v ^ 4)) = (u ^ 4 - v ^ 4) / v ^ 4 := by
      field_simp
    rw [hmul, div_add_one hv4, div_mul_cancel₀ _ hv4]
    ring

/-- Search-curve reduction: for `a ≠ 0` and `x = (u^4 - 1) / a`, one has `a * x + 1 = u^4`, and the
plane curve equation `(a v)^2 = a b u^4 + a (a - b)` is equivalent to `b * x + 1 = v^2`. -/
theorem quarticSearch_curve_iff {a b u v : ℚ} (ha : a ≠ 0) :
    let x := (u ^ 4 - 1) / a
    a * x + 1 = u ^ 4 ∧
      ((a * v) ^ 2 = a * b * u ^ 4 + a * (a - b) ↔ b * x + 1 = v ^ 2) := by
  dsimp only
  refine ⟨by rw [mul_div_cancel₀ _ ha, sub_add_cancel], ?_⟩
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hbx : a ^ 2 * (b * ((u ^ 4 - 1) / a) + 1) = a * b * u ^ 4 + a * (a - b) := by
    have h1 : a * ((u ^ 4 - 1) / a) = u ^ 4 - 1 := mul_div_cancel₀ _ ha
    linear_combination a * b * h1
  constructor
  · intro hcurve
    apply mul_left_cancel₀ ha2
    rw [hbx, ← hcurve]
    ring
  · intro hsq
    rw [← hbx, hsq]
    ring

/-- Genus-one curve reformulation of the quartic square condition: when `v^4 - 1 ≠ 0`, setting
`y = a (v^4 - 1)` identifies `y^2 = (r^4 - 1)(u^4 - 1)(v^4 - 1)` with
`a^2 = (r^4 - 1)(u^4 - 1) / (v^4 - 1)`. -/
theorem quarticGenusOneCurve_iff {a r u v : ℚ} (hv : v ^ 4 - 1 ≠ 0) :
    (a * (v ^ 4 - 1)) ^ 2 = (r ^ 4 - 1) * (u ^ 4 - 1) * (v ^ 4 - 1) ↔
      a ^ 2 = (r ^ 4 - 1) * (u ^ 4 - 1) / (v ^ 4 - 1) := by
  rw [eq_div_iff hv]
  constructor
  · intro h
    apply mul_right_cancel₀ hv
    linear_combination h
  · intro h
    linear_combination (v ^ 4 - 1) * h

end QuarticParametrization

/-! ### Part 2: Computational almost quadruples and quartic Diophantine quadruples -/

section ComputationalExamples

private lemma not_exists_rat_pow_four_of_between {p q k : ℕ} (hq : q ≠ 0)
    (hcop : Nat.Coprime p q) (hlo : k ^ 4 < p) (hhi : p < (k + 1) ^ 4) :
    ¬ ∃ v : ℚ, (p : ℚ) / (q : ℚ) = v ^ 4 := by
  rintro ⟨v, hv⟩
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hv_den_ne : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  have hv_div : ((v.num : ℚ) / v.den) ^ 4 = (p : ℚ) / q := by
    rw [v.num_div_den]
    exact hv.symm
  rw [div_pow, div_eq_div_iff (pow_ne_zero 4 hv_den_ne) hq_ne] at hv_div
  have hz : v.num ^ 4 * (q : ℤ) = (p : ℤ) * (v.den : ℤ) ^ 4 := by exact_mod_cast hv_div
  have hnat : v.num.natAbs ^ 4 * q = p * v.den ^ 4 := by
    have habs : (v.num.natAbs : ℤ) ^ 4 * (q : ℤ) = (p : ℤ) * (v.den : ℤ) ^ 4 := by
      have hpow : (v.num.natAbs : ℤ) ^ 4 = v.num ^ 4 := by
        calc
          (v.num.natAbs : ℤ) ^ 4 = ((v.num.natAbs : ℤ) ^ 2) ^ 2 := by ring
          _ = (v.num ^ 2) ^ 2 := by rw [Int.natAbs_pow_two]
          _ = v.num ^ 4 := by ring
      rwa [hpow]
    exact_mod_cast habs
  have hv_cop : Nat.Coprime (v.num.natAbs ^ 4) (v.den ^ 4) := v.reduced.pow 4 4
  have hdvd1 : v.num.natAbs ^ 4 ∣ p :=
    hv_cop.dvd_of_dvd_mul_right ⟨q, hnat.symm⟩
  have hdvd2 : p ∣ v.num.natAbs ^ 4 :=
    hcop.dvd_of_dvd_mul_right ⟨v.den ^ 4, hnat⟩
  have hp_eq : v.num.natAbs ^ 4 = p := Nat.dvd_antisymm hdvd1 hdvd2
  rcases le_or_gt v.num.natAbs k with hle | hgt
  · have hle4 : v.num.natAbs ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  · have hge4 : (k + 1) ^ 4 ≤ v.num.natAbs ^ 4 := Nat.pow_le_pow_left hgt 4
    omega

/-- First computational almost quadruple `{64/9, -2295/16384, 145/36, -317135/2359296}`, in which
five of the six pairwise shifted products are rational fourth powers. -/
def almostQuadrupleOne : Finset ℚ :=
  {64 / 9, -2295 / 16384, 145 / 36, -317135 / 2359296}

/-- Definitional unfolding of `DiophantineTuple.almostQuadrupleOne`. -/
theorem almostQuadrupleOne_def :
    almostQuadrupleOne = {64 / 9, -2295 / 16384, 145 / 36, -317135 / 2359296} := by
  rfl

/-- Five fourth-power identities and the second quartic compatibility relation for the first almost
quadruple `(64/9, -2295/16384, 145/36, -317135/2359296)` with roots
`(r, s, t, u, w) = (1/4, 7/3, 13/16, 11/24, 79/96)`. -/
theorem almostQuadrupleOne_five_pow :
    (64 / 9 : ℚ) * (-2295 / 16384) + 1 = (1 / 4) ^ 4 ∧
      (64 / 9 : ℚ) * (145 / 36) + 1 = (7 / 3) ^ 4 ∧
      (-2295 / 16384 : ℚ) * (145 / 36) + 1 = (13 / 16) ^ 4 ∧
      (64 / 9 : ℚ) * (-317135 / 2359296) + 1 = (11 / 24) ^ 4 ∧
      (145 / 36 : ℚ) * (-317135 / 2359296) + 1 = (79 / 96) ^ 4 ∧
      ((1 / 4 : ℚ) ^ 4 - 1) * ((79 / 96) ^ 4 - 1) =
        ((13 / 16) ^ 4 - 1) * ((11 / 24) ^ 4 - 1) := by
  norm_num

/-- In the first almost quadruple, the sixth shifted product
`(-2295 / 16384) * (-317135 / 2359296) + 1 = 4375836721 / 4294967296` is not a fourth power in
`ℚ`. -/
theorem almostQuadrupleOne_not_exists_bd_pow :
    ¬ ∃ v : ℚ, (-2295 / 16384 : ℚ) * (-317135 / 2359296) + 1 = v ^ 4 := by
  have hval :
      (-2295 / 16384 : ℚ) * (-317135 / 2359296) + 1 =
        (4375836721 : ℚ) / (4294967296 : ℚ) := by
    norm_num
  rw [hval]
  exact not_exists_rat_pow_four_of_between (k := 257) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `almostQuadrupleOne` has four nonzero elements, yet fails to be a quartic rational Diophantine
quadruple because `b * d + 1` is not a rational fourth power. -/
theorem not_isPowerDiophantineTuple_almostQuadrupleOne :
    almostQuadrupleOne.card = 4 ∧
      (∀ x ∈ almostQuadrupleOne, x ≠ 0) ∧
      ¬ IsPowerDiophantineTuple 4 4 almostQuadrupleOne := by
  rw [almostQuadrupleOne_def]
  refine ⟨card_quadruple_of_pairwise_ne (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro h
    exact almostQuadrupleOne_not_exists_bd_pow
      (h.exists_pow_of_ne (by simp) (by simp) (by norm_num))

/-- Second computational almost quadruple `{384, -85/32768, 435/2, -317135/127401984}`, sharing
`(r, t, u, w) = (1/4, 13/16, 11/24, 79/96)` with `almostQuadrupleOne` and having `s = 17`. -/
def almostQuadrupleTwo : Finset ℚ :=
  {384, -85 / 32768, 435 / 2, -317135 / 127401984}

/-- Definitional unfolding of `DiophantineTuple.almostQuadrupleTwo`. -/
theorem almostQuadrupleTwo_def :
    almostQuadrupleTwo = {384, -85 / 32768, 435 / 2, -317135 / 127401984} := by
  rfl

/-- Five fourth-power identities for the second almost quadruple
`(384, -85/32768, 435/2, -317135/127401984)` with roots
`(r, s, t, u, w) = (1/4, 17, 13/16, 11/24, 79/96)`. -/
theorem almostQuadrupleTwo_five_pow :
    (384 : ℚ) * (-85 / 32768) + 1 = (1 / 4) ^ 4 ∧
      (384 : ℚ) * (435 / 2) + 1 = (17 : ℚ) ^ 4 ∧
      (-85 / 32768 : ℚ) * (435 / 2) + 1 = (13 / 16) ^ 4 ∧
      (384 : ℚ) * (-317135 / 127401984) + 1 = (11 / 24) ^ 4 ∧
      (435 / 2 : ℚ) * (-317135 / 127401984) + 1 = (79 / 96) ^ 4 := by
  norm_num

/-- In the second almost quadruple, the sixth shifted product
`(-85 / 32768) * (-317135 / 127401984) + 1 = 4174735168187 / 4174708211712` is not a fourth power
in `ℚ`. -/
theorem almostQuadrupleTwo_not_exists_bd_pow :
    ¬ ∃ v : ℚ, (-85 / 32768 : ℚ) * (-317135 / 127401984) + 1 = v ^ 4 := by
  have hval :
      (-85 / 32768 : ℚ) * (-317135 / 127401984) + 1 =
        (4174735168187 : ℚ) / (4174708211712 : ℚ) := by
    norm_num
  rw [hval]
  exact not_exists_rat_pow_four_of_between (k := 1429) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `almostQuadrupleTwo` has four nonzero elements, yet fails to be a quartic rational Diophantine
quadruple because `b * d + 1` is not a rational fourth power. -/
theorem not_isPowerDiophantineTuple_almostQuadrupleTwo :
    almostQuadrupleTwo.card = 4 ∧
      (∀ x ∈ almostQuadrupleTwo, x ≠ 0) ∧
      ¬ IsPowerDiophantineTuple 4 4 almostQuadrupleTwo := by
  rw [almostQuadrupleTwo_def]
  refine ⟨card_quadruple_of_pairwise_ne (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro h
    exact almostQuadrupleTwo_not_exists_bd_pow
      (h.exists_pow_of_ne (by simp) (by simp) (by norm_num))

/-- First genuine quartic rational Diophantine quadruple found via genus-one curve search:
`{310300575/317623684, -17689/17956, -75195840/79405921, 17956/17689}`. -/
def searchQuadrupleOne : Finset ℚ :=
  {310300575 / 317623684, -17689 / 17956, -75195840 / 79405921, 17956 / 17689}

/-- Definitional unfolding of `DiophantineTuple.searchQuadrupleOne`. -/
theorem searchQuadrupleOne_def :
    searchQuadrupleOne =
      {310300575 / 317623684, -17689 / 17956, -75195840 / 79405921, 17956 / 17689} := by
  rfl

/-- Six fourth-power equations and the structural relation `r * u = t * w` (`v = 0`) for
`searchQuadrupleOne` with `(r, s, t, u, v, w) = (59/134, 4661/8911, 79/67, 158/133, 0, 59/133)`. -/
theorem searchQuadrupleOne_pow_and_rel :
    (310300575 / 317623684 : ℚ) * (-17689 / 17956) + 1 = (59 / 134) ^ 4 ∧
      (310300575 / 317623684 : ℚ) * (-75195840 / 79405921) + 1 = (4661 / 8911) ^ 4 ∧
      (-17689 / 17956 : ℚ) * (-75195840 / 79405921) + 1 = (79 / 67) ^ 4 ∧
      (310300575 / 317623684 : ℚ) * (17956 / 17689) + 1 = (158 / 133) ^ 4 ∧
      (-17689 / 17956 : ℚ) * (17956 / 17689) + 1 = (0 : ℚ) ^ 4 ∧
      (-75195840 / 79405921 : ℚ) * (17956 / 17689) + 1 = (59 / 133) ^ 4 ∧
      (59 / 134 : ℚ) * (158 / 133) = (79 / 67) * (59 / 133) := by
  norm_num

/-- `searchQuadrupleOne` is a quartic rational Diophantine quadruple (`k = 4`, `m = 4`). -/
theorem isPowerDiophantineTuple_searchQuadrupleOne :
    IsPowerDiophantineTuple 4 4 searchQuadrupleOne := by
  rw [searchQuadrupleOne_def]
  obtain ⟨hr, hs, ht, hu, hv, hw, -⟩ := searchQuadrupleOne_pow_and_rel
  exact isPowerDiophantineTuple_four_of_pow
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hr hs ht hu hv hw

/-- Second genuine quartic rational Diophantine quadruple found via genus-one curve search:
`{310300575/86899684, -3481/24964, 75195840/21724921, 24964/3481}`. -/
def searchQuadrupleTwo : Finset ℚ :=
  {310300575 / 86899684, -3481 / 24964, 75195840 / 21724921, 24964 / 3481}

/-- Definitional unfolding of `DiophantineTuple.searchQuadrupleTwo`. -/
theorem searchQuadrupleTwo_def :
    searchQuadrupleTwo =
      {310300575 / 86899684, -3481 / 24964, 75195840 / 21724921, 24964 / 3481} := by
  rfl

/-- Six fourth-power equations and the structural relation `r * u = t * w` (`v = 0`) for
`searchQuadrupleTwo` with `(r, s, t, u, v, w) = (133/158, 8911/4661, 67/79, 134/59, 0, 133/59)`. -/
theorem searchQuadrupleTwo_pow_and_rel :
    (310300575 / 86899684 : ℚ) * (-3481 / 24964) + 1 = (133 / 158) ^ 4 ∧
      (310300575 / 86899684 : ℚ) * (75195840 / 21724921) + 1 = (8911 / 4661) ^ 4 ∧
      (-3481 / 24964 : ℚ) * (75195840 / 21724921) + 1 = (67 / 79) ^ 4 ∧
      (310300575 / 86899684 : ℚ) * (24964 / 3481) + 1 = (134 / 59) ^ 4 ∧
      (-3481 / 24964 : ℚ) * (24964 / 3481) + 1 = (0 : ℚ) ^ 4 ∧
      (75195840 / 21724921 : ℚ) * (24964 / 3481) + 1 = (133 / 59) ^ 4 ∧
      (133 / 158 : ℚ) * (134 / 59) = (67 / 79) * (133 / 59) := by
  norm_num

/-- `searchQuadrupleTwo` is a quartic rational Diophantine quadruple (`k = 4`, `m = 4`). -/
theorem isPowerDiophantineTuple_searchQuadrupleTwo :
    IsPowerDiophantineTuple 4 4 searchQuadrupleTwo := by
  rw [searchQuadrupleTwo_def]
  obtain ⟨hr, hs, ht, hu, hv, hw, -⟩ := searchQuadrupleTwo_pow_and_rel
  exact isPowerDiophantineTuple_four_of_pow
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hr hs ht hu hv hw

/-! ### Part 3: Euler-surface realization of the computational search quadruples -/

/-- Euler's classical rational point `[158 : 59 : 134 : 133]` lies on `eulerSurface ℚ`, satisfies
`IsEulerNondeg`, and maps under `eulerMapQuadruple` to `searchQuadrupleOne`. -/
theorem searchQuadrupleOne_eq_eulerMapQuadruple :
    let v : Fin 4 → ℚ := ![158, 59, 134, 133]
    have hv : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
    let p := Projectivization.mk ℚ v hv
    p ∈ eulerSurface ℚ ∧ IsEulerNondeg p ∧ eulerMapQuadruple p = searchQuadrupleOne := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_eulerSurface_mk_iff]
    norm_num
  · rw [isEulerNondeg_mk_iff]
    norm_num
  · rw [eulerMapQuadruple_mk, searchQuadrupleOne_def]
    norm_num

/-- The companion rational point `[134 : 133 : 158 : 59]` lies on `eulerSurface ℚ`, satisfies
`IsEulerNondeg`, and maps under `eulerMapQuadruple` to `searchQuadrupleTwo`. -/
theorem searchQuadrupleTwo_eq_eulerMapQuadruple :
    let v : Fin 4 → ℚ := ![134, 133, 158, 59]
    have hv : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
    let p := Projectivization.mk ℚ v hv
    p ∈ eulerSurface ℚ ∧ IsEulerNondeg p ∧ eulerMapQuadruple p = searchQuadrupleTwo := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_eulerSurface_mk_iff]
    norm_num
  · rw [isEulerNondeg_mk_iff]
    norm_num
  · rw [eulerMapQuadruple_mk, searchQuadrupleTwo_def]
    norm_num

end ComputationalExamples

end Papers.arxiv_2604_19140.DiophantineTuple

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "A solution to the Straus
   Erdős Conjecture", arXiv:2602.11774 (v1), https://arxiv.org/abs/2602.11774v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Type I Solutions for $p \equiv 1 \pmod 4$ (`arXiv:2602.11774v1`)

This module formalizes Proposition 1, its greatest-common-divisor intermediates, and the
fixed-`(p, k)` reduction to two unit fractions for Type I Erdős–Straus solutions from
`Perhaps.tex` (`arXiv:2602.11774v1`, lines 83–101), built over
`PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_11774.typeI_four_mul_sub_pos`: positivity `(x + y) * p < 4 * x * y` for
  any Type I solution at a prime `p`.
- `Papers.arxiv_2602_11774.typeI_four_mul_sub_eq_gcd`,
  `Papers.arxiv_2602_11774.typeI_thd_mul_gcd_eq`,
  `Papers.arxiv_2602_11774.typeI_thd_eq_div_gcd_rat`,
  `Papers.arxiv_2602_11774.typeI_four_mul_mul_eq`: the gcd identity
  `4 * x * y - (x + y) * p = Nat.gcd (x * y) (x + y)` and consequent closed-form expressions for
  `z` and `4 * x * y * p`.
- `Papers.arxiv_2602_11774.typeI_sum_div_gcd_mod_four`: divisibility
  `Nat.gcd (x * y) (x + y) ∣ x + y` and congruence
  `((x + y) / Nat.gcd (x * y) (x + y)) % 4 = 3` when `p % 4 = 1`.
- `Papers.arxiv_2602_11774.proposition_one`, `Papers.arxiv_2602_11774.proposition_one_rat`:
  existence of `k : ℕ` with `4 * z = (4 * k + 3) * p ^ 2 + p` (and over `ℚ`,
  `z = ((4 * k + 3) * p ^ 2 + p) / 4`).
- `Papers.arxiv_2602_11774.typeI_fixed_k_four_mul_den`,
  `Papers.arxiv_2602_11774.typeI_fixed_k_iff_mul`,
  `Papers.arxiv_2602_11774.typeI_fixed_k_iff_two_unit_fractions`: for fixed `p % 4 = 1` and
  `k : ℕ`, equivalence between Type I solutions `(x, y, p * d)` with
  `d = ((4 * k + 3) * p + 1) / 4` and ordered decompositions `(4 * k + 3) / d = 1 / x + 1 / y`.
- `Papers.arxiv_2602_11774.typeI_fixed_k_witness_five`: concrete witness at `p = 5`, `k = 0`,
  `x = 2`, `y = 4`.

## Source correspondence

Corresponds to `Perhaps.tex` (`arXiv:2602.11774v1`, lines 83–101):
- Proposition 1 and its proof intermediates (`Perhaps.tex:83–97`): `typeI_four_mul_sub_pos` through
  `proposition_one_rat`.
- Fixed-`(p, k)` two-unit-fraction reduction (`Perhaps.tex:99–101`):
  `typeI_fixed_k_four_mul_den`, `typeI_fixed_k_iff_mul`, `typeI_fixed_k_iff_two_unit_fractions`,
  and `typeI_fixed_k_witness_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11774

open Nat PaperLib PaperLib.Nat

/-! ### 1. Positivity and GCD Identities for Type I Solutions -/

/-- For a prime `p` and a Type I Erdős–Straus solution `(x, y, z)`, the difference
`4 * x * y - (x + y) * p` is strictly positive, i.e., `(x + y) * p < 4 * x * y`. -/
theorem typeI_four_mul_sub_pos {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    (x + y) * p < 4 * x * y := by
  have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
  have hmul : 4 * x * y * z = (x + y) * p * z + p * x * y := by
    linear_combination hsol.eq_mul
  have hpos : 0 < p * x * y :=
    Nat.mul_pos (Nat.mul_pos hp.pos hsol.pos_fst) hsol.pos_snd
  have hlt : (x + y) * p * z < 4 * x * y * z := by
    rw [hmul]
    exact Nat.lt_add_of_pos_right hpos
  exact (Nat.mul_lt_mul_right hsol.pos_thd).mp hlt

private lemma typeI_thd_mul_sub_eq {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    z * (4 * x * y - (x + y) * p) = x * y * p := by
  have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
  have heq : z * (4 * x * y) = z * ((x + y) * p) + x * y * p := by
    linear_combination hsol.eq_mul
  rw [Nat.mul_sub_left_distrib, heq, Nat.add_sub_cancel_left]

/-- For any prime `p` and any Type I Erdős–Straus solution `(x, y, z)`, one has
`4 * x * y - (x + y) * p = Nat.gcd (x * y) (x + y)`. -/
theorem typeI_four_mul_sub_eq_gcd {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    4 * x * y - (x + y) * p = Nat.gcd (x * y) (x + y) := by
  have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · rcases isErdosStrausSolution_two_iff.mp hsol with ⟨_, rfl, _⟩
      exact absurd dvd_rfl h.not_dvd_snd
    · exact hodd
  have hlt := typeI_four_mul_sub_pos hp h
  set d : ℕ := 4 * x * y - (x + y) * p
  have hd_add : d + (x + y) * p = 4 * x * y := Nat.sub_add_cancel hlt.le
  have hzd : z * d = x * y * p := typeI_thd_mul_sub_eq h
  have hp_not_dvd_4 : ¬ p ∣ 4 := by
    intro hd4
    have hp2 : p ∣ 2 := (hp.dvd_mul.mp (show p ∣ 2 * 2 from hd4)).elim id id
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  have hp_not_dvd_d : ¬ p ∣ d := by
    intro hpd
    have hp4xy : p ∣ 4 * x * y := by
      rw [← hd_add]
      exact Nat.dvd_add hpd (dvd_mul_left p (x + y))
    rcases hp.dvd_mul.mp hp4xy with hp4x | hpy
    · rcases hp.dvd_mul.mp hp4x with hp4 | hpx
      · exact hp_not_dvd_4 hp4
      · exact h.not_dvd_fst hp hpx
    · exact h.not_dvd_snd hpy
  have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_d).symm
  have hd_dvd_xy : d ∣ x * y :=
    hcop_dp.dvd_of_dvd_mul_right ⟨z, by rw [mul_comm d z, hzd]⟩
  have hd_dvd_sum_p : d ∣ (x + y) * p := by
    have hd4xy : d ∣ 4 * x * y := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hd_dvd_xy 4
    have hsub : (x + y) * p = 4 * x * y - d := by omega
    rw [hsub]
    exact Nat.dvd_sub hd4xy dvd_rfl
  have hd_dvd_sum : d ∣ x + y := hcop_dp.dvd_of_dvd_mul_right hd_dvd_sum_p
  have hd_dvd_gcd : d ∣ Nat.gcd (x * y) (x + y) := Nat.dvd_gcd hd_dvd_xy hd_dvd_sum
  have hgcd_dvd_d : Nat.gcd (x * y) (x + y) ∣ d := by
    refine Nat.dvd_sub ?_ (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (x * y) (x + y)) p)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (x * y) (x + y)) 4
  exact Nat.dvd_antisymm hd_dvd_gcd hgcd_dvd_d

/-- Product identity `z * Nat.gcd (x * y) (x + y) = x * y * p` for a Type I solution at a
prime `p`. -/
theorem typeI_thd_mul_gcd_eq {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    z * Nat.gcd (x * y) (x + y) = x * y * p := by
  rw [← typeI_four_mul_sub_eq_gcd hp h]
  exact typeI_thd_mul_sub_eq h

/-- Rational closed form `(z : ℚ) = (x * y * p : ℚ) / Nat.gcd (x * y) (x + y)` for a Type I
solution at a prime `p`. -/
theorem typeI_thd_eq_div_gcd_rat {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    (z : ℚ) = (x * y * p : ℚ) / Nat.gcd (x * y) (x + y) := by
  have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
  have hg_pos : 0 < Nat.gcd (x * y) (x + y) :=
    Nat.gcd_pos_of_pos_left (x + y) (Nat.mul_pos hsol.pos_fst hsol.pos_snd)
  have hgQ : (Nat.gcd (x * y) (x + y) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hmulQ : (z : ℚ) * (Nat.gcd (x * y) (x + y) : ℚ) = (x * y * p : ℚ) := by
    exact_mod_cast typeI_thd_mul_gcd_eq hp h
  exact eq_div_of_mul_eq hgQ hmulQ

/-- Identity `4 * x * y * p = (x + y) * p ^ 2 + Nat.gcd (x * y) (x + y) * p` for a Type I
solution at a prime `p`. -/
theorem typeI_four_mul_mul_eq {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    4 * x * y * p = (x + y) * p ^ 2 + Nat.gcd (x * y) (x + y) * p := by
  have hlt := typeI_four_mul_sub_pos hp h
  have hgcd := typeI_four_mul_sub_eq_gcd hp h
  have h4xy : 4 * x * y = (x + y) * p + Nat.gcd (x * y) (x + y) := by
    rw [← hgcd, Nat.add_sub_of_le hlt.le]
  linear_combination p * h4xy

/-! ### 2. Proposition 1 for Primes `p ≡ 1 (mod 4)` -/

private lemma typeI_four_mul_thd_eq {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    4 * z = ((x + y) / Nat.gcd (x * y) (x + y)) * p ^ 2 + p := by
  have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
  set g : ℕ := Nat.gcd (x * y) (x + y)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (x * y) (Nat.add_pos_left hsol.pos_fst y)
  have hdvd : g ∣ x + y := Nat.gcd_dvd_right (x * y) (x + y)
  have hdiv : ((x + y) / g) * g = x + y := Nat.div_mul_cancel hdvd
  have hzg := typeI_thd_mul_gcd_eq hp h
  have h4xyp := typeI_four_mul_mul_eq hp h
  refine Nat.eq_of_mul_eq_mul_right hg_pos ?_
  calc
    4 * z * g = 4 * (z * g) := by ring
    _ = 4 * x * y * p := by linear_combination 4 * hzg
    _ = (x + y) * p ^ 2 + g * p := h4xyp
    _ = (((x + y) / g) * g) * p ^ 2 + g * p := by rw [hdiv]
    _ = (((x + y) / g) * p ^ 2 + p) * g := by ring

/-- For a prime `p ≡ 1 (mod 4)` and a Type I solution `(x, y, z)`, the quotient
`(x + y) / Nat.gcd (x * y) (x + y)` is exact and congruent to `3` modulo `4`. -/
theorem typeI_sum_div_gcd_mod_four {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    Nat.gcd (x * y) (x + y) ∣ x + y ∧ ((x + y) / Nat.gcd (x * y) (x + y)) % 4 = 3 := by
  refine ⟨Nat.gcd_dvd_right (x * y) (x + y), ?_⟩
  set q : ℕ := (x + y) / Nat.gcd (x * y) (x + y)
  have h4z : 4 * z = q * p ^ 2 + p := typeI_four_mul_thd_eq hp h
  have hmod : (4 * z) % 4 = (q * p ^ 2 + p) % 4 := congrArg (· % 4) h4z
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod, sq, Nat.mul_mod p p, hp4] at hmod
  omega

/-- Type I third-denominator parametrization: for a prime `p ≡ 1 (mod 4)` and a Type I Erdős–Straus
solution `(x, y, z)`, there exists `k : ℕ` such that `4 * z = (4 * k + 3) * p ^ 2 + p`. -/
theorem proposition_one {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    ∃ k : ℕ, 4 * z = (4 * k + 3) * p ^ 2 + p := by
  set q : ℕ := (x + y) / Nat.gcd (x * y) (x + y)
  have hmod : q % 4 = 3 := (typeI_sum_div_gcd_mod_four hp hp4 h).2
  refine ⟨q / 4, ?_⟩
  have hq : 4 * (q / 4) + 3 = q := by omega
  rw [hq]
  exact typeI_four_mul_thd_eq hp h

/-- Rational Type I third-denominator parametrization: for a prime `p ≡ 1 (mod 4)` and a Type I
Erdős–Straus solution `(x, y, z)`, there exists `k : ℕ` such that
`(z : ℚ) = ((4 * k + 3 : ℚ) * p ^ 2 + p) / 4`. -/
theorem proposition_one_rat {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : IsErdosStrausSolution.IsTypeI p x y z) :
    ∃ k : ℕ, (z : ℚ) = ((4 * k + 3 : ℚ) * p ^ 2 + p) / 4 := by
  obtain ⟨k, hk⟩ := proposition_one hp hp4 h
  refine ⟨k, ?_⟩
  have hkQ : (4 : ℚ) * z = (4 * k + 3 : ℚ) * p ^ 2 + p := by exact_mod_cast hk
  rw [eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)]
  linear_combination hkQ

/-! ### 3. Fixed-`(p, k)` Two-Unit-Fraction Reduction -/

/-- When `p % 4 = 1`, `4` divides `(4 * k + 3) * p + 1`, so
`4 * (((4 * k + 3) * p + 1) / 4) = (4 * k + 3) * p + 1`. -/
theorem typeI_fixed_k_four_mul_den {p : ℕ} (hp4 : p % 4 = 1) (k : ℕ) :
    4 * (((4 * k + 3) * p + 1) / 4) = (4 * k + 3) * p + 1 := by
  have hmod : ((4 * k + 3) * p + 1) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hp4]
    omega
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)

/-- Cleared-denominator equivalence for fixed `(p, k)`: for a prime `p ≡ 1 (mod 4)` and `k : ℕ`
with `d = ((4 * k + 3) * p + 1) / 4`, `(x, y, p * d)` is a Type I Erdős–Straus solution for `p`
if and only if `0 < x ≤ y` and `(4 * k + 3) * x * y = d * (x + y)`. -/
theorem typeI_fixed_k_iff_mul {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    IsErdosStrausSolution.IsTypeI p x y (p * (((4 * k + 3) * p + 1) / 4)) ↔
      0 < x ∧ x ≤ y ∧ (4 * k + 3) * x * y = (((4 * k + 3) * p + 1) / 4) * (x + y) := by
  set d : ℕ := ((4 * k + 3) * p + 1) / 4
  have h4d : 4 * d = (4 * k + 3) * p + 1 := typeI_fixed_k_four_mul_den hp4 k
  constructor
  · intro h
    have hsol := (IsErdosStrausSolution.isTypeI_iff.mp h).1
    refine ⟨hsol.pos_fst, hsol.le_fst_snd, ?_⟩
    have hmul :
        p * ((4 * k + 3) * x * y * p + x * y) = p * (d * (x + y) * p + x * y) := by
      calc
        p * ((4 * k + 3) * x * y * p + x * y) = x * y * ((4 * k + 3) * p + 1) * p := by ring
        _ = x * y * (4 * d) * p := by rw [h4d]
        _ = 4 * x * y * (p * d) := by ring
        _ = p * (y * (p * d) + x * (p * d) + x * y) := hsol.eq_mul
        _ = p * (d * (x + y) * p + x * y) := by ring
    have hcancel_p : (4 * k + 3) * x * y * p + x * y = d * (x + y) * p + x * y :=
      Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hcancel_xy : (4 * k + 3) * x * y * p = d * (x + y) * p :=
      Nat.add_right_cancel hcancel_p
    exact Nat.eq_of_mul_eq_mul_right hp.pos hcancel_xy
  · rintro ⟨hx0, hxy, heq⟩
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hp2 : 2 ≤ p := hp.two_le
    have hd_pos : 0 < d := by
      have hge : 7 ≤ 4 * d := by rw [h4d]; nlinarith
      omega
    have h4kx_le : (4 * k + 3) * x ≤ 2 * d := by
      refine Nat.le_of_mul_le_mul_right ?_ hy0
      calc
        (4 * k + 3) * x * y = d * (x + y) := heq
        _ ≤ d * (2 * y) := Nat.mul_le_mul_left d (by omega)
        _ = 2 * d * y := by ring
    have hxp : x < p := by
      have h2k_pos : 0 < 2 * (4 * k + 3) := by omega
      have hmul_lt : 2 * (4 * k + 3) * x < 2 * (4 * k + 3) * p := by
        have h1 : 1 < (4 * k + 3) * p := by nlinarith
        calc
          2 * (4 * k + 3) * x = 2 * ((4 * k + 3) * x) := by ring
          _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 h4kx_le
          _ = 4 * d := by ring
          _ = (4 * k + 3) * p + 1 := h4d
          _ < (4 * k + 3) * p + (4 * k + 3) * p := Nat.add_lt_add_left h1 _
          _ = 2 * (4 * k + 3) * p := by ring
      exact (Nat.mul_lt_mul_left h2k_pos).mp hmul_lt
    have hypd : y ≤ p * d := by
      have hdy_lt : d * y < (4 * k + 3) * x * y := by
        have hdx_pos : 0 < d * x := Nat.mul_pos hd_pos hx0
        calc
          d * y < d * x + d * y := Nat.lt_add_of_pos_left hdx_pos
          _ = d * (x + y) := by ring
          _ = (4 * k + 3) * x * y := heq.symm
      have hd_lt : d < (4 * k + 3) * x := (Nat.mul_lt_mul_right hy0).mp hdy_lt
      have hydx : y ≤ d * x := by
        have h1 : d * y + y ≤ d * x + d * y := by
          calc
            d * y + y = (d + 1) * y := by ring
            _ ≤ (4 * k + 3) * x * y := Nat.mul_le_mul_right y hd_lt
            _ = d * (x + y) := heq
            _ = d * x + d * y := by ring
        omega
      calc
        y ≤ d * x := hydx
        _ ≤ d * p := Nat.mul_le_mul_left d hxp.le
        _ = p * d := mul_comm d p
    have hmul_eq : 4 * x * y * (p * d) = p * (y * (p * d) + x * (p * d) + x * y) := by
      calc
        4 * x * y * (p * d) = p * (x * y * (4 * d)) := by ring
        _ = p * (x * y * ((4 * k + 3) * p + 1)) := by rw [h4d]
        _ = p * ((4 * k + 3) * x * y * p + x * y) := by ring
        _ = p * (d * (x + y) * p + x * y) := by rw [heq]
        _ = p * (y * (p * d) + x * (p * d) + x * y) := by ring
    have hnpy : ¬ p ∣ y := by
      intro hpy
      have hp_lhs : p ∣ 4 * (4 * k + 3) * x * y := dvd_mul_of_dvd_right hpy _
      have hp_rhs : p ∣ (4 * k + 3) * p * (x + y) + (x + y) := by
        have hid : 4 * (4 * k + 3) * x * y = (4 * k + 3) * p * (x + y) + (x + y) := by
          calc
            4 * (4 * k + 3) * x * y = 4 * d * (x + y) := by linear_combination 4 * heq
            _ = ((4 * k + 3) * p + 1) * (x + y) := by rw [h4d]
            _ = (4 * k + 3) * p * (x + y) + (x + y) := by ring
        rw [← hid]
        exact hp_lhs
      have hp_sum : p ∣ x + y :=
        (Nat.dvd_add_right ⟨(4 * k + 3) * (x + y), by ring⟩).mp hp_rhs
      have hpx : p ∣ x := (Nat.dvd_add_left hpy).mp hp_sum
      exact absurd (Nat.le_of_dvd hx0 hpx) (not_le_of_gt hxp)
    exact IsErdosStrausSolution.isTypeI_iff.mpr
      ⟨isErdosStrausSolution_iff.mpr ⟨hx0, hxy, hypd, hmul_eq⟩, hnpy⟩

/-- Two-unit-fraction equivalence for fixed `(p, k)`: for a prime `p ≡ 1 (mod 4)` and `k : ℕ`
with `d = ((4 * k + 3) * p + 1) / 4`, `(x, y, p * d)` is a Type I Erdős–Straus solution for `p`
if and only if `0 < x ≤ y` and `(4 * k + 3 : ℚ) / d = 1 / x + 1 / y`. -/
theorem typeI_fixed_k_iff_two_unit_fractions {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (k : ℕ) :
    IsErdosStrausSolution.IsTypeI p x y (p * (((4 * k + 3) * p + 1) / 4)) ↔
      0 < x ∧ x ≤ y ∧
        (4 * k + 3 : ℚ) / (((4 * k + 3) * p + 1) / 4 : ℕ) = 1 / x + 1 / y := by
  rw [typeI_fixed_k_iff_mul hp hp4 k]
  set d : ℕ := ((4 * k + 3) * p + 1) / 4
  have h4d : 4 * d = (4 * k + 3) * p + 1 := typeI_fixed_k_four_mul_den hp4 k
  have hp2 : 2 ≤ p := hp.two_le
  have hd_pos : 0 < d := by
    have hge : 7 ≤ 4 * d := by rw [h4d]; nlinarith
    omega
  refine and_congr_right fun hx0 ↦ and_congr_right fun hxy ↦ ?_
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hyQ : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy0.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  constructor
  · intro heq
    have hQ : (4 * (k : ℚ) + 3) * x * y = (d : ℚ) * (x + y) := by exact_mod_cast heq
    field_simp
    linear_combination hQ
  · intro hdiv
    have hQ : (4 * (k : ℚ) + 3) * x * y = (d : ℚ) * (x + y) := by
      field_simp at hdiv
      linear_combination hdiv
    exact_mod_cast hQ

/-- Sanity check at `p = 5`, `k = 0`, `x = 2`, `y = 4`: `3 / 4 = 1 / 2 + 1 / 4` over `ℚ` and
`(2, 4, 20)` is a Type I Erdős–Straus solution for `5`. -/
theorem typeI_fixed_k_witness_five :
    (3 : ℚ) / 4 = 1 / 2 + 1 / 4 ∧ IsErdosStrausSolution.IsTypeI 5 2 4 20 := by
  have hrat : (3 : ℚ) / 4 = 1 / 2 + 1 / 4 := by norm_num
  refine ⟨hrat, ?_⟩
  have hp5 : Nat.Prime 5 := by decide
  have hp4 : 5 % 4 = 1 := rfl
  have h20 : 5 * (((4 * 0 + 3) * 5 + 1) / 4) = 20 := by norm_num
  rw [← h20]
  refine (typeI_fixed_k_iff_two_unit_fractions hp5 hp4 0).mpr ⟨by omega, by omega, ?_⟩
  simpa using hrat

end Papers.arxiv_2602_11774

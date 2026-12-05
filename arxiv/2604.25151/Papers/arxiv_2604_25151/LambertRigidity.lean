module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Linear recurrences and
   rational Lambert series", arXiv:2604.25151v1, https://arxiv.org/abs/2604.25151v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Papers.arxiv_2604_25151.RationalSeries

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Papers.arxiv_2604_25151.FiniteSpecialization

/-!
# Rigidity of Linearly Recurrent Sequences and Rational Lambert Series

This module formalizes the Lambert-series arithmetic rigidity theorem and its generating-function
characterization from Igor Rivin, *Zero coefficients of rational power series and rational Lambert
series* (`arXiv:2604.25151`).

Given a sequence `γ : ℕ → K` over a field `K` (in particular `K = ℂ`) and its divisor-sum sequence
`b n = ∑ d ∈ n.divisors, γ d`, if both `γ` and `b` are eventually linearly recurrent, then the
positive-index support `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` (and hence `Function.support γ`) is finite.
Consequently, if both the positive-index ordinary generating function
`(PowerSeries.mk γ).properPart` and the formal Lambert series `PowerSeries.lambertSeries γ` are
rational formal power series, then `(PowerSeries.mk γ).properPart` is a polynomial; equivalently,
among sequences with rational ordinary generating function, the only ones whose Lambert series is
rational are the finitely supported sequences.

## Main declarations

* `Papers.«arxiv-2604.25151».sum_divisors_mul_prime_sq_sub_mul_prime`: prime-square divisor-sum
  difference identity for `(m * q ^ 2).divisors` and `(m * q).divisors` when `1 ≤ m`, `q.Prime`,
  and `¬ q ∣ m`.
* `Papers.«arxiv-2604.25151».lambertSeries_eq_mk_divisorSum`,
  `Papers.«arxiv-2604.25151».lambertSeries_eq_sum_of_finite_posSupport`,
  `Papers.«arxiv-2604.25151».coe_lambertTerm_eq_div`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertTerm`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_of_finite_posSupport`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_isEventuallyRecurrent`: divisor-sum
  expansion of `PowerSeries.lambertSeries`, finite-sum collapse on finitely supported sequences,
  and rationality of finitely supported Lambert series.
* `Papers.«arxiv-2604.25151».isRationalSeries_properPart_iff`,
  `Papers.«arxiv-2604.25151».isRationalSeries_properPart_mk_iff`,
  `Papers.«arxiv-2604.25151».isRationalSeries_properPart_mk_iff_isEventuallyRecurrent`,
  `Papers.«arxiv-2604.25151».exists_coe_eq_properPart_mk_iff_finite_posSupport`: rationality and
  polynomiality characterizations of `(PowerSeries.mk γ).properPart`.
* `Papers.«arxiv-2604.25151».finite_posSupport_of_isEventuallyRecurrent_divisorSum`,
  `Papers.«arxiv-2604.25151».finite_support_of_isEventuallyRecurrent_divisorSum`,
  `Papers.«arxiv-2604.25151».finite_posSupport_of_eq_divisorSum`,
  `Papers.«arxiv-2604.25151».finite_posSupport_of_isEventuallyRecurrent_divisorSum_complex`,
  `Papers.«arxiv-2604.25151».finite_support_of_isEventuallyRecurrent_divisorSum_complex`,
  `Papers.«arxiv-2604.25151».finite_posSupport_of_eq_divisorSum_complex`: arithmetic rigidity of
  eventually linearly recurrent sequences with eventually linearly recurrent divisor sums over
  arbitrary fields and over `ℂ`.
* `Papers.«arxiv-2604.25151».exists_coe_eq_properPart_of_lambertSeries_isRationalSeries`,
  `Papers.«arxiv-2604.25151».exists_coe_eq_properPart_of_lambertSeries_isRationalSeries_complex`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_finite_of_properPart`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_finite_of_properPart_complex`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_finite_posSupport`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_finite_posSupport_complex`,
  `Papers.«arxiv-2604.25151».isRationalSeries_lambertSeries_iff_support_finite_complex`:
  generating-function characterizations of rational Lambert series.
* `Papers.«arxiv-2604.25151».exists_isRationalSeries_lambertSeries_infinite_coeff_complex`,
  `Papers.«arxiv-2604.25151».not_isRationalSeries_lambertSeries_one_complex`: concrete positive
  and negative witnesses over `ℂ`.

## Source correspondence

* `\eqref{eq:lambert-coeffs}`: `lambertSeries_eq_mk_divisorSum`
* `\label{thm:main-arith}`: `finite_posSupport_of_isEventuallyRecurrent_divisorSum`,
  `finite_support_of_isEventuallyRecurrent_divisorSum`, `finite_posSupport_of_eq_divisorSum`,
  `finite_posSupport_of_isEventuallyRecurrent_divisorSum_complex`,
  `finite_support_of_isEventuallyRecurrent_divisorSum_complex`,
  `finite_posSupport_of_eq_divisorSum_complex`
* `\label{cor:main-gf}`: `exists_coe_eq_properPart_of_lambertSeries_isRationalSeries`,
  `exists_coe_eq_properPart_of_lambertSeries_isRationalSeries_complex`,
  `isRationalSeries_lambertSeries_iff_finite_of_properPart`,
  `isRationalSeries_lambertSeries_iff_finite_of_properPart_complex`,
  `isRationalSeries_lambertSeries_iff_finite_posSupport`,
  `isRationalSeries_lambertSeries_iff_finite_posSupport_complex`,
  `isRationalSeries_lambertSeries_iff_support_finite_complex`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial
open scoped PowerSeries LaurentSeries RatFunc

/-! ### 1. Prime-square divisor-sum difference identity -/

private lemma sum_divisors_mul_of_coprime {R : Type*} [AddCommMonoid R] (γ : ℕ → R)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, γ d = ∑ e ∈ m.divisors, ∑ f ∈ n.divisors, γ (e * f) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ p.1 * p.2) (fun d : ℕ ↦ (d.gcd m, d.gcd n))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha)
      (Nat.dvd_of_mem_divisors hb), hmn0⟩
  · intro d hd
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm0⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn0⟩⟩
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have hadvd : a ∣ m := Nat.dvd_of_mem_divisors ha
    have hbdvd : b ∣ n := Nat.dvd_of_mem_divisors hb
    ext
    · dsimp only
      conv_lhs => rw [← Nat.mul_div_cancel' hadvd, Nat.gcd_mul_left]
      have hcop1 : b.Coprime (m / a) :=
        ((hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hadvd)).coprime_dvd_right hbdvd).symm
      rw [hcop1.gcd_eq_one, mul_one]
    · dsimp only
      conv_lhs => rw [mul_comm a b, ← Nat.mul_div_cancel' hbdvd, Nat.gcd_mul_left]
      have hcop2 : a.Coprime (n / b) :=
        (hcop.coprime_dvd_left hadvd).coprime_dvd_right (Nat.div_dvd_of_dvd hbdvd)
      rw [hcop2.gcd_eq_one, mul_one]
  · intro d hd
    dsimp only
    rw [← hcop.gcd_mul d]
    exact Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)
  · intro _ _
    rfl

/-- For any additive commutative group `R`, sequence `γ : ℕ → R`, positive integer `m ≥ 1`, and
prime `q` not dividing `m`, the difference between the divisor sums of `γ` at `m * q ^ 2` and at
`m * q` equals the sum of `γ (e * q ^ 2)` over all divisors `e` of `m`. -/
theorem sum_divisors_mul_prime_sq_sub_mul_prime {R : Type*} [AddCommGroup R] (γ : ℕ → R)
    {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hndvd : ¬ q ∣ m) :
    (∑ d ∈ (m * q ^ 2).divisors, γ d) - (∑ d ∈ (m * q).divisors, γ d) =
      ∑ e ∈ m.divisors, γ (e * q ^ 2) := by
  have hcop : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hq1 : 1 ≤ q := hq.one_le
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq.pos
  rw [sum_divisors_mul_of_coprime γ hm hq2 (hcop.pow_right 2),
    sum_divisors_mul_of_coprime γ hm hq1 hcop, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : ∑ f ∈ (q ^ 2).divisors, γ (e * f) = γ e + γ (e * q) + γ (e * q ^ 2) := by
    rw [Nat.sum_divisors_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, mul_one]
  have h2 : ∑ f ∈ q.divisors, γ (e * f) = γ e + γ (e * q) := by
    have hq_pow : q = q ^ 1 := (pow_one q).symm
    conv_lhs => rw [hq_pow]
    rw [Nat.sum_divisors_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, mul_one]
  rw [h1, h2]
  abel

/-! ### 2. Positive-index generating functions and finitely supported Lambert series -/

/-- The formal Lambert term `a * X ^ s / (1 - X ^ m)`, defined coefficientwise so that for
`m ≠ 0` the `(s + k * m)`-th coefficient is `a` and all other coefficients are `0` (and `0` when
`m = 0`). -/
noncomputable def lambertTerm {R : Type*} [Semiring R] (a : R) (s m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m ≠ 0 ∧ s ≤ n ∧ m ∣ n - s then a else 0

/-- Coefficient formula for `lambertTerm`. -/
@[simp, grind =]
theorem coeff_lambertTerm {R : Type*} [Semiring R] (a : R) (s m n : ℕ) :
    PowerSeries.coeff n (lambertTerm a s m) =
      if m ≠ 0 ∧ s ≤ n ∧ m ∣ n - s then a else 0 := by
  rw [lambertTerm, PowerSeries.coeff_mk]

/-- When `m = 0`, `lambertTerm a s 0` is `0`. -/
@[simp]
theorem lambertTerm_zero_right {R : Type*} [Semiring R] (a : R) (s : ℕ) :
    lambertTerm a s 0 = 0 := by
  ext n
  simp

/-- Multiplication identity `(1 - X ^ m) * lambertTerm a s m = C a * X ^ s` for `m ≠ 0`. -/
theorem mul_one_sub_X_pow_lambertTerm {R : Type*} [CommRing R] (a : R) (s : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    (1 - PowerSeries.X ^ m) * lambertTerm a s m = PowerSeries.C a * PowerSeries.X ^ s := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_lambertTerm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, coeff_lambertTerm]
    by_cases h1 : m ≠ 0 ∧ s ≤ n ∧ m ∣ n - s
    · rw [ite_eq_left h1]
      by_cases h2 : m ≠ 0 ∧ s ≤ n - m ∧ m ∣ n - m - s
      · rw [ite_eq_left h2]
        by_cases hns : n = s
        · exfalso; omega
        · rw [ite_eq_right hns, sub_self, mul_zero]
      · rw [ite_eq_right h2, sub_zero]
        by_cases hns : n = s
        · rw [ite_eq_left hns, mul_one]
        · exfalso
          have hpos : 0 < n - s := by omega
          have hle : m ≤ n - s := Nat.le_of_dvd hpos h1.2.2
          have hsub : n - s = (n - m - s) + m := by omega
          exact h2 ⟨hm, by omega, Nat.dvd_add_self_right.mp (hsub ▸ h1.2.2)⟩
    · rw [ite_eq_right h1, zero_sub]
      by_cases h2 : m ≠ 0 ∧ s ≤ n - m ∧ m ∣ n - m - s
      · exfalso
        have hsub : n - s = (n - m - s) + m := by omega
        exact h1 ⟨hm, by omega, hsub ▸ dvd_add h2.2.2 dvd_rfl⟩
      · rw [ite_eq_right h2, neg_zero]
        by_cases hns : n = s
        · exfalso; subst hns; exact h1 ⟨hm, le_rfl, by simp⟩
        · rw [ite_eq_right hns, mul_zero]
  · rw [ite_eq_right hmn, sub_zero]
    by_cases h1 : m ≠ 0 ∧ s ≤ n ∧ m ∣ n - s
    · rw [ite_eq_left h1]
      by_cases hns : n = s
      · rw [ite_eq_left hns, mul_one]
      · exfalso
        have hpos : 0 < n - s := by omega
        have hle : m ≤ n - s := Nat.le_of_dvd hpos h1.2.2
        omega
    · rw [ite_eq_right h1]
      by_cases hns : n = s
      · exfalso; subst hns; exact h1 ⟨hm, le_rfl, by simp⟩
      · rw [ite_eq_right hns, mul_zero]

/-- The formal Lambert series `∑_{n ≥ 1} γ n * X ^ n / (1 - X ^ n)`, defined coefficientwise by
the divisor sums `n ↦ ∑ d ∈ n.divisors, γ d`. -/
noncomputable def lambertSeries {R : Type*} [Semiring R] (γ : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, γ d

/-- Coefficient formula for `lambertSeries`. -/
@[simp, grind =]
theorem coeff_lambertSeries {R : Type*} [Semiring R] (γ : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (lambertSeries γ) = ∑ d ∈ n.divisors, γ d := by
  rw [lambertSeries, PowerSeries.coeff_mk]

section Semiring

variable {R : Type*} [Semiring R]

/-- The classical formal Lambert series `lambertSeries γ` equals the ordinary formal
power series of its divisor sums `n ↦ ∑ d ∈ n.divisors, γ d` (with value `0` at `n = 0`). -/
theorem lambertSeries_eq_mk_divisorSum (γ : ℕ → R) :
    lambertSeries γ = PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, γ d := by
  ext n
  rw [coeff_lambertSeries, PowerSeries.coeff_mk]

/-- Over any semiring `R`, the positive-index ordinary generating function
`(PowerSeries.mk γ).properPart` is the coercion of a polynomial `P : R[X]` if and only if
`{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem exists_coe_eq_properPart_mk_iff_finite_posSupport (γ : ℕ → R) :
    (∃ P : R[X], (P : R⟦X⟧) = (PowerSeries.mk γ).properPart) ↔
      {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    refine (Finset.Icc 1 P.natDegree).finite_toSet.subset fun n hn ↦ ?_
    rcases hn with ⟨hn1, hγn⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hn1, ?_⟩
    by_contra hgt
    have hlt : P.natDegree < n := Nat.lt_of_not_ge hgt
    have hc := congrArg (PowerSeries.coeff n) hP
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      PowerSeries.coeff_properPart, PowerSeries.coeff_mk,
      ite_eq_right (Nat.one_le_iff_ne_zero.mp hn1)] at hc
    exact hγn hc.symm
  · intro hfin
    let S : Finset ℕ := hfin.toFinset
    refine ⟨∑ m ∈ S, Polynomial.C (γ m) * Polynomial.X ^ m, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, ← Polynomial.lcoeff_apply (R := R), map_sum,
      PowerSeries.coeff_properPart, PowerSeries.coeff_mk]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      exact ite_eq_right (Nat.one_le_iff_ne_zero.mp (hfin.mem_toFinset.mp hm).1).symm
    · rw [ite_eq_right hn0]
      by_cases hγn : γ n = 0
      · rw [hγn]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        exact ite_eq_right (by rintro rfl; exact (hfin.mem_toFinset.mp hm).2 hγn)
      · rw [Finset.sum_eq_single n]
        · exact ite_eq_left rfl
        · intro m _ hmn
          exact ite_eq_right hmn.symm
        · intro hnot
          exact (hnot (hfin.mem_toFinset.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, hγn⟩)).elim

/-- When `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite, the formal Lambert series
`lambertSeries γ` collapses to the finite sum of `lambertTerm (γ m) m m`
over its positive support. -/
theorem lambertSeries_eq_sum_of_finite_posSupport {γ : ℕ → R}
    (hfin : {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite) :
    lambertSeries γ =
      ∑ m ∈ hfin.toFinset, lambertTerm (γ m) m m := by
  classical
  ext n
  rw [coeff_lambertSeries, map_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    have hm1 : 1 ≤ m := (hfin.mem_toFinset.mp hm).1
    rw [coeff_lambertTerm]
    split_ifs with h
    · omega
    · rfl
  · have hterm : ∀ m ∈ hfin.toFinset,
        PowerSeries.coeff n (lambertTerm (γ m) m m) =
          if m ∈ n.divisors then γ m else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (hfin.mem_toFinset.mp hm).1
      have hm0 : m ≠ 0 := by omega
      rw [coeff_lambertTerm]
      by_cases hdvd : m ∣ n
      · have hmn : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have hdvd_sub : m ∣ n - m := by
          rw [← Nat.dvd_add_self_right, Nat.sub_add_cancel hmn]
          exact hdvd
        rw [ite_eq_left ⟨hm0, hmn, hdvd_sub⟩, ite_eq_left (Nat.mem_divisors.mpr ⟨hdvd, hn0⟩)]
      · have hnot : ¬ (m ≠ 0 ∧ m ≤ n ∧ m ∣ n - m) := by
          rintro ⟨_, hmn, hdvd_sub⟩
          exact hdvd ((Nat.sub_add_cancel hmn) ▸ dvd_add hdvd_sub dvd_rfl)
        rw [ite_eq_right hnot, ite_eq_right (fun h ↦ hdvd (Nat.dvd_of_mem_divisors h))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun m hm ↦ (Finset.mem_filter.mp hm).2) fun d hd hnot ↦ ?_
    by_contra hγd
    apply hnot
    exact Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨Nat.pos_of_mem_divisors hd, hγd⟩, hd⟩

end Semiring

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, any finite sum of rational formal power series is rational. -/
theorem IsRationalSeries.sum {ι : Type*} {s : Finset ι} {f : ι → K⟦X⟧}
    (hf : ∀ i ∈ s, IsRationalSeries (f i)) :
    IsRationalSeries (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsRationalSeries.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Over a field `K`, the proper part `F.properPart` of a formal power series `F : K⟦X⟧` is
rational if and only if `F` is rational. -/
theorem isRationalSeries_properPart_iff (F : K⟦X⟧) :
    IsRationalSeries F.properPart ↔ IsRationalSeries F := by
  have hC : IsRationalSeries (PowerSeries.C (PowerSeries.constantCoeff F)) := by
    rw [← Polynomial.coe_C]
    exact isRationalSeries_coe _
  constructor
  · intro hprop
    rw [← PowerSeries.C_constantCoeff_add_properPart F]
    exact hC.add hprop
  · intro hF
    rw [PowerSeries.properPart_eq_sub F]
    exact hF.sub hC

/-- Over a field `K`, the positive-index generating function `(PowerSeries.mk γ).properPart` is
rational if and only if the full generating function `PowerSeries.mk γ` is rational. -/
theorem isRationalSeries_properPart_mk_iff (γ : ℕ → K) :
    IsRationalSeries (PowerSeries.mk γ).properPart ↔ IsRationalSeries (PowerSeries.mk γ) :=
  isRationalSeries_properPart_iff (PowerSeries.mk γ)

/-- Over a field `K`, `(PowerSeries.mk γ).properPart` is rational if and only if `γ` is eventually
linearly recurrent. -/
theorem isRationalSeries_properPart_mk_iff_isEventuallyRecurrent (γ : ℕ → K) :
    IsRationalSeries (PowerSeries.mk γ).properPart ↔ IsEventuallyRecurrent γ :=
  (isRationalSeries_properPart_mk_iff γ).trans (isRationalSeries_mk_iff_isEventuallyRecurrent γ)

/-- For `1 ≤ m`, the formal Lambert term `lambertTerm a s m` over a field `K` embeds
into `K⸨X⸩` as the rational function `RatFunc.C a * RatFunc.X ^ s / (1 - RatFunc.X ^ m)`. -/
theorem coe_lambertTerm_eq_div (a : K) (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((lambertTerm a s m : K⟦X⟧) : K⸨X⸩) =
      ((RatFunc.C a * RatFunc.X ^ s / (1 - RatFunc.X ^ m) : RatFunc K) : K⸨X⸩) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let P : K[X] := Polynomial.C a * Polynomial.X ^ s
  let Q : K[X] := 1 - Polynomial.X ^ m
  have hQ0 : Q.coeff 0 = 1 := by
    simp [Q, Polynomial.coeff_X_pow, hm0.symm]
  have hQ_ne : Q ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [h] using hQ0.symm)
  have hQ_laurent : ((Q : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    intro h0
    rw [← PowerSeries.coe_zero] at h0
    exact hQ_ne (Polynomial.coe_eq_zero_iff.mp (HahnSeries.ofPowerSeries_injective h0))
  have hP_rat : algebraMap K[X] (RatFunc K) P = RatFunc.C a * RatFunc.X ^ s := by
    simp [P, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hQ_rat : algebraMap K[X] (RatFunc K) Q = 1 - RatFunc.X ^ m := by
    simp [Q, RatFunc.algebraMap_X]
  have hdiv : ((RatFunc.C a * RatFunc.X ^ s / (1 - RatFunc.X ^ m) : RatFunc K) : K⸨X⸩) =
      ((P : K⟦X⟧) : K⸨X⸩) / ((Q : K⟦X⟧) : K⸨X⸩) := by
    rw [← hP_rat, ← hQ_rat]
    change algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) P /
      algebraMap K[X] (RatFunc K) Q) = _
    rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe]
  rw [hdiv, eq_div_iff hQ_laurent, ← PowerSeries.coe_mul]
  have hQ_ps : (Q : K⟦X⟧) = 1 - PowerSeries.X ^ m := by simp [Q]
  have hP_ps : (P : K⟦X⟧) = PowerSeries.C a * PowerSeries.X ^ s := by simp [P]
  rw [hQ_ps, hP_ps, mul_comm, mul_one_sub_X_pow_lambertTerm a s hm0]

/-- Over a field `K`, every individual formal Lambert term `lambertTerm a s m` is a
rational formal power series. -/
theorem isRationalSeries_lambertTerm (a : K) (s m : ℕ) :
    IsRationalSeries (lambertTerm a s m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [lambertTerm_zero_right]
    exact IsRationalSeries.zero
  · rw [isRationalSeries_iff]
    exact ⟨RatFunc.C a * RatFunc.X ^ s / (1 - RatFunc.X ^ m),
      coe_lambertTerm_eq_div a s (Nat.one_le_iff_ne_zero.mpr hm0)⟩

/-- Over a field `K`, if `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite, then `lambertSeries γ`
is a rational formal power series. -/
theorem isRationalSeries_lambertSeries_of_finite_posSupport {γ : ℕ → K}
    (hfin : {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite) :
    IsRationalSeries (lambertSeries γ) := by
  rw [lambertSeries_eq_sum_of_finite_posSupport hfin]
  exact IsRationalSeries.sum fun m _ ↦ isRationalSeries_lambertTerm (γ m) m m

/-- Over a field `K`, `lambertSeries γ` is a rational formal power series if and only if
the divisor-sum sequence `n ↦ ∑ d ∈ n.divisors, γ d` is eventually linearly recurrent. -/
theorem isRationalSeries_lambertSeries_iff_isEventuallyRecurrent (γ : ℕ → K) :
    IsRationalSeries (lambertSeries γ) ↔
      IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d) := by
  rw [lambertSeries_eq_mk_divisorSum, isRationalSeries_mk_iff_isEventuallyRecurrent]

end Field

/-! ### 3. Arithmetic rigidity of divisor sums of linearly recurrent sequences -/

section Helpers

private lemma isEventuallyRecurrent_divisorSum_of_support_finite {R : Type*} [CommRing R]
    [Nontrivial R] {f : ℕ → R} (hf : (Function.support f).Finite) :
    IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, f d) := by
  classical
  let S : Finset ℕ := hf.toFinset.filter (1 ≤ ·)
  let L : ℕ := S.lcm id
  have hL_ne : L ≠ 0 := by
    intro h0
    obtain ⟨x, hxS, hx0⟩ := Finset.lcm_eq_zero_iff.mp h0
    have hx1 : 1 ≤ x := (Finset.mem_filter.mp hxS).2
    dsimp only [id] at hx0
    omega
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  let g : ℕ → R := fun n ↦ ∑ m ∈ S, if m ∣ n then f m else 0
  have hg_per : Function.Periodic g L := fun n ↦ by
    dsimp only [g]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdvdL : m ∣ L := Finset.dvd_lcm hm
    have hdvd_iff : m ∣ n + L ↔ m ∣ n := Nat.dvd_add_left hdvdL
    simp [hdvd_iff]
  have hg_rec : IsEventuallyRecurrent g := IsEventuallyRecurrent.of_periodic hL_pos hg_per
  refine hg_rec.congr_of_forall_ge (N₀ := 1) fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  dsimp only [g]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset (fun m hm ↦ ?_) fun d hd hnot ↦ ?_
  · exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, hn0⟩
  · by_contra hfd
    apply hnot
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hfd, Nat.pos_of_mem_divisors hd⟩,
        Nat.dvd_of_mem_divisors hd⟩

private lemma periodic_add_mul_of_ge {α : Type*} {w : ℕ → α} {P N₀ : ℕ}
    (hw : ∀ n ≥ N₀, w (n + P) = w n) :
    ∀ (k : ℕ) {n : ℕ}, n ≥ N₀ → w (n + k * P) = w n := by
  intro k
  induction k with
  | zero =>
    intro n _
    simp
  | succ k ih =>
    intro n hn
    have hidx : n + (k + 1) * P = (n + k * P) + P := by ring
    rw [hidx, hw (n + k * P) (by omega), ih hn]

private lemma exists_eq_one_add_mul_of_modEq_one {q T : ℕ} (hq : 1 ≤ q) (hT : 0 < T)
    (hmod : q ≡ 1 [MOD T]) :
    ∃ u : ℕ, q = 1 + u * T := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hT) with hT1 | hT_gt1
  · refine ⟨q - 1, ?_⟩
    rw [← hT1]
    omega
  · refine ⟨q / T, ?_⟩
    have hrem : q % T = 1 := by
      change q % T = 1 % T at hmod
      rwa [Nat.mod_eq_of_lt hT_gt1] at hmod
    have hdiv := (Nat.div_add_mod q T).symm
    rw [hrem] at hdiv
    linarith [mul_comm T (q / T)]

private lemma false_of_finite_field_divisorSum_recurrence {k : Type*} [Field k] [Finite k]
    {r s N_b m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {c : Fin r → k} {d : Fin s → k}
    {η_bar b_bar : ℕ → k} (hc0 : c ⟨0, hr⟩ ≠ 0) (hS : b_bar m ≠ 0)
    (hdiv : ∀ n : ℕ, b_bar n = ∑ e ∈ n.divisors, η_bar e)
    (hη_rec : ∀ n ≥ 1, η_bar (n + r) = ∑ i : Fin r, c i * η_bar (n + i))
    (hb_rec : ∀ n ≥ N_b, b_bar (n + s) = ∑ j : Fin s, d j * b_bar (n + j)) :
    False := by
  obtain ⟨T_η, hT_η, hper_η⟩ := exists_pos_periodic_from_one_of_recurrence hr hc0 hη_rec
  obtain ⟨T_b, N₀, hT_b, hper_b⟩ := exists_pos_eventually_periodic_of_recurrence hb_rec
  let T : ℕ := T_η * T_b
  have hT_pos : 0 < T := mul_pos hT_η hT_b
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max m N₀) hT_pos.ne' (Nat.coprime_one_left T)
  have hqm : m < q := lt_of_le_of_lt (le_max_left m N₀) hq_gt
  have hqN₀ : N₀ < q := lt_of_le_of_lt (le_max_right m N₀) hq_gt
  have hndvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt hm hqm
  have hmq_ge : N₀ ≤ m * q := by nlinarith
  obtain ⟨u, hq_eq⟩ := exists_eq_one_add_mul_of_modEq_one hq_prime.one_le hT_pos hq_mod
  have hmq2_eq : m * q ^ 2 = m * q + (m * u * T_η + m * u ^ 2 * T_η ^ 2 * T_b) * T_b := by
    rw [hq_eq]
    dsimp only [T]
    ring
  have hb_bar_eq : b_bar (m * q ^ 2) = b_bar (m * q) :=
    hmq2_eq ▸ periodic_add_mul_of_ge hper_b _ hmq_ge
  have hdiff := sum_divisors_mul_prime_sq_sub_mul_prime η_bar hm hq_prime hndvd
  rw [← hdiv (m * q ^ 2), ← hdiv (m * q), hb_bar_eq, sub_self] at hdiff
  have hrhs : ∑ e ∈ m.divisors, η_bar (e * q ^ 2) = b_bar m := by
    rw [hdiv m]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heq2 : e * q ^ 2 = e + (e * (2 * u * T_b + u ^ 2 * T_η * T_b ^ 2)) * T_η := by
      rw [hq_eq]
      dsimp only [T]
      ring
    exact heq2 ▸ periodic_add_mul_of_ge hper_η _ he1
  exact hS (hrhs ▸ hdiff.symm)

end Helpers

section RigidityField

variable {K : Type*} [Field K]

/-- **Lambert-series arithmetic rigidity over an arbitrary field.** Let `γ : ℕ → K` be a sequence
over a field `K`. If both `γ` and its divisor-sum sequence `n ↦ ∑ d ∈ n.divisors, γ d` are
eventually linearly recurrent, then `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_isEventuallyRecurrent_divisorSum {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite := by
  classical
  obtain ⟨η, f, E_η, hr, hγ_eq, hη0, hf_fin, hc0, hη_rec⟩ :=
    hγ.exists_eq_add_zero_at_zero_of_ge_one
  suffices hη_fin : {n : ℕ | 1 ≤ n ∧ η n ≠ 0}.Finite by
    refine (hη_fin.union hf_fin).subset fun n hn ↦ ?_
    rcases hn with ⟨hn1, hγn⟩
    by_cases hfn : f n = 0
    · refine Set.mem_union_left _ ⟨hn1, ?_⟩
      rw [hγ_eq, Pi.add_apply, hfn, add_zero] at hγn
      exact hγn
    · exact Set.mem_union_right _ hfn
  have hb_f : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, f d) :=
    isEventuallyRecurrent_divisorSum_of_support_finite hf_fin
  let b' : ℕ → K := fun n ↦ ∑ d ∈ n.divisors, η d
  have hb'_eq : b' = (fun n ↦ ∑ d ∈ n.divisors, γ d) - (fun n ↦ ∑ d ∈ n.divisors, f d) := by
    ext n
    simp [b', hγ_eq, Finset.sum_add_distrib]
  have hb' : IsEventuallyRecurrent b' := hb'_eq ▸ hb.sub hb_f
  by_contra hη_inf
  have hex : ∃ n : ℕ, 1 ≤ n ∧ η n ≠ 0 := Set.Infinite.nonempty hη_inf
  let m : ℕ := Nat.find hex
  have hm_spec : 1 ≤ m ∧ η m ≠ 0 := Nat.find_spec hex
  have hm : 1 ≤ m := hm_spec.1
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let S_val : K := b' m
  have hS_eq : S_val = η m := by
    dsimp only [S_val, b']
    rw [Finset.sum_eq_single m]
    · intro d hd hdm
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdm_lt : d < m := lt_of_le_of_ne (Nat.divisor_le hd) hdm
      have hnot := Nat.find_min hex hdm_lt
      push Not at hnot
      exact hnot hd1
    · intro hnot
      exact (hnot (Nat.mem_divisors_self m hm0)).elim
  have hS_ne : S_val ≠ 0 := hS_eq ▸ hm_spec.2
  obtain ⟨E_b, _, N_b, _, hb'_rec⟩ := (isEventuallyRecurrent_iff b').mp hb'
  let G : Set K :=
    Set.range E_η.coeffs ∪ (η '' (Finset.Icc 1 E_η.order : Set ℕ)) ∪ Set.range E_b.coeffs
  have hG_fin : G.Finite :=
    ((Set.finite_range E_η.coeffs).union ((Finset.Icc 1 E_η.order).finite_toSet.image η)).union
      (Set.finite_range E_b.coeffs)
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ G
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite hG_fin
  have hc_mem : ∀ i : Fin E_η.order, E_η.coeffs i ∈ A := fun i ↦
    Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self i)))
  have hd_mem : ∀ j : Fin E_b.order, E_b.coeffs j ∈ A := fun j ↦
    Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self j))
  have hη_mem : ∀ n : ℕ, η n ∈ A := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hη0 ▸ A.zero_mem
      · by_cases hle : n ≤ E_η.order
        · refine Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ?_))
          exact ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩), rfl⟩
        · have hn_eq : n = (n - E_η.order) + E_η.order := by omega
          rw [hn_eq, hη_rec (n - E_η.order) (by omega)]
          exact A.sum_mem fun i _ ↦
            A.mul_mem (hc_mem i) (ih ((n - E_η.order) + i) (by have := i.isLt; omega))
  have hb'_mem : ∀ n : ℕ, b' n ∈ A := fun n ↦ A.sum_mem fun d _ ↦ hη_mem d
  let c0_A : A := ⟨E_η.coeffs ⟨0, hr⟩, hc_mem ⟨0, hr⟩⟩
  let S_A : A := ⟨S_val, hb'_mem m⟩
  have hs_ne : c0_A * S_A ≠ 0 :=
    fun h0 ↦ mul_ne_zero hc0 hS_ne (congrArg Subtype.val h0)
  obtain ⟨k, hk_field, hk_fin, φ, hφ_ne⟩ :=
    exists_ringHom_finite_field_map_ne_zero hs_ne
  let _ : Field k := hk_field
  let _ : Finite k := hk_fin
  rw [map_mul] at hφ_ne
  let η_A : ℕ → A := fun n ↦ ⟨η n, hη_mem n⟩
  let b_A : ℕ → A := fun n ↦ ⟨b' n, hb'_mem n⟩
  refine false_of_finite_field_divisorSum_recurrence (N_b := N_b) hr hm
    (c := fun i ↦ φ ⟨E_η.coeffs i, hc_mem i⟩) (d := fun j ↦ φ ⟨E_b.coeffs j, hd_mem j⟩)
    (η_bar := fun n ↦ φ (η_A n)) (b_bar := fun n ↦ φ (b_A n))
    (left_ne_zero_of_mul hφ_ne) (right_ne_zero_of_mul hφ_ne)
    (fun n ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hA : b_A n = ∑ d ∈ n.divisors, η_A d := by ext; simp [b_A, η_A, b']
    rw [hA, map_sum]
  · have hA : η_A (n + E_η.order) =
        ∑ i : Fin E_η.order, (⟨E_η.coeffs i, hc_mem i⟩ : A) * η_A (n + i) := by
      ext; simpa [η_A] using hη_rec n hn
    rw [hA, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul φ _ _
  · have hA : b_A (n + E_b.order) =
        ∑ j : Fin E_b.order, (⟨E_b.coeffs j, hd_mem j⟩ : A) * b_A (n + j) := by
      ext; simpa [b_A] using hb'_rec n hn
    rw [hA, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_mul φ _ _

/-- If both `γ : ℕ → K` and its divisor-sum sequence `n ↦ ∑ d ∈ n.divisors, γ d` over a field `K`
are eventually linearly recurrent, then `γ` has finite support. -/
theorem finite_support_of_isEventuallyRecurrent_divisorSum {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    (Function.support γ).Finite := by
  have hpos := finite_posSupport_of_isEventuallyRecurrent_divisorSum hγ hb
  refine (hpos.insert 0).subset fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨Nat.one_le_iff_ne_zero.mpr hn0, hn⟩

/-- If `γ, b : ℕ → K` over a field `K` are eventually linearly recurrent and
`b n = ∑ d ∈ n.divisors, γ d` for all `n ≥ 1`, then `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_eq_divisorSum {γ b : ℕ → K}
    (hb_eq : ∀ n ≥ 1, b n = ∑ d ∈ n.divisors, γ d)
    (hγ : IsEventuallyRecurrent γ) (hb : IsEventuallyRecurrent b) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_isEventuallyRecurrent_divisorSum hγ
    (hb.congr_of_forall_ge hb_eq)

end RigidityField

/-! ### 4. Specializations to complex sequences -/

/-- **Lambert-series arithmetic rigidity over `ℂ`.** If a complex sequence `γ : ℕ → ℂ` and its
divisor-sum sequence `n ↦ ∑ d ∈ n.divisors, γ d` are both eventually linearly recurrent, then
`{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_isEventuallyRecurrent_divisorSum_complex {γ : ℕ → ℂ}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_isEventuallyRecurrent_divisorSum hγ hb

/-- If a complex sequence `γ : ℕ → ℂ` and its divisor-sum sequence `n ↦ ∑ d ∈ n.divisors, γ d`
are both eventually linearly recurrent, then `γ` has finite support. -/
theorem finite_support_of_isEventuallyRecurrent_divisorSum_complex {γ : ℕ → ℂ}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    (Function.support γ).Finite :=
  finite_support_of_isEventuallyRecurrent_divisorSum hγ hb

/-- If complex sequences `γ, b : ℕ → ℂ` are eventually linearly recurrent and satisfy
`b n = ∑ d ∈ n.divisors, γ d` for all `n ≥ 1`, then `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_eq_divisorSum_complex {γ b : ℕ → ℂ}
    (hb_eq : ∀ n ≥ 1, b n = ∑ d ∈ n.divisors, γ d)
    (hγ : IsEventuallyRecurrent γ) (hb : IsEventuallyRecurrent b) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_eq_divisorSum hb_eq hγ hb

/-! ### 5. Generating-function rigidity for rational Lambert series -/

section GeneratingFunction

variable {K : Type*} [Field K]

/-- Over a field `K`, if both the positive-index ordinary generating function
`(PowerSeries.mk γ).properPart` and the formal Lambert series `lambertSeries γ` are
rational formal power series, then `(PowerSeries.mk γ).properPart` is the coercion of a
polynomial in `K[X]`. -/
theorem exists_coe_eq_properPart_of_lambertSeries_isRationalSeries {γ : ℕ → K}
    (hΓ : IsRationalSeries (PowerSeries.mk γ).properPart)
    (hL : IsRationalSeries (lambertSeries γ)) :
    ∃ P : K[X], (P : K⟦X⟧) = (PowerSeries.mk γ).properPart := by
  rw [exists_coe_eq_properPart_mk_iff_finite_posSupport]
  exact finite_posSupport_of_isEventuallyRecurrent_divisorSum
    ((isRationalSeries_properPart_mk_iff_isEventuallyRecurrent γ).mp hΓ)
    ((isRationalSeries_lambertSeries_iff_isEventuallyRecurrent γ).mp hL)

/-- Over a field `K`, if `(PowerSeries.mk γ).properPart` is rational, then
`lambertSeries γ` is rational if and only if `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem isRationalSeries_lambertSeries_iff_finite_of_properPart {γ : ℕ → K}
    (hΓ : IsRationalSeries (PowerSeries.mk γ).properPart) :
    IsRationalSeries (lambertSeries γ) ↔ {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  ⟨fun hL ↦ (exists_coe_eq_properPart_mk_iff_finite_posSupport γ).mp
      (exists_coe_eq_properPart_of_lambertSeries_isRationalSeries hΓ hL),
    isRationalSeries_lambertSeries_of_finite_posSupport⟩

/-- Over a field `K`, if `PowerSeries.mk γ` is rational, then `lambertSeries γ` is
rational if and only if `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem isRationalSeries_lambertSeries_iff_finite_posSupport {γ : ℕ → K}
    (hΓ : IsRationalSeries (PowerSeries.mk γ)) :
    IsRationalSeries (lambertSeries γ) ↔ {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  isRationalSeries_lambertSeries_iff_finite_of_properPart
    ((isRationalSeries_properPart_mk_iff γ).mpr hΓ)

end GeneratingFunction

/-- Over `ℂ`, if both the positive-index ordinary generating function
`(PowerSeries.mk γ).properPart` and the formal Lambert series `lambertSeries γ` are
rational formal power series, then `(PowerSeries.mk γ).properPart` is a polynomial. -/
theorem exists_coe_eq_properPart_of_lambertSeries_isRationalSeries_complex {γ : ℕ → ℂ}
    (hΓ : IsRationalSeries (PowerSeries.mk γ).properPart)
    (hL : IsRationalSeries (lambertSeries γ)) :
    ∃ P : ℂ[X], (P : ℂ⟦X⟧) = (PowerSeries.mk γ).properPart :=
  exists_coe_eq_properPart_of_lambertSeries_isRationalSeries hΓ hL

/-- Among complex sequences `γ : ℕ → ℂ` with rational positive-index ordinary generating function
`(PowerSeries.mk γ).properPart`, `lambertSeries γ` is rational if and only if
`{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem isRationalSeries_lambertSeries_iff_finite_of_properPart_complex {γ : ℕ → ℂ}
    (hΓ : IsRationalSeries (PowerSeries.mk γ).properPart) :
    IsRationalSeries (lambertSeries γ) ↔ {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  isRationalSeries_lambertSeries_iff_finite_of_properPart hΓ

/-- Among complex sequences `γ : ℕ → ℂ` with rational ordinary generating function
`PowerSeries.mk γ`, `lambertSeries γ` is rational if and only if
`{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem isRationalSeries_lambertSeries_iff_finite_posSupport_complex {γ : ℕ → ℂ}
    (hΓ : IsRationalSeries (PowerSeries.mk γ)) :
    IsRationalSeries (lambertSeries γ) ↔ {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  isRationalSeries_lambertSeries_iff_finite_posSupport hΓ

/-- Among complex sequences `γ : ℕ → ℂ` with rational ordinary generating function
`PowerSeries.mk γ`, `lambertSeries γ` is rational if and only if `γ` has finite
support. -/
theorem isRationalSeries_lambertSeries_iff_support_finite_complex {γ : ℕ → ℂ}
    (hΓ : IsRationalSeries (PowerSeries.mk γ)) :
    IsRationalSeries (lambertSeries γ) ↔ (Function.support γ).Finite := by
  rw [isRationalSeries_lambertSeries_iff_finite_posSupport_complex hΓ]
  refine ⟨fun hfin ↦ (hfin.insert 0).subset fun n hn ↦ ?_,
    fun hfin ↦ hfin.subset fun _ hn ↦ hn.2⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨Nat.one_le_iff_ne_zero.mpr hn0, hn⟩

/-! ### 6. Concrete positive and negative witnesses on `ℂ` -/

/-- The classical divisor-count Lambert series `∑_{n ≥ 1} X ^ n / (1 - X ^ n)` over `ℂ` is not a
rational formal power series. -/
theorem not_isRationalSeries_lambertSeries_one_complex :
    ¬ IsRationalSeries (lambertSeries (1 : ℕ → ℂ)) := by
  have hΓ : IsRationalSeries (PowerSeries.mk (1 : ℕ → ℂ)) :=
    (isRationalSeries_mk_iff_isEventuallyRecurrent_complex 1).mpr
      IsEventuallyRecurrent.one
  rw [isRationalSeries_lambertSeries_iff_finite_posSupport_complex hΓ]
  refine Set.Infinite.not_finite ?_
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun _ _ (h : _ + 1 = _ + 1) ↦ by omega) fun k ↦ ⟨by omega, one_ne_zero⟩

/-- Concrete non-vacuity witness on `ℂ`: for `γ 1 = 2`, `γ 2 = -1`, and `γ n = 0` otherwise, both
`(PowerSeries.mk γ).properPart` and `lambertSeries γ` are rational formal power series,
`(PowerSeries.mk γ).properPart` equals the polynomial `2 * X - X ^ 2`, and the divisor-sum
expansion `lambertSeries γ` has infinitely many nonzero coefficients. -/
theorem exists_isRationalSeries_lambertSeries_infinite_coeff_complex :
    let γ : ℕ → ℂ := fun n ↦ if n = 1 then 2 else if n = 2 then -1 else 0
    IsRationalSeries (PowerSeries.mk γ).properPart ∧
      IsRationalSeries (lambertSeries γ) ∧
      (((2 * Polynomial.X - Polynomial.X ^ 2 : ℂ[X]) : ℂ⟦X⟧) = (PowerSeries.mk γ).properPart) ∧
      {n : ℕ | PowerSeries.coeff n (lambertSeries γ) ≠ 0}.Infinite := by
  intro γ
  let P : ℂ[X] := 2 * Polynomial.X - Polynomial.X ^ 2
  have hP : (P : ℂ⟦X⟧) = (PowerSeries.mk γ).properPart := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_properPart, PowerSeries.coeff_mk]
    rcases n with _ | _ | _ | m
    · simp [P]
    · simp [P, γ]
    · simp [P, γ, Polynomial.coeff_X]
    · have h2 : m + 1 + 1 + 1 ≠ 2 := by omega
      simp [P, γ, h2, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hΓ : IsRationalSeries (PowerSeries.mk γ).properPart := hP ▸ isRationalSeries_coe P
  have hfin : {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
    (exists_coe_eq_properPart_mk_iff_finite_posSupport γ).mp ⟨P, hP⟩
  have hL : IsRationalSeries (lambertSeries γ) :=
    isRationalSeries_lambertSeries_of_finite_posSupport hfin
  refine ⟨hΓ, hL, hP, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega) fun k ↦ ?_
  rw [Set.mem_ofPred_eq, coeff_lambertSeries, Finset.sum_eq_single 1]
  · simp [γ]
  · intro d hd hd1
    have hd2 : d ≠ 2 := by
      rintro rfl
      have hdvd : 2 ∣ 2 * k + 1 := Nat.dvd_of_mem_divisors hd
      omega
    simp [γ, hd1, hd2]
  · intro hnot
    exact (hnot (Nat.one_mem_divisors.mpr (by omega))).elim

end Papers.arxiv_2604_25151

end

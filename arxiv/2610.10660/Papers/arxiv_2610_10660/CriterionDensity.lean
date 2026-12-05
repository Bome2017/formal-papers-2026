module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuda Ye, "Classification of the Orbits of
   Three Quadratic Collatz-type Maps", arXiv:2610.10660, https://arxiv.org/abs/2610.10660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_10660.Criterion

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Papers.arxiv_2610_10660.OddOrbit
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Sieve Density Zero for $Q_-$ and Obstructions for $Q_+$ and $S$

This module formalizes under standard Lean axioms the prime-factor divisibility criterion for
primes $p \equiv 7 \pmod 8$, the inclusion--exclusion sieve estimate, divergence of the reciprocal
sum over primes $p \equiv 7 \pmod 8$, the natural density $0$ of bounded initial values under
$Q_-$ without invoking Szalay's Diophantine classification, and the arithmetic obstructions
explaining why the divisibility criterion does not carry over to $Q_+$ and $S$ from
`arXiv:2610.10660`.

## Main declarations

* `Papers.arxiv_2610_10660.padicValNat_two_ordTwo_eq_zero_of_mod_eight_eq_seven`,
  `Papers.arxiv_2610_10660.qMinus_tendsto_atTop_of_prime_dvd_mod_eight_eq_seven`: primes
  $p \equiv 7 \pmod 8$ satisfy $v_2(\mathrm{ord}_p(2)) = 0$, forcing every multiple $x_0 \ge 1$
  to have an orbit under $Q_-$ tending to infinity.
* `Papers.arxiv_2610_10660.sieve_Icc_card_sub_mul_prod_le`,
  `Papers.arxiv_2610_10660.ncard_Icc_isBoundedOrbit_qMinus_le`: inclusion--exclusion sieve
  estimate on $\{1, \dots, X\}$ and resulting upper bound on bounded initial values.
* `Papers.arxiv_2610_10660.tendsto_sum_inv_primesMod_eight_seven_atTop`,
  `Papers.arxiv_2610_10660.qMinus_bounded_density_zero`,
  `Papers.arxiv_2610_10660.hasAsymptoticDensity_isBoundedOrbit_qMinus_zero`: divergence of
  $\sum_{p \equiv 7 \pmod 8} 1 / p$ and natural density $0$ of bounded initial values under $Q_-$.
* `Papers.arxiv_2610_10660.dvd_two_pow_ordTwo_sub_one`,
  `Papers.arxiv_2610_10660.oddPart_dvd_terminal_of_isBoundedOrbit_qPlus`,
  `Papers.arxiv_2610_10660.not_dvd_symMap_of_odd`: obstructions to carrying the divisibility
  criterion over to $Q_+$ and $S$.

## Source correspondence

* `main.tex`, Section 5 (`sec: criterion`, lines 430–442):
  - Primes $p \equiv 7 \pmod 8$ via Euler's criterion and supplementary quadratic reciprocity for
    $2$ (line 430).
  - Inclusion--exclusion sieve Equation `(10)` (`eq: sieve`), divergence of
    $\sum_{p \equiv 7 \pmod 8} 1 / p$, and natural density $0$ without Lemma 4 (lines 430–437).
  - Obstructions explaining why the criterion does not carry over to $Q_+$ and $S$ (line 439);
    line 441 discusses the proof-theoretic dependency of the classification of $Q_+$ on Beukers's
    elementary result via Scott--Styer.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

/-! ### Primes `p ≡ 7 (mod 8)` and unboundedness of multiples under `qMinus` -/

/-- For a prime `p ≡ 7 (mod 8)`, Euler's criterion and quadratic reciprocity give
`2 ^ ((p - 1) / 2) ≡ 1 [MOD p]`. -/
theorem two_pow_sub_one_div_two_modEq_one_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 7) : 2 ^ ((p - 1) / 2) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mpr (Or.inr hp8)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by decide) h
    omega
  have heul : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h2ne0).mp hsq
  have hdiv_eq : (p - 1) / 2 = p / 2 := by omega
  rw [hdiv_eq, Nat.ModEq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  exact heul

/-- For a prime `p ≡ 7 (mod 8)`, `padicValNat 2 (ordTwo p) = 0`. -/
theorem padicValNat_two_ordTwo_eq_zero_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 7) : padicValNat 2 (ordTwo p) = 0 := by
  have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
  have hhalf_pos : 1 ≤ (p - 1) / 2 := by omega
  have hdvd : ordTwo p ∣ (p - 1) / 2 :=
    ordTwo_dvd_of_modEq (two_pow_sub_one_div_two_modEq_one_of_mod_eight_eq_seven hp hp8)
  have hhalf_odd : Odd ((p - 1) / 2) := by
    rw [Nat.odd_iff]; omega
  exact padicValNat_two_of_odd (hhalf_odd.of_dvd_nat hdvd)

/-- No odd multiple `y` of a prime `p ≡ 7 (mod 8)` divides any `2 ^ m + 1` (`m ≥ 1`). -/
theorem not_dvd_two_pow_add_one_of_prime_mod_eight_eq_seven_dvd {y p : ℕ}
    (hy_odd : Odd y) (hp : p.Prime) (hp8 : p % 8 = 7) (hpy : p ∣ y)
    {m : ℕ} (hm : 1 ≤ m) : ¬ (y ∣ 2 ^ m + 1) := by
  intro hdvd
  have hy_pos : 0 < y := by rcases hy_odd with ⟨k, hk⟩; omega
  have hy1 : 1 < y := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hy_pos hpy)
  rcases (dvd_two_pow_add_one_iff_exists_padicValNat_ordTwo hy_odd hy1).mp ⟨m, hm, hdvd⟩ with
    ⟨s, hs, hval⟩
  have h0 := padicValNat_two_ordTwo_eq_zero_of_mod_eight_eq_seven hp hp8
  have hs0 := hval p hp hpy
  omega

/-- Every `x₀ ≥ 1` divisible by a prime `p ≡ 7 (mod 8)` has an orbit under `qMinus` tending to
infinity. -/
theorem qMinus_tendsto_atTop_of_prime_dvd_mod_eight_eq_seven {x₀ p : ℕ}
    (hx₀ : 1 ≤ x₀) (hp : p.Prime) (hp8 : p % 8 = 7) (hpx : p ∣ x₀) :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop := by
  let y := oddPart x₀
  have hy_odd : Odd y := odd_oddPart hx₀
  have hreach : qMinus^[padicValNat 2 x₀] x₀ = y := by
    have h := iterate_two_pow_mul_self (fun _ ↦ qMinus_of_even) (padicValNat 2 x₀) y
    rwa [two_pow_padicValNat_mul_oddPart] at h
  have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
  have hcop : Nat.Coprime p (2 ^ padicValNat 2 x₀) :=
    (Nat.coprime_two_right.mpr hp_odd).pow_right _
  have hpy : p ∣ y := by
    rw [← two_pow_padicValNat_mul_oddPart (n := x₀)] at hpx
    exact hcop.dvd_of_dvd_mul_left hpx
  have hy_pos : 0 < y := by rcases hy_odd with ⟨k, hk⟩; omega
  have hy1 : 1 < y := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hy_pos hpy)
  exact qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one hx₀ ⟨padicValNat 2 x₀, hreach⟩
    hy_odd hy1 (fun _ hm ↦ not_dvd_two_pow_add_one_of_prime_mod_eight_eq_seven_dvd hy_odd hp hp8
      hpy hm)

/-- Every `x₀ ≥ 1` divisible by a prime `p ≡ 7 (mod 8)` has an unbounded orbit under `qMinus`. -/
theorem not_isBoundedOrbit_qMinus_of_prime_dvd_mod_eight_eq_seven {x₀ p : ℕ}
    (hx₀ : 1 ≤ x₀) (hp : p.Prime) (hp8 : p % 8 = 7) (hpx : p ∣ x₀) :
    ¬ IsBoundedOrbit qMinus x₀ :=
  not_isBoundedOrbit_of_tendsto_atTop
    (qMinus_tendsto_atTop_of_prime_dvd_mod_eight_eq_seven hx₀ hp hp8 hpx)

/-! ### Inclusion–exclusion sieve and natural density zero -/

private lemma prod_one_sub_eq_sum_powerset {R : Type*} [CommRing R] (P : Finset ℕ) (f : ℕ → R) :
    ∏ p ∈ P, (1 - f p) = ∑ S ∈ P.powerset, (-1 : R) ^ S.card * ∏ p ∈ S, f p := by
  have hadd : (∏ p ∈ P, (-f p + 1)) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, -f p) * ∏ p ∈ P \ S, (1 : R) :=
    Finset.prod_add (fun p ↦ -f p) (fun _ ↦ (1 : R)) P
  simp only [Finset.prod_const_one, mul_one] at hadd
  rw [show (∏ p ∈ P, (1 - f p)) = ∏ p ∈ P, (-f p + 1) by
    exact Finset.prod_congr rfl fun p _ ↦ by ring, hadd]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_neg]

private lemma card_Icc_filter_dvd (X d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter (fun n ↦ d ∣ n)).card = X / d := by
  have himg : Finset.image (fun k ↦ k * d) (Finset.Icc 1 (X / d)) =
      (Finset.Icc 1 X).filter (fun n ↦ d ∣ n) := by
    ext n; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨k, ⟨hk1, hkd⟩, hkn⟩ ↦ hkn ▸
      ⟨⟨Nat.mul_pos hk1 hd, (Nat.le_div_iff_mul_le (by omega)).mp hkd⟩, dvd_mul_left d k⟩, ?_⟩
    rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; omega
    exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (mul_comm k d ▸ hnX)⟩, mul_comm k d⟩
  rw [← himg, Finset.card_image_of_injective _ (mul_left_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- Inclusion--exclusion sieve estimate: for any finite set `P` of primes and any `X : ℕ`,
the count of integers `n ∈ {1, ..., X}` divisible by no `p ∈ P` differs from
`X * ∏ p ∈ P, (1 - 1 / p)` by at most `2 ^ P.card`. -/
theorem sieve_Icc_card_sub_mul_prod_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) :
    |(((Finset.Icc 1 X).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) -
        (X : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤ (2 : ℝ) ^ P.card := by
  classical
  let ind (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
  have hind_prod : ∀ n : ℕ, ∏ p ∈ P, (1 - ind n p) =
      if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0 := fun n ↦ by
    split_ifs with hn
    · exact Finset.prod_eq_one fun p hp ↦ by simp [ind, hn p hp]
    · push Not at hn; rcases hn with ⟨p, hp, hpn⟩
      exact Finset.prod_eq_zero hp (by simp [ind, hpn])
  have hcard_eq :
      (((Finset.Icc 1 X).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) =
        ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((X / ∏ p ∈ S, p : ℕ) : ℝ) := by
    have h1 : (((Finset.Icc 1 X).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, ∏ p ∈ P, (1 - ind n p) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hind_prod n]; split_ifs <;> simp
    have h2 : (∑ n ∈ Finset.Icc 1 X, ∏ p ∈ P, (1 - ind n p)) =
        ∑ n ∈ Finset.Icc 1 X, ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, ind n p :=
      Finset.sum_congr rfl fun n _ ↦ prod_one_sub_eq_sum_powerset P (ind n)
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS_primes : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hS hp)
    have hprod_ind : ∀ n : ℕ, ∏ p ∈ S, ind n p = if (∏ p ∈ S, p) ∣ n then (1 : ℝ) else 0 := by
      intro n; split_ifs with hd
      · exact Finset.prod_eq_one fun p hp ↦ by
          simp [ind, dvd_trans (Finset.dvd_prod_of_mem _ hp) hd]
      · have hex : ∃ p ∈ S, ¬ p ∣ n := by
          by_contra hall; push Not at hall
          exact hd (Finset.prod_primes_dvd n (fun p hp ↦ Nat.prime_iff.mp (hS_primes p hp)) hall)
        rcases hex with ⟨p, hp, hpn⟩; exact Finset.prod_eq_zero hp (by simp [ind, hpn])
    rw [← Finset.mul_sum]; congr 1
    have hd1 : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp ↦ (hS_primes p hp).one_lt.le
    calc (∑ n ∈ Finset.Icc 1 X, ∏ p ∈ S, ind n p)
        = ∑ n ∈ Finset.Icc 1 X, if (∏ p ∈ S, p) ∣ n then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun n _ ↦ hprod_ind n
      _ = (((Finset.Icc 1 X).filter (fun n ↦ (∏ p ∈ S, p) ∣ n)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]; simp
      _ = ((X / ∏ p ∈ S, p : ℕ) : ℝ) := by rw [card_Icc_filter_dvd X _ hd1]
  have hmain_eq : (X : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((X : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
    rw [prod_one_sub_eq_sum_powerset P (fun p ↦ 1 / (p : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]; ring
  rw [hcard_eq, hmain_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ S ∈ P.powerset,
      |(-1 : ℝ) ^ S.card * ((X / ∏ p ∈ S, p : ℕ) : ℝ) -
        (-1 : ℝ) ^ S.card * ((X : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))| ≤ 1 := fun S hS ↦ by
    have hS_primes : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hS hp)
    let d := ∏ p ∈ S, p
    have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp ↦ (hS_primes p hp).one_lt.le
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv_eq : (X : ℝ) = (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod X d).symm
    have hrem_lt : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd1
    have hdiff_abs : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
      have heq : ((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ) = -(((X % d : ℕ) : ℝ) / (d : ℝ)) := by
        rw [hdiv_eq]; field_simp [hdp.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdp.le)]
      exact (div_le_one hdp).mpr hrem_lt.le
    have hfac : (-1 : ℝ) ^ S.card * ((X / d : ℕ) : ℝ) -
          (-1 : ℝ) ^ S.card * ((X : ℝ) / (d : ℝ)) =
        (-1 : ℝ) ^ S.card * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) := by ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hdiff_abs
  calc |∑ S ∈ P.powerset, ((-1 : ℝ) ^ S.card * ((X / ∏ p ∈ S, p : ℕ) : ℝ) -
          (-1 : ℝ) ^ S.card * ((X : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)))|
      ≤ ∑ S ∈ P.powerset, |(-1 : ℝ) ^ S.card * ((X / ∏ p ∈ S, p : ℕ) : ℝ) -
          (-1 : ℝ) ^ S.card * ((X : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ P.powerset, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ P.card := by simp [Finset.card_powerset]

/-- Sieve upper bound on bounded initial values in `{1, ..., X}`: for any finite set `P` of primes
`p ≡ 7 (mod 8)` and any `X : ℕ`, the number of `x₀ ∈ {1, ..., X}` with a bounded orbit under
`qMinus` is at most `X * ∏ p ∈ P, (1 - 1 / p) + 2 ^ P.card`. -/
theorem ncard_Icc_isBoundedOrbit_qMinus_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 8 = 7) (X : ℕ) :
    ({x₀ : ℕ | 1 ≤ x₀ ∧ x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) ≤
      (X : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) + (2 : ℝ) ^ P.card := by
  classical
  have hncard : ({x₀ : ℕ | 1 ≤ x₀ ∧ x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard =
      ((Finset.Icc 1 X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp [and_assoc]
  have hsub : (Finset.Icc 1 X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀) ⊆
      (Finset.Icc 1 X).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n) := fun x₀ hx₀ ↦ by
    rcases Finset.mem_filter.mp hx₀ with ⟨hxX, hbdd⟩
    rcases Finset.mem_Icc.mp hxX with ⟨hx1, _⟩
    exact Finset.mem_filter.mpr ⟨hxX, fun p hp hpx ↦
      not_isBoundedOrbit_qMinus_of_prime_dvd_mod_eight_eq_seven hx1 (hP p hp).1 (hP p hp).2
        hpx hbdd⟩
  have hle : (((Finset.Icc 1 X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsieve := sieve_Icc_card_sub_mul_prod_le P (fun p hp ↦ (hP p hp).1) X
  have hsieve_upper := sub_le_iff_le_add'.mp (abs_le.mp hsieve).2
  rw [hncard]; linarith

/-- Divergence of the reciprocal sum over primes `p ≡ 7 (mod 8)`. -/
theorem tendsto_sum_inv_primesMod_eight_seven_atTop :
    Filter.Tendsto
      (fun B : ℕ ↦ ∑ p ∈ (Nat.primesLE B).filter (fun p ↦ p % 8 = 7), (p : ℝ)⁻¹)
      Filter.atTop Filter.atTop := by
  classical
  let a : ZMod 8 := (7 : ℕ)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime 7 8).mpr (by decide)
  have ha' : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩
  let S₇ : ℕ → ℝ := fun B ↦ ∑ p ∈ (Nat.primesLE B).filter (fun p ↦ p % 8 = 7), (p : ℝ)⁻¹
  have hsum_id : ∀ B : ℕ, (Nat.totient 8 : ℝ) * S₇ B =
      (∑ p ∈ (Nat.primesLE B).filter (fun p ↦ p ∉ (8 : ℕ).primeFactors), (p : ℝ)⁻¹) +
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 8),
          χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ)).re := fun B ↦ by
    have hC : ((Nat.totient 8 : ℕ) : ℂ) * (S₇ B : ℂ) =
        ∑ χ : DirichletCharacter ℂ 8, χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ) := by
      have hLHS : ((Nat.totient 8 : ℕ) : ℂ) * (S₇ B : ℂ) =
          ∑ p ∈ Nat.primesLE B,
            (if a = (p : ZMod 8) then ((Nat.totient 8 : ℕ) : ℂ) else 0) / (p : ℂ) := by
        dsimp [S₇]; push_cast; rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hiff : p % 8 = 7 ↔ a = (p : ZMod 8) := by
          rw [eq_comm, show a = ((7 : ℕ) : ZMod 8) from rfl, ZMod.natCast_eq_natCast_iff']
        by_cases hp8 : p % 8 = 7
        · simp only [hp8, ↓reduceIte, hiff.mp hp8, div_eq_mul_inv]
        · simp only [hp8, ↓reduceIte, mt hiff.mpr hp8, zero_div]
      rw [hLHS]
      calc (∑ p ∈ Nat.primesLE B,
            (if a = (p : ZMod 8) then ((Nat.totient 8 : ℕ) : ℂ) else 0) / (p : ℂ))
          = ∑ p ∈ Nat.primesLE B,
              (∑ χ : DirichletCharacter ℂ 8, χ a⁻¹ * χ (p : ZMod 8)) / (p : ℂ) :=
              Finset.sum_congr rfl fun p _ ↦ by
                rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (p : ZMod 8)]
        _ = ∑ p ∈ Nat.primesLE B, ∑ χ : DirichletCharacter ℂ 8, χ a⁻¹ * (χ p / (p : ℂ)) :=
              Finset.sum_congr rfl fun p _ ↦ by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ χ : DirichletCharacter ℂ 8, χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
    have hsplit : (∑ χ : DirichletCharacter ℂ 8, χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ)) =
        (∑ p ∈ Nat.primesLE B, (1 : DirichletCharacter ℂ 8) p / (p : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 8),
            χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ 8)),
        MulChar.one_apply ha', one_mul]
    have htriv : (∑ p ∈ Nat.primesLE B, (1 : DirichletCharacter ℂ 8) p / (p : ℂ)) =
        ((∑ p ∈ (Nat.primesLE B).filter (fun p ↦ p ∉ (8 : ℕ).primeFactors), (p : ℝ)⁻¹ : ℝ) :
          ℂ) := by
      push_cast; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp := Nat.prime_of_mem_primesLE hp
      by_cases hpf : p ∈ (8 : ℕ).primeFactors
      · have hnot : ¬ IsUnit (p : ZMod 8) := by
          rw [ZMod.isUnit_prime_iff_not_dvd hpp, not_not]; exact Nat.dvd_of_mem_primeFactors hpf
        simp [hpf, MulChar.map_nonunit _ hnot]
      · have hunit : IsUnit (p : ZMod 8) := (ZMod.isUnit_prime_iff_not_dvd hpp).mpr fun hd ↦
          hpf (Nat.mem_primeFactors.mpr ⟨hpp, hd, by decide⟩)
        simp [hpf, MulChar.one_apply hunit, one_div]
    have hre := congrArg Complex.re hC
    rw [hsplit, htriv, Complex.add_re, Complex.ofReal_re] at hre
    simpa [← Complex.ofReal_natCast, Complex.ofReal_re] using hre
  have h1 : Filter.Tendsto
      (fun B : ℕ ↦ ∑ p ∈ (Nat.primesLE B).filter (fun p ↦ p ∉ (8 : ℕ).primeFactors), (p : ℝ)⁻¹)
      Filter.atTop Filter.atTop :=
    Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop (8 : ℕ).primeFactors
  have h2_exists : ∃ L : ℝ, Filter.Tendsto
      (fun B : ℕ ↦ (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 8),
        χ a⁻¹ * ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ)).re) Filter.atTop (nhds L) := by
    have hχ_lim : ∀ χ : DirichletCharacter ℂ 8, χ ∈ Finset.univ.erase 1 →
        ∃ ℓ : ℂ, Filter.Tendsto (fun B : ℕ ↦ ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ))
          Filter.atTop (nhds ℓ) := fun χ hχ ↦ by
      rcases DirichletCharacter.exists_tendsto_sum_primesLE_div χ
        (Finset.ne_of_mem_erase hχ) with ⟨ℓ, hℓ, _⟩
      exact ⟨ℓ, hℓ⟩
    choose ℓ hℓ using hχ_lim
    refine ⟨(∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 8),
      if hχ : χ ∈ Finset.univ.erase 1 then χ a⁻¹ * ℓ χ hχ else 0).re,
      (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun χ hχ ↦ ?_)⟩
    simp only [hχ, ↓reduceDIte]; exact (hℓ χ hχ).const_mul _
  rcases h2_exists with ⟨L, hL⟩
  have hadd : Filter.Tendsto (fun B : ℕ ↦ (Nat.totient 8 : ℝ) * S₇ B)
      Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_atTop.mpr fun C ↦ ?_).congr (fun B ↦ (hsum_id B).symm)
    have hEv := ((tendsto_order.mp hL).1 (L - 1) (by linarith)).mono fun _ h ↦ h.le
    filter_upwards [Filter.tendsto_atTop.mp h1 (C - L + 1), hEv] with B hB1 hB2
    linarith
  have htot : (0 : ℝ) < Nat.totient 8 := by norm_num [show Nat.totient 8 = 4 by decide]
  refine (hadd.atTop_div_const htot).congr fun B ↦ ?_
  dsimp [S₇]; field_simp [htot.ne']

/-- For every `ε > 0`, there exists a finite set `P` of primes `p ≡ 7 (mod 8)` such that
`∏ p ∈ P, (1 - 1 / p) < ε`. -/
theorem exists_primes_mod_eight_eq_seven_prod_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 8 = 7) ∧
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) < ε := by
  rcases (Filter.tendsto_atTop.mp tendsto_sum_inv_primesMod_eight_seven_atTop (1 / ε)).exists with
    ⟨B, hB⟩
  let P := (Nat.primesLE B).filter (fun p ↦ p % 8 = 7)
  change 1 / ε ≤ ∑ p ∈ P, (p : ℝ)⁻¹ at hB
  refine ⟨P, fun p hp ↦ ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1,
    (Finset.mem_filter.mp hp).2⟩, ?_⟩
  have hprod_le : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Real.exp (- ∑ p ∈ P, (p : ℝ)⁻¹) := by
    calc ∏ p ∈ P, (1 - 1 / (p : ℝ))
        ≤ ∏ p ∈ P, Real.exp (-(p : ℝ)⁻¹) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun _ _ ↦ by
            rw [one_div]; exact Real.one_sub_le_exp_neg _)
          have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
      _ = Real.exp (- ∑ p ∈ P, (p : ℝ)⁻¹) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hexp_ge : 1 + 1 / ε ≤ Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  refine lt_of_le_of_lt hprod_le ?_
  rw [Real.exp_neg]
  calc (Real.exp (∑ p ∈ P, (p : ℝ)⁻¹))⁻¹
      ≤ (1 + 1 / ε)⁻¹ := inv_anti₀ (by positivity) hexp_ge
    _ < (1 / ε)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
    _ = ε := by simp

/-- Elementary density zero (without Szalay's theorem): the initial values in `{0, 1, ..., X}`
with a bounded orbit under `qMinus` have natural density `0`. -/
theorem qMinus_bounded_density_zero :
    Filter.Tendsto
      (fun X : ℕ ↦ ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases exists_primes_mod_eight_eq_seven_prod_lt (by positivity : 0 < ε / 2) with
    ⟨P, hP_spec, hP_lt⟩
  refine ⟨max 1 (Nat.ceil ((1 + (2 : ℝ) ^ P.card) / (ε / 2)) + 1), fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hncard_le : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard ≤
      1 + ({x₀ : ℕ | 1 ≤ x₀ ∧ x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard := by
    have h1 : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard =
        ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
    have h2 : ({x₀ : ℕ | 1 ≤ x₀ ∧ x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard =
        ((Finset.Icc 1 X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp [and_assoc]
    have hsub : (Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀) ⊆
        insert 0 ((Finset.Icc 1 X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)) := fun x₀ hx₀ ↦ by
      rcases Finset.mem_filter.mp hx₀ with ⟨hxX, hbdd⟩
      rcases eq_or_ne x₀ 0 with rfl | hx0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Finset.mem_Iic.mp hxX⟩, hbdd⟩)
    rw [h1, h2]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |> le_trans <| by omega)
  have hsieve := ncard_Icc_isBoundedOrbit_qMinus_le P hP_spec X
  have hnum_le : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) ≤
      (X : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) + (1 + (2 : ℝ) ^ P.card) := by
    have hcast : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) ≤
        1 + ({x₀ : ℕ | 1 ≤ x₀ ∧ x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) := by
      exact_mod_cast hncard_le
    linarith
  have hX_big : (1 + (2 : ℝ) ^ P.card) / (ε / 2) < X := by
    have hce := Nat.le_ceil ((1 + (2 : ℝ) ^ P.card) / (ε / 2))
    have hler : (Nat.ceil ((1 + (2 : ℝ) ^ P.card) / (ε / 2)) : ℝ) + 1 ≤ X := by
      exact_mod_cast le_trans (le_max_right _ _) hX
    linarith
  have herr_lt : (1 + (2 : ℝ) ^ P.card) / (X : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hX_pos]; rw [div_lt_iff₀ (by positivity : 0 < ε / 2)] at hX_big; linarith
  have hratio_le : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) / (X : ℝ) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) + (1 + (2 : ℝ) ^ P.card) / (X : ℝ) := by
    rw [div_le_iff₀ hX_pos, add_mul, div_mul_cancel₀ _ hX_pos.ne']; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  linarith

/-- Empirical-density (`{0, ..., X - 1}`) version of natural density zero for bounded orbits under
`qMinus`, proved without Szalay's theorem. -/
theorem qMinus_bounded_range_density_zero :
    Filter.Tendsto
      (fun X : ℕ ↦ ({x₀ : ℕ | x₀ < X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  refine squeeze_zero (fun X ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun X ↦ ?_) qMinus_bounded_density_zero
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have h1 : ({x₀ : ℕ | x₀ < X ∧ IsBoundedOrbit qMinus x₀}).ncard =
      ((Finset.range X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
  have h2 : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard =
      ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
  rw [h1, h2]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).le,
      (Finset.mem_filter.mp hx).2⟩

/-- Canonical asymptotic density zero: the set of initial values with a bounded orbit under
`qMinus` has asymptotic density `0` (proved without Szalay's theorem). -/
theorem hasAsymptoticDensity_isBoundedOrbit_qMinus_zero :
    ProbabilityTheory.HasAsymptoticDensity {x₀ : ℕ | IsBoundedOrbit qMinus x₀} 0 := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  refine qMinus_bounded_range_density_zero.congr fun X ↦ ?_
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  congr 2; rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp

/-! ### Why the criterion does not carry over to `qPlus` and `symMap` -/

/-- Every odd `y > 1` divides `2 ^ ordTwo y - 1` with `1 ≤ ordTwo y`, so the `qPlus` analogue of
the non-divisibility hypothesis is vacuously empty. -/
theorem dvd_two_pow_ordTwo_sub_one {y : ℕ} (hy_odd : Odd y) (hy1 : 1 < y) :
    1 ≤ ordTwo y ∧ y ∣ 2 ^ ordTwo y - 1 :=
  ⟨one_le_ordTwo hy_odd hy1, (Nat.modEq_iff_dvd' (Nat.one_le_pow (ordTwo y) 2 (by decide))).mp
    (two_pow_ordTwo_modEq_one hy_odd hy1).symm⟩

/-- There is no odd `y > 1` dividing none of the numbers `2 ^ m - 1` (`m ≥ 1`). -/
theorem not_exists_odd_not_dvd_two_pow_sub_one :
    ¬ ∃ y : ℕ, Odd y ∧ 1 < y ∧ ∀ m : ℕ, 1 ≤ m → ¬ (y ∣ 2 ^ m - 1) := fun ⟨y, hy_odd, hy1, hndvd⟩ ↦
  let ⟨hm1, hdvd⟩ := dvd_two_pow_ordTwo_sub_one hy_odd hy1
  hndvd (ordTwo y) hm1 hdvd

/-- Under `qPlus`, every bounded orbit of `x₀ ≥ 1` with `1 < oddPart x₀` reaches a terminal
number `2 ^ m - 1` divisible by `oddPart x₀`. -/
theorem oddPart_dvd_terminal_of_isBoundedOrbit_qPlus {x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hq : 1 < oddPart x₀) (hbdd : IsBoundedOrbit qPlus x₀) :
    ∃ m : ℕ, 1 ≤ m ∧ oddPart x₀ ∣ 2 ^ m - 1 := by
  rcases (isBoundedOrbit_qPlus_iff_exists_terminal hx₀ hq).mp hbdd with ⟨i, _, ht⟩
  rw [isTerminalPlus_def] at ht; rcases ht with ⟨m, hm, heq⟩
  exact ⟨m, hm, heq ▸ oddPart_dvd_qPlus_iterate hx₀ i⟩

/-- For every odd `y`, `y` is coprime to `(y - 1) / 2`. -/
theorem coprime_sub_one_div_two_of_odd {y : ℕ} (hy : Odd y) : Nat.Coprime y ((y - 1) / 2) := by
  rcases hy with ⟨k, rfl⟩; rw [show (2 * k + 1 - 1) / 2 = k by omega]; simp

/-- For every odd `y`, `y` is coprime to `(y + 1) / 2`. -/
theorem coprime_add_one_div_two_of_odd {y : ℕ} (hy : Odd y) : Nat.Coprime y ((y + 1) / 2) := by
  rcases hy with ⟨k, rfl⟩
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
    Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp ?_
  have h1 := Nat.gcd_dvd_left (2 * (k + 1) - 1) (k + 1)
  have h3 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * (k + 1) - 1) (k + 1)) 2
  have h4 := Nat.dvd_sub h3 h1
  rwa [show 2 * (k + 1) - (2 * (k + 1) - 1) = 1 by omega] at h4

/-- For every odd `y`, `y` is coprime to `symMap y`. -/
theorem coprime_symMap_of_odd {y : ℕ} (hy : Odd y) : Nat.Coprime y (symMap y) := by
  rw [symMap_of_odd_eq_mul hy]
  exact (coprime_sub_one_div_two_of_odd hy).mul_right (coprime_add_one_div_two_of_odd hy)

/-- For every odd `y > 1`, `y` does not divide `symMap y`. -/
theorem not_dvd_symMap_of_odd {y : ℕ} (hy : Odd y) (hy1 : 1 < y) : ¬ (y ∣ symMap y) := by
  intro hdvd
  have hg := Nat.dvd_gcd dvd_rfl hdvd
  rw [(coprime_symMap_of_odd hy).gcd_eq_one] at hg
  have := Nat.le_of_dvd (by decide) hg; omega

end Papers.arxiv_2610_10660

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

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_10660.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_10660.OddOrbit

/-!
# Divisibility Criterion for Unbounded Orbits of $Q_-$

This module formalizes under standard Lean axioms an elementary divisibility criterion for
unbounded orbits under $Q_-$ and its local $2$-adic characterization, together with elementary
proofs (without invoking Szalay's Diophantine classification) of Sedaghat's conjectures on
unbounded orbits of $Q_-$ from `arXiv:2610.10660`.

## Main declarations

* `Papers.arxiv_2610_10660.ordTwo`, `Papers.arxiv_2610_10660.ordTwo_def`,
  `Papers.arxiv_2610_10660.isLeast_ordTwo`: multiplicative order $\mathrm{ord}_n(2)$ modulo $n$,
  ground evaluations, and least-positive-exponent characterization for odd $n > 1$.
* `Papers.arxiv_2610_10660.qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one`: if an orbit
  under $Q_-$ contains an odd term $y > 1$ dividing no $2^m + 1$ ($m \ge 1$), then the orbit tends
  to infinity.
* `Papers.arxiv_2610_10660.prime_pow_dvd_two_pow_add_one_iff_padicValNat`,
  `Papers.arxiv_2610_10660.padicValNat_two_ordTwo_prime_pow`,
  `Papers.arxiv_2610_10660.dvd_two_pow_add_one_iff_exists_padicValNat_ordTwo`: local $2$-adic
  valuation criterion for $p^e \mid 2^m + 1$, lifting invariance
  $v_2(\mathrm{ord}_{p^e}(2)) = v_2(\mathrm{ord}_p(2))$, and characterization of odd $y > 1$
  dividing some $2^m + 1$.
* `Papers.arxiv_2610_10660.qMinus_tendsto_atTop_of_contains_two_pow_sub_one_elementary`,
  `Papers.arxiv_2610_10660.qMinus_seven_tendsto_atTop`,
  `Papers.arxiv_2610_10660.exists_unbounded_orbit_qMinus`: elementary proofs of Sedaghat's
  conjectures for $Q_-$ without Szalay's theorem.

## Source correspondence

* `main.tex`, Section 5 (`sec: criterion`, lines 393–428):
  - Multiplicative order $\mathrm{ord}_n(2)$ (lines 396–397).
  - Theorem 4 (`thm: criterion`, lines 398–426) and Equation `(9)` (`eq: local condition`,
    lines 415–418).
  - Elementary proofs of Sedaghat's Conjectures 3 and 4 without Lemma 4 (line 428), and boundary
    behavior for $m \in \{1, 2\}$ (line 391).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

/-! ### Multiplicative order of `2` modulo odd `n > 1` -/

/-- Multiplicative order of `2` modulo `n`, defined as `orderOf (2 : ZMod n)`. -/
noncomputable def ordTwo (n : ℕ) : ℕ := orderOf (2 : ZMod n)

/-- Unfolding equation for `ordTwo`. -/
theorem ordTwo_def (n : ℕ) : ordTwo n = orderOf (2 : ZMod n) := by rfl

private theorem isUnit_two_zmod {n : ℕ} (hn : Odd n) : IsUnit (2 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left

/-- Divisibility characterization of `ordTwo n`: `ordTwo n ∣ d ↔ 2 ^ d ≡ 1 [MOD n]`. -/
theorem ordTwo_dvd_iff_modEq {n d : ℕ} : ordTwo n ∣ d ↔ 2 ^ d ≡ 1 [MOD n] := by
  rw [ordTwo_def, orderOf_dvd_iff_pow_eq_one, Nat.ModEq, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- For odd `n > 1`, `(2 : ZMod n)` has finite positive order `1 ≤ ordTwo n`. -/
theorem one_le_ordTwo {n : ℕ} (hn : Odd n) (hn1 : 1 < n) : 1 ≤ ordTwo n := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn1)⟩
  have hpos : 0 < orderOf (isUnit_two_zmod hn).unit := orderOf_pos _
  rwa [← orderOf_units] at hpos

/-- For odd `n > 1`, `2 ^ ordTwo n ≡ 1 [MOD n]`. -/
theorem two_pow_ordTwo_modEq_one {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    2 ^ ordTwo n ≡ 1 [MOD n] := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn1)⟩
  have hu := pow_orderOf_eq_one (isUnit_two_zmod hn).unit
  have hcast : ((2 ^ ordTwo n : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ordTwo_def]
    calc (2 : ZMod n) ^ orderOf (2 : ZMod n)
        = ((isUnit_two_zmod hn).unit : ZMod n) ^ orderOf (isUnit_two_zmod hn).unit := by
            rw [← orderOf_units]; rfl
      _ = (((isUnit_two_zmod hn).unit ^ orderOf (isUnit_two_zmod hn).unit : (ZMod n)ˣ) :
            ZMod n) := by rw [Units.val_pow_eq_pow_val]
      _ = 1 := by rw [hu, Units.val_one]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hval

/-- If `2 ^ d ≡ 1 [MOD n]`, then `ordTwo n ∣ d`. -/
theorem ordTwo_dvd_of_modEq {n d : ℕ} (hmod : 2 ^ d ≡ 1 [MOD n]) : ordTwo n ∣ d :=
  ordTwo_dvd_iff_modEq.mpr hmod

/-- Least-positive characterization of `ordTwo n` for odd `n > 1`. -/
theorem isLeast_ordTwo {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    IsLeast {d : ℕ | 1 ≤ d ∧ 2 ^ d ≡ 1 [MOD n]} (ordTwo n) :=
  ⟨⟨one_le_ordTwo hn hn1, two_pow_ordTwo_modEq_one hn hn1⟩, fun _ ⟨hd1, hmod⟩ ↦
    Nat.le_of_dvd hd1 (ordTwo_dvd_of_modEq hmod)⟩

private lemma ordTwo_eq_of_modEq {n k : ℕ} (hn : Odd n) (hn1 : 1 < n) (hk : 1 ≤ k)
    (hmod : 2 ^ k ≡ 1 [MOD n]) (hmin : ∀ d ∈ Finset.Icc 1 (k - 1), ¬ (2 ^ d ≡ 1 [MOD n])) :
    ordTwo n = k := by
  have h1 : 1 ≤ ordTwo n := one_le_ordTwo hn hn1
  have hle : ordTwo n ≤ k := Nat.le_of_dvd hk (ordTwo_dvd_of_modEq hmod)
  by_contra hne
  exact hmin (ordTwo n) (Finset.mem_Icc.mpr ⟨h1, by omega⟩) (two_pow_ordTwo_modEq_one hn hn1)

/-- Evaluation of `ordTwo` at `0`. -/
@[simp, grind =] theorem ordTwo_zero : ordTwo 0 = 0 := by
  have h : 2 ^ ordTwo 0 ≡ 1 [MOD 0] := ordTwo_dvd_iff_modEq.mp dvd_rfl
  rw [Nat.ModEq, Nat.mod_zero, Nat.mod_zero] at h
  by_contra hne
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ ordTwo 0 by omega)
  omega

/-- Evaluation of `ordTwo` at `1`. -/
@[simp, grind =] theorem ordTwo_one : ordTwo 1 = 1 := by
  rw [ordTwo_def, Subsingleton.elim (2 : ZMod 1) 1, orderOf_one]

/-- Evaluation of `ordTwo` at `2`. -/
@[simp, grind =] theorem ordTwo_two : ordTwo 2 = 0 := by
  have h : 2 ^ ordTwo 2 ≡ 1 [MOD 2] := ordTwo_dvd_iff_modEq.mp dvd_rfl
  by_contra hne
  rw [show ordTwo 2 = (ordTwo 2 - 1) + 1 by omega, Nat.pow_succ', Nat.ModEq,
    Nat.mul_mod_right] at h
  omega

/-- Evaluation of `ordTwo` at `3`. -/
@[simp, grind =] theorem ordTwo_three : ordTwo 3 = 2 :=
  ordTwo_eq_of_modEq (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Evaluation of `ordTwo` at `5`. -/
@[simp, grind =] theorem ordTwo_five : ordTwo 5 = 4 :=
  ordTwo_eq_of_modEq (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Evaluation of `ordTwo` at `7`. -/
@[simp, grind =] theorem ordTwo_seven : ordTwo 7 = 3 :=
  ordTwo_eq_of_modEq (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For odd `n > 1`, `2 ≤ ordTwo n` (since `2 ^ 1 ≢ 1 [MOD n]`). -/
theorem two_le_ordTwo {n : ℕ} (hn : Odd n) (hn1 : 1 < n) : 2 ≤ ordTwo n := by
  have h1 := one_le_ordTwo hn hn1
  have hne : ordTwo n ≠ 1 := fun heq ↦ by
    have hmod := two_pow_ordTwo_modEq_one hn hn1
    rw [heq, pow_one] at hmod
    have := Nat.le_of_dvd (by decide) ((Nat.modEq_iff_dvd' (by decide)).mp hmod.symm)
    omega
  omega

/-- For odd `n`, `ordTwo n ∣ n.totient`. -/
theorem ordTwo_dvd_totient {n : ℕ} (hn : Odd n) : ordTwo n ∣ n.totient :=
  ordTwo_dvd_iff_modEq.mpr (Nat.ModEq.pow_totient hn.coprime_two_left)

/-- For an odd prime `p`, `ordTwo p ∣ p - 1`. -/
theorem ordTwo_dvd_prime_sub_one {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : ordTwo p ∣ p - 1 := by
  simpa [Nat.totient_prime hp] using ordTwo_dvd_totient hp_odd

/-! ### Divisibility criterion for `qMinus` and local `2`-adic condition -/

private lemma one_lt_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 1 < p ^ e :=
  Nat.one_lt_pow (by omega) hp.one_lt

private theorem qMinus_iterate_zero (k : ℕ) : qMinus^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, qMinus_zero]

private theorem qMinus_pow_two_iterate_eq (l i : ℕ) :
    (i < l ∧ qMinus^[i] (2 ^ l) = 2 ^ (l - i)) ∨
      (i = l ∧ qMinus^[i] (2 ^ l) = 1) ∨
      (l < i ∧ qMinus^[i] (2 ^ l) = 0) := by
  rcases lt_trichotomy i l with hil | heq | hli
  · refine Or.inl ⟨hil, ?_⟩
    simpa using iterate_two_pow_mul (fun _ ↦ qMinus_of_even) l 1 i hil.le
  · refine Or.inr (Or.inl ⟨heq, ?_⟩)
    subst heq
    simpa using iterate_two_pow_mul_self (fun _ ↦ qMinus_of_even) i 1
  · refine Or.inr (Or.inr ⟨hli, ?_⟩)
    rw [show i = (i - (l + 1)) + (l + 1) by omega, Function.iterate_add_apply,
      qMinus_pow_two_reaches_zero, qMinus_iterate_zero]

/-- If an orbit of `x₀ ≥ 1` under `qMinus` contains an odd term `y > 1` that divides no
`2 ^ m + 1` (`m ≥ 1`), then the orbit tends to infinity. -/
theorem qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one {x₀ y : ℕ}
    (hx₀ : 1 ≤ x₀) (hreach : ∃ i₀ : ℕ, qMinus^[i₀] x₀ = y)
    (hy_odd : Odd y) (hy1 : 1 < y) (hndvd : ∀ m : ℕ, 1 ≤ m → ¬ (y ∣ 2 ^ m + 1)) :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop := by
  rcases hreach with ⟨i₀, hi₀⟩
  have hodd_q : Odd (oddPart x₀) := odd_oddPart hx₀
  have hq1 : 1 < oddPart x₀ := by
    by_contra hle
    have hq_eq : oddPart x₀ = 1 := by rcases hodd_q with ⟨k, hk⟩; omega
    rcases (oddPart_eq_one_iff hx₀).mp hq_eq with ⟨l, hxl⟩
    rw [hxl] at hi₀
    rcases qMinus_pow_two_iterate_eq l i₀ with ⟨hil, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [hi₀] at heq
      have hev : Even y := by
        rw [heq, show l - i₀ = (l - i₀ - 1) + 1 by omega, Nat.pow_succ']
        exact even_two_mul _
      exact Nat.not_even_iff_odd.mpr hy_odd hev
    · rw [hi₀] at heq; omega
    · rw [hi₀] at heq; omega
  rcases qMinus_orbit_dichotomy hx₀ hq1 with ⟨r, m, hm, _, hidx, hper, _⟩ | ⟨_, htend⟩
  · exfalso
    rw [hidx] at hper
    have hper_mul : ∀ k : ℕ, qMinus^[k * m] (2 ^ m + 1) = 2 ^ m + 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hper.eq, ih]
    let j := oddTermIdxMinus x₀ r
    let i₁ := j + i₀ * m
    have hi₁_le : i₀ ≤ i₁ := by
      have hm1 : i₀ * 1 ≤ i₀ * m := Nat.mul_le_mul_left i₀ hm
      omega
    have hi₁_eq : qMinus^[i₁] x₀ = 2 ^ m + 1 := by
      rw [show i₁ = i₀ * m + j by omega, Function.iterate_add_apply, hidx, hper_mul]
    have hdvd : y ∣ qMinus^[i₁] x₀ := by
      rw [show i₁ = (i₁ - i₀) + i₀ by omega, Function.iterate_add_apply, hi₀]
      exact dvd_qMinus_iterate_of_odd_dvd hy_odd dvd_rfl (i₁ - i₀)
    rw [hi₁_eq] at hdvd
    exact hndvd m hm hdvd
  · exact htend

/-- If an orbit of `x₀ ≥ 1` under `qMinus` contains an odd term `y > 1` that divides no
`2 ^ m + 1` (`m ≥ 1`), then the orbit is unbounded. -/
theorem not_isBoundedOrbit_qMinus_of_odd_not_dvd_two_pow_add_one {x₀ y : ℕ}
    (hx₀ : 1 ≤ x₀) (hreach : ∃ i₀ : ℕ, qMinus^[i₀] x₀ = y)
    (hy_odd : Odd y) (hy1 : 1 < y) (hndvd : ∀ m : ℕ, 1 ≤ m → ¬ (y ∣ 2 ^ m + 1)) :
    ¬ IsBoundedOrbit qMinus x₀ :=
  not_isBoundedOrbit_of_tendsto_atTop
    (qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one hx₀ hreach hy_odd hy1 hndvd)

/-- Prime-power divisibility equivalence: for odd prime `p` and `e ≥ 1`,
`p ^ e ∣ 2 ^ m + 1 ↔ ordTwo (p ^ e) ∣ 2 * m ∧ ¬ (ordTwo (p ^ e) ∣ m)`. -/
theorem prime_pow_dvd_two_pow_add_one_iff {p e m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) :
    p ^ e ∣ 2 ^ m + 1 ↔ ordTwo (p ^ e) ∣ 2 * m ∧ ¬ (ordTwo (p ^ e) ∣ m) := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, hk⟩; have := hp.two_le; omega
  have hpe3 : 3 ≤ p ^ e := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos he)
  have hmod_neg : p ^ e ∣ 2 ^ m + 1 ↔ (2 : ZMod (p ^ e)) ^ m = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact eq_neg_iff_add_eq_zero.symm
  constructor
  · intro hdvd
    have hneg : (2 : ZMod (p ^ e)) ^ m = -1 := hmod_neg.mp hdvd
    refine ⟨?_, fun hdvd_m ↦ ?_⟩
    · rw [ordTwo_def, orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hneg, neg_one_sq]
    · rw [ordTwo_def, orderOf_dvd_iff_pow_eq_one, hneg] at hdvd_m
      have h2zero : ((2 : ℕ) : ZMod (p ^ e)) = 0 := by
        have hadd := congrArg (· + (1 : ZMod (p ^ e))) hdvd_m
        rw [neg_add_cancel, one_add_one_eq_two] at hadd; simpa using hadd.symm
      rw [ZMod.natCast_eq_zero_iff] at h2zero
      have := Nat.le_of_dvd (by decide) h2zero; omega
  · rintro ⟨h2m, hnm⟩
    rw [ordTwo_dvd_iff_modEq] at h2m hnm
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hprod_dvd : p ^ e ∣ (2 ^ m - 1) * (2 ^ m + 1) := by
      have hsq : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
        zify [hpow_ge, Nat.one_le_pow (2 * m) 2 (by decide)]; rw [mul_comm 2 m, pow_mul]; ring
      exact hsq ▸ (Nat.modEq_iff_dvd' (Nat.one_le_pow (2 * m) 2 (by decide))).mp h2m.symm
    have hnot_dvd_sub : ¬ (p ^ e ∣ 2 ^ m - 1) := fun h ↦
      hnm ((Nat.modEq_iff_dvd' hpow_ge).mpr h).symm
    have hp_ndvd_both : ¬ (p ∣ 2 ^ m - 1 ∧ p ∣ 2 ^ m + 1) := fun ⟨h1, h2⟩ ↦ by
      have hsub : p ∣ (2 ^ m + 1) - (2 ^ m - 1) := Nat.dvd_sub h2 h1
      rw [show (2 ^ m + 1) - (2 ^ m - 1) = 2 by omega] at hsub
      have := Nat.le_of_dvd (by decide) hsub; omega
    by_cases hp1 : p ∣ 2 ^ m - 1
    · have hp2 : ¬ (p ∣ 2 ^ m + 1) := fun h2 ↦ hp_ndvd_both ⟨hp1, h2⟩
      exact absurd (((hp.coprime_iff_not_dvd.mpr hp2).pow_left e).dvd_of_dvd_mul_right hprod_dvd)
        hnot_dvd_sub
    · exact ((hp.coprime_iff_not_dvd.mpr hp1).pow_left e).dvd_of_dvd_mul_left hprod_dvd

/-- Arithmetic characterization of `d ∣ 2 * m ∧ ¬ (d ∣ m)` in terms of `padicValNat 2` and
`oddPart`. -/
theorem dvd_two_mul_and_not_dvd_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    d ∣ 2 * m ∧ ¬ (d ∣ m) ↔
      1 ≤ padicValNat 2 d ∧ padicValNat 2 m + 1 = padicValNat 2 d ∧ oddPart d ∣ m := by
  let a := padicValNat 2 d
  let u := oddPart d
  let b := padicValNat 2 m
  let v := oddPart m
  have hu_odd : Odd u := odd_oddPart hd
  have hv_odd : Odd v := odd_oddPart hm
  have hdu : 2 ^ a * u = d := two_pow_padicValNat_mul_oddPart
  have hmv : 2 ^ b * v = m := two_pow_padicValNat_mul_oddPart
  have hcop_au : Nat.Coprime (2 ^ a) u := (Nat.coprime_two_left.mpr hu_odd).pow_left a
  have hcop_av : Nat.Coprime (2 ^ a) v := (Nat.coprime_two_left.mpr hv_odd).pow_left a
  have hcop_ub : Nat.Coprime u (2 ^ b) := (Nat.coprime_two_right.mpr hu_odd).pow_right b
  have hcop_ub1 : Nat.Coprime u (2 ^ (b + 1)) :=
    (Nat.coprime_two_right.mpr hu_odd).pow_right (b + 1)
  have hmul_iff : ∀ {x y z : ℕ}, Nat.Coprime x y → (x * y ∣ z ↔ x ∣ z ∧ y ∣ z) :=
    fun hxy ↦ ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun ⟨hx, hy⟩ ↦ hxy.mul_dvd_of_dvd_of_dvd hx hy⟩
  have hd_dvd_2m : d ∣ 2 * m ↔ a ≤ b + 1 ∧ u ∣ m := by
    rw [← hdu, hmul_iff hcop_au, ← hmv, show 2 * (2 ^ b * v) = 2 ^ (b + 1) * v by
      rw [Nat.pow_succ']; ring]
    rw [hcop_av.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right (by decide),
      hcop_ub1.dvd_mul_left, ← hcop_ub.dvd_mul_left]
  have hd_dvd_m : d ∣ m ↔ a ≤ b ∧ u ∣ m := by
    rw [← hdu, hmul_iff hcop_au, ← hmv, hcop_av.dvd_mul_right,
      Nat.pow_dvd_pow_iff_le_right (by decide)]
  rw [hd_dvd_2m, hd_dvd_m]
  change (a ≤ b + 1 ∧ u ∣ m) ∧ ¬ (a ≤ b ∧ u ∣ m) ↔ 1 ≤ a ∧ b + 1 = a ∧ u ∣ m
  omega

/-- Local prime-power condition: for odd prime `p`, `e ≥ 1`, and `m ≥ 1`,
`p ^ e ∣ 2 ^ m + 1` holds iff `padicValNat 2 (ordTwo (p ^ e)) ≥ 1`,
`padicValNat 2 m + 1 = padicValNat 2 (ordTwo (p ^ e))`, and `oddPart (ordTwo (p ^ e)) ∣ m`. -/
theorem prime_pow_dvd_two_pow_add_one_iff_padicValNat {p e m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) (hm : 1 ≤ m) :
    p ^ e ∣ 2 ^ m + 1 ↔
      1 ≤ padicValNat 2 (ordTwo (p ^ e)) ∧
        padicValNat 2 m + 1 = padicValNat 2 (ordTwo (p ^ e)) ∧
        oddPart (ordTwo (p ^ e)) ∣ m := by
  have hpe_odd : Odd (p ^ e) := hp_odd.pow
  have hpe_gt1 : 1 < p ^ e := one_lt_prime_pow hp he
  rw [prime_pow_dvd_two_pow_add_one_iff hp hp_odd he,
    dvd_two_mul_and_not_dvd_iff (one_le_ordTwo hpe_odd hpe_gt1) hm]

private lemma modEq_one_pow_succ {a p f : ℕ} (hf : 1 ≤ f) (hp : 1 < p)
    (ha : a ≡ 1 [MOD p ^ f]) : a ^ p ≡ 1 [MOD p ^ (f + 1)] := by
  have hpf1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp
  have hmod1 : a % p ^ f = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hpf1] using ha
  have ha_eq : a = 1 + (a / p ^ f) * p ^ f := by
    have hdiv := Nat.div_add_mod a (p ^ f)
    rw [mul_comm (p ^ f)] at hdiv
    omega
  let k := a / p ^ f
  rw [ha_eq, add_pow, Nat.ModEq]
  have hsum : (∑ i ∈ Finset.range (p + 1),
      1 ^ i * (k * p ^ f) ^ (p - i) * Nat.choose p i) =
      (∑ i ∈ Finset.range p, (k * p ^ f) ^ (p - i) * Nat.choose p i) + 1 := by
    rw [Finset.sum_range_succ]
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, mul_one]
  change (∑ i ∈ Finset.range (p + 1),
      1 ^ i * (k * p ^ f) ^ (p - i) * Nat.choose p i) % p ^ (f + 1) = 1 % p ^ (f + 1)
  rw [hsum]
  have hdiv_sum : p ^ (f + 1) ∣ ∑ i ∈ Finset.range p, (k * p ^ f) ^ (p - i) * Nat.choose p i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hip : i < p := Finset.mem_range.mp hi
    rcases eq_or_ne i (p - 1) with rfl | hne
    · have hp1 : p - (p - 1) = 1 := by omega
      rw [hp1, pow_one, Nat.choose_symm (by omega), Nat.choose_one_right]
      exact ⟨k, by rw [Nat.pow_succ]; ring⟩
    · have hge2 : 2 ≤ p - i := by omega
      have hexp : f + 1 ≤ f * (p - i) := by nlinarith
      have hd1 : p ^ (f + 1) ∣ p ^ (f * (p - i)) := Nat.pow_dvd_pow p hexp
      have hd2 : p ^ (f * (p - i)) ∣ (k * p ^ f) ^ (p - i) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (dvd_trans hd1 hd2) _
  rcases hdiv_sum with ⟨q, hq⟩
  rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

/-- Iterated binomial lifting: `2 ^ (ordTwo p * p ^ (e - 1)) ≡ 1 [MOD p ^ e]` for odd prime `p`
and `e ≥ 1`. -/
theorem two_pow_ordTwo_mul_prime_pow_modEq_one {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) : 2 ^ (ordTwo p * p ^ (e - 1)) ≡ 1 [MOD p ^ e] := by
  induction e, he using Nat.le_induction with
  | base =>
    simpa using two_pow_ordTwo_modEq_one hp_odd hp.one_lt
  | succ f hf ih =>
    have hf1 : f + 1 - 1 = f := by omega
    have hf_pow : p ^ f = p ^ (f - 1) * p := by
      conv_lhs => rw [show f = (f - 1) + 1 by omega, Nat.pow_succ]
    have hpow : (2 ^ (ordTwo p * p ^ (f - 1))) ^ p ≡ 1 [MOD p ^ (f + 1)] :=
      modEq_one_pow_succ hf hp.one_lt ih
    have hexp : ordTwo p * p ^ f = ordTwo p * p ^ (f - 1) * p := by
      rw [hf_pow, mul_assoc]
    rwa [hf1, hexp, pow_mul]

/-- `ordTwo p` divides `ordTwo (p ^ e)` for odd prime `p` and `e ≥ 1`. -/
theorem ordTwo_prime_dvd_ordTwo_prime_pow {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) : ordTwo p ∣ ordTwo (p ^ e) := by
  have hpe_odd : Odd (p ^ e) := hp_odd.pow
  have hpe_gt1 : 1 < p ^ e := one_lt_prime_pow hp he
  have hmod_pe := two_pow_ordTwo_modEq_one hpe_odd hpe_gt1
  have hmod_p : 2 ^ ordTwo (p ^ e) ≡ 1 [MOD p] :=
    hmod_pe.of_dvd (dvd_pow_self p (by omega))
  exact ordTwo_dvd_of_modEq hmod_p

/-- `ordTwo (p ^ e)` divides `ordTwo p * p ^ (e - 1)` for odd prime `p` and `e ≥ 1`. -/
theorem ordTwo_prime_pow_dvd_ordTwo_mul {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) : ordTwo (p ^ e) ∣ ordTwo p * p ^ (e - 1) :=
  ordTwo_dvd_of_modEq (two_pow_ordTwo_mul_prime_pow_modEq_one hp hp_odd he)

/-- Lifting invariance of the `2`-adic valuation: for odd prime `p` and `e ≥ 1`,
`padicValNat 2 (ordTwo (p ^ e)) = padicValNat 2 (ordTwo p)`. -/
theorem padicValNat_two_ordTwo_prime_pow {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he : 1 ≤ e) : padicValNat 2 (ordTwo (p ^ e)) = padicValNat 2 (ordTwo p) := by
  rcases ordTwo_prime_dvd_ordTwo_prime_pow hp hp_odd he with ⟨q, hq⟩
  have hord_pos : 1 ≤ ordTwo p := one_le_ordTwo hp_odd hp.one_lt
  have hpe_odd : Odd (p ^ e) := hp_odd.pow
  have hpe_gt1 : 1 < p ^ e := one_lt_prime_pow hp he
  have hord_pe_pos : 1 ≤ ordTwo (p ^ e) := one_le_ordTwo hpe_odd hpe_gt1
  have hq_pos : q ≠ 0 := by
    intro hq0; rw [hq0, mul_zero] at hq; omega
  have hq_dvd : q ∣ p ^ (e - 1) := by
    have hdvd := ordTwo_prime_pow_dvd_ordTwo_mul hp hp_odd he
    rw [hq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < ordTwo p) hdvd
  have hq_odd : Odd q := (hp_odd.pow).of_dvd_nat hq_dvd
  have hsplit : ordTwo (p ^ e) =
      2 ^ padicValNat 2 (ordTwo p) * (oddPart (ordTwo p) * q) := by
    rw [hq, ← mul_assoc, two_pow_padicValNat_mul_oddPart]
  have hodd_prod : Odd (oddPart (ordTwo p) * q) := (odd_oddPart hord_pos).mul hq_odd
  rw [hsplit, padicValNat_two_pow_mul_of_odd hodd_prod]

/-- Characterization of odd `y > 1` dividing `2 ^ m + 1` for some `m ≥ 1`: this holds if and only
if there is `s ≥ 1` such that `padicValNat 2 (ordTwo p) = s` for every prime `p ∣ y`. -/
theorem dvd_two_pow_add_one_iff_exists_padicValNat_ordTwo {y : ℕ}
    (hy_odd : Odd y) (hy1 : 1 < y) :
    (∃ m : ℕ, 1 ≤ m ∧ y ∣ 2 ^ m + 1) ↔
      ∃ s : ℕ, 1 ≤ s ∧ ∀ p : ℕ, p.Prime → p ∣ y → padicValNat 2 (ordTwo p) = s := by
  have hy0 : y ≠ 0 := by omega
  constructor
  · rintro ⟨m, hm, hdvd⟩
    refine ⟨padicValNat 2 m + 1, by omega, fun p hp hpy ↦ ?_⟩
    have hp_odd : Odd p := hy_odd.of_dvd_nat hpy
    have he1 : 1 ≤ y.factorization p := hp.factorization_pos_of_dvd hy0 hpy
    have hpe_dvd : p ^ y.factorization p ∣ 2 ^ m + 1 :=
      dvd_trans (Nat.ordProj_dvd y p) hdvd
    have hloc := (prime_pow_dvd_two_pow_add_one_iff_padicValNat hp hp_odd he1 hm).mp hpe_dvd
    rw [← padicValNat_two_ordTwo_prime_pow hp hp_odd he1, hloc.2.1]
  · rintro ⟨s, hs, hval⟩
    let L := y.primeFactors.lcm (fun p ↦ oddPart (ordTwo (p ^ y.factorization p)))
    have hL_odd : Odd L := by
      have hlcm : ∀ S : Finset ℕ,
          (∀ p ∈ S, Odd (oddPart (ordTwo (p ^ y.factorization p)))) →
          Odd (S.lcm fun p ↦ oddPart (ordTwo (p ^ y.factorization p))) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp [odd_one]
        | @insert q T hq ih =>
          rw [Finset.lcm_insert]
          have hq_odd := hS q (Finset.mem_insert_self q T)
          have hT_odd := ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))
          exact (hq_odd.mul hT_odd).of_dvd_nat (Nat.lcm_dvd_mul _ _)
      refine hlcm y.primeFactors fun p hpm ↦ ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors hpm
      have hp_odd : Odd p := hy_odd.of_dvd_nat hpy
      have he1 : 1 ≤ y.factorization p := hp.factorization_pos_of_dvd hy0 hpy
      exact odd_oddPart (one_le_ordTwo hp_odd.pow (one_lt_prime_pow hp he1))
    have hL_pos : 1 ≤ L := by rcases hL_odd with ⟨k, hk⟩; omega
    let m := 2 ^ (s - 1) * L
    have hm1 : 1 ≤ m := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hL_pos
    refine ⟨m, hm1, ?_⟩
    rw [← Nat.factorization_le_iff_dvd hy0 (by positivity)]
    intro p
    by_cases hp_mem : p ∈ y.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_odd : Odd p := hy_odd.of_dvd_nat hpy
      have he1 : 1 ≤ y.factorization p := hp.factorization_pos_of_dvd hy0 hpy
      have hv_eq : padicValNat 2 (ordTwo (p ^ y.factorization p)) = s := by
        rw [padicValNat_two_ordTwo_prime_pow hp hp_odd he1]
        exact hval p hp hpy
      have hm_val : padicValNat 2 m + 1 = s := by
        change padicValNat 2 (2 ^ (s - 1) * L) + 1 = s
        rw [padicValNat_two_pow_mul_of_odd hL_odd]
        omega
      have hodd_dvd : oddPart (ordTwo (p ^ y.factorization p)) ∣ m :=
        dvd_mul_of_dvd_right (Finset.dvd_lcm hp_mem) _
      have hpe_dvd : p ^ y.factorization p ∣ 2 ^ m + 1 :=
        (prime_pow_dvd_two_pow_add_one_iff_padicValNat hp hp_odd he1 hm1).mpr
          ⟨by omega, by omega, hodd_dvd⟩
      exact (hp.pow_dvd_iff_le_factorization (by positivity)).mp hpe_dvd
    · have hfz : y.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_mem
      rw [hfz]
      exact Nat.zero_le _

/-! ### Elementary proofs of Sedaghat's conjectures without Szalay's theorem -/

/-- For `m ≥ 3` and any `m' : ℕ`, `2 ^ m - 1` never divides `2 ^ m' + 1`. -/
theorem not_dvd_two_pow_add_one_of_two_pow_sub_one {m m' : ℕ} (hm : 3 ≤ m) :
    ¬ (2 ^ m - 1 ∣ 2 ^ m' + 1) := by
  intro hdvd
  have hm_pos : 0 < m := by omega
  have h2m_ge8 : 8 ≤ 2 ^ m := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hmod_m : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow m 2 (by decide))).mpr dvd_rfl).symm
  let q := m' / m
  let r := m' % m
  have hr_lt : r < m := Nat.mod_lt m' hm_pos
  have hdiv : m' = m * q + r := (Nat.div_add_mod m' m).symm
  have hmod_r : 2 ^ m' + 1 ≡ 2 ^ r + 1 [MOD 2 ^ m - 1] := by
    have hpow : 2 ^ m' ≡ 2 ^ r [MOD 2 ^ m - 1] := by
      rw [hdiv, pow_add, pow_mul]
      simpa using ((hmod_m.pow q).mul_right (2 ^ r))
    exact hpow.add_right 1
  have hdvd_r : 2 ^ m - 1 ∣ 2 ^ r + 1 := Nat.modEq_zero_iff_dvd.mp
    (hmod_r.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  have hr_le : r ≤ m - 1 := by omega
  have hpow_r : 2 ^ r ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) hr_le
  have hpow_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
  have hle := Nat.le_of_dvd (by positivity) hdvd_r
  omega

/-- Elementary proof of Sedaghat's conjecture on Mersenne terms: any orbit under `qMinus`
containing `2 ^ m - 1` with `m ≥ 3` tends to infinity. -/
theorem qMinus_tendsto_atTop_of_contains_two_pow_sub_one_elementary {x₀ m : ℕ} (hm : 3 ≤ m)
    (hreach : ∃ i₀ : ℕ, qMinus^[i₀] x₀ = 2 ^ m - 1) :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop := by
  rcases hreach with ⟨i₀, hi₀⟩
  have h2m_ge8 : 8 ≤ 2 ^ m := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hx₀ : 1 ≤ x₀ := by
    by_contra h0
    have hz : x₀ = 0 := by omega
    rw [hz, qMinus_iterate_zero] at hi₀
    omega
  have hy_odd : Odd (2 ^ m - 1) := by
    have hev : Even (2 ^ m) := by
      rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']; exact even_two_mul _
    rcases hev with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  exact qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one hx₀ ⟨i₀, hi₀⟩ hy_odd (by omega)
    (fun _ _ ↦ not_dvd_two_pow_add_one_of_two_pow_sub_one hm)

/-- The orbit of `x₀ = 7` under `qMinus` tends to infinity (proved without Szalay's theorem). -/
theorem qMinus_seven_tendsto_atTop :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] 7) Filter.atTop Filter.atTop :=
  qMinus_tendsto_atTop_of_contains_two_pow_sub_one_elementary (x₀ := 7) (m := 3) le_rfl
    ⟨0, rfl⟩

/-- Elementary proof of Sedaghat's conjecture: `qMinus` has an unbounded orbit. -/
theorem exists_unbounded_orbit_qMinus : ∃ x₀ : ℕ, ¬ IsBoundedOrbit qMinus x₀ :=
  ⟨7, not_isBoundedOrbit_of_tendsto_atTop qMinus_seven_tendsto_atTop⟩

end Papers.arxiv_2610_10660

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Papers.arxiv_2607_13600.Entry12Series
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Continued Fraction Definition and Pincherle Recurrence for Entry 12

This module defines Ramanujan's Entry 12 generalized continued fraction `entry12CF` (`\eqref{a1.2}`
of `arXiv:2607.13600`, Section 1), develops the continuants recurrences and `q = 0` base case,
derives the three-term recurrence for `e12Phi`, and proves the Pincherle invariants relating the
continuants `(A_n, B_n)` to the sequence `e12F`.

## Main declarations

* `Papers.arxiv_2607_13600.entry12Pair`, `entry12CF`: continued fraction definition and symmetry.
* `Papers.arxiv_2607_13600.e12Phi_three_term`: three-term $q$-difference relation for
  `e12Phi`.
* `Papers.arxiv_2607_13600.e12F`, `entry12_dens_inv`, `entry12_nums_inv`: Pincherle invariants
  for `entry12CF`.

## Source correspondence

* Section 1: `entry12CF`, continuants, and Pincherle invariants.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-- Tail partial-numerator/denominator pair `(a_k, b_k)` at `k ≥ 1` (`0`-indexed in tail) for
`entry12CF`. -/
def entry12Pair (a b q : ℂ) (k : ℕ) : GenContFract.Pair ℂ :=
  ⟨(a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1)), (1 - a * b) * (q ^ (2 * (k + 1)) + 1)⟩

/-- Partial numerator of `entry12Pair`. -/
@[simp] theorem entry12Pair_a (a b q : ℂ) (k : ℕ) :
    (entry12Pair a b q k).a = (a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1)) := by
  rfl

/-- Partial denominator of `entry12Pair`. -/
@[simp] theorem entry12Pair_b (a b q : ℂ) (k : ℕ) :
    (entry12Pair a b q k).b = (1 - a * b) * (q ^ (2 * (k + 1)) + 1) := by
  rfl

/-- Bilateral $q$-continued fraction
`0 + 1 / ((1 - ab) + (a - bq)(b - aq) / ((1 - ab)(q^2 + 1) + ...))`. -/
def entry12CF (a b q : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.cons ⟨1, 1 - a * b⟩ ⟨fun k ↦ some (entry12Pair a b q k), fun h ↦ by cases h⟩⟩

/-- Head term of `entry12CF`. -/
@[simp] theorem entry12CF_h (a b q : ℂ) : (entry12CF a b q).h = 0 := by rfl

/-- Symmetry of `entry12CF` in `(a, b)`. -/
theorem entry12CF_comm (a b q : ℂ) : entry12CF a b q = entry12CF b a q := by
  refine GenContFract.ext rfl (Stream'.Seq.ext fun n ↦ ?_)
  cases n with
  | zero =>
    change some (⟨1, 1 - a * b⟩ : GenContFract.Pair ℂ) = some ⟨1, 1 - b * a⟩
    simp [mul_comm]
  | succ k =>
    change some (entry12Pair a b q k) = some (entry12Pair b a q k)
    simp only [entry12Pair, Option.some.injEq]
    congr 1 <;> ring

/-- Zeroth partial numerator/denominator pair of `entry12CF`. -/
theorem entry12_s_zero (a b q : ℂ) :
    (entry12CF a b q).s.get? 0 = some ⟨1, 1 - a * b⟩ := by rfl

/-- `(k + 1)`-st partial numerator/denominator pair of `entry12CF`. -/
theorem entry12_s_succ (a b q : ℂ) (k : ℕ) :
    (entry12CF a b q).s.get? (k + 1) = some (entry12Pair a b q k) := by rfl

/-- Zeroth continuant numerator of `entry12CF`. -/
theorem entry12_nums_zero (a b q : ℂ) : (entry12CF a b q).nums 0 = 0 := by rfl

/-- Zeroth continuant denominator of `entry12CF`. -/
theorem entry12_dens_zero (a b q : ℂ) : (entry12CF a b q).dens 0 = 1 := by rfl

/-- First continuant numerator of `entry12CF`. -/
theorem entry12_nums_one (a b q : ℂ) : (entry12CF a b q).nums 1 = 1 := by
  rw [GenContFract.first_num_eq (entry12_s_zero a b q)]
  change (1 - a * b) * 0 + 1 = 1
  ring

/-- First continuant denominator of `entry12CF`. -/
theorem entry12_dens_one (a b q : ℂ) : (entry12CF a b q).dens 1 = 1 - a * b :=
  GenContFract.first_den_eq (entry12_s_zero a b q)

/-- Three-term recurrence for continuant numerators of `entry12CF`. -/
theorem entry12_nums_succ_succ (a b q : ℂ) (n : ℕ) :
    (entry12CF a b q).nums (n + 2) =
      (entry12Pair a b q n).b * (entry12CF a b q).nums (n + 1) +
        (entry12Pair a b q n).a * (entry12CF a b q).nums n :=
  GenContFract.nums_recurrence (entry12_s_succ a b q n) rfl rfl

/-- Three-term recurrence for continuant denominators of `entry12CF`. -/
theorem entry12_dens_succ_succ (a b q : ℂ) (n : ℕ) :
    (entry12CF a b q).dens (n + 2) =
      (entry12Pair a b q n).b * (entry12CF a b q).dens (n + 1) +
        (entry12Pair a b q n).a * (entry12CF a b q).dens n :=
  GenContFract.dens_recurrence (entry12_s_succ a b q n) rfl rfl

/-! ### The degenerate base case `q = 0` -/

private lemma entry12_zero_dens (a b : ℂ) (n : ℕ) :
    (entry12CF a b 0).dens n = ∑ j ∈ Finset.range (n + 1), (-(a * b)) ^ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [entry12_dens_one, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    | m + 2 =>
      rw [entry12_dens_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      simp only [entry12Pair, zero_pow (by omega : 2 * (m + 1) ≠ 0),
        zero_pow (by omega : 2 * m + 1 ≠ 0), mul_zero, sub_zero, zero_add, mul_one]
      have hsub : (1 - a * b) * (∑ j ∈ Finset.range (m + 2), (-(a * b)) ^ j) +
          a * b * (∑ j ∈ Finset.range (m + 1), (-(a * b)) ^ j) =
          (1 - a * b) * (-(a * b)) ^ (m + 1) +
            ∑ j ∈ Finset.range (m + 1), (-(a * b)) ^ j := by
        rw [Finset.sum_range_succ]
        ring
      rw [show m + 1 + 1 = m + 2 by omega, hsub, Finset.sum_range_succ _ (m + 2),
        Finset.sum_range_succ _ (m + 1)]
      ring

private lemma entry12_zero_nums (a b : ℂ) (n : ℕ) :
    (entry12CF a b 0).nums (n + 1) = (entry12CF a b 0).dens n := by
  have ha : ∀ k : ℕ, (entry12Pair a b 0 k).a = a * b := fun k ↦ by
    simp [entry12Pair, zero_pow (by omega : 2 * k + 1 ≠ 0)]
  have hb : ∀ k : ℕ, (entry12Pair a b 0 k).b = 1 - a * b := fun k ↦ by
    simp [entry12Pair, zero_pow (by omega : 2 * (k + 1) ≠ 0)]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [entry12_nums_one]
    | 1 =>
      rw [entry12_nums_succ_succ, entry12_nums_one, entry12_nums_zero, entry12_dens_one]
      simp [entry12Pair]
    | m + 2 =>
      rw [entry12_nums_succ_succ, entry12_dens_succ_succ, ih (m + 1) (by omega),
        ih m (by omega), ha, ha, hb, hb]

/-- Convergence of `entry12CF a b 0` when `‖a * b‖ < 1`. -/
theorem entry12_tendsto_zero_base {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Tendsto (entry12CF a b 0).convs atTop (nhds 1) := by
  have h1ab : 1 + a * b ≠ 0 := by
    intro h
    have hnorm : ‖a * b‖ = 1 := by
      rw [show a * b = -1 by linear_combination h, norm_neg, norm_one]
    linarith
  have hgeo : Tendsto (fun n : ℕ ↦ (-(a * b)) ^ n) atTop (nhds 0) := by
    have hnorm : Tendsto (fun n : ℕ ↦ ‖(-(a * b)) ^ n‖) atTop (nhds 0) := by
      simpa only [norm_pow, norm_neg] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (a * b)) hab
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsum_eq : ∀ n : ℕ, (entry12CF a b 0).dens n =
      (1 - (-(a * b)) ^ (n + 1)) / (1 + a * b) := fun n ↦ by
    rw [entry12_zero_dens, eq_div_iff h1ab]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hdens_lim : Tendsto (fun n : ℕ ↦ (entry12CF a b 0).dens n) atTop
      (nhds ((1 + a * b)⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (-(a * b)) ^ (n + 1)) / (1 + a * b)) atTop
        (nhds ((1 - 0) / (1 + a * b))) :=
      ((tendsto_const_nhds.sub (hgeo.comp (tendsto_add_atTop_nat 1))).div_const (1 + a * b))
    simpa only [sub_zero, one_div] using h1.congr (fun n ↦ (hsum_eq n).symm)
  have hnums_lim : Tendsto (fun n : ℕ ↦ (entry12CF a b 0).nums n) atTop
      (nhds ((1 + a * b)⁻¹)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hdens_lim.congr fun n ↦ (entry12_zero_nums a b n).symm
  have hne : (1 + a * b)⁻¹ ≠ 0 := inv_ne_zero h1ab
  have hdiv : Tendsto (fun n : ℕ ↦ (entry12CF a b 0).nums n / (entry12CF a b 0).dens n) atTop
      (nhds ((1 + a * b)⁻¹ / (1 + a * b)⁻¹)) :=
    hnums_lim.div hdens_lim hne
  rw [div_self hne] at hdiv
  exact hdiv.congr fun n ↦ (GenContFract.conv_eq_num_div_den).symm

/-! ### The $q$-difference equations and three-term recurrence for $\Phi(\lambda)$ -/

private lemma e12Term_diff1 {a b q lam : ℂ} (hq : ‖q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) (n : ℕ) :
    (a * q - b * lam * (q ^ 2) ^ n) * (1 + lam) * e12Term a b q lam n =
      (a * q - b * lam) * (1 + lam * (q ^ 2) ^ n) * e12Term a b q (lam * q ^ 2) n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  cases n with
  | zero =>
    simp only [pow_zero, mul_one, e12Term_zero]
  | succ m =>
    simp only [e12Term_def]
    have hnum_l : ∏ k ∈ Finset.range (m + 1),
        (a + b * q ^ (2 * k + 1)) * (a * q - b * lam * q ^ (2 * k)) =
        (a * q - b * lam) *
          (∏ k ∈ Finset.range (m + 1), (a + b * q ^ (2 * k + 1))) *
          (∏ j ∈ Finset.range m, (a * q - b * (lam * q ^ 2) * q ^ (2 * j))) := by
      rw [Finset.prod_mul_distrib,
        Finset.prod_range_succ' (fun x ↦ a * q - b * lam * q ^ (2 * x)) m, pow_zero, mul_one]
      have hshift : ∏ k ∈ Finset.range m, (a * q - b * lam * q ^ (2 * (k + 1))) =
          ∏ j ∈ Finset.range m, (a * q - b * (lam * q ^ 2) * q ^ (2 * j)) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hshift]
      ring
    have hnum_r : ∏ k ∈ Finset.range (m + 1),
        (a + b * q ^ (2 * k + 1)) * (a * q - b * (lam * q ^ 2) * q ^ (2 * k)) =
        (∏ k ∈ Finset.range (m + 1), (a + b * q ^ (2 * k + 1))) *
          (∏ j ∈ Finset.range m, (a * q - b * (lam * q ^ 2) * q ^ (2 * j))) *
          (a * q - b * lam * (q ^ 2) ^ (m + 1)) := by
      rw [Finset.prod_mul_distrib,
        Finset.prod_range_succ (fun x ↦ a * q - b * (lam * q ^ 2) * q ^ (2 * x)) m]
      have hpow : b * (lam * q ^ 2) * q ^ (2 * m) = b * lam * (q ^ 2) ^ (m + 1) := by ring
      rw [hpow]
      ring
    have hden_l : qPochhammer (-lam) (q ^ 2) (m + 1) =
        (1 + lam) * qPochhammer (-(lam * q ^ 2)) (q ^ 2) m := by
      rw [qPochhammer_succ_left]
      ring_nf
    have hden_r : qPochhammer (-(lam * q ^ 2)) (q ^ 2) (m + 1) =
        qPochhammer (-(lam * q ^ 2)) (q ^ 2) m * (1 + lam * (q ^ 2) ^ (m + 1)) := by
      rw [qPochhammer_succ]
      ring
    have hqnz : qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0 :=
      qPochhammer_self_ne_zero_of_norm_lt_one hq2 (m + 1)
    have hlnz : qPochhammer (-(lam * q ^ 2)) (q ^ 2) m ≠ 0 :=
      qPochhammer_neg_of_nz (fun k ↦ by
        simpa only [mul_assoc, ← pow_succ'] using hlam (k + 1)) m
    have h1 : 1 + lam ≠ 0 := by simpa only [pow_zero, mul_one] using hlam 0
    have h2 : 1 + lam * (q ^ 2) ^ (m + 1) ≠ 0 := hlam (m + 1)
    rw [hnum_l, hnum_r, hden_l, hden_r]
    field_simp [hqnz, hlnz, h1, h2]

private lemma e12Term_diff2 {a b q lam : ℂ} (hq : ‖q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) (n : ℕ) :
    (1 + lam) * (1 - (q ^ 2) ^ (n + 1)) * e12Term a b q lam (n + 1) =
      (a * q - b * lam) * (a + b * q * (q ^ 2) ^ n) * e12Term a b q (lam * q ^ 2) n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1q : (1 - (q ^ 2) ^ (n + 1) : ℂ) ≠ 0 := by
    intro h
    have hpow : (q ^ 2) ^ (n + 1) = 1 := by linear_combination -h
    have hlt : ‖(q ^ 2) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero n)
    rw [hpow, norm_one] at hlt
    linarith
  have hden : 1 + lam * (q ^ 2) ^ n ≠ 0 := hlam n
  have h1 := e12Term_diff1 hq hlam n (a := a) (b := b)
  rw [e12Term_succ]
  have hmul : (1 + lam) * (1 - (q ^ 2) ^ (n + 1)) * (e12Term a b q lam n *
      ((a + b * q ^ (2 * n + 1)) * (a * q - b * lam * q ^ (2 * n)) /
        ((1 - (q ^ 2) ^ (n + 1)) * (1 + lam * (q ^ 2) ^ n)))) =
      (a + b * q * (q ^ 2) ^ n) *
        ((a * q - b * lam * (q ^ 2) ^ n) * (1 + lam) * e12Term a b q lam n) /
        (1 + lam * (q ^ 2) ^ n) := by
    have hqpow1 : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by ring
    have hqpow2 : q ^ (2 * n) = (q ^ 2) ^ n := by ring
    rw [hqpow1, hqpow2]
    field_simp [h1q, hden]
  rw [hmul, div_eq_iff hden]
  linear_combination (a + b * q * (q ^ 2) ^ n) * h1

private lemma e12_eq1 {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    a * q * (1 + lam) * e12Phi a b q lam - b * lam * (1 + lam) * e12S a b q lam =
      (a * q - b * lam) * e12Phi a b q (lam * q ^ 2) +
        lam * (a * q - b * lam) * e12S a b q (lam * q ^ 2) := by
  have hlam' : ∀ n : ℕ, 1 + (lam * q ^ 2) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    simpa only [mul_assoc, ← pow_succ'] using hlam (n + 1)
  have hP1 := summable_e12Term (a := a) (b := b) hq ha2q hlam
  have hS1 := summable_e12S (a := a) (b := b) hq ha2q hlam
  have hP2 := summable_e12Term (a := a) (b := b) hq ha2q hlam'
  have hS2 := summable_e12S (a := a) (b := b) hq ha2q hlam'
  have hterm : ∀ n : ℕ,
      a * q * (1 + lam) * e12Term a b q lam n -
        b * lam * (1 + lam) * ((q ^ 2) ^ n * e12Term a b q lam n) =
      (a * q - b * lam) * e12Term a b q (lam * q ^ 2) n +
        lam * (a * q - b * lam) * ((q ^ 2) ^ n * e12Term a b q (lam * q ^ 2) n) := fun n ↦ by
    have h := e12Term_diff1 hq hlam n (a := a) (b := b)
    linear_combination h
  have hsum : (∑' n : ℕ, (a * q * (1 + lam) * e12Term a b q lam n -
      b * lam * (1 + lam) * ((q ^ 2) ^ n * e12Term a b q lam n))) =
      ∑' n : ℕ, ((a * q - b * lam) * e12Term a b q (lam * q ^ 2) n +
        lam * (a * q - b * lam) * ((q ^ 2) ^ n * e12Term a b q (lam * q ^ 2) n)) :=
    tsum_congr hterm
  rw [(hP1.mul_left _).tsum_sub (hS1.mul_left _),
    (hP2.mul_left _).tsum_add (hS2.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum
  simpa only [← e12Phi_def, ← e12S_def] using hsum

private lemma e12_eq2 {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    (1 + lam) * e12Phi a b q lam - (1 + lam) * e12S a b q lam =
      a * (a * q - b * lam) * e12Phi a b q (lam * q ^ 2) +
        b * q * (a * q - b * lam) * e12S a b q (lam * q ^ 2) := by
  have hlam' : ∀ n : ℕ, 1 + (lam * q ^ 2) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    simpa only [mul_assoc, ← pow_succ'] using hlam (n + 1)
  have hP1 := summable_e12Term (a := a) (b := b) hq ha2q hlam
  have hS1 := summable_e12S (a := a) (b := b) hq ha2q hlam
  have hP2 := summable_e12Term (a := a) (b := b) hq ha2q hlam'
  have hS2 := summable_e12S (a := a) (b := b) hq ha2q hlam'
  have hterm : ∀ n : ℕ,
      (1 + lam) * e12Term a b q lam (n + 1) -
        (1 + lam) * ((q ^ 2) ^ (n + 1) * e12Term a b q lam (n + 1)) =
      a * (a * q - b * lam) * e12Term a b q (lam * q ^ 2) n +
        b * q * (a * q - b * lam) * ((q ^ 2) ^ n * e12Term a b q (lam * q ^ 2) n) := fun n ↦ by
    have h := e12Term_diff2 hq hlam n (a := a) (b := b)
    linear_combination h
  have hsum : (∑' n : ℕ, ((1 + lam) * e12Term a b q lam (n + 1) -
      (1 + lam) * ((q ^ 2) ^ (n + 1) * e12Term a b q lam (n + 1)))) =
      ∑' n : ℕ, (a * (a * q - b * lam) * e12Term a b q (lam * q ^ 2) n +
        b * q * (a * q - b * lam) * ((q ^ 2) ^ n * e12Term a b q (lam * q ^ 2) n)) :=
    tsum_congr hterm
  have hshift_P : (∑' n : ℕ, e12Term a b q lam (n + 1)) = e12Phi a b q lam - 1 := by
    rw [e12Phi_def, ← hP1.sum_add_tsum_nat_add 1, Finset.sum_range_one, e12Term_zero]
    ring
  have hshift_S : (∑' n : ℕ, (q ^ 2) ^ (n + 1) * e12Term a b q lam (n + 1)) =
      e12S a b q lam - 1 := by
    rw [e12S_def, ← hS1.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul,
      e12Term_zero]
    ring
  have hP1_s : Summable fun n : ℕ ↦ (1 + lam) * e12Term a b q lam (n + 1) :=
    ((summable_nat_add_iff 1).mpr hP1).mul_left _
  have hS1_s : Summable fun n : ℕ ↦ (1 + lam) * ((q ^ 2) ^ (n + 1) * e12Term a b q lam (n + 1)) :=
    ((summable_nat_add_iff 1).mpr hS1).mul_left _
  rw [hP1_s.tsum_sub hS1_s, (hP2.mul_left _).tsum_add (hS2.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, hshift_P, hshift_S] at hsum
  simp only [← e12Phi_def, ← e12S_def] at hsum
  linear_combination hsum

private lemma e12Phi_three_term_ne {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (haql : a * q - b * lam ≠ 0)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    (1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q lam =
      (1 - a * b) * (1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q (lam * q ^ 2) +
        (a - b * lam * q) * (b - a * lam * q) * e12Phi a b q (lam * q ^ 4) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hPhi0 : e12Phi a b 0 0 = 1 := by
      have h := e12Phi_zero (a := a) (b := b) hq (by simp)
      simp only [zero_pow two_ne_zero, mul_zero, qPochhammerInf_zero_left, div_one] at h
      exact h
    have hzero2 : ∀ n : ℕ, e12Term a b 0 lam (n + 2) = 0 := fun n ↦ by
      simp only [e12Term_def]
      have hprod : ∏ k ∈ Finset.range (n + 2),
          (a + b * (0 : ℂ) ^ (2 * k + 1)) * (a * 0 - b * lam * (0 : ℂ) ^ (2 * k)) = 0 := by
        rw [Finset.prod_eq_zero_iff]
        refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        simp
      rw [hprod, zero_div]
    have hsum : Summable (e12Term a b 0 lam) := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
      have hn01 : n ≠ 0 ∧ n ≠ 1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact hzero2 m
    have hPhi_lam : e12Phi a b 0 lam = 1 - a * b * lam / (1 + lam) := by
      rw [e12Phi_def, ← hsum.sum_add_tsum_nat_add 2]
      have htail : (∑' k : ℕ, e12Term a b 0 lam (k + 2)) = 0 := by
        simp [hzero2]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one, e12Term_zero]
      have ht1 : e12Term a b 0 lam 1 = -a * b * lam / (1 + lam) := by
        simp [e12Term_def, qPochhammer_one]
        ring
      rw [ht1]
      ring
    have h1lam : 1 + lam ≠ 0 := by simpa using hlam 0
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      sub_zero, mul_one, hPhi0, hPhi_lam]
    field_simp [h1lam]
    ring
  · have hlam' : ∀ n : ℕ, 1 + (lam * q ^ 2) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
      simpa only [mul_assoc, ← pow_succ'] using hlam (n + 1)
    have heq1 := e12_eq1 (a := a) (b := b) hq ha2q hlam
    have heq2 := e12_eq2 (a := a) (b := b) hq ha2q hlam
    have hS_next : (a * q - b * lam) * (lam * (1 - b ^ 2 * q) * e12S a b q (lam * q ^ 2)) =
        (a * q - b * lam) * ((1 + lam) * e12Phi a b q lam -
          (1 - a * b * lam) * e12Phi a b q (lam * q ^ 2)) := by
      linear_combination b * lam * heq2 - heq1
    have hS_next' : lam * (1 - b ^ 2 * q) * e12S a b q (lam * q ^ 2) =
        (1 + lam) * e12Phi a b q lam - (1 - a * b * lam) * e12Phi a b q (lam * q ^ 2) :=
      mul_left_cancel₀ haql hS_next
    have heq1' := e12_eq1 (a := a) (b := b) hq ha2q hlam'
    have heq2' := e12_eq2 (a := a) (b := b) hq ha2q hlam'
    have hS_curr : (a * b * q ^ 2 - lam * q ^ 2) * (1 + lam * q ^ 2) *
        e12Phi a b q (lam * q ^ 2) +
        (lam * q ^ 2) * (1 - b ^ 2 * q) * (1 + lam * q ^ 2) * e12S a b q (lam * q ^ 2) =
        (a * q - b * (lam * q ^ 2)) * (b * q - a * (lam * q ^ 2)) *
          e12Phi a b q ((lam * q ^ 2) * q ^ 2) := by
      linear_combination b * q * heq1' - (lam * q ^ 2) * heq2'
    have hq4 : (lam * q ^ 2) * q ^ 2 = lam * q ^ 4 := by ring
    rw [hq4] at hS_curr
    have hcomb : (a * b * q ^ 2 - lam * q ^ 2) * (1 + lam * q ^ 2) * e12Phi a b q (lam * q ^ 2) +
        q ^ 2 * (1 + lam * q ^ 2) * ((1 + lam) * e12Phi a b q lam -
          (1 - a * b * lam) * e12Phi a b q (lam * q ^ 2)) =
        (a * q - b * lam * q ^ 2) * (b * q - a * lam * q ^ 2) * e12Phi a b q (lam * q ^ 4) := by
      linear_combination hS_curr - q ^ 2 * (1 + lam * q ^ 2) * hS_next'
    have hq2nz : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hmul_q2 : q ^ 2 * ((1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q lam) =
        q ^ 2 * ((1 - a * b) * (1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q (lam * q ^ 2) +
          (a - b * lam * q) * (b - a * lam * q) * e12Phi a b q (lam * q ^ 4)) := by
      linear_combination hcomb
    exact mul_left_cancel₀ hq2nz hmul_q2

/-- Three-term $q$-difference recurrence for `e12Phi` under `‖q‖ < 1`, `‖a^2 * q‖ < 1`,
`1 - b^2 * q ≠ 0`, and `∀ n, 1 + lam₀ * (q^2)^n ≠ 0`. -/
theorem e12Phi_three_term {a b q lam₀ : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (hlam₀ : ∀ n : ℕ, 1 + lam₀ * (q ^ 2) ^ n ≠ 0) :
    (1 + lam₀) * (1 + lam₀ * q ^ 2) * e12Phi a b q lam₀ =
      (1 - a * b) * (1 + lam₀) * (1 + lam₀ * q ^ 2) * e12Phi a b q (lam₀ * q ^ 2) +
        (a - b * lam₀ * q) * (b - a * lam₀ * q) * e12Phi a b q (lam₀ * q ^ 4) := by
  by_cases haql : a * q - b * lam₀ ≠ 0
  · exact e12Phi_three_term_ne hq ha2q hb2q haql hlam₀
  rw [not_ne_iff] at haql
  by_cases hb0 : b = 0
  · subst hb0
    rcases eq_or_ne q 0 with rfl | hq0
    · have h0 : ∀ lam : ℂ, e12Phi a 0 0 lam = 1 := fun lam ↦ by
        rw [e12Phi_def]
        have hzero : ∀ n : ℕ, e12Term a 0 0 lam (n + 1) = 0 := fun n ↦ by
          simp [e12Term_def]
        have hsum : Summable (e12Term a 0 0 lam) := by
          refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
          exact hzero m
        rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, e12Term_zero]
        simp [hzero]
      simp [h0]
    · have ha0 : a = 0 := by
        have hmul0 : a * q = 0 := by linear_combination haql
        exact (mul_eq_zero.mp hmul0).resolve_right hq0
      subst ha0
      have h0 : ∀ lam : ℂ, e12Phi 0 0 q lam = 1 := fun lam ↦ by
        rw [e12Phi_def]
        have hzero : ∀ n : ℕ, e12Term 0 0 q lam (n + 1) = 0 := fun n ↦ by
          simp [e12Term_def]
        have hsum : Summable (e12Term 0 0 q lam) := by
          refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
          exact hzero m
        rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, e12Term_zero]
        simp [hzero]
      simp [h0]
  · obtain ⟨r, hr, _, _, _, _, _, hbound⟩ := exists_ball_bound_e12 (b := b) hq ha2q hlam₀
    have hlam1 : ∀ n : ℕ, 1 + (lam₀ * q ^ 2) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
      simpa only [mul_assoc, ← pow_succ'] using hlam₀ (n + 1)
    have hlam2 : ∀ n : ℕ, 1 + (lam₀ * q ^ 4) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
      simpa only [show (lam₀ * q ^ 4) * (q ^ 2) ^ n = lam₀ * (q ^ 2) ^ (n + 2) by ring] using
        hlam₀ (n + 2)
    have hc0 := continuousAt_e12Phi (a := a) (b := b) hq ha2q hlam₀
    have hc1 : ContinuousAt (fun lam : ℂ ↦ e12Phi a b q (lam * q ^ 2)) lam₀ :=
      ContinuousAt.comp (f := fun lam : ℂ ↦ lam * q ^ 2)
        (continuousAt_e12Phi (a := a) (b := b) hq ha2q hlam1)
        ((continuous_id.mul continuous_const : Continuous fun lam : ℂ ↦ lam * q ^ 2).continuousAt)
    have hc2 : ContinuousAt (fun lam : ℂ ↦ e12Phi a b q (lam * q ^ 4)) lam₀ :=
      ContinuousAt.comp (f := fun lam : ℂ ↦ lam * q ^ 4)
        (continuousAt_e12Phi (a := a) (b := b) hq ha2q hlam2)
        ((continuous_id.mul continuous_const : Continuous fun lam : ℂ ↦ lam * q ^ 4).continuousAt)
    let seq : ℕ → ℂ := fun t ↦ lam₀ + (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ)
    have hseq_lim : Tendsto seq atTop (nhds lam₀) := by
      have hinv_real : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hinv : Tendsto (fun t : ℕ ↦ (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ)) atTop (nhds 0) := by
        have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_real
        simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using hcomp
      simpa [seq] using tendsto_const_nhds.add hinv
    have hseq_ball : ∀ᶠ t in atTop, seq t ∈ Metric.closedBall lam₀ r := by
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hseq_lim r hr).exists_forall_of_atTop
      exact ⟨N, fun t ht ↦ by rw [Metric.mem_closedBall]; exact (hN t ht).le⟩
    have hevent : ∀ᶠ t in atTop,
        (1 + seq t) * (1 + seq t * q ^ 2) * e12Phi a b q (seq t) =
          (1 - a * b) * (1 + seq t) * (1 + seq t * q ^ 2) * e12Phi a b q (seq t * q ^ 2) +
            (a - b * seq t * q) * (b - a * seq t * q) * e12Phi a b q (seq t * q ^ 4) := by
      filter_upwards [hseq_ball] with t ht
      have haql_t : a * q - b * seq t ≠ 0 := by
        intro h
        have hdiff : b * (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) = 0 := by
          dsimp [seq] at h
          linear_combination -h + haql
        have hnz : (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) ≠ 0 := by
          norm_cast
          exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t))
        exact hb0 ((mul_eq_zero.mp hdiff).resolve_right hnz)
      have hlam_t : ∀ n : ℕ, 1 + seq t * (q ^ 2) ^ n ≠ 0 :=
        (hbound (seq t) (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht)).1
      exact e12Phi_three_term_ne hq ha2q hb2q haql_t hlam_t
    have hlhs_cont : ContinuousAt (fun lam : ℂ ↦
        (1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q lam) lam₀ :=
      ((continuous_const.add continuous_id).mul
        (continuous_const.add (continuous_id.mul continuous_const))).continuousAt.mul hc0
    have hrhs_cont : ContinuousAt (fun lam : ℂ ↦
        (1 - a * b) * (1 + lam) * (1 + lam * q ^ 2) * e12Phi a b q (lam * q ^ 2) +
          (a - b * lam * q) * (b - a * lam * q) * e12Phi a b q (lam * q ^ 4)) lam₀ := by
      refine ContinuousAt.add ?_ ?_
      · refine (((continuous_const.mul (continuous_const.add continuous_id)).mul
          (continuous_const.add (continuous_id.mul continuous_const))).continuousAt).mul hc1
      · refine (((continuous_const.sub
            ((continuous_const.mul continuous_id).mul continuous_const)).mul
          (continuous_const.sub
            ((continuous_const.mul continuous_id).mul continuous_const))).continuousAt).mul hc2
    exact tendsto_nhds_unique
      ((hlhs_cont.tendsto.comp hseq_lim).congr' (hevent.mono fun t h ↦ h))
      (hrhs_cont.tendsto.comp hseq_lim)

/-! ### Pincherle sequence $F_k$ and continuants invariants -/

/-- Pincherle minimal-solution sequence `F_k` for `entry12CF`. -/
noncomputable def e12F (a b q : ℂ) : ℕ → ℂ
  | 0 => qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      (2 * e12Phi a b q 1 - (1 - a * b) * e12Phi a b q (q ^ 2))
  | k + 1 => qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) * e12Phi a b q ((q ^ 2) ^ (k + 1))

/-- Value of `e12F` at `0`. -/
theorem e12F_zero (a b q : ℂ) :
    e12F a b q 0 = qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      (2 * e12Phi a b q 1 - (1 - a * b) * e12Phi a b q (q ^ 2)) := by
  rfl

/-- Value of `e12F` at `k + 1`. -/
theorem e12F_succ (a b q : ℂ) (k : ℕ) :
    e12F a b q (k + 1) =
      qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) * e12Phi a b q ((q ^ 2) ^ (k + 1)) := by
  rfl

private lemma e12F_recurrence_zero {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) :
    e12F a b q 0 = (1 - a * b) * e12F a b q 1 +
      (a - b * q) * (b - a * q) * e12F a b q 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 : ∀ n : ℕ, 1 + (1 : ℂ) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · intro h
      have hpow : (q ^ 2) ^ n = -1 := by linear_combination h
      have hlt : ‖(q ^ 2) ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 hn
      rw [hpow, norm_neg, norm_one] at hlt
      linarith
  have hrec := e12Phi_three_term (a := a) (b := b) hq ha2q hb2q h1
  simp only [one_mul, mul_one, show (1 : ℂ) + 1 = 2 by norm_num] at hrec
  have hinf2 : qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      (1 + q ^ 2) * qPochhammerInf (-(q ^ 4)) (q ^ 2) := by
    have hs := qPochhammerInf_eq_mul_shift hq2 (-(q ^ 2))
    simpa [sub_neg_eq_add, show -(q ^ 2) * q ^ 2 = -(q ^ 4) by ring] using hs
  have hpow2 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hmul : qPochhammerInf (-(q ^ 4)) (q ^ 2) *
      (2 * (1 + q ^ 2) * e12Phi a b q 1) =
      qPochhammerInf (-(q ^ 4)) (q ^ 2) *
        ((1 - a * b) * 2 * (1 + q ^ 2) * e12Phi a b q (q ^ 2) +
          (a - b * q) * (b - a * q) * e12Phi a b q (q ^ 4)) := by
    rw [hrec]
  simp only [e12F, zero_add, pow_one, hpow2]
  rw [hinf2]
  linear_combination hmul

private lemma e12F_recurrence_succ {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (k : ℕ) :
    e12F a b q (k + 1) =
      (entry12Pair a b q k).b * e12F a b q (k + 2) +
        (entry12Pair a b q (k + 1)).a * e12F a b q (k + 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlam : ∀ n : ℕ, 1 + (q ^ 2) ^ (k + 1) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    intro h
    have hpow : (q ^ 2) ^ (k + 1 + n) = -1 := by
      have : (q ^ 2) ^ (k + 1) * (q ^ 2) ^ n = (q ^ 2) ^ (k + 1 + n) := by rw [← pow_add]
      linear_combination h + this
    have hlt : ‖(q ^ 2) ^ (k + 1 + n)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (by omega)
    rw [hpow, norm_neg, norm_one] at hlt
    linarith
  have hrec := e12Phi_three_term (a := a) (b := b) hq ha2q hb2q hlam
  have hinf1 : qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) =
      (1 + (q ^ 2) ^ (k + 1)) * qPochhammerInf (-((q ^ 2) ^ (k + 2))) (q ^ 2) := by
    have hs := qPochhammerInf_eq_mul_shift hq2 (-((q ^ 2) ^ (k + 1)))
    simpa only [sub_neg_eq_add, show -((q ^ 2) ^ (k + 1)) * q ^ 2 = -((q ^ 2) ^ (k + 2)) by ring]
      using hs
  have hinf2 : qPochhammerInf (-((q ^ 2) ^ (k + 2))) (q ^ 2) =
      (1 + (q ^ 2) ^ (k + 2)) * qPochhammerInf (-((q ^ 2) ^ (k + 3))) (q ^ 2) := by
    have hs := qPochhammerInf_eq_mul_shift hq2 (-((q ^ 2) ^ (k + 2)))
    simpa only [sub_neg_eq_add, show -((q ^ 2) ^ (k + 2)) * q ^ 2 = -((q ^ 2) ^ (k + 3)) by ring]
      using hs
  have hpow1 : (q ^ 2) ^ (k + 1) * q ^ 2 = (q ^ 2) ^ (k + 2) := by ring
  have hpow2 : (q ^ 2) ^ (k + 1) * q ^ 4 = (q ^ 2) ^ (k + 3) := by ring
  have hq2k : (q ^ 2) ^ (k + 1) = q ^ (2 * (k + 1)) := by ring
  have hq2k1 : (q ^ 2) ^ (k + 1) * q = q ^ (2 * (k + 1) + 1) := by ring
  rw [hpow1, hpow2] at hrec
  have hmul := congrArg (fun x ↦ qPochhammerInf (-((q ^ 2) ^ (k + 3))) (q ^ 2) * x) hrec
  simp only [e12F, entry12Pair]
  rw [hinf1, hinf2, ← hq2k, ← hq2k1]
  linear_combination hmul

/-- Pincherle invariant for denominator continuants:
`B_{n+1} F_{n+1} + a_n B_n F_{n+2} = F_0`. -/
theorem entry12_dens_inv {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (n : ℕ) :
    (entry12CF a b q).dens (n + 1) * e12F a b q (n + 1) +
      (entry12Pair a b q n).a * (entry12CF a b q).dens n * e12F a b q (n + 2) =
      e12F a b q 0 := by
  induction n with
  | zero =>
    rw [entry12_dens_one, entry12_dens_zero, mul_one]
    have ha0 : (entry12Pair a b q 0).a = (a - b * q) * (b - a * q) := by
      simp [entry12Pair]
    rw [ha0]
    exact (e12F_recurrence_zero hq ha2q hb2q).symm
  | succ k ih =>
    rw [entry12_dens_succ_succ]
    simp only [Nat.add_assoc] at ih ⊢
    have hrec := e12F_recurrence_succ hq ha2q hb2q k (a := a) (b := b)
    linear_combination ih - (entry12CF a b q).dens (k + 1) * hrec

/-- Pincherle invariant for numerator continuants:
`A_{n+1} F_{n+1} + a_n A_n F_{n+2} = F_1`. -/
theorem entry12_nums_inv {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (n : ℕ) :
    (entry12CF a b q).nums (n + 1) * e12F a b q (n + 1) +
      (entry12Pair a b q n).a * (entry12CF a b q).nums n * e12F a b q (n + 2) =
      e12F a b q 1 := by
  induction n with
  | zero =>
    rw [entry12_nums_one, entry12_nums_zero, mul_zero, zero_mul, add_zero, one_mul]
  | succ k ih =>
    rw [entry12_nums_succ_succ]
    simp only [Nat.add_assoc] at ih ⊢
    have hrec := e12F_recurrence_succ hq ha2q hb2q k (a := a) (b := b)
    linear_combination ih - (entry12CF a b q).nums (k + 1) * hrec

end Papers.arxiv_2607_13600

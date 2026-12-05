module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pascal Jelinek, "Binomial coefficients coprime to 6", arXiv:2608.08098 (2026-08-08),
https://arxiv.org/abs/2608.08098. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.08098/README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Lucas's Theorem, Wilson's Bounds, Stein's Scaling Function, and Singmaster's Theorem

Formalization of Section 1 of Pascal Jelinek, *Binomial coefficients coprime to 6*,
arXiv:2608.08098, covering binomial counting functions, CRT partitions modulo $6$, Lucas's theorem,
base-$p$ recurrences, Wilson's bounds, the repaired Stein scaling theorem (with a counterexample to
nowhere differentiability), and Singmaster's theorem.

## Main declarations

- `Nat.binomNonDivCount`, `Nat.binomCoprimeCount`, `Nat.binomDvdCount`, `Nat.binomGcdEqCount`:
  counting functions for $\{0 \le m \le n < N : \dots\}$ and CRT partitions mod $6$.
- `Nat.Prime.choose_modEq_prod_digits`, `Nat.Prime.not_dvd_choose_iff_digits_le`: Lucas's theorem.
- `Nat.Prime.binomNonDivCount_prime_pow`, `Nat.Prime.binomNonDivCount_mul_prime_pow_add`,
  `Nat.Prime.binomNonDivCount_mul_prime`: base-$p$ recurrences.
- `Nat.Prime.binomNonDivCount_le_rpow`, `Nat.Prime.half_rpow_lt_binomNonDivCount`: Wilson bounds.
- `Real.steinExponent`, `Real.one_lt_steinExponent_lt_two`, `Real.steinInterp`,
  `Real.steinScaleLimit`, `Real.steinCoeff`, `Real.exists_continuous_periodic_stein_coeff`:
  repaired Stein scaling theorem.
- `Real.not_exists_continuous_nowhereDifferentiable_stein`,
  `Real.not_exists_continuous_nowhereDifferentiable_stolarsky_two`: nowhere-differentiability
  counterexamples.
- `Nat.tendsto_singmaster_dvd`, `Nat.tendsto_six_dvd_binom`,
  `Nat.binomGcdEqCount_six_two_bounds`, `Nat.binomCoprimeCount_six_trivial_le`: Singmaster & CRT.

## Source correspondence

- `main.tex`: lines 45–48 (`Nat.tendsto_singmaster_dvd`),
  `\label{Lucasthm}` (`Nat.Prime.choose_modEq_prod_digits`,
  `Nat.Prime.not_dvd_choose_iff_digits_le`), `\label{thm_Stein}` / lines 59–70
  (`Real.exists_continuous_periodic_stein_coeff`, Wilson bounds, nowhere-differentiability
  counterexamples), lines 78–79, 88 (`Nat.tendsto_six_dvd_binom`,
  `Nat.binomGcdEqCount_six_two_bounds`, `Nat.binomCoprimeCount_six_trivial_le`).
-/

@[expose] public section

namespace Papers.arxiv_2608_08098

namespace Nat

/-! ### Binomial Counting Functions & CRT Partitions -/

/-- Number of pairs $(m, n)$ with $0 \le m \le n < N$ such that $p \nmid \binom{n}{m}$. -/
def binomNonDivCount (p N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ ¬ p ∣ n.choose m).card
/-- Number of pairs $(m, n)$ with $0 \le m \le n < N$ such that $\gcd(\binom{n}{m}, d) = 1$. -/
def binomCoprimeCount (d N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ Nat.Coprime (n.choose m) d).card
/-- Number of pairs $(m, n)$ with $0 \le m \le n < N$ such that $d \mid \binom{n}{m}$. -/
def binomDvdCount (d N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ d ∣ n.choose m).card
/-- Number of pairs $(m, n)$ with $0 \le m \le n < N$ such that $\gcd(\binom{n}{m}, d) = g$. -/
def binomGcdEqCount (d g N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ Nat.gcd (n.choose m) d = g).card
theorem binomNonDivCount_def (p N : ℕ) : binomNonDivCount p N =
    ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ ¬ p ∣ n.choose m).card := rfl
theorem binomCoprimeCount_def (d N : ℕ) : binomCoprimeCount d N = ∑ n ∈ Finset.range N,
    ((Finset.range (n + 1)).filter fun m ↦ Nat.Coprime (n.choose m) d).card := rfl
theorem binomDvdCount_def (d N : ℕ) : binomDvdCount d N =
    ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ d ∣ n.choose m).card := rfl
theorem binomGcdEqCount_def (d g N : ℕ) : binomGcdEqCount d g N = ∑ n ∈ Finset.range N,
    ((Finset.range (n + 1)).filter fun m ↦ Nat.gcd (n.choose m) d = g).card := rfl
@[simp] theorem binomNonDivCount_zero (p : ℕ) : binomNonDivCount p 0 = 0 := rfl
@[simp] theorem binomCoprimeCount_zero (d : ℕ) : binomCoprimeCount d 0 = 0 := rfl
@[simp] theorem binomDvdCount_zero (d : ℕ) : binomDvdCount d 0 = 0 := rfl
@[simp] theorem binomGcdEqCount_zero (d g : ℕ) : binomGcdEqCount d g 0 = 0 := rfl
private lemma sum_range_add_one (N : ℕ) : ∑ n ∈ Finset.range N, (n + 1) = N * (N + 1) / 2 := by
  have h2 : 2 * ∑ n ∈ Finset.range N, (n + 1) = N * (N + 1) := by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← h2, Nat.mul_div_cancel_left _ (by decide)]
@[simp] theorem binomNonDivCount_one_left (N : ℕ) : binomNonDivCount 1 N = 0 := by
  simp [binomNonDivCount_def]
@[simp] theorem binomCoprimeCount_one (d : ℕ) : binomCoprimeCount d 1 = 1 := by
  simp [binomCoprimeCount_def, Finset.range_one, Finset.filter_singleton]
@[simp] theorem binomCoprimeCount_one_left (N : ℕ) : binomCoprimeCount 1 N = N * (N + 1) / 2 := by
  simp [binomCoprimeCount_def, sum_range_add_one]
@[simp] theorem binomDvdCount_one_left (N : ℕ) : binomDvdCount 1 N = N * (N + 1) / 2 := by
  simp [binomDvdCount_def, sum_range_add_one]
@[simp] theorem binomNonDivCount_one_right (p : ℕ) :
    binomNonDivCount p 1 = if p = 1 then 0 else 1 := by
  by_cases hp : p = 1 <;> simp [binomNonDivCount_def, Finset.range_one, Finset.filter_singleton, hp]
@[simp] theorem binomDvdCount_one_right (d : ℕ) : binomDvdCount d 1 = if d = 1 then 1 else 0 := by
  by_cases hd : d = 1 <;> simp [binomDvdCount_def, Finset.range_one, Finset.filter_singleton, hd]
@[simp] theorem binomGcdEqCount_one_right (d g : ℕ) :
    binomGcdEqCount d g 1 = if g = 1 then 1 else 0 := by
  by_cases hg : g = 1 <;>
    simp [binomGcdEqCount_def, Finset.range_one, Finset.filter_singleton, hg, eq_comm]
theorem binomNonDivCount_mono (p : ℕ) : Monotone (binomNonDivCount p) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem binomCoprimeCount_mono (d : ℕ) : Monotone (binomCoprimeCount d) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem binomDvdCount_mono (d : ℕ) : Monotone (binomDvdCount d) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem binomGcdEqCount_mono (d g : ℕ) : Monotone (binomGcdEqCount d g) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem binomNonDivCount_succ (p N : ℕ) : binomNonDivCount p (N + 1) =
    binomNonDivCount p N + ((Finset.range (N + 1)).filter fun m ↦ ¬ p ∣ N.choose m).card := by
  simp [binomNonDivCount_def, Finset.sum_range_succ]
theorem binomNonDivCount_add_binomDvdCount (d N : ℕ) :
    binomNonDivCount d N + binomDvdCount d N = N * (N + 1) / 2 := by
  rw [binomNonDivCount_def, binomDvdCount_def, ← Finset.sum_add_distrib, ← sum_range_add_one]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]
/-- For a prime $p$, `binomNonDivCount p N = binomCoprimeCount p N`. -/
theorem binomNonDivCount_eq_binomCoprimeCount {p : ℕ} (hp : p.Prime) (N : ℕ) :
    binomNonDivCount p N = binomCoprimeCount p N :=
  Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card
    (Finset.filter_congr fun _ _ ↦ (Nat.coprime_comm.trans hp.coprime_iff_not_dvd).symm)
private lemma gcd_six_cases (a : ℕ) :
    Nat.gcd a 6 = 1 ∨ Nat.gcd a 6 = 2 ∨ Nat.gcd a 6 = 3 ∨ Nat.gcd a 6 = 6 := by
  have hle : Nat.gcd a 6 ≤ 6 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right a 6)
  have hdvd : Nat.gcd a 6 ∣ 6 := Nat.gcd_dvd_right a 6
  interval_cases h : Nat.gcd a 6 <;> simp_all
/-- Partition of binomial coefficients with $0 \le m \le n < N$ by their $\gcd$ with $6$. -/
theorem binomCoprimeCount_six_add_gcdEqCount_add_dvdCount (N : ℕ) :
    binomCoprimeCount 6 N + binomGcdEqCount 6 2 N +
        binomGcdEqCount 6 3 N + binomDvdCount 6 N = N * (N + 1) / 2 := by
  simp only [binomCoprimeCount_def, binomGcdEqCount_def, binomDvdCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib, ← sum_range_add_one]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  conv_rhs => rw [← Finset.card_range (n + 1), Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h6 : 6 ∣ n.choose m ↔ Nat.gcd (n.choose m) 6 = 6 :=
    ⟨Nat.gcd_eq_right, fun h ↦ h ▸ Nat.gcd_dvd_left _ 6⟩
  simp only [Nat.Coprime, h6]; rcases gcd_six_cases (n.choose m) with h | h | h | h <;> simp [h]
private lemma binomCoprimeCount_six_add_gcdEqCount_eq {d g : ℕ} (hd6 : d ∣ 6)
    (hg : g = 2 ∨ g = 3)
    (hchar : ∀ x, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 → (¬ d ∣ x ↔ x = 1 ∨ x = g)) (N : ℕ) :
    binomCoprimeCount 6 N + binomGcdEqCount 6 g N = binomNonDivCount d N := by
  classical
  simp only [binomCoprimeCount_def, binomGcdEqCount_def, binomNonDivCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff : d ∣ n.choose m ↔ d ∣ Nat.gcd (n.choose m) 6 :=
    ⟨fun h ↦ Nat.dvd_gcd h hd6, fun h ↦ h.trans (Nat.gcd_dvd_left _ 6)⟩
  simp only [Nat.Coprime, hiff]; have hc := hchar _ (gcd_six_cases (n.choose m))
  rcases hg with rfl | rfl <;>
    rcases gcd_six_cases (n.choose m) with h | h | h | h <;> simp only [h] at hc ⊢ <;>
    by_cases h1 : (Nat.gcd (n.choose m) 6 = 1) <;>
    by_cases h2 : (Nat.gcd (n.choose m) 6 = 2) <;>
    by_cases h3 : (Nat.gcd (n.choose m) 6 = 3) <;> simp_all
theorem binomGcdEqCount_six_two_eq (N : ℕ) :
    binomGcdEqCount 6 2 N = binomNonDivCount 3 N - binomCoprimeCount 6 N := by
  have h := binomCoprimeCount_six_add_gcdEqCount_eq (d := 3) (g := 2) (by decide) (Or.inl rfl)
    (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> decide) N; omega
theorem binomGcdEqCount_six_three_eq (N : ℕ) :
    binomGcdEqCount 6 3 N = binomNonDivCount 2 N - binomCoprimeCount 6 N := by
  have h := binomCoprimeCount_six_add_gcdEqCount_eq (d := 2) (g := 3) (by decide) (Or.inr rfl)
    (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> decide) N; omega

/-! ### Lucas's Theorem -/
/-- **Lucas's Theorem**: for prime $p$, $m \le n$, and $n < p^{k+1}$, $\binom{n}{m}$ is congruent
modulo $p$ to the product of $\binom{n_i}{m_i}$ over base-$p$ digits $0 \le i \le k$. -/
theorem Prime.choose_modEq_prod_digits {p n m k : ℕ} (hp : p.Prime)
    (hmn : m ≤ n) (hn : n < p ^ (k + 1)) :
    n.choose m ≡ ∏ i ∈ Finset.range (k + 1), (n / p ^ i % p).choose (m / p ^ i % p) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  exact _root_.Choose.choose_modEq_prod_range_choose_nat hn (hmn.trans_lt hn)
private lemma base_p_digit_sum_eq {p n k : ℕ} (hn : n < p ^ k) :
    ∑ i ∈ Finset.range k, (n / p ^ i % p) * p ^ i = n := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn]
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hsum : ∑ i ∈ Finset.range k, (n / p ^ (i + 1) % p) * p ^ (i + 1) =
        (∑ i ∈ Finset.range k, ((n / p) / p ^ i % p) * p ^ i) * p := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm p (p ^ i), ← mul_assoc]
    rw [hsum, ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), Nat.div_add_mod']
/-- **Lucas's Non-Divisibility Criterion**: for prime $p$, $p \nmid \binom{n}{m}$ iff every
base-$p$ digit of $m$ is at most the corresponding base-$p$ digit of $n$. -/
theorem Prime.not_dvd_choose_iff_digits_le {p n m : ℕ} (hp : p.Prime) :
    ¬ p ∣ n.choose m ↔ ∀ i, m / p ^ i % p ≤ n / p ^ i % p := by
  constructor
  · intro hndvd i
    have hpos : 0 < n.choose m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hmn : m ≤ n := by
      by_contra hlt; exact absurd (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)) hpos.ne'
    obtain ⟨k, hk⟩ : ∃ k, n < p ^ (k + 1) :=
      ⟨n, (Nat.lt_succ_self n).trans (Nat.lt_pow_self hp.one_lt)⟩
    rcases lt_or_ge i (k + 1) with hi | hi
    · have hmod := Prime.choose_modEq_prod_digits hp hmn hk
      have hndvd_prod : ¬ p ∣ ∏ j ∈ Finset.range (k + 1),
          (n / p ^ j % p).choose (m / p ^ j % p) := by
        rw [Nat.ModEq] at hmod; rwa [Nat.dvd_iff_mod_eq_zero, ← hmod, ← Nat.dvd_iff_mod_eq_zero]
      have hndvd_i : ¬ p ∣ (n / p ^ i % p).choose (m / p ^ i % p) := fun hdvd ↦
        hndvd_prod (dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)))
      by_contra hgt; exact hndvd_i (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt) ▸ dvd_zero p)
    · have hpi : n < p ^ i := hk.trans_le (Nat.pow_le_pow_right hp.pos hi)
      rw [Nat.div_eq_of_lt (hmn.trans_lt hpi), Nat.div_eq_of_lt hpi]
  · intro hdig
    have hnk : n < p ^ (max n m + 1) :=
      (Nat.le_max_left n m).trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt))
    have hmk : m < p ^ (max n m + 1) :=
      (Nat.le_max_right n m).trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt))
    have hmn : m ≤ n := by
      conv_lhs => rw [← base_p_digit_sum_eq hmk]
      conv_rhs => rw [← base_p_digit_sum_eq hnk]
      exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hdig i)
    have hmod := Prime.choose_modEq_prod_digits hp hmn hnk; rw [Nat.ModEq] at hmod; intro hdvd
    have h0 : p ∣ ∏ i ∈ Finset.range (max n m + 1), (n / p ^ i % p).choose (m / p ^ i % p) := by
      rw [Nat.dvd_iff_mod_eq_zero, ← hmod, Nat.mod_eq_zero_of_dvd hdvd]
    obtain ⟨i, _, hi⟩ := (_root_.Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h0
    have hdvd_fac : p ∣ Nat.factorial (n / p ^ i % p) := by
      rw [← Nat.choose_mul_factorial_mul_factorial (hdig i)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _
    rw [hp.dvd_factorial] at hdvd_fac; have := Nat.mod_lt (n / p ^ i) hp.pos; omega

/-! ### Exact Base-$p$ Recurrence & Wilson's Bounds -/
private def rowCount (p n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun m ↦ ¬ p ∣ n.choose m).card
private lemma digit_mul_pow_add {p q s k i : ℕ} (hp : 0 < p) (hs : s < p ^ k) :
    (q * p ^ k + s) / p ^ i % p = if i < k then s / p ^ i % p else q / p ^ (i - k) % p := by
  split_ifs with hi
  · have hpow : p ^ k = p ^ (i + 1) * p ^ (k - (i + 1)) := by rw [← pow_add]; congr 1; omega
    have hdiv : (q * p ^ k + s) / p ^ i = q * p ^ (k - (i + 1)) * p + s / p ^ i := by
      rw [hpow, pow_succ p i, add_comm (q * _), show q * (p ^ i * p * p ^ (k - (i + 1))) =
        q * p ^ (k - (i + 1)) * p * p ^ i by ring, Nat.add_mul_div_right _ _ (pow_pos hp i),
        add_comm]
    rw [hdiv, add_comm, Nat.add_mul_mod_self_right]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hi)
    rw [add_comm j k, Nat.add_sub_cancel_left, pow_add, ← Nat.div_div_eq_div_mul,
      add_comm, Nat.add_mul_div_right _ _ (pow_pos hp k), Nat.div_eq_of_lt hs, zero_add]
private lemma not_dvd_choose_mul_pow_add {p : ℕ} (hp : p.Prime) {k q s m : ℕ} (hs : s < p ^ k) :
    ¬ p ∣ (q * p ^ k + s).choose m ↔ ¬ p ∣ q.choose (m / p ^ k) ∧ ¬ p ∣ s.choose (m % p ^ k) := by
  simp only [Prime.not_dvd_choose_iff_digits_le hp]
  have hm_lt : m % p ^ k < p ^ k := Nat.mod_lt m (pow_pos hp.pos k)
  have hm_eq : m = m / p ^ k * p ^ k + m % p ^ k := by rw [mul_comm, Nat.div_add_mod]
  constructor
  · intro h; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := h (k + j); conv_lhs at hj => rw [hm_eq]
      rw [digit_mul_pow_add hp.pos hm_lt, digit_mul_pow_add hp.pos hs] at hj
      split_ifs at hj <;> [omega; rwa [Nat.add_sub_cancel_left] at hj]
    · rcases lt_or_ge i k with hi | hi
      · have hi' := h i; conv_lhs at hi' => rw [hm_eq]
        rw [digit_mul_pow_add hp.pos hm_lt, digit_mul_pow_add hp.pos hs] at hi'
        split_ifs at hi' with hlt <;> [exact hi'; exact absurd hi hlt]
      · rw [Nat.div_eq_of_lt (hm_lt.trans_le (Nat.pow_le_pow_right hp.pos hi)), Nat.zero_mod]
        exact Nat.zero_le _
  · rintro ⟨hq, hs_dig⟩ i; conv_lhs => rw [hm_eq]
    rw [digit_mul_pow_add hp.pos hm_lt, digit_mul_pow_add hp.pos hs]
    split_ifs with hi; exacts [hs_dig i, hq (i - k)]
private lemma rowCount_mul_prime_pow_add {p : ℕ} (hp : p.Prime) (k q s : ℕ) (hs : s < p ^ k) :
    rowCount p (q * p ^ k + s) = rowCount p q * rowCount p s := by
  simp only [rowCount]; set A := (Finset.range (q + 1)).filter fun t ↦ ¬ p ∣ q.choose t
  set B := (Finset.range (s + 1)).filter fun u ↦ ¬ p ∣ s.choose u
  set C := (Finset.range (q * p ^ k + s + 1)).filter fun m ↦ ¬ p ∣ (q * p ^ k + s).choose m
  have hle_nd : ∀ {a b : ℕ}, ¬ p ∣ a.choose b → b ≤ a := fun h ↦ by
    by_contra hlt; exact h (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt) ▸ dvd_zero p)
  rw [← Finset.card_product]
  refine Finset.card_bij (fun m _ ↦ (m / p ^ k, m % p ^ k)) ?_ (fun m1 _ m2 _ h ↦ ?_) ?_
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range, not_dvd_choose_mul_pow_add hp hs] at hm
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, A, B]
    exact ⟨⟨Nat.lt_succ_of_le (hle_nd hm.2.1), hm.2.1⟩, ⟨Nat.lt_succ_of_le (hle_nd hm.2.2), hm.2.2⟩⟩
  · simp only [Prod.mk.injEq] at h
    rw [← Nat.div_add_mod m1 (p ^ k), ← Nat.div_add_mod m2 (p ^ k), h.1, h.2]
  · rintro ⟨t, u⟩ htu
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, A, B] at htu
    have hu_lt : u < p ^ k := (Nat.lt_succ_iff.mp htu.2.1).trans_lt hs
    refine ⟨t * p ^ k + u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, C]
      refine ⟨Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_right _
          (Nat.lt_succ_iff.mp htu.1.1)) (Nat.lt_succ_iff.mp htu.2.1)), ?_⟩
      rw [not_dvd_choose_mul_pow_add hp hs, add_comm (t * p ^ k),
        Nat.add_mul_div_right _ _ (pow_pos hp.pos k), Nat.div_eq_of_lt hu_lt, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]; exact ⟨htu.1.2, htu.2.2⟩
    · simp only [add_comm (t * p ^ k), Nat.add_mul_div_right _ _ (pow_pos hp.pos k),
        Nat.div_eq_of_lt hu_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
private lemma rowCount_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) : rowCount p n = n + 1 := by
  simp only [rowCount]; trans (Finset.range (n + 1)).card
  · refine congrArg Finset.card (Finset.filter_eq_self.mpr fun m hm hdvd ↦ ?_)
    have hdvd_fac : p ∣ Nat.factorial n := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    rw [hp.dvd_factorial] at hdvd_fac; omega
  · exact Finset.card_range (n + 1)
private lemma binomNonDivCount_of_le_prime {p d : ℕ} (hp : p.Prime) (hd : d ≤ p) :
    binomNonDivCount p d = d * (d + 1) / 2 := by
  rw [← sum_range_add_one]
  exact Finset.sum_congr rfl fun n hn ↦ rowCount_of_lt hp ((Finset.mem_range.mp hn).trans_le hd)
private lemma rowCount_le_prime_pow {p k n : ℕ} (hp : p.Prime) (hn : n < p ^ k) :
    rowCount p n ≤ p ^ k := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn, rowCount_of_lt hp hp.pos]
  | succ k ih =>
    have hsplit : n = n / p * p + n % p := by rw [mul_comm, Nat.div_add_mod]
    have hr : n % p < p := Nat.mod_lt _ hp.pos
    have hrc : rowCount p n = rowCount p (n / p) * rowCount p (n % p) := by
      simpa only [pow_one, ← hsplit] using
        rowCount_mul_prime_pow_add hp 1 (n / p) (n % p) (by simpa using hr)
    rw [hrc, rowCount_of_lt hp hr, pow_succ]
    exact Nat.mul_le_mul (ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))) hr
private lemma sum_range_mul_eq (f : ℕ → ℕ) (q m : ℕ) : ∑ n ∈ Finset.range (q * m), f n =
    ∑ a ∈ Finset.range q, ∑ s ∈ Finset.range m, f (a * m + s) := by
  induction q with | zero => simp | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
/-- Multiplying $N$ by a prime $p$ scales `binomNonDivCount p` by $p(p + 1) / 2$. -/
theorem Prime.binomNonDivCount_mul_prime {p : ℕ} (hp : p.Prime) (m : ℕ) :
    binomNonDivCount p (p * m) = (p * (p + 1) / 2) * binomNonDivCount p m := by
  change ∑ n ∈ Finset.range (p * m), rowCount p n =
    (p * (p + 1) / 2) * ∑ n ∈ Finset.range m, rowCount p n
  rw [mul_comm p m, sum_range_mul_eq]
  have h1 : ∀ a ∈ Finset.range m, ∑ s ∈ Finset.range p, rowCount p (a * p + s) =
      (p * (p + 1) / 2) * rowCount p a := fun a _ ↦ by
    rw [Finset.sum_congr rfl fun s hs ↦ by
      have hslt : s < p := Finset.mem_range.mp hs
      have hrc := rowCount_mul_prime_pow_add hp 1 a s (by simpa using hslt)
      simp only [pow_one] at hrc; rw [hrc, rowCount_of_lt hp hslt], ← Finset.mul_sum,
      sum_range_add_one, mul_comm]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
/-- Exact formula at prime powers: `binomNonDivCount p (p ^ k) = (p * (p + 1) / 2) ^ k`. -/
theorem Prime.binomNonDivCount_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    binomNonDivCount p (p ^ k) = (p * (p + 1) / 2) ^ k := by
  induction k with | zero => simp [hp.ne_one] | succ k ih =>
    rw [pow_succ', Prime.binomNonDivCount_mul_prime hp, ih, pow_succ']
private lemma binomNonDivCount_mul_prime_pow_add_gen {p : ℕ} (hp : p.Prime) (k q r : ℕ)
    (hr : r ≤ p ^ k) : binomNonDivCount p (q * p ^ k + r) =
      binomNonDivCount p q * (p * (p + 1) / 2) ^ k + rowCount p q * binomNonDivCount p r := by
  have hblk : ∀ m, ∑ a ∈ Finset.range m, ∑ s ∈ Finset.range (p ^ k), rowCount p (a * p ^ k + s) =
      binomNonDivCount p m * (p * (p + 1) / 2) ^ k := fun m ↦ by
    have h : ∀ a ∈ Finset.range m, ∑ s ∈ Finset.range (p ^ k), rowCount p (a * p ^ k + s) =
        rowCount p a * (p * (p + 1) / 2) ^ k := fun a _ ↦ by
      rw [Finset.sum_congr rfl fun s hs ↦
          rowCount_mul_prime_pow_add hp k a s (Finset.mem_range.mp hs),
        ← Finset.mul_sum]; exact congrArg (rowCount p a * ·) (Prime.binomNonDivCount_prime_pow hp k)
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul]; rfl
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · change ∑ n ∈ Finset.range (q * p ^ k + p ^ k), rowCount p n = _
    rw [← Nat.succ_mul, sum_range_mul_eq, hblk (q + 1),
      show binomNonDivCount p (q + 1) = binomNonDivCount p q + rowCount p q from
        binomNonDivCount_succ p q, add_mul, Prime.binomNonDivCount_prime_pow hp]
  · change ∑ n ∈ Finset.range (q * p ^ k + r), rowCount p n = _
    rw [Finset.sum_range_add, sum_range_mul_eq, hblk q]; congr 1
    rw [Finset.sum_congr rfl fun s hs ↦
      rowCount_mul_prime_pow_add hp k q s ((Finset.mem_range.mp hs).trans hr_lt), ← Finset.mul_sum]
    rfl
private lemma binomNonDivCount_mul_prime_pow_add_le {p : ℕ} (hp : p.Prime) {d r k : ℕ}
    (hd : d < p) (hr : r ≤ p ^ k) : binomNonDivCount p (d * p ^ k + r) =
      (d * (d + 1) / 2) * (p * (p + 1) / 2) ^ k + (d + 1) * binomNonDivCount p r := by
  rw [binomNonDivCount_mul_prime_pow_add_gen hp k d r hr,
    binomNonDivCount_of_le_prime hp hd.le, rowCount_of_lt hp hd]
/-- Base-$p$ block decomposition of `binomNonDivCount` at `d * p ^ k + r`. -/
theorem Prime.binomNonDivCount_mul_prime_pow_add {p : ℕ} (hp : p.Prime) {d r k : ℕ}
    (hd : d < p) (hr : r < p ^ k) : binomNonDivCount p (d * p ^ k + r) =
      (d * (d + 1) / 2) * (p * (p + 1) / 2) ^ k + (d + 1) * binomNonDivCount p r :=
  binomNonDivCount_mul_prime_pow_add_le hp hd hr.le
private lemma cast_mul_succ_div_two (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring

end Nat

namespace Real

/-- Scaling exponent $\theta_p = \log(p(p + 1) / 2) / \log p$ for prime $p$. -/
noncomputable def steinExponent (p : ℕ) : ℝ :=
  Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p
theorem steinExponent_def (p : ℕ) :
    steinExponent p = Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p := rfl
/-- For every prime $p$, $1 < \theta_p < 2$. -/
theorem one_lt_steinExponent_lt_two {p : ℕ} (hp : p.Prime) :
    1 < steinExponent p ∧ steinExponent p < 2 := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le; have hlogp := Real.log_pos hp1
  have hq := Nat.cast_mul_succ_div_two p; rw [steinExponent_def]
  refine ⟨(one_lt_div hlogp).mpr (Real.log_lt_log (by positivity) (by rw [hq]; nlinarith)),
    (div_lt_iff₀ hlogp).mpr ?_⟩
  calc Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) < Real.log ((p : ℝ) ^ (2 : ℕ)) :=
        Real.log_lt_log (by rw [hq]; positivity) (by rw [hq]; nlinarith)
    _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
private lemma rpow_steinExponent {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ steinExponent p = ((p * (p + 1) / 2 : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlogp : Real.log p ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne'
  rw [steinExponent_def, Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp,
    Real.exp_log (by rw [Nat.cast_mul_succ_div_two]; positivity)]
private lemma rpow_steinExponent_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℝ) ^ k) ^ steinExponent p = ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0, mul_comm (k : ℝ),
    Real.rpow_mul hp0, rpow_steinExponent hp, Real.rpow_natCast]
private lemma half_add_rpow_lt {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ 2) {d : ℝ} (hd : 1 ≤ d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (d + t) ^ θ < d * (d + 1) + (d + 1) * t ^ θ := by
  have h1 : (d + t) ^ θ ≤ (d + t) ^ 2 := by
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
  have h2 : t ^ (2 : ℝ) ≤ t ^ θ := by
    rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
    · rw [← ht0', Real.zero_rpow (by norm_num), Real.zero_rpow hθ0.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1.le hθ2
  have h2' : t ^ 2 ≤ t ^ θ := by simpa [Real.rpow_two] using h2
  have hpos : 0 < d * (1 - t) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr ht1))
  have h3 : (d + 1) * t ^ 2 ≤ (d + 1) * t ^ θ := mul_le_mul_of_nonneg_left h2' (by linarith)
  calc (d + t) ^ θ ≤ (d + t) ^ 2 := h1
    _ = d * (d + 1) + (d + 1) * t ^ 2 - d * (1 - t) ^ 2 := by ring
    _ < d * (d + 1) + (d + 1) * t ^ 2 := sub_lt_self _ hpos
    _ ≤ d * (d + 1) + (d + 1) * t ^ θ := by gcongr

end Real

namespace Nat

private lemma half_add_one_le_rpow_theta_sub_one {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx1 : 1 ≤ x) (hxp : x ≤ p) : (x + 1) / 2 ≤ x ^ (Real.steinExponent p - 1) := by
  obtain ⟨hθ1, hθ2⟩ := Real.one_lt_steinExponent_lt_two hp
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt; set t := (x - 1) / ((p : ℝ) - 1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hp1.le)
  have ht1 : 0 ≤ 1 - t :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr hp1)).mpr (sub_le_sub_right hxp 1))
  have hineq := (Real.strictConcaveOn_rpow (sub_pos.mpr hθ1) (by linarith)).concaveOn.2
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (Nat.cast_nonneg p)) ht1 ht0 (sub_add_cancel 1 t)
  rw [show (1 - t) • (1 : ℝ) + t • (p : ℝ) = x by
    simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hp1).ne']; ring] at hineq
  have hp_pow : (p : ℝ) ^ (Real.steinExponent p - 1) = ((p : ℝ) + 1) / 2 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [Real.rpow_sub hp_pos, Real.rpow_one, Real.rpow_steinExponent hp, cast_mul_succ_div_two]
    field_simp [hp_pos.ne']
  dsimp only at hineq; rw [Real.one_rpow, hp_pow] at hineq
  refine le_trans (le_of_eq ?_) hineq
  simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hp1).ne']; ring
private lemma strictConcaveOn_wilson_aux {θ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2) {d : ℕ}
    (hd : 1 ≤ d) : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      fun t ↦ ((d : ℝ) + t) ^ θ - ((d : ℝ) + 1) * t ^ θ - (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  let f : ℝ → ℝ := fun t ↦ ((d : ℝ) + t) ^ θ - ((d : ℝ) + 1) * t ^ θ - (d : ℝ) * ((d : ℝ) + 1) / 2
  let f' : ℝ → ℝ := fun t ↦ θ * ((d : ℝ) + t) ^ (θ - 1) - ((d : ℝ) + 1) * θ * t ^ (θ - 1)
  let f'' : ℝ → ℝ := fun t ↦ θ * (θ - 1) * (((d : ℝ) + t) ^ (θ - 2) - ((d : ℝ) + 1) * t ^ (θ - 2))
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := Continuous.continuousOn <|
    (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).sub
      continuous_const
  have hderiv1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (d : ℝ) + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (d : ℝ)
    have ha : HasDerivAt (fun x : ℝ ↦ ((d : ℝ) + x) ^ θ) (θ * ((d : ℝ) + t) ^ (θ - 1)) t := by
      simpa using (hlin.rpow_const (Or.inl (by linarith [ht.1]))).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ ↦ ((d : ℝ) + 1) * x ^ θ)
        (((d : ℝ) + 1) * θ * t ^ (θ - 1)) t := by
      simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul ((d : ℝ) + 1)
    simpa [f, f'] using (ha.sub hb).sub_const ((d : ℝ) * ((d : ℝ) + 1) / 2)
  have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (d : ℝ) + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (d : ℝ)
    have ha : HasDerivAt (fun x : ℝ ↦ θ * ((d : ℝ) + x) ^ (θ - 1))
        (θ * ((θ - 1) * ((d : ℝ) + t) ^ (θ - 1 - 1))) t := by
      simpa using (hlin.rpow_const (Or.inl (by linarith [ht.1]))).const_mul θ
    have hb : HasDerivAt (fun x : ℝ ↦ ((d : ℝ) + 1) * θ * x ^ (θ - 1))
        (((d : ℝ) + 1) * θ * ((θ - 1) * t ^ (θ - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul (((d : ℝ) + 1) * θ)
    refine (ha.sub hb).congr_deriv ?_; simp only [f'']; rw [show θ - 1 - 1 = θ - 2 by ring]; ring
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hf_cont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have heq : deriv f =ᶠ[nhds x] f' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hderiv1 y hy).deriv
  change deriv (deriv f) x < 0; rw [heq.deriv_eq, (hderiv2 x hx).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.mpr hθ1)) (sub_neg.mpr
    ((Real.rpow_lt_rpow_of_neg hx.1 (by linarith : x < (d : ℝ) + x) (sub_neg.mpr hθ2)).trans_le
      (le_mul_of_one_le_left (Real.rpow_nonneg hx.1.le (θ - 2)) (by linarith : 1 ≤ (d : ℝ) + 1))))
private lemma wilson_step_le {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (d : ℝ) * ((d : ℝ) + 1) / 2 +
      ((d : ℝ) + 1) * t ^ Real.steinExponent p ≤ ((d : ℝ) + t) ^ Real.steinExponent p := by
  obtain ⟨hθ1, hθ2⟩ := Real.one_lt_steinExponent_lt_two hp
  let f : ℝ → ℝ := fun u ↦ ((d : ℝ) + u) ^ Real.steinExponent p -
    ((d : ℝ) + 1) * u ^ Real.steinExponent p - (d : ℝ) * ((d : ℝ) + 1) / 2
  have hpow_eq : ∀ x : ℝ, 1 ≤ x → x ≤ p → x * (x + 1) / 2 ≤ x ^ Real.steinExponent p :=
    fun x hx1 hxp ↦ by
      have hm := mul_le_mul_of_nonneg_left (half_add_one_le_rpow_theta_sub_one hp hx1 hxp)
        (by linarith : 0 ≤ x)
      have he : x * x ^ (Real.steinExponent p - 1) = x ^ Real.steinExponent p := by
        nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add (by linarith), add_sub_cancel]
      linarith [he]
  have hf0 : 0 ≤ f 0 := by
    simp only [f, add_zero, Real.zero_rpow (by linarith : Real.steinExponent p ≠ 0), mul_zero,
      sub_zero]; linarith [hpow_eq d (Nat.one_le_cast.mpr hd1) (Nat.cast_le.mpr hdp.le)]
  have hf1 : 0 ≤ f 1 := by
    simp only [f, Real.one_rpow, mul_one]; have hd_r : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
    have hdp1_nat : d + 1 ≤ p := Nat.succ_le_of_lt hdp
    linarith [hpow_eq ((d : ℝ) + 1) (by linarith) (by exact_mod_cast hdp1_nat)]
  have hineq := (strictConcaveOn_wilson_aux hθ1 hθ2 hd1).concaveOn.2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  rw [show (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t by simp] at hineq
  change (1 - t) * f 0 + t * f 1 ≤ f t at hineq
  have hft : 0 ≤ f t := (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hf0)
    (mul_nonneg ht0 hf1)).trans hineq
  simp only [f] at hft; linarith
private lemma wilson_block_cast {p k M : ℕ} (hp : p.Prime) (hM : M < p ^ (k + 1)) :
    let d := M / p ^ k; let r := M % p ^ k; let t : ℝ := (r : ℝ) / (p : ℝ) ^ k
    d < p ∧ r < p ^ k ∧ 0 ≤ t ∧ t < 1 ∧ (M : ℝ) = ((d : ℝ) + t) * (p : ℝ) ^ k ∧
      (r : ℝ) ^ Real.steinExponent p =
        t ^ Real.steinExponent p * ((p : ℝ) ^ k) ^ Real.steinExponent p ∧
      (binomNonDivCount p M : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 *
        ((p : ℝ) ^ k) ^ Real.steinExponent p + ((d : ℝ) + 1) * (binomNonDivCount p r : ℝ) := by
  intro d r t; have hpk_rpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
  have hdp : d < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  have hrk : r < p ^ k := Nat.mod_lt M (pow_pos hp.pos k)
  have hsplit : M = d * p ^ k + r := by rw [mul_comm, Nat.div_add_mod]
  refine ⟨hdp, hrk, by positivity, (div_lt_one hpk_rpos).mpr (by exact_mod_cast hrk), ?_, ?_, ?_⟩
  · rw [hsplit]; push_cast; simp only [t]; field_simp [hpk_rpos.ne']
  · rw [← Real.mul_rpow (by positivity) hpk_rpos.le, div_mul_cancel₀ _ hpk_rpos.ne']
  · have hrec := Prime.binomNonDivCount_mul_prime_pow_add hp hdp hrk
    rw [← hsplit] at hrec; rw [hrec]
    push_cast; rw [← Real.rpow_steinExponent_pow hp k, cast_mul_succ_div_two]
/-- Wilson's upper bound: for prime $p$ and all $N \in \mathbb{N}$,
`binomNonDivCount p N ≤ N ^ θ` where `θ = log(p(p+1)/2) / log p`. -/
theorem Prime.binomNonDivCount_le_rpow {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (binomNonDivCount p N : ℝ) ≤
      (N : ℝ) ^ (Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p) := by
  rw [← Real.steinExponent_def]; obtain ⟨hθ1, _⟩ := Real.one_lt_steinExponent_lt_two hp
  suffices h : ∀ k M : ℕ, M < p ^ k →
      (binomNonDivCount p M : ℝ) ≤ (M : ℝ) ^ Real.steinExponent p from
    h N N (Nat.lt_pow_self hp.one_lt)
  intro k; induction k with
  | zero => intro M hM; simp only [pow_zero, Nat.lt_one_iff] at hM; subst hM
            simp [Real.zero_rpow (by linarith : Real.steinExponent p ≠ 0)]
  | succ k ih =>
    intro M hM; rcases Nat.eq_zero_or_pos M with rfl | _
    · simp [Real.zero_rpow (by linarith : Real.steinExponent p ≠ 0)]
    obtain ⟨hdp, hrk, ht0, ht1, hM_r, htr, hcast⟩ := wilson_block_cast hp hM
    set d := M / p ^ k; set r := M % p ^ k; set t : ℝ := (r : ℝ) / (p : ℝ) ^ k
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · rw [show M = r by rw [← Nat.div_add_mod M (p ^ k), show M / p ^ k = 0 from hd0]; ring]
      exact ih r hrk
    · have hpk_rpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
      have hih := ih r hrk
      calc (binomNonDivCount p M : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 *
              ((p : ℝ) ^ k) ^ Real.steinExponent p + ((d : ℝ) + 1) *
              (t ^ Real.steinExponent p * ((p : ℝ) ^ k) ^ Real.steinExponent p) := by
            rw [hcast, ← htr]; gcongr
        _ ≤ ((d : ℝ) + t) ^ Real.steinExponent p * ((p : ℝ) ^ k) ^ Real.steinExponent p := by
            nlinarith [wilson_step_le hp hd1 hdp ht0 ht1.le,
              Real.rpow_pos_of_pos hpk_rpos (Real.steinExponent p)]
        _ = (M : ℝ) ^ Real.steinExponent p := by
            rw [← Real.mul_rpow (by positivity) hpk_rpos.le, ← hM_r]
/-- Wilson's lower bound: for prime $p$ and $N \ge 1$,
`(1 / 2) * N ^ θ < binomNonDivCount p N` where `θ = log(p(p+1)/2) / log p`. -/
theorem Prime.half_rpow_lt_binomNonDivCount {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ^ (Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p) <
      (binomNonDivCount p N : ℝ) := by
  rw [← Real.steinExponent_def]; obtain ⟨hθ1, hθ2⟩ := Real.one_lt_steinExponent_lt_two hp
  suffices h : ∀ k M : ℕ, M < p ^ k → 1 ≤ M →
      (1 / 2 : ℝ) * (M : ℝ) ^ Real.steinExponent p < (binomNonDivCount p M : ℝ) from
    h N N (Nat.lt_pow_self hp.one_lt) hN
  intro k; induction k with
  | zero => intro M hM _; simp only [pow_zero] at hM; omega
  | succ k ih =>
    intro M hM hM1; obtain ⟨hdp, hrk, ht0, ht1, hM_r, htr, hcast⟩ := wilson_block_cast hp hM
    set d := M / p ^ k; set r := M % p ^ k; set t : ℝ := (r : ℝ) / (p : ℝ) ^ k
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · have hMr : M = r := by rw [← Nat.div_add_mod M (p ^ k), show M / p ^ k = 0 from hd0]; ring
      rw [hMr] at hM1 ⊢; exact ih r hrk hM1
    · have hih_r : (1 / 2 : ℝ) * (r : ℝ) ^ Real.steinExponent p ≤ (binomNonDivCount p r : ℝ) := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr1
        · rw [hr0]; simp [Real.zero_rpow (by linarith : Real.steinExponent p ≠ 0)]
        · exact (ih r hrk hr1).le
      have hpk_rpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
      have hstrict := Real.half_add_rpow_lt (by linarith) hθ2.le (Nat.one_le_cast.mpr hd1) ht0 ht1
      calc (1 / 2 : ℝ) * (M : ℝ) ^ Real.steinExponent p = (1 / 2 : ℝ) *
              ((d : ℝ) + t) ^ Real.steinExponent p * ((p : ℝ) ^ k) ^ Real.steinExponent p := by
            rw [hM_r, Real.mul_rpow (by positivity) hpk_rpos.le]; ring
        _ < ((d : ℝ) * ((d : ℝ) + 1) / 2 + ((d : ℝ) + 1) * (1 / 2 : ℝ) * t ^ Real.steinExponent p) *
              ((p : ℝ) ^ k) ^ Real.steinExponent p :=
            mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hpk_rpos _)
        _ ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 * ((p : ℝ) ^ k) ^ Real.steinExponent p +
              ((d : ℝ) + 1) * ((1 / 2 : ℝ) * (r : ℝ) ^ Real.steinExponent p) := by
            rw [htr]; apply le_of_eq; ring
        _ ≤ (binomNonDivCount p M : ℝ) := by
            rw [hcast]; nlinarith [mul_le_mul_of_nonneg_left hih_r (by positivity : (0 : ℝ) ≤
              (d : ℝ) + 1)]
private lemma Prime.binomNonDivCount_succ_sub_le_pow {p k m : ℕ} (hp : p.Prime)
    (hm : m < p ^ k) : binomNonDivCount p (m + 1) - binomNonDivCount p m ≤ p ^ k := by
  rw [binomNonDivCount_succ, Nat.add_sub_cancel_left]; exact rowCount_le_prime_pow hp hm

end Nat

namespace Real

/-! ### Repaired Stein Scaling Theorem and Nowhere-Differentiable Counterexample -/
private lemma stein_pos_data {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (0 : ℝ) < p ∧ (0 : ℝ) < (p : ℝ) ^ k ∧ (0 : ℝ) < ((p * (p + 1) / 2 : ℕ) : ℝ) ∧
      ((p * (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos; have hq := Nat.cast_mul_succ_div_two p
  exact ⟨hp_pos, pow_pos hp_pos k, by rw [hq]; positivity, hq⟩
/-- Piecewise-linear interpolation of $m / p^k \mapsto \mathrm{binomNonDivCount}(p, m) / q^k$
on $[0, 1]$, where $q = p(p + 1) / 2$. -/
noncomputable def steinInterp (p k : ℕ) (x : ℝ) : ℝ :=
  let u := max 0 (min 1 x) * (p : ℝ) ^ k; let m := Nat.floor u
  let q : ℝ := ((p * (p + 1) / 2 : ℕ) : ℝ)
  (1 - (u - m)) * ((Nat.binomNonDivCount p m : ℝ) / q ^ k) +
    (u - m) * ((Nat.binomNonDivCount p (m + 1) : ℝ) / q ^ k)
theorem steinInterp_def (p k : ℕ) (x : ℝ) : steinInterp p k x =
    (1 - (max 0 (min 1 x) * (p : ℝ) ^ k - Nat.floor (max 0 (min 1 x) * (p : ℝ) ^ k))) *
        ((Nat.binomNonDivCount p (Nat.floor (max 0 (min 1 x) * (p : ℝ) ^ k)) : ℝ) /
          ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k) +
      (max 0 (min 1 x) * (p : ℝ) ^ k - Nat.floor (max 0 (min 1 x) * (p : ℝ) ^ k)) *
        ((Nat.binomNonDivCount p (Nat.floor (max 0 (min 1 x) * (p : ℝ) ^ k) + 1) : ℝ) /
          ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k) := rfl
private lemma steinInterp_eq_on_Icc {p k m : ℕ} (hp : p.Prime) (hm : m < p ^ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((m : ℝ) / (p : ℝ) ^ k) (((m + 1 : ℕ) : ℝ) / (p : ℝ) ^ k)) :
    steinInterp p k x = (1 - (x * (p : ℝ) ^ k - m)) *
        ((Nat.binomNonDivCount p m : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k) +
      (x * (p : ℝ) ^ k - m) *
        ((Nat.binomNonDivCount p (m + 1) : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k) := by
  have hpk_pos := (stein_pos_data hp k).2.1
  have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hpk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hm))
  have hclamp : max 0 (min 1 x) = x := by
    rw [min_eq_right hx1, max_eq_right (le_trans (by positivity) hx.1)]
  have hu_ge : (m : ℝ) ≤ x * (p : ℝ) ^ k := (div_le_iff₀ hpk_pos).mp hx.1
  have hu_le : x * (p : ℝ) ^ k ≤ ((m + 1 : ℕ) : ℝ) := (le_div_iff₀ hpk_pos).mp hx.2
  rw [steinInterp_def, hclamp]; rcases eq_or_lt_of_le hu_le with heq | hlt
  · have hfl : Nat.floor (x * (p : ℝ) ^ k) = m + 1 := by rw [heq]; exact Nat.floor_natCast _
    rw [hfl, heq]; push_cast; ring
  · rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hu_ge)).mpr ⟨hu_ge, by exact_mod_cast hlt⟩]
theorem steinInterp_div_prime_pow {p k a : ℕ} (hp : p.Prime) (ha : a ≤ p ^ k) :
    steinInterp p k ((a : ℝ) / (p : ℝ) ^ k) =
      (Nat.binomNonDivCount p a : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := by
  have hpk_pos := (stein_pos_data hp k).2.1
  rw [steinInterp_def, min_eq_right ((div_le_one hpk_pos).mpr (by exact_mod_cast ha)),
    max_eq_right (by positivity), div_mul_cancel₀ _ hpk_pos.ne', Nat.floor_natCast]; ring
private lemma monotoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (hf1 : MonotoneOn f (Set.Icc a b)) (hf2 : MonotoneOn f (Set.Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : MonotoneOn f (Set.Icc a c) := fun _ hx _ hy hxy ↦ by
  rcases le_or_gt _ b with hyb | hby
  · exact hf1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b _ with hbx | hxb
    · exact hf2 ⟨hbx, hx.2⟩ ⟨hxy.trans' hbx, hy.2⟩ hxy
    · exact (hf1 ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb.le).trans
        (hf2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby.le)
private lemma steinInterp_Icc_induction {p k : ℕ} (hp : p.Prime)
    {P : Set ℝ → Prop} (h0 : P (Set.Icc 0 0))
    (hstep : ∀ n < p ^ k, P (Set.Icc 0 ((n : ℝ) / (p : ℝ) ^ k)) →
      P (Set.Icc ((n : ℝ) / (p : ℝ) ^ k) (((n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k)) →
      P (Set.Icc 0 (((n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k)))
    (hseg : ∀ n < p ^ k,
      P (Set.Icc ((n : ℝ) / (p : ℝ) ^ k) (((n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k))) :
    P (Set.Icc 0 1) := by
  have hpk_pos := (stein_pos_data hp k).2.1
  suffices h : ∀ n ≤ p ^ k, P (Set.Icc 0 ((n : ℝ) / (p : ℝ) ^ k)) by
    simpa [div_self hpk_pos.ne'] using h (p ^ k) le_rfl
  intro n; induction n with | zero => intro _; simpa using h0 | succ n ih =>
    intro hn; exact hstep n (Nat.succ_le_iff.mp hn) (ih (Nat.le_of_succ_le hn))
      (hseg n (Nat.succ_le_iff.mp hn))
theorem continuousOn_steinInterp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ContinuousOn (steinInterp p k) (Set.Icc 0 1) :=
  steinInterp_Icc_induction hp
    (by rw [Set.Icc_self]; exact continuousOn_singleton (f := steinInterp p k) (a := (0 : ℝ)))
    (fun n _ h1 h2 ↦ by
      have hn1 : (n : ℝ) / (p : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k := by
        gcongr; exact_mod_cast Nat.le_succ n
      rw [← Set.Icc_union_Icc_eq_Icc (by positivity) hn1]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc)
    fun n hn ↦ ContinuousOn.congr (f := fun x : ℝ ↦ (1 - (x * (p : ℝ) ^ k - n)) *
        ((Nat.binomNonDivCount p n : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k) +
      (x * (p : ℝ) ^ k - n) * ((Nat.binomNonDivCount p (n + 1) : ℝ) /
        ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k)) (Continuous.continuousOn (by fun_prop))
      fun _ hx ↦ steinInterp_eq_on_Icc hp hn hx
theorem monotoneOn_steinInterp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    MonotoneOn (steinInterp p k) (Set.Icc 0 1) :=
  steinInterp_Icc_induction hp
    (fun _ hx _ hy _ ↦ by simp only [Set.Icc_self, Set.mem_singleton_iff] at hx hy; rw [hx, hy])
    (fun n _ h1 h2 ↦ monotoneOn_Icc_union h1 h2 (by positivity)
      (by gcongr; exact_mod_cast Nat.le_succ n))
    fun n hn x hx y hy hxy ↦ by
      rw [steinInterp_eq_on_Icc hp hn hx, steinInterp_eq_on_Icc hp hn hy]
      have hab : (Nat.binomNonDivCount p n : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k ≤
          (Nat.binomNonDivCount p (n + 1) : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.binomNonDivCount_mono p (Nat.le_succ n)))
          (pow_nonneg (Nat.cast_nonneg _) k)
      linarith [mul_nonneg (sub_nonneg.mpr (by gcongr : x * (p : ℝ) ^ k - n ≤ y * (p : ℝ) ^ k - n))
        (sub_nonneg.mpr hab)]
private lemma locate_grid_Icc {p : ℕ} (hp : p.Prime) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m < p ^ k, x ∈ Set.Icc ((m : ℝ) / (p : ℝ) ^ k) (((m + 1 : ℕ) : ℝ) / (p : ℝ) ^ k) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k; have hpk_rpos := (stein_pos_data hp k).2.1
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨p ^ k - 1, Nat.sub_lt hpk_pos Nat.one_pos,
      (div_le_one hpk_rpos).mpr (by exact_mod_cast Nat.sub_le (p ^ k) 1), ?_⟩
    rw [← Nat.cast_pow, Nat.sub_add_cancel hpk_pos, Nat.cast_pow, div_self hpk_rpos.ne']
  · have hu_lt : x * (p : ℝ) ^ k < ((p ^ k : ℕ) : ℝ) := by
      push_cast; exact (mul_lt_iff_lt_one_left hpk_rpos).mpr hx1
    refine ⟨Nat.floor (x * (p : ℝ) ^ k), (Nat.floor_lt (mul_nonneg hx.1 hpk_rpos.le)).mpr hu_lt,
      (div_le_iff₀ hpk_rpos).mpr (Nat.floor_le (mul_nonneg hx.1 hpk_rpos.le)),
      (le_div_iff₀ hpk_rpos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
private lemma steinInterp_succ_div_prime_pow {p k a : ℕ} (hp : p.Prime) (ha : a ≤ p ^ k) :
    steinInterp p (k + 1) ((a : ℝ) / (p : ℝ) ^ k) =
      (Nat.binomNonDivCount p a : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨hp_pos, _, hq_pos, _⟩ := stein_pos_data hp k
  have hpa : p * a ≤ p ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left p ha
  rw [show (a : ℝ) / (p : ℝ) ^ k = ((p * a : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) by
    push_cast; rw [pow_succ']; field_simp [hp_pos.ne'],
    steinInterp_div_prime_pow hp hpa, Nat.Prime.binomNonDivCount_mul_prime hp]
  push_cast; rw [pow_succ']; field_simp [hq_pos.ne']
/-- Uniform Cauchy step bound: `|steinInterp p (k + 1) x - steinInterp p k x| ≤ (2 / (p + 1)) ^ k`
for all $x \in [0, 1]$. -/
theorem abs_steinInterp_succ_sub_le {p : ℕ} (hp : p.Prime) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |steinInterp p (k + 1) x - steinInterp p k x| ≤ (2 / ((p : ℝ) + 1)) ^ k := by
  obtain ⟨m, hm, hmx⟩ := locate_grid_Icc hp k hx
  obtain ⟨hp_pos, hpk_pos, _, hq_eq⟩ := stein_pos_data hp k
  set q : ℝ := ((p * (p + 1) / 2 : ℕ) : ℝ)
  have hx_lo : (m : ℝ) / (p : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpk_pos).mpr (by exact_mod_cast hm.le)⟩
  have hx_hi : ((m + 1 : ℕ) : ℝ) / (p : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hm)⟩
  have hk_le := monotoneOn_steinInterp hp k hx_lo hx hmx.1
  have hk_ge := monotoneOn_steinInterp hp k hx hx_hi hmx.2
  have hs_le := monotoneOn_steinInterp hp (k + 1) hx_lo hx hmx.1
  have hs_ge := monotoneOn_steinInterp hp (k + 1) hx hx_hi hmx.2
  rw [steinInterp_div_prime_pow hp hm.le] at hk_le
  rw [steinInterp_div_prime_pow hp (Nat.succ_le_of_lt hm)] at hk_ge
  rw [steinInterp_succ_div_prime_pow hp hm.le] at hs_le
  rw [steinInterp_succ_div_prime_pow hp (Nat.succ_le_of_lt hm)] at hs_ge
  have habs : |steinInterp p (k + 1) x - steinInterp p k x| ≤
      ((Nat.binomNonDivCount p (m + 1) - Nat.binomNonDivCount p m : ℕ) : ℝ) / q ^ k := by
    rw [Nat.cast_sub (Nat.binomNonDivCount_mono p (Nat.le_succ m)), sub_div, abs_le]
    constructor <;> linarith
  have hrow : ((Nat.binomNonDivCount p (m + 1) - Nat.binomNonDivCount p m : ℕ) : ℝ) ≤
      (p : ℝ) ^ k := by exact_mod_cast Nat.Prime.binomNonDivCount_succ_sub_le_pow hp hm
  have hp_div_q : (p : ℝ) / q = 2 / ((p : ℝ) + 1) := by
    rw [show q = (p : ℝ) * ((p : ℝ) + 1) / 2 from hq_eq]
    field_simp [hp_pos.ne', (by linarith : (p : ℝ) + 1 ≠ 0)]
  calc |steinInterp p (k + 1) x - steinInterp p k x|
      ≤ ((Nat.binomNonDivCount p (m + 1) - Nat.binomNonDivCount p m : ℕ) : ℝ) / q ^ k := habs
    _ ≤ (p : ℝ) ^ k / q ^ k := by gcongr
    _ = (2 / ((p : ℝ) + 1)) ^ k := by rw [← div_pow, hp_div_q]
/-- Uniform scaling limit of `steinInterp p k` on $[0, 1]$. -/
noncomputable def steinScaleLimit (p : ℕ) (x : ℝ) : ℝ :=
  steinInterp p 0 x + ∑' k : ℕ, (steinInterp p (k + 1) x - steinInterp p k x)
theorem steinScaleLimit_def (p : ℕ) (x : ℝ) : steinScaleLimit p x =
    steinInterp p 0 x + ∑' k : ℕ, (steinInterp p (k + 1) x - steinInterp p k x) := rfl
/-- Uniform convergence of `steinInterp p` to `steinScaleLimit p` on $[0, 1]$. -/
theorem tendstoUniformlyOn_steinInterp {p : ℕ} (hp : p.Prime) :
    TendstoUniformlyOn (steinInterp p) (steinScaleLimit p) Filter.atTop (Set.Icc 0 1) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have htsum := tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith) : 2 / ((p : ℝ) + 1) < 1)) fun k x hx ↦
      (Real.norm_eq_abs _).trans_le (abs_steinInterp_succ_sub_le hp k hx)
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢; intro ε hε
  filter_upwards [htsum ε hε] with N hN x hx
  have hspec := hN x hx; rw [Finset.sum_range_sub (fun k ↦ steinInterp p k x) N] at hspec
  have hdiff : steinScaleLimit p x - steinInterp p N x = (∑' k : ℕ,
      (steinInterp p (k + 1) x - steinInterp p k x)) - (steinInterp p N x - steinInterp p 0 x) := by
    rw [steinScaleLimit_def]; ring
  rwa [Real.dist_eq, hdiff, ← Real.dist_eq]
theorem continuousOn_steinScaleLimit {p : ℕ} (hp : p.Prime) :
    ContinuousOn (steinScaleLimit p) (Set.Icc 0 1) :=
  (tendstoUniformlyOn_steinInterp hp).continuousOn
    (Filter.Eventually.of_forall fun k ↦ continuousOn_steinInterp hp k).frequently
theorem monotoneOn_steinScaleLimit {p : ℕ} (hp : p.Prime) :
    MonotoneOn (steinScaleLimit p) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦
  le_of_tendsto_of_tendsto ((tendstoUniformlyOn_steinInterp hp).tendsto_at hx)
    ((tendstoUniformlyOn_steinInterp hp).tendsto_at hy)
    (Filter.Eventually.of_forall fun k ↦ monotoneOn_steinInterp hp k hx hy hxy)
private lemma binomNonDivCount_mul_prime_pow {p : ℕ} (hp : p.Prime) (a j : ℕ) :
    Nat.binomNonDivCount p (a * p ^ j) = (p * (p + 1) / 2) ^ j * Nat.binomNonDivCount p a := by
  induction j with | zero => simp | succ j ih =>
    rw [pow_succ', ← mul_assoc, mul_comm a p, mul_assoc,
      Nat.Prime.binomNonDivCount_mul_prime hp, ih, pow_succ', mul_assoc]
theorem steinScaleLimit_div_prime_pow {p k a : ℕ} (hp : p.Prime) (ha : a ≤ p ^ k) :
    steinScaleLimit p ((a : ℝ) / (p : ℝ) ^ k) =
      (Nat.binomNonDivCount p a : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨hp_pos, hpk_pos, hq_pos, _⟩ := stein_pos_data hp k
  have hev : ∀ᶠ N in Filter.atTop, steinInterp p N ((a : ℝ) / (p : ℝ) ^ k) =
      (Nat.binomNonDivCount p a : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := by
    refine Filter.eventually_atTop.mpr ⟨k, fun N hN ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    have haj : a * p ^ j ≤ p ^ (k + j) := by rw [pow_add]; exact Nat.mul_le_mul_right _ ha
    rw [show (a : ℝ) / (p : ℝ) ^ k = ((a * p ^ j : ℕ) : ℝ) / (p : ℝ) ^ (k + j) by
      push_cast; rw [pow_add]; field_simp [hp_pos.ne'],
      steinInterp_div_prime_pow hp haj, binomNonDivCount_mul_prime_pow hp a j]
    push_cast; rw [pow_add]; field_simp [hq_pos.ne']
  exact tendsto_nhds_unique ((tendstoUniformlyOn_steinInterp hp).tendsto_at
      ⟨by positivity, (div_le_one hpk_pos).mpr (by exact_mod_cast ha)⟩)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
private lemma tendsto_one_div_pow_zero {p : ℕ} (hp : p.Prime) :
    Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ k) Filter.atTop (nhds 0) := by
  simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (stein_pos_data hp 0).1.le)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))
private lemma tendsto_floor_div_pow {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.floor (t * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k)
      Filter.atTop (nhds t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_pow_zero hp))
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ (div_le_iff₀ (stein_pos_data hp k).2.1).mpr
      (Nat.floor_le (mul_nonneg ht (stein_pos_data hp k).2.1.le)))
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (stein_pos_data hp k).2.1]
  exact (Nat.lt_floor_add_one (t * (p : ℝ) ^ k)).le
private lemma tendsto_ceil_div_pow {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.ceil (x * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k)
      Filter.atTop (nhds x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := x)).add (tendsto_one_div_pow_zero hp))
    (fun k ↦ (le_div_iff₀ (stein_pos_data hp k).2.1).mpr (Nat.le_ceil _)) fun k ↦ ?_
  have hpk_pos := (stein_pos_data hp k).2.1
  rw [div_le_iff₀ hpk_pos, add_mul, one_div_mul_cancel hpk_pos.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hx hpk_pos.le)).le
private lemma floor_div_pow_mem_Icc {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) : Nat.floor (t * (p : ℝ) ^ k) ≤ p ^ k ∧
      (Nat.floor (t * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hpk_pos := (stein_pos_data hp k).2.1
  have ha_le : Nat.floor (t * (p : ℝ) ^ k) ≤ p ^ k := Nat.cast_le.mp
    (show (Nat.floor (t * (p : ℝ) ^ k) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) by
      push_cast; exact (Nat.floor_le (mul_nonneg ht.1 hpk_pos.le)).trans
        (mul_le_of_le_one_left hpk_pos.le ht.2))
  exact ⟨ha_le, by positivity, (div_le_one hpk_pos).mpr (by exact_mod_cast ha_le)⟩
private lemma steinScaleLimit_mul_add_div {p d : ℕ} (hp : p.Prime) (hd : d < p) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : steinScaleLimit p (((d : ℝ) + t) / (p : ℝ)) =
      (((d * (d + 1) / 2 : ℕ) : ℝ) + ((d : ℝ) + 1) * steinScaleLimit p t) /
        ((p * (p + 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨hp_pos, _, hq_pos, _⟩ := stein_pos_data hp 0
  have hd1 : (d : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt hd
  let u : ℕ → ℝ := fun k ↦ (Nat.floor (t * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k
  have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ (floor_div_pow_mem_Icc hp ht k).2
  have hu_tend := tendsto_floor_div_pow hp ht.1
  have hdu_mem : ∀ k, ((d : ℝ) + u k) / (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by have := (hu_mem k).1; positivity, (div_le_one hp_pos).mpr (by linarith [(hu_mem k).2])⟩
  have h1 := (continuousOn_steinScaleLimit hp _
    ⟨by have := ht.1; positivity, (div_le_one hp_pos).mpr (by linarith [ht.2])⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨((tendsto_const_nhds.add hu_tend).div_const _),
      Filter.Eventually.of_forall hdu_mem⟩)
  have h2 := (((tendsto_const_nhds (x := ((d * (d + 1) / 2 : ℕ) : ℝ))).add
    ((tendsto_const_nhds (x := (d : ℝ) + 1)).mul
      ((continuousOn_steinScaleLimit hp t ht).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Filter.Eventually.of_forall hu_mem⟩)))).div_const
    ((p * (p + 1) / 2 : ℕ) : ℝ))
  have heq : (fun k ↦ steinScaleLimit p (((d : ℝ) + u k) / (p : ℝ))) = fun k ↦
      (((d * (d + 1) / 2 : ℕ) : ℝ) + ((d : ℝ) + 1) * steinScaleLimit p (u k)) /
        ((p * (p + 1) / 2 : ℕ) : ℝ) := funext fun k ↦ by
    set a := Nat.floor (t * (p : ℝ) ^ k); have ha_le := (floor_div_pow_mem_Icc hp ht k).1
    have hda_le : d * p ^ k + a ≤ p ^ (k + 1) := by
      rw [pow_succ']; exact (Nat.add_le_add_left ha_le _).trans
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd))
    have hdu : ((d : ℝ) + u k) / (p : ℝ) = ((d * p ^ k + a : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) := by
      simp only [u, a]; push_cast; rw [pow_succ']; field_simp [hp_pos.ne']
    rw [hdu, steinScaleLimit_div_prime_pow hp hda_le,
      Nat.binomNonDivCount_mul_prime_pow_add_le hp hd ha_le]
    change _ = (((d * (d + 1) / 2 : ℕ) : ℝ) + ((d : ℝ) + 1) *
      steinScaleLimit p ((a : ℝ) / (p : ℝ) ^ k)) / _
    rw [steinScaleLimit_div_prime_pow hp ha_le]; push_cast; rw [pow_succ']; field_simp [hq_pos.ne']
  exact tendsto_nhds_unique (heq ▸ h1) h2
private lemma steinScaleLimit_bounds_Icc {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 / 2 : ℝ) * t ^ steinExponent p ≤ steinScaleLimit p t ∧
      steinScaleLimit p t ≤ t ^ steinExponent p := by
  obtain ⟨hθ1, _⟩ := one_lt_steinExponent_lt_two hp
  let u : ℕ → ℝ := fun k ↦ (Nat.floor (t * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k
  have hu_tend := tendsto_floor_div_pow hp ht.1
  have hf_tend := (continuousOn_steinScaleLimit hp t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu_tend,
      Filter.Eventually.of_forall fun k ↦ (floor_div_pow_mem_Icc hp ht k).2⟩)
  have hr_tend := (Continuous.continuousAt (continuous_id.rpow_const fun _ ↦
    Or.inr (by linarith))).tendsto.comp hu_tend
  have hbounds : ∀ k, (1 / 2 : ℝ) * (u k) ^ steinExponent p ≤ steinScaleLimit p (u k) ∧
      steinScaleLimit p (u k) ≤ (u k) ^ steinExponent p := fun k ↦ by
    have hpk_pos := (stein_pos_data hp k).2.1; set a := Nat.floor (t * (p : ℝ) ^ k)
    simp only [u]; change _ ≤ steinScaleLimit p ((a : ℝ) / (p : ℝ) ^ k) ∧
      steinScaleLimit p ((a : ℝ) / (p : ℝ) ^ k) ≤ _
    rw [steinScaleLimit_div_prime_pow hp (floor_div_pow_mem_Icc hp ht k).1,
      ← rpow_steinExponent_pow hp k]
    constructor
    · rcases Nat.eq_zero_or_pos a with ha0 | ha1
      · have ha0' : Nat.floor (t * (p : ℝ) ^ k) = 0 := ha0
        rw [ha0', Nat.cast_zero, zero_div, Real.zero_rpow (by linarith), mul_zero]; positivity
      · rw [Real.div_rpow (Nat.cast_nonneg a) hpk_pos.le, mul_div_assoc']
        exact div_le_div_of_nonneg_right (Nat.Prime.half_rpow_lt_binomNonDivCount hp ha1).le
          (Real.rpow_nonneg hpk_pos.le _)
    · rw [Real.div_rpow (Nat.cast_nonneg a) hpk_pos.le]
      exact div_le_div_of_nonneg_right (Nat.Prime.binomNonDivCount_le_rpow hp a)
        (Real.rpow_nonneg hpk_pos.le _)
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hr_tend) hf_tend
      (Filter.Eventually.of_forall fun k ↦ (hbounds k).1),
    le_of_tendsto_of_tendsto hf_tend hr_tend (Filter.Eventually.of_forall fun k ↦ (hbounds k).2)⟩
private lemma steinScaleLimit_one {p : ℕ} (hp : p.Prime) : steinScaleLimit p 1 = 1 := by
  simpa [hp.ne_one] using steinScaleLimit_div_prime_pow hp (k := 0) (a := 1) (by simp)
private lemma half_rpow_lt_steinScaleLimit {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / (p : ℝ)) 1) :
    (1 / 2 : ℝ) * x ^ steinExponent p < steinScaleLimit p x := by
  obtain ⟨hθ1, hθ2⟩ := one_lt_steinExponent_lt_two hp
  obtain ⟨hp_pos, _, hq_pos, _⟩ := stein_pos_data hp 0
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1; rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [steinScaleLimit_one hp, Real.one_rpow]; norm_num
  · set d := Nat.floor (x * (p : ℝ)); set t := x * (p : ℝ) - d
    have hd1 : 1 ≤ d := Nat.floor_pos.mpr ((div_le_iff₀ hp_pos).mp hx.1)
    have hdp : d < p := (Nat.floor_lt (by positivity)).mpr
      (by exact_mod_cast (mul_lt_iff_lt_one_left hp_pos).mpr hx1)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
    have hx_eq : x = ((d : ℝ) + t) / (p : ℝ) := by simp only [t]; field_simp [hp_pos.ne']; ring
    have hscale := steinScaleLimit_mul_add_div hp hdp ⟨ht0, ht1.le⟩
    have ht_lo := (steinScaleLimit_bounds_Icc hp ⟨ht0, ht1.le⟩).1
    have hstrict := half_add_rpow_lt (by linarith) hθ2.le (Nat.one_le_cast.mpr hd1) ht0 ht1
    rw [hx_eq, Real.div_rpow (by positivity) hp_pos.le, rpow_steinExponent hp,
      mul_div_assoc', hscale]
    refine div_lt_div_of_pos_right ?_ hq_pos; rw [Nat.cast_mul_succ_div_two]; nlinarith
/-- Stein's $1$-periodic coefficient function on $\mathbb{R}$. -/
noncomputable def steinCoeff (p : ℕ) (x : ℝ) : ℝ :=
  let t := Int.fract x; let θ := steinExponent p
  if t ≤ (1 : ℝ) / p then
    let u := (1 : ℝ) / p + ((p : ℝ) - 1) * t; steinScaleLimit p u / u ^ θ
  else steinScaleLimit p t / t ^ θ
theorem steinCoeff_def (p : ℕ) (x : ℝ) : steinCoeff p x =
    if Int.fract x ≤ (1 : ℝ) / p then
      steinScaleLimit p ((1 : ℝ) / p + ((p : ℝ) - 1) * Int.fract x) /
        ((1 : ℝ) / p + ((p : ℝ) - 1) * Int.fract x) ^ steinExponent p
    else steinScaleLimit p (Int.fract x) / (Int.fract x) ^ steinExponent p := rfl
theorem periodic_steinCoeff (p : ℕ) : Function.Periodic (steinCoeff p) 1 := fun x ↦ by
  simp only [steinCoeff_def, Int.fract_add_one]
private lemma steinScaleLimit_one_div_prime {p : ℕ} (hp : p.Prime) :
    steinScaleLimit p (1 / (p : ℝ)) = 1 / ((p * (p + 1) / 2 : ℕ) : ℝ) := by
  simpa [hp.ne_one] using steinScaleLimit_div_prime_pow hp (k := 1) (a := 1)
    (Nat.one_le_pow 1 p hp.pos)
theorem steinCoeff_one {p : ℕ} (hp : p.Prime) : steinCoeff p 1 = 1 := by
  obtain ⟨hp_pos, _, hq_pos, _⟩ := stein_pos_data hp 0; rw [steinCoeff_def, Int.fract_one]
  split_ifs with hle
  · rw [mul_zero, add_zero, steinScaleLimit_one_div_prime hp, Real.div_rpow zero_le_one hp_pos.le,
      Real.one_rpow, rpow_steinExponent hp]; field_simp [hq_pos.ne']
  · exact absurd (by positivity : (0 : ℝ) ≤ 1 / p) hle
theorem continuous_steinCoeff {p : ℕ} (hp : p.Prime) : Continuous (steinCoeff p) := by
  obtain ⟨hp_pos, _, hq_pos, _⟩ := stein_pos_data hp 0
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  let g : ℝ → ℝ := fun y ↦ steinScaleLimit p y / y ^ steinExponent p
  let h : ℝ → ℝ := fun t ↦ if t ≤ (1 : ℝ) / p then g ((1 : ℝ) / p + ((p : ℝ) - 1) * t) else g t
  have hg_cont : ContinuousOn g (Set.Icc (1 / (p : ℝ)) 1) :=
    ((continuousOn_steinScaleLimit hp).mono (Set.Icc_subset_Icc (by positivity) le_rfl)).div
      (Continuous.continuousOn (continuous_id.rpow_const fun _ ↦
        Or.inr (by linarith [one_lt_steinExponent_lt_two hp])))
      fun y hy ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hy.1) _).ne'
  have hg_one_div : g (1 / (p : ℝ)) = 1 := by
    simp only [g, steinScaleLimit_one_div_prime hp, Real.div_rpow zero_le_one hp_pos.le,
      Real.one_rpow, rpow_steinExponent hp]; field_simp [hq_pos.ne']
  have hg_one : g 1 = 1 := by simp [g, steinScaleLimit_one hp]
  have hu_maps : Set.MapsTo (fun t : ℝ ↦ (1 : ℝ) / p + ((p : ℝ) - 1) * t)
      (Set.Icc 0 (1 / (p : ℝ))) (Set.Icc (1 / (p : ℝ)) 1) := fun t ht ↦
    ⟨by linarith [mul_nonneg (sub_nonneg.mpr hp1.le) ht.1], by
      calc (1 : ℝ) / p + ((p : ℝ) - 1) * t ≤ (1 : ℝ) / p + ((p : ℝ) - 1) * (1 / (p : ℝ)) := by
            gcongr; exact ht.2
        _ = 1 := by field_simp [hp_pos.ne']; ring⟩
  have hh_lo : ContinuousOn h (Set.Icc 0 (1 / (p : ℝ))) :=
    (hg_cont.comp (Continuous.continuousOn (by fun_prop)) hu_maps).congr fun t ht ↦ by
      simp only [h]; split_ifs with hcond <;> [rfl; exact absurd ht.2 hcond]
  have hh_hi : ContinuousOn h (Set.Icc (1 / (p : ℝ)) 1) := hg_cont.congr fun t ht ↦ by
    simp only [h]; split_ifs with hcond
    · rw [le_antisymm hcond ht.1,
        show (1 : ℝ) / p + ((p : ℝ) - 1) * (1 / (p : ℝ)) = 1 by field_simp [hp_pos.ne']; ring,
        hg_one, hg_one_div]
    · rfl
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by positivity) ((div_le_one hp_pos).mpr hp1.le)]
    exact hh_lo.union_of_isClosed hh_hi isClosed_Icc isClosed_Icc
  refine hh_cont.comp_fract'' ?_
  have h0 : h 0 = 1 := by
    simp only [h]; split_ifs with ha <;> [rw [mul_zero, add_zero, hg_one_div];
      exact absurd (by positivity) ha]
  have h1 : h 1 = 1 := by
    simp only [h]; split_ifs with hb <;>
      [exact absurd hb (not_le.mpr ((div_lt_one hp_pos).mpr hp1)); exact hg_one]
  rw [h0, h1]
theorem steinCoeff_bounds {p : ℕ} (hp : p.Prime) (x : ℝ) :
    1 / 2 < steinCoeff p x ∧ steinCoeff p x ≤ 1 := by
  have hp_pos := (stein_pos_data hp 0).1; have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hmem : ∀ y ∈ Set.Icc (1 / (p : ℝ)) 1, 1 / 2 < steinScaleLimit p y / y ^ steinExponent p ∧
      steinScaleLimit p y / y ^ steinExponent p ≤ 1 := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    have hpow_pos : 0 < y ^ steinExponent p := Real.rpow_pos_of_pos hy_pos _
    exact ⟨(lt_div_iff₀ hpow_pos).mpr (by linarith [half_rpow_lt_steinScaleLimit hp hy]),
      (div_le_one hpow_pos).mpr (steinScaleLimit_bounds_Icc hp ⟨hy_pos.le, hy.2⟩).2⟩
  rw [steinCoeff_def]; split_ifs with hle
  · refine hmem _ ⟨by linarith [mul_nonneg (sub_nonneg.mpr hp1.le) (Int.fract_nonneg x)], ?_⟩
    calc (1 : ℝ) / p + ((p : ℝ) - 1) * Int.fract x ≤
          (1 : ℝ) / p + ((p : ℝ) - 1) * (1 / (p : ℝ)) := by gcongr
      _ = 1 := by field_simp [hp_pos.ne']; ring
  · exact hmem _ ⟨(not_le.mp hle).le, (Int.fract_lt_one x).le⟩
private lemma ceil_logb_eq_nat {p N k : ℕ} (hp : p.Prime) (hlo : p ^ (k - 1) < N)
    (hhi : N ≤ p ^ k) (hk : 1 ≤ k) : ⌈Real.logb (p : ℝ) (N : ℝ)⌉ = (k : ℤ) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt; have hp_pos := (stein_pos_data hp 0).1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlo)
  have hlogp := Real.log_pos hp1; rw [Int.ceil_eq_iff]; refine ⟨?_, ?_⟩
  · rw [show ((k : ℤ) : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]; simp,
      Real.logb, lt_div_iff₀ hlogp, ← Real.log_pow]
    exact Real.log_lt_log (pow_pos hp_pos _) (by exact_mod_cast hlo)
  · rw [Real.logb, div_le_iff₀ hlogp, Int.cast_natCast, ← Real.log_pow]
    exact Real.log_le_log hN_pos (by exact_mod_cast hhi)
/-- Repaired Stein theorem (`\label{thm_Stein}` with Wilson bounds): for every prime $p$, there
exists a continuous $1$-periodic function $c : \mathbb{R} \to \mathbb{R}$ with $c(1) = 1$ and
$1/2 < c(x) \le 1$ satisfying the exact asymptotic scaling formula for all $N > 1$. -/
theorem exists_continuous_periodic_stein_coeff (p : ℕ) (hp : p.Prime) :
    ∃ c : ℝ → ℝ, Continuous c ∧ Function.Periodic c 1 ∧ c 1 = 1 ∧
      (∀ x : ℝ, 1 / 2 < c x ∧ c x ≤ 1) ∧ ∀ N : ℕ, 1 < N → (Nat.binomNonDivCount p N : ℝ) =
        c ((N : ℝ) / (p : ℝ) ^ ⌈Real.logb (p : ℝ) (N : ℝ)⌉) *
          (N : ℝ) ^ (Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p) := by
  refine ⟨steinCoeff p, continuous_steinCoeff hp, periodic_steinCoeff p, steinCoeff_one hp,
    steinCoeff_bounds hp, fun N hN ↦ ?_⟩
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt; have hp_pos := (stein_pos_data hp 0).1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hlogp := Real.log_pos hp1
  set k : ℕ := Int.toNat ⌈Real.logb (p : ℝ) (N : ℝ)⌉
  have hcp := Int.ceil_pos.mpr (Real.logb_pos hp1 (Nat.one_lt_cast.mpr hN))
  have hk_eq : (k : ℤ) = ⌈Real.logb (p : ℝ) (N : ℝ)⌉ := Int.toNat_of_nonneg hcp.le
  have hk1 : 1 ≤ k := by omega
  have hN_le : N ≤ p ^ k := by
    have hce := Int.le_ceil (Real.logb (p : ℝ) (N : ℝ))
    rw [← hk_eq, Int.cast_natCast, Real.logb, div_le_iff₀ hlogp, ← Real.log_pow] at hce
    exact_mod_cast (Real.log_le_log_iff hN_pos (pow_pos hp_pos k)).mp hce
  have hN_gt : p ^ (k - 1) < N := by
    have hcl : ((k - 1 : ℕ) : ℝ) < Real.logb (p : ℝ) (N : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, ← Int.cast_natCast k, hk_eq]
      linarith [Int.ceil_lt_add_one (Real.logb (p : ℝ) (N : ℝ))]
    rw [Real.logb, lt_div_iff₀ hlogp, ← Real.log_pow] at hcl
    exact_mod_cast (Real.log_lt_log_iff (pow_pos hp_pos _) hN_pos).mp hcl
  rw [← hk_eq, zpow_natCast]; set x : ℝ := (N : ℝ) / (p : ℝ) ^ k
  have hpk_pos := (stein_pos_data hp k).2.1
  have hx_gt : 1 / (p : ℝ) < x := by
    have hpow : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
      nth_rw 2 [← pow_one (p : ℝ)]; rw [← pow_add, Nat.add_sub_cancel' hk1]
    rw [div_lt_div_iff₀ hp_pos hpk_pos, hpow, one_mul]
    nlinarith [show (p : ℝ) ^ (k - 1) < (N : ℝ) from by exact_mod_cast hN_gt]
  have hx_le : x ≤ 1 := (div_le_one hpk_pos).mpr (by exact_mod_cast hN_le)
  have hc_eq : steinCoeff p x = steinScaleLimit p x / x ^ steinExponent p := by
    rcases eq_or_lt_of_le hx_le with h1 | hlt1
    · rw [h1, steinCoeff_one hp, steinScaleLimit_one hp, Real.one_rpow, div_one]
    · rw [steinCoeff_def, Int.fract_eq_self.mpr ⟨by linarith [show (0 : ℝ) < 1 / p by positivity],
        hlt1⟩]; split_ifs with hcond <;> [exact absurd hcond (not_le.mpr hx_gt); rfl]
  rw [← steinExponent_def, hc_eq, steinScaleLimit_div_prime_pow hp hN_le,
    ← rpow_steinExponent_pow hp k]
  have hx_pos : 0 < x := lt_trans (by positivity) hx_gt
  rw [show (N : ℝ) = x * (p : ℝ) ^ k by simp only [x]; field_simp [hpk_pos.ne'],
    Real.mul_rpow hx_pos.le hpk_pos.le]
  field_simp [(Real.rpow_pos_of_pos hx_pos _).ne', (Real.rpow_pos_of_pos hpk_pos _).ne']
/-- **Erratum Counterexample (Stein's Theorem)**: for every prime $p$, no continuous nowhere
differentiable function $c : \mathbb{R} \to \mathbb{R}$ can satisfy Stein's formula for all
$N > 1$. -/
theorem not_exists_continuous_nowhereDifferentiable_stein (p : ℕ) (hp : p.Prime) :
    ¬ ∃ c : ℝ → ℝ, Continuous c ∧ (∀ x : ℝ, ¬ DifferentiableAt ℝ c x) ∧
      ∀ N : ℕ, 1 < N → (Nat.binomNonDivCount p N : ℝ) =
        c ((N : ℝ) / (p : ℝ) ^ ⌈Real.logb (p : ℝ) (N : ℝ)⌉) *
          (N : ℝ) ^ (Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p) := by
  rintro ⟨c, hc_cont, hc_ndiff, hc_eq⟩
  set θ := Real.log ((p * (p + 1) / 2 : ℕ) : ℝ) / Real.log p; let F : ℝ → ℝ := fun x ↦ c x * x ^ θ
  have hp_pos := (stein_pos_data hp 0).1; have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hF_rat : ∀ {k a : ℕ}, 1 ≤ k → p ^ (k - 1) < a → a ≤ p ^ k →
      F ((a : ℝ) / (p : ℝ) ^ k) = (Nat.binomNonDivCount p a : ℝ) /
        ((p * (p + 1) / 2 : ℕ) : ℝ) ^ k := fun {k a} hk hlo hhi ↦ by
    have hfor := hc_eq a (lt_of_le_of_lt (Nat.one_le_pow _ _ hp.pos) hlo)
    rw [ceil_logb_eq_nat hp hlo hhi hk, zpow_natCast] at hfor; simp only [F]
    rw [Real.div_rpow (Nat.cast_nonneg a) (stein_pos_data hp k).2.1.le, ← mul_div_assoc, ← hfor,
      ← rpow_steinExponent_pow hp k]; rfl
  have hF_mono : MonotoneOn F (Set.Ioc (1 / (p : ℝ)) 1) := by
    intro x hx y hy hxy; rcases eq_or_lt_of_le hxy with rfl | hlt; · rfl
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1; have hy_pos := lt_trans hx_pos hlt
    let u : ℕ → ℝ := fun k ↦ (Nat.ceil (x * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k
    let v : ℕ → ℝ := fun k ↦ (Nat.floor (y * (p : ℝ) ^ k) : ℝ) / (p : ℝ) ^ k
    have hF_cont : ∀ z : ℝ, 0 < z → ContinuousAt F z := fun z hz ↦
      hc_cont.continuousAt.mul (continuousAt_id.rpow_const (Or.inl hz.ne'))
    have hev_le : ∀ᶠ k in Filter.atTop, F (u k) ≤ F (v k) := by
      filter_upwards [(tendsto_one_div_pow_zero hp).eventually
          (gt_mem_nhds (by linarith : (0 : ℝ) < (y - x) / 2)),
        Filter.eventually_ge_atTop 1] with k hk_sm hk1
      have hpk_pos := (stein_pos_data hp k).2.1
      have hx_le_u : x ≤ u k := (le_div_iff₀ hpk_pos).mpr (Nat.le_ceil _)
      have hu_lt : u k < x + 1 / (p : ℝ) ^ k := by
        simp only [u]; rw [div_lt_iff₀ hpk_pos, add_mul, one_div_mul_cancel hpk_pos.ne']
        exact Nat.ceil_lt_add_one (mul_nonneg hx_pos.le hpk_pos.le)
      have hv_gt : y - 1 / (p : ℝ) ^ k < v k := by
        rw [sub_lt_iff_lt_add]; simp only [v]; rw [← add_div, lt_div_iff₀ hpk_pos]
        exact Nat.lt_floor_add_one (y * (p : ℝ) ^ k)
      have hv_le_y : v k ≤ y :=
        (div_le_iff₀ hpk_pos).mpr (Nat.floor_le (mul_nonneg hy_pos.le hpk_pos.le))
      have ha12 : Nat.ceil (x * (p : ℝ) ^ k) ≤ Nat.floor (y * (p : ℝ) ^ k) := by
        exact_mod_cast ((div_lt_div_iff_of_pos_right hpk_pos).mp (by linarith : u k < v k)).le
      have ha1_lo : p ^ (k - 1) < Nat.ceil (x * (p : ℝ) ^ k) := by
        have h1 : 1 / (p : ℝ) < u k := hx.1.trans_le hx_le_u
        have hpow : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
          nth_rw 2 [← pow_one (p : ℝ)]; rw [← pow_add, Nat.add_sub_cancel' hk1]
        simp only [u] at h1; rw [div_lt_div_iff₀ hp_pos hpk_pos, one_mul] at h1
        conv_lhs at h1 => rw [hpow]
        have h1' : (p : ℝ) ^ (k - 1) < (Nat.ceil (x * (p : ℝ) ^ k) : ℝ) := by nlinarith
        rw [← Nat.cast_pow] at h1'; exact Nat.cast_lt.mp h1'
      have ha2_hi := (floor_div_pow_mem_Icc hp ⟨hy_pos.le, hy.2⟩ k).1
      simp only [u, v]; rw [hF_rat hk1 ha1_lo (ha12.trans ha2_hi),
        hF_rat hk1 (ha1_lo.trans_le ha12) ha2_hi]; gcongr; exact Nat.binomNonDivCount_mono p ha12
    exact le_of_tendsto_of_tendsto
      ((hF_cont x hx_pos).tendsto.comp (tendsto_ceil_div_pow hp hx_pos.le))
      ((hF_cont y hy_pos).tendsto.comp (tendsto_floor_div_pow hp hy_pos.le)) hev_le
  have hae := (MeasureTheory.ae_restrict_mem measurableSet_Ioo).and
    ((hF_mono.mono Set.Ioo_subset_Ioc_self).ae_differentiableWithinAt measurableSet_Ioo)
  have hex : ∃ x ∈ Set.Ioo (1 / (p : ℝ)) 1,
      DifferentiableWithinAt ℝ F (Set.Ioo (1 / (p : ℝ)) 1) x := by
    by_contra hnone; push Not at hnone
    have hvol0 : MeasureTheory.volume (Set.Ioo (1 / (p : ℝ)) 1) = 0 := by
      simpa using MeasureTheory.ae_iff.mp (hae.mono fun x hx ↦ hnone x hx.1 hx.2)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith [(div_lt_one hp_pos).mpr hp1]
  obtain ⟨x, hx_mem, hx_diff_within⟩ := hex
  have hx_pos : 0 < x := lt_trans (by positivity) hx_mem.1
  have hceq : c =ᶠ[nhds x] fun y : ℝ ↦ F y * y ^ (-θ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y (hy : 0 < y)
    simp only [F, mul_assoc, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, mul_one]
  exact hc_ndiff x (((hx_diff_within.differentiableAt (isOpen_Ioo.mem_nhds hx_mem)).mul
    (differentiableAt_id.rpow_const (Or.inl hx_pos.ne'))).congr_of_eventuallyEq hceq)
/-- Special case of `not_exists_continuous_nowhereDifferentiable_stein` at $p = 2$, refuting the
nowhere-differentiable claim for the Stolarsky--Harborth function. -/
theorem not_exists_continuous_nowhereDifferentiable_stolarsky_two :
    ¬ ∃ c : ℝ → ℝ, Continuous c ∧ (∀ x : ℝ, ¬ DifferentiableAt ℝ c x) ∧
      ∀ N : ℕ, 1 < N → (Nat.binomNonDivCount 2 N : ℝ) =
        c ((N : ℝ) / (2 : ℝ) ^ ⌈Real.logb (2 : ℝ) (N : ℝ)⌉) *
          (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
  rintro ⟨c, hc1, hc2, hc3⟩
  refine not_exists_continuous_nowhereDifferentiable_stein 2 Nat.prime_two
    ⟨c, hc1, hc2, fun N hN ↦ ?_⟩
  simpa [show (2 : ℕ) * (2 + 1) / 2 = 3 by decide] using hc3 N hN

end Real

namespace Nat

/-! ### Singmaster's Theorem, Chinese Remainder Theorem Bounds, and Trivial Bound -/
private lemma tendsto_singmaster_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Filter.Tendsto (fun N : ℕ ↦ (binomNonDivCount (p ^ e) N : ℝ) / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  let bad : ℕ → ℕ → ℕ → ℕ := fun k n m ↦
    ((Finset.range k).filter fun j ↦ n / p ^ j % p < m / p ^ j % p).card
  let cnt : ℕ → ℕ → ℕ := fun k t ↦
    ((Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter fun nm ↦ bad k nm.1 nm.2 ≤ t).card
  have hbad_succ : ∀ k q s a b, a < p → b < p → bad (k + 1) (q * p + a) (s * p + b) =
      bad k q s + if a < b then 1 else 0 := fun k q s a b ha hb ↦ by
    simp only [bad]
    rw [show Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      rcases x with _ | y <;> simp, Finset.filter_insert]
    have h0 : (q * p + a) / p ^ 0 % p < (s * p + b) / p ^ 0 % p ↔ a < b := by
      simp only [pow_zero, Nat.div_one, add_comm (q * p), add_comm (s * p),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have h0_nm : 0 ∉ ((Finset.range k).image (· + 1)).filter
        fun j ↦ (q * p + a) / p ^ j % p < (s * p + b) / p ^ j % p := by
      simp only [Finset.mem_filter, Finset.mem_image, not_and]; rintro ⟨y, _, hy⟩; omega
    have himg : (((Finset.range k).image (· + 1)).filter fun j ↦ (q * p + a) / p ^ j % p <
        (s * p + b) / p ^ j % p).card = ((Finset.range k).filter fun j ↦
        q / p ^ j % p < s / p ^ j % p).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        add_comm (q * p), Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt ha, zero_add,
        add_comm (s * p), Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hb, zero_add]
    split_ifs with h1 h2 h2 <;> [rw [Finset.card_insert_of_notMem h0_nm, himg];
      exact absurd (h0.mp h1) h2; exact absurd (h0.mpr h2) h1; rw [add_zero, himg]]
  have hS2 : ((Finset.range p ×ˢ Finset.range p).filter fun ab : ℕ × ℕ ↦ ¬ ab.1 < ab.2).card ≤
      p * (p + 1) / 2 := by
    have hle : ((Finset.range p ×ˢ Finset.range p).filter fun ab : ℕ × ℕ ↦ ¬ ab.1 < ab.2).card ≤
        ((Finset.range p).sigma fun a ↦ Finset.range (a + 1)).card :=
      Finset.card_le_card_of_injOn (fun ab ↦ ⟨ab.1, ab.2⟩) (fun ⟨_, _⟩ hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_sigma] at hab ⊢; exact ⟨hab.1.1, Nat.lt_succ_of_le (not_lt.mp hab.2)⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by rw [Sigma.ext_iff] at h; obtain ⟨rfl, he⟩ := h; cases he; rfl)
    simpa [Finset.card_sigma, sum_range_add_one] using hle
  have hrec : ∀ k t, cnt (k + 1) t ≤ cnt k t * (p * (p + 1) / 2) +
      if t = 0 then 0 else cnt k (t - 1) * p ^ 2 := fun k t ↦ by
    set S₁ := (Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter fun nm ↦ bad k nm.1 nm.2 ≤ t
    set S₂ := (Finset.range p ×ˢ Finset.range p).filter fun ab : ℕ × ℕ ↦ ¬ ab.1 < ab.2
    set S₀ := (Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter fun nm ↦ bad k nm.1 nm.2 ≤ t - 1
    set P := Finset.range p ×ˢ Finset.range p
    have hinj : Set.InjOn (fun nm : ℕ × ℕ ↦ ((nm.1 / p, nm.2 / p), (nm.1 % p, nm.2 % p)))
        ↑((Finset.range (p ^ (k + 1)) ×ˢ Finset.range (p ^ (k + 1))).filter
          fun nm ↦ bad (k + 1) nm.1 nm.2 ≤ t) := by
      rintro ⟨n1, m1⟩ _ ⟨n2, m2⟩ _ h; simp only [Prod.mk.injEq] at h
      ext <;> [rw [← Nat.div_add_mod n1 p, ← Nat.div_add_mod n2 p, h.1.1, h.2.1];
        rw [← Nat.div_add_mod m1 p, ← Nat.div_add_mod m2 p, h.1.2, h.2.2]]
    have hstep : ∀ n m, n < p ^ (k + 1) → m < p ^ (k + 1) → n / p < p ^ k ∧ m / p < p ^ k ∧
        n % p < p ∧ m % p < p ∧ bad (k + 1) n m = bad k (n / p) (m / p) +
          if n % p < m % p then 1 else 0 := fun n m hn hm ↦ by
      have hnr := Nat.mod_lt n hp.pos; have hmr := Nat.mod_lt m hp.pos
      refine ⟨Nat.div_lt_of_lt_mul (by rwa [← pow_succ']),
        Nat.div_lt_of_lt_mul (by rwa [← pow_succ']), hnr, hmr, ?_⟩
      conv_lhs => rw [show n = n / p * p + n % p by rw [mul_comm, Nat.div_add_mod],
        show m = m / p * p + m % p by rw [mul_comm, Nat.div_add_mod]]
      exact hbad_succ k (n / p) (m / p) (n % p) (m % p) hnr hmr
    rcases t with _ | t'
    · have hle : cnt (k + 1) 0 ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card_of_injOn _
        (fun ⟨n, m⟩ hnm ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            S₁, S₂] at hnm ⊢
          obtain ⟨hnp, hmp, hnr, hmr, hbd⟩ := hstep n m hnm.1.1 hnm.1.2
          rw [hbd] at hnm; split_ifs at hnm with hlt <;>
            [omega; exact ⟨⟨⟨hnp, hmp⟩, by omega⟩, ⟨⟨hnr, hmr⟩, hlt⟩⟩]) hinj
      simp only [↓reduceIte, add_zero]; rw [Finset.card_product] at hle
      exact hle.trans (Nat.mul_le_mul_left _ hS2)
    · have hle : cnt (k + 1) (t' + 1) ≤ (S₁ ×ˢ S₂ ∪ S₀ ×ˢ P).card := Finset.card_le_card_of_injOn _
        (fun ⟨n, m⟩ hnm ↦ by
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
            Finset.mem_range, S₁, S₂, S₀, P] at hnm ⊢
          obtain ⟨hnp, hmp, hnr, hmr, hbd⟩ := hstep n m hnm.1.1 hnm.1.2
          rw [hbd] at hnm; split_ifs at hnm with hlt <;>
            [exact Or.inr ⟨⟨⟨hnp, hmp⟩, by omega⟩, ⟨hnr, hmr⟩⟩;
             exact Or.inl ⟨⟨⟨hnp, hmp⟩, by omega⟩, ⟨⟨hnr, hmr⟩, hlt⟩⟩]) hinj
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine hle.trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_product,
        show P.card = p ^ 2 by simp [P, Finset.card_product, sq]]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hS2) _
  set α : ℝ := ((p * (p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2
  have hα_ge : (1 / 2 : ℝ) ≤ α := by
    rw [le_div_iff₀ (by positivity), cast_mul_succ_div_two]; nlinarith
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by rw [div_lt_one (by positivity), cast_mul_succ_div_two]; nlinarith
  have hcnt_le : ∀ k t, (cnt k t : ℝ) / (p : ℝ) ^ (2 * k) ≤ (2 * (k : ℝ) + 1) ^ t * α ^ k := by
    intro k; induction k with | zero => intro t; simp [cnt, bad] | succ k ih =>
      intro t; have hpow2 : (p : ℝ) ^ (2 * (k + 1)) = (p : ℝ) ^ (2 * k) * (p : ℝ) ^ 2 := by
        rw [mul_add, pow_add]
      rcases t with _ | t
      · have h0 := hrec k 0; simp only [↓reduceIte, add_zero] at h0
        have hnat : (cnt (k + 1) 0 : ℝ) ≤ (cnt k 0 : ℝ) * ((p * (p + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast h0
        rw [pow_zero, one_mul, hpow2, pow_succ]
        calc (cnt (k + 1) 0 : ℝ) / ((p : ℝ) ^ (2 * k) * (p : ℝ) ^ 2)
            ≤ ((cnt k 0 : ℝ) * ((p * (p + 1) / 2 : ℕ) : ℝ)) /
                ((p : ℝ) ^ (2 * k) * (p : ℝ) ^ 2) := by gcongr
          _ = ((cnt k 0 : ℝ) / (p : ℝ) ^ (2 * k)) * α := by simp only [α]; ring
          _ ≤ α ^ k * α := by gcongr; simpa using ih 0
      · have h := hrec k (t + 1); simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel] at h
        have hnat : (cnt (k + 1) (t + 1) : ℝ) ≤ (cnt k (t + 1) : ℝ) * ((p * (p + 1) / 2 : ℕ) : ℝ) +
            (cnt k t : ℝ) * (p : ℝ) ^ 2 := by exact_mod_cast h
        have hstep : (cnt (k + 1) (t + 1) : ℝ) / (p : ℝ) ^ (2 * (k + 1)) ≤
            α * ((cnt k (t + 1) : ℝ) / (p : ℝ) ^ (2 * k)) + (cnt k t : ℝ) / (p : ℝ) ^ (2 * k) := by
          rw [hpow2]; calc (cnt (k + 1) (t + 1) : ℝ) / ((p : ℝ) ^ (2 * k) * (p : ℝ) ^ 2) ≤
              ((cnt k (t + 1) : ℝ) * ((p * (p + 1) / 2 : ℕ) : ℝ) + (cnt k t : ℝ) * (p : ℝ) ^ 2) /
                ((p : ℝ) ^ (2 * k) * (p : ℝ) ^ 2) := by gcongr
            _ = _ := by simp only [α]; field_simp [hp_pos.ne']
        have hbinom : (2 * (k : ℝ) + 1) ^ (t + 1) + 2 * (2 * (k : ℝ) + 1) ^ t ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (t + 1) := by
          push_cast; rw [show 2 * ((k : ℝ) + 1) + 1 = (2 * (k : ℝ) + 1) + 2 by ring]
          have h0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
          calc (2 * (k : ℝ) + 1) ^ (t + 1) + 2 * (2 * (k : ℝ) + 1) ^ t
              = (2 * (k : ℝ) + 1 + 2) * (2 * (k : ℝ) + 1) ^ t := by rw [pow_succ]; ring
            _ ≤ (2 * (k : ℝ) + 1 + 2) * (2 * (k : ℝ) + 1 + 2) ^ t :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) t) (by linarith)
            _ = (2 * (k : ℝ) + 1 + 2) ^ (t + 1) := by rw [pow_succ]; ring
        have h2a := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * α) (mul_nonneg
          (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1) t) (pow_nonneg hα0.le k))
        have hpow_a : α ^ (k + 1) = α * α ^ k := by rw [pow_succ]; ring
        calc (cnt (k + 1) (t + 1) : ℝ) / (p : ℝ) ^ (2 * (k + 1))
            ≤ α * ((2 * (k : ℝ) + 1) ^ (t + 1) * α ^ k) + (2 * (k : ℝ) + 1) ^ t * α ^ k := by
              linarith [hstep, mul_le_mul_of_nonneg_left (ih (t + 1)) hα0.le, ih t]
          _ ≤ ((2 * (k : ℝ) + 1) ^ (t + 1) + 2 * (2 * (k : ℝ) + 1) ^ t) * α ^ (k + 1) := by
              rw [hpow_a]; linarith
          _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (t + 1) * α ^ (k + 1) := by gcongr
  have hmod_div : ∀ j a, (a % p ^ (j + 1)) / p ^ j = a / p ^ j % p := fun j a ↦ by
    have h1 : a / p ^ j = p * (a / p ^ (j + 1)) + (a % p ^ (j + 1)) / p ^ j := by
      conv_lhs => rw [← Nat.div_add_mod a (p ^ (j + 1))]
      rw [pow_succ, mul_assoc (p ^ j), Nat.mul_add_div (pow_pos hp.pos j)]
    rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul
      (by rw [← pow_succ]; exact Nat.mod_lt a (pow_pos hp.pos (j + 1))))]
  have hle_cnt : ∀ k, binomNonDivCount (p ^ e) (p ^ k) ≤ cnt k (e - 1) := fun k ↦ by
    rw [binomNonDivCount_def]; set T := (Finset.range (p ^ k)).sigma fun n ↦
      (Finset.range (n + 1)).filter fun m ↦ ¬ p ^ e ∣ n.choose m
    rw [show ∑ n ∈ Finset.range (p ^ k), ((Finset.range (n + 1)).filter
        fun m ↦ ¬ p ^ e ∣ n.choose m).card = T.card from (Finset.card_sigma _ _).symm]
    refine Finset.card_le_card_of_injOn (fun nm ↦ (nm.1, nm.2)) (fun ⟨n, m⟩ hnm ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_filter, Finset.mem_product, T] at hnm ⊢
    have hmn : m ≤ n := Nat.lt_succ_iff.mp hnm.2.1; refine ⟨⟨hnm.1, hmn.trans_lt hnm.1⟩, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.le_zero] at hmn; subst hmn; simp [bad]
    · have hfac := Nat.factorization_choose hp hmn
        ((Nat.log_lt_of_lt_pow hn_pos.ne' hnm.1).trans (Nat.lt_succ_self k))
      have hfac_lt : (n.choose m).factorization p < e := by
        by_contra hge; exact hnm.2.2
          ((hp.pow_dvd_iff_le_factorization (Nat.choose_pos hmn).ne').mpr (not_lt.mp hge))
      have hbad_le : bad k n m ≤ ((Finset.Ico 1 (k + 1)).filter
          fun i ↦ p ^ i ≤ m % p ^ i + (n - m) % p ^ i).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩; by_contra hlt_carry
        have hadd_mod : (m % p ^ (j + 1) + (n - m) % p ^ (j + 1)) % p ^ (j + 1) =
            n % p ^ (j + 1) := by rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_sub_of_le hmn]
        rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_carry)] at hadd_mod
        have hle_div := Nat.div_le_div_right (c := p ^ j) ((Nat.le_add_right _ _).trans_eq hadd_mod)
        rw [hmod_div j m, hmod_div j n] at hle_div; omega
      have hfac' : (n.choose m).factorization p = ((Finset.Ico 1 (k + 1)).filter
          fun i ↦ p ^ i ≤ m % p ^ i + (n - m) % p ^ i).card := by simpa [Finset.card] using hfac
      change bad k n m ≤ e - 1; omega
  let k : ℕ → ℕ := fun N ↦ Nat.log p N + 1
  have hk_tend : Filter.Tendsto k Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨p ^ b, fun N hN ↦ by
      have := (Nat.le_log_iff_pow_le hp.one_lt (Nat.ne_of_gt
        (lt_of_lt_of_le (pow_pos hp.pos b) hN))).mpr hN; dsimp only [k]; omega⟩
  have hpoly_tend : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ (e - 1) * α ^ n)
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (e - 1) * ((n : ℝ) ^ (e - 1) * α ^ n))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_const_mul_const_pow_of_lt_one (e - 1) hα0.le hα1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [← mul_assoc, ← mul_pow]; gcongr; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul (hpoly_tend.comp hk_tend) :
      Filter.Tendsto (fun N : ℕ ↦ (p : ℝ) ^ 2 * ((2 * (k N : ℝ) + 1) ^ (e - 1) * α ^ k N))
        Filter.atTop (nhds 0)) (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hpow_le : p ^ k N ≤ p * N := by
    rw [show p ^ k N = p * p ^ Nat.log p N by rw [pow_succ']]
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (by omega))
  have hcount : (binomNonDivCount (p ^ e) N : ℝ) ≤ (cnt (k N) (e - 1) : ℝ) := by
    exact_mod_cast (binomNonDivCount_mono (p ^ e) (Nat.lt_pow_succ_log_self hp.one_lt N).le).trans
      (hle_cnt (k N))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpk_sq : (p : ℝ) ^ (2 * k N) ≤ (p : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    have h1 : ((p : ℝ) ^ k N) ^ 2 ≤ ((p : ℝ) * (N : ℝ)) ^ 2 := by gcongr; exact_mod_cast hpow_le
    rw [show (p : ℝ) ^ (2 * k N) = ((p : ℝ) ^ k N) ^ 2 by rw [mul_comm, pow_mul]]
    linarith [show ((p : ℝ) * (N : ℝ)) ^ 2 = (p : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
  calc (binomNonDivCount (p ^ e) N : ℝ) / (N : ℝ) ^ 2 ≤
      (cnt (k N) (e - 1) : ℝ) / (N : ℝ) ^ 2 := by gcongr
    _ = (p : ℝ) ^ 2 * ((cnt (k N) (e - 1) : ℝ) / ((p : ℝ) ^ 2 * (N : ℝ) ^ 2)) := by
          field_simp [hp_pos.ne']
    _ ≤ (p : ℝ) ^ 2 * ((cnt (k N) (e - 1) : ℝ) / (p : ℝ) ^ (2 * k N)) := by gcongr
    _ ≤ (p : ℝ) ^ 2 * ((2 * (k N : ℝ) + 1) ^ (e - 1) * α ^ k N) := by
          gcongr; exact hcnt_le (k N) (e - 1)
private lemma binomNonDivCount_le_sum_primeFactors {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    binomNonDivCount d N ≤ ∑ p ∈ d.primeFactors, binomNonDivCount (p ^ d.factorization p) N := by
  simp only [binomNonDivCount_def]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun n _ ↦ ?_
  calc ((Finset.range (n + 1)).filter fun m ↦ ¬ d ∣ n.choose m).card
      ≤ ((d.primeFactors).biUnion fun p ↦ (Finset.range (n + 1)).filter
          fun m ↦ ¬ p ^ d.factorization p ∣ n.choose m).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        rw [Finset.mem_filter] at hm; rw [Finset.mem_biUnion]; by_contra hnone; push Not at hnone
        apply hm.2; rcases Nat.eq_zero_or_pos (n.choose m) with h0 | hpos
        · rw [h0]; exact dvd_zero d
        · rw [← _root_.Nat.factorization_le_iff_dvd (by omega) hpos.ne']; intro p
          by_cases hp : p ∈ d.primeFactors
          · have := hnone p hp; rw [Finset.mem_filter] at this
            exact ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hpos.ne').mp
              (not_not.mp fun h ↦ this ⟨hm.1, h⟩)
          · rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)]
            exact Nat.zero_le _
    _ ≤ _ := Finset.card_biUnion_le
private lemma tendsto_affine_div_sub_one (a b : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (a * (N : ℝ) + b) / ((N : ℝ) - 1)) Filter.atTop (nhds a) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hdiv := (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv) :
    Filter.Tendsto (fun N : ℕ ↦ a + b * (1 / (N : ℝ))) Filter.atTop (nhds a)).div
    (by simpa using tendsto_const_nhds.sub hinv :
      Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) Filter.atTop (nhds 1)) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 2]
    with N hN; simp only [Pi.div_apply]; field_simp [show (N : ℝ) ≠ 0 from by exact_mod_cast (by
    omega : N ≠ 0)]
/-- **Singmaster's Theorem (1974)**: every integer $d \ge 1$ divides almost all binomial
coefficients, i.e., $\frac{2}{N(N-1)} \#\{0 \le m \le n < N : d \mid \binom{n}{m}\} \to 1$. -/
theorem tendsto_singmaster_dvd : ∀ d : ℕ, 1 ≤ d →
    Filter.Tendsto (fun N : ℕ ↦ (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (binomDvdCount d N : ℝ))
      Filter.atTop (nhds 1) := fun d hd ↦ by
  have hsum_tend : Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ d.primeFactors,
      (binomNonDivCount (p ^ d.factorization p) N : ℝ) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum d.primeFactors fun p hp ↦
      tendsto_singmaster_prime_pow (Nat.prime_of_mem_primeFactors hp)
        (Nat.succ_le_iff.mpr (Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) (by omega) (Nat.dvd_of_mem_primeFactors hp)))
  have hnondiv_tend : Filter.Tendsto (fun N : ℕ ↦ (binomNonDivCount d N : ℝ) / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend (fun _ ↦ by positivity)
      fun N ↦ by rw [← Finset.sum_div]; exact (div_le_div_of_nonneg_right
        (by exact_mod_cast binomNonDivCount_le_sum_primeFactors hd N) (by positivity))
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 * (N : ℝ) + 1) / ((N : ℝ) - 1) -
      ((2 * (N : ℝ) + 0) / ((N : ℝ) - 1)) * ((binomNonDivCount d N : ℝ) / (N : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_affine_div_sub_one 1 1).sub ((tendsto_affine_div_sub_one 2 0).mul hnondiv_tend)
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ N from Nat.cast_le.mpr hN]
  have hpart := binomNonDivCount_add_binomDvdCount d N
  have hle : binomNonDivCount d N ≤ N * (N + 1) / 2 := by omega
  rw [show (binomDvdCount d N : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 - (binomNonDivCount d N : ℝ) by
    rw [show binomDvdCount d N = N * (N + 1) / 2 - binomNonDivCount d N by omega, Nat.cast_sub hle,
      cast_mul_succ_div_two]]
  field_simp [hN0, hNm1]; ring
/-- Almost all binomial coefficients are divisible by $6$. -/
theorem tendsto_six_dvd_binom :
    Filter.Tendsto (fun N : ℕ ↦ (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (binomDvdCount 6 N : ℝ))
      Filter.atTop (nhds 1) := tendsto_singmaster_dvd 6 (by norm_num)
/-- Trivial upper bound: the number of binomial coefficients coprime to $6$ with $0 \le m \le n < N$
is at most $N^{\log 3 / \log 2}$. -/
theorem binomCoprimeCount_six_trivial_le (N : ℕ) :
    (binomCoprimeCount 6 N : ℝ) ≤ (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
  have hle : binomCoprimeCount 6 N ≤ binomNonDivCount 2 N :=
    Finset.sum_le_sum fun n _ ↦ Finset.card_le_card fun m hm ↦ by
      simp only [Finset.mem_filter] at hm ⊢; refine ⟨hm.1, fun hdvd2 ↦ ?_⟩
      have h2 : 2 ∣ Nat.gcd (n.choose m) 6 := Nat.dvd_gcd hdvd2 (by decide)
      rw [Nat.Coprime] at hm; rw [hm.2] at h2; omega
  have h2 := Prime.binomNonDivCount_le_rpow Nat.prime_two N
  norm_num at h2; exact (Nat.cast_le.mpr hle).trans h2
/-- CRT bounds for $\gcd(\binom{n}{m}, 6) = 2$:
$c_3 N^{\log 6 / \log 3} \le \#\{0 \le m \le n < N : \gcd(\binom{n}{m}, 6) = 2\}$
for $N \ge 3$, and upper bound $N^{\log 6 / \log 3}$ for all $N \in \mathbb{N}$. -/
theorem binomGcdEqCount_six_two_bounds :
    (∃ c₃ : ℝ, 0 < c₃ ∧
        ∀ N : ℕ, 3 ≤ N → c₃ * (N : ℝ) ^ (Real.log 6 / Real.log 3) ≤ (binomGcdEqCount 6 2 N : ℝ)) ∧
      ∀ N : ℕ, (binomGcdEqCount 6 2 N : ℝ) ≤ (N : ℝ) ^ (Real.log 6 / Real.log 3) := by
  refine ⟨?_, fun N ↦ ?_⟩
  · have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hexp_lt : Real.log 3 / Real.log 2 < Real.log 6 / Real.log 3 := by
      have hl : 5 * Real.log 3 < 8 * Real.log 2 := by
        have := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
        rwa [Real.log_pow, Real.log_pow] at this
      have h6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have h1 : Real.log 3 / Real.log 2 < 8 / 5 := (div_lt_iff₀ hlog2).mpr (by linarith)
      have hratio : (5 : ℝ) / 8 < Real.log 2 / Real.log 3 :=
        (div_lt_div_iff₀ (by norm_num) hlog3).mpr (by linarith)
      rw [h6_eq, add_div, div_self hlog3.ne']; linarith
    have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (Real.log 3 / Real.log 2 -
        Real.log 6 / Real.log 3)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hexp_lt)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ :=
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists_forall_of_atTop
    set M := max N₀ 3; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hMpow_pos : 0 < (M : ℝ) ^ (Real.log 6 / Real.log 3) := Real.rpow_pos_of_pos hM_pos _
    refine ⟨min (1 / 4) (1 / (M : ℝ) ^ (Real.log 6 / Real.log 3)),
      lt_min (by norm_num) (one_div_pos.mpr hMpow_pos), fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNpow_pos : 0 < (N : ℝ) ^ (Real.log 6 / Real.log 3) := Real.rpow_pos_of_pos hN_pos _
    by_cases hNM : M ≤ N
    · have htriv :
          (binomCoprimeCount 6 N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (Real.log 6 / Real.log 3) := by
        refine (binomCoprimeCount_six_trivial_le N).trans ?_
        rw [show (N : ℝ) ^ (Real.log 3 / Real.log 2) = (N : ℝ) ^ (Real.log 3 / Real.log 2 -
            Real.log 6 / Real.log 3) * (N : ℝ) ^ (Real.log 6 / Real.log 3) by
          rw [← Real.rpow_add hN_pos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right (hN₀ N ((le_max_left _ _).trans hNM)).le hNpow_pos.le
      have h3 : (1 / 2 : ℝ) * (N : ℝ) ^ (Real.log 6 / Real.log 3) < (binomNonDivCount 3 N : ℝ) := by
        simpa [show (3 * (3 + 1) / 2 : ℕ) = 6 by decide] using
          Prime.half_rpow_lt_binomNonDivCount Nat.prime_three (by omega : 1 ≤ N)
      have hpart := binomCoprimeCount_six_add_gcdEqCount_eq (d := 3) (g := 2) (by decide)
        (Or.inl rfl) (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> decide) N
      have hcast : (binomGcdEqCount 6 2 N : ℝ) =
          (binomNonDivCount 3 N : ℝ) - (binomCoprimeCount 6 N : ℝ) := by
        rw [binomGcdEqCount_six_two_eq N, Nat.cast_sub (by omega)]
      have hmin_le := mul_le_mul_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (1 / (M : ℝ) ^ (Real.log 6 / Real.log 3))) hNpow_pos.le
      linarith
    · have hN_ge1 : (1 : ℝ) ≤ (binomGcdEqCount 6 2 N : ℝ) := by
        have h3_val : 1 ≤ binomGcdEqCount 6 2 3 := by rw [binomGcdEqCount_def]; decide
        exact_mod_cast h3_val.trans (binomGcdEqCount_mono 6 2 hN)
      have hpow_le : (N : ℝ) ^ (Real.log 6 / Real.log 3) ≤ (M : ℝ) ^ (Real.log 6 / Real.log 3) :=
        Real.rpow_le_rpow hN_pos.le (Nat.cast_le.mpr (Nat.lt_of_not_ge hNM).le) (by positivity)
      calc min (1 / 4 : ℝ) (1 / (M : ℝ) ^ (Real.log 6 / Real.log 3)) *
            (N : ℝ) ^ (Real.log 6 / Real.log 3)
          ≤ (1 / (M : ℝ) ^ (Real.log 6 / Real.log 3)) * (M : ℝ) ^ (Real.log 6 / Real.log 3) :=
            mul_le_mul (min_le_right _ _) hpow_le hNpow_pos.le (by positivity)
        _ = 1 := one_div_mul_cancel hMpow_pos.ne'
        _ ≤ (binomGcdEqCount 6 2 N : ℝ) := hN_ge1
  · have hle : binomGcdEqCount 6 2 N ≤ binomNonDivCount 3 N := by
      rw [binomGcdEqCount_six_two_eq]; exact Nat.sub_le _ _
    have h3 := Prime.binomNonDivCount_le_rpow Nat.prime_three N
    rw [show (3 * (3 + 1) / 2 : ℕ) = 6 by decide] at h3
    exact (Nat.cast_le.mpr hle).trans (by simpa using h3)

end Nat

end Papers.arxiv_2608_08098

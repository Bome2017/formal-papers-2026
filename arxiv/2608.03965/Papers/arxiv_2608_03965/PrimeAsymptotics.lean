module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Primorial

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Halved-Flag Order and Degree Formulas, Asymptotics, and Prime Parameter Selection

This module formalizes the arithmetic, asymptotic, and prime-selection ingredients of Wouter Cames
van Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`),
under standard Lean axioms:

* In `QAnalogue`, we study the halved-flag degree upper bound
  $K_q = (q + 1)^k ((q + 1)^k - 1)$ and the halved-flag order formula
  $N_q = [2k + 1]_q! / (q + 1)^k$, establishing exact divisibility $(q + 1)^k \mid [2k + 1]_q!$,
  positivity and strict degree-power bounds $K_q + 1 < (q + 1)^{2k}$, small-parameter evaluations,
  the $q \to \infty$ asymptotic equivalences $[2k + 1]_q! \sim q^{k(2k + 1)}$,
  $N_q \sim q^{2k^2}$, $K_q \sim q^{2k}$, and $N_q \sim K_q^k$, and the quantitative second-order
  rate expansion $N_q^{1/k} / K_q = 1 - (2k - 1)/q + O_k(q^{-2})$ for $k \ge 2$.
* In `Nat`, we define `Nat.prevPrimeBelow` (the largest prime at most $x$) and
  `Nat.degreePrimeParam` (selecting the largest prime at most $d^{1/(2k)} - 1$), deduce from the
  rational Prime Number Theorem `Nat.tendsto_primeCounting_floor_div_div_log` that every interval
  $((1 - \delta) x, x]$ eventually contains a prime and hence `prevPrimeBelow x / x → 1`, and prove
  the prime-power, degree-bound, and $d \to \infty$ asymptotic properties of
  `Nat.degreePrimeParam` used in the vertex and edge Moore-bound constructions.

## Main declarations

- `QAnalogue.halvedFlagDegBound`, `QAnalogue.halvedFlagOrderFormula`: the degree bound $K_q$ and
  order formula $N_q$ of the halved-flag graph parameters.
- `QAnalogue.pow_add_one_dvd_qFactorial_odd`, `QAnalogue.halvedFlagOrderFormula_mul_pow`,
  `QAnalogue.halvedFlagDegBound_add_one_lt_pow`: exact divisibility $(q + 1)^k \mid [2k + 1]_q!$
  and the strict inequality $K_q + 1 < (q + 1)^{2k}$.
- `QAnalogue.tendsto_qFactorial_div_pow`, `QAnalogue.tendsto_halvedFlagOrderFormula_div_pow`,
  `QAnalogue.tendsto_halvedFlagDegBound_div_pow`,
  `QAnalogue.tendsto_halvedFlagOrderFormula_div_degBound_pow`: fixed-$k$ asymptotics as
  $q \to \infty$.
- `QAnalogue.isBigO_halvedFlagOrderFormula_rpow_div_degBound`: second-order asymptotic expansion
  $N_q^{1/k} / K_q - (1 - (2k - 1)/q) = O(q^{-2})$ for $k \ge 2$.
- `Nat.prevPrimeBelow`, `Nat.exists_prime_Ioc_eventually`, `Nat.tendsto_prevPrimeBelow_div_self`,
  `Nat.tendsto_prevPrimeBelow_atTop`: largest prime below $x$ and its Prime Number Theorem
  asymptotics.
- `Nat.degreePrimeParam`, `Nat.prime_degreePrimeParam`, `Nat.degreePrimeParam_add_one_pow_le`,
  `Nat.halvedFlagDegBound_degreePrimeParam_add_one_le`,
  `Nat.tendsto_degreePrimeParam_div_rpow`,
  `Nat.tendsto_halvedFlagDegBound_degreePrimeParam_div`,
  `Nat.tendsto_halvedFlagOrderFormula_degreePrimeParam_div_pow`: prime field-size selection
  $q \le d^{1/(2k)} - 1$ and resulting degree and order asymptotics as $d \to \infty$.

## Source correspondence

- Section 2 ($q$-integer and $q$-factorial conventions, via `QAnalogue.qInt` and
  `QAnalogue.qFactorial`) and Section 3, Proposition 3.1 (`\label{prop:H}`, `\eqref{eq:H-order}`,
  `\eqref{eq:H-degree}`, and `\eqref{eq:N-K-asymptotic}`):
  `QAnalogue.halvedFlagDegBound`, `QAnalogue.halvedFlagDegBound_pos`,
  `QAnalogue.halvedFlagDegBound_add_one_lt_pow`, `QAnalogue.pow_add_one_dvd_qFactorial_odd`,
  `QAnalogue.halvedFlagOrderFormula`, `QAnalogue.halvedFlagOrderFormula_mul_pow`,
  `QAnalogue.halvedFlagOrderFormula_pos`, `QAnalogue.halvedFlagOrderFormula_one_two`,
  `QAnalogue.halvedFlagDegBound_one_two`, `QAnalogue.halvedFlagOrderFormula_two_two`,
  `QAnalogue.halvedFlagDegBound_two_two`, `QAnalogue.tendsto_qFactorial_div_pow`,
  `QAnalogue.tendsto_halvedFlagOrderFormula_div_pow`,
  `QAnalogue.tendsto_halvedFlagDegBound_div_pow`,
  `QAnalogue.tendsto_halvedFlagOrderFormula_div_degBound_pow`.
- Section 3, Remark 3.2 (second-order rate expansion of $N_q^{1/k} / K_q$ for $k \ge 2$):
  `QAnalogue.isBigO_halvedFlagOrderFormula_rpow_div_degBound`.
- Section 3 and Section 4, Prime Number Theorem parameter selection $q \le d^{1/(2k)} - 1$ in the
  proofs of Theorem 1.1 (`\label{thm:vertex}`) and Corollary 1.2 (`\label{cor:edge}`):
  `Nat.prevPrimeBelow`, `Nat.prime_prevPrimeBelow`, `Nat.isPrimePow_prevPrimeBelow`,
  `Nat.two_le_prevPrimeBelow`, `Nat.cast_prevPrimeBelow_le`, `Nat.le_prevPrimeBelow_of_prime`,
  `Nat.exists_prime_Ioc_eventually`, `Nat.tendsto_prevPrimeBelow_div_self`,
  `Nat.tendsto_prevPrimeBelow_atTop`, `Nat.degreePrimeParam`, `Nat.prime_degreePrimeParam`,
  `Nat.isPrimePow_degreePrimeParam`, `Nat.two_le_degreePrimeParam`,
  `Nat.degreePrimeParam_add_one_pow_le`, `Nat.halvedFlagDegBound_degreePrimeParam_add_one_le`,
  `Nat.halvedFlagDegBound_degreePrimeParam_lt`, `Nat.tendsto_degreePrimeParam_atTop`,
  `Nat.tendsto_degreePrimeParam_div_rpow`, `Nat.tendsto_halvedFlagDegBound_degreePrimeParam_div`,
  `Nat.tendsto_halvedFlagOrderFormula_degreePrimeParam_div_pow`.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2608_03965

namespace QAnalogue

open _root_.QAnalogue

/-! ### Halved-Flag Degree and Order Formulas and Divisibility -/

/-- The halved-flag degree upper bound $K_q = (q + 1)^k ((q + 1)^k - 1)$ for parameters
$k, q \in \mathbb{N}$. -/
def halvedFlagDegBound (k q : ℕ) : ℕ := (q + 1) ^ k * ((q + 1) ^ k - 1)

/-- Explicit unfolding of `QAnalogue.halvedFlagDegBound`. -/
lemma halvedFlagDegBound_def (k q : ℕ) :
    halvedFlagDegBound k q = (q + 1) ^ k * ((q + 1) ^ k - 1) :=
  rfl

@[simp, grind =]
lemma halvedFlagDegBound_zero_left (q : ℕ) : halvedFlagDegBound 0 q = 0 := by
  simp [halvedFlagDegBound_def]

@[simp, grind =]
lemma halvedFlagDegBound_zero_right (k : ℕ) : halvedFlagDegBound k 0 = 0 := by
  simp [halvedFlagDegBound_def]

/-- For $k \ge 1$ and $q \ge 2$, the halved-flag degree upper bound
$K_q = (q + 1)^k ((q + 1)^k - 1)$ is strictly positive. -/
theorem halvedFlagDegBound_pos {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    0 < halvedFlagDegBound k q := by
  have hpow : 3 ≤ (q + 1) ^ k := by
    calc 3 ≤ (q + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [halvedFlagDegBound_def]
  exact Nat.mul_pos (by omega) (by omega)

/-- For $k \ge 1$ and $q \ge 2$, the halved-flag degree bound satisfies the strict inequality
$K_q + 1 < (q + 1)^{2k}$. -/
theorem halvedFlagDegBound_add_one_lt_pow {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    halvedFlagDegBound k q + 1 < (q + 1) ^ (2 * k) := by
  have hpow : 3 ≤ (q + 1) ^ k := by
    calc 3 ≤ (q + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hsq : (q + 1) ^ (2 * k) = (q + 1) ^ k * (q + 1) ^ k := by
    rw [mul_comm 2 k, pow_mul, sq]
  rw [halvedFlagDegBound_def, hsq]
  have hident : (q + 1) ^ k * ((q + 1) ^ k - 1) + (q + 1) ^ k = (q + 1) ^ k * (q + 1) ^ k := by
    calc (q + 1) ^ k * ((q + 1) ^ k - 1) + (q + 1) ^ k
        = (q + 1) ^ k * ((q + 1) ^ k - 1 + 1) := by rw [mul_add, mul_one]
      _ = (q + 1) ^ k * (q + 1) ^ k := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-- For all $k, q \in \mathbb{N}$, $(q + 1)^k$ divides the odd $q$-factorial $[2k + 1]_q!$. -/
theorem pow_add_one_dvd_qFactorial_odd (k q : ℕ) :
    (q + 1) ^ k ∣ qFactorial q (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : qFactorial q (2 * (m + 1) + 1) =
        (qFactorial q (2 * m + 1) * qInt q (2 * (m + 1))) * qInt q (2 * m + 3) := by
      change qFactorial q (2 * m + 3) = _
      rw [qFactorial_succ q (2 * m + 2), qFactorial_succ q (2 * m + 1)]
      congr 2
    have hq2 : qInt q 2 = q + 1 := by
      rw [qInt_succ, qInt_one_right, pow_one, add_comm]
    have hdvd_even : q + 1 ∣ qInt q (2 * (m + 1)) := by
      rw [← hq2]
      exact qInt_dvd_of_dvd q (dvd_mul_right 2 (m + 1))
    rw [hstep, pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul ih hdvd_even) _

/-- The halved-flag vertex count formula $N_q = [2k + 1]_q! / (q + 1)^k$ for parameters
$k, q \in \mathbb{N}$. -/
def halvedFlagOrderFormula (k q : ℕ) : ℕ := qFactorial q (2 * k + 1) / (q + 1) ^ k

/-- Explicit unfolding of `QAnalogue.halvedFlagOrderFormula`. -/
lemma halvedFlagOrderFormula_def (k q : ℕ) :
    halvedFlagOrderFormula k q = qFactorial q (2 * k + 1) / (q + 1) ^ k :=
  rfl

@[simp, grind =]
lemma halvedFlagOrderFormula_zero_left (q : ℕ) : halvedFlagOrderFormula 0 q = 1 := by
  simp [halvedFlagOrderFormula_def]

private lemma qInt_zero_left_succ (n : ℕ) : qInt (0 : ℕ) (n + 1) = 1 := by
  rw [qInt_succ']
  simp

private lemma qFactorial_zero_left (n : ℕ) : qFactorial (0 : ℕ) n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ih, qInt_zero_left_succ, mul_one]

@[simp, grind =]
lemma halvedFlagOrderFormula_zero_right (k : ℕ) : halvedFlagOrderFormula k 0 = 1 := by
  simp [halvedFlagOrderFormula_def, qFactorial_zero_left]

/-- Exact multiplicative cancellation $N_q (q + 1)^k = [2k + 1]_q!$ for all
$k, q \in \mathbb{N}$. -/
theorem halvedFlagOrderFormula_mul_pow (k q : ℕ) :
    halvedFlagOrderFormula k q * (q + 1) ^ k = qFactorial q (2 * k + 1) := by
  rw [halvedFlagOrderFormula_def]
  exact Nat.div_mul_cancel (pow_add_one_dvd_qFactorial_odd k q)

private lemma qInt_nat_pos (q n : ℕ) : 0 < qInt q (n + 1) := by
  rw [qInt_succ']
  omega

private lemma qFactorial_nat_pos (q n : ℕ) : 0 < qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ]; exact Nat.mul_pos ih (qInt_nat_pos q n)

/-- For all $k, q \in \mathbb{N}$, the halved-flag order formula $N_q$ is strictly positive. -/
theorem halvedFlagOrderFormula_pos (k q : ℕ) : 0 < halvedFlagOrderFormula k q := by
  by_contra! hle
  have hzero : halvedFlagOrderFormula k q = 0 := Nat.le_zero.mp hle
  have hmul := halvedFlagOrderFormula_mul_pow k q
  rw [hzero, zero_mul] at hmul
  exact (qFactorial_nat_pos q (2 * k + 1)).ne hmul

/-- Concrete evaluation $N_2 = 7$ at $(k, q) = (1, 2)$. -/
theorem halvedFlagOrderFormula_one_two : halvedFlagOrderFormula 1 2 = 7 := rfl

/-- Concrete evaluation $K_2 = 6$ at $(k, q) = (1, 2)$. -/
theorem halvedFlagDegBound_one_two : halvedFlagDegBound 1 2 = 6 := rfl

/-- Concrete evaluation $N_2 = 1085$ at $(k, q) = (2, 2)$. -/
theorem halvedFlagOrderFormula_two_two : halvedFlagOrderFormula 2 2 = 1085 := rfl

/-- Concrete evaluation $K_2 = 72$ at $(k, q) = (2, 2)$. -/
theorem halvedFlagDegBound_two_two : halvedFlagDegBound 2 2 = 72 := rfl

/-! ### Fixed-$k$ Asymptotics as $q \to \infty$ and Quantitative Second-Order Expansion -/

@[simp, grind =]
lemma natCast_qInt {R : Type*} [Semiring R] (q n : ℕ) :
    ((qInt q n : ℕ) : R) = qInt (q : R) n :=
  map_qInt (Nat.castRingHom R) q n

@[simp, grind =]
lemma natCast_qFactorial {R : Type*} [Semiring R] (q n : ℕ) :
    ((qFactorial q n : ℕ) : R) = qFactorial (q : R) n :=
  map_qFactorial (Nat.castRingHom R) q n

private lemma tendsto_qInt_div_pow (m : ℕ) :
    Tendsto (fun q : ℕ ↦ (qInt q (m + 1) : ℝ) / (q : ℝ) ^ m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinv : Tendsto (fun q : ℕ ↦ ((q : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto
        (fun q : ℕ ↦ ((qInt q (m + 1) : ℝ) / (q : ℝ) ^ m) * ((q : ℝ))⁻¹ + 1)
        atTop (𝓝 (1 * 0 + 1)) :=
      (ih.mul hinv).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [qInt_succ (q : ℝ) (m + 1), pow_succ]
    field_simp [hq0]

private lemma tendsto_qFactorial_div_pow_choose (n : ℕ) :
    Tendsto (fun q : ℕ ↦ (qFactorial q n : ℝ) / (q : ℝ) ^ (n.choose 2)) atTop (𝓝 1) := by
  induction n with
  | zero =>
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp [hc0]
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hprod := ih.mul (tendsto_qInt_div_pow n)
    rw [mul_one] at hprod
    refine hprod.congr fun q ↦ ?_
    rw [qFactorial_succ, hch, pow_add, mul_div_mul_comm]

/-- For fixed $k \in \mathbb{N}$, the odd $q$-factorial satisfies
$[2k + 1]_q! / q^{k(2k + 1)} \to 1$ as $q \to \infty$. -/
theorem tendsto_qFactorial_div_pow (k : ℕ) :
    Tendsto (fun q : ℕ ↦ (qFactorial q (2 * k + 1) : ℝ) / (q : ℝ) ^ (k * (2 * k + 1)))
      atTop (𝓝 1) := by
  have hch : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heq : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
  simpa [hch] using tendsto_qFactorial_div_pow_choose (2 * k + 1)

private lemma tendsto_add_one_div_self :
    Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1) / (q : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun q : ℕ ↦ 1 + ((q : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hq0]

/-- For fixed $k \in \mathbb{N}$, the halved-flag order formula satisfies
$N_q / q^{2k^2} \to 1$ as $q \to \infty$. -/
theorem tendsto_halvedFlagOrderFormula_div_pow (k : ℕ) :
    Tendsto (fun q : ℕ ↦ (halvedFlagOrderFormula k q : ℝ) / (q : ℝ) ^ (2 * k ^ 2))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun q : ℕ ↦ (((q : ℝ) + 1) / (q : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa using tendsto_add_one_div_self.pow k
  have hquot := (tendsto_qFactorial_div_pow k).div hpow one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hmul : qFactorial (q : ℝ) (2 * k + 1) =
      (halvedFlagOrderFormula k q : ℝ) * ((q : ℝ) + 1) ^ k := by
    rw [← natCast_qFactorial]
    exact_mod_cast (halvedFlagOrderFormula_mul_pow k q).symm
  have hexp : k * (2 * k + 1) = 2 * k ^ 2 + k := by ring
  change (qFactorial (q : ℝ) (2 * k + 1) / (q : ℝ) ^ (k * (2 * k + 1))) /
      (((q : ℝ) + 1) / (q : ℝ)) ^ k =
    (halvedFlagOrderFormula k q : ℝ) / (q : ℝ) ^ (2 * k ^ 2)
  rw [hmul, hexp, pow_add, div_pow]
  field_simp [hq0, hq1]

/-- For fixed $k \ge 1$, the halved-flag degree upper bound satisfies
$K_q / q^{2k} \to 1$ as $q \to \infty$. -/
theorem tendsto_halvedFlagDegBound_div_pow (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ ↦ (halvedFlagDegBound k q : ℝ) / (q : ℝ) ^ (2 * k))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun q : ℕ ↦ (((q : ℝ) + 1) / (q : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa using tendsto_add_one_div_self.pow k
  have hinv_pow : Tendsto (fun q : ℕ ↦ (((q : ℝ) ^ k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : k ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlim : Tendsto
      (fun q : ℕ ↦ (((q : ℝ) + 1) / (q : ℝ)) ^ k *
        ((((q : ℝ) + 1) / (q : ℝ)) ^ k - (((q : ℝ) ^ k))⁻¹))
      atTop (𝓝 (1 * (1 - 0))) :=
    hpow.mul (hpow.sub hinv_pow)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hge1 : 1 ≤ (q + 1) ^ k := Nat.one_le_pow k (q + 1) (by omega)
  rw [halvedFlagDegBound_def, Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, mul_comm 2 k, pow_mul, sq, div_pow]
  field_simp [hq0]

/-- For fixed $k \ge 1$, the halved-flag order formula and degree bound satisfy
$N_q / K_q^k \to 1$ as $q \to \infty$. -/
theorem tendsto_halvedFlagOrderFormula_div_degBound_pow (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ ↦ (halvedFlagOrderFormula k q : ℝ) / (halvedFlagDegBound k q : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hnum := tendsto_halvedFlagOrderFormula_div_pow k
  have hden : Tendsto
      (fun q : ℕ ↦ ((halvedFlagDegBound k q : ℝ) / (q : ℝ) ^ (2 * k)) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_halvedFlagDegBound_div_pow k hk).pow k
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0 : (halvedFlagDegBound k q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (halvedFlagDegBound_pos hk hq).ne'
  have hexp : 2 * k ^ 2 = 2 * k * k := by ring
  change ((halvedFlagOrderFormula k q : ℝ) / (q : ℝ) ^ (2 * k ^ 2)) /
      ((halvedFlagDegBound k q : ℝ) / (q : ℝ) ^ (2 * k)) ^ k =
    (halvedFlagOrderFormula k q : ℝ) / (halvedFlagDegBound k q : ℝ) ^ k
  rw [hexp, pow_mul, div_pow]
  field_simp [hq0, hK0]

private lemma qInt_real_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ qInt x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qInt_succ]
    exact add_nonneg ih (pow_nonneg hx m)

private lemma qInt_real_mul_le_two_mul_pow {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    qInt x m * x ≤ 2 * x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx_nonneg : 0 ≤ x ^ m := pow_nonneg (by linarith) m
    calc qInt x (m + 1) * x
        = qInt x m * x + x ^ m * x := by rw [qInt_succ, add_mul]
      _ ≤ 2 * x ^ m + x ^ (m + 1) := by rw [pow_succ]; linarith
      _ ≤ x * x ^ m + x ^ (m + 1) := by nlinarith
      _ = 2 * x ^ (m + 1) := by rw [← pow_succ']; ring

private lemma qInt_div_pow_mul_add_one_le {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    qInt x m / (x ^ m * (x + 1)) ≤ 2 / x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hden1 : 0 < x ^ m * (x + 1) := mul_pos (pow_pos hx_pos m) (by linarith)
  have hden2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 := mul_le_mul_of_nonneg_right (qInt_real_mul_le_two_mul_pow hx m) hx_pos.le
  calc qInt x m * x ^ 2
      = qInt x m * x * x := by ring
    _ ≤ 2 * x ^ m * x := h1
    _ ≤ 2 * (x ^ m * (x + 1)) := by
        have hpow : 0 ≤ x ^ m := pow_nonneg hx_pos.le m
        nlinarith

private lemma qFactorial_odd_eq_pow_mul_prod (k : ℕ) {x : ℝ} (hx : 0 < x) :
    qFactorial x (2 * k + 1) =
      x ^ (k * (2 * k - 1)) * (x + 1) ^ (2 * k) *
        ∏ m ∈ Finset.range (2 * k), (1 + qInt x m / (x ^ m * (x + 1))) := by
  rw [qFactorial_def, Finset.prod_range_succ', qInt_one_right, mul_one]
  have hfac : ∀ m : ℕ,
      qInt x (m + 2) = x ^ m * (x + 1) * (1 + qInt x m / (x ^ m * (x + 1))) := fun m ↦ by
    have hden : x ^ m * (x + 1) ≠ 0 := mul_ne_zero (pow_ne_zero m hx.ne') (by linarith)
    have hstep : qInt x (m + 2) = x ^ m * (x + 1) + qInt x m := by rw [qInt_succ, qInt_succ]; ring
    rw [hstep]; field_simp [hden]
  have hprod : (∏ m ∈ Finset.range (2 * k), qInt x (m + 2)) =
      (∏ m ∈ Finset.range (2 * k), x ^ m) * (∏ _m ∈ Finset.range (2 * k), (x + 1)) *
        ∏ m ∈ Finset.range (2 * k), (1 + qInt x m / (x ^ m * (x + 1))) := by
    simp_rw [hfac, Finset.prod_mul_distrib]
  have hsum : ∑ m ∈ Finset.range (2 * k), m = k * (2 * k - 1) := by
    rw [Finset.sum_range_id]
    have heq : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
  rw [hprod, Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_const, Finset.card_range]

private lemma halvedFlagOrderFormula_rpow_eq {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) =
      (q : ℝ) ^ (2 * k - 1) * ((q : ℝ) + 1) *
        (∏ m ∈ Finset.range (2 * k),
          (1 + qInt (q : ℝ) m / ((q : ℝ) ^ m * ((q : ℝ) + 1)))) ^ (1 / (k : ℝ)) := by
  set x : ℝ := (q : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hx1_ne : (x + 1) ^ k ≠ 0 := pow_ne_zero k (by positivity)
  set P : ℝ := ∏ m ∈ Finset.range (2 * k), (1 + qInt x m / (x ^ m * (x + 1)))
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun m _ ↦
    add_nonneg zero_le_one (div_nonneg (qInt_real_nonneg hx.le m) (by positivity))
  have hN : (halvedFlagOrderFormula k q : ℝ) = (x ^ (2 * k - 1) * (x + 1)) ^ k * P := by
    have hmul : (halvedFlagOrderFormula k q : ℝ) * (x + 1) ^ k =
        qFactorial x (2 * k + 1) := by
      dsimp only [x]; rw [← natCast_qFactorial]
      exact_mod_cast halvedFlagOrderFormula_mul_pow k q
    have hfac := qFactorial_odd_eq_pow_mul_prod k hx
    have hexp : x ^ (k * (2 * k - 1)) * (x + 1) ^ (2 * k) =
        (x ^ (2 * k - 1) * (x + 1)) ^ k * (x + 1) ^ k := by
      rw [mul_comm k (2 * k - 1), pow_mul, mul_pow, mul_comm 2 k, pow_mul, sq]; ring
    rw [hfac, hexp] at hmul
    exact mul_right_cancel₀ hx1_ne (by linarith)
  have hbase_nonneg : 0 ≤ x ^ (2 * k - 1) * (x + 1) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hN, Real.mul_rpow (pow_nonneg hbase_nonneg k) hP_nonneg, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase_nonneg, one_div, mul_inv_cancel₀ hk_ne, Real.rpow_one]

private lemma one_sub_pow_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * t ≤ (1 - t) ^ m ∧
      (1 - t) ^ m ≤ 1 - (m : ℝ) * t + (m : ℝ) ^ 2 * t ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_⟩
    · calc 1 - ((m + 1 : ℕ) : ℝ) * t
          ≤ (1 - (m : ℝ) * t) * (1 - t) := by
            push_cast
            have hmt2 : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
            nlinarith
        _ ≤ (1 - t) ^ m * (1 - t) := mul_le_mul_of_nonneg_right ih.1 h1t
        _ = (1 - t) ^ (m + 1) := (pow_succ _ _).symm
    · calc (1 - t) ^ (m + 1)
          = (1 - t) ^ m * (1 - t) := pow_succ _ _
        _ ≤ (1 - (m : ℝ) * t + (m : ℝ) ^ 2 * t ^ 2) * (1 - t) :=
            mul_le_mul_of_nonneg_right ih.2 h1t
        _ = 1 - ((m + 1 : ℕ) : ℝ) * t + ((m : ℝ) ^ 2 + (m : ℝ)) * t ^ 2 -
              (m : ℝ) ^ 2 * t ^ 3 := by
            push_cast
            ring
        _ ≤ 1 - ((m + 1 : ℕ) : ℝ) * t + ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 := by
            push_cast
            have ht3 : 0 ≤ (m : ℝ) ^ 2 * t ^ 3 := by positivity
            have hm_le : (m : ℝ) ^ 2 + (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
              have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
              nlinarith
            have ht2 : ((m : ℝ) ^ 2 + (m : ℝ)) * t ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * t ^ 2 :=
              mul_le_mul_of_nonneg_right hm_le (sq_nonneg t)
            linarith

private lemma prod_range_bounds {f : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c) (n : ℕ)
    (h1 : ∀ j < n, 1 ≤ f j) (hc_ub : ∀ j < n, f j ≤ c) :
    1 ≤ ∏ j ∈ Finset.range n, f j ∧ ∏ j ∈ Finset.range n, f j ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj ↦ h1 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hc_ub j (Nat.lt_succ_of_lt hj))
    have hn1 : 1 ≤ f n := h1 n (Nat.lt_succ_self n)
    have hnc : f n ≤ c := hc_ub n (Nat.lt_succ_self n)
    rw [Finset.prod_range_succ, pow_succ]
    exact ⟨one_le_mul_of_one_le_of_one_le ih1 hn1,
      mul_le_mul ih2 hnc (by linarith) (pow_nonneg (by linarith) n)⟩

/-- For fixed $k \ge 2$, the $k$-th root of the halved-flag order formula divided by the degree
upper bound satisfies the quantitative second-order expansion
$N_q^{1/k} / K_q - (1 - (2k - 1)/q) = O(q^{-2})$ as $q \to \infty$. -/
theorem isBigO_halvedFlagOrderFormula_rpow_div_degBound (k : ℕ) (hk : 2 ≤ k) :
    (fun q : ℕ ↦ (halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) /
        (halvedFlagDegBound k q : ℝ) - (1 - (2 * (k : ℝ) - 1) / (q : ℝ)))
      =O[atTop] (fun q : ℕ ↦ ((q : ℝ) ^ 2)⁻¹) := by
  set m : ℕ := 2 * k - 1
  refine Asymptotics.IsBigO.of_bound (11 + (m : ℝ) ^ 2 + (m : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hk1 : 1 ≤ k := by omega
  set x : ℝ := (q : ℝ)
  have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hq
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set P : ℝ := ∏ j ∈ Finset.range (2 * k), (1 + qInt x j / (x ^ j * (x + 1)))
  obtain ⟨hP_ge1, hP_le_raw⟩ : 1 ≤ P ∧ P ≤ (1 + 2 / x ^ 2) ^ (2 * k) :=
    prod_range_bounds (le_add_of_nonneg_right (by positivity)) (2 * k)
      (fun j _ ↦ le_add_of_nonneg_right (div_nonneg (qInt_real_nonneg hx_pos.le j) (by positivity)))
      (fun j _ ↦ add_le_add_right (qInt_div_pow_mul_add_one_le hx2 j) 1)
  have hP_le : P ≤ ((1 + 2 / x ^ 2) ^ 2) ^ k := hP_le_raw.trans_eq (pow_mul _ 2 k)
  have hPrpow_ge1 : 1 ≤ P ^ (1 / (k : ℝ)) := Real.one_le_rpow hP_ge1 (by positivity)
  have hPrpow_le : P ^ (1 / (k : ℝ)) ≤ 1 + 5 / x ^ 2 := by
    calc P ^ (1 / (k : ℝ))
        ≤ (((1 + 2 / x ^ 2) ^ 2) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by linarith) hP_le (by positivity)
      _ = (1 + 2 / x ^ 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div,
            mul_inv_cancel₀ hk_ne, Real.rpow_one]
      _ = 1 + 4 / x ^ 2 + 4 / x ^ 4 := by ring
      _ ≤ 1 + 5 / x ^ 2 := by
          have hx4 : 4 / x ^ 4 ≤ 1 / x ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hx2_4 : 4 ≤ x ^ 2 := by nlinarith
            nlinarith
          have hsum : 4 / x ^ 2 + 1 / x ^ 2 = 5 / x ^ 2 := by ring
          linarith
  have hK_eq : (halvedFlagDegBound k q : ℝ) = (x + 1) ^ k * ((x + 1) ^ k - 1) := by
    have hge1 : 1 ≤ (q + 1) ^ k := Nat.one_le_pow k (q + 1) (by omega)
    dsimp only [x]
    rw [halvedFlagDegBound_def, Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
  have hpow_ge9 : 9 ≤ (x + 1) ^ k := by
    calc (9 : ℝ) = (2 + 1) ^ 2 := by norm_num
      _ ≤ (x + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ (x + 1) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hpow_sub_ge_sq : x ^ 2 ≤ (x + 1) ^ k - 1 := by
    have h1 : (x + 1) ^ 2 ≤ (x + 1) ^ k := pow_le_pow_right₀ (by linarith) hk
    nlinarith
  set R : ℝ := x ^ m * (x + 1) / (halvedFlagDegBound k q : ℝ)
  set R₀ : ℝ := (1 - 1 / (x + 1)) ^ m
  have hR₀_eq : R₀ = (x / (x + 1)) ^ m := by
    dsimp only [R₀]; congr 1; field_simp [hx1_pos.ne']; ring
  have hR_eq : R = R₀ * ((x + 1) ^ k / ((x + 1) ^ k - 1)) := by
    have hm1 : m + 1 = 2 * k := by omega
    have h2k : (x + 1) ^ (m + 1) = (x + 1) ^ k * (x + 1) ^ k := by
      rw [hm1, mul_comm 2 k, pow_mul, sq]
    dsimp only [R]; rw [hR₀_eq, div_pow, hK_eq]
    have hden_ne : (x + 1) ^ k - 1 ≠ 0 := by linarith
    field_simp [hx1_pos.ne', hden_ne]; rw [← pow_succ', h2k, sq]
  have hR₀_nonneg : 0 ≤ R₀ := by rw [hR₀_eq]; positivity
  have hR₀_le1 : R₀ ≤ 1 := by
    rw [hR₀_eq]; exact pow_le_one₀ (by positivity) ((div_le_one hx1_pos).mpr (by linarith))
  have hR_nonneg : 0 ≤ R := by
    rw [hR_eq]; exact mul_nonneg hR₀_nonneg (div_nonneg (by positivity) (by linarith))
  have hR_le2 : R ≤ 2 := by
    rw [hR_eq]
    have hfac_le2 : (x + 1) ^ k / ((x + 1) ^ k - 1) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [mul_le_mul hR₀_le1 hfac_le2 (div_nonneg (by positivity) (by linarith)) zero_le_one]
  have hdiff1_nonneg : 0 ≤ R * P ^ (1 / (k : ℝ)) - R := by
    linarith [mul_le_mul_of_nonneg_left hPrpow_ge1 hR_nonneg]
  have hdiff1_le : R * P ^ (1 / (k : ℝ)) - R ≤ 10 * (x ^ 2)⁻¹ := by
    calc R * P ^ (1 / (k : ℝ)) - R = R * (P ^ (1 / (k : ℝ)) - 1) := by ring
      _ ≤ 2 * (5 / x ^ 2) := mul_le_mul hR_le2 (by linarith) (by linarith) (by norm_num)
      _ = 10 * (x ^ 2)⁻¹ := by ring
  have hdiff2_eq : R - R₀ = R₀ / ((x + 1) ^ k - 1) := by
    rw [hR_eq]; have hden_ne : (x + 1) ^ k - 1 ≠ 0 := by linarith
    field_simp [hden_ne]; ring
  have hdiff2_nonneg : 0 ≤ R - R₀ := by rw [hdiff2_eq]; exact div_nonneg hR₀_nonneg (by linarith)
  have hdiff2_le : R - R₀ ≤ 1 * (x ^ 2)⁻¹ := by
    rw [hdiff2_eq, one_mul, ← one_div]
    exact div_le_div₀ zero_le_one hR₀_le1 (by positivity) hpow_sub_ge_sq
  have ht_bounds := one_sub_pow_bounds (t := 1 / (x + 1)) (by positivity)
    ((div_le_one hx1_pos).mpr (by linarith)) m
  have hdiff3_nonneg : 0 ≤ R₀ - (1 - (m : ℝ) / (x + 1)) := by
    have h1 : 1 - (m : ℝ) * (1 / (x + 1)) = 1 - (m : ℝ) / (x + 1) := by ring
    linarith [ht_bounds.1]
  have hdiff3_le : R₀ - (1 - (m : ℝ) / (x + 1)) ≤ (m : ℝ) ^ 2 * (x ^ 2)⁻¹ := by
    have ht_le_x : (1 / (x + 1)) ^ 2 ≤ (x ^ 2)⁻¹ := by
      rw [one_div_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx_pos.le (by linarith) 2)
    have h1 : 1 - (m : ℝ) * (1 / (x + 1)) = 1 - (m : ℝ) / (x + 1) := by ring
    have h2 : (m : ℝ) ^ 2 * (1 / (x + 1)) ^ 2 ≤ (m : ℝ) ^ 2 * (x ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left ht_le_x (sq_nonneg _)
    linarith [ht_bounds.2]
  have hdiff4_eq : (1 - (m : ℝ) / (x + 1)) - (1 - (m : ℝ) / x) = (m : ℝ) / (x * (x + 1)) := by
    field_simp [hx_pos.ne', hx1_pos.ne']; ring
  have hdiff4_nonneg : 0 ≤ (1 - (m : ℝ) / (x + 1)) - (1 - (m : ℝ) / x) := by
    rw [hdiff4_eq]; positivity
  have hdiff4_le : (1 - (m : ℝ) / (x + 1)) - (1 - (m : ℝ) / x) ≤ (m : ℝ) * (x ^ 2)⁻¹ := by
    rw [hdiff4_eq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by nlinarith)
  have hm_cast : (m : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hmain_eq :
      (halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) / (halvedFlagDegBound k q : ℝ) -
        (1 - (2 * (k : ℝ) - 1) / x) =
      (R * P ^ (1 / (k : ℝ)) - R) + (R - R₀) + (R₀ - (1 - (m : ℝ) / (x + 1))) +
        ((1 - (m : ℝ) / (x + 1)) - (1 - (m : ℝ) / x)) := by
    rw [halvedFlagOrderFormula_rpow_eq hk1 (by omega), ← hm_cast]; dsimp only [R]; ring
  have htot_nonneg : 0 ≤
      (halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) / (halvedFlagDegBound k q : ℝ) -
        (1 - (2 * (k : ℝ) - 1) / x) := by rw [hmain_eq]; linarith
  have htot_le :
      (halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) / (halvedFlagDegBound k q : ℝ) -
        (1 - (2 * (k : ℝ) - 1) / x) ≤
      (11 + (m : ℝ) ^ 2 + (m : ℝ)) * (x ^ 2)⁻¹ := by rw [hmain_eq]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htot_nonneg,
    abs_of_pos (inv_pos.mpr (by positivity))]
  exact htot_le

end QAnalogue

namespace Nat

/-! ### Largest Prime Below $x$ (`prevPrimeBelow`) and Prime Number Theorem Asymptotics -/

/-- The largest prime not exceeding a real threshold $x \ge 2$, and $0$ for $x < 2$. -/
noncomputable def prevPrimeBelow (x : ℝ) : ℕ :=
  if hx : 2 ≤ x then
    (Nat.primesLE ⌊x⌋₊).max'
      ⟨2, Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx), Nat.prime_two⟩⟩
  else 0

/-- Explicit unfolding of `Nat.prevPrimeBelow`. -/
lemma prevPrimeBelow_def (x : ℝ) :
    prevPrimeBelow x =
      if hx : 2 ≤ x then
        (Nat.primesLE ⌊x⌋₊).max'
          ⟨2, Nat.mem_primesLE.mpr
            ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx), Nat.prime_two⟩⟩
      else 0 :=
  rfl

lemma prevPrimeBelow_of_lt_two {x : ℝ} (hx : x < 2) : prevPrimeBelow x = 0 := by
  have hnot : ¬ (2 ≤ x) := not_le.mpr hx
  simp only [prevPrimeBelow_def, hnot, ↓reduceDIte]

@[simp, grind =]
lemma prevPrimeBelow_zero : prevPrimeBelow 0 = 0 :=
  prevPrimeBelow_of_lt_two (by norm_num)

private lemma mem_primesLE_prevPrimeBelow {x : ℝ} (hx : 2 ≤ x) :
    prevPrimeBelow x ∈ Nat.primesLE ⌊x⌋₊ := by
  simp only [prevPrimeBelow_def, hx, ↓reduceDIte]
  exact Finset.max'_mem _ _

/-- For every $x \ge 2$, `Nat.prevPrimeBelow x` is prime. -/
theorem prime_prevPrimeBelow {x : ℝ} (hx : 2 ≤ x) : (prevPrimeBelow x).Prime :=
  (Nat.mem_primesLE.mp (mem_primesLE_prevPrimeBelow hx)).2

/-- For every $x \ge 2$, `Nat.prevPrimeBelow x` is a prime power. -/
theorem isPrimePow_prevPrimeBelow {x : ℝ} (hx : 2 ≤ x) : IsPrimePow (prevPrimeBelow x) :=
  (prime_prevPrimeBelow hx).isPrimePow

/-- For every $x \ge 2$, `2 ≤ Nat.prevPrimeBelow x`. -/
theorem two_le_prevPrimeBelow {x : ℝ} (hx : 2 ≤ x) : 2 ≤ prevPrimeBelow x :=
  (prime_prevPrimeBelow hx).two_le

/-- For every $x \ge 2$, `(Nat.prevPrimeBelow x : ℝ) ≤ x`. -/
theorem cast_prevPrimeBelow_le {x : ℝ} (hx : 2 ≤ x) : (prevPrimeBelow x : ℝ) ≤ x := by
  have hle : prevPrimeBelow x ≤ ⌊x⌋₊ :=
    (Nat.mem_primesLE.mp (mem_primesLE_prevPrimeBelow hx)).1
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))

/-- Maximality of `Nat.prevPrimeBelow`: every prime $p \le x$ satisfies
$p \le \mathrm{prevPrimeBelow}(x)$. -/
theorem le_prevPrimeBelow_of_prime {x : ℝ} {p : ℕ} (hp : p.Prime) (hpx : (p : ℝ) ≤ x) :
    p ≤ prevPrimeBelow x := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hx : 2 ≤ x := hp2.trans hpx
  have hmem : p ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hp⟩
  simp only [prevPrimeBelow_def, hx, ↓reduceDIte]
  exact Finset.le_max' _ p hmem

@[simp, grind =]
lemma prevPrimeBelow_two : prevPrimeBelow 2 = 2 :=
  le_antisymm
    (by exact_mod_cast cast_prevPrimeBelow_le (le_refl (2 : ℝ)))
    (two_le_prevPrimeBelow (le_refl (2 : ℝ)))

private lemma tendsto_log_div_log_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hcx2 : 2 ≤ c * x := by
    have h1 : 2 / c ≤ x := (le_max_right _ _).trans hx
    rwa [div_le_iff₀ hc, mul_comm] at h1
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hx0]
  field_simp [hlogx, hlogcx]

/-- Consequence of the rational Prime Number Theorem: for every $\delta \in (0, 1)$, eventually
as $x \to \infty$, the half-open interval $((1 - \delta) x, x]$ contains at least one prime. -/
theorem exists_prime_Ioc_eventually {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  set c : ℝ := 1 - δ
  have hc0 : 0 < c := by linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hc_term :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
        atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_const_mul hc0)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have h1 : 2 / c ≤ x := (le_max_right _ _).trans hx
      rwa [div_le_iff₀ hc0, mul_comm] at h1
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hx0, hlogx, hlogcx]
  have hdiff :
      Tendsto
        (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ)) /
          (x / Real.log x))
        atTop (𝓝 δ) := by
    have hsub := hPNT.sub hc_term
    have h1c : 1 - c = δ := by dsimp only [c]; ring
    rw [h1c] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hev_pos := hdiff.eventually (lt_mem_nhds hδ0)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hev_pos] with x hx2 hpos
  have hquot_pos : 0 < x / Real.log x :=
    _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hsub_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ) :=
    (div_pos_iff_of_pos_right hquot_pos).mp hpos
  have hlt_cnt : Nat.primeCounting ⌊c * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
    exact_mod_cast sub_pos.mp hsub_pos
  have hle_fl : ⌊c * x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hcard_pos : 0 < ((Finset.Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hle_fl]
    omega
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hcard_pos
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hp_ioc : ⌊c * x⌋₊ < p ∧ p ≤ ⌊x⌋₊ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1
  refine ⟨p, hp_prime, ?_, ?_⟩
  · exact (Nat.floor_lt (by positivity : 0 ≤ c * x)).mp hp_ioc.1
  · exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hp_ioc.2

/-- Prime Number Theorem asymptotic for `Nat.prevPrimeBelow`:
$\mathrm{prevPrimeBelow}(x) / x \to 1$ as $x \to \infty$. -/
theorem tendsto_prevPrimeBelow_div_self :
    Tendsto (fun x : ℝ ↦ (prevPrimeBelow x : ℝ) / x) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set δ : ℝ := (1 - max a 0) / 2
    have hmax_lt1 : max a 0 < 1 := max_lt ha zero_lt_one
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith
    have hδ1 : δ < 1 := by
      have h0 : 0 ≤ max a 0 := le_max_right a 0
      dsimp only [δ]
      linarith
    filter_upwards [eventually_ge_atTop (2 : ℝ), exists_prime_Ioc_eventually hδ0 hδ1]
      with x hx2 ⟨p, hp, hplo, hphi⟩
    have hp_le_prev : (p : ℝ) ≤ (prevPrimeBelow x : ℝ) := by
      exact_mod_cast le_prevPrimeBelow_of_prime hp hphi
    have hx_pos : 0 < x := by linarith
    have hdiv_gt : 1 - δ < (prevPrimeBelow x : ℝ) / x := by
      rw [lt_div_iff₀ hx_pos]
      exact hplo.trans_le hp_le_prev
    have ha_le : a < 1 - δ := by
      have ha_max : a ≤ max a 0 := le_max_left a 0
      dsimp only [δ]
      linarith
    exact ha_le.trans hdiv_gt
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hx_pos : 0 < x := by linarith
    have hle1 : (prevPrimeBelow x : ℝ) / x ≤ 1 :=
      (div_le_one hx_pos).mpr (cast_prevPrimeBelow_le hx2)
    exact hle1.trans_lt hb

/-- `Nat.prevPrimeBelow x` tends to $+\infty$ as $x \to \infty$. -/
theorem tendsto_prevPrimeBelow_atTop :
    Tendsto prevPrimeBelow atTop atTop := by
  rw [tendsto_atTop]
  intro N
  filter_upwards [eventually_ge_atTop (2 * (N : ℝ)),
      exists_prime_Ioc_eventually (δ := 1 / 2) (by norm_num) (by norm_num)]
    with x hx ⟨p, hp, hplo, hphi⟩
  have hp_le_prev : p ≤ prevPrimeBelow x := le_prevPrimeBelow_of_prime hp hphi
  have hN_lt_p : (N : ℝ) < (p : ℝ) := by linarith
  have hN_le_p : N ≤ p := le_of_lt (by exact_mod_cast hN_lt_p)
  exact hN_le_p.trans hp_le_prev

/-! ### Prime Field-Size Parameter Selection (`degreePrimeParam`) -/

/-- Prime field-size parameter $q(k, d) = \mathrm{prevPrimeBelow}(d^{1/(2k)} - 1)$ used to
instantiate the halved-flag construction under maximum-degree budget $d$. -/
noncomputable def degreePrimeParam (k d : ℕ) : ℕ :=
  prevPrimeBelow ((d : ℝ) ^ (1 / (2 * (k : ℝ))) - 1)

/-- Explicit unfolding of `Nat.degreePrimeParam`. -/
lemma degreePrimeParam_def (k d : ℕ) :
    degreePrimeParam k d = prevPrimeBelow ((d : ℝ) ^ (1 / (2 * (k : ℝ))) - 1) :=
  rfl

@[simp, grind =]
lemma degreePrimeParam_zero_left (d : ℕ) : degreePrimeParam 0 d = 0 := by
  simp [degreePrimeParam_def]

@[simp, grind =]
lemma degreePrimeParam_zero_right (k : ℕ) : degreePrimeParam k 0 = 0 := by
  rw [degreePrimeParam_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hexp_ne : (1 / (2 * (k : ℝ)) : ℝ) ≠ 0 := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      positivity
    rw [Nat.cast_zero, Real.zero_rpow hexp_ne, zero_sub]
    exact prevPrimeBelow_of_lt_two (by norm_num)

private lemma two_le_rpow_sub_one_of_three_pow_le {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    2 ≤ (d : ℝ) ^ (1 / (2 * (k : ℝ))) - 1 := by
  have hk_pos : 0 < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hd_real : ((3 : ℝ) ^ (2 * k)) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrpow := Real.rpow_le_rpow (by positivity) hd_real (one_div_nonneg.mpr hk_pos.le)
  have h3 : ((3 : ℝ) ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_mul,
      Nat.cast_ofNat, one_div, mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
  linarith

/-- For $k \ge 1$ and $d \ge 3^{2k}$, `Nat.degreePrimeParam k d` is prime. -/
theorem prime_degreePrimeParam {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    (degreePrimeParam k d).Prime :=
  prime_prevPrimeBelow (two_le_rpow_sub_one_of_three_pow_le hk hd)

/-- For $k \ge 1$ and $d \ge 3^{2k}$, `Nat.degreePrimeParam k d` is a prime power. -/
theorem isPrimePow_degreePrimeParam {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    IsPrimePow (degreePrimeParam k d) :=
  isPrimePow_prevPrimeBelow (two_le_rpow_sub_one_of_three_pow_le hk hd)

/-- For $k \ge 1$ and $d \ge 3^{2k}$, `2 ≤ Nat.degreePrimeParam k d`. -/
theorem two_le_degreePrimeParam {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    2 ≤ degreePrimeParam k d :=
  two_le_prevPrimeBelow (two_le_rpow_sub_one_of_three_pow_le hk hd)

private lemma rpow_one_div_two_mul_pow {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ((d : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) = (d : ℝ) := by
  have hk_pos : 0 < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d), Nat.cast_mul, Nat.cast_ofNat,
    one_div, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]

/-- For $k \ge 1$ and $d \ge 3^{2k}$, $(\mathrm{degreePrimeParam}(k, d) + 1)^{2k} \le d$. -/
theorem degreePrimeParam_add_one_pow_le {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    (degreePrimeParam k d + 1) ^ (2 * k) ≤ d := by
  have hle : (degreePrimeParam k d : ℝ) + 1 ≤ (d : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    have hcast := cast_prevPrimeBelow_le (two_le_rpow_sub_one_of_three_pow_le hk hd)
    rw [← degreePrimeParam_def] at hcast
    linarith
  have hpow : ((degreePrimeParam k d + 1 : ℕ) : ℝ) ^ (2 * k) ≤
      ((d : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) hle (2 * k)
  rw [rpow_one_div_two_mul_pow hk d, ← Nat.cast_pow] at hpow
  exact Nat.cast_le.mp hpow

/-- For $k \ge 1$ and $d \ge 3^{2k}$, the halved-flag degree upper bound at
`Nat.degreePrimeParam k d` satisfies $K_q + 1 \le d$. -/
theorem halvedFlagDegBound_degreePrimeParam_add_one_le {k d : ℕ} (hk : 1 ≤ k)
    (hd : 3 ^ (2 * k) ≤ d) :
    QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) + 1 ≤ d :=
  (QAnalogue.halvedFlagDegBound_add_one_lt_pow hk (two_le_degreePrimeParam hk hd)).le.trans
    (degreePrimeParam_add_one_pow_le hk hd)

/-- For $k \ge 1$ and $d \ge 3^{2k}$, the halved-flag degree upper bound at
`Nat.degreePrimeParam k d` satisfies $K_q < d$. -/
theorem halvedFlagDegBound_degreePrimeParam_lt {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ^ (2 * k) ≤ d) :
    QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) < d := by
  have h := halvedFlagDegBound_degreePrimeParam_add_one_le hk hd
  omega

private lemma tendsto_rpow_one_div_two_mul_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 / (2 * (k : ℝ)))) atTop atTop := by
  have hpos : 0 < 1 / (2 * (k : ℝ)) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_sub_one_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 / (2 * (k : ℝ))) - 1) atTop atTop := by
  simpa only [sub_eq_add_neg] using
    (tendsto_rpow_one_div_two_mul_atTop hk).atTop_add tendsto_const_nhds

/-- For fixed $k \ge 1$, `Nat.degreePrimeParam k d → ∞` as $d \to \infty$. -/
theorem tendsto_degreePrimeParam_atTop (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (degreePrimeParam k) atTop atTop :=
  tendsto_prevPrimeBelow_atTop.comp (tendsto_rpow_sub_one_atTop hk)

/-- For fixed $k \ge 1$, the selected prime parameter satisfies
$\mathrm{degreePrimeParam}(k, d) / d^{1/(2k)} \to 1$ as $d \to \infty$. -/
theorem tendsto_degreePrimeParam_div_rpow (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (degreePrimeParam k d : ℝ) / (d : ℝ) ^ (1 / (2 * (k : ℝ))))
      atTop (𝓝 1) := by
  set y : ℕ → ℝ := fun d ↦ (d : ℝ) ^ (1 / (2 * (k : ℝ)))
  have hy : Tendsto y atTop atTop := tendsto_rpow_one_div_two_mul_atTop hk
  have hg : Tendsto (fun d : ℕ ↦ y d - 1) atTop atTop := tendsto_rpow_sub_one_atTop hk
  have h1 : Tendsto (fun d : ℕ ↦ (prevPrimeBelow (y d - 1) : ℝ) / (y d - 1)) atTop (𝓝 1) :=
    tendsto_prevPrimeBelow_div_self.comp hg
  have h2 : Tendsto (fun d : ℕ ↦ 1 - (y d)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hy)
  rw [sub_zero] at h2
  have hprod := h1.mul h2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
  have hx2 : 2 ≤ y d - 1 := two_le_rpow_sub_one_of_three_pow_le hk hd
  have hy_pos : 0 < y d := by linarith
  have hg_ne : y d - 1 ≠ 0 := by linarith
  rw [degreePrimeParam_def]
  change (prevPrimeBelow (y d - 1) : ℝ) / (y d - 1) * (1 - (y d)⁻¹) =
    (prevPrimeBelow (y d - 1) : ℝ) / y d
  field_simp [hy_pos.ne', hg_ne]

/-- For fixed $k \ge 1$, the halved-flag degree upper bound at `Nat.degreePrimeParam k d`
satisfies $K_{q(k, d)} / d \to 1$ as $d \to \infty$. -/
theorem tendsto_halvedFlagDegBound_degreePrimeParam_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) / (d : ℝ))
      atTop (𝓝 1) := by
  have hK := (QAnalogue.tendsto_halvedFlagDegBound_div_pow k hk).comp
    (tendsto_degreePrimeParam_atTop k hk)
  have hq : Tendsto
      (fun d : ℕ ↦ ((degreePrimeParam k d : ℝ) / (d : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k))
      atTop (𝓝 1) := by
    simpa using (tendsto_degreePrimeParam_div_rpow k hk).pow (2 * k)
  have hprod := hK.mul hq
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
  have hq2 : 2 ≤ degreePrimeParam k d := two_le_degreePrimeParam hk hd
  have hq0 : (degreePrimeParam k d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pow_pos (by decide)) hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  change (QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) /
      (degreePrimeParam k d : ℝ) ^ (2 * k) *
      ((degreePrimeParam k d : ℝ) / (d : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) =
    (QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) / (d : ℝ)
  rw [div_pow, rpow_one_div_two_mul_pow hk d]
  field_simp [hq0, hd0]

/-- For fixed $k \ge 1$, the halved-flag order formula at `Nat.degreePrimeParam k d` satisfies
$N_{q(k, d)} / d^k \to 1$ as $d \to \infty$. -/
theorem tendsto_halvedFlagOrderFormula_degreePrimeParam_div_pow (k : ℕ) (hk : 1 ≤ k) :
    Tendsto
      (fun d : ℕ ↦
        (QAnalogue.halvedFlagOrderFormula k (degreePrimeParam k d) : ℝ) / (d : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hN := (QAnalogue.tendsto_halvedFlagOrderFormula_div_degBound_pow k hk).comp
    (tendsto_degreePrimeParam_atTop k hk)
  have hK : Tendsto
      (fun d : ℕ ↦
        ((QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) / (d : ℝ)) ^ k)
      atTop (𝓝 1) := by
    simpa using (tendsto_halvedFlagDegBound_degreePrimeParam_div k hk).pow k
  have hprod := hN.mul hK
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
  have hq2 : 2 ≤ degreePrimeParam k d := two_le_degreePrimeParam hk hd
  have hK0 : (QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (QAnalogue.halvedFlagDegBound_pos hk hq2).ne'
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pow_pos (by decide)) hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  change (QAnalogue.halvedFlagOrderFormula k (degreePrimeParam k d) : ℝ) /
      (QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) ^ k *
      ((QAnalogue.halvedFlagDegBound k (degreePrimeParam k d) : ℝ) / (d : ℝ)) ^ k =
    (QAnalogue.halvedFlagOrderFormula k (degreePrimeParam k d) : ℝ) / (d : ℝ) ^ k
  rw [div_pow]
  field_simp [hK0, hd0]

end Nat

end Papers.arxiv_2608_03965

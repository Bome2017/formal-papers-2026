module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2608_07910.PoissonFoster
public import Papers.arxiv_2608_07910.TransitionMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Exponent Imbalance, Stationary Drift Exactness, and Averaging Bound

This module formalizes the prime-exponent vector $\nu$, the imbalance map
$H : \mathbb{Z}^4 \to \mathbb{Z}^3$, the common return slope base $q = 2^{31} 3^{26} 5^{11} 7$,
the path-length vs. slope-exponent inequalities $L \le 69 m \le 2 L$, exact rational verification
of $\pi_\alpha P_\alpha = \pi_\alpha$ and $\sum_i \pi_\alpha(i) \xi_\alpha(i) = d_\alpha$, and
the specialization of the uniform $N$-step Poisson averaging bound (`\label{eq:averaging}`).

## Main declarations

* `Papers.«arxiv-2608.07910».qSlope`, `Papers.«arxiv-2608.07910».expVec`,
  `Papers.«arxiv-2608.07910».imbalanceLinear`, `Papers.«arxiv-2608.07910».stepImbalance`,
  `Papers.«arxiv-2608.07910».stepImbalanceInt`, `Papers.«arxiv-2608.07910».stepImbalanceVec`:
  slope base $q = 2^{31} 3^{26} 5^{11} 7$, prime-exponent vector $\nu$, linear imbalance $H$, and
  one-step imbalance increments $\xi_\alpha(i)$ in $\mathbb{Z}^3$ and $\mathbb{R}^3$.
* `Papers.«arxiv-2608.07910».imbalanceLinear_eq_zero_iff`,
  `Papers.«arxiv-2608.07910».sum_imbalanceLinear_expVec_eq_zero_iff`,
  `Papers.«arxiv-2608.07910».exists_pathMultipliers_prod_eq_qSlope_pow`,
  `Papers.«arxiv-2608.07910».length_le_sixty_nine_mul_and_le_two_mul_length`: characterization of
  $\ker H$ via powers $q^m$ and the prime-factor multiplicity bounds $L \le 69 m \le 2 L$.
* `Papers.«arxiv-2608.07910».stationaryRat_vecMul_transMatrixRat`,
  `Papers.«arxiv-2608.07910».stationary_isUnichain_transMatrix_eq_stationaryRat`,
  `Papers.«arxiv-2608.07910».sum_stationaryRat_mul_stepImbalance`: exact verification of
  $\pi_\alpha P_\alpha = \pi_\alpha$ in $\mathbb{Q}$ and $\mathbb{R}$ and stationary mean drift
  $\sum_i \pi_\alpha(i) \xi_\alpha(i) = d_\alpha$.
* `Papers.«arxiv-2608.07910».exists_transMatrix_averaging_bound`,
  `Papers.«arxiv-2608.07910».uniformAveragingBound`,
  `Papers.«arxiv-2608.07910».stepImbalanceNormBound`: specialization of `\label{eq:averaging}`
  and the one-step norm bound $M_0$ to `(transMatrix, stepImbalanceVec, driftVec)`.

## Source correspondence

* Section 2 (A Finite Interval Coding): prime-exponent vector $\nu$, imbalance map $H$, $q = 2^{31}
  3^{26} 5^{11} 7$, $\pi_\alpha P_\alpha = \pi_\alpha$, and stationary mean increments $d_\alpha$.
* Section 3 (Recurrence): uniform $N$-step averaging bound `\label{eq:averaging}` for
  `transMatrix`, `stepImbalanceVec`, and `driftVec`, plus the maximum one-step norm $M_0$.
* Section 4 (Return Paths and Renewal): prime-factor multiplicity bounds $L \le 69 m \le 2 L$ and
  return-path slope characterization $Q_\gamma = q^m$ ($m \ge 1$).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Function ProbabilityTheory

namespace Papers.arxiv_2608_07910

/-! ### 1. Prime-exponent vectors $\nu$, imbalance $H$, and $q = 2^{31} 3^{26} 5^{11} 7$ -/

/-- The common return slope base $q = 2^{31} 3^{26} 5^{11} 7$. -/
def qSlope : ℕ :=
  2 ^ 31 * 3 ^ 26 * 5 ^ 11 * 7

/-- Definitional equality for `qSlope`. -/
theorem qSlope_def : qSlope = 2 ^ 31 * 3 ^ 26 * 5 ^ 11 * 7 :=
  rfl

/-- `qSlope` is strictly greater than $1$. -/
theorem one_lt_qSlope : 1 < qSlope := by
  rw [qSlope_def]
  norm_num

/-- `qSlope` is strictly positive. -/
theorem qSlope_pos : 0 < qSlope :=
  zero_lt_one.trans one_lt_qSlope

/-- `qSlope` is nonzero. -/
theorem qSlope_ne_zero : qSlope ≠ 0 :=
  qSlope_pos.ne'

/-- Powers of `qSlope` determine their exponent uniquely: $q^{m_1} = q^{m_2} \iff m_1 = m_2$. -/
@[simp, grind =]
theorem qSlope_pow_inj {m₁ m₂ : ℕ} : qSlope ^ m₁ = qSlope ^ m₂ ↔ m₁ = m₂ :=
  Nat.pow_right_injective one_lt_qSlope |>.eq_iff

/-- Prime-exponent vector $\nu(a) = (\nu_2(a), \nu_3(a), \nu_5(a), \nu_7(a)) \in \mathbb{Z}^4$. -/
noncomputable def expVec (a : ℕ) : Fin 4 → ℤ :=
  ![(a.factorization 2 : ℤ), (a.factorization 3 : ℤ),
    (a.factorization 5 : ℤ), (a.factorization 7 : ℤ)]

/-- Definitional equality for `expVec`. -/
theorem expVec_def (a : ℕ) :
    expVec a =
      ![(a.factorization 2 : ℤ), (a.factorization 3 : ℤ),
        (a.factorization 5 : ℤ), (a.factorization 7 : ℤ)] :=
  rfl

/-- Evaluation of `expVec a` at index `0` ($\nu_2$). -/
@[simp, grind =]
theorem expVec_zero_apply (a : ℕ) : expVec a 0 = (a.factorization 2 : ℤ) :=
  rfl

/-- Evaluation of `expVec a` at index `1` ($\nu_3$). -/
@[simp, grind =]
theorem expVec_one_apply (a : ℕ) : expVec a 1 = (a.factorization 3 : ℤ) :=
  rfl

/-- Evaluation of `expVec a` at index `2` ($\nu_5$). -/
@[simp, grind =]
theorem expVec_two_apply (a : ℕ) : expVec a 2 = (a.factorization 5 : ℤ) :=
  rfl

/-- Evaluation of `expVec a` at index `3` ($\nu_7$). -/
@[simp, grind =]
theorem expVec_three_apply (a : ℕ) : expVec a 3 = (a.factorization 7 : ℤ) :=
  rfl

/-- Every coordinate of `expVec a` is nonnegative. -/
theorem expVec_nonneg (a : ℕ) (k : Fin 4) : 0 ≤ expVec a k := by
  fin_cases k <;> simp

/-- `expVec 1 = 0`. -/
@[simp, grind =]
theorem expVec_one : expVec 1 = 0 := by
  ext k
  fin_cases k <;> simp

/-- Multiplicativity `expVec (a * b) = expVec a + expVec b` for nonzero natural numbers. -/
theorem expVec_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expVec (a * b) = expVec a + expVec b := by
  ext k
  fin_cases k <;> simp [Nat.factorization_mul ha hb]

/-- Power law `expVec (a ^ m) = (m : ℤ) • expVec a`. -/
theorem expVec_pow (a m : ℕ) : expVec (a ^ m) = (m : ℤ) • expVec a := by
  ext k
  fin_cases k <;> simp [Nat.factorization_pow]

/-- `expVec` converts the product of a list of nonzero natural numbers into the sum of `expVec`s.
-/
theorem expVec_listProd {as : List ℕ} (has : ∀ a ∈ as, a ≠ 0) :
    expVec as.prod = (as.map expVec).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha : a ≠ 0 := has a List.mem_cons_self
    have has' : ∀ b ∈ as, b ≠ 0 := fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    have hprod : as.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ has' 0 h0 rfl
    rw [List.prod_cons, expVec_mul ha hprod, List.map_cons, List.sum_cons, ih has']

private theorem prime_five : Nat.Prime 5 := by decide

private theorem prime_seven : Nat.Prime 7 := by decide

/-- Prime-exponent vector of $2$: `![1, 0, 0, 0]`. -/
@[simp, grind =]
theorem expVec_two : expVec 2 = ![1, 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [Nat.prime_two.factorization]

/-- Prime-exponent vector of $3$: `![0, 1, 0, 0]`. -/
@[simp, grind =]
theorem expVec_three : expVec 3 = ![0, 1, 0, 0] := by
  ext k
  fin_cases k <;> simp [Nat.prime_three.factorization]

/-- Prime-exponent vector of $5$: `![0, 0, 1, 0]`. -/
@[simp, grind =]
theorem expVec_five : expVec 5 = ![0, 0, 1, 0] := by
  ext k
  fin_cases k <;> simp [prime_five.factorization]

private theorem expVec_seven : expVec 7 = ![0, 0, 0, 1] := by
  ext k
  fin_cases k <;> simp [prime_seven.factorization]

/-- Prime-exponent vector of $9 = 3^2$: `![0, 2, 0, 0]`. -/
@[simp, grind =]
theorem expVec_nine : expVec 9 = ![0, 2, 0, 0] := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, expVec_pow, expVec_three]
  ext k
  fin_cases k <;> norm_num

/-- Prime-exponent vector of $14 = 2 \cdot 7$: `![1, 0, 0, 1]`. -/
@[simp, grind =]
theorem expVec_fourteen : expVec 14 = ![1, 0, 0, 1] := by
  have h14 : (14 : ℕ) = 2 * 7 := by norm_num
  rw [h14, expVec_mul (by decide) (by decide), expVec_two, expVec_seven]
  ext k
  fin_cases k <;> norm_num

/-- Prime-exponent vector of $q = 2^{31} 3^{26} 5^{11} 7$: `![31, 26, 11, 1]`. -/
@[simp, grind =]
theorem expVec_qSlope : expVec qSlope = ![31, 26, 11, 1] := by
  rw [qSlope_def, expVec_mul (by positivity) (by decide),
    expVec_mul (by positivity) (by positivity),
    expVec_mul (by positivity) (by positivity), expVec_pow, expVec_pow, expVec_pow,
    expVec_two, expVec_three, expVec_five, expVec_seven]
  ext k
  fin_cases k <;> norm_num

/-- Prime-exponent vector of $q^m$: `(m : ℤ) • ![31, 26, 11, 1]`. -/
@[simp, grind =]
theorem expVec_qSlope_pow (m : ℕ) : expVec (qSlope ^ m) = (m : ℤ) • ![31, 26, 11, 1] := by
  rw [expVec_pow, expVec_qSlope]

/-- The prime-exponent imbalance map $H : \mathbb{Z}^4 \to \mathbb{Z}^3$ given by
$H(\nu_2, \nu_3, \nu_5, \nu_7) = (\nu_2 - 31 \nu_7, \nu_3 - 26 \nu_7, \nu_5 - 11 \nu_7)$. -/
def imbalanceLinear (ν : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![ν 0 - 31 * ν 3, ν 1 - 26 * ν 3, ν 2 - 11 * ν 3]

/-- Definitional equality for `imbalanceLinear`. -/
theorem imbalanceLinear_def (ν : Fin 4 → ℤ) :
    imbalanceLinear ν = ![ν 0 - 31 * ν 3, ν 1 - 26 * ν 3, ν 2 - 11 * ν 3] :=
  rfl

/-- Evaluation of `imbalanceLinear ν` at index `0`. -/
@[simp, grind =]
theorem imbalanceLinear_zero_apply (ν : Fin 4 → ℤ) : imbalanceLinear ν 0 = ν 0 - 31 * ν 3 :=
  rfl

/-- Evaluation of `imbalanceLinear ν` at index `1`. -/
@[simp, grind =]
theorem imbalanceLinear_one_apply (ν : Fin 4 → ℤ) : imbalanceLinear ν 1 = ν 1 - 26 * ν 3 :=
  rfl

/-- Evaluation of `imbalanceLinear ν` at index `2`. -/
@[simp, grind =]
theorem imbalanceLinear_two_apply (ν : Fin 4 → ℤ) : imbalanceLinear ν 2 = ν 2 - 11 * ν 3 :=
  rfl

/-- One-step imbalance increment $\xi_\alpha(i) = H(\nu(a_i^{(\alpha)})) \in \mathbb{Z}^3$ on
leaving state $K_{i + 1}$ under assignment $\alpha$. -/
noncomputable def stepImbalance (α : Fin 4) (i : Fin 19) : Fin 3 → ℤ :=
  imbalanceLinear (expVec (multiplier α i))

/-- Definitional equality for `stepImbalance`. -/
theorem stepImbalance_def (α : Fin 4) (i : Fin 19) :
    stepImbalance α i = imbalanceLinear (expVec (multiplier α i)) :=
  rfl

/-- `imbalanceLinear` maps `0` to `0`. -/
@[simp, grind =]
theorem imbalanceLinear_zero : imbalanceLinear 0 = 0 := by
  ext k
  fin_cases k <;> simp

/-- Additivity of `imbalanceLinear`. -/
@[simp, grind =]
theorem imbalanceLinear_add (ν₁ ν₂ : Fin 4 → ℤ) :
    imbalanceLinear (ν₁ + ν₂) = imbalanceLinear ν₁ + imbalanceLinear ν₂ := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Negation preservation of `imbalanceLinear`. -/
@[simp, grind =]
theorem imbalanceLinear_neg (ν : Fin 4 → ℤ) : imbalanceLinear (-ν) = -imbalanceLinear ν := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Subtraction preservation of `imbalanceLinear`. -/
@[simp, grind =]
theorem imbalanceLinear_sub (ν₁ ν₂ : Fin 4 → ℤ) :
    imbalanceLinear (ν₁ - ν₂) = imbalanceLinear ν₁ - imbalanceLinear ν₂ := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Scalar-multiplication preservation of `imbalanceLinear`. -/
theorem imbalanceLinear_smul (c : ℤ) (ν : Fin 4 → ℤ) :
    imbalanceLinear (c • ν) = c • imbalanceLinear ν := by
  ext k
  fin_cases k <;> simp <;> ring

/-- `imbalanceLinear` commutes with `List.sum`. -/
theorem imbalanceLinear_listSum (νs : List (Fin 4 → ℤ)) :
    imbalanceLinear νs.sum = (νs.map imbalanceLinear).sum := by
  induction νs with
  | nil => simp
  | cons ν νs ih => rw [List.sum_cons, imbalanceLinear_add, List.map_cons, List.sum_cons, ih]

/-- `imbalanceLinear` commutes with `Finset.sum`. -/
theorem imbalanceLinear_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℤ) :
    imbalanceLinear (∑ i ∈ s, f i) = ∑ i ∈ s, imbalanceLinear (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => rw [Finset.sum_insert hxs, imbalanceLinear_add, Finset.sum_insert hxs, ih]

/-- Exact step imbalance value at multiplier $2$: `![1, 0, 0]`. -/
theorem imbalanceLinear_expVec_two : imbalanceLinear (expVec 2) = ![1, 0, 0] := by
  ext k
  fin_cases k <;> simp

/-- Exact step imbalance value at multiplier $3$: `![0, 1, 0]`. -/
theorem imbalanceLinear_expVec_three : imbalanceLinear (expVec 3) = ![0, 1, 0] := by
  ext k
  fin_cases k <;> simp

/-- Exact step imbalance value at multiplier $5$: `![0, 0, 1]`. -/
theorem imbalanceLinear_expVec_five : imbalanceLinear (expVec 5) = ![0, 0, 1] := by
  ext k
  fin_cases k <;> simp

/-- Exact step imbalance value at multiplier $9$: `![0, 2, 0]`. -/
theorem imbalanceLinear_expVec_nine : imbalanceLinear (expVec 9) = ![0, 2, 0] := by
  ext k
  fin_cases k <;> simp

/-- Exact step imbalance value at multiplier $14$: `![-30, -26, -11]`. -/
theorem imbalanceLinear_expVec_fourteen : imbalanceLinear (expVec 14) = ![-30, -26, -11] := by
  ext k
  fin_cases k <;> simp

/-- Kernel characterization of `imbalanceLinear` over $\mathbb{Z}^4$: $H(\nu) = 0$ if and only if
$\nu = \nu_7 \cdot (31, 26, 11, 1)$. -/
theorem imbalanceLinear_eq_zero_iff_int (ν : Fin 4 → ℤ) :
    imbalanceLinear ν = 0 ↔ ν = ν 3 • ![31, 26, 11, 1] := by
  constructor
  · intro h
    have h0 : ν 0 - 31 * ν 3 = 0 := congrFun h 0
    have h1 : ν 1 - 26 * ν 3 = 0 := congrFun h 1
    have h2 : ν 2 - 11 * ν 3 = 0 := congrFun h 2
    ext k
    fin_cases k <;> simp <;> omega
  · rintro h
    rw [h, imbalanceLinear_smul]
    ext k
    fin_cases k <;> simp

/-- Kernel characterization of `imbalanceLinear` for nonnegative $7$-adic exponent $\nu_7 \ge 0$:
$H(\nu) = 0$ if and only if $\nu = m (31, 26, 11, 1)$ for some $m \in \mathbb{N}$. -/
theorem imbalanceLinear_eq_zero_iff {ν : Fin 4 → ℤ} (hν : 0 ≤ ν 3) :
    imbalanceLinear ν = 0 ↔ ∃ m : ℕ, ν = (m : ℤ) • ![31, 26, 11, 1] := by
  rw [imbalanceLinear_eq_zero_iff_int]
  constructor
  · intro h
    refine ⟨(ν 3).toNat, ?_⟩
    rwa [Int.toNat_of_nonneg hν]
  · rintro ⟨m, hm⟩
    have hm3 : ν 3 = (m : ℤ) := by simpa using congrFun hm 3
    rwa [hm3]

private theorem factorization_eq_zero_of_isAllowedMultiplier {a p : ℕ} (ha : isAllowedMultiplier a)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) : a.factorization p = 0 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · simp [Nat.prime_two.factorization, hp2.symm]
  · simp [Nat.prime_three.factorization, hp3.symm]
  · simp [prime_five.factorization, hp5.symm]
  · rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.factorization_pow]
    simp [Nat.prime_three.factorization, hp3.symm]
  · rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.prime_two.factorization, prime_seven.factorization, hp2.symm, hp7.symm]

/-- Any product of allowed multipliers has vanishing prime factorization outside $\{2, 3, 5, 7\}$.
-/
theorem factorization_listProd_eq_zero_of_notMem {as : List ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) {p : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hp7 : p ≠ 7) : as.prod.factorization p = 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha : isAllowedMultiplier a := has a List.mem_cons_self
    have has' : ∀ b ∈ as, isAllowedMultiplier b :=
      fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    have hprod : as.prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ ne_zero_of_isAllowedMultiplier (has' 0 h0) rfl
    rw [List.prod_cons, Nat.factorization_mul (ne_zero_of_isAllowedMultiplier ha) hprod,
      Finsupp.add_apply, factorization_eq_zero_of_isAllowedMultiplier ha hp2 hp3 hp5 hp7,
      ih has', add_zero]

private theorem factorization_qSlope_pow_eq_zero_of_notMem (m : ℕ) {p : ℕ} (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) : (qSlope ^ m).factorization p = 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, qSlope_def,
    Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
  simp [Nat.prime_two.factorization, Nat.prime_three.factorization, prime_five.factorization,
    prime_seven.factorization, hp2.symm, hp3.symm, hp5.symm, hp7.symm]

/-- A product of allowed multipliers equals $q^m$ if and only if its prime-exponent vector equals
$m (31, 26, 11, 1)$. -/
theorem listProd_eq_qSlope_pow_iff_expVec {as : List ℕ} (has : ∀ a ∈ as, isAllowedMultiplier a)
    (m : ℕ) : as.prod = qSlope ^ m ↔ expVec as.prod = (m : ℤ) • ![31, 26, 11, 1] := by
  constructor
  · rintro h
    rw [h, expVec_qSlope_pow]
  · intro hexp
    rw [← expVec_qSlope_pow m] at hexp
    have hprod_ne : as.prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ ne_zero_of_isAllowedMultiplier (has 0 h0) rfl
    refine Nat.eq_of_factorization_eq hprod_ne (pow_ne_zero m qSlope_ne_zero) fun p ↦ ?_
    by_cases hp2 : p = 2
    · subst hp2
      exact Int.ofNat.inj (congrFun hexp 0)
    by_cases hp3 : p = 3
    · subst hp3
      exact Int.ofNat.inj (congrFun hexp 1)
    by_cases hp5 : p = 5
    · subst hp5
      exact Int.ofNat.inj (congrFun hexp 2)
    by_cases hp7 : p = 7
    · subst hp7
      exact Int.ofNat.inj (congrFun hexp 3)
    rw [factorization_listProd_eq_zero_of_notMem has hp2 hp3 hp5 hp7,
      factorization_qSlope_pow_eq_zero_of_notMem m hp2 hp3 hp5 hp7]

/-- For a list `as` of allowed multipliers, the total imbalance vanishes if and only if the
accumulated slope `as.prod` equals $q^m$ for some $m \in \mathbb{N}$. -/
theorem sum_imbalanceLinear_expVec_eq_zero_iff {as : List ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) :
    (as.map (fun a ↦ imbalanceLinear (expVec a))).sum = 0 ↔ ∃ m : ℕ, as.prod = qSlope ^ m := by
  have hnz : ∀ a ∈ as, a ≠ 0 := fun a ha ↦ ne_zero_of_isAllowedMultiplier (has a ha)
  have hmap :
      as.map (fun a ↦ imbalanceLinear (expVec a)) = (as.map expVec).map imbalanceLinear := by
    rw [List.map_map]
    rfl
  rw [hmap, ← imbalanceLinear_listSum, ← expVec_listProd hnz,
    imbalanceLinear_eq_zero_iff (expVec_nonneg as.prod 3)]
  exact exists_congr fun m ↦ (listProd_eq_qSlope_pow_iff_expVec has m).symm

/-- Net imbalance along a path equals the sum of step imbalances $\sum_t \xi_{\alpha_t}(I_t)$. -/
theorem imbalanceLinear_expVec_pathMultipliers_prod {r : ℕ} (states : Fin (r + 1) → Fin 19)
    (alphas : Fin r → Fin 4) :
    imbalanceLinear (expVec (pathMultipliers states alphas).prod) =
      ∑ t : Fin r, stepImbalance (alphas t) (states t.castSucc) := by
  have hnz : ∀ a ∈ pathMultipliers states alphas, a ≠ 0 := fun a ha ↦
    ne_zero_of_isAllowedMultiplier (forall_isAllowedMultiplier_pathMultipliers states alphas a ha)
  rw [expVec_listProd hnz, imbalanceLinear_listSum, pathMultipliers_def, List.map_ofFn,
    List.map_ofFn, List.sum_ofFn]
  rfl

/-- If the sum of step imbalances along a path vanishes, then the path slope is $q^m$ for some
$m \in \mathbb{N}$. -/
theorem exists_pathMultipliers_prod_eq_qSlope_pow {r : ℕ}
    (states : Fin (r + 1) → Fin 19) (alphas : Fin r → Fin 4)
    (hsum : ∑ t : Fin r, stepImbalance (alphas t) (states t.castSucc) = 0) :
    ∃ m : ℕ, (pathMultipliers states alphas).prod = qSlope ^ m := by
  have hall := forall_isAllowedMultiplier_pathMultipliers states alphas
  rw [← sum_imbalanceLinear_expVec_eq_zero_iff hall]
  have hmap :
      ((pathMultipliers states alphas).map (fun a ↦ imbalanceLinear (expVec a))).sum =
        imbalanceLinear (expVec (pathMultipliers states alphas).prod) := by
    have hnz : ∀ a ∈ pathMultipliers states alphas, a ≠ 0 :=
      fun a ha ↦ ne_zero_of_isAllowedMultiplier (hall a ha)
    rw [expVec_listProd hnz, imbalanceLinear_listSum, List.map_map]
    rfl
  rw [hmap, imbalanceLinear_expVec_pathMultipliers_prod]
  exact hsum

private def primeMultiplicitySum (ν : Fin 4 → ℤ) : ℤ :=
  ν 0 + ν 1 + ν 2 + ν 3

private theorem primeMultiplicitySum_zero : primeMultiplicitySum 0 = 0 :=
  rfl

private theorem primeMultiplicitySum_add (ν₁ ν₂ : Fin 4 → ℤ) :
    primeMultiplicitySum (ν₁ + ν₂) = primeMultiplicitySum ν₁ + primeMultiplicitySum ν₂ := by
  simp only [primeMultiplicitySum, Pi.add_apply]
  ring

private theorem primeMultiplicitySum_bounds_of_isAllowedMultiplier {a : ℕ}
    (ha : isAllowedMultiplier a) :
    1 ≤ primeMultiplicitySum (expVec a) ∧ primeMultiplicitySum (expVec a) ≤ 2 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rw [expVec_two]; simp [primeMultiplicitySum]
  · rw [expVec_three]; simp [primeMultiplicitySum]
  · rw [expVec_five]; simp [primeMultiplicitySum]
  · rw [expVec_nine]; simp [primeMultiplicitySum]
  · rw [expVec_fourteen]; simp [primeMultiplicitySum]

private theorem primeMultiplicitySum_listProd_bounds {as : List ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) :
    (as.length : ℤ) ≤ primeMultiplicitySum (expVec as.prod) ∧
      primeMultiplicitySum (expVec as.prod) ≤ 2 * (as.length : ℤ) := by
  induction as with
  | nil => simp [primeMultiplicitySum_zero]
  | cons a as ih =>
    have ha : isAllowedMultiplier a := has a List.mem_cons_self
    have has' : ∀ b ∈ as, isAllowedMultiplier b :=
      fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    have hprod : as.prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ ne_zero_of_isAllowedMultiplier (has' 0 h0) rfl
    have hab := primeMultiplicitySum_bounds_of_isAllowedMultiplier ha
    have ih' := ih has'
    rw [List.prod_cons, expVec_mul (ne_zero_of_isAllowedMultiplier ha) hprod,
      primeMultiplicitySum_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- **Path-length vs. slope-exponent inequalities.** Whenever a list `as` of allowed multipliers
$\{2, 3, 5, 9, 14\}$ has product $q^m$, its length $L = \mathrm{as.length}$ satisfies
$L \le 69 m \le 2 L$. -/
theorem length_le_sixty_nine_mul_and_le_two_mul_length {as : List ℕ} {m : ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) (hprod : as.prod = qSlope ^ m) :
    as.length ≤ 69 * m ∧ 69 * m ≤ 2 * as.length := by
  have hb := primeMultiplicitySum_listProd_bounds has
  have hqm : primeMultiplicitySum (expVec (qSlope ^ m)) = 69 * (m : ℤ) := by
    rw [expVec_qSlope_pow, primeMultiplicitySum]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h0 : (![31, 26, 11, 1] : Fin 4 → ℤ) 0 = 31 := rfl
    have h1 : (![31, 26, 11, 1] : Fin 4 → ℤ) 1 = 26 := rfl
    have h2 : (![31, 26, 11, 1] : Fin 4 → ℤ) 2 = 11 := rfl
    have h3 : (![31, 26, 11, 1] : Fin 4 → ℤ) 3 = 1 := rfl
    rw [h0, h1, h2, h3]
    ring
  rw [hprod, hqm] at hb
  omega

/-- Every nonempty list of allowed multipliers with product $q^m$ has strictly positive exponent
$m \ge 1$. -/
theorem one_le_of_listProd_eq_qSlope_pow {as : List ℕ} {m : ℕ} (hne : as ≠ [])
    (has : ∀ a ∈ as, isAllowedMultiplier a) (hprod : as.prod = qSlope ^ m) : 1 ≤ m := by
  have hlen : 1 ≤ as.length := List.length_pos_iff.mpr hne
  have hb := (length_le_sixty_nine_mul_and_le_two_mul_length has hprod).1
  omega

/-! ### 2. Computable step imbalance, exact stationarity $\pi_\alpha P_\alpha = \pi_\alpha$,
and stationary drift verification -/

/-- Computable imbalance vector $H(\nu(a))$ for an allowed multiplier $a \in \{2, 3, 5, 9, 14\}$. -/
def multiplierImbalanceInt (a : ℕ) : Fin 3 → ℤ :=
  match a with
  | 2 => ![1, 0, 0]
  | 3 => ![0, 1, 0]
  | 5 => ![0, 0, 1]
  | 9 => ![0, 2, 0]
  | 14 => ![-30, -26, -11]
  | _ => 0

private theorem multiplierImbalanceInt_eq (a : ℕ) (ha : isAllowedMultiplier a) :
    multiplierImbalanceInt a = imbalanceLinear (expVec a) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rw [imbalanceLinear_expVec_two]; rfl
  · rw [imbalanceLinear_expVec_three]; rfl
  · rw [imbalanceLinear_expVec_five]; rfl
  · rw [imbalanceLinear_expVec_nine]; rfl
  · rw [imbalanceLinear_expVec_fourteen]; rfl

/-- Explicit computable one-step imbalance increment $\xi_\alpha(i) \in \mathbb{Z}^3$. -/
def stepImbalanceInt (α : Fin 4) (i : Fin 19) : Fin 3 → ℤ :=
  multiplierImbalanceInt (multiplier α i)

/-- Definitional equality for `stepImbalanceInt`. -/
theorem stepImbalanceInt_def (α : Fin 4) (i : Fin 19) :
    stepImbalanceInt α i = multiplierImbalanceInt (multiplier α i) :=
  rfl

/-- `stepImbalanceInt` agrees with `stepImbalance` everywhere. -/
theorem stepImbalanceInt_eq_stepImbalance (α : Fin 4) (i : Fin 19) :
    stepImbalanceInt α i = stepImbalance α i := by
  rw [stepImbalanceInt_def, stepImbalance_def,
    multiplierImbalanceInt_eq _ (isAllowedMultiplier_multiplier α i)]

/-- Euclidean $\mathbb{R}^3$ embedding of the one-step imbalance $\xi_\alpha(i)$. -/
noncomputable def stepImbalanceVec (α : Fin 4) (i : Fin 19) : EuclideanSpace ℝ (Fin 3) :=
  intToEuclidean3 (stepImbalance α i)

/-- Definitional equality for `stepImbalanceVec`. -/
theorem stepImbalanceVec_def (α : Fin 4) (i : Fin 19) :
    stepImbalanceVec α i = intToEuclidean3 (stepImbalance α i) :=
  rfl

/-- Coordinate evaluation of `stepImbalanceVec`. -/
@[simp, grind =]
theorem stepImbalanceVec_apply (α : Fin 4) (i : Fin 19) (c : Fin 3) :
    stepImbalanceVec α i c = (stepImbalance α i c : ℝ) :=
  rfl

private def intervalLenScaled (i : Fin 19) : ℕ :=
  match i.val with
  | 0 => 35
  | 1 => 55
  | 2 => 162
  | 3 => 63
  | 4 => 180
  | 5 => 135
  | 6 => 105
  | 7 => 84
  | 8 => 21
  | 9 => 60
  | 10 => 80
  | 11 => 280
  | 12 => 126
  | 13 => 189
  | 14 => 105
  | 15 => 70
  | 16 => 203
  | 17 => 147
  | _ => 420

private theorem intervalLen_eq_scaled_div (i : Fin 19) :
    intervalLen i = (intervalLenScaled i : ℚ) / 2835 := by
  fin_cases i <;>
    norm_num [intervalLen_def, endpoint_apply, intervalLenScaled]

private def stepAllowedBool (α : Fin 4) (i j : Fin 19) : Bool :=
  decide ((imageLo α i).val ≤ j.val ∧ j.val ≤ (imageHi α i).val)

private theorem stepAllowedBool_eq_true_iff (α : Fin 4) (i j : Fin 19) :
    stepAllowedBool α i j = true ↔ j ∈ Finset.Icc (imageLo α i) (imageHi α i) := by
  rw [stepAllowedBool, decide_eq_true_eq, Finset.mem_Icc,
    Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]

private def stationaryWeightScaled (α : Fin 4) (i : Fin 19) : ℕ :=
  stationaryNum α i * 21 / (multiplier α i * intervalLenScaled i)

private theorem stationaryWeightScaled_mul_eq :
    ∀ (α : Fin 4) (i : Fin 19),
      stationaryWeightScaled α i * (multiplier α i * intervalLenScaled i) =
        stationaryNum α i * 21 := by
  decide

private theorem sum_stationaryWeightScaled_eq :
    ∀ (α : Fin 4) (j : Fin 19),
      (∑ i : Fin 19, if stepAllowedBool α i j then stationaryWeightScaled α i else 0) *
          intervalLenScaled j =
        stationaryNum α j * 21 := by
  decide

/-- Exact rational stationarity $\pi_\alpha P_\alpha = \pi_\alpha$ for each of the four
transition matrices. -/
theorem stationaryRat_vecMul_transMatrixRat (α : Fin 4) :
    stationaryRat α ᵥ* transMatrixRat α = stationaryRat α := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  have hterm (i : Fin 19) :
      stationaryRat α i * transMatrixRat α i j =
        ((if stepAllowedBool α i j then (stationaryWeightScaled α i : ℚ) else 0) *
          (intervalLenScaled j : ℚ)) / ((stationaryDen α : ℚ) * 21) := by
    rw [stationaryRat_apply, transMatrixRat_apply]
    by_cases hij : j ∈ Finset.Icc (imageLo α i) (imageHi α i)
    · have hb : stepAllowedBool α i j = true := (stepAllowedBool_eq_true_iff α i j).mpr hij
      have hmul := congrArg (Nat.cast (R := ℚ)) (stationaryWeightScaled_mul_eq α i)
      push_cast at hmul
      have hlen_i : (intervalLenScaled i : ℚ) ≠ 0 := by
        fin_cases i <;> norm_num [intervalLenScaled]
      have hm_ne : (multiplier α i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplier_pos α i).ne'
      have hden_ne : (stationaryDen α : ℚ) ≠ 0 := by
        fin_cases α <;> norm_num [stationaryDen_apply]
      simp only [hij, ↓reduceIte, hb, intervalLen_eq_scaled_div j, intervalLen_eq_scaled_div i]
      field_simp [hlen_i, hm_ne, hden_ne]
      have hmul' :
          (stationaryNum α i : ℚ) * (intervalLenScaled j : ℚ) * 21 =
            (intervalLenScaled j : ℚ) * (multiplier α i : ℚ) * (intervalLenScaled i : ℚ) *
              (stationaryWeightScaled α i : ℚ) := by
        calc (stationaryNum α i : ℚ) * (intervalLenScaled j : ℚ) * 21
            = ((stationaryNum α i : ℚ) * 21) * (intervalLenScaled j : ℚ) := by ring
          _ = ((stationaryWeightScaled α i : ℚ) *
                ((multiplier α i : ℚ) * (intervalLenScaled i : ℚ))) *
                (intervalLenScaled j : ℚ) := by rw [hmul]
          _ = (intervalLenScaled j : ℚ) * (multiplier α i : ℚ) * (intervalLenScaled i : ℚ) *
                (stationaryWeightScaled α i : ℚ) := by ring
      exact hmul'
    · have hb : stepAllowedBool α i j = false :=
        Bool.eq_false_iff.mpr (mt (stepAllowedBool_eq_true_iff α i j).mp hij)
      simp [hij, hb]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul]
  have hsum := congrArg (Nat.cast (R := ℚ)) (sum_stationaryWeightScaled_eq α j)
  push_cast at hsum
  rw [hsum, stationaryRat_apply]
  have hden_ne : (stationaryDen α : ℚ) ≠ 0 := by
    fin_cases α <;> norm_num [stationaryDen_apply]
  field_simp [hden_ne]

/-- Real stationarity `stationaryRat α` for `transMatrix α`. -/
theorem isStationaryMeasure_transMatrix_stationaryRat (α : Fin 4) :
    IsStationaryMeasure (transMatrix α) (fun i ↦ (stationaryRat α i : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  have hq := congrArg (Rat.cast (K := ℝ)) (congrFun (stationaryRat_vecMul_transMatrixRat α) j)
  rw [Matrix.vecMul, dotProduct] at hq ⊢
  push_cast at hq
  simpa only [transMatrix_apply] using hq

/-- The unique stationary distribution of the unichain `transMatrix α` agrees with the exact
rational distribution `stationaryRat α`. -/
theorem stationary_isUnichain_transMatrix_eq_stationaryRat (α : Fin 4) (i : Fin 19) :
    (isUnichain_transMatrix α).stationary i = (stationaryRat α i : ℝ) := by
  have hprob : IsProbDist (fun k ↦ (stationaryRat α k : ℝ)) := by
    rw [isProbDist_iff]
    refine ⟨fun k ↦ Rat.cast_nonneg.mpr (stationaryRat_nonneg α k), ?_⟩
    exact_mod_cast sum_stationaryRat α
  exact congrFun ((isUnichain_transMatrix α).eq_stationary hprob
    (isStationaryMeasure_transMatrix_stationaryRat α)).symm i

private def driftDriftNum (α : Fin 4) (c : Fin 3) : ℤ :=
  match α.val, c.val with
  | 0, 0 => 82502
  | 0, 1 => 60472
  | 0, _ => 22315
  | 1, 0 => 4122816
  | 1, 1 => 3176276
  | 1, _ => 1187745
  | 2, 0 => -17374
  | 2, 1 => 2952
  | 2, _ => -12847
  | 3, 0 => -410774
  | 3, 1 => -384064
  | _, _ => -82315

private def driftDriftDen (α : Fin 4) : ℤ :=
  match α.val with
  | 0 => 209179
  | 1 => 9240032
  | 2 => 154297
  | _ => 938829

private theorem driftRat_eq_num_div_den (α : Fin 4) (c : Fin 3) :
    driftRat α c = (driftDriftNum α c : ℚ) / (driftDriftDen α : ℚ) := by
  fin_cases α <;> fin_cases c <;>
    norm_num [driftRat_apply, driftDriftNum, driftDriftDen]

private def stepImbalanceCoordInt (α : Fin 4) (i : Fin 19) (c : Fin 3) : ℤ :=
  match multiplier α i, c.val with
  | 2, 0 => 1
  | 3, 1 => 1
  | 5, 2 => 1
  | 9, 1 => 2
  | 14, 0 => -30
  | 14, 1 => -26
  | 14, 2 => -11
  | _, _ => 0

private theorem stepImbalanceCoordInt_eq (α : Fin 4) (i : Fin 19) (c : Fin 3) :
    stepImbalanceCoordInt α i c = stepImbalanceInt α i c := by
  rcases isAllowedMultiplier_multiplier α i with h | h | h | h | h <;>
    fin_cases c <;>
    simp [stepImbalanceCoordInt, stepImbalanceInt_def, multiplierImbalanceInt, h]

private theorem sum_stationaryNum_mul_stepImbalanceCoordInt_eq :
    ∀ (α : Fin 4) (c : Fin 3),
      (∑ i : Fin 19, (stationaryNum α i : ℤ) * stepImbalanceCoordInt α i c) *
          driftDriftDen α =
        driftDriftNum α c * (stationaryDen α : ℤ) := by
  decide

private theorem sum_stationaryNum_mul_stepImbalanceInt_eq (α : Fin 4) (c : Fin 3) :
    (∑ i : Fin 19, (stationaryNum α i : ℤ) * stepImbalanceInt α i c) * driftDriftDen α =
      driftDriftNum α c * (stationaryDen α : ℤ) := by
  have h := sum_stationaryNum_mul_stepImbalanceCoordInt_eq α c
  simpa only [stepImbalanceCoordInt_eq] using h

/-- Exact stationary mean drift identity in $\mathbb{Q}$:
$\sum_{i=0}^{18} \pi_\alpha(i) \xi_\alpha(i)_c = (d_\alpha)_c$. -/
theorem sum_stationaryRat_mul_stepImbalance (α : Fin 4) (c : Fin 3) :
    ∑ i : Fin 19, stationaryRat α i * (stepImbalance α i c : ℚ) = driftRat α c := by
  have heq : (∑ i : Fin 19, stationaryRat α i * (stepImbalance α i c : ℚ)) =
      (∑ i : Fin 19, (stationaryNum α i : ℚ) * (stepImbalanceInt α i c : ℚ)) /
        (stationaryDen α : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stationaryRat_apply, stepImbalanceInt_eq_stepImbalance]
    ring
  rw [heq, driftRat_eq_num_div_den]
  have hid := congrArg (Int.cast (R := ℚ)) (sum_stationaryNum_mul_stepImbalanceInt_eq α c)
  push_cast at hid
  have hsden : (stationaryDen α : ℚ) ≠ 0 := by
    fin_cases α <;> norm_num [stationaryDen_apply]
  have hdden : (driftDriftDen α : ℚ) ≠ 0 := by
    fin_cases α <;> norm_num [driftDriftDen]
  field_simp [hsden, hdden]
  rw [mul_comm (stationaryDen α : ℚ) (driftDriftNum α c : ℚ)]
  exact hid

/-- Stationary mean drift identity in $\mathbb{R}$ against `(isUnichain_transMatrix α).stationary`.
-/
theorem sum_stationary_mul_stepImbalanceVec (α : Fin 4) (c : Fin 3) :
    driftVec α c =
      ∑ i : Fin 19, (isUnichain_transMatrix α).stationary i * stepImbalanceVec α i c := by
  simp_rw [stationary_isUnichain_transMatrix_eq_stationaryRat, stepImbalanceVec_apply,
    driftVec_apply]
  have hq := congrArg (Rat.cast (K := ℝ)) (sum_stationaryRat_mul_stepImbalance α c)
  push_cast at hq
  exact hq.symm

/-! ### 3. Specialized $N$-step averaging bound (`\label{eq:averaging}`) and norm bound $M_0$ -/

/-- Specialization of the uniform $N$-step Poisson averaging bound (`\label{eq:averaging}`) to the
four coding transition matrices `transMatrix α`, step imbalances `stepImbalanceVec α`, and
stationary drift vectors `driftVec α`. -/
theorem exists_transMatrix_averaging_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (α : Fin 4) (i : Fin 19) (N : ℕ),
      ‖(∑ t ∈ Finset.range N, ∑ j : Fin 19, (transMatrix α ^ t) i j • stepImbalanceVec α j) -
        (N : ℝ) • driftVec α‖ ≤ C₀ :=
  exists_uniform_averaging_bound isUnichain_transMatrix stepImbalanceVec
    sum_stationary_mul_stepImbalanceVec

/-- Chosen uniform $N$-step averaging constant $C_0 \ge 0$ for `transMatrix`. -/
noncomputable def uniformAveragingBound : ℝ :=
  Classical.choose exists_transMatrix_averaging_bound

/-- Definitional equality for `uniformAveragingBound`. -/
theorem uniformAveragingBound_def :
    uniformAveragingBound = Classical.choose exists_transMatrix_averaging_bound :=
  rfl

/-- `uniformAveragingBound` is nonnegative. -/
theorem uniformAveragingBound_nonneg : 0 ≤ uniformAveragingBound :=
  (Classical.choose_spec exists_transMatrix_averaging_bound).1

/-- Uniform $N$-step averaging inequality with constant `uniformAveragingBound`. -/
theorem norm_sum_transMatrix_pow_smul_sub_nsmul_le (α : Fin 4) (i : Fin 19) (N : ℕ) :
    ‖(∑ t ∈ Finset.range N, ∑ j : Fin 19, (transMatrix α ^ t) i j • stepImbalanceVec α j) -
        (N : ℝ) • driftVec α‖ ≤ uniformAveragingBound :=
  (Classical.choose_spec exists_transMatrix_averaging_bound).2 α i N

/-- Uniform upper bound $M_0 = \max_{\alpha, i} \|\xi_\alpha(i)\|$ on the Euclidean norm of
one-step imbalance increments. -/
noncomputable def stepImbalanceNormBound : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 19 ↦ ‖stepImbalanceVec p.1 p.2‖

/-- Definitional equality for `stepImbalanceNormBound`. -/
theorem stepImbalanceNormBound_def :
    stepImbalanceNormBound =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 19 ↦ ‖stepImbalanceVec p.1 p.2‖ :=
  rfl

/-- `stepImbalanceNormBound` is nonnegative. -/
theorem stepImbalanceNormBound_nonneg : 0 ≤ stepImbalanceNormBound :=
  (norm_nonneg (stepImbalanceVec 0 0)).trans
    (Finset.le_sup' (fun p : Fin 4 × Fin 19 ↦ ‖stepImbalanceVec p.1 p.2‖)
      (Finset.mem_univ (0, 0)))

/-- Every one-step imbalance vector has Euclidean norm at most `stepImbalanceNormBound`. -/
theorem norm_stepImbalanceVec_le (α : Fin 4) (i : Fin 19) :
    ‖stepImbalanceVec α i‖ ≤ stepImbalanceNormBound :=
  Finset.le_sup' (fun p : Fin 4 × Fin 19 ↦ ‖stepImbalanceVec p.1 p.2‖)
    (Finset.mem_univ (α, i))

end Papers.arxiv_2608_07910

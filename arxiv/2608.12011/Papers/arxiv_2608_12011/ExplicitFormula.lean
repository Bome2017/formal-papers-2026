module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2608_12011.MStirling

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Explicit Formula and Unified Limit Representation for Bessel--Stirling Numbers

This module formalizes the finite explicit partial-fraction formula and the unified
Gamma/digamma limit representation for the Bessel--Stirling numbers of the second kind
$\mStirling{n}{k}_2$ from Vencislav Popov's preprint (`arXiv:2608.12011`), in Lean with
standard axioms.

## Main definitions

* `dCoeff` and `cCoeff`: the partial-fraction coefficients $d_{k,r}$ and $c_{k,r}$ of the
  column ordinary generating function core $P_k(x)$.
* `explicitFormulaEval`: the rational partial-fraction evaluation $F_k(n)$ with integer-exponent
  weights $(2j)^{n - k}$ supporting both $n \ge k$ and $n < k$.
* `colOgfCore` and `colOgfEval`: pointwise rational evaluations of $P_k(x)$ and $A_k(x)$.
* `psiK`, `limitIntegrand`, and `limitTerm`: the digamma combination $\Psi_k(t)$, the unified
  limit expression inside the Gamma/digamma representation, and its explicit limit values
  $T_{n,k}(j)$ at each integer $0 \le j \le \lfloor k / 2 \rfloor$.

## Main results

* `colOgfCore_eq_partialFraction` and `colOgfEval_eq_partialFraction`: pointwise rational
  partial-fraction identities for $P_k(x)$ and $A_k(x) = x^k P_k(x)$ (`k ≥ 2`).
* `inv_prod_one_sub_smul_X_eq_partialFraction` and `columnOgfSeries_two_eq_partialFraction`:
  formal power series partial-fraction identities over `ℚ`.
* `explicitFormulaEval_eq_zero_of_lt`: triangular vanishing $F_k(n) = 0$ for `2 ≤ n < k`.
* `explicitFormulaEval_one` and `explicitFormulaEval_zero`: boundary values at $n = 1, 0$.
* `mStirlingSecond_two_eq_explicitFormulaEval`: finite explicit formula
  `(mStirlingSecond 2 n k : ℚ) = explicitFormulaEval n k` for all `2 ≤ n` and `2 ≤ k`.
* `tendsto_limitIntegrand`, `limUnder_limitIntegrand_eq`,
  `mStirlingSecond_two_eq_limitTerm_sum`, `mStirlingSecond_two_exists_limit_representation`, and
  `mStirlingSecond_two_eq_limUnder_sum`: unified limit representation valid for all `n, k : ℕ`.

## Source correspondence

* Section 4.1 (`thm-bs-formula`, `eq-column-ogf`).
* Appendix A (`pkx`, `d-k-r`, `c-2m-m`, `d-s-c`, `z-d-c`, `eq-laurent-boundary`,
  `eq-limit-claim`, `eq-j0-limits`).
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Filter Finset Nat
open scoped Topology

/-! ### Partial-fraction coefficients and rational generating functions -/

/-- The second-order partial-fraction coefficient `d_{k,r}` for `1 ≤ r ≤ (k - 1) / 2`. -/
def dCoeff (k r : ℕ) : ℚ :=
  ((-r : ℚ) ^ (k - 1)) / ((r ! * r ! * (k / 2 - r)! * ((k - 1) / 2 - r)!) : ℚ)

/-- Definitional unfolding of `dCoeff`. -/
theorem dCoeff_def (k r : ℕ) : dCoeff k r =
    ((-r : ℚ) ^ (k - 1)) / ((r ! * r ! * (k / 2 - r)! * ((k - 1) / 2 - r)!) : ℚ) := rfl

/-- The first-order partial-fraction coefficient `c_{k,r}` for `1 ≤ r ≤ k / 2`. -/
def cCoeff (k r : ℕ) : ℚ :=
  if 2 * r < k then -dCoeff k r * ((r : ℚ) * (2 * harmonic (r - 1) - harmonic (k / 2 - r) -
    harmonic ((k - 1) / 2 - r)) - k + 3)
  else if 2 * r = k then ((r : ℚ) ^ (2 * r)) / ((r ! * r !) : ℚ)
  else 0

/-- Definitional unfolding of `cCoeff`. -/
theorem cCoeff_def (k r : ℕ) : cCoeff k r =
    if 2 * r < k then -dCoeff k r * ((r : ℚ) * (2 * harmonic (r - 1) - harmonic (k / 2 - r) -
      harmonic ((k - 1) / 2 - r)) - k + 3)
    else if 2 * r = k then ((r : ℚ) ^ (2 * r)) / ((r ! * r !) : ℚ)
    else 0 := rfl

/-- The partial-fraction evaluation `F_k(n)` over `ℚ`, using integer exponent `(n : ℤ) - k` so
that values with `n < k` are represented faithfully. -/
def explicitFormulaEval (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (k / 2), (2 * j : ℚ) ^ ((n : ℤ) - k) * cCoeff k j +
    ((n : ℚ) - k + 1) * ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), (2 * j : ℚ) ^ ((n : ℤ) - k) * dCoeff k j

/-- Definitional unfolding of `explicitFormulaEval`. -/
theorem explicitFormulaEval_def (n k : ℕ) : explicitFormulaEval n k =
    ∑ j ∈ Finset.Icc 1 (k / 2), (2 * j : ℚ) ^ ((n : ℤ) - k) * cCoeff k j +
      ((n : ℚ) - k + 1) *
        ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), (2 * j : ℚ) ^ ((n : ℤ) - k) * dCoeff k j := rfl

/-- The reciprocal column-denominator product `P_k(x) = ∏_{j=1}^k (1 - 2⌊j/2⌋ x)⁻¹` over `ℚ`. -/
def colOgfCore (k : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (1 - 2 * ((j / 2 : ℕ) : ℚ) * x)⁻¹

/-- Definitional unfolding of `colOgfCore`. -/
theorem colOgfCore_def (k : ℕ) (x : ℚ) :
    colOgfCore k x = ∏ j ∈ Finset.Icc 1 k, (1 - 2 * ((j / 2 : ℕ) : ℚ) * x)⁻¹ := rfl

/-- Pointwise evaluation of the column generating function `A_k(x) = x^k * P_k(x)` over `ℚ`. -/
def colOgfEval (k : ℕ) (x : ℚ) : ℚ := x ^ k * colOgfCore k x

/-- Definitional unfolding of `colOgfEval`. -/
theorem colOgfEval_def (k : ℕ) (x : ℚ) : colOgfEval k x = x ^ k * colOgfCore k x := rfl

/-! ### Algebraic partial-fraction identity in `ℚ[X]` -/

private lemma prod_Icc_weight_eq {M : Type*} [CommMonoid M] (f : ℕ → M) (hf0 : f 0 = 1) :
    ∀ k : ℕ, ∏ j ∈ Finset.Icc 1 k, f (j / 2) =
      (∏ i ∈ Finset.Icc 1 (k / 2), f i) * (∏ i ∈ Finset.Icc 1 ((k - 1) / 2), f i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), prod_Icc_weight_eq f hf0 k]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases m with
      | zero => simp [hf0]
      | succ m =>
        rw [show (m + 1 + (m + 1) + 1) / 2 = m + 1 by omega,
          show (m + 1 + (m + 1)) / 2 = m + 1 by omega,
          show (m + 1 + (m + 1) - 1) / 2 = m by omega,
          show (m + 1 + (m + 1) + 1 - 1) / 2 = m + 1 by omega,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]; ac_rfl
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 + 1 - 1) / 2 = m by omega,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]; ac_rfl

private noncomputable def prodPair (f : ℕ → Polynomial ℚ) (k : ℕ) : Polynomial ℚ :=
  (∏ i ∈ Finset.Icc 1 (k / 2), f i) * (∏ i ∈ Finset.Icc 1 ((k - 1) / 2), f i)
private noncomputable def div1Pair (f : ℕ → Polynomial ℚ) (k r : ℕ) : Polynomial ℚ :=
  (∏ i ∈ (Finset.Icc 1 (k / 2)).erase r, f i) * (∏ i ∈ Finset.Icc 1 ((k - 1) / 2), f i)
private noncomputable def div2Pair (f : ℕ → Polynomial ℚ) (k r : ℕ) : Polynomial ℚ :=
  (∏ i ∈ (Finset.Icc 1 (k / 2)).erase r, f i) * (∏ i ∈ (Finset.Icc 1 ((k - 1) / 2)).erase r, f i)
private theorem mul_div1Pair (f : ℕ → Polynomial ℚ) {k r : ℕ} (hr : r ∈ Finset.Icc 1 (k / 2)) :
    f r * div1Pair f k r = prodPair f k := by
  rw [div1Pair, prodPair, ← mul_assoc, Finset.mul_prod_erase _ _ hr]
private theorem mul_div2Pair (f : ℕ → Polynomial ℚ) {k r : ℕ}
    (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) : f r * div2Pair f k r = div1Pair f k r := by
  rw [div2Pair, div1Pair, mul_left_comm, Finset.mul_prod_erase _ _ hr]
private theorem sq_mul_div2Pair (f : ℕ → Polynomial ℚ) {k r : ℕ}
    (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) : f r ^ 2 * div2Pair f k r = prodPair f k := by
  rw [sq, mul_assoc, mul_div2Pair f hr, mul_div1Pair f (Finset.Icc_subset_Icc_right (by omega) hr)]
private theorem dvd_div1Pair (f : ℕ → Polynomial ℚ) {k r j : ℕ} (hr : r ∈ Finset.Icc 1 (k / 2))
    (hj : r ≠ j) : f r ∣ div1Pair f k j :=
  dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj, hr⟩)) _
private theorem dvd_div2Pair (f : ℕ → Polynomial ℚ) {k r j : ℕ} (hr : r ∈ Finset.Icc 1 (k / 2))
    (hj : r ≠ j) : f r ∣ div2Pair f k j :=
  dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj, hr⟩)) _
private theorem sq_dvd_div1Pair (f : ℕ → Polynomial ℚ) {k r j : ℕ}
    (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) (hj : r ≠ j) : f r ^ 2 ∣ div1Pair f k j := by
  rw [div1Pair, sq]; exact mul_dvd_mul (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj,
    Finset.Icc_subset_Icc_right (by omega) hr⟩)) (Finset.dvd_prod_of_mem f hr)
private theorem sq_dvd_div2Pair (f : ℕ → Polynomial ℚ) {k r j : ℕ}
    (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) (hj : r ≠ j) : f r ^ 2 ∣ div2Pair f k j := by
  rw [div2Pair, sq]; exact mul_dvd_mul (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj,
    Finset.Icc_subset_Icc_right (by omega) hr⟩))
    (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj, hr⟩))

private noncomputable def linFactor (i : ℕ) : Polynomial ℚ :=
  1 - Polynomial.C (2 * (i : ℚ)) * Polynomial.X
private theorem linFactor_zero : linFactor 0 = 1 := by simp [linFactor]
private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := map_sum (Polynomial.evalRingHom x) f s
private noncomputable def pNum (k : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Icc 1 (k / 2), Polynomial.C (cCoeff k r) * div1Pair linFactor k r +
    ∑ r ∈ Finset.Icc 1 ((k - 1) / 2), Polynomial.C (dCoeff k r) * div2Pair linFactor k r
private theorem eval_linFactor (i : ℕ) (x : ℚ) :
    (linFactor i).eval x = 1 - 2 * (i : ℚ) * x := by simp [linFactor]
private theorem eval_linFactor_inv {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    (linFactor i).eval (2 * (r : ℚ))⁻¹ = 1 - (i : ℚ) / (r : ℚ) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [eval_linFactor]; field_simp [hr0]
private theorem eval_linFactor_self_inv {r : ℕ} (hr : 1 ≤ r) :
    (linFactor r).eval (2 * (r : ℚ))⁻¹ = 0 := by
  rw [eval_linFactor_inv hr, div_self (Nat.cast_ne_zero.mpr (by omega)), sub_self]
private theorem linFactor_eq_C_mul_X_sub_C {r : ℕ} (hr : 1 ≤ r) :
    linFactor r = Polynomial.C (-(2 * (r : ℚ))) *
      (Polynomial.X - Polynomial.C ((2 * (r : ℚ))⁻¹)) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [linFactor, mul_sub, ← map_mul, show -(2 * (r : ℚ)) * (2 * (r : ℚ))⁻¹ = -1 by
    field_simp [hr0], map_neg (f := Polynomial.C), map_neg (f := Polynomial.C), map_one]; ring
private theorem eval_eq_zero_of_linFactor_dvd {p : Polynomial ℚ} {r : ℕ} (hr : 1 ≤ r)
    (hdvd : linFactor r ∣ p) : p.eval (2 * (r : ℚ))⁻¹ = 0 := by
  obtain ⟨g, rfl⟩ := hdvd; rw [Polynomial.eval_mul, eval_linFactor_self_inv hr, zero_mul]
private theorem eval_derivative_eq_zero_of_linFactor_sq_dvd {p : Polynomial ℚ} {r : ℕ}
    (hr : 1 ≤ r) (hdvd : linFactor r ^ 2 ∣ p) : p.derivative.eval (2 * (r : ℚ))⁻¹ = 0 := by
  obtain ⟨g, rfl⟩ := hdvd; rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_linFactor_self_inv hr]; ring
private theorem prod_Icc_natCast_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (j : ℚ) = ((m ! : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]; push_cast; ring

private theorem prod_Icc_sub_one_eval {r : ℕ} (hr : 1 ≤ r) :
    ∏ i ∈ Finset.Icc 1 (r - 1), (1 - (i : ℚ) / (r : ℚ)) = ((r ! : ℕ) : ℚ) / (r : ℚ) ^ r := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∏ i ∈ Finset.Icc 1 (r - 1), (1 - (i : ℚ) / (r : ℚ)) =
      ∏ i ∈ Finset.Icc 1 (r - 1), (((r - i : ℕ) : ℚ) / (r : ℚ)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Nat.cast_sub (by have := Finset.mem_Icc.mp hi; omega : i ≤ r)]; field_simp [hr0]
  have hbij : ∏ i ∈ Finset.Icc 1 (r - 1), (((r - i : ℕ) : ℚ) / (r : ℚ)) =
      ∏ j ∈ Finset.Icc 1 (r - 1), ((j : ℚ) / (r : ℚ)) := Finset.prod_bij (fun i _ ↦ r - i)
    (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨r - j, Finset.mem_Icc.mpr ⟨by omega,
      by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  rw [hterm, hbij, Finset.prod_div_distrib, prod_Icc_natCast_eq_factorial, Finset.prod_const,
    Nat.card_Icc, show r - 1 + 1 - 1 = r - 1 by omega]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm 1 m, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]; push_cast; field_simp [hr0]

private theorem prod_erase_eval_linFactor {M r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    ∏ i ∈ (Finset.Icc 1 M).erase r, (linFactor i).eval (2 * (r : ℚ))⁻¹ =
      (-1 : ℚ) ^ (M - r) * (((r ! * (M - r)! : ℕ) : ℚ)) / (r : ℚ) ^ M := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.prod_congr rfl fun i _ ↦ eval_linFactor_inv hr1 i]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrM; clear hrM
  induction t with
  | zero =>
    rw [show (Finset.Icc 1 (r + 0)).erase r = Finset.Icc 1 (r - 1) by
      ext i; simp only [Nat.add_zero, Finset.mem_erase, Finset.mem_Icc]; omega,
      Nat.add_sub_cancel_left, Nat.add_zero, Nat.factorial_zero, pow_zero, one_mul, mul_one,
      prod_Icc_sub_one_eval hr1]
  | succ t ih =>
    have hmem : r + (t + 1) ∈ (Finset.Icc 1 (r + (t + 1))).erase r :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ hmem, show ((Finset.Icc 1 (r + (t + 1))).erase r).erase
        (r + (t + 1)) = (Finset.Icc 1 (r + t)).erase r by
        ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega, ih,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show (1 - ((r + (t + 1) : ℕ) : ℚ) /
        (r : ℚ)) = -(((t + 1 : ℕ) : ℚ) / (r : ℚ)) by push_cast; field_simp [hr0]; ring,
      ← add_assoc r t 1, pow_succ (r : ℚ), pow_succ (-1 : ℚ), Nat.factorial_succ]
    push_cast; field_simp [hr0]

private theorem dCoeff_mul_eval_div2 {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) :
    dCoeff k r * (div2Pair linFactor k r).eval (2 * (r : ℚ))⁻¹ = 1 := by
  rw [Finset.mem_Icc] at hr
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : ((r ! * r ! * (k / 2 - r)! * ((k - 1) / 2 - r)! : ℕ) : ℚ) ≠ 0 := by positivity
  have hpowr : (r : ℚ) ^ (k / 2) * (r : ℚ) ^ ((k - 1) / 2) = (r : ℚ) ^ (k - 1) := by
    rw [← pow_add, show k / 2 + (k - 1) / 2 = k - 1 by omega]
  have hneg : (-1 : ℚ) ^ (k / 2 - r) * (-1 : ℚ) ^ ((k - 1) / 2 - r) = (-1 : ℚ) ^ (k - 1) := calc
    (-1 : ℚ) ^ (k / 2 - r) * (-1 : ℚ) ^ ((k - 1) / 2 - r)
        = (-1 : ℚ) ^ ((k / 2 - r) + ((k - 1) / 2 - r)) := (pow_add _ _ _).symm
    _ = (-1 : ℚ) ^ ((k / 2 - r) + ((k - 1) / 2 - r)) * (-1 : ℚ) ^ (2 * r) := by
        rw [pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : ℚ) ^ (k - 1) := by
        rw [← pow_add, show (k / 2 - r) + ((k - 1) / 2 - r) + 2 * r = k - 1 by omega]
  have hsign_sq : ((-1 : ℚ) ^ (k - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [div2Pair, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
    prod_erase_eval_linFactor hr.1 (by omega : r ≤ k / 2),
    prod_erase_eval_linFactor hr.1 hr.2, dCoeff_def,
    show (-1 : ℚ) ^ (k / 2 - r) * ((r ! * (k / 2 - r)! : ℕ) : ℚ) / (r : ℚ) ^ (k / 2) *
      ((-1 : ℚ) ^ ((k - 1) / 2 - r) * ((r ! * ((k - 1) / 2 - r)! : ℕ) : ℚ) /
        (r : ℚ) ^ ((k - 1) / 2)) = (-1 : ℚ) ^ (k - 1) *
        ((r ! * r ! * (k / 2 - r)! * ((k - 1) / 2 - r)! : ℕ) : ℚ) / (r : ℚ) ^ (k - 1) by
      rw [← hneg, ← hpowr]; push_cast; ring,
    show (-r : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (k - 1) * (r : ℚ) ^ (k - 1) by
      rw [show (-r : ℚ) = (-1 : ℚ) * (r : ℚ) by ring, mul_pow]]
  field_simp [hden0, pow_ne_zero (k - 1) hr0]; push_cast; rw [hsign_sq, one_mul]; ring

private theorem cCoeff_mul_eval_div1_even {k r : ℕ} (hk : 2 ≤ k)
    (hr : r ∈ Finset.Icc 1 (k / 2)) (hr_not : r ∉ Finset.Icc 1 ((k - 1) / 2)) :
    cCoeff k r * (div1Pair linFactor k r).eval (2 * (r : ℚ))⁻¹ = 1 := by
  rw [Finset.mem_Icc] at hr hr_not
  have heq : 2 * r = k := by omega
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : ((r ! * r ! : ℕ) : ℚ) ≠ 0 := by positivity
  rw [cCoeff_def, ite_eq_right (by omega : ¬ 2 * r < k), ite_eq_left heq, div1Pair,
    show Finset.Icc 1 ((k - 1) / 2) = (Finset.Icc 1 (k / 2)).erase r by
      ext i; simp only [Finset.mem_Icc, Finset.mem_erase]; omega,
    Polynomial.eval_mul, Polynomial.eval_prod, prod_erase_eval_linFactor hr.1 hr.2,
    show k / 2 = r by omega, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, mul_one,
    show (r : ℚ) ^ (2 * r) = ((r : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
  field_simp [hr0, hden0]

private theorem sum_Icc_inv_eq_harmonic (m : ℕ) :
    ∑ u ∈ Finset.Icc 1 m, (u : ℚ)⁻¹ = harmonic m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, harmonic_succ]

private theorem sum_erase_div_sub {M r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    ∑ i ∈ (Finset.Icc 1 M).erase r, (i : ℚ) / ((r : ℚ) - (i : ℚ)) =
      (r : ℚ) * (harmonic (r - 1) - harmonic (M - r)) - (M : ℚ) + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrM; clear hrM
  induction t with
  | zero =>
    rw [show (Finset.Icc 1 (r + 0)).erase r = Finset.Icc 1 (r - 1) by
      ext i; simp only [Nat.add_zero, Finset.mem_erase, Finset.mem_Icc]; omega,
      Nat.add_sub_cancel_left, Nat.add_zero, harmonic_zero, sub_zero]
    have hbij : ∑ i ∈ Finset.Icc 1 (r - 1), (i : ℚ) / ((r : ℚ) - (i : ℚ)) =
        ∑ u ∈ Finset.Icc 1 (r - 1), (((r - u : ℕ) : ℚ) / (u : ℚ)) := Finset.sum_bij
      (fun i _ ↦ r - i) (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun u hu ↦ by rw [Finset.mem_Icc] at hu; exact ⟨r - u, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, by omega⟩)
      (fun i hi ↦ by
        have hir : i ≤ r := by have := Finset.mem_Icc.mp hi; omega
        rw [show r - (r - i) = i by omega, Nat.cast_sub hir])
    have hsplit : ∑ u ∈ Finset.Icc 1 (r - 1), (((r - u : ℕ) : ℚ) / (u : ℚ)) =
        ∑ u ∈ Finset.Icc 1 (r - 1), ((r : ℚ) * (u : ℚ)⁻¹ - 1) := Finset.sum_congr rfl fun u hu ↦ by
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hu; omega)
      rw [Nat.cast_sub (by have := Finset.mem_Icc.mp hu; omega : u ≤ r)]; field_simp [hu0]
    rw [hbij, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_inv_eq_harmonic,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show r - 1 + 1 - 1 = r - 1 by omega, Nat.cast_sub hr1]; ring
  | succ t ih =>
    have hmem : r + (t + 1) ∈ (Finset.Icc 1 (r + (t + 1))).erase r :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have ht1 : ((t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem, show ((Finset.Icc 1 (r + (t + 1))).erase r).erase
        (r + (t + 1)) = (Finset.Icc 1 (r + t)).erase r by
        ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega, ih,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, harmonic_succ,
      show (r : ℚ) - ((r + (t + 1) : ℕ) : ℚ) = -((t + 1 : ℕ) : ℚ) by push_cast; ring]
    push_cast; field_simp [ht1]; ring

private theorem eval_derivative_prod_linFactor {S : Finset ℕ} {r : ℕ} (hr : 1 ≤ r) (hrS : r ∉ S) :
    (∏ i ∈ S, linFactor i).derivative.eval (2 * (r : ℚ))⁻¹ =
      -(2 * (r : ℚ)) * (∏ i ∈ S, (linFactor i).eval (2 * (r : ℚ))⁻¹) *
        ∑ i ∈ S, (i : ℚ) / ((r : ℚ) - (i : ℚ)) := by
  classical
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.derivative_prod_finset, eval_finset_sum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hsum : ∑ a ∈ S, (∏ b ∈ S.erase a, (linFactor b).eval (2 * (r : ℚ))⁻¹) *
      (linFactor a).derivative.eval (2 * (r : ℚ))⁻¹ = ∑ a ∈ S, -(2 * (r : ℚ)) *
        (∏ b ∈ S, (linFactor b).eval (2 * (r : ℚ))⁻¹) * ((a : ℚ) / ((r : ℚ) - (a : ℚ))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hra0 : (r : ℚ) - (a : ℚ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hrS (Nat.cast_injective h ▸ ha)
    have ha_eval : (linFactor a).eval (2 * (r : ℚ))⁻¹ = ((r : ℚ) - (a : ℚ)) / (r : ℚ) := by
      rw [eval_linFactor_inv hr a]; field_simp [hr0]
    rw [show (linFactor a).derivative.eval (2 * (r : ℚ))⁻¹ = -(2 * (a : ℚ)) by
        rw [linFactor]; simp,
      (Finset.mul_prod_erase S (fun b ↦ (linFactor b).eval (2 * (r : ℚ))⁻¹) ha).symm, ha_eval]
    field_simp [hr0, hra0]
  rw [hsum, ← Finset.mul_sum]

private theorem eval_derivative_div2 {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) :
    (div2Pair linFactor k r).derivative.eval (2 * (r : ℚ))⁻¹ =
      -(2 * (r : ℚ)) * (div2Pair linFactor k r).eval (2 * (r : ℚ))⁻¹ * ((r : ℚ) *
        (2 * harmonic (r - 1) - harmonic (k / 2 - r) - harmonic ((k - 1) / 2 - r)) - k + 3) := by
  rw [Finset.mem_Icc] at hr
  have hab : (k : ℚ) = ((k / 2 : ℕ) : ℚ) + (((k - 1) / 2 : ℕ) : ℚ) + 1 := by
    have h := congrArg (Nat.cast (R := ℚ)) (by omega : k / 2 + (k - 1) / 2 = k - 1)
    push_cast at h; rw [Nat.cast_sub hk] at h; linarith
  simp only [div2Pair, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_prod]
  rw [eval_derivative_prod_linFactor hr.1 (Finset.notMem_erase r _),
    eval_derivative_prod_linFactor hr.1 (Finset.notMem_erase r _),
    sum_erase_div_sub hr.1 (by omega : r ≤ k / 2), sum_erase_div_sub hr.1 hr.2, hab]; ring

private theorem pNum_sub_one_eval {k r : ℕ} (hk : 2 ≤ k) (hr : r ∈ Finset.Icc 1 (k / 2)) :
    (pNum k - 1).eval (2 * (r : ℚ))⁻¹ = 0 := by
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero, pNum, Polynomial.eval_add,
    eval_finset_sum, eval_finset_sum]
  have hz1 : ∀ j ∈ Finset.Icc 1 (k / 2), j ≠ r →
      (Polynomial.C (cCoeff k j) * div1Pair linFactor k j).eval (2 * (r : ℚ))⁻¹ = 0 :=
    fun j _ hj ↦ eval_eq_zero_of_linFactor_dvd hr1
      (dvd_mul_of_dvd_right (dvd_div1Pair linFactor hr hj.symm) _)
  have hz2 : ∀ j ∈ Finset.Icc 1 ((k - 1) / 2), j ≠ r →
      (Polynomial.C (dCoeff k j) * div2Pair linFactor k j).eval (2 * (r : ℚ))⁻¹ = 0 :=
    fun j _ hj ↦ eval_eq_zero_of_linFactor_dvd hr1
      (dvd_mul_of_dvd_right (dvd_div2Pair linFactor hr hj.symm) _)
  rw [Finset.sum_eq_single r hz1 (fun h ↦ absurd hr h)]
  by_cases hrB : r ∈ Finset.Icc 1 ((k - 1) / 2)
  · rw [Finset.sum_eq_single r hz2 (fun h ↦ absurd hrB h), Polynomial.eval_mul,
      show (div1Pair linFactor k r).eval (2 * (r : ℚ))⁻¹ = 0 by
        rw [← mul_div2Pair linFactor hrB, Polynomial.eval_mul, eval_linFactor_self_inv hr1,
          zero_mul], mul_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
      dCoeff_mul_eval_div2 (by omega) hrB]
  · rw [Finset.sum_eq_zero (fun j hj ↦ hz2 j hj (fun h ↦ hrB (h ▸ hj))), add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, cCoeff_mul_eval_div1_even hk hr hrB]

private theorem pNum_sub_one_derivative_eval {k r : ℕ} (hk : 2 ≤ k)
    (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) :
    (pNum k - 1).derivative.eval (2 * (r : ℚ))⁻¹ = 0 := by
  have hr' := Finset.mem_Icc.mp hr
  have hr1 : 1 ≤ r := hr'.1
  have hrA : r ∈ Finset.Icc 1 (k / 2) := Finset.Icc_subset_Icc_right (by omega) hr
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, pNum,
    Polynomial.derivative_add, Polynomial.derivative_sum, Polynomial.derivative_sum,
    Polynomial.eval_add, eval_finset_sum, eval_finset_sum]
  have hz1 : ∀ j ∈ Finset.Icc 1 (k / 2), j ≠ r →
      (Polynomial.C (cCoeff k j) * div1Pair linFactor k j).derivative.eval (2 * (r : ℚ))⁻¹ = 0 :=
    fun j _ hj ↦ eval_derivative_eq_zero_of_linFactor_sq_dvd hr1
      (dvd_mul_of_dvd_right (sq_dvd_div1Pair linFactor hr hj.symm) _)
  have hz2 : ∀ j ∈ Finset.Icc 1 ((k - 1) / 2), j ≠ r →
      (Polynomial.C (dCoeff k j) * div2Pair linFactor k j).derivative.eval (2 * (r : ℚ))⁻¹ = 0 :=
    fun j _ hj ↦ eval_derivative_eq_zero_of_linFactor_sq_dvd hr1
      (dvd_mul_of_dvd_right (sq_dvd_div2Pair linFactor hr hj.symm) _)
  rw [Finset.sum_eq_single r hz1 (fun h ↦ absurd hrA h),
    Finset.sum_eq_single r hz2 (fun h ↦ absurd hr h)]
  have hderiv1 : (Polynomial.C (cCoeff k r) * div1Pair linFactor k r).derivative.eval
      (2 * (r : ℚ))⁻¹ = -(2 * (r : ℚ)) * cCoeff k r * (div2Pair linFactor k r).eval
        (2 * (r : ℚ))⁻¹ := by
    rw [← mul_div2Pair linFactor hr, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      linFactor]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, mul_one, zero_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
    rw [show 1 - 2 * (r : ℚ) * (2 * (r : ℚ))⁻¹ = 0 by field_simp [hr0]; norm_num, zero_mul,
      add_zero]; ring
  rw [hderiv1, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    eval_derivative_div2 (by omega) hr, show cCoeff k r = -dCoeff k r * ((r : ℚ) *
      (2 * harmonic (r - 1) - harmonic (k / 2 - r) - harmonic ((k - 1) / 2 - r)) - k + 3) by
      rw [cCoeff_def, ite_eq_left (by omega : 2 * r < k)]]; ring

private theorem linFactor_dvd_of_eval_eq_zero {p : Polynomial ℚ} {r : ℕ} (hr : 1 ≤ r)
    (heval : p.eval (2 * (r : ℚ))⁻¹ = 0) : linFactor r ∣ p := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr heval
  refine ⟨Polynomial.C (-(2 * (r : ℚ))⁻¹) * g, ?_⟩
  rw [linFactor_eq_C_mul_X_sub_C hr]
  calc (Polynomial.X - Polynomial.C (2 * (r : ℚ))⁻¹) * g = (Polynomial.C (-(2 * (r : ℚ))) *
        Polynomial.C (-(2 * (r : ℚ))⁻¹)) * ((Polynomial.X - Polynomial.C (2 * (r : ℚ))⁻¹) * g) :=
      by rw [← map_mul, show -(2 * (r : ℚ)) * -(2 * (r : ℚ))⁻¹ = 1 by field_simp [hr0],
          map_one, one_mul]
    _ = _ := by ring

private theorem linFactor_sq_dvd_of_eval_eq_zero {p : Polynomial ℚ} {r : ℕ} (hr : 1 ≤ r)
    (heval : p.eval (2 * (r : ℚ))⁻¹ = 0)
    (hderiv : p.derivative.eval (2 * (r : ℚ))⁻¹ = 0) : linFactor r ^ 2 ∣ p := by
  obtain ⟨g, rfl⟩ := linFactor_dvd_of_eval_eq_zero hr heval
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_linFactor_self_inv hr, zero_mul, add_zero, show (linFactor r).derivative.eval
      (2 * (r : ℚ))⁻¹ = -(2 * (r : ℚ)) by rw [linFactor]; simp] at hderiv
  exact sq (linFactor r) ▸ mul_dvd_mul_left _ (linFactor_dvd_of_eval_eq_zero hr
    ((mul_eq_zero.mp hderiv).resolve_left (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hr0))))

private theorem isCoprime_linFactor {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (linFactor i) (linFactor j) := by
  have hdiff : (j : ℚ) - (i : ℚ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (Nat.cast_injective h).symm
  refine ⟨Polynomial.C ((j : ℚ) / ((j : ℚ) - (i : ℚ))),
    Polynomial.C (-(i : ℚ) / ((j : ℚ) - (i : ℚ))), ?_⟩
  rw [linFactor, linFactor, mul_sub, mul_sub, mul_one, mul_one, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul]
  calc _ = (Polynomial.C ((j : ℚ) / ((j : ℚ) - (i : ℚ))) + Polynomial.C
          (-(i : ℚ) / ((j : ℚ) - (i : ℚ)))) - (Polynomial.C ((j : ℚ) / ((j : ℚ) - (i : ℚ)) *
            (2 * (i : ℚ))) + Polynomial.C (-(i : ℚ) / ((j : ℚ) - (i : ℚ)) * (2 * (j : ℚ)))) *
          Polynomial.X := by ring
    _ = 1 := by
      rw [← map_add, ← map_add, show (j : ℚ) / ((j : ℚ) - (i : ℚ)) + -(i : ℚ) /
            ((j : ℚ) - (i : ℚ)) = 1 by field_simp [hdiff]; ring,
        show (j : ℚ) / ((j : ℚ) - (i : ℚ)) * (2 * (i : ℚ)) + -(i : ℚ) / ((j : ℚ) - (i : ℚ)) *
            (2 * (j : ℚ)) = 0 by field_simp [hdiff]; ring, map_one, map_zero, zero_mul, sub_zero]

private theorem natDegree_prod_linFactor (S : Finset ℕ) (h0 : 0 ∉ S) :
    (∏ i ∈ S, linFactor i).natDegree = #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ Finset.mem_insert_self a S)
    have hdeg : (linFactor a).natDegree = 1 := by
      rw [linFactor_eq_C_mul_X_sub_C ha1, Polynomial.natDegree_C_mul (neg_ne_zero.mpr
        (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))), Polynomial.natDegree_X_sub_C]
    have ha_ne : linFactor a ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hdeg; omega
    have hS_ne : (∏ i ∈ S, linFactor i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h ↦ by
      have hev := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) h; simp [linFactor] at hev
    rw [Finset.prod_insert ha, Polynomial.natDegree_mul ha_ne hS_ne, hdeg,
      ih (fun h ↦ h0 (Finset.mem_insert_of_mem h)), Finset.card_insert_of_notMem ha, add_comm]

private theorem pNum_eq_one {k : ℕ} (hk : 2 ≤ k) : pNum k = 1 := by
  let e : ℕ → ℕ := fun r ↦ if r ≤ (k - 1) / 2 then 2 else 1
  have hq_eq : prodPair linFactor k = ∏ r ∈ Finset.Icc 1 (k / 2), linFactor r ^ e r := by
    have hterm : ∀ r ∈ Finset.Icc 1 (k / 2), linFactor r ^ e r =
        linFactor r * (if r ∈ Finset.Icc 1 ((k - 1) / 2) then linFactor r else 1) :=
      fun r hr ↦ by rw [Finset.mem_Icc] at hr; by_cases hrB : r ≤ (k - 1) / 2 <;> simp [e, hrB,
        hr.1, sq]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      show Finset.Icc 1 (k / 2) ∩ Finset.Icc 1 ((k - 1) / 2) = Finset.Icc 1 ((k - 1) / 2) by
        ext i; simp only [Finset.mem_inter, Finset.mem_Icc]; omega, prodPair]
  have hdvd_q : prodPair linFactor k ∣ pNum k - 1 := by
    rw [hq_eq]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ (isCoprime_linFactor hij).pow)
      fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hrB : r ≤ (k - 1) / 2
    · simp only [e, hrB, ↓reduceIte]
      exact linFactor_sq_dvd_of_eval_eq_zero hr1 (pNum_sub_one_eval hk hr)
        (pNum_sub_one_derivative_eval hk (Finset.mem_Icc.mpr ⟨hr1, hrB⟩))
    · simp only [e, hrB, ↓reduceIte, pow_one]
      exact linFactor_dvd_of_eval_eq_zero hr1 (pNum_sub_one_eval hk hr)
  have hq_deg : (prodPair linFactor k).natDegree = k - 1 := by
    have hne : ∀ S : Finset ℕ, (∏ i ∈ S, linFactor i) ≠ 0 := fun S h ↦ by
      have hev := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) h
      rw [Polynomial.eval_prod] at hev; simp [linFactor] at hev
    rw [prodPair, Polynomial.natDegree_mul (hne _) (hne _), natDegree_prod_linFactor _ (by simp),
      natDegree_prod_linFactor _ (by simp), Nat.card_Icc, Nat.card_Icc]; omega
  have hp_deg : (pNum k - 1).natDegree ≤ k - 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    rw [pNum]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [div1Pair]; refine Polynomial.natDegree_mul_le.trans ?_
          rw [natDegree_prod_linFactor _ (by simp [Finset.mem_erase]),
            natDegree_prod_linFactor _ (by simp), Finset.card_erase_of_mem hr, Nat.card_Icc,
            Nat.card_Icc]; omega))
    · exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [div2Pair]; refine Polynomial.natDegree_mul_le.trans ?_
          rw [natDegree_prod_linFactor _ (by simp [Finset.mem_erase]),
            natDegree_prod_linFactor _ (by simp [Finset.mem_erase]),
            Finset.card_erase_of_mem (Finset.Icc_subset_Icc_right (by omega) hr),
            Finset.card_erase_of_mem hr, Nat.card_Icc, Nat.card_Icc]; omega))
  by_contra hne
  obtain ⟨g, hg⟩ := hdvd_q
  have hsub_ne : pNum k - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hg_ne : g ≠ 0 := fun h0 ↦ hsub_ne (by rw [h0, mul_zero] at hg; exact hg)
  have hq_ne : prodPair linFactor k ≠ 0 := fun h0 ↦ hsub_ne (by rw [h0, zero_mul] at hg; exact hg)
  have hdeg := congrArg Polynomial.natDegree hg
  rw [Polynomial.natDegree_mul hq_ne hg_ne, hq_deg] at hdeg; omega

/-! ### Pointwise partial fractions, power series, boundary values, and finite explicit formula -/

/-- Pointwise rational partial-fraction identity for `P_k(x)` (`k ≥ 2`). -/
theorem colOgfCore_eq_partialFraction {k : ℕ} (hk : 2 ≤ k) {x : ℚ}
    (hx : ∀ r ∈ Finset.Icc 1 (k / 2), 1 - 2 * (r : ℚ) * x ≠ 0) :
    colOgfCore k x =
      ∑ j ∈ Finset.Icc 1 (k / 2), cCoeff k j / (1 - 2 * (j : ℚ) * x) +
        ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), dCoeff k j / (1 - 2 * (j : ℚ) * x) ^ 2 := by
  have hq_eval : (prodPair linFactor k).eval x =
      ∏ j ∈ Finset.Icc 1 k, (1 - 2 * ((j / 2 : ℕ) : ℚ) * x) := by
    rw [prodPair, ← prod_Icc_weight_eq linFactor linFactor_zero, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ eval_linFactor (j / 2) x
  have hq_ne : (prodPair linFactor k).eval x ≠ 0 := by
    rw [prodPair, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by rw [eval_linFactor]; exact hx j hj)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        rw [eval_linFactor]; exact hx j (Finset.Icc_subset_Icc_right (by omega) hj))
  have hp := congrArg (fun p : Polynomial ℚ ↦ p.eval x / (prodPair linFactor k).eval x)
    (pNum_eq_one hk)
  rw [Polynomial.eval_one, one_div, ← show colOgfCore k x = ((prodPair linFactor k).eval x)⁻¹ by
    rw [colOgfCore_def, hq_eval, Finset.prod_inv_distrib]] at hp
  rw [← hp, pNum, Polynomial.eval_add, eval_finset_sum, eval_finset_sum, add_div,
    Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hq1 := congrArg (fun p : Polynomial ℚ ↦ p.eval x) (mul_div1Pair linFactor hj)
    rw [Polynomial.eval_mul, eval_linFactor] at hq1
    have hqd1 : (div1Pair linFactor k j).eval x ≠ 0 := fun h0 ↦ hq_ne (by rw [← hq1, h0, mul_zero])
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← hq1]; field_simp [hx j hj, hqd1]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hq2 := congrArg (fun p : Polynomial ℚ ↦ p.eval x) (sq_mul_div2Pair linFactor hj)
    rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_linFactor] at hq2
    have hqd2 : (div2Pair linFactor k j).eval x ≠ 0 := fun h0 ↦ hq_ne (by rw [← hq2, h0, mul_zero])
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← hq2]
    field_simp [hx j (Finset.Icc_subset_Icc_right (by omega) hj), hqd2]

/-- Pointwise rational partial-fraction identity for `A_k(x) = x^k * P_k(x)` (`k ≥ 2`). -/
theorem colOgfEval_eq_partialFraction {k : ℕ} (hk : 2 ≤ k) {x : ℚ}
    (hx : ∀ r ∈ Finset.Icc 1 (k / 2), 1 - 2 * (r : ℚ) * x ≠ 0) : colOgfEval k x = x ^ k *
      (∑ j ∈ Finset.Icc 1 (k / 2), cCoeff k j / (1 - 2 * (j : ℚ) * x) +
        ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), dCoeff k j / (1 - 2 * (j : ℚ) * x) ^ 2) := by
  rw [colOgfEval_def, colOgfCore_eq_partialFraction hk hx]

private lemma inv_eq_of_mul_eq_one_ps {f g : PowerSeries ℚ}
    (hconst : PowerSeries.constantCoeff f ≠ 0) (hmul : f * g = 1) : f⁻¹ = g :=
  ((PowerSeries.eq_inv_iff_mul_eq_one hconst).mpr (by rw [mul_comm, hmul])).symm

private lemma inv_sq_ps {f g : PowerSeries ℚ} (hconst : PowerSeries.constantCoeff f ≠ 0)
    (hf : f⁻¹ = g) : (f ^ 2)⁻¹ = g * g := by
  refine inv_eq_of_mul_eq_one_ps (by rw [sq, map_mul]; exact mul_ne_zero hconst hconst) ?_
  calc f ^ 2 * (g * g) = (f * g) * (f * g) := by ring
    _ = 1 := by rw [← hf, PowerSeries.mul_inv_cancel f hconst, one_mul]

private lemma mul_inv_eq_of_mul_eq_ps {d q Q g : PowerSeries ℚ}
    (hQ : PowerSeries.constantCoeff Q ≠ 0) (hdq : d * q = Q) (hdg : d * g = 1) :
    q * Q⁻¹ = g := calc
  q * Q⁻¹ = q * (d * g) * Q⁻¹ := by rw [hdg, mul_one]
  _ = (d * q) * g * Q⁻¹ := by ring
  _ = (Q * Q⁻¹) * g := by rw [hdq]; ring
  _ = g := by rw [PowerSeries.mul_inv_cancel Q hQ, one_mul]

private theorem inv_one_sub_C_mul_X (a : ℚ) :
    ((1 : PowerSeries ℚ) - PowerSeries.C a * PowerSeries.X)⁻¹ = PowerSeries.mk fun i ↦ a ^ i := by
  refine inv_eq_of_mul_eq_one_ps (by simp) ?_; ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), _root_.pow_succ']; ring

private theorem inv_one_sub_C_mul_X_sq (a : ℚ) :
    (((1 : PowerSeries ℚ) - PowerSeries.C a * PowerSeries.X) ^ 2)⁻¹ =
      PowerSeries.mk fun i ↦ ((i + 1 : ℕ) : ℚ) * a ^ i := by
  rw [inv_sq_ps (by simp) (inv_one_sub_C_mul_X a)]; ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem linFactor_toPowerSeries (i : ℕ) :
    (linFactor i : PowerSeries ℚ) =
      (1 : PowerSeries ℚ) - PowerSeries.C (2 * (i : ℚ)) * PowerSeries.X := by
  rw [linFactor]; simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X]

private theorem qPoly_toPowerSeries (k : ℕ) :
    (prodPair linFactor k : PowerSeries ℚ) =
      ∏ j ∈ Finset.Icc 1 k, ((1 : PowerSeries ℚ) - ((2 * (j / 2) : ℕ) : ℚ) • PowerSeries.X) := by
  rw [prodPair, ← prod_Icc_weight_eq linFactor linFactor_zero,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Polynomial.coeToPowerSeries.ringHom_apply, linFactor_toPowerSeries,
      PowerSeries.smul_eq_C_mul]; push_cast; rfl

/-- Formal power series partial-fraction identity for the inverse of the column generating
function denominator over `ℚ` (`k ≥ 2`). -/
theorem inv_prod_one_sub_smul_X_eq_partialFraction {k : ℕ} (hk : 2 ≤ k) :
    (∏ j ∈ Finset.Icc 1 k,
        ((1 : PowerSeries ℚ) - ((2 * (j / 2) : ℕ) : ℚ) • PowerSeries.X))⁻¹ =
      ∑ j ∈ Finset.Icc 1 (k / 2), PowerSeries.C (cCoeff k j) *
          ((1 : PowerSeries ℚ) - PowerSeries.C (2 * (j : ℚ)) * PowerSeries.X)⁻¹ +
        ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), PowerSeries.C (dCoeff k j) *
          (((1 : PowerSeries ℚ) - PowerSeries.C (2 * (j : ℚ)) * PowerSeries.X) ^ 2)⁻¹ := by
  rw [← qPoly_toPowerSeries]
  have hconst : PowerSeries.constantCoeff (prodPair linFactor k : PowerSeries ℚ) ≠ 0 := by
    rw [qPoly_toPowerSeries]; simp [map_prod]
  have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) (pNum_eq_one hk)
  rw [map_one] at hps
  have hinv := congrArg ((prodPair linFactor k : PowerSeries ℚ)⁻¹ * ·) hps
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hinv; rw [mul_one, mul_comm] at hinv
  rw [← hinv, pNum, Polynomial.coe_add, ← Polynomial.coeToPowerSeries.ringHom_apply,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum, add_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmul : (linFactor j : PowerSeries ℚ) * (div1Pair linFactor k j : PowerSeries ℚ) =
        (prodPair linFactor k : PowerSeries ℚ) := by
      rw [← Polynomial.coe_mul, mul_div1Pair linFactor hj]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc,
      mul_inv_eq_of_mul_eq_ps hconst hmul
        (PowerSeries.mul_inv_cancel _ (by rw [linFactor_toPowerSeries]; simp)),
      linFactor_toPowerSeries]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmul : ((linFactor j : PowerSeries ℚ) ^ 2) * (div2Pair linFactor k j : PowerSeries ℚ) =
        (prodPair linFactor k : PowerSeries ℚ) := by
      rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, sq_mul_div2Pair linFactor hj]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc,
      mul_inv_eq_of_mul_eq_ps hconst hmul
        (PowerSeries.mul_inv_cancel _ (by rw [linFactor_toPowerSeries]; simp)),
      linFactor_toPowerSeries]

/-- Formal power series partial-fraction identity for `columnOgfSeries 2 k` over `ℚ` (`k ≥ 2`). -/
theorem columnOgfSeries_two_eq_partialFraction {k : ℕ} (hk : 2 ≤ k) :
    (columnOgfSeries 2 k : PowerSeries ℚ) = PowerSeries.X ^ k *
      (∑ j ∈ Finset.Icc 1 (k / 2), PowerSeries.C (cCoeff k j) *
          ((1 : PowerSeries ℚ) - PowerSeries.C (2 * (j : ℚ)) * PowerSeries.X)⁻¹ +
        ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), PowerSeries.C (dCoeff k j) *
          (((1 : PowerSeries ℚ) - PowerSeries.C (2 * (j : ℚ)) * PowerSeries.X) ^ 2)⁻¹) := by
  rw [columnOgfSeries_eq_X_pow_mul_inv, inv_prod_one_sub_smul_X_eq_partialFraction hk]

private theorem mStirlingSecond_two_eq_explicitFormulaEval_of_le {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) : (mStirlingSecond 2 n k : ℚ) = explicitFormulaEval n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
  have hcoeff := congrArg (PowerSeries.coeff (k + m)) (columnOgfSeries_two_eq_partialFraction hk)
  rw [coeff_columnOgfSeries, PowerSeries.coeff_X_pow_mul'] at hcoeff
  simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left] at hcoeff
  rw [hcoeff, map_add, map_sum, map_sum, explicitFormulaEval_def,
    show ((k + m : ℕ) : ℤ) - (k : ℤ) = (m : ℤ) by omega,
    show ((k + m : ℕ) : ℚ) - (k : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; ring, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inv_one_sub_C_mul_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, zpow_natCast]; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inv_one_sub_C_mul_X_sq, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, zpow_natCast]; ring

/-! ### Reversed-polynomial Laurent identities (`2 ≤ n < k` and boundary `n = 1, 0`) -/

private noncomputable def revLinFactor (i : ℕ) : Polynomial ℚ :=
  Polynomial.X - Polynomial.C (2 * (i : ℚ))

private theorem prod_linFactor_eval_inv_mul {S : Finset ℕ} {y : ℚ} (hy : y ≠ 0) :
    y ^ #S * ∏ i ∈ S, (linFactor i).eval y⁻¹ = ∏ i ∈ S, (revLinFactor i).eval y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hlin : y * (linFactor a).eval y⁻¹ = (revLinFactor a).eval y := by
      rw [linFactor, revLinFactor]; simp; field_simp [hy]
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      _root_.pow_succ']
    calc (y * y ^ #S) * ((linFactor a).eval y⁻¹ * ∏ i ∈ S, (linFactor i).eval y⁻¹)
        = (y * (linFactor a).eval y⁻¹) * (y ^ #S * ∏ i ∈ S, (linFactor i).eval y⁻¹) := by ring
      _ = _ := by rw [hlin, ih]

private theorem mul_eval_inv_div1Pair {k r : ℕ} (hr : r ∈ Finset.Icc 1 (k / 2)) {y : ℚ}
    (hy : y ≠ 0) :
    y ^ (k - 1) * (div1Pair linFactor k r).eval y⁻¹ = y * (div1Pair revLinFactor k r).eval y := by
  have hr' := Finset.mem_Icc.mp hr
  have hcard : #((Finset.Icc 1 (k / 2)).erase r) + #(Finset.Icc 1 ((k - 1) / 2)) + 1 = k - 1 := by
    rw [Finset.card_erase_of_mem hr, Nat.card_Icc, Nat.card_Icc]; omega
  rw [div1Pair, div1Pair, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
    show y ^ (k - 1) = y * (y ^ #((Finset.Icc 1 (k / 2)).erase r) *
      y ^ #(Finset.Icc 1 ((k - 1) / 2))) by rw [← pow_add, mul_comm y, ← pow_succ, hcard],
    ← prod_linFactor_eval_inv_mul hy, ← prod_linFactor_eval_inv_mul hy]; ring

private theorem mul_eval_inv_div2Pair {k r : ℕ} (hr : r ∈ Finset.Icc 1 ((k - 1) / 2)) {y : ℚ}
    (hy : y ≠ 0) :
    y ^ (k - 1) * (div2Pair linFactor k r).eval y⁻¹ =
      y ^ 2 * (div2Pair revLinFactor k r).eval y := by
  have hr' := Finset.mem_Icc.mp hr
  have hcard : #((Finset.Icc 1 (k / 2)).erase r) +
      #((Finset.Icc 1 ((k - 1) / 2)).erase r) + 2 = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.Icc_subset_Icc_right (by omega) hr),
      Finset.card_erase_of_mem hr, Nat.card_Icc, Nat.card_Icc]; omega
  rw [div2Pair, div2Pair, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
    show y ^ (k - 1) = y ^ 2 * (y ^ #((Finset.Icc 1 (k / 2)).erase r) *
      y ^ #((Finset.Icc 1 ((k - 1) / 2)).erase r)) by
      rw [← pow_add, mul_comm (y ^ 2), ← pow_add, hcard],
    ← prod_linFactor_eval_inv_mul hy, ← prod_linFactor_eval_inv_mul hy]; ring

private theorem qRevPoly_identity {k : ℕ} (hk : 2 ≤ k) :
    (Polynomial.X : Polynomial ℚ) ^ (k - 1) =
      ∑ r ∈ Finset.Icc 1 (k / 2), Polynomial.C (cCoeff k r) * Polynomial.X *
          div1Pair revLinFactor k r +
        ∑ r ∈ Finset.Icc 1 ((k - 1) / 2),
          Polynomial.C (dCoeff k r) * Polynomial.X ^ 2 * div2Pair revLinFactor k r := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hsub : {y : ℚ | y ≠ 0} ⊆ {y : ℚ | ((Polynomial.X : Polynomial ℚ) ^ (k - 1)).eval y =
      (∑ r ∈ Finset.Icc 1 (k / 2), Polynomial.C (cCoeff k r) * Polynomial.X *
          div1Pair revLinFactor k r +
        ∑ r ∈ Finset.Icc 1 ((k - 1) / 2),
          Polynomial.C (dCoeff k r) * Polynomial.X ^ 2 * div2Pair revLinFactor k r).eval y} := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢
    have hp := congrArg (fun p : Polynomial ℚ ↦ y ^ (k - 1) * p.eval y⁻¹) (pNum_eq_one hk)
    rw [Polynomial.eval_one, mul_one] at hp
    rw [Polynomial.eval_pow, Polynomial.eval_X, ← hp, pNum, Polynomial.eval_add, eval_finset_sum,
      eval_finset_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Polynomial.eval_add,
      eval_finset_sum, eval_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_left_comm (y ^ (k - 1)), mul_eval_inv_div1Pair hr hy]; ring
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [mul_left_comm (y ^ (k - 1)), mul_eval_inv_div2Pair hr hy]; ring
  exact Set.Infinite.mono hsub (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ))
    (fun a b h ↦ by have h1 : (a + 1 : ℕ) = (b + 1 : ℕ) := Nat.cast_injective h; omega)
    (fun n ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))

private theorem revLinFactor_toPowerSeries (i : ℕ) :
    (revLinFactor i : PowerSeries ℚ) = PowerSeries.X - PowerSeries.C (2 * (i : ℚ)) := by
  rw [revLinFactor]; simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
private theorem prod_revLinFactor_toPowerSeries (M : ℕ) :
    ((∏ i ∈ Finset.Icc 1 M, revLinFactor i : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ i ∈ Finset.Icc 1 M, (revLinFactor i : PowerSeries ℚ) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; rfl
private theorem coeff_zero_prod_revLinFactor (M : ℕ) :
    PowerSeries.coeff 0 (∏ i ∈ Finset.Icc 1 M, (revLinFactor i : PowerSeries ℚ)) =
      (-1 : ℚ) ^ M * (2 : ℚ) ^ M * ((M ! : ℕ) : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ M + 1),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih, revLinFactor_toPowerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, zero_sub, pow_succ, pow_succ, Nat.factorial_succ]
    push_cast; ring
private theorem coeff_one_prod_revLinFactor (M : ℕ) :
    PowerSeries.coeff 1 (∏ i ∈ Finset.Icc 1 M, (revLinFactor i : PowerSeries ℚ)) =
      -(PowerSeries.coeff 0 (∏ i ∈ Finset.Icc 1 M, (revLinFactor i : PowerSeries ℚ))) *
        (harmonic M / 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hc0 : PowerSeries.coeff 0 (revLinFactor (M + 1) : PowerSeries ℚ) =
        -(2 * ((M + 1 : ℕ) : ℚ)) := by
      rw [revLinFactor_toPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
        PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
    have hc1 : PowerSeries.coeff 1 (revLinFactor (M + 1) : PowerSeries ℚ) = 1 := by
      rw [revLinFactor_toPowerSeries, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
    have hm1 : ((M + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ M + 1), PowerSeries.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)]
    dsimp only; rw [hc1, ih]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, harmonic_succ]
    push_cast; field_simp [hm1]; ring
private theorem constantCoeff_qRevPoly {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (prodPair revLinFactor k : PowerSeries ℚ) =
      (-1 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (k - 1) * (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℚ) := by
  rw [prodPair, Polynomial.coe_mul, map_mul, prod_revLinFactor_toPowerSeries,
    prod_revLinFactor_toPowerSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_prod_revLinFactor,
    coeff_zero_prod_revLinFactor]
  have hab : k / 2 + (k - 1) / 2 = k - 1 := by omega
  push_cast
  calc (-1 : ℚ) ^ (k / 2) * 2 ^ (k / 2) * (k / 2)! *
        ((-1 : ℚ) ^ ((k - 1) / 2) * 2 ^ ((k - 1) / 2) * ((k - 1) / 2)!)
      = ((-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((k - 1) / 2)) *
          ((2 : ℚ) ^ (k / 2) * 2 ^ ((k - 1) / 2)) * ((k / 2)! * ((k - 1) / 2)!) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, hab]
private theorem constantCoeff_qRevPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (prodPair revLinFactor k : PowerSeries ℚ) ≠ 0 := by
  rw [constantCoeff_qRevPoly hk]; positivity
private theorem coeff_one_qRevPoly_inv {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff 1 (prodPair revLinFactor k : PowerSeries ℚ)⁻¹ =
      (harmonic (k / 2) + harmonic ((k - 1) / 2)) /
        (2 * PowerSeries.constantCoeff (prodPair revLinFactor k : PowerSeries ℚ)) := by
  have hconst := constantCoeff_qRevPoly_ne_zero hk
  have h1 := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel _ hconst)
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide)] at h1; dsimp only at h1
  rw [PowerSeries.coeff_one, ite_eq_right (by omega : (1 : ℕ) ≠ 0),
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv] at h1
  have hq1 : PowerSeries.coeff 1 (prodPair revLinFactor k : PowerSeries ℚ) =
      -PowerSeries.constantCoeff (prodPair revLinFactor k : PowerSeries ℚ) *
        ((harmonic (k / 2) + harmonic ((k - 1) / 2)) / 2) := by
    rw [prodPair, Polynomial.coe_mul, PowerSeries.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)]
    dsimp only
    rw [prod_revLinFactor_toPowerSeries, prod_revLinFactor_toPowerSeries,
      coeff_one_prod_revLinFactor, coeff_one_prod_revLinFactor,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]; ring
  rw [hq1] at h1; field_simp [hconst] at h1 ⊢; linarith
private theorem inv_X_sub_C {a : ℚ} (ha : a ≠ 0) :
    (PowerSeries.X - PowerSeries.C a)⁻¹ = PowerSeries.mk fun s ↦ -(a⁻¹ ^ (s + 1)) := by
  refine inv_eq_of_mul_eq_one_ps (by simp [ha]) ?_; ext n
  cases n with
  | zero => simp [sub_mul, ha]
  | succ n =>
    rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    simp only [pow_succ]; field_simp [ha]; ring
private theorem inv_X_sub_C_sq {a : ℚ} (ha : a ≠ 0) :
    ((PowerSeries.X - PowerSeries.C a) ^ 2)⁻¹ =
      PowerSeries.mk fun s ↦ ((s + 1 : ℕ) : ℚ) * a⁻¹ ^ (s + 2) := by
  rw [inv_sq_ps (by simp [ha]) (inv_X_sub_C ha)]; ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, neg_mul_neg, ← pow_add,
        show k + 1 + (n - k + 1) = n + 2 by have := Finset.mem_range.mp hk; omega],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem explicitFormulaEval_eq_neg_coeff_laurent {k s : ℕ} (hk : 2 ≤ k) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) :
    explicitFormulaEval (k - s) k = -PowerSeries.coeff s
      (PowerSeries.X ^ (k - 1) * (prodPair revLinFactor k : PowerSeries ℚ)⁻¹) := by
  have hconst := constantCoeff_qRevPoly_ne_zero (by omega : 1 ≤ k)
  have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) (qRevPoly_identity hk)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X,
    map_add, map_sum, map_sum] at hps
  have hinv := congrArg (· * (prodPair revLinFactor k : PowerSeries ℚ)⁻¹) hps
  rw [add_mul, Finset.sum_mul, Finset.sum_mul] at hinv
  have hcoeff := congrArg (PowerSeries.coeff s) hinv
  rw [map_add, map_sum, map_sum] at hcoeff
  have hterm1 : ∀ r ∈ Finset.Icc 1 (k / 2), PowerSeries.coeff s
      ((Polynomial.coeToPowerSeries.ringHom
        (Polynomial.C (cCoeff k r) * Polynomial.X * div1Pair revLinFactor k r)) *
        (prodPair revLinFactor k : PowerSeries ℚ)⁻¹) = -((2 * (r : ℚ)) ^ (-(s : ℤ)) * cCoeff k r) :=
    fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have h2r0 : (2 * (r : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have hmul : (revLinFactor r : PowerSeries ℚ) * (div1Pair revLinFactor k r : PowerSeries ℚ) =
          (prodPair revLinFactor k : PowerSeries ℚ) := by
        rw [← Polynomial.coe_mul, mul_div1Pair revLinFactor hr]
      have hdiv := mul_inv_eq_of_mul_eq_ps hconst hmul
        (PowerSeries.mul_inv_cancel _ (by rw [revLinFactor_toPowerSeries]; simp [h2r0]))
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs1
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, mul_assoc, mul_assoc, hdiv, revLinFactor_toPowerSeries,
        inv_X_sub_C h2r0, PowerSeries.coeff_C_mul, add_comm 1 s', PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, zpow_neg, zpow_natCast, inv_pow]; ring
  have hterm2 : ∀ r ∈ Finset.Icc 1 ((k - 1) / 2), PowerSeries.coeff s
      ((Polynomial.coeToPowerSeries.ringHom
        (Polynomial.C (dCoeff k r) * Polynomial.X ^ 2 * div2Pair revLinFactor k r)) *
        (prodPair revLinFactor k : PowerSeries ℚ)⁻¹) =
      ((s : ℚ) - 1) * ((2 * (r : ℚ)) ^ (-(s : ℤ)) * dCoeff k r) := fun r hr ↦ by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have h2r0 : (2 * (r : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hmul : ((revLinFactor r : PowerSeries ℚ) ^ 2) *
        (div2Pair revLinFactor k r : PowerSeries ℚ) =
        (prodPair revLinFactor k : PowerSeries ℚ) := by
      rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, sq_mul_div2Pair revLinFactor hr]
    have hdiv := mul_inv_eq_of_mul_eq_ps hconst hmul
      (PowerSeries.mul_inv_cancel _ (by rw [revLinFactor_toPowerSeries]; simp [h2r0]))
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, mul_assoc, hdiv,
      revLinFactor_toPowerSeries, inv_X_sub_C_sq h2r0, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    by_cases hs2 : 2 ≤ s
    · rw [ite_eq_left hs2, PowerSeries.coeff_mk, zpow_neg, zpow_natCast, inv_pow,
        show s - 2 + 1 = s - 1 by omega, show s - 2 + 2 = s by omega, Nat.cast_sub hs1]
      push_cast; ring
    · rw [show s = 1 by omega, ite_eq_right (by omega : ¬ 2 ≤ 1)]; norm_num
  rw [Finset.sum_congr rfl hterm1, Finset.sum_neg_distrib, Finset.sum_congr rfl hterm2,
    ← Finset.mul_sum] at hcoeff
  rw [explicitFormulaEval_def, hcoeff, show ((k - s : ℕ) : ℤ) - (k : ℤ) = -(s : ℤ) by omega,
    show ((k - s : ℕ) : ℚ) - (k : ℚ) + 1 = -((s : ℚ) - 1) by rw [Nat.cast_sub hsk]; ring]; ring

/-- Vanishing of the explicit partial-fraction evaluation in the upper triangle `2 ≤ n < k`. -/
theorem explicitFormulaEval_eq_zero_of_lt {n k : ℕ} (hn : 2 ≤ n) (hnk : n < k) :
    explicitFormulaEval n k = 0 := by
  have h := explicitFormulaEval_eq_neg_coeff_laurent (by omega : 2 ≤ k)
    (by omega : 1 ≤ k - n) (Nat.sub_le k n)
  rw [show k - (k - n) = n by omega, PowerSeries.coeff_X_pow_mul'] at h
  rw [h, ite_eq_right (by omega : ¬ k - 1 ≤ k - n), neg_zero]

/-- Boundary evaluation `F_k(1) = (-1)^k / (2^(k-1) ⌊k/2⌋! ⌊(k-1)/2⌋!)` for `k ≥ 2`. -/
theorem explicitFormulaEval_one {k : ℕ} (hk : 2 ≤ k) :
    explicitFormulaEval 1 k =
      (-1 : ℚ) ^ k / (2 ^ (k - 1) * (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℚ)) := by
  have h := explicitFormulaEval_eq_neg_coeff_laurent hk (by omega : 1 ≤ k - 1) (Nat.sub_le k 1)
  rw [show k - (k - 1) = 1 by omega, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl (k - 1)),
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    constantCoeff_qRevPoly (by omega)] at h
  have hpow : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
    (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
  rw [h, hpow]; field_simp; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Boundary evaluation
`F_k(0) = (-1)^k (H_{⌊k/2⌋} + H_{⌊(k-1)/2⌋}) / (2^k ⌊k/2⌋! ⌊(k-1)/2⌋!)` for `k ≥ 2`. -/
theorem explicitFormulaEval_zero {k : ℕ} (hk : 2 ≤ k) :
    explicitFormulaEval 0 k = (-1 : ℚ) ^ k * (harmonic (k / 2) + harmonic ((k - 1) / 2)) /
      (2 ^ k * (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℚ)) := by
  have hs1 : 1 ≤ k := by omega
  have h := explicitFormulaEval_eq_neg_coeff_laurent hk hs1 (le_refl k)
  rw [Nat.sub_self, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k - 1 ≤ k),
    show k - (k - 1) = 1 by omega, coeff_one_qRevPoly_inv hs1, constantCoeff_qRevPoly hs1] at h
  have hsq : ((-1 : ℚ) ^ (k - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hden0 : (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℚ) ≠ 0 := by positivity
  rw [h, show (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) by
      (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring,
    show (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) by
      (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring]
  field_simp [hden0]; rw [hsq]; ring

/-- **Finite Explicit Formula** for the Bessel--Stirling numbers of the second kind:
for all `n ≥ 2` and `k ≥ 2`, `(mStirlingSecond 2 n k : ℚ) = explicitFormulaEval n k`. -/
theorem mStirlingSecond_two_eq_explicitFormulaEval (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (mStirlingSecond 2 n k : ℚ) = explicitFormulaEval n k := by
  rcases le_or_gt k n with hkn | hnk
  · exact mStirlingSecond_two_eq_explicitFormulaEval_of_le hk hkn
  · rw [mStirlingSecond_eq_zero_of_lt hnk, explicitFormulaEval_eq_zero_of_lt hn hnk]; rfl

/-! ### Unified Gamma/digamma limit representation -/

noncomputable section RealLimits

/-- The digamma combination `Ψ_k(t) = 2 ψ(t) - ψ(⌊k/2⌋ - t + 1) - ψ(⌊(k-1)/2⌋ - t + 1)`. -/
def psiK (k : ℕ) (t : ℝ) : ℝ :=
  2 * Real.digamma t - Real.digamma ((⌊(k : ℝ) / 2⌋ : ℝ) - t + 1) -
    Real.digamma ((⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1)

/-- Definitional unfolding of `psiK`. -/
theorem psiK_def (k : ℕ) (t : ℝ) :
    psiK k t = 2 * Real.digamma t - Real.digamma ((⌊(k : ℝ) / 2⌋ : ℝ) - t + 1) -
      Real.digamma ((⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1) := rfl

/-- The unified limit integrand whose limits at `t → j` (`0 ≤ j ≤ ⌊k/2⌋`) assemble into
`mStirlingSecond 2 n k` for all `n, k : ℕ`. -/
def limitIntegrand (n k : ℕ) (t : ℝ) : ℝ :=
  t ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - t * psiK k t) /
    (Real.Gamma (t + 1) ^ 2 * Real.Gamma ((⌊(k : ℝ) / 2⌋ : ℝ) - t + 1) *
      Real.Gamma ((⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1))

/-- Definitional unfolding of `limitIntegrand`. -/
theorem limitIntegrand_def (n k : ℕ) (t : ℝ) :
    limitIntegrand n k t = t ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - t * psiK k t) /
      (Real.Gamma (t + 1) ^ 2 * Real.Gamma ((⌊(k : ℝ) / 2⌋ : ℝ) - t + 1) *
        Real.Gamma ((⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1)) := rfl

/-- Explicit limit value `T_{n,k}(j)` of `limitIntegrand n k t` as `t → j` for
`0 ≤ j ≤ k / 2`. -/
def limitTerm (n k j : ℕ) : ℝ :=
  if k = 0 then if n = 0 then -1 else 0
  else if j = 0 then
    if n = 0 then ((harmonic (k / 2) + harmonic ((k - 1) / 2) : ℚ) : ℝ) /
      (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ)
    else if n = 1 then 1 / (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) else 0
  else if 2 * j < k then (j : ℝ) ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - (j : ℝ) *
      ((2 * harmonic (j - 1) - harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ)) /
      (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ))
  else if 2 * j = k then -((j : ℝ) ^ n) / ((j ! * j ! : ℕ) : ℝ) else 0

/-- Definitional unfolding of `limitTerm`. -/
theorem limitTerm_def (n k j : ℕ) :
    limitTerm n k j =
      if k = 0 then if n = 0 then -1 else 0
      else if j = 0 then
        if n = 0 then ((harmonic (k / 2) + harmonic ((k - 1) / 2) : ℚ) : ℝ) /
          (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ)
        else if n = 1 then 1 / (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) else 0
      else if 2 * j < k then (j : ℝ) ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - (j : ℝ) *
          ((2 * harmonic (j - 1) - harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ)) /
          (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ))
      else if 2 * j = k then -((j : ℝ) ^ n) / ((j ! * j ! : ℕ) : ℝ) else 0 := rfl

private theorem floor_natCast_div_two (k : ℕ) : ⌊(k : ℝ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]; constructor
  · have h : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    push_cast at h; linarith
  · have h : (k : ℝ) < ((2 * (k / 2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k < 2 * (k / 2 + 1))
    push_cast at h; linarith
private theorem floor_natCast_sub_one_div_two_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ⌊((k : ℝ) - 1) / 2⌋ = (((k - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Nat.add_sub_cancel]; push_cast; rw [add_sub_cancel_right]
  exact floor_natCast_div_two m
private theorem continuousAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
private theorem continuousAt_digamma_of_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.digamma x := by
  have hd := Real.differentiableAt_polygamma 0 fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [funext Real.polygamma_zero] at hd; exact hd.continuousAt
private theorem tendsto_Gamma_add_one {a : ℝ} (ha : 0 < a + 1) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1)) (𝓝 a) (𝓝 (Real.Gamma (a + 1))) :=
  (continuousAt_Gamma_of_pos ha).tendsto.comp (continuous_id.add continuous_const).continuousAt
private theorem tendsto_Gamma_sub_add_one {c a : ℝ} (h : 0 < c - a + 1) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (c - t + 1)) (𝓝 a) (𝓝 (Real.Gamma (c - a + 1))) :=
  (continuousAt_Gamma_of_pos h).tendsto.comp
    ((continuous_const.sub continuous_id).add continuous_const).continuousAt
private theorem tendsto_digamma_add_one {a : ℝ} (ha : 0 < a + 1) :
    Tendsto (fun t : ℝ ↦ Real.digamma (t + 1)) (𝓝 a) (𝓝 (Real.digamma (a + 1))) :=
  (continuousAt_digamma_of_pos ha).tendsto.comp (continuous_id.add continuous_const).continuousAt
private theorem tendsto_digamma_sub_add_one {c a : ℝ} (h : 0 < c - a + 1) :
    Tendsto (fun t : ℝ ↦ Real.digamma (c - t + 1)) (𝓝 a) (𝓝 (Real.digamma (c - a + 1))) :=
  (continuousAt_digamma_of_pos h).tendsto.comp
    ((continuous_const.sub continuous_id).add continuous_const).continuousAt
private theorem digamma_nat_add_one (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective; push_cast; rw [← Complex.digamma_ofReal]
  simpa using Complex.digamma_nat_add_one n
private theorem tendsto_Gamma_three {A B j : ℕ} (hA : j ≤ A) (hB : j ≤ B) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) ^ 2 * Real.Gamma ((A : ℝ) - t + 1) *
      Real.Gamma ((B : ℝ) - t + 1)) (𝓝 (j : ℝ))
      (𝓝 (((j ! * j ! * (A - j)! * (B - j)! : ℕ) : ℝ))) := by
  have hj : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1)) (𝓝 (j : ℝ)) (𝓝 ((j ! : ℕ) : ℝ)) := by
    simpa [Real.Gamma_nat_eq_factorial] using tendsto_Gamma_add_one (a := (j : ℝ)) (by positivity)
  have hAg : Tendsto (fun t : ℝ ↦ Real.Gamma ((A : ℝ) - t + 1)) (𝓝 (j : ℝ))
      (𝓝 (((A - j)! : ℕ) : ℝ)) := by
    have h : (A : ℝ) - (j : ℝ) + 1 = ((A - j : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hA]
    simpa [h, Real.Gamma_nat_eq_factorial] using tendsto_Gamma_sub_add_one (c := (A : ℝ))
      (a := (j : ℝ)) (by linarith [h, Nat.cast_nonneg (α := ℝ) (A - j)])
  have hBg : Tendsto (fun t : ℝ ↦ Real.Gamma ((B : ℝ) - t + 1)) (𝓝 (j : ℝ))
      (𝓝 (((B - j)! : ℕ) : ℝ)) := by
    have h : (B : ℝ) - (j : ℝ) + 1 = ((B - j : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hB]
    simpa [h, Real.Gamma_nat_eq_factorial] using tendsto_Gamma_sub_add_one (c := (B : ℝ))
      (a := (j : ℝ)) (by linarith [h, Nat.cast_nonneg (α := ℝ) (B - j)])
  convert ((hj.pow 2).mul hAg).mul hBg using 2; push_cast; ring
private theorem tendsto_digamma_sub_nat {M j : ℕ} (h : j ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.digamma ((M : ℝ) - t + 1)) (𝓝 (j : ℝ))
      (𝓝 ((harmonic (M - j) : ℝ) - Real.eulerMascheroniConstant)) := by
  have heq : (M : ℝ) - (j : ℝ) + 1 = ((M - j : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub h]
  simpa [heq, digamma_nat_add_one] using tendsto_digamma_sub_add_one (c := (M : ℝ))
    (a := (j : ℝ)) (by linarith [heq, Nat.cast_nonneg (α := ℝ) (M - j)])
private theorem ne_neg_nat_of_abs_pos_lt_one {y : ℝ} (hy0 : y ≠ 0) (hy1 : |y| < 1) (m : ℕ) :
    y ≠ -(m : ℝ) := by
  rcases m with _ | m
  · simpa using hy0
  · have := (abs_lt.mp hy1).1
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    linarith

private theorem tendsto_limitIntegrand_zero_zero (n : ℕ) :
    Tendsto (limitIntegrand n 0) (𝓝[≠] (0 : ℝ)) (𝓝 (limitTerm n 0 0)) := by
  rw [show limitTerm n 0 0 = if n = 0 then -1 else 0 by simp [limitTerm_def]]
  have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num))
  have hev : limitIntegrand n 0 =ᶠ[𝓝[≠] (0 : ℝ)] fun t ↦
      -(t ^ n * ((n : ℝ) + 1 - 2 * t * (Real.digamma (t + 1) - Real.digamma (1 - t))) /
        (Real.Gamma (t + 1) ^ 2 * Real.Gamma (1 - t) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, hball] with t ht0 ht_ball
    change t ≠ 0 at ht0; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
    have hreg_t := ne_neg_nat_of_abs_pos_lt_one ht0 (lt_trans ht_ball (by norm_num))
    have hreg_nt := ne_neg_nat_of_abs_pos_lt_one (neg_ne_zero.mpr ht0) (by rw [abs_neg]; linarith)
    have hGam1t : Real.Gamma (-t) = -Real.Gamma (1 - t) / t := by
      have h : Real.Gamma (1 - t) = (-t) * Real.Gamma (-t) := by
        simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr ht0)
      field_simp [ht0]; linarith
    have hdigt : Real.digamma t = Real.digamma (t + 1) - 1 / t := by
      linarith [Real.digamma_apply_add_one hreg_t]
    have hdig1t : Real.digamma (-t) = Real.digamma (1 - t) + 1 / t := by
      have h : Real.digamma (1 - t) = Real.digamma (-t) - 1 / t := by
        simpa [sub_eq_add_neg, add_comm, div_neg] using Real.digamma_apply_add_one hreg_nt
      linarith
    rw [limitIntegrand_def, psiK_def, Nat.cast_zero,
      show ⌊(0 : ℝ) / 2⌋ = 0 by norm_num, show ⌊((0 : ℝ) - 1) / 2⌋ = -1 by norm_num,
      show ((0 : ℤ) : ℝ) - t + 1 = 1 - t by norm_num; ring,
      show ((-1 : ℤ) : ℝ) - t + 1 = -t by norm_num; ring, hdigt, hdig1t, hGam1t]
    have hnum_eq : t ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - t * (2 * (Real.digamma (t + 1) - 1 / t) -
        Real.digamma (1 - t) - (Real.digamma (1 - t) + 1 / t))) =
        (t ^ ((n : ℤ) - 1) * t) / t *
          ((n : ℝ) + 1 - 2 * t * (Real.digamma (t + 1) - Real.digamma (1 - t))) := by
      field_simp [ht0]; ring
    rw [hnum_eq, ← zpow_add_one₀ ht0, sub_add_cancel, zpow_natCast]; field_simp [ht0]
  refine Tendsto.congr' hev.symm (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have htpow : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝 (0 : ℝ)) (𝓝 (if n = 0 then (1 : ℝ) else 0)) := by
    cases n with
    | zero => simp
    | succ m => simpa using (continuous_pow (m + 1)).continuousAt.tendsto (x := (0 : ℝ))
  have hdig1 : Tendsto (fun t : ℝ ↦ Real.digamma (t + 1)) (𝓝 (0 : ℝ)) (𝓝 (Real.digamma 1)) := by
    simpa using tendsto_digamma_add_one (a := 0) (by norm_num)
  have hdig2 : Tendsto (fun t : ℝ ↦ Real.digamma (1 - t)) (𝓝 (0 : ℝ)) (𝓝 (Real.digamma 1)) := by
    simpa [Function.comp_def] using
      (continuousAt_digamma_of_pos (by norm_num : (0 : ℝ) < 1 - 0)).tendsto.comp
        (continuous_const.sub continuous_id).continuousAt
  have hgam1 : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1)) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa [Real.Gamma_one] using tendsto_Gamma_add_one (a := 0) (by norm_num)
  have hgam2 : Tendsto (fun t : ℝ ↦ Real.Gamma (1 - t)) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa [Real.Gamma_one, Function.comp_def] using
      (continuousAt_Gamma_of_pos (by norm_num : (0 : ℝ) < 1 - 0)).tendsto.comp
        (continuous_const.sub continuous_id).continuousAt
  have hnum := htpow.mul ((tendsto_const_nhds (x := (n : ℝ) + 1)).sub
    (((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_id).mul (hdig1.sub hdig2)))
  have hden : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) ^ 2 * Real.Gamma (1 - t) ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 1) := by simpa using (hgam1.pow 2).mul (hgam2.pow 2)
  have hdiv := (hnum.div hden one_ne_zero).neg
  have hlim : -((if n = 0 then (1 : ℝ) else 0) * ((n : ℝ) + 1 - 2 * 0 *
      (Real.digamma 1 - Real.digamma 1)) / 1) = if n = 0 then -1 else 0 := by
    split_ifs with hn <;> simp [hn]
  rw [hlim] at hdiv; exact hdiv.congr fun t ↦ by simp

private theorem tendsto_limitIntegrand_pos_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Tendsto (limitIntegrand n k) (𝓝[≠] (0 : ℝ)) (𝓝 (limitTerm n k 0)) := by
  have hk0 : k ≠ 0 := by omega
  set A : ℝ := ((k / 2 : ℕ) : ℝ); set B : ℝ := (((k - 1) / 2 : ℕ) : ℝ)
  have hflA : (⌊(k : ℝ) / 2⌋ : ℝ) = A := by rw [floor_natCast_div_two k]; norm_cast
  have hflB : (⌊((k : ℝ) - 1) / 2⌋ : ℝ) = B := by
    rw [floor_natCast_sub_one_div_two_of_pos hk]; norm_cast
  have hden : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) ^ 2 * Real.Gamma (A - t + 1) *
      Real.Gamma (B - t + 1)) (𝓝 (0 : ℝ)) (𝓝 (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ)) := by
    simpa [A, B] using tendsto_Gamma_three (Nat.zero_le (k / 2)) (Nat.zero_le ((k - 1) / 2))
  have hden0 : (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hdig_sum : Tendsto (fun t : ℝ ↦ Real.digamma (A - t + 1) + Real.digamma (B - t + 1) -
      2 * Real.digamma (t + 1)) (𝓝 (0 : ℝ))
      (𝓝 (((harmonic (k / 2) + harmonic ((k - 1) / 2) : ℚ) : ℝ))) := by
    have h := ((tendsto_digamma_sub_add_one (c := A) (a := 0) (by rw [sub_zero]; positivity)).add
      (tendsto_digamma_sub_add_one (c := B) (a := 0) (by rw [sub_zero]; positivity))).sub
      ((tendsto_digamma_add_one (a := 0) (by norm_num)).const_mul 2)
    simp only [sub_zero, zero_add] at h
    rw [digamma_nat_add_one, digamma_nat_add_one, Real.digamma_one] at h
    convert h using 2; push_cast; ring
  have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num))
  have hnum_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), limitIntegrand n k t =
      t ^ ((n : ℤ) - 1) * ((n : ℝ) + t * (Real.digamma (A - t + 1) + Real.digamma (B - t + 1) -
        2 * Real.digamma (t + 1))) /
        (Real.Gamma (t + 1) ^ 2 * Real.Gamma (A - t + 1) * Real.Gamma (B - t + 1)) := by
    filter_upwards [self_mem_nhdsWithin, hball] with t ht0 ht_ball
    change t ≠ 0 at ht0; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
    have hdig_t : Real.digamma t = Real.digamma (t + 1) - 1 / t := by
      linarith [Real.digamma_apply_add_one
        (ne_neg_nat_of_abs_pos_lt_one ht0 (lt_trans ht_ball (by norm_num)))]
    rw [limitIntegrand_def, psiK_def, hflA, hflB, hdig_t]; congr 1; congr 1; field_simp [ht0]; ring
  rcases n with _ | _ | m
  · rw [show limitTerm 0 k 0 = ((harmonic (k / 2) + harmonic ((k - 1) / 2) : ℚ) : ℝ) /
        (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) by simp [limitTerm_def, hk0]]
    refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [Pi.div_def] using hdig_sum.div hden hden0))
    filter_upwards [hnum_eq, self_mem_nhdsWithin] with t ht ht0
    change t ≠ 0 at ht0; rw [ht]
    simp only [Nat.cast_zero, zero_sub, zpow_neg, zpow_one, zero_add]; field_simp [ht0]
  · rw [show limitTerm 1 k 0 = 1 / (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) by
        simp [limitTerm_def, hk0]]
    have hnum_t : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t * (Real.digamma (A - t + 1) +
        Real.digamma (B - t + 1) - 2 * Real.digamma (t + 1))) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_id.mul hdig_sum)
    refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [Pi.div_def] using hnum_t.div hden hden0))
    filter_upwards [hnum_eq] with t ht; rw [ht]; simp
  · rw [show limitTerm (m + 1 + 1) k 0 = 0 by simp [limitTerm_def, hk0]]
    have htpow : Tendsto (fun t : ℝ ↦ t ^ (m + 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_pow (m + 1)).continuousAt.tendsto (x := (0 : ℝ))
    have hnum_t : Tendsto (fun t : ℝ ↦ t ^ (m + 1) * (((m + 1 + 1 : ℕ) : ℝ) + t *
        (Real.digamma (A - t + 1) + Real.digamma (B - t + 1) - 2 * Real.digamma (t + 1))))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using htpow.mul (tendsto_const_nhds.add (tendsto_id.mul hdig_sum))
    refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [Pi.div_def] using hnum_t.div hden hden0))
    filter_upwards [hnum_eq] with t ht
    rw [ht, show (((m + 1 + 1 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast; rfl

private theorem tendsto_limitIntegrand_even_top {k j n : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (heq : 2 * j = k) :
    Tendsto (limitIntegrand n k) (𝓝[≠] (j : ℝ)) (𝓝 (limitTerm n k j)) := by
  have hk0 : k ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  rw [show limitTerm n k j = -((j : ℝ) ^ n) / ((j ! * j ! : ℕ) : ℝ) by
      simp [limitTerm_def, hk0, hj0, heq]]
  have hflA : (⌊(k : ℝ) / 2⌋ : ℝ) = (j : ℝ) := by
    simp [floor_natCast_div_two k, show k / 2 = j by omega]
  have hflB : (⌊((k : ℝ) - 1) / 2⌋ : ℝ) = (j : ℝ) - 1 := by
    rw [floor_natCast_sub_one_div_two_of_pos (by omega), show (k - 1) / 2 = j - 1 by omega,
      Int.cast_natCast, Nat.cast_sub hj]; norm_cast
  have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have hball : Metric.ball (j : ℝ) (1 / 2) ∈ 𝓝[≠] (j : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (j : ℝ) (by norm_num))
  have hev : limitIntegrand n k =ᶠ[𝓝[≠] (j : ℝ)] fun t ↦ t ^ ((n : ℤ) - 1) *
      (((j : ℝ) - t) * ((n : ℝ) - 2 - t * (2 * Real.digamma t -
        2 * Real.digamma ((j : ℝ) - t + 1))) - t) /
      (Real.Gamma (t + 1) ^ 2 * Real.Gamma ((j : ℝ) - t + 1) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hball] with t htj ht_ball
    change t ≠ (j : ℝ) at htj; rw [Metric.mem_ball, Real.dist_eq] at ht_ball
    have heps0 : (j : ℝ) - t ≠ 0 := sub_ne_zero.mpr htj.symm
    have hreg := ne_neg_nat_of_abs_pos_lt_one heps0
      (by rw [abs_sub_comm]; exact lt_trans ht_ball (by norm_num))
    have hGam : Real.Gamma ((j : ℝ) - t) = Real.Gamma ((j : ℝ) - t + 1) / ((j : ℝ) - t) := by
      rw [Real.Gamma_add_one heps0]; field_simp [heps0]
    have hdig : Real.digamma ((j : ℝ) - t) =
        Real.digamma ((j : ℝ) - t + 1) - 1 / ((j : ℝ) - t) := by
      linarith [Real.digamma_apply_add_one hreg]
    rw [limitIntegrand_def, psiK_def, hflA,
      show (⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1 = (j : ℝ) - t by rw [hflB]; ring, hGam, hdig]
    field_simp [heps0]; ring
  refine Tendsto.congr' hev.symm (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have htpow := (continuousAt_zpow₀ (j : ℝ) ((n : ℤ) - 1) (Or.inl hjR)).tendsto
  have hdigt := (continuousAt_digamma_of_pos (by positivity : (0 : ℝ) < j)).tendsto
  have hdig1 : Tendsto (fun t : ℝ ↦ Real.digamma ((j : ℝ) - t + 1)) (𝓝 (j : ℝ))
      (𝓝 (Real.digamma 1)) := by
    simpa using tendsto_digamma_sub_add_one (c := (j : ℝ)) (a := (j : ℝ)) (by norm_num)
  have hlin : Tendsto (fun t : ℝ ↦ ((j : ℝ) - t) * ((n : ℝ) - 2 - t * (2 * Real.digamma t -
      2 * Real.digamma ((j : ℝ) - t + 1))) - t) (𝓝 (j : ℝ)) (𝓝 (-(j : ℝ))) := by
    have h1 : Tendsto (fun t : ℝ ↦ (j : ℝ) - t) (𝓝 (j : ℝ)) (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (j : ℝ)) (𝓝 (j : ℝ)) (𝓝 (j : ℝ))).sub
          tendsto_id
    simpa using (h1.mul ((tendsto_const_nhds (x := (n : ℝ) - 2)).sub
      (tendsto_id.mul ((hdigt.const_mul 2).sub (hdig1.const_mul 2))))).sub tendsto_id
  have hden : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) ^ 2 * Real.Gamma ((j : ℝ) - t + 1) ^ 2)
      (𝓝 (j : ℝ)) (𝓝 ((j ! * j ! : ℕ) : ℝ)) := by
    have hjg : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1)) (𝓝 (j : ℝ)) (𝓝 ((j ! : ℕ) : ℝ)) := by
      simpa [Real.Gamma_nat_eq_factorial] using tendsto_Gamma_add_one (a := (j : ℝ)) (by positivity)
    have h1g : Tendsto (fun t : ℝ ↦ Real.Gamma ((j : ℝ) - t + 1)) (𝓝 (j : ℝ)) (𝓝 1) := by
      simpa [Real.Gamma_one] using
        tendsto_Gamma_sub_add_one (c := (j : ℝ)) (a := (j : ℝ)) (by norm_num)
    convert (hjg.pow 2).mul (h1g.pow 2) using 2; push_cast; ring
  have hden0 : ((j ! * j ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_eq : (j : ℝ) ^ ((n : ℤ) - 1) * -(j : ℝ) = -((j : ℝ) ^ n) := by
    rw [mul_neg, ← zpow_add_one₀ hjR, sub_add_cancel, zpow_natCast]
  simpa [Pi.div_def, hpow_eq] using (htpow.mul hlin).div hden hden0

private theorem tendsto_limitIntegrand_interior {k j n : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (h2j : 2 * j < k) :
    Tendsto (limitIntegrand n k) (𝓝[≠] (j : ℝ)) (𝓝 (limitTerm n k j)) := by
  have hk0 : k ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  rw [show limitTerm n k j = (j : ℝ) ^ ((n : ℤ) - 1) * ((n : ℝ) - 2 - (j : ℝ) *
      ((2 * harmonic (j - 1) - harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ)) /
      (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ)) by
      simp [limitTerm_def, hk0, hj0, h2j]]
  have hjA : j ≤ k / 2 := by omega
  have hjB : j ≤ (k - 1) / 2 := by omega
  have hflA : (⌊(k : ℝ) / 2⌋ : ℝ) = ((k / 2 : ℕ) : ℝ) := by rw [floor_natCast_div_two k]; norm_cast
  have hflB : (⌊((k : ℝ) - 1) / 2⌋ : ℝ) = (((k - 1) / 2 : ℕ) : ℝ) := by
    rw [floor_natCast_sub_one_div_two_of_pos (by omega)]; norm_cast
  have hpsi : Tendsto (psiK k) (𝓝 (j : ℝ)) (𝓝 (((2 * harmonic (j - 1) - harmonic (k / 2 - j) -
      harmonic ((k - 1) / 2 - j) : ℚ) : ℝ))) := by
    have hdigt : Tendsto Real.digamma (𝓝 (j : ℝ))
        (𝓝 ((harmonic (j - 1) : ℝ) - Real.eulerMascheroniConstant)) := by
      have h := (continuousAt_digamma_of_pos (by positivity : (0 : ℝ) < j)).tendsto
      rwa [show Real.digamma (j : ℝ) = (harmonic (j - 1) : ℝ) - Real.eulerMascheroniConstant by
        rw [show (j : ℝ) = (((j - 1 : ℕ) : ℝ) + 1) by rw [Nat.cast_sub hj]; norm_num,
          digamma_nat_add_one]] at h
    have h := ((hdigt.const_mul 2).sub (tendsto_digamma_sub_nat hjA)).sub
      (tendsto_digamma_sub_nat hjB)
    rw [show 2 * ((harmonic (j - 1) : ℝ) - Real.eulerMascheroniConstant) -
        ((harmonic (k / 2 - j) : ℝ) - Real.eulerMascheroniConstant) -
        ((harmonic ((k - 1) / 2 - j) : ℝ) - Real.eulerMascheroniConstant) =
        ((2 * harmonic (j - 1) - harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ) by
      push_cast; ring] at h
    exact h.congr fun t ↦ by rw [psiK_def, hflA, hflB]
  have hnum := (continuousAt_zpow₀ (j : ℝ) ((n : ℤ) - 1)
    (Or.inl (Nat.cast_ne_zero.mpr hj0))).tendsto.mul
    ((tendsto_const_nhds (x := (n : ℝ) - 2)).sub (tendsto_id.mul hpsi))
  have hden : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) ^ 2 *
      Real.Gamma ((⌊(k : ℝ) / 2⌋ : ℝ) - t + 1) * Real.Gamma ((⌊((k : ℝ) - 1) / 2⌋ : ℝ) - t + 1))
      (𝓝 (j : ℝ)) (𝓝 (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ))) := by
    rw [hflA, hflB]; exact tendsto_Gamma_three hjA hjB
  have hden0 : (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ)) ≠ 0 := by positivity
  exact tendsto_nhdsWithin_of_tendsto_nhds
    ((hnum.div hden hden0).congr fun t ↦ (limitIntegrand_def n k t).symm)

/-- For every `n, k : ℕ` and `0 ≤ j ≤ k / 2`, `limitIntegrand n k t` converges to
`limitTerm n k j` as `t → j` along `𝓝[≠] (j : ℝ)`. -/
theorem tendsto_limitIntegrand (n k : ℕ) :
    ∀ j ∈ Finset.Icc 0 (k / 2),
      Tendsto (limitIntegrand n k) (𝓝[≠] (j : ℝ)) (𝓝 (limitTerm n k j)) := by
  intro j hj; rw [Finset.mem_Icc] at hj
  cases k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simpa using tendsto_limitIntegrand_zero_zero n
  | succ k' =>
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using tendsto_limitIntegrand_pos_zero (Nat.succ_pos k') n
    · rcases lt_or_eq_of_le (by omega : 2 * j ≤ k' + 1) with hlt | heq
      · exact tendsto_limitIntegrand_interior (by omega) (Nat.pos_of_ne_zero hj0) hlt
      · exact tendsto_limitIntegrand_even_top (by omega) (Nat.pos_of_ne_zero hj0) heq

/-- For every `n, k : ℕ` and `0 ≤ j ≤ k / 2`, the punctured limit `Filter.limUnder` of
`limitIntegrand n k` at `j` equals `limitTerm n k j`. -/
theorem limUnder_limitIntegrand_eq (n k : ℕ) :
    ∀ j ∈ Finset.Icc 0 (k / 2),
      Filter.limUnder (𝓝[≠] (j : ℝ)) (limitIntegrand n k) = limitTerm n k j :=
  fun j hj ↦ (tendsto_limitIntegrand n k j hj).limUnder_eq

private theorem prefactor_mul_limitTerm_interior {n k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (h2j : 2 * j < k) :
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) * limitTerm n k j =
      ((2 * j : ℚ) ^ ((n : ℤ) - k) * cCoeff k j +
        ((n : ℚ) - k + 1) * ((2 * j : ℚ) ^ ((n : ℤ) - k) * dCoeff k j) : ℚ) := by
  have hk0 : k ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  have hjpow : (j : ℝ) ^ ((n : ℤ) - 1) = (j : ℝ) ^ ((n : ℤ) - k) * (j : ℝ) ^ (k - 1) := by
    rw [← zpow_natCast (j : ℝ) (k - 1), ← hk1, ← zpow_add₀ hjR]; congr 1; ring
  have hd_eq : (dCoeff k j : ℝ) = ((-1 : ℝ) ^ (k - 1) * (j : ℝ) ^ (k - 1)) /
      (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ)) := by
    rw [dCoeff_def]; push_cast; rw [show -(j : ℝ) = (-1 : ℝ) * (j : ℝ) by ring, mul_pow]
  have hc_eq : (cCoeff k j : ℝ) = -(dCoeff k j : ℝ) * ((j : ℝ) * ((2 * harmonic (j - 1) -
      harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ) - (k : ℝ) + 3) := by
    rw [cCoeff_def, ite_eq_left h2j]; push_cast; rfl
  simp only [limitTerm_def, hk0, hj0, h2j, ↓reduceIte]; rw [hk1, zpow_natCast, hjpow]
  set H : ℝ := ((2 * harmonic (j - 1) - harmonic (k / 2 - j) - harmonic ((k - 1) / 2 - j) : ℚ) : ℝ)
  calc (-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ ((n : ℤ) - k) * ((j : ℝ) ^ ((n : ℤ) - k) *
        (j : ℝ) ^ (k - 1) * ((n : ℝ) - 2 - (j : ℝ) * H) /
          (((j ! * j ! * (k / 2 - j)! * ((k - 1) / 2 - j)! : ℕ) : ℝ)))
      = ((2 * (j : ℝ)) ^ ((n : ℤ) - k)) * (dCoeff k j : ℝ) *
          (((n : ℝ) - (k : ℝ) + 1) - ((j : ℝ) * H - (k : ℝ) + 3)) := by rw [mul_zpow, hd_eq]; ring
    _ = _ := by push_cast; rw [hc_eq]; ring

private theorem prefactor_mul_limitTerm_even_top {n k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (heq : 2 * j = k) :
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) * limitTerm n k j =
      ((2 * j : ℚ) ^ ((n : ℤ) - k) * cCoeff k j : ℚ) := by
  have hk0 : k ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hnot_lt : ¬ 2 * j < k := by omega
  have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have hsign : (-1 : ℝ) ^ (k - 1) = -1 := by
    rw [show k - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hjpow : (j : ℝ) ^ n = (j : ℝ) ^ ((n : ℤ) - k) * (j : ℝ) ^ (2 * j) := by
    rw [← zpow_natCast (j : ℝ) (2 * j), ← zpow_natCast (j : ℝ) n, ← zpow_add₀ hjR]; congr 1; omega
  have hc_eq : (cCoeff k j : ℝ) = ((j : ℝ) ^ (2 * j)) / ((j ! * j ! : ℕ) : ℝ) := by
    rw [cCoeff_def, ite_eq_right hnot_lt, ite_eq_left heq]; push_cast; rfl
  rw [limitTerm_def, ite_eq_right hk0, ite_eq_right hj0, ite_eq_right hnot_lt, ite_eq_left heq,
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast, hsign, hjpow]
  push_cast; rw [hc_eq, mul_zpow]
  field_simp [(by positivity : ((j ! * j ! : ℕ) : ℝ) ≠ 0)]; push_cast; ring

private theorem sum_Icc_succ_top_sub_one {M : ℕ} {α : Type*} [AddCommMonoid α] (hm : 1 ≤ M)
    (f : ℕ → α) : ∑ j ∈ Finset.Icc 1 M, f j = (∑ j ∈ Finset.Icc 1 (M - 1), f j) + f M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 t, Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]

private theorem sum_Icc_zero_eq_add (M : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 0 M, f j = f 0 + ∑ j ∈ Finset.Icc 1 M, f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩),
    show (Finset.Icc 0 M).erase 0 = Finset.Icc 1 M by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]

private theorem sum_one_to_half_limitTerm_eq_explicitFormulaEval (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) *
        ∑ j ∈ Finset.Icc 1 (k / 2), limitTerm n k j = (explicitFormulaEval n k : ℝ) := by
  rw [Finset.mul_sum, explicitFormulaEval_def]
  have hmid_fn : ∀ M, (∀ j ∈ Finset.Icc 1 M, 2 * j < k) →
      ∑ j ∈ Finset.Icc 1 M, (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) *
        limitTerm n k j =
      ∑ j ∈ Finset.Icc 1 M, ((((2 * j : ℚ) ^ ((n : ℤ) - k) * cCoeff k j : ℚ) : ℝ) +
        ((((n : ℚ) - k + 1) * ((2 * j : ℚ) ^ ((n : ℤ) - k) * dCoeff k j) : ℚ) : ℝ)) := by
    intro M hM; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [Rat.cast_add] using
      prefactor_mul_limitTerm_interior hk (Finset.mem_Icc.mp hj).1 (hM j hj)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show (m + m) / 2 = m by omega, show (m + m - 1) / 2 = m - 1 by omega,
      sum_Icc_succ_top_sub_one hm, sum_Icc_succ_top_sub_one hm,
      prefactor_mul_limitTerm_even_top (n := n) hk hm (by omega : 2 * m = m + m),
      hmid_fn (m - 1) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega), Finset.sum_add_distrib]
    push_cast; rw [← Finset.mul_sum]; ring
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega,
      hmid_fn m (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega), Finset.sum_add_distrib]
    push_cast; rw [← Finset.mul_sum]

/-- **Unified Limit Representation** for the Bessel--Stirling numbers of the second kind,
valid for all `n, k : ℕ` (including `k = 0, 1` and `n = 0, 1`), expressed via `limitTerm`. -/
theorem mStirlingSecond_two_eq_limitTerm_sum (n k : ℕ) : (mStirlingSecond 2 n k : ℝ) =
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) *
      ∑ j ∈ Finset.Icc 0 (k / 2), limitTerm n k j := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show 0 / 2 = 0 by omega, Finset.Icc_self, Finset.sum_singleton,
      show limitTerm n 0 0 = if n = 0 then -1 else 0 by simp [limitTerm_def]]
    cases n with
    | zero => rw [mStirlingSecond_zero_left]; norm_num
    | succ n => rw [mStirlingSecond_succ_zero]; norm_num
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [show 1 / 2 = 0 by omega, Finset.Icc_self, Finset.sum_singleton,
        mStirlingSecond_col_one (by omega), show limitTerm n 1 0 = if n = 1 then 1 else 0 by
          rcases n with _ | _ | n <;> simp [limitTerm_def]]
      rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      · simp [hn1]
    · have hk2 : 2 ≤ k := by omega
      rw [sum_Icc_zero_eq_add, mul_add, sum_one_to_half_limitTerm_eq_explicitFormulaEval n hk2]
      have hk_sub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
      have hden0 : (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_neg : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
      rcases n with _ | _ | m
      · rw [mStirlingSecond_zero_left, ite_eq_right hk0, Nat.cast_zero,
          explicitFormulaEval_zero hk2, show limitTerm 0 k 0 = ((harmonic (k / 2) +
            harmonic ((k - 1) / 2) : ℚ) : ℝ) / (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) by
            simp [limitTerm_def, hk0], hk_sub, zpow_natCast,
          show ((0 : ℕ) : ℤ) - (k : ℤ) = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
        push_cast; rw [hpow_neg, show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) by
          (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring]
        field_simp [hden0]; ring
      · rw [mStirlingSecond_eq_zero_of_lt (by omega : 1 < k), Nat.cast_zero,
          explicitFormulaEval_one hk2, show limitTerm 1 k 0 =
            1 / (((k / 2)! * ((k - 1) / 2)! : ℕ) : ℝ) by simp [limitTerm_def, hk0],
          hk_sub, zpow_natCast, show ((1 : ℕ) : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast]
        push_cast; rw [hpow_neg]; field_simp [hden0]; ring
      · rw [show m + 1 + 1 = m + 2 by omega,
          show limitTerm (m + 2) k 0 = 0 by simp [limitTerm_def, hk0], mul_zero, zero_add]
        exact_mod_cast mStirlingSecond_two_eq_explicitFormulaEval (m + 2) k (by omega) hk2

/-- Existential limit-representation theorem for all `n, k : ℕ`. -/
theorem mStirlingSecond_two_exists_limit_representation (n k : ℕ) :
    ∃ T : ℕ → ℝ,
      (∀ j ∈ Finset.Icc 0 (k / 2),
        Tendsto (limitIntegrand n k) (𝓝[≠] (j : ℝ)) (𝓝 (T j))) ∧
      (mStirlingSecond 2 n k : ℝ) =
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) *
          ∑ j ∈ Finset.Icc 0 (k / 2), T j :=
  ⟨limitTerm n k, tendsto_limitIntegrand n k, mStirlingSecond_two_eq_limitTerm_sum n k⟩

/-- **Unified Limit Representation** via `Filter.limUnder` along `𝓝[≠] (j : ℝ)`, together with
existence of every limit, for all `n, k : ℕ`. -/
theorem mStirlingSecond_two_eq_limUnder_sum (n k : ℕ) :
    (∀ j ∈ Finset.Icc 0 (k / 2),
        ∃ L : ℝ, Tendsto (limitIntegrand n k) (𝓝[≠] (j : ℝ)) (𝓝 L)) ∧
      (mStirlingSecond 2 n k : ℝ) =
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 : ℝ) ^ ((n : ℤ) - k) *
          ∑ j ∈ Finset.Icc 0 (k / 2), Filter.limUnder (𝓝[≠] (j : ℝ)) (limitIntegrand n k) := by
  refine ⟨fun j hj ↦ ⟨limitTerm n k j, tendsto_limitIntegrand n k j hj⟩, ?_⟩
  rw [mStirlingSecond_two_eq_limitTerm_sum n k]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ (limUnder_limitIntegrand_eq n k j hj).symm

end RealLimits

end Papers.arxiv_2608_12011

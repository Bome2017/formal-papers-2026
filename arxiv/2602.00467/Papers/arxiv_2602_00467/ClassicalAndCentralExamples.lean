module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, "Logarithms and
   Stirling numbers associated with delta series", arXiv:2602.00467,
   https://arxiv.org/abs/2602.00467. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00467.DeltaSeries
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Classical, Degenerate, and Central Factorial Examples for Delta-Series Stirling Numbers

Formalizes Eqs. `(13)`–`(18)` and Section 3 Examples `(b)`–`(h)` of Dae San Kim and Taekyun Kim,
*"Logarithms and Stirling numbers associated with delta series"* (`arXiv:2602.00467`,
`LogStirlingNUmDelta.tex`, lines 166–189 and 468–554).
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff exp log subst HasSubst)

section Helpers

private lemma rat_inv_mul_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * algebraMap ℚ R (n.factorial : ℚ) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma rat_div_mul_div_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) = 1 := by
  rw [← map_mul, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

private lemma rat_inv_mul_div_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_mul]; congr 1; field_simp

private lemma coeff_subst_monomial_pow_unit {R : Type*} [CommRing R] [Algebra ℚ R]
    {u invu : PowerSeries R} (hinv : u * invu = 1) {n m : ℕ} (hn : 1 ≤ n) (hmn : m < n) :
    PowerSeries.coeff (n - 1)
        ((PowerSeries.X * u) ^ m * PowerSeries.derivative (PowerSeries.X * u) * invu ^ n) =
      if m = n - 1 then 1 else 0 := by
  have hd : PowerSeries.derivative (PowerSeries.X * u) =
      u + PowerSeries.X * PowerSeries.derivative u := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      add_comm]
  have hpow : (PowerSeries.X * u) ^ m * invu ^ n = PowerSeries.X ^ m * invu ^ (n - m) := by
    have hsplit : n = m + (n - m) := by omega
    have hum : u ^ m * invu ^ m = 1 := by rw [← mul_pow, hinv, one_pow]
    calc (PowerSeries.X * u) ^ m * invu ^ n
        = PowerSeries.X ^ m * (u ^ m * invu ^ (m + (n - m))) := by
          rw [mul_pow, mul_assoc]; conv_lhs => rw [hsplit]
      _ = PowerSeries.X ^ m * ((u ^ m * invu ^ m) * invu ^ (n - m)) := by
          rw [pow_add, mul_assoc]
      _ = PowerSeries.X ^ m * invu ^ (n - m) := by rw [hum, one_mul]
  rw [mul_right_comm, hpow, hd, mul_add]
  by_cases htop : m = n - 1
  · subst htop
    have hnm : n - (n - 1) = 1 := by omega
    rw [ite_eq_left rfl, hnm, pow_one, map_add,
      show PowerSeries.X ^ (n - 1) * invu * u = PowerSeries.X ^ (n - 1) by
        rw [mul_assoc, mul_comm invu u, hinv, mul_one],
      PowerSeries.coeff_X_pow_self,
      show PowerSeries.X ^ (n - 1) * invu * (PowerSeries.X * PowerSeries.derivative u) =
        PowerSeries.X ^ n * (invu * PowerSeries.derivative u) by
        have hxn : PowerSeries.X ^ (n - 1) * PowerSeries.X =
            (PowerSeries.X : PowerSeries R) ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        calc PowerSeries.X ^ (n - 1) * invu * (PowerSeries.X * PowerSeries.derivative u)
            = (PowerSeries.X ^ (n - 1) * PowerSeries.X) * (invu * PowerSeries.derivative u) := by
              ring
          _ = PowerSeries.X ^ n * (invu * PowerSeries.derivative u) := by rw [hxn],
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right htop, map_add]
    set r : ℕ := n - m
    have hr2 : 2 ≤ r := by omega
    have hnm1 : n - 1 = m + (r - 1) := by omega
    have h1 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ m * invu ^ r * u) =
        PowerSeries.coeff (r - 1) (invu ^ (r - 1)) := by
      have hrp : invu ^ r * u = invu ^ (r - 1) := by
        have hrs : r = (r - 1) + 1 := by omega
        calc invu ^ r * u = invu ^ ((r - 1) + 1) * u := by rw [← hrs]
          _ = invu ^ (r - 1) * (u * invu) := by rw [pow_succ]; ring
          _ = invu ^ (r - 1) := by rw [hinv, mul_one]
      rw [mul_assoc, hrp, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), hnm1,
        Nat.add_sub_cancel_left]
    have h2 : PowerSeries.coeff (n - 1)
        (PowerSeries.X ^ m * invu ^ r * (PowerSeries.X * PowerSeries.derivative u)) =
        PowerSeries.coeff (r - 2) (invu ^ r * PowerSeries.derivative u) := by
      have hx : PowerSeries.X ^ m * invu ^ r * (PowerSeries.X * PowerSeries.derivative u) =
          PowerSeries.X ^ (m + 1) * (invu ^ r * PowerSeries.derivative u) := by
        rw [pow_succ]; ring
      rw [hx, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        show n - 1 - (m + 1) = r - 2 by omega]
    have hder : PowerSeries.derivative (invu ^ (r - 1)) =
        -(((r - 1 : ℕ) : R) • (invu ^ r * PowerSeries.derivative u)) := by
      have hinvu : PowerSeries.derivative invu = -(invu ^ 2 * PowerSeries.derivative u) := by
        have h0 := congrArg PowerSeries.derivative
          (show invu * u = 1 by rw [mul_comm, hinv])
        rw [Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at h0
        have hmul := congrArg (invu * ·) h0
        simp only [mul_add, mul_zero] at hmul
        have h1' : invu * (invu * PowerSeries.derivative u) =
            invu ^ 2 * PowerSeries.derivative u := by ring
        have h2' : invu * (u * PowerSeries.derivative invu) = PowerSeries.derivative invu := by
          rw [← mul_assoc, mul_comm invu u, hinv, one_mul]
        rw [h1', h2'] at hmul
        exact eq_neg_of_add_eq_zero_right hmul
      rw [PowerSeries.derivative_pow, show r - 1 - 1 = r - 2 by omega, hinvu]
      have hpowr : invu ^ (r - 2) * invu ^ 2 = invu ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr2]
      simp only [Algebra.smul_def, map_natCast]
      calc (((r - 1 : ℕ) : PowerSeries R) * invu ^ (r - 2) *
              -(invu ^ 2 * PowerSeries.derivative u))
          = -(((r - 1 : ℕ) : PowerSeries R) *
              ((invu ^ (r - 2) * invu ^ 2) * PowerSeries.derivative u)) := by ring
        _ = -(((r - 1 : ℕ) : PowerSeries R) * (invu ^ r * PowerSeries.derivative u)) := by
            rw [hpowr]
    have hcoeff_der := congrArg (PowerSeries.coeff (r - 2)) hder
    rw [PowerSeries.coeff_derivative, show r - 2 + 1 = r - 1 by omega, map_neg,
      PowerSeries.coeff_smul, smul_eq_mul] at hcoeff_der
    have hr_cast : ((r - 2 : ℕ) : R) + 1 = ((r - 1 : ℕ) : R) := by
      have : r - 2 + 1 = r - 1 := by omega
      simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := R)) this
    rw [hr_cast, mul_comm _ (((r - 1 : ℕ) : R))] at hcoeff_der
    have hcan : (((r - 1 : ℕ) : R)) *
        (PowerSeries.coeff (r - 1) (invu ^ (r - 1)) +
          PowerSeries.coeff (r - 2) (invu ^ r * PowerSeries.derivative u)) = 0 := by
      rw [mul_add, hcoeff_der, neg_add_cancel]
    have hr1_ne : (r - 1 : ℕ) ≠ 0 := by omega
    have : HasUniqueDiv R := .of_module_rat R
    rw [h1, h2]
    exact nsmul_right_injective hr1_ne (by simp only [nsmul_eq_mul, mul_zero]; exact hcan)

private lemma lagrange_inv_coeff_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {f u invu : PowerSeries R} (hf : IsDeltaSeries f) (hfu : f = PowerSeries.X * u)
    (hinv : u * invu = 1) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n : R) * PowerSeries.coeff n ((deltaInv f hf) ^ k) =
      (k : R) * PowerSeries.coeff (n - k) (invu ^ n) := by
  have hn : 1 ≤ n := hk.trans hkn
  let B : PowerSeries R := (deltaInv f hf) ^ k
  have hBf : B.subst f = PowerSeries.X ^ k := by
    rw [PowerSeries.subst_pow hf.hasSubst, subst_deltaInv_left f hf]
  have hdBf : PowerSeries.derivative (B.subst f) =
      ((k : ℕ) : PowerSeries R) * PowerSeries.X ^ (k - 1) := by
    rw [hBf, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
  have hchain : PowerSeries.derivative (B.subst f) =
      (PowerSeries.derivative B).subst f * PowerSeries.derivative f :=
    PowerSeries.derivative_subst hf.hasSubst
  have h1 : PowerSeries.coeff (n - 1) (PowerSeries.derivative (B.subst f) * invu ^ n) =
      (k : R) * PowerSeries.coeff (n - k) (invu ^ n) := by
    rw [hdBf, mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), Nat.sub_sub_sub_cancel_right hk]
  have h2 : PowerSeries.coeff (n - 1)
      ((PowerSeries.derivative B).subst f * PowerSeries.derivative f * invu ^ n) =
      (n : R) * PowerSeries.coeff n B := by
    rw [PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ antidiagonal (n - 1),
          PowerSeries.coeff p.1 ((PowerSeries.derivative B).subst f * PowerSeries.derivative f) *
            PowerSeries.coeff p.2 (invu ^ n) =
        ∑ m ∈ Finset.range n,
          PowerSeries.coeff m (PowerSeries.derivative B) *
            PowerSeries.coeff (n - 1) (f ^ m * PowerSeries.derivative f * invu ^ n) := by
      have hsub_eq : ∀ q1 ≤ n - 1,
          PowerSeries.coeff q1 ((PowerSeries.derivative B).subst f) =
            ∑ m ∈ Finset.range n, PowerSeries.coeff m (PowerSeries.derivative B) *
              PowerSeries.coeff q1 (f ^ m) := by
        intro q1 hq1
        rw [PowerSeries.coeff_subst_eq_sum_range _ hf.constantCoeff_eq_zero q1]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
        rw [Finset.mem_range, not_lt] at hm
        have hlt : PowerSeries.coeff q1 (f ^ m) = 0 :=
          PowerSeries.coeff_of_lt_order q1
            ((Nat.cast_lt.mpr (by omega : q1 < m)).trans_le
              (PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hf.constantCoeff_eq_zero))
        rw [hlt, smul_zero]
      calc ∑ p ∈ antidiagonal (n - 1),
              PowerSeries.coeff p.1
                  ((PowerSeries.derivative B).subst f * PowerSeries.derivative f) *
                PowerSeries.coeff p.2 (invu ^ n)
          = ∑ p ∈ antidiagonal (n - 1),
              (∑ q ∈ antidiagonal p.1,
                (∑ m ∈ Finset.range n, PowerSeries.coeff m (PowerSeries.derivative B) *
                  PowerSeries.coeff q.1 (f ^ m)) *
                  PowerSeries.coeff q.2 (PowerSeries.derivative f)) *
                PowerSeries.coeff p.2 (invu ^ n) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp1 : p.1 ≤ n - 1 := by rw [mem_antidiagonal] at hp; omega
            rw [PowerSeries.coeff_mul]
            congr 1
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hq1 : q.1 ≤ n - 1 := by rw [mem_antidiagonal] at hq; omega
            rw [hsub_eq q.1 hq1]
        _ = ∑ m ∈ Finset.range n, PowerSeries.coeff m (PowerSeries.derivative B) *
              (∑ p ∈ antidiagonal (n - 1),
                (∑ q ∈ antidiagonal p.1,
                  PowerSeries.coeff q.1 (f ^ m) *
                    PowerSeries.coeff q.2 (PowerSeries.derivative f)) *
                  PowerSeries.coeff p.2 (invu ^ n)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ m ∈ Finset.range n, PowerSeries.coeff m (PowerSeries.derivative B) *
              PowerSeries.coeff (n - 1) (f ^ m * PowerSeries.derivative f * invu ^ n) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            congr 1
            rw [PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [PowerSeries.coeff_mul]
    rw [hsum]
    have hsum2 :
        ∑ m ∈ Finset.range n,
            PowerSeries.coeff m (PowerSeries.derivative B) *
              PowerSeries.coeff (n - 1) (f ^ m * PowerSeries.derivative f * invu ^ n) =
          ∑ m ∈ Finset.range n,
            if m = n - 1 then PowerSeries.coeff m (PowerSeries.derivative B) else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hfu, coeff_subst_monomial_pow_unit hinv hn (Finset.mem_range.mp hm)]
      split_ifs <;> simp
    rw [hsum2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      PowerSeries.coeff_derivative, show n - 1 + 1 = n by omega, Nat.cast_pred hn,
      sub_add_cancel, mul_comm]
  rw [← h1, hchain, h2]

end Helpers

/-! ### Degenerate exponential/logarithm, Bernoulli numbers, and Eqs. (13)–(18) -/

section DegenerateTheory

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The series $e_\lambda(t) - 1$ is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degExp_sub_one (lam : R) :
    IsDeltaSeries (PowerSeries.degExp lam 1 - 1) := by
  refine ⟨by simp, ?_⟩
  simp only [map_sub, PowerSeries.coeff_degExp, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    degenerateDescFactorial_one, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, sub_zero]
  exact isUnit_one

/-- The paper's degenerate logarithm $\log_\lambda(1 + t)$ (Eq. `(10)`), defined as the
compositional inverse of $e_\lambda(t) - 1$. -/
noncomputable def paperDegLog (lam : R) : PowerSeries R :=
  deltaInv (PowerSeries.degExp lam 1 - 1) (isDeltaSeries_degExp_sub_one lam)

/-- Definitional unfolding of `paperDegLog`. -/
theorem paperDegLog_def (lam : R) :
    paperDegLog lam =
      deltaInv (PowerSeries.degExp lam 1 - 1) (isDeltaSeries_degExp_sub_one lam) := rfl

private lemma derivative_degExp (lam x : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degExp lam x := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
      PowerSeries.coeff_C_mul]
    simp
  | succ n =>
    rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_degExp, degenerateDescFactorial_succ]
    simp only [Algebra.smul_def]
    have h1 : (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) := by push_cast; rfl
    have h2 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by push_cast; rfl
    rw [h1, h2]
    have hq1 : algebraMap ℚ R (((n + 2).factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) = algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) := by
      rw [← map_mul]; congr 1
      have hne : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ (n + 1)]; push_cast; field_simp
    have hq2 : algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        algebraMap ℚ R ((n : ℚ) + 1) = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
      rw [← map_mul]; congr 1
      have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ n]; push_cast; field_simp
    have hq3 : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) =
        ((n + 1 : ℕ) : R) * algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) := by
      rw [← hq2]; push_cast; ring
    calc algebraMap ℚ R (((n + 2).factorial : ℚ)⁻¹) *
            (degenerateDescFactorial lam x (n + 1) * (x - ((n + 1 : ℕ) : R) * lam)) *
            algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) +
          lam * (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
            degenerateDescFactorial lam x (n + 1) * algebraMap ℚ R ((n : ℚ) + 1))
        = (algebraMap ℚ R (((n + 2).factorial : ℚ)⁻¹) *
              algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1)) *
            degenerateDescFactorial lam x (n + 1) * (x - ((n + 1 : ℕ) : R) * lam) +
          lam * ((algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * algebraMap ℚ R ((n : ℚ) + 1)) *
            degenerateDescFactorial lam x (n + 1)) := by ring
      _ = algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam x (n + 1) *
            (x - ((n + 1 : ℕ) : R) * lam) +
          ((n + 1 : ℕ) : R) * lam *
            (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
              degenerateDescFactorial lam x (n + 1)) := by rw [hq1, hq2, hq3]; ring
      _ = x * (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
            degenerateDescFactorial lam x (n + 1)) := by ring

private lemma eq_zero_of_one_add_C_mul_X_ode {lam x : R} {D : PowerSeries R}
    (h0 : constantCoeff D = 0)
    (hode : (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative D =
      PowerSeries.C x * D) : D = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  | succ n ih =>
    have hc := congrArg (PowerSeries.coeff n) hode
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih, map_zero, mul_zero] at hc
    have hterm : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative D) = 0 := by
      cases n with
      | zero => simp
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih]
        simp
    rw [hterm, mul_zero, add_zero] at hc
    exact nsmul_right_injective (Nat.succ_ne_zero n)
      (by simpa [nsmul_eq_mul, mul_comm] using hc)

private lemma eq_degExp_of_ode {lam x : R} {H : PowerSeries R} (h0 : constantCoeff H = 1)
    (hode : (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative H =
      PowerSeries.C x * H) :
    H = PowerSeries.degExp lam x := by
  have hdiff : (1 + PowerSeries.C lam * PowerSeries.X) *
      PowerSeries.derivative (H - PowerSeries.degExp lam x) =
      PowerSeries.C x * (H - PowerSeries.degExp lam x) := by
    rw [map_sub, mul_sub, mul_sub, hode, derivative_degExp]
  exact sub_eq_zero.mp (eq_zero_of_one_add_C_mul_X_ode
    (by rw [map_sub, h0, PowerSeries.constantCoeff_degExp, sub_self]) hdiff)

/-- Coefficient formula for $\log_\lambda(1 + t)$ (Eq. `(10)`):
$[t^{n+1}] \log_\lambda(1 + t) = \frac{(\lambda - 1)_n}{(n + 1)!}$. -/
theorem coeff_paperDegLog_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (paperDegLog lam) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        degenerateDescFactorial 1 (lam - 1) n := by
  have : HasUniqueDiv R := .of_module_rat R
  let g : PowerSeries R := PowerSeries.mk fun m ↦
    if m = 0 then 0 else algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
      degenerateDescFactorial 1 (lam - 1) (m - 1)
  have hg0 : constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [g]
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hg_ode : (1 + PowerSeries.X) * PowerSeries.derivative g =
      1 + PowerSeries.C lam * g := by
    ext m
    cases m with
    | zero =>
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
        PowerSeries.coeff_derivative]
      simp [g]
    | succ m =>
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, zero_add, g, PowerSeries.coeff_mk, Nat.add_sub_cancel]
      have h1 : (((m + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((m + 1 : ℕ) : ℚ) + 1) := by
        push_cast; rfl
      have h2 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by push_cast; rfl
      rw [h1, h2]
      have hq1 : algebraMap ℚ R (((m + 2).factorial : ℚ)⁻¹) *
          algebraMap ℚ R (((m + 1 : ℕ) : ℚ) + 1) = algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1
        have hne : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Nat.factorial_succ (m + 1)]; push_cast; field_simp
      have hq2 : algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
          algebraMap ℚ R ((m : ℚ) + 1) = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1
        have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Nat.factorial_succ m]; push_cast; field_simp
      have hq3 : algebraMap ℚ R ((m.factorial : ℚ)⁻¹) =
          ((m + 1 : ℕ) : R) * algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) := by
        rw [← hq2]; push_cast; ring
      have hfac_step : degenerateDescFactorial 1 (lam - 1) (m + 1) =
          degenerateDescFactorial 1 (lam - 1) m *
            (lam - 1 - (m : R) * 1) := degenerateDescFactorial_succ 1 (lam - 1) m
      rw [hfac_step]
      calc algebraMap ℚ R (((m + 2).factorial : ℚ)⁻¹) *
              (degenerateDescFactorial 1 (lam - 1) m *
                (lam - 1 - (m : R) * 1)) *
              algebraMap ℚ R (((m + 1 : ℕ) : ℚ) + 1) +
            algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              degenerateDescFactorial 1 (lam - 1) m *
              algebraMap ℚ R ((m : ℚ) + 1)
          = (algebraMap ℚ R (((m + 2).factorial : ℚ)⁻¹) *
                algebraMap ℚ R (((m + 1 : ℕ) : ℚ) + 1)) *
              degenerateDescFactorial 1 (lam - 1) m *
              (lam - 1 - (m : R) * 1) +
            (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * algebraMap ℚ R ((m : ℚ) + 1)) *
              degenerateDescFactorial 1 (lam - 1) m := by ring
        _ = algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              degenerateDescFactorial 1 (lam - 1) m *
              (lam - 1 - (m : R) * 1) +
            ((m + 1 : ℕ) : R) * algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              degenerateDescFactorial 1 (lam - 1) m := by rw [hq1, hq2, hq3]
        _ = lam * (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              degenerateDescFactorial 1 (lam - 1) m) := by push_cast; ring
  let h : PowerSeries R := (PowerSeries.degExp lam 1).subst g
  have hh0 : constantCoeff h = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simpa [PowerSeries.constantCoeff_eq] using hg0),
      PowerSeries.constantCoeff_degExp, map_one]
  have hh_ode : (1 + PowerSeries.X) * PowerSeries.derivative h = h := by
    have hchain := PowerSeries.derivative_subst (f := PowerSeries.degExp lam 1) hgs
    have hsub_ode := congrArg (PowerSeries.subst g) (derivative_degExp lam 1)
    rw [PowerSeries.subst_mul hgs, PowerSeries.subst_add hgs, PowerSeries.subst_one,
      PowerSeries.subst_mul hgs, PowerSeries.subst_C, PowerSeries.subst_X hgs,
      PowerSeries.subst_mul hgs, PowerSeries.subst_C, map_one, one_mul] at hsub_ode
    calc (1 + PowerSeries.X) * PowerSeries.derivative h
        = (1 + PowerSeries.X) *
            ((PowerSeries.derivative (PowerSeries.degExp lam 1)).subst g *
              PowerSeries.derivative g) := by rw [hchain]
      _ = ((1 + PowerSeries.X) * PowerSeries.derivative g) *
            (PowerSeries.derivative (PowerSeries.degExp lam 1)).subst g := by ring
      _ = (1 + PowerSeries.C lam * g) *
            (PowerSeries.derivative (PowerSeries.degExp lam 1)).subst g := by rw [hg_ode]
      _ = h := hsub_ode
  have h_eq : h = 1 + PowerSeries.X := by
    let D := h - (1 + PowerSeries.X)
    have hdiff : (1 + PowerSeries.X) * PowerSeries.derivative D = D := by
      have hd1 : PowerSeries.derivative (1 + PowerSeries.X : PowerSeries R) = 1 := by
        rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
      rw [map_sub, mul_sub, hh_ode, hd1, mul_one]
    suffices h0' : D = 0 from sub_eq_zero.mp h0'
    ext m
    induction m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hh0, map_add,
        PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, sub_self, map_zero]
    | succ m ih =>
      have hc := congrArg (PowerSeries.coeff m) hdiff
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative] at hc
      have hterm : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative D) = 0 := by
        cases m with
        | zero => simp
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih]
          simp
      rw [hterm, add_zero] at hc
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_add, mul_one] at hc
        rw [hc, ih]; simp
      | succ k =>
        have hmul_ne : ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 2) D = 0 := by
          have hc' : PowerSeries.coeff (k + 2) D * (((k + 1 : ℕ) : R) + 1) =
              PowerSeries.coeff (k + 1) D := by push_cast at hc ⊢; exact hc
          rw [ih, map_zero] at hc'
          have h1 : (((k + 1 : ℕ) : R) + 1) * PowerSeries.coeff (k + 2) D = 0 := by
            linear_combination hc'
          have h2 : (((k + 1 : ℕ) : R) + 1) = ((k + 2 : ℕ) : R) := by push_cast; ring
          rw [h2] at h1
          exact nsmul_right_injective (Nat.succ_ne_zero (k + 1))
            (by simp only [nsmul_eq_mul, mul_zero]; linear_combination ((k + 1 : ℕ) : R) * h1)
        rw [map_zero]
        exact nsmul_right_injective (Nat.succ_ne_zero k)
          (by simpa [nsmul_eq_mul] using hmul_ne)
  have hpg : paperDegLog lam = g := by
    rw [paperDegLog_def, deltaInv_eq_iff _ hgs, PowerSeries.subst_sub hgs, PowerSeries.subst_one]
    change h - 1 = PowerSeries.X
    rw [h_eq, add_sub_cancel_left]
  rw [hpg]; simp [g]

/-- Classical specialization $\log_0(1 + t) = \log(1 + t)$. -/
@[simp] theorem paperDegLog_zero : paperDegLog (0 : R) = PowerSeries.log R := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, paperDegLog_def,
      constantCoeff_deltaInv, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_log]
  | succ n =>
    rw [coeff_paperDegLog_succ, zero_sub]
    simp only [PowerSeries.coeff_log, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hfac : degenerateDescFactorial (1 : R) (-1 : R) n =
        (-1 : R) ^ n * (n.factorial : R) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, pow_succ]
        push_cast; ring
    rw [hfac, Nat.factorial_succ n]
    have h1 : ((-1 : ℚ) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℚ))) =
        (((n + 1 : ℕ) * n.factorial : ℚ)⁻¹) * ((-1 : ℚ) ^ n * (n.factorial : ℚ)) := by
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [add_assoc, pow_add]; norm_num
      rw [hpow]; push_cast; field_simp
    have h1R : algebraMap ℚ R ((-1 : ℚ) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℚ))) =
        algebraMap ℚ R (((n + 1 : ℕ) * n.factorial : ℚ)⁻¹) *
          ((-1 : R) ^ n * (n.factorial : R)) := by
      rw [h1]; push_cast; ring
    rw [Nat.cast_mul]
    exact h1R.symm

/-- The scaled exponential series $\frac{e^{\lambda t} - 1}{\lambda}$ defined uniformly for all
$\lambda \in R$ (specializing to $t$ at $\lambda = 0$). -/
def scaledExpSubOne (lam : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else lam ^ (n - 1) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)

/-- Definitional unfolding of `scaledExpSubOne`. -/
theorem scaledExpSubOne_def (lam : R) :
    scaledExpSubOne lam = PowerSeries.mk fun n ↦
      if n = 0 then 0 else lam ^ (n - 1) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := rfl

/-- `scaledExpSubOne lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_scaledExpSubOne (lam : R) : IsDeltaSeries (scaledExpSubOne lam) := by
  refine ⟨?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [scaledExpSubOne_def]
  · simp [scaledExpSubOne_def]

/-- `PowerSeries.degLog lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degLog (lam : R) : IsDeltaSeries (PowerSeries.degLog lam) :=
  ⟨PowerSeries.constantCoeff_degLog lam, by simp⟩

private lemma one_add_C_mul_X_mul_derivative_degLog (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
      PowerSeries.derivative (PowerSeries.degLog lam) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have h1 : (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) := by
      push_cast; rfl
    have h2 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by push_cast; rfl
    rw [h1, h2]
    have hq1 : algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) *
        algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) = 1 := by
      rw [← map_mul, one_div_mul_cancel (by positivity : (((n + 1 : ℕ) : ℚ) + 1) ≠ 0), map_one]
    have hq2 : algebraMap ℚ R (1 / ((n : ℚ) + 1)) *
        algebraMap ℚ R ((n : ℚ) + 1) = 1 := by
      rw [← map_mul, one_div_mul_cancel (by positivity : ((n : ℚ) + 1) ≠ 0), map_one]
    calc (-lam) ^ (n + 1) * algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) *
            algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) +
          lam * ((-lam) ^ n * algebraMap ℚ R (1 / ((n : ℚ) + 1)) *
            algebraMap ℚ R ((n : ℚ) + 1))
        = (-lam) ^ (n + 1) * (algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) *
            algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1)) +
          lam * ((-lam) ^ n * (algebraMap ℚ R (1 / ((n : ℚ) + 1)) *
            algebraMap ℚ R ((n : ℚ) + 1))) := by ring
      _ = (-lam) ^ (n + 1) * 1 + lam * ((-lam) ^ n * 1) := by rw [hq1, hq2]
      _ = 0 := by rw [pow_succ]; ring

/-- Formal exponential-logarithmic identity $e^{x L_\lambda(t)} = e_\lambda^x(t)$. -/
theorem subst_exp_C_mul_degLog (lam x : R) :
    (exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) = PowerSeries.degExp lam x := by
  have hsub : HasSubst (PowerSeries.C x * PowerSeries.degLog lam) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  refine eq_degExp_of_ode (PowerSeries.constantCoeff_subst_exp (by simp)) ?_
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, Derivation.leibniz,
    PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  calc (1 + PowerSeries.C lam * PowerSeries.X) *
          ((exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) *
            (PowerSeries.C x * PowerSeries.derivative (PowerSeries.degLog lam)))
      = PowerSeries.C x * (exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) *
          ((1 + PowerSeries.C lam * PowerSeries.X) *
            PowerSeries.derivative (PowerSeries.degLog lam)) := by ring
    _ = PowerSeries.C x * (exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) := by
        rw [one_add_C_mul_X_mul_derivative_degLog, mul_one]

/-- Exponential identity $e^{L_\lambda(t)} = e_\lambda(t)$. -/
theorem subst_exp_degLog (lam : R) :
    (exp R).subst (PowerSeries.degLog lam) = PowerSeries.degExp lam 1 := by
  simpa using subst_exp_C_mul_degLog lam 1

/-- Compositional inverse of `scaledExpSubOne lam` is `PowerSeries.degLog lam`. -/
@[simp] theorem deltaInv_scaledExpSubOne (lam : R) :
    deltaInv (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) =
      PowerSeries.degLog lam := by
  have hsub : HasSubst (PowerSeries.degLog lam) := (isDeltaSeries_degLog lam).hasSubst
  rw [deltaInv_eq_iff _ hsub]
  have hder_s : PowerSeries.derivative (scaledExpSubOne lam) =
      1 + PowerSeries.C lam * scaledExpSubOne lam := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_derivative]
      simp [scaledExpSubOne_def]
    | succ n =>
      simp only [PowerSeries.coeff_derivative, scaledExpSubOne_def, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, zero_add]
      have h1 : (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) := by
        push_cast; rfl
      rw [h1, mul_assoc, ← map_mul, Nat.factorial_succ (n + 1)]
      have hne : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hq : (((n + 1 + 1) * (n + 1).factorial : ℕ) : ℚ)⁻¹ * (((n + 1 : ℕ) : ℚ) + 1) =
          ((n + 1).factorial : ℚ)⁻¹ := by push_cast; field_simp
      rw [hq, pow_succ]; ring
  have hd_eq : (1 + PowerSeries.C lam * PowerSeries.X) *
      PowerSeries.derivative
        ((scaledExpSubOne lam).subst (PowerSeries.degLog lam) - PowerSeries.X) =
      PowerSeries.C lam *
        ((scaledExpSubOne lam).subst (PowerSeries.degLog lam) - PowerSeries.X) := by
    have hchain := PowerSeries.derivative_subst (f := scaledExpSubOne lam) hsub
    rw [hder_s, PowerSeries.subst_add hsub, PowerSeries.subst_one, PowerSeries.subst_mul hsub,
      PowerSeries.subst_C] at hchain
    change PowerSeries.derivative ((scaledExpSubOne lam).subst (PowerSeries.degLog lam)) =
      (1 + PowerSeries.C lam * (scaledExpSubOne lam).subst (PowerSeries.degLog lam)) *
        PowerSeries.derivative (PowerSeries.degLog lam) at hchain
    rw [map_sub, mul_sub, PowerSeries.derivative_X, mul_one, mul_sub, hchain,
      show (1 + PowerSeries.C lam * PowerSeries.X) *
          ((1 + PowerSeries.C lam * (scaledExpSubOne lam).subst (PowerSeries.degLog lam)) *
            PowerSeries.derivative (PowerSeries.degLog lam)) =
        (1 + PowerSeries.C lam * (scaledExpSubOne lam).subst (PowerSeries.degLog lam)) *
          ((1 + PowerSeries.C lam * PowerSeries.X) *
            PowerSeries.derivative (PowerSeries.degLog lam)) by ring,
      one_add_C_mul_X_mul_derivative_degLog, mul_one]
    ring
  have h0' : constantCoeff ((scaledExpSubOne lam).subst (PowerSeries.degLog lam) - PowerSeries.X) =
      0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simpa [PowerSeries.constantCoeff_eq] using PowerSeries.constantCoeff_degLog lam),
      Algebra.algebraMap_self, RingHom.id_apply, (isDeltaSeries_scaledExpSubOne lam).1,
      PowerSeries.coeff_zero_X, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_one_add_C_mul_X_ode h0' hd_eq)

/-- Compositional inverse of `PowerSeries.degLog lam` is `scaledExpSubOne lam`. -/
@[simp] theorem deltaInv_degLog (lam : R) :
    deltaInv (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) = scaledExpSubOne lam := by
  rw [deltaInv_eq_iff _ (isDeltaSeries_scaledExpSubOne lam).hasSubst,
    ← deltaInv_scaledExpSubOne lam, subst_deltaInv_left]

/-- Degenerate Stirling numbers of the second kind $S_{2,\lambda}(n, k)$ (Eq. `(8)`). -/
noncomputable def degStirlingSecond (lam : R) (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k)

/-- Definitional unfolding of `degStirlingSecond`. -/
theorem degStirlingSecond_def (lam : R) (n k : ℕ) :
    degStirlingSecond lam n k =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) := rfl

/-- Generating-function coefficient formula for $(e_\lambda(t) - 1)^k$ (Eq. `(8)`). -/
theorem coeff_degExp_sub_one_pow (lam : R) (n k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * degStirlingSecond lam n k := by
  rw [degStirlingSecond_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Degenerate Stirling numbers of the second kind vanish for $n < k$. -/
theorem degStirlingSecond_eq_zero_of_lt (lam : R) {n k : ℕ} (hnk : n < k) :
    degStirlingSecond lam n k = 0 := by
  rw [degStirlingSecond_def, PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k
        (isDeltaSeries_degExp_sub_one lam).1)), mul_zero]

/-- Degenerate Stirling numbers of the first kind $S_{1,\lambda}(n, k)$ (Eq. `(9)`), defined via
$\frac{1}{k!}(\log_\lambda(1 + t))^k = \sum_{n=k}^\infty S_{1,\lambda}(n, k) \frac{t^n}{n!}$. -/
noncomputable def degStirlingFirst (lam : R) (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((paperDegLog lam) ^ k)

/-- Definitional unfolding of `degStirlingFirst`. -/
theorem degStirlingFirst_def (lam : R) (n k : ℕ) :
    degStirlingFirst lam n k =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((paperDegLog lam) ^ k) := rfl

/-- Generating-function coefficient formula for $(\log_\lambda(1 + t))^k$ (Eq. `(9)`). -/
theorem coeff_paperDegLog_pow (lam : R) (n k : ℕ) :
    PowerSeries.coeff n ((paperDegLog lam) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * degStirlingFirst lam n k := by
  rw [degStirlingFirst_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Degenerate Stirling numbers of the first kind vanish for $n < k$. -/
theorem degStirlingFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (hnk : n < k) :
    degStirlingFirst lam n k = 0 := by
  have hc0 : constantCoeff (paperDegLog lam) = 0 := constantCoeff_deltaInv _ _
  rw [degStirlingFirst_def, PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hc0)),
    mul_zero]

/-- Classical specialization $S_{1,0}(n, k) = s(n, k)$. -/
@[simp] theorem degStirlingFirst_zero_left (n k : ℕ) :
    degStirlingFirst (0 : R) n k = (Nat.signedStirlingFirst n k : R) := by
  rw [degStirlingFirst_def, paperDegLog_zero,
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, ← map_natCast (algebraMap ℚ R),
    ← mul_assoc, ← map_mul, ← map_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (n.factorial : ℚ) / (k.factorial : ℚ) * (k.factorial : ℚ) *
      ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) =
      (Nat.signedStirlingFirst n k : ℚ) := by field_simp
  rw [hq, map_intCast]

/-- Degenerate Bernoulli polynomials $\beta_{n,\lambda}^{(\alpha)}(x)$ of order
$\alpha \in \mathbb{C}$ (Eq. `(7)`), matching `deltaBernoulliPoly` for $f(t) = L_\lambda(t)$. -/
noncomputable def degBernoulliPoly (lam : ℂ) (α : ℂ) (n : ℕ) : Polynomial ℂ :=
  deltaBernoulliPoly (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) α n

/-- Definitional unfolding of `degBernoulliPoly`. -/
theorem degBernoulliPoly_def (lam : ℂ) (α : ℂ) (n : ℕ) :
    degBernoulliPoly lam α n =
      deltaBernoulliPoly (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) α n := rfl

/-- Degenerate Bernoulli numbers $\beta_{n,\lambda}^{(\alpha)} = \beta_{n,\lambda}^{(\alpha)}(0)$
of order $\alpha \in \mathbb{C}$ (Eq. `(7)`). -/
noncomputable def degBernoulliNum (lam : ℂ) (α : ℂ) (n : ℕ) : ℂ :=
  deltaBernoulliNum (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) α n

/-- Definitional unfolding of `degBernoulliNum`. -/
theorem degBernoulliNum_def (lam : ℂ) (α : ℂ) (n : ℕ) :
    degBernoulliNum lam α n =
      deltaBernoulliNum (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) α n := rfl

/-- Integer-order degenerate Bernoulli numbers $\beta_{n,\lambda}^{(m)} \in R$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degBernoulliNumZ (lam : R) (m : ℤ) (n : ℕ) : R :=
  deltaBernoulliNumZ (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) m n

/-- Definitional unfolding of `degBernoulliNumZ`. -/
theorem degBernoulliNumZ_def (lam : R) (m : ℤ) (n : ℕ) :
    degBernoulliNumZ lam m n =
      deltaBernoulliNumZ (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) m n := rfl

/-- Compatibility between complex-order and integer-order degenerate Bernoulli numbers. -/
theorem degBernoulliNum_intCast (lam : ℂ) (m : ℤ) (n : ℕ) :
    degBernoulliNum lam (m : ℂ) n = degBernoulliNumZ lam m n := by
  rw [degBernoulliNum_def, degBernoulliNumZ_def]
  exact deltaBernoulliNum_intCast _ _ m n

private lemma expShift_degLog_mul_X (lam : R) :
    PowerSeries.X * expShift (PowerSeries.degLog lam) = PowerSeries.degExp lam 1 - 1 := by
  rw [X_mul_expShift (PowerSeries.constantCoeff_degLog lam), subst_exp_degLog]

private lemma invExpShiftZPow_degLog_pow (lam : R) (n : ℕ) :
    (invExpShiftZPow (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) 1) ^ n =
      invExpShiftZPow (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) (n : ℤ) := by
  rw [invExpShiftZPow_def, invExpShiftZPow_def, ← Units.val_pow_eq_pow_val]
  congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring

/-- Eqs. `(15)`–`(16)`:
$[t^n] (\log_\lambda(1 + t))^k = \frac{k!}{n!} \binom{n - 1}{k - 1} \beta_{n - k, \lambda}^{(n)}$
for $1 \le k \le n$. -/
theorem coeff_paperDegLog_pow_eq_degBernoulliNumZ (lam : R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff n ((paperDegLog lam) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        (((n - 1).choose (k - 1) : R) * degBernoulliNumZ lam (n : ℤ) (n - k)) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hinv : expShift (PowerSeries.degLog lam) *
      invExpShiftZPow (PowerSeries.degLog lam) (isDeltaSeries_degLog lam) 1 = 1 := by
    rw [mul_comm]; exact invExpShiftZPow_one_mul_expShift _ _
  have hlag := lagrange_inv_coeff_pow (isDeltaSeries_degExp_sub_one lam)
    (expShift_degLog_mul_X lam).symm hinv hk hkn
  rw [← paperDegLog_def, invExpShiftZPow_degLog_pow, coeff_invExpShiftZPow,
    ← degBernoulliNumZ_def] at hlag
  have hq : algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
      (((n - 1).choose (k - 1) : R) * (n : R)) =
      (k : R) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R) ((n - 1).choose (k - 1)),
      ← map_natCast (algebraMap ℚ R) n, ← map_natCast (algebraMap ℚ R) k,
      ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hch : (((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
        ((n - k).factorial : ℚ)) = ((n - 1).factorial : ℚ) := by
      have h1 : (n - 1) - (k - 1) = n - k := by omega
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n - 1)
      rw [h1] at h2; exact_mod_cast h2
    have hns : n = (n - 1) + 1 := by omega
    have hks : k = (k - 1) + 1 := by omega
    have hf1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((k.factorial : ℚ) / (n.factorial : ℚ)) *
            (((n - 1).choose (k - 1) : ℚ) * (n : ℚ))
        = ((((k - 1) + 1).factorial : ℚ) / (((n - 1) + 1).factorial : ℚ)) *
            (((n - 1).choose (k - 1) : ℚ) * (((n - 1) + 1 : ℕ) : ℚ)) := by
          conv_lhs => rw [hks, hns]; simp only [Nat.add_sub_cancel]
      _ = (((k - 1 + 1 : ℕ) : ℚ) * ((k - 1).factorial : ℚ) /
            (((n - 1 + 1 : ℕ) : ℚ) * ((n - 1).factorial : ℚ))) *
            (((n - 1).choose (k - 1) : ℚ) * ((n - 1 + 1 : ℕ) : ℚ)) := by
          rw [Nat.factorial_succ (k - 1), Nat.factorial_succ (n - 1)]; push_cast; rfl
      _ = ((k - 1 + 1 : ℕ) : ℚ) * (((n - 1).factorial : ℚ)⁻¹ *
            (((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ))) := by
          have hn1 : ((n - 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp
      _ = (k : ℚ) * ((n - k).factorial : ℚ)⁻¹ := by
          rw [← hks]; field_simp; linarith
  have hstep : algebraMap ℚ R ((n : ℚ)⁻¹) *
      ((n : R) * PowerSeries.coeff n ((paperDegLog lam) ^ k)) =
      PowerSeries.coeff n ((paperDegLog lam) ^ k) := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) n, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one, one_mul]
  rw [← hstep, hlag]
  calc algebraMap ℚ R ((n : ℚ)⁻¹) *
          ((k : R) * (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) *
            degBernoulliNumZ lam (n : ℤ) (n - k)))
      = algebraMap ℚ R ((n : ℚ)⁻¹) *
          (((k : R) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) *
            degBernoulliNumZ lam (n : ℤ) (n - k)) := by ring
    _ = algebraMap ℚ R ((n : ℚ)⁻¹) *
          ((algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
            (((n - 1).choose (k - 1) : R) * (n : R))) *
            degBernoulliNumZ lam (n : ℤ) (n - k)) := by rw [← hq]
    _ = algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
          (((n - 1).choose (k - 1) : R) * degBernoulliNumZ lam (n : ℤ) (n - k)) *
          (algebraMap ℚ R ((n : ℚ)⁻¹) * algebraMap ℚ R (n : ℚ)) := by
        rw [map_natCast (algebraMap ℚ R) n]; ring
    _ = algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
          (((n - 1).choose (k - 1) : R) * degBernoulliNumZ lam (n : ℤ) (n - k)) := by
        rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one, mul_one]

/-- Eq. `(17)`: $S_{1,\lambda}(n, k) = \binom{n - 1}{k - 1} \beta_{n - k, \lambda}^{(n)}$ for
$1 \le k \le n$. -/
theorem degStirlingFirst_eq_choose_mul_degBernoulliNumZ (lam : R) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    degStirlingFirst lam n k =
      ((n - 1).choose (k - 1) : R) * degBernoulliNumZ lam (n : ℤ) (n - k) := by
  rw [degStirlingFirst_def, coeff_paperDegLog_pow_eq_degBernoulliNumZ lam hk hkn,
    ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Complex-order form of Eq. `(17)`:
$S_{1,\lambda}(n, k) = \binom{n - 1}{k - 1} \beta_{n - k, \lambda}^{(n)}$ over $\mathbb{C}$. -/
theorem degStirlingFirst_eq_choose_mul_degBernoulliNum (lam : ℂ) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    degStirlingFirst lam n k =
      ((n - 1).choose (k - 1) : ℂ) * degBernoulliNum lam (n : ℂ) (n - k) := by
  rw [← Int.cast_natCast n, degBernoulliNum_intCast]
  exact degStirlingFirst_eq_choose_mul_degBernoulliNumZ lam hk hkn

/-- Eq. `(13)`: $[t^n] \log_\lambda(1 + t) = \frac{1}{n!} \beta_{n - 1, \lambda}^{(n)}$ for
$n \ge 1$. -/
theorem coeff_paperDegLog_eq_degBernoulliNumZ (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (paperDegLog lam) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degBernoulliNumZ lam (n : ℤ) (n - 1) := by
  have h := coeff_paperDegLog_pow_eq_degBernoulliNumZ lam (le_refl 1) hn
  simpa [Nat.factorial_one, one_div] using h

/-- Eq. `(14)`: $S_{1,\lambda}(n, 1) = (\lambda - 1)_{n - 1} = \beta_{n - 1, \lambda}^{(n)}$ for
$n \ge 1$. -/
theorem degStirlingFirst_one_right (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degStirlingFirst lam n 1 = degenerateDescFactorial 1 (lam - 1) (n - 1) ∧
      degStirlingFirst lam n 1 = degBernoulliNumZ lam (n : ℤ) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, ?_⟩
  · rw [degStirlingFirst_def, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      coeff_paperDegLog_succ, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))),
      map_one, one_mul, Nat.add_sub_cancel]
  · have h := degStirlingFirst_eq_choose_mul_degBernoulliNumZ lam (le_refl 1) hn
    simpa [Nat.add_sub_cancel] using h

/-- Eq. `(18)` (first column):
$S_1(n, 1) = (-1)^{n - 1}(n - 1)! = B_{n - 1}^{(n)}$ for $n \ge 1$. -/
theorem signedStirlingFirst_one_right_eq_degBernoulliNumZ {n : ℕ} (hn : 1 ≤ n) :
    (Nat.signedStirlingFirst n 1 : R) = (-1 : R) ^ (n - 1) * ((n - 1).factorial : R) ∧
      (Nat.signedStirlingFirst n 1 : R) = degBernoulliNumZ (0 : R) (n : ℤ) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, ?_⟩
  · simp [Nat.signedStirlingFirst_one_right]
  · rw [← degStirlingFirst_zero_left]
    exact (degStirlingFirst_one_right (0 : R) (by omega)).2

/-- Eq. `(18)` (general column): $S_1(n, k) = \binom{n - 1}{k - 1} B_{n - k}^{(n)}$ for
$1 \le k \le n$. -/
theorem signedStirlingFirst_eq_choose_mul_degBernoulliNumZ {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.signedStirlingFirst n k : R) =
      ((n - 1).choose (k - 1) : R) * degBernoulliNumZ (0 : R) (n : ℤ) (n - k) := by
  rw [← degStirlingFirst_zero_left]
  exact degStirlingFirst_eq_choose_mul_degBernoulliNumZ (0 : R) hk hkn

end DegenerateTheory

end Papers.arxiv_2602_00467

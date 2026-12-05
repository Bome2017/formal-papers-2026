module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2609_18692.RegisterProgram
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exponential Operators, BCH Identity, and Single-Access Implementations

This module formalizes Sections 2.3 and 2.4 of Antoine Vinciguerra, *An Operator Approach to
Register Programs for Catalytic Computing* (`arXiv:2609.18692`).

## Main definitions

* `Papers.arxiv_2609_18692.opComm`: the commutator `[P, Q] = P * Q - Q * P` in `Module.End K M`.
* `Papers.arxiv_2609_18692.expZero`: formal exponential `exp(S)` of a zero-constant-term power
  series `S ∈ PowerSeries (Module.End K M)`.
* `Papers.arxiv_2609_18692.expOp`: formal exponential `exp(x P) = ∑ (x^n / n!) P^n`.
* `Papers.arxiv_2609_18692.IsLocallyNilpotent`: local nilpotence of a `K`-derivation.
* `Papers.arxiv_2609_18692.expDerivMvPoly`: polynomial action of `exp(x δ)` on
  `MvPolynomial (Fin r) K`.

## Main results

* `Papers.arxiv_2609_18692.exponentials_commutativity` (`exponentials_commutativity`):
  `exp(0) = 1`, `exp(x P) * exp(-x P) = 1`, and `[P, Q] = 0 → exp(x P) * exp(x Q) = exp(x(P+Q))`.
* `Papers.arxiv_2609_18692.linear_conjugation_exponential` (`eq:linear-conjugation-exponential`):
  conjugation identity `Φ * exp(x P) * Φ⁻¹ = exp(x (Φ * P * Φ⁻¹))`.
* `Papers.arxiv_2609_18692.bch_commute` (`bch_commute`): Campbell–Baker–Hausdorff identity when
  `[[P, Q], P] = [[P, Q], Q] = 0`.
* `Papers.arxiv_2609_18692.exp_properties` (`exp_properties`): for a locally nilpotent
  derivation `δ`, `exp(x δ)` is a polynomial algebra automorphism with inverse `exp(-x δ)`.
* `Papers.arxiv_2609_18692.one_call_implementation` (`lem:one-call-implementation`): any
  triangular locally nilpotent derivation with `δ(O) = c ≠ 0` is conjugate by an explicit
  triangular polynomial automorphism to `O ← O + c x` and implementable with one input access.
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial PowerSeries Finset

/-! ### Formal power series of linear endomorphisms (Section 2.3) -/

section EndOperators

variable {K : Type*} [Field K] [CharZero K]
variable {M : Type*} [AddCommGroup M] [Module K M]

omit [CharZero K] in
private theorem ps_coeff_smul (c : K) (F : PowerSeries (Module.End K M)) (n : ℕ) :
    PowerSeries.coeff n (c • F) = c • PowerSeries.coeff n F := rfl

omit [CharZero K] in
private theorem end_mul_apply (f g : Module.End K M) (x : M) : (f * g) x = f (g x) := rfl

omit [CharZero K] in
private theorem end_one_apply (x : M) : (1 : Module.End K M) x = x := rfl

/-- Commutator `[P, Q] = P Q - Q P` in `Module.End K M`. -/
def opComm (P Q : Module.End K M) : Module.End K M :=
  P * Q - Q * P

omit [CharZero K] in
theorem opComm_def (P Q : Module.End K M) : opComm P Q = P * Q - Q * P := by simp [opComm]

omit [CharZero K] in
theorem opComm_eq_zero_iff (P Q : Module.End K M) : opComm P Q = 0 ↔ P * Q = Q * P :=
  sub_eq_zero

omit [CharZero K] in
/-- Multiplication of monomials in a (possibly noncommutative) power series ring. -/
theorem monomial_mul_monomial_ps (m n : ℕ) (a b : Module.End K M) :
    PowerSeries.monomial m a * PowerSeries.monomial n b = PowerSeries.monomial (m + n) (a * b) := by
  ext k : 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hk : k = m + n
  · subst hk
    rw [ite_eq_left rfl, Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      rw [PowerSeries.coeff_monomial, ite_eq_right hjm, zero_mul]
    · intro hm; simp only [Finset.mem_range, not_lt] at hm; omega
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [PowerSeries.coeff_monomial]
    by_cases hjm : j = m
    · subst hjm
      have hkj : k - j ≠ n := by have := Finset.mem_range.mp hj; omega
      simp [hkj]
    · simp [hjm]

/-- Formal derivative `∂_x` on `PowerSeries (Module.End K M)`. -/
noncomputable def psDeriv (F : PowerSeries (Module.End K M)) : PowerSeries (Module.End K M) :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : K) • PowerSeries.coeff (n + 1) F

omit [CharZero K] in
@[simp] theorem coeff_psDeriv (n : ℕ) (F : PowerSeries (Module.End K M)) :
    PowerSeries.coeff n (psDeriv F) = ((n + 1 : ℕ) : K) • PowerSeries.coeff (n + 1) F := by
  simp [psDeriv]

omit [CharZero K] in
theorem psDeriv_add (F G : PowerSeries (Module.End K M)) :
    psDeriv (F + G) = psDeriv F + psDeriv G := by ext n : 1; simp [smul_add]

omit [CharZero K] in
theorem psDeriv_sub (F G : PowerSeries (Module.End K M)) :
    psDeriv (F - G) = psDeriv F - psDeriv G := by ext n : 1; simp [smul_sub]

omit [CharZero K] in
theorem psDeriv_zero : psDeriv (0 : PowerSeries (Module.End K M)) = 0 := by ext n : 1; simp

omit [CharZero K] in
theorem psDeriv_C (P : Module.End K M) : psDeriv (PowerSeries.C P) = 0 := by ext n : 1; simp

omit [CharZero K] in
theorem psDeriv_mul (F G : PowerSeries (Module.End K M)) :
    psDeriv (F * G) = psDeriv F * G + F * psDeriv G := by
  ext n : 1
  simp only [coeff_psDeriv, map_add, PowerSeries.coeff_mul]
  rw [Finset.smul_sum]
  have h1 :
      ∑ p ∈ antidiagonal (n + 1),
        ((n + 1 : ℕ) : K) • (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) =
      (∑ p ∈ antidiagonal (n + 1),
        ((p.1 : ℕ) : K) • (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)) +
      (∑ p ∈ antidiagonal (n + 1),
        ((p.2 : ℕ) : K) • (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    rw [← add_smul, ← Nat.cast_add, hsum]
  rw [h1]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsub : n + 1 - (k + 1) = n - k := by omega
    simp only [hsub, smul_mul_assoc]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [tsub_self, Nat.cast_zero, zero_smul, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    simp only [hsub, mul_smul_comm]

omit [CharZero K] in
theorem psDeriv_pow_of_comm {S : PowerSeries (Module.End K M)}
    (hcomm : S * psDeriv S = psDeriv S * S) (k : ℕ) :
    psDeriv (S ^ k) = (k : K) • (psDeriv S * S ^ (k - 1)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul]; ext n : 1; simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ, psDeriv_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hcomm_pow : ∀ m : ℕ, S ^ m * psDeriv S = psDeriv S * S ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, mul_assoc, hcomm, ← mul_assoc, ihm, mul_assoc, ← pow_succ]
      rw [hcomm_pow (k + 1)]
      ext n : 1
      have hmul : (((k + 1 : ℕ) : K) • (psDeriv S * S ^ k)) * S =
          ((k + 1 : ℕ) : K) • (psDeriv S * S ^ (k + 1)) := by
        rw [smul_mul_assoc, mul_assoc, ← pow_succ]
      rw [hmul, map_add, ps_coeff_smul, ps_coeff_smul]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Uniqueness of formal power series solutions to the linear ODE `F' = A * F`. -/
theorem eq_of_psDeriv_eq_mul {A F G : PowerSeries (Module.End K M)}
    (hF : psDeriv F = A * F) (hG : psDeriv G = A * G)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G) : F = G := by
  ext n : 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact h0
    | succ n =>
      have hdiff : psDeriv (F - G) = A * (F - G) := by rw [psDeriv_sub, hF, hG, mul_sub]
      have hc := congrArg (PowerSeries.coeff n) hdiff
      rw [coeff_psDeriv, PowerSeries.coeff_mul] at hc
      have hzero : ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (F - G) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [map_sub, ih p.2 hp2, sub_self, mul_zero]
      rw [hzero] at hc
      have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfg : PowerSeries.coeff (n + 1) (F - G) = 0 := by
        have := congrArg (fun x => ((n + 1 : ℕ) : K)⁻¹ • x) hc
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
        exact this
      exact sub_eq_zero.mp (by simpa [map_sub] using hfg)

omit [CharZero K] in
/-- If `constantCoeff S = 0`, then `(S ^ k).coeff n = 0` for all `k > n`. -/
theorem coeff_pow_eq_zero_of_lt {S : PowerSeries (Module.End K M)}
    (h0 : PowerSeries.constantCoeff S = 0) {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (S ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hp1 : p.1 < k := by omega
      rw [ih hp1, zero_mul]

/-- Formal exponential `exp(S) = ∑_{k ≥ 0} (1/k!) S^k` for `S` with zero constant term. -/
noncomputable def expZero (S : PowerSeries (Module.End K M)) : PowerSeries (Module.End K M) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), ((k.factorial : K)⁻¹) • PowerSeries.coeff n (S ^ k)

omit [CharZero K] in
theorem coeff_expZero (S : PowerSeries (Module.End K M)) (n : ℕ) :
    PowerSeries.coeff n (expZero S) =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : K)⁻¹) • PowerSeries.coeff n (S ^ k) := by
  simp [expZero]

omit [CharZero K] in
theorem coeff_expZero_eq_sum_of_le {S : PowerSeries (Module.End K M)}
    (h0 : PowerSeries.constantCoeff S = 0) {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (expZero S) =
      ∑ k ∈ Finset.range (N + 1), ((k.factorial : K)⁻¹) • PowerSeries.coeff n (S ^ k) := by
  rw [coeff_expZero]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk => ?_
  have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [coeff_pow_eq_zero_of_lt h0 hlt, smul_zero]

omit [CharZero K] in
@[simp] theorem constantCoeff_expZero (S : PowerSeries (Module.End K M)) :
    PowerSeries.constantCoeff (expZero S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expZero]
  simp

omit [CharZero K] in
theorem expZero_zero : expZero (0 : PowerSeries (Module.End K M)) = 1 := by
  ext n : 1
  rw [coeff_expZero, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

theorem expZero_add_of_comm {S₁ S₂ : PowerSeries (Module.End K M)}
    (h1 : PowerSeries.constantCoeff S₁ = 0) (h2 : PowerSeries.constantCoeff S₂ = 0)
    (hcomm : S₁ * S₂ = S₂ * S₁) :
    expZero S₁ * expZero S₂ = expZero (S₁ + S₂) := by
  have hcomm' : Commute S₁ S₂ := hcomm
  ext n : 1
  rw [PowerSeries.coeff_mul, coeff_expZero]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : K)⁻¹) • PowerSeries.coeff n ((S₁ + S₂) ^ k) =
      ∑ p ∈ antidiagonal n,
        (∑ i ∈ Finset.range (p.1 + 1), ((i.factorial : K)⁻¹) • PowerSeries.coeff p.1 (S₁ ^ i)) *
        (∑ j ∈ Finset.range (p.2 + 1), ((j.factorial : K)⁻¹) • PowerSeries.coeff p.2 (S₂ ^ j)) := by
    have hstep1 :
        ∑ k ∈ Finset.range (n + 1), ((k.factorial : K)⁻¹) • PowerSeries.coeff n ((S₁ + S₂) ^ k) =
        ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k,
          ((ij.1.factorial : K)⁻¹ * (ij.2.factorial : K)⁻¹) •
            PowerSeries.coeff n (S₁ ^ ij.1 * S₂ ^ ij.2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcomm'.add_pow, map_sum, Finset.smul_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • PowerSeries.coeff n (S₁ ^ i * S₂ ^ j))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnsmul : S₁ ^ i * S₂ ^ (k - i) * (k.choose i : PowerSeries (Module.End K M)) =
          (k.choose i) • (S₁ ^ i * S₂ ^ (k - i)) := by
        rw [nsmul_eq_mul']
      rw [hnsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul]
      congr 1
      have hcho := Nat.choose_mul_factorial_mul_factorial hik
      have hfac_k : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac_i : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfac_ki : ((k - i).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      have hchoK : (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) =
          (k.factorial : K) := by exact_mod_cast hcho
      field_simp [hfac_k, hfac_i, hfac_ki]
      linear_combination hchoK
    rw [hstep1]
    have hvan : ∀ i j : ℕ, n < i + j → PowerSeries.coeff n (S₁ ^ i * S₂ ^ j) = 0 := by
      intro i j hij
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases hpi : p.1 < i
      · rw [coeff_pow_eq_zero_of_lt h1 hpi, zero_mul]
      · have hpj : p.2 < j := by omega
        rw [coeff_pow_eq_zero_of_lt h2 hpj, mul_zero]
    have hstep2 :
        ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k,
          ((ij.1.factorial : K)⁻¹ * (ij.2.factorial : K)⁻¹) •
            PowerSeries.coeff n (S₁ ^ ij.1 * S₂ ^ ij.2) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) •
            PowerSeries.coeff n (S₁ ^ i * S₂ ^ j) := by
      rw [← Finset.sum_product']
      have hbij :
          ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k,
            ((ij.1.factorial : K)⁻¹ * (ij.2.factorial : K)⁻¹) •
              PowerSeries.coeff n (S₁ ^ ij.1 * S₂ ^ ij.2) =
          ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij => ij.1 + ij.2 ≤ n),
            ((ij.1.factorial : K)⁻¹ * (ij.2.factorial : K)⁻¹) •
              PowerSeries.coeff n (S₁ ^ ij.1 * S₂ ^ ij.2) := by
        rw [← Finset.sum_sigma (Finset.range (n + 1)) antidiagonal
          (fun x => ((x.2.1.factorial : K)⁻¹ * (x.2.2.factorial : K)⁻¹) •
            PowerSeries.coeff n (S₁ ^ x.2.1 * S₂ ^ x.2.2))]
        refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro x hx y hy hxy
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx hy
          exact Sigma.ext
            (hx.2.symm.trans ((congrArg (fun p : ℕ × ℕ => p.1 + p.2) hxy).trans hy.2))
            (heq_of_eq hxy)
        · intro ij hij
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
          exact ⟨⟨ij.1 + ij.2, ij⟩, by simp [Finset.mem_sigma, Finset.mem_antidiagonal]; omega, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot => ?_
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      rw [hvan ij.1 ij.2 (hnot hij), smul_zero]
    rw [hstep2]
    calc
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) •
            PowerSeries.coeff n (S₁ ^ i * S₂ ^ j)
        = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ p ∈ antidiagonal n,
            ((i.factorial : K)⁻¹ • PowerSeries.coeff p.1 (S₁ ^ i)) *
            ((j.factorial : K)⁻¹ • PowerSeries.coeff p.2 (S₂ ^ j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [PowerSeries.coeff_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [smul_mul_smul_comm]
      _ = ∑ p ∈ antidiagonal n,
            (∑ i ∈ Finset.range (n + 1),
              ((i.factorial : K)⁻¹) • PowerSeries.coeff p.1 (S₁ ^ i)) *
            (∑ j ∈ Finset.range (n + 1),
              ((j.factorial : K)⁻¹) • PowerSeries.coeff p.2 (S₂ ^ j)) := by
            have hswap :
                ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ p ∈ antidiagonal n,
                  ((i.factorial : K)⁻¹ • PowerSeries.coeff p.1 (S₁ ^ i)) *
                  ((j.factorial : K)⁻¹ • PowerSeries.coeff p.2 (S₂ ^ j)) =
                ∑ p ∈ antidiagonal n, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
                  ((i.factorial : K)⁻¹ • PowerSeries.coeff p.1 (S₁ ^ i)) *
                  ((j.factorial : K)⁻¹ • PowerSeries.coeff p.2 (S₂ ^ j)) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ p ∈ antidiagonal n,
            (∑ i ∈ Finset.range (p.1 + 1),
              ((i.factorial : K)⁻¹) • PowerSeries.coeff p.1 (S₁ ^ i)) *
            (∑ j ∈ Finset.range (p.2 + 1),
              ((j.factorial : K)⁻¹) • PowerSeries.coeff p.2 (S₂ ^ j)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            rw [← coeff_expZero, ← coeff_expZero,
              ← coeff_expZero_eq_sum_of_le h1 (by omega : p.1 ≤ n),
              ← coeff_expZero_eq_sum_of_le h2 (by omega : p.2 ≤ n)]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_expZero, coeff_expZero]

theorem psDeriv_expZero_of_comm {S : PowerSeries (Module.End K M)}
    (h0 : PowerSeries.constantCoeff S = 0) (hcomm : S * psDeriv S = psDeriv S * S) :
    psDeriv (expZero S) = psDeriv S * expZero S := by
  ext n : 1
  rw [coeff_psDeriv, coeff_expZero, PowerSeries.coeff_mul]
  rw [Finset.smul_sum, Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, smul_zero, add_zero]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1 : ℕ) : K) • (((k + 1).factorial : K)⁻¹ • PowerSeries.coeff (n + 1) (S ^ (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : K)⁻¹) • PowerSeries.coeff n (psDeriv S * S ^ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpd := congrArg (PowerSeries.coeff n) (psDeriv_pow_of_comm hcomm (k + 1))
    rw [coeff_psDeriv, Nat.add_sub_cancel] at hpd
    rw [smul_smul, mul_comm, ← smul_smul, hpd, ps_coeff_smul, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]
  rw [hterm]
  calc
    ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : K)⁻¹) • PowerSeries.coeff n (psDeriv S * S ^ k)
      = ∑ k ∈ Finset.range (n + 1), ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (psDeriv S) *
            (((k.factorial : K)⁻¹) • PowerSeries.coeff p.2 (S ^ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [PowerSeries.coeff_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_smul_comm]
    _ = ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (psDeriv S) *
            (∑ k ∈ Finset.range (n + 1),
              ((k.factorial : K)⁻¹) • PowerSeries.coeff p.2 (S ^ k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (psDeriv S) * PowerSeries.coeff p.2 (expZero S) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          rw [← coeff_expZero_eq_sum_of_le h0 (by omega : p.2 ≤ n)]

/-- Formal exponential `exp(x P) = ∑_{n ≥ 0} (x^n / n!) P^n` in `PowerSeries (Module.End K M)`. -/
noncomputable def expOp (P : Module.End K M) : PowerSeries (Module.End K M) :=
  PowerSeries.mk fun n => ((n.factorial : K)⁻¹) • (P ^ n)

omit [CharZero K] in
@[simp] theorem coeff_expOp (P : Module.End K M) (n : ℕ) :
    PowerSeries.coeff n (expOp P) = ((n.factorial : K)⁻¹) • (P ^ n) := by simp [expOp]

omit [CharZero K] in
@[simp] theorem constantCoeff_expOp (P : Module.End K M) :
    PowerSeries.constantCoeff (expOp P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expOp]; simp

omit [CharZero K] in
theorem expOp_eq_expZero (P : Module.End K M) :
    expOp P = expZero (PowerSeries.monomial 1 P) := by
  ext n : 1
  rw [coeff_expOp, coeff_expZero]
  have hpow : ∀ k : ℕ, (PowerSeries.monomial 1 P) ^ k = PowerSeries.monomial k (P ^ k) := by
    intro k
    induction k with
    | zero => ext m : 1; simp [PowerSeries.coeff_one]
    | succ k ih => rw [pow_succ, ih, pow_succ, monomial_mul_monomial_ps]
  rw [Finset.sum_eq_single n]
  · rw [hpow n, PowerSeries.coeff_monomial, ite_eq_left rfl]
  · intro k _ hkn
    rw [hpow k, PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hkn), smul_zero]
  · intro hn; simp at hn

theorem psDeriv_expOp (P : Module.End K M) :
    psDeriv (expOp P) = PowerSeries.C P * expOp P := by
  ext n : 1
  rw [coeff_psDeriv, coeff_expOp, PowerSeries.coeff_C_mul, coeff_expOp, pow_succ',
    Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul_comm, smul_smul]
  congr 1
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

/-- **Lemma 2.4** (`exponentials_commutativity` of `arXiv:2609.18692`):
`exp(0) = 1`, `exp(x P) * exp(-x P) = 1`, and `[P, Q] = 0 → exp(x P) * exp(x Q) = exp(x(P+Q))`. -/
theorem exponentials_commutativity (P Q : Module.End K M) :
    expOp (0 : Module.End K M) = 1 ∧
    expOp P * expOp (-P) = 1 ∧
    (opComm P Q = 0 → expOp P * expOp Q = expOp (P + Q)) := by
  have hadd : ∀ A B : Module.End K M, A * B = B * A → expOp A * expOp B = expOp (A + B) := by
    intro A B hAB
    rw [expOp_eq_expZero, expOp_eq_expZero, expOp_eq_expZero]
    have hmon_add : PowerSeries.monomial 1 (A + B) =
        PowerSeries.monomial 1 A + PowerSeries.monomial 1 B := by ext n : 1; simp
    rw [hmon_add]
    apply expZero_add_of_comm
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]; simp
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]; simp
    · rw [monomial_mul_monomial_ps, monomial_mul_monomial_ps, hAB]
  refine ⟨?_, ?_, fun h => hadd P Q ((opComm_eq_zero_iff P Q).mp h)⟩
  · rw [expOp_eq_expZero]
    have : PowerSeries.monomial 1 (0 : Module.End K M) = 0 := by ext n : 1; simp
    rw [this, expZero_zero]
  · rw [hadd P (-P) (by simp), add_neg_cancel, expOp_eq_expZero]
    have : PowerSeries.monomial 1 (0 : Module.End K M) = 0 := by ext n : 1; simp
    rw [this, expZero_zero]

omit [CharZero K] in
/-- **Equation (2)** (`eq:linear-conjugation-exponential` of `arXiv:2609.18692`):
conjugation of powers and formal exponentials by an invertible `K`-linear map `Φ`. -/
theorem linear_conjugation_exponential (Φ : M ≃ₗ[K] M) (P : Module.End K M) :
    (∀ n : ℕ, (Φ.toLinearMap * P * Φ.symm.toLinearMap) ^ n =
      Φ.toLinearMap * P ^ n * Φ.symm.toLinearMap) ∧
    PowerSeries.C Φ.toLinearMap * expOp P * PowerSeries.C Φ.symm.toLinearMap =
      expOp (Φ.toLinearMap * P * Φ.symm.toLinearMap) := by
  have hinv1 : Φ.symm.toLinearMap * Φ.toLinearMap = 1 := by ext x; simp
  have hinv2 : Φ.toLinearMap * Φ.symm.toLinearMap = 1 := by ext x; simp
  have hpow : ∀ n : ℕ, (Φ.toLinearMap * P * Φ.symm.toLinearMap) ^ n =
      Φ.toLinearMap * P ^ n * Φ.symm.toLinearMap := by
    intro n
    induction n with
    | zero => simp [hinv2]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        Φ.toLinearMap * P ^ n * Φ.symm.toLinearMap * (Φ.toLinearMap * P * Φ.symm.toLinearMap)
          = Φ.toLinearMap * P ^ n * (Φ.symm.toLinearMap * Φ.toLinearMap) * P *
              Φ.symm.toLinearMap := by simp only [mul_assoc]
        _ = Φ.toLinearMap * (P ^ n * P) * Φ.symm.toLinearMap := by
              rw [hinv1, mul_one]; simp only [mul_assoc]
  refine ⟨hpow, ?_⟩
  ext n : 1
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coeff_expOp, coeff_expOp, hpow n]
  rw [mul_smul_comm, smul_mul_assoc]

/-- **Proposition 2.5** (`bch_commute` of `arXiv:2609.18692`, Campbell–Baker–Hausdorff identity):
if `[[P, Q], P] = 0` and `[[P, Q], Q] = 0`, then
`exp(x P) * exp(x Q) = exp(x (P + Q) + (x^2 / 2) [P, Q])`. -/
theorem bch_commute {P Q : Module.End K M}
    (hP : opComm (opComm P Q) P = 0) (hQ : opComm (opComm P Q) Q = 0) :
    expOp P * expOp Q =
      expZero (PowerSeries.monomial 1 (P + Q) +
        PowerSeries.monomial 2 (((2 : K)⁻¹) • opComm P Q)) := by
  set C := opComm P Q
  have hCP : C * P = P * C := (opComm_eq_zero_iff C P).mp hP
  have hCQ : C * Q = Q * C := (opComm_eq_zero_iff C Q).mp hQ
  have hPQ : P * Q = Q * P + C := by simp only [C, opComm]; abel
  have hPnQ : ∀ n : ℕ, P ^ n * Q = Q * P ^ n + (n : K) • (P ^ (n - 1) * C) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hPQ, mul_add, ← mul_assoc, ih, add_mul, mul_assoc, ← pow_succ]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have h1 : ((n + 1 : ℕ) : K) • (P ^ n * C) * P =
            ((n + 1 : ℕ) : K) • (P ^ (n + 1) * C) := by
          rw [smul_mul_assoc, mul_assoc, hCP, ← mul_assoc, ← pow_succ]
        rw [h1]
        have h2 : ((n + 1 : ℕ) : K) • (P ^ (n + 1) * C) + P ^ (n + 1) * C =
            ((n + 1 + 1 : ℕ) : K) • (P ^ (n + 1) * C) := by
          rw [show ((n + 1 + 1 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 by push_cast; ring,
            add_smul, one_smul]
        rw [add_assoc, h2]
  have hexpQ : expOp P * PowerSeries.C Q =
      (PowerSeries.C Q + PowerSeries.monomial 1 C) * expOp P := by
    ext n : 1
    rw [PowerSeries.coeff_mul_C, coeff_expOp, add_mul, map_add, PowerSeries.coeff_C_mul,
      coeff_expOp, smul_mul_assoc, hPnQ n, smul_add, mul_smul_comm]
    congr 1
    cases n with
    | zero =>
      rw [PowerSeries.coeff_mul]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_monomial,
        Nat.zero_ne_one, ↓reduceIte, zero_mul, Nat.cast_zero, zero_smul, smul_zero]
    | succ n =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single 1]
      · simp only [PowerSeries.coeff_monomial, ↓reduceIte, Nat.add_sub_cancel, coeff_expOp]
        rw [smul_smul, mul_smul_comm]
        have hCPn : C * P ^ n = P ^ n * C := by
          induction n with
          | zero => simp
          | succ m ihm => rw [pow_succ, ← mul_assoc, ihm, mul_assoc, hCP, ← mul_assoc, ← pow_succ]
        rw [hCPn]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]
      · intro b _ hb1
        rw [PowerSeries.coeff_monomial, ite_eq_right hb1, zero_mul]
      · intro h1; simp at h1
  let A : PowerSeries (Module.End K M) :=
    PowerSeries.C (P + Q) + PowerSeries.monomial 1 C
  let S : PowerSeries (Module.End K M) :=
    PowerSeries.monomial 1 (P + Q) + PowerSeries.monomial 2 (((2 : K)⁻¹) • C)
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [S, map_add, PowerSeries.coeff_monomial]
    norm_num
  have hSd : psDeriv S = A := by
    ext n : 1
    simp only [S, A, coeff_psDeriv, map_add, PowerSeries.coeff_monomial, PowerSeries.coeff_C]
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [smul_smul]
      | succ n => simp
  have hC0 : ∀ X : Module.End K M, PowerSeries.C X = PowerSeries.monomial 0 X := by
    intro X; ext n : 1; by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]
  have hScomm : S * psDeriv S = psDeriv S * S := by
    rw [hSd]
    have hC_PQ : C * (P + Q) = (P + Q) * C := by
      rw [mul_add, add_mul, hCP, hCQ]
    simp only [S, A, hC0 (P + Q)]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [monomial_mul_monomial_ps, Nat.add_zero, Nat.zero_add, smul_mul_assoc, mul_smul_comm]
    rw [hC_PQ, show (1 : ℕ) + 2 = 2 + 1 by rfl]
    abel
  have hLHS : psDeriv (expOp P * expOp Q) = A * (expOp P * expOp Q) := by
    rw [psDeriv_mul, psDeriv_expOp, psDeriv_expOp, ← mul_assoc, hexpQ, mul_assoc, mul_assoc,
      ← add_mul]
    congr 1
    simp [A, add_assoc]
  have hRHS : psDeriv (expZero S) = A * expZero S := by
    rw [psDeriv_expZero_of_comm hS0 hScomm, hSd]
  exact eq_of_psDeriv_eq_mul hLHS hRHS (by simp)

end EndOperators

/-! ### Locally nilpotent derivations and single-access implementations (Section 2.4) -/

section LocallyNilpotent

variable {K : Type*} [Field K] [CharZero K]

/-- A `K`-derivation `δ : Derivation K A A` is **locally nilpotent** if every `h ∈ A` is
annihilated by some iterate `δ^N` (Definition 2.3 of `arXiv:2609.18692`). -/
abbrev IsLocallyNilpotent {A : Type*} [CommRing A] [Algebra K A] (δ : Derivation K A A) : Prop :=
  ∀ h : A, ∃ N : ℕ, (δ.toLinearMap ^ N) h = 0

omit [CharZero K] in
/-- Helper: application of `(δ.toLinearMap ^ (n + 1))` as `δ ((δ.toLinearMap ^ n) x)`. -/
private theorem deriv_pow_succ_apply {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (n : ℕ) (x : A) :
    (δ.toLinearMap ^ (n + 1)) x = δ ((δ.toLinearMap ^ n) x) := by
  rw [pow_succ', end_mul_apply]
  rfl

omit [CharZero K] in
/-- Generalized Leibniz rule for iterates of a `K`-derivation. -/
theorem derivation_pow_mul {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (n : ℕ) (g h : A) :
    (δ.toLinearMap ^ n) (g * h) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n - k)) h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [deriv_pow_succ_apply, ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        δ ((n.choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n - k)) h)) =
        (n.choose k : A) * ((δ.toLinearMap ^ (k + 1)) g * (δ.toLinearMap ^ (n - k)) h) +
        (n.choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n - k + 1)) h) := by
      intro k _
      have hnat : δ (n.choose k : A) = 0 := by
        rw [← map_natCast (algebraMap K A), Derivation.map_algebraMap]
      rw [Derivation.leibniz, hnat, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        ← deriv_pow_succ_apply, ← deriv_pow_succ_apply]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (f := fun k =>
      ((n + 1).choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n + 1 - k)) h))]
    rw [Finset.sum_range_succ' (f := fun k =>
      ((n + 1).choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n + 1 - k)) h))]
    rw [Finset.sum_range_succ (f := fun k =>
      (n.choose k : A) * ((δ.toLinearMap ^ (k + 1)) g * (δ.toLinearMap ^ (n - k)) h))]
    rw [Finset.sum_range_succ' (f := fun k =>
      (n.choose k : A) * ((δ.toLinearMap ^ k) g * (δ.toLinearMap ^ (n - k + 1)) h))]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, Nat.sub_zero,
      Nat.choose_zero_right, pow_zero, end_one_apply]
    have hmid :
        (∑ x ∈ Finset.range n,
          (n.choose x : A) * ((δ.toLinearMap ^ (x + 1)) g * (δ.toLinearMap ^ (n - x)) h)) +
        (∑ x ∈ Finset.range n,
          (n.choose (x + 1) : A) *
            ((δ.toLinearMap ^ (x + 1)) g * (δ.toLinearMap ^ (n - (x + 1) + 1)) h)) =
        ∑ x ∈ Finset.range n,
          ((n + 1).choose (x + 1) : A) *
            ((δ.toLinearMap ^ (x + 1)) g * (δ.toLinearMap ^ (n + 1 - (x + 1))) h) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxn : x < n := Finset.mem_range.mp hx
      have hsub1 : n - (x + 1) + 1 = n - x := by omega
      have hsub2 : n + 1 - (x + 1) = n - x := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [← hmid]; ring

omit [CharZero K] in
/-- If `(δ^N) h = 0`, then `(δ^n) h = 0` for all `n ≥ N`. -/
theorem derivation_pow_eq_zero_of_le {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) {h : A} {N n : ℕ} (hN : (δ.toLinearMap ^ N) h = 0) (hn : N ≤ n) :
    (δ.toLinearMap ^ n) h = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, end_mul_apply, hN, map_zero]

/-- For a locally nilpotent derivation `δ` on `A`, `expDerivPoly δ h ∈ A[X]` is the finite
polynomial `∑_{n ≥ 0} ((n!)⁻¹ • δ^n h) X^n`. -/
noncomputable def expDerivPoly {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (h : A) : A[X] :=
  let N := (hln h).choose
  ∑ n ∈ Finset.range N, Polynomial.monomial n (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) h)

omit [CharZero K] in
theorem coeff_expDerivPoly {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (h : A) (n : ℕ) :
    (expDerivPoly δ hln h).coeff n = ((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) h := by
  unfold expDerivPoly; change Polynomial.lcoeff A n _ = _; rw [map_sum]
  set N := (hln h).choose
  have hN : (δ.toLinearMap ^ N) h = 0 := (hln h).choose_spec
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · push Not at hn
    rw [derivation_pow_eq_zero_of_le δ hN hn, smul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≠ n := by have := Finset.mem_range.mp hb; omega
    simp [Polynomial.coeff_monomial, hbn]

omit [CharZero K] in
theorem expDerivPoly_eq_sum {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) {h : A} {N : ℕ}
    (hN : (δ.toLinearMap ^ N) h = 0) :
    expDerivPoly δ hln h =
      ∑ n ∈ Finset.range N,
        Polynomial.monomial n (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) h) := by
  ext n
  rw [coeff_expDerivPoly]; change _ = Polynomial.lcoeff A n _; rw [map_sum]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · push Not at hn
    rw [derivation_pow_eq_zero_of_le δ hN hn, smul_zero]; symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≠ n := by have := Finset.mem_range.mp hb; omega
    simp [Polynomial.coeff_monomial, hbn]

omit [CharZero K] in
theorem expDerivPoly_add {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (g h : A) :
    expDerivPoly δ hln (g + h) = expDerivPoly δ hln g + expDerivPoly δ hln h := by
  ext n; simp [coeff_expDerivPoly, map_add, smul_add]

omit [CharZero K] in
theorem expDerivPoly_smul {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (c : K) (h : A) :
    expDerivPoly δ hln (c • h) = Polynomial.C (algebraMap K A c) * expDerivPoly δ hln h := by
  ext n
  rw [coeff_expDerivPoly, Polynomial.coeff_C_mul, coeff_expDerivPoly, map_smul,
    ← Algebra.smul_def, smul_comm]

omit [CharZero K] in
theorem expDerivPoly_one {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) :
    expDerivPoly δ hln 1 = 1 := by
  ext n
  rw [coeff_expDerivPoly, Polynomial.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), pow_succ, end_mul_apply]
    change ((n + 1).factorial : K)⁻¹ • (δ.toLinearMap ^ n) (δ 1) = 0; simp

/-- **Lemma 2.6** (`exp_properties` of `arXiv:2609.18692`, multiplicative property):
for a locally nilpotent derivation `δ`, `exp(x δ)(g * h) = exp(x δ)(g) * exp(x δ)(h)`. -/
theorem expDerivPoly_mul {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (g h : A) :
    expDerivPoly δ hln (g * h) = expDerivPoly δ hln g * expDerivPoly δ hln h := by
  ext n
  rw [coeff_expDerivPoly, Polynomial.coeff_mul, derivation_pow_mul, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (expDerivPoly δ hln g).coeff i * (expDerivPoly δ hln h).coeff j)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_expDerivPoly, coeff_expDerivPoly, smul_mul_smul_comm]
  rw [← map_natCast (algebraMap K A), ← Algebra.smul_def, smul_smul]
  congr 1
  have hcho := Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hchoK : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := by exact_mod_cast hcho
  field_simp [hfn, hfk, hfnk]
  linear_combination hchoK

omit [CharZero K] in
/-- Negation of a locally nilpotent derivation is locally nilpotent. -/
theorem isLocallyNilpotent_neg {A : Type*} [CommRing A] [Algebra K A]
    {δ : Derivation K A A} (hln : IsLocallyNilpotent δ) : IsLocallyNilpotent (-δ) := by
  intro h
  obtain ⟨N, hN⟩ := hln h
  refine ⟨N, ?_⟩
  have hpow : ∀ n : ℕ, ((-δ).toLinearMap ^ n) h = (-1 : K) ^ n • (δ.toLinearMap ^ n) h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [deriv_pow_succ_apply, ih, (-δ).map_smul, deriv_pow_succ_apply, pow_succ', mul_smul]
      change (-1 : K) ^ n • (-δ ((δ.toLinearMap ^ n) h)) = _; simp
  rw [hpow N, hN, smul_zero]

/-- `K`-algebra homomorphism `A →ₐ[K] A[X]` induced by `exp(x δ)`. -/
noncomputable def expDerivAlgHom {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) : A →ₐ[K] A[X] where
  toFun := expDerivPoly δ hln
  map_one' := expDerivPoly_one δ hln
  map_mul' := expDerivPoly_mul δ hln
  map_zero' := by ext n; simp [coeff_expDerivPoly]
  map_add' := expDerivPoly_add δ hln
  commutes' c := by
    ext n
    rw [coeff_expDerivPoly]
    cases n with
    | zero => simp [Algebra.algebraMap_eq_smul_one]
    | succ n =>
      rw [pow_succ, end_mul_apply]
      change ((n + 1).factorial : K)⁻¹ • (δ.toLinearMap ^ n) (δ (algebraMap K A c)) = _
      simp [Polynomial.algebraMap_apply]

/-- Extension of `exp(x δ)` to a `K`-algebra endomorphism of `A[X]` fixing `X`. -/
noncomputable def expDerivPolyEnd {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) : A[X] →ₐ[K] A[X] :=
  { Polynomial.eval₂RingHom (expDerivAlgHom δ hln).toRingHom Polynomial.X with
    commutes' := fun c => by
      change Polynomial.eval₂ (expDerivAlgHom δ hln).toRingHom Polynomial.X
        (Polynomial.C (algebraMap K A c)) = Polynomial.C (algebraMap K A c)
      rw [Polynomial.eval₂_C]; exact (expDerivAlgHom δ hln).commutes c }

@[simp] theorem expDerivPolyEnd_C {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (a : A) :
    expDerivPolyEnd δ hln (Polynomial.C a) = expDerivPoly δ hln a := by
  change Polynomial.eval₂ (expDerivAlgHom δ hln).toRingHom Polynomial.X (Polynomial.C a) = _
  rw [Polynomial.eval₂_C]; rfl

@[simp] theorem expDerivPolyEnd_X {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) :
    expDerivPolyEnd δ hln Polynomial.X = Polynomial.X := by
  change Polynomial.eval₂ (expDerivAlgHom δ hln).toRingHom Polynomial.X Polynomial.X = _
  exact Polynomial.eval₂_X _ _

/-- **Lemma 2.6** (`exp_properties` of `arXiv:2609.18692`):
`exp(x δ)` is a `K`-algebra automorphism of `A[X]` fixing `X` with inverse `exp(-x δ)`. -/
noncomputable def exp_properties {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) : A[X] ≃ₐ[K] A[X] :=
  have hcomp : ∀ (δ₁ δ₂ : Derivation K A A) (h₁ : IsLocallyNilpotent δ₁)
      (h₂ : IsLocallyNilpotent δ₂), δ₁ + δ₂ = 0 →
      (expDerivPolyEnd δ₁ h₁).comp (expDerivPolyEnd δ₂ h₂) = AlgHom.id K A[X] := by
    intro δ₁ δ₂ h₁ h₂ hsum
    have hneg : δ₂ = -δ₁ := eq_neg_of_add_eq_zero_right hsum
    subst hneg
    have hcancel : ∀ a : A, expDerivPolyEnd δ₁ h₁ (expDerivPoly (-δ₁) h₂ a) = Polynomial.C a := by
      intro a
      ext n
      have hexp : ∀ p : A[X],
          (expDerivPolyEnd δ₁ h₁ p).coeff n =
            ∑ ij ∈ antidiagonal n,
              ((ij.2.factorial : K)⁻¹) • (δ₁.toLinearMap ^ ij.2) (p.coeff ij.1) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.coeff_add, ih₁, ih₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ij _ => by simp [map_add, smul_add]
        | monomial m b =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, expDerivPolyEnd_C,
            expDerivPolyEnd_X, mul_comm, Polynomial.coeff_X_pow_mul']
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          by_cases hmn : m ≤ n
          · rw [ite_eq_left hmn, coeff_expDerivPoly, Finset.sum_eq_single m]
            · simp
            · intro k _ hkm; simp [hkm]
            · intro h; simp only [Finset.mem_range, not_lt] at h; omega
          · rw [ite_eq_right hmn]; symm
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkm : k ≠ m := by have := Finset.mem_range.mp hk; omega
            simp [hkm]
      rw [hexp]
      have hsum_eval :
          ∑ ij ∈ antidiagonal n,
            ((ij.2.factorial : K)⁻¹) •
              (δ₁.toLinearMap ^ ij.2) ((expDerivPoly (-δ₁) h₂ a).coeff ij.1) =
          (PowerSeries.coeff n (expOp δ₁.toLinearMap * expOp (-δ₁.toLinearMap))) a := by
        rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
        refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
        · intro ij hij; simp only [Finset.mem_antidiagonal] at hij ⊢; omega
        · intro p _ q _ hpq; exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
        · intro ij hij; exact ⟨(ij.2, ij.1), by simp only [Finset.mem_antidiagonal] at hij ⊢; omega,
            rfl⟩
        · intro ij _
          dsimp only
          rw [coeff_expDerivPoly, coeff_expOp, coeff_expOp, end_mul_apply,
            LinearMap.smul_apply, LinearMap.smul_apply,
            LinearMap.map_smul (δ₁.toLinearMap ^ ij.2),
            LinearMap.map_smul (δ₁.toLinearMap ^ ij.2)]; rfl
      rw [hsum_eval, (exponentials_commutativity δ₁.toLinearMap δ₁.toLinearMap).2.1,
        PowerSeries.coeff_one, Polynomial.coeff_C]
      split_ifs <;> simp
    apply AlgHom.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp only [AlgHom.coe_comp, Function.comp_apply, expDerivPolyEnd_C, expDerivPolyEnd_X,
        hcancel a, AlgHom.id_apply, map_mul, map_pow]
  AlgEquiv.ofAlgHom (expDerivPolyEnd δ hln) (expDerivPolyEnd (-δ) (isLocallyNilpotent_neg hln))
    (hcomp δ (-δ) hln (isLocallyNilpotent_neg hln) (add_neg_cancel δ))
    (hcomp (-δ) δ (isLocallyNilpotent_neg hln) hln (neg_add_cancel δ))

/-- Canonical `K`-algebra homomorphism `(MvPolynomial (Fin r) K)[X] →ₐ[K] MvPolynomial (Fin r) K[X]`
sending `C q ↦ map C q` and `X ↦ C X`. -/
noncomputable def polyToMvPoly {r : ℕ} :
    (MvPolynomial (Fin r) K)[X] →ₐ[K] MvPolynomial (Fin r) K[X] :=
  { Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X) with
    commutes' := fun c => by
      change Polynomial.eval₂ (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
        (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C (Polynomial.C c)
      rw [Polynomial.eval₂_C, MvPolynomial.map_C] }

/-- Polynomial action of `exp(x δ)` on `MvPolynomial (Fin r) K`, landing in
`MvPolynomial (Fin r) K[X]`. -/
noncomputable def expDerivMvPoly {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) (p : MvPolynomial (Fin r) K) : MvPolynomial (Fin r) K[X] :=
  polyToMvPoly (expDerivPoly δ hln p)

omit [CharZero K] in
theorem expDerivMvPoly_eq_sum {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) {p : MvPolynomial (Fin r) K} {N : ℕ}
    (hN : (δ.toLinearMap ^ N) p = 0) :
    expDerivMvPoly δ hln p =
      ∑ n ∈ Finset.range N,
        MvPolynomial.C (Polynomial.monomial n ((n.factorial : K)⁻¹)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ n) p) := by
  unfold expDerivMvPoly
  rw [expDerivPoly_eq_sum δ hln hN, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have hC : polyToMvPoly (Polynomial.C (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) p)) =
      MvPolynomial.C (Polynomial.C ((n.factorial : K)⁻¹)) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ n) p) := by
    change Polynomial.eval₂ (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
      (Polynomial.C (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) p)) = _
    rw [Polynomial.eval₂_C, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  have hX : polyToMvPoly (Polynomial.X : (MvPolynomial (Fin r) K)[X]) =
      MvPolynomial.C Polynomial.X := by
    change Polynomial.eval₂ (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
      Polynomial.X = _
    exact Polynomial.eval₂_X _ _
  rw [hC, hX, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; ring

theorem expDerivMvPoly_mul {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) (g h : MvPolynomial (Fin r) K) :
    expDerivMvPoly δ hln (g * h) = expDerivMvPoly δ hln g * expDerivMvPoly δ hln h := by
  simp [expDerivMvPoly, expDerivPoly_mul]

omit [CharZero K] in
theorem expDerivMvPoly_add {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) (g h : MvPolynomial (Fin r) K) :
    expDerivMvPoly δ hln (g + h) = expDerivMvPoly δ hln g + expDerivMvPoly δ hln h := by
  simp [expDerivMvPoly, expDerivPoly_add]

omit [CharZero K] in
theorem expDerivMvPoly_C {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) (c : K) :
    expDerivMvPoly δ hln (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
  have h0 : (δ.toLinearMap ^ 1) (MvPolynomial.C c) = 0 := by
    change δ (MvPolynomial.C c) = 0; exact MvPolynomial.derivation_C δ c
  rw [expDerivMvPoly_eq_sum δ hln h0]; simp

theorem expDerivMvPoly_eq_aeval {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) (p : MvPolynomial (Fin r) K) :
    expDerivMvPoly δ hln p =
      MvPolynomial.aeval (fun i => expDerivMvPoly δ hln (MvPolynomial.X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [expDerivMvPoly_C, MvPolynomial.aeval_C]
    rfl
  | add p₁ p₂ ih₁ ih₂ => rw [expDerivMvPoly_add, map_add, ih₁, ih₂]
  | mul_X p₁ j ih => rw [expDerivMvPoly_mul, map_mul, MvPolynomial.aeval_X, ih]

omit [CharZero K] in
theorem expDerivMvPoly_of_deriv_eq_zero {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) {p : MvPolynomial (Fin r) K} (hp : δ p = 0) :
    expDerivMvPoly δ hln p = MvPolynomial.map Polynomial.C p := by
  have h1 : (δ.toLinearMap ^ 1) p = 0 := by simpa using hp
  rw [expDerivMvPoly_eq_sum δ hln h1]
  simp

omit [CharZero K] in
theorem expDerivMvPoly_of_deriv_eq_C {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))
    (hln : IsLocallyNilpotent δ) {p : MvPolynomial (Fin r) K} {c : K}
    (hp : δ p = MvPolynomial.C c) :
    expDerivMvPoly δ hln p = MvPolynomial.map Polynomial.C p +
      MvPolynomial.C (Polynomial.C c * Polynomial.X) := by
  have h2 : (δ.toLinearMap ^ 2) p = 0 := by
    rw [pow_two, end_mul_apply]
    change δ (δ p) = 0
    rw [hp]
    exact MvPolynomial.derivation_C δ c
  rw [expDerivMvPoly_eq_sum δ hln h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Polynomial.monomial_zero_left,
    map_one, one_mul, pow_zero, end_one_apply, Nat.factorial_one, pow_one]
  congr 1
  change MvPolynomial.C (Polynomial.monomial 1 1) * MvPolynomial.map Polynomial.C (δ p) = _
  rw [hp, MvPolynomial.map_C, ← MvPolynomial.C_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
    pow_one, map_one, one_mul, mul_comm]

/-! ### Lemma 2.7 (`lem:one-call-implementation`): Triangular single-access implementation -/

/-- A derivation `δ` on `MvPolynomial (Fin r) K` is **strictly triangular** if for every `i`,
`δ(X i)` only involves variables with index strictly smaller than `i`. -/
abbrev IsStrictlyTriangular {r : ℕ}
    (δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)) : Prop :=
  ∀ i : Fin r, ∀ j ∈ (δ (MvPolynomial.X i)).vars, j.val < i.val

omit [CharZero K] in
/-- Helper: if `δ` is strictly triangular, then `δ` maps polynomials supported on `< k` into
polynomials supported on `< k`. -/
theorem vars_derivation_lt_of_triangular {r : ℕ}
    {δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)}
    (htri : IsStrictlyTriangular δ) {k : ℕ} {p : MvPolynomial (Fin r) K}
    (hp : ∀ j ∈ p.vars, j.val < k) : ∀ j ∈ (δ p).vars, j.val < k := by
  have hmul_closed : ∀ a b : MvPolynomial (Fin r) K,
      (∀ j ∈ a.vars, j.val < k) → (∀ j ∈ b.vars, j.val < k) →
      (∀ j ∈ (δ a).vars, j.val < k) → (∀ j ∈ (δ b).vars, j.val < k) →
      ∀ j ∈ (δ (a * b)).vars, j.val < k := by
    intro a b ha hb hda hdb j hj
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hj
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hj) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
      · exact ha j h1a
      · exact hdb j h1b
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
      · exact hb j h2a
      · exact hda j h2b
  have hpow : ∀ (i : Fin r) (e : ℕ), i.val < k →
      ∀ j ∈ (δ (MvPolynomial.X i ^ e)).vars, j.val < k := by
    intro i e hi
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      refine hmul_closed _ _ (fun j hj => ?_) (fun j hj => ?_) ih (fun j hj => ?_)
      · have := MvPolynomial.vars_pow (MvPolynomial.X i : MvPolynomial (Fin r) K) e hj
        simp only [MvPolynomial.vars_X, Finset.mem_singleton] at this
        subst this; exact hi
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hj
        subst hj; exact hi
      · exact lt_trans (htri i j hj) hi
  have hprod : ∀ (s : Finset (Fin r)) (e : Fin r → ℕ), (∀ i ∈ s, i.val < k) →
      (∀ j ∈ (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ e i).vars, j.val < k) ∧
      (∀ j ∈ (δ (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ e i)).vars, j.val < k) := by
    intro s e hs
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have ha_lt : a.val < k := hs a (Finset.mem_insert_self a s)
      obtain ⟨ihv, ihd⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha]
      have hav : ∀ j ∈ ((MvPolynomial.X a : MvPolynomial (Fin r) K) ^ e a).vars, j.val < k := by
        intro j hj
        have := MvPolynomial.vars_pow (MvPolynomial.X a : MvPolynomial (Fin r) K) (e a) hj
        simp only [MvPolynomial.vars_X, Finset.mem_singleton] at this
        subst this; exact ha_lt
      refine ⟨fun j hj => ?_, hmul_closed _ _ hav ihv (hpow a (e a) ha_lt) ihd⟩
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with h1 | h2
      · exact hav j h1
      · exact ihv j h2
  rw [MvPolynomial.as_sum p, map_sum]
  intro j hj
  rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hj) with ⟨m, hm, hjm⟩
  rw [MvPolynomial.monomial_eq] at hjm
  have hms : ∀ i ∈ m.support, i.val < k := fun i hi =>
    hp i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
  rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero] at hjm
  have hjm' := MvPolynomial.vars_mul _ _ hjm
  simp only [MvPolynomial.vars_C, Finset.empty_union] at hjm'
  exact (hprod m.support m hms).2 j hjm'

omit [CharZero K] in
/-- Helper: if `δ` is strictly triangular, then `δ^n(X i)` only involves variables `< i` for
every `n ≥ 1`. -/
theorem vars_derivation_pow_lt {r : ℕ}
    {δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)}
    (htri : IsStrictlyTriangular δ) {i : Fin r} {n : ℕ} (hn : 1 ≤ n) :
    ∀ j ∈ ((δ.toLinearMap ^ n) (MvPolynomial.X i)).vars, j.val < i.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simpa using htri i
  | succ m ih =>
    rw [deriv_pow_succ_apply]
    exact vars_derivation_lt_of_triangular htri (ih (by omega))

omit [CharZero K] in
/-- Any strictly triangular derivation on `MvPolynomial (Fin r) K` is automatically locally
nilpotent. -/
theorem isLocallyNilpotent_of_strictlyTriangular {r : ℕ}
    {δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)}
    (htri : IsStrictlyTriangular δ) : IsLocallyNilpotent δ := by
  have hmul : ∀ a b : MvPolynomial (Fin r) K,
      (∃ N, (δ.toLinearMap ^ N) a = 0) → (∃ N, (δ.toLinearMap ^ N) b = 0) →
      ∃ N, (δ.toLinearMap ^ N) (a * b) = 0 := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨Na + Nb, ?_⟩
    rw [derivation_pow_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : Na ≤ j
    · rw [derivation_pow_eq_zero_of_le δ hNa h1, zero_mul, mul_zero]
    · have h2 : Nb ≤ Na + Nb - j := by omega
      rw [derivation_pow_eq_zero_of_le δ hNb h2, mul_zero, mul_zero]
  have hvar : ∀ k : ℕ, ∀ p : MvPolynomial (Fin r) K,
      (∀ j ∈ p.vars, j.val < k) → ∃ N : ℕ, (δ.toLinearMap ^ N) p = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hp0 : p.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have := hp j hj; omega
      have hC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hp0
      refine ⟨1, ?_⟩
      rw [hC, pow_one]
      exact MvPolynomial.derivation_C δ _
    | succ k ih =>
      have hX : ∀ j : Fin r, j.val < k + 1 →
          ∃ N : ℕ, (δ.toLinearMap ^ N) (MvPolynomial.X j) = 0 := by
        intro j hj
        have hlt : ∀ i ∈ (δ (MvPolynomial.X j)).vars, i.val < k := fun i hi => by
          have := htri j i hi; omega
        obtain ⟨N, hN⟩ := ih (δ (MvPolynomial.X j)) hlt
        refine ⟨N + 1, ?_⟩
        rw [pow_succ, end_mul_apply]
        exact hN
      have hXpow : ∀ (j : Fin r) (e : ℕ), j.val < k + 1 →
          ∃ N : ℕ, (δ.toLinearMap ^ N) (MvPolynomial.X j ^ e) = 0 := by
        intro j e hj
        induction e with
        | zero =>
          refine ⟨1, ?_⟩
          rw [pow_zero, pow_one]
          exact Derivation.map_one_eq_zero δ
        | succ e ihe =>
          rw [pow_succ]
          exact hmul _ _ ihe (hX j hj)
      have hprod : ∀ (s : Finset (Fin r)) (e : Fin r → ℕ), (∀ i ∈ s, i.val < k + 1) →
          ∃ N : ℕ,
            (δ.toLinearMap ^ N) (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ e i) =
              0 := by
        intro s e hs
        induction s using Finset.induction with
        | empty =>
          refine ⟨1, ?_⟩
          rw [Finset.prod_empty, pow_one]
          exact Derivation.map_one_eq_zero δ
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha]
          exact hmul _ _ (hXpow a (e a) (hs a (Finset.mem_insert_self a s)))
            (ihs (fun i hi => hs i (Finset.mem_insert_of_mem hi)))
      intro p hp
      rw [MvPolynomial.as_sum p]
      have hterm : ∀ m ∈ p.support,
          ∃ N : ℕ, (δ.toLinearMap ^ N) (MvPolynomial.monomial m (p.coeff m)) = 0 := by
        intro m hm
        rw [MvPolynomial.monomial_eq]
        have hms : ∀ i ∈ m.support, i.val < k + 1 := fun i hi =>
          hp i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
        exact hmul _ _ ⟨1, by rw [pow_one]; exact MvPolynomial.derivation_C δ _⟩
          (hprod m.support m hms)
      choose f hf using hterm
      refine ⟨p.support.attach.sup fun m => f m.1 m.2, ?_⟩
      rw [map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      exact derivation_pow_eq_zero_of_le δ (hf m hm)
        (Finset.le_sup (f := fun x : {x // x ∈ p.support} => f x.1 x.2)
          (Finset.mem_attach _ ⟨m, hm⟩))
  intro p
  exact hvar r p (fun j _ => j.isLt)

/-- Forward triangular basic-instruction sequence updating registers `m, m-1, …, 1` in reverse
order: `Y_i ← Y_i + h_i(O, Y_1, …, Y_{i-1})`. -/
private noncomputable def triFwd {m : ℕ}
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val) :
    ∀ k : ℕ, k ≤ m → RegProg K (m + 1)
  | 0, _ => []
  | k + 1, hk =>
    let idx : Fin (m + 1) := ⟨k + 1, by omega⟩
    .basic idx (h idx) (fun hm => lt_irrefl _ (hvar idx idx hm)) :: triFwd h hvar k (by omega)

/-- Inverse triangular basic-instruction sequence updating registers `1, …, m` in forward order:
`Y_i ← Y_i - h_i(O, Y_1, …, Y_{i-1})`. -/
private noncomputable def triInv {m : ℕ}
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val) :
    ∀ k : ℕ, k ≤ m → RegProg K (m + 1)
  | 0, _ => []
  | k + 1, hk =>
    let idx : Fin (m + 1) := ⟨k + 1, by omega⟩
    triInv h hvar k (by omega) ++
      [.basic idx (-(h idx)) (fun hm =>
        lt_irrefl _ (hvar idx idx (by simpa [MvPolynomial.vars_neg] using hm)))]

omit [CharZero K] in
private theorem triFwd_inputCount {m : ℕ}
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val) (k : ℕ) (hk : k ≤ m) :
    (triFwd h hvar k hk).inputCount = 0 := by
  induction k with
  | zero => simp [triFwd]
  | succ k ih => simp [triFwd, ih (by omega)]

omit [CharZero K] in
private theorem triInv_inputCount {m : ℕ}
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val) (k : ℕ) (hk : k ≤ m) :
    (triInv h hvar k hk).inputCount = 0 := by
  induction k with
  | zero => simp [triInv]
  | succ k ih => simp [triInv, ih (by omega)]

omit [CharZero K] in
private theorem triFwd_evalA {m : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val)
    (k : ℕ) (hk : k ≤ m) (x : A) (s : Fin (m + 1) → A) :
    (triFwd h hvar k hk).evalA x s =
      fun j => if 1 ≤ j.val ∧ j.val ≤ k then s j + MvPolynomial.aeval s (h j) else s j := by
  induction k generalizing s with
  | zero => funext j; rw [triFwd, RegProg.evalA_nil, ite_eq_right (by omega)]
  | succ k ih =>
    simp only [triFwd, RegProg.evalA_cons, RegInstr.evalA_basic]
    rw [ih (by omega)]
    funext j
    have hlt_eq : ∀ i : Fin (m + 1), i.val ≤ k →
        MvPolynomial.aeval (Function.update s ⟨k + 1, by omega⟩
          (s ⟨k + 1, by omega⟩ + MvPolynomial.aeval s (h ⟨k + 1, by omega⟩))) (h i) =
        MvPolynomial.aeval s (h i) := by
      intro i hi
      apply RegInstr.aeval_eq_of_eq_on_vars_aux
      intro l hl
      have hli : l.val < i.val := hvar i l hl
      exact Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
        _ _
    by_cases hjk : j.val = k + 1
    · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
      rw [hj]; simp
    · have hne : j ≠ ⟨k + 1, by omega⟩ := fun heq => hjk (congrArg Fin.val heq)
      rw [Function.update_of_ne hne]
      by_cases h1 : 1 ≤ j.val ∧ j.val ≤ k
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩, hlt_eq j h1.2]
      · have h2 : ¬(1 ≤ j.val ∧ j.val ≤ k + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]

omit [CharZero K] in
private theorem triInv_triFwd_evalA {m : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val)
    (k : ℕ) (hk : k ≤ m) (x : A) (s : Fin (m + 1) → A) :
    (triInv h hvar k hk).evalA x
      (fun j => if 1 ≤ j.val ∧ j.val ≤ k then s j + MvPolynomial.aeval s (h j) else s j) = s := by
  induction k generalizing s with
  | zero => funext j; rw [triInv, RegProg.evalA_nil, ite_eq_right (by omega)]
  | succ k ih =>
    simp only [triInv, RegProg.evalA_append]
    let s' : Fin (m + 1) → A :=
      Function.update s ⟨k + 1, by omega⟩
        (s ⟨k + 1, by omega⟩ + MvPolynomial.aeval s (h ⟨k + 1, by omega⟩))
    have hfun : (fun j : Fin (m + 1) =>
        if 1 ≤ j.val ∧ j.val ≤ k + 1 then s j + MvPolynomial.aeval s (h j) else s j) =
      (fun j : Fin (m + 1) =>
        if 1 ≤ j.val ∧ j.val ≤ k then s' j + MvPolynomial.aeval s' (h j) else s' j) := by
      funext j
      by_cases hjk : j.val = k + 1
      · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
        rw [hj]; simp [s']
      · have hne : j ≠ ⟨k + 1, by omega⟩ := fun heq => hjk (congrArg Fin.val heq)
        have hs'j : s' j = s j := Function.update_of_ne hne _ _
        by_cases h1 : 1 ≤ j.val ∧ j.val ≤ k
        · rw [ite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1, hs'j]
          congr 1
          apply RegInstr.aeval_eq_of_eq_on_vars_aux
          intro l hl
          have hli := hvar j l hl
          exact (Function.update_of_ne
            (fun heq => by have := congrArg Fin.val heq; simp at this; omega) _ _).symm
        · have h2 : ¬(1 ≤ j.val ∧ j.val ≤ k + 1) := by omega
          rw [ite_eq_right h2, ite_eq_right h1, hs'j]
    rw [hfun, ih (by omega) s']
    simp only [RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA_basic, map_neg]
    have haeval : MvPolynomial.aeval s' (h ⟨k + 1, by omega⟩) =
        MvPolynomial.aeval s (h ⟨k + 1, by omega⟩) := by
      apply RegInstr.aeval_eq_of_eq_on_vars_aux
      intro l hl
      have hli := hvar ⟨k + 1, by omega⟩ l hl
      exact Function.update_of_ne
        (fun heq => by have := congrArg Fin.val heq; simp at this; omega) _ _
    rw [haeval]
    funext j
    by_cases hjk : j = ⟨k + 1, by omega⟩
    · subst hjk; simp [s']
    · simp [s', Function.update_of_ne hjk]

/-- **Lemma 2.7** (`lem:one-call-implementation` of `arXiv:2609.18692`):
Let `δ` be a locally nilpotent derivation on `MvPolynomial (Fin (m + 1)) K` with
`δ(X 0) = C c` (`c ≠ 0`) and `δ(X i) ∈ K[X 0, …, X (i - 1)]` for every `i ≥ 1`.
Then there exists a call-free triangular register program `Π` and its inverse `Π⁻¹` such that
`P = Π ++ [.input 0 c] ++ Π⁻¹` uses exactly `1` input access and implements `exp(x δ)`, i.e.,
`P.evalPoly i = expDerivMvPoly δ hln (X i)` for every `i : Fin (m + 1)`. -/
theorem one_call_implementation {m : ℕ}
    (δ : Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K))
    (hln : IsLocallyNilpotent δ) {c : K} (hc : c ≠ 0)
    (h0 : δ (MvPolynomial.X 0) = MvPolynomial.C c)
    (htri : ∀ i : Fin (m + 1), 1 ≤ i.val → ∀ j ∈ (δ (MvPolynomial.X i)).vars, j.val < i.val) :
    ∃ (P : RegProg K (m + 1)),
      P.inputCount = 1 ∧
      ∀ i : Fin (m + 1), P.evalPoly i = expDerivMvPoly δ hln (MvPolynomial.X i) := by
  have hstri : IsStrictlyTriangular δ := by
    intro i j hj
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; rw [hi, h0] at hj; simp at hj
    · exact htri i (by omega) j hj
  let N : Fin (m + 1) → ℕ := fun i => max 1 (hln (MvPolynomial.X i)).choose
  have hN : ∀ i : Fin (m + 1), (δ.toLinearMap ^ N i) (MvPolynomial.X i) = 0 := fun i =>
    derivation_pow_eq_zero_of_le δ (hln (MvPolynomial.X i)).choose_spec (le_max_right 1 _)
  let t0 : MvPolynomial (Fin (m + 1)) K := -(c⁻¹) • MvPolynomial.X 0
  have hdt0 : δ t0 = -1 := by
    change δ (-(c⁻¹) • MvPolynomial.X 0) = -1
    rw [δ.map_smul, h0, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul,
      neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]
  let V : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K := fun i =>
    if i.val = 0 then MvPolynomial.X 0
    else ∑ n ∈ Finset.range (N i),
      ((n.factorial : K)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))
  let h : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K := fun i =>
    if i.val = 0 then 0
    else ∑ n ∈ Finset.Ico 1 (N i),
      ((n.factorial : K)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))
  have hV_eq : ∀ i : Fin (m + 1), 1 ≤ i.val → V i = MvPolynomial.X i + h i := by
    intro i hi
    have hne : i.val ≠ 0 := by omega
    simp only [V, h, hne, ↓reduceIte]
    have hN1 : 1 ≤ N i := le_max_left 1 _
    rw [← Finset.sum_range_add_sum_Ico _ hN1]; simp
  have hvars_t0 : ∀ j ∈ t0.vars, j.val = 0 := by
    intro j hj
    have h1 : t0 = MvPolynomial.C (-(c⁻¹)) * MvPolynomial.X 0 := by
      simp [t0, MvPolynomial.smul_eq_C_mul]
    rw [h1] at hj
    have h2 := MvPolynomial.vars_mul _ _ hj
    simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
      Finset.mem_singleton] at h2
    simp [h2]
  have hvar : ∀ i : Fin (m + 1), ∀ j ∈ (h i).vars, j.val < i.val := by
    intro i j hj
    by_cases hi0 : i.val = 0
    · simp only [h, hi0, ↓reduceIte, MvPolynomial.vars_0, Finset.notMem_empty] at hj
    · simp only [h, hi0, ↓reduceIte] at hj
      rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hj) with ⟨n, hn, hjn⟩
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rw [MvPolynomial.smul_eq_C_mul] at hjn
      have hjn' := MvPolynomial.vars_mul _ _ hjn
      simp only [MvPolynomial.vars_C, Finset.empty_union] at hjn'
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hjn') with ha | hb
      · have h0j := hvars_t0 j (MvPolynomial.vars_pow _ _ ha); omega
      · exact vars_derivation_pow_lt hstri hn1 j hb
  have hdV : ∀ i : Fin (m + 1), 1 ≤ i.val → δ (V i) = 0 := by
    intro i hi
    have hne : i.val ≠ 0 := by omega
    simp only [V, hne, ↓reduceIte, map_sum]
    have hterm : ∀ n : ℕ,
        δ (((n.factorial : K)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))) =
        ((n.factorial : K)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ (n + 1)) (MvPolynomial.X i)) -
        (if n = 0 then 0 else
          (((n - 1).factorial : K)⁻¹) •
            (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i))) := by
      intro n
      rw [δ.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        Derivation.leibniz_pow, hdt0, ← deriv_pow_succ_apply]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [smul_add, sub_eq_add_neg]
        congr 1
        have hfac : ((n + 1).factorial : K)⁻¹ * ((n + 1 : ℕ) : K) = (n.factorial : K)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hne' : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hne']
        rw [smul_eq_mul, ← Nat.cast_smul_eq_nsmul K, mul_neg, mul_one, smul_neg, mul_neg,
          smul_neg, mul_smul_comm, smul_smul, hfac, mul_comm]
    rw [Finset.sum_congr rfl fun n _ => hterm n]
    let a : ℕ → MvPolynomial (Fin (m + 1)) K := fun n =>
      if n = 0 then 0
      else (((n - 1).factorial : K)⁻¹) • (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i))
    have htele :
        ∑ n ∈ Finset.range (N i),
          (((n.factorial : K)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ (n + 1)) (MvPolynomial.X i)) -
            (if n = 0 then 0 else
              (((n - 1).factorial : K)⁻¹) •
                (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i)))) =
        ∑ n ∈ Finset.range (N i), (a (n + 1) - a n) := by
      refine Finset.sum_congr rfl fun n _ => ?_; simp [a]
    rw [htele, Finset.sum_range_sub a (N i)]
    have hN1 : N i ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    simp [a, hN1, hN i]
  let PiFwd : RegProg K (m + 1) := triFwd h hvar m le_rfl
  let PiInv : RegProg K (m + 1) := triInv h hvar m le_rfl
  let P : RegProg K (m + 1) := PiFwd ++ [RegInstr.input 0 c] ++ PiInv
  refine ⟨P, ?_, ?_⟩
  · simp [P, PiFwd, PiInv, triFwd_inputCount, triInv_inputCount]
  · let E : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K[X] :=
      fun i => expDerivMvPoly δ hln (MvPolynomial.X i)
    have hPiE : PiFwd.evalA (MvPolynomial.C Polynomial.X) E =
        (PiFwd ++ [RegInstr.input 0 c]).evalPoly := by
      rw [RegProg.evalPoly_def, RegProg.evalA_append]
      simp only [PiFwd, triFwd_evalA, RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA_input]
      funext i
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0
        rw [hi]
        simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte,
          Function.update_self, E]
        rw [expDerivMvPoly_of_deriv_eq_C δ hln h0, MvPolynomial.map_X]
        congr 1
        rw [show algebraMap K (MvPolynomial (Fin (m + 1)) K[X]) c =
          MvPolynomial.C (Polynomial.C c) from rfl, ← MvPolynomial.C_mul]
      · have hi1 : 1 ≤ i.val := by omega
        have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
        have hne : i ≠ 0 := fun heq => hi0 (congrArg Fin.val heq)
        rw [ite_eq_left ⟨hi1, him⟩, Function.update_of_ne hne, ite_eq_left ⟨hi1, him⟩]
        have hLHS : E i + MvPolynomial.aeval E (h i) = expDerivMvPoly δ hln (V i) := by
          rw [hV_eq i hi1, expDerivMvPoly_add, expDerivMvPoly_eq_aeval δ hln (h i)]
        rw [hLHS, expDerivMvPoly_of_deriv_eq_zero δ hln (hdV i hi1), hV_eq i hi1, map_add,
          MvPolynomial.map_X]
        congr 1
        have hmap : MvPolynomial.aeval (fun j : Fin (m + 1) =>
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) K[X])) (h i) =
            MvPolynomial.map Polynomial.C (h i) := by
          induction h i using MvPolynomial.induction_on with
          | C a => simp
          | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | mul_X p₁ j ih => simp [ih]
        exact hmap.symm
    have hfinal : P.evalPoly = E := by
      have h1 : PiInv.evalA (MvPolynomial.C Polynomial.X)
          (PiFwd.evalA (MvPolynomial.C Polynomial.X) E) = E := by
        simpa [PiFwd, PiInv, triFwd_evalA] using triInv_triFwd_evalA h hvar m le_rfl
          (MvPolynomial.C Polynomial.X) E
      rw [← h1, hPiE, ← RegProg.evalPoly_append]
    intro i; exact congr_fun hfinal i

end LocallyNilpotent

end Papers.arxiv_2609_18692

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Beukers–Bézivin–Robba Rationality Criterion

This module formalizes the exponential sum sequences $u_n$, $v_n$, denominator polynomial $Q(X)$,
and the rationality criterion for factorial-weighted partial sums from Martin Klazar's paper
*"The transcendence of $\mathrm{e}$ via formal power series"* (`arXiv:2601.01019v8`,
`SFtwoP.tex`, Section 2, Theorem `\ref{thm_rational}`, lines
279–418) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_01019.beukersU`, `Papers.arxiv_2601_01019.beukersU_def`: exponential sum
  sequence $u_n = \sum_{j=1}^t b_j \alpha_j^n$.
* `Papers.arxiv_2601_01019.beukersV`, `Papers.arxiv_2601_01019.beukersV_def`,
  `Papers.arxiv_2601_01019.beukersV_rat_eq`, `Papers.arxiv_2601_01019.beukersV_zero`,
  `Papers.arxiv_2601_01019.beukersV_succ`,
  `Papers.arxiv_2601_01019.beukersV_eq_sum_descFactorial`: factorial-weighted partial sum
  sequence $v_n = n! \sum_{r=0}^n u_r / r!$ and its recurrences.
* `Papers.arxiv_2601_01019.beukersQ`, `Papers.arxiv_2601_01019.beukersQ_def`,
  `Papers.arxiv_2601_01019.beukersQ_eq_one_sub`: denominator polynomial
  $Q(X) = \prod_{j=1}^t (1 - \alpha_j X)$.
* `Papers.arxiv_2601_01019.isRational_sum_factorial_mul_partial_sum`,
  `Papers.arxiv_2601_01019.isRational_sum_factorial_mul_partial_sum_of_isBigO`: rationality of
  $\sum_{n \ge 0} v_n X^n$ under $v_n = O(A^n)$ for $A \ge 1$.
* `Papers.arxiv_2601_01019.benchmark_beukersV_two`,
  `Papers.arxiv_2601_01019.benchmark_beukersQ_two`,
  `Papers.arxiv_2601_01019.benchmark_beukersV_descFactorial`: concrete evaluations exercising
  `beukersV`, `beukersQ`, and `beukersV_eq_sum_descFactorial`.

## Formalization notes

None in this module's scope.
-/

public section

namespace Papers.arxiv_2601_01019

open Asymptotics PowerSeries
open scoped Nat Polynomial

/-! ### 1. Exponential sum sequences and denominator polynomial -/

/-- Integer exponential sum sequence $u_n = \sum_{j=1}^t b_j \alpha_j^n$. -/
@[expose]
def beukersU {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) : ℤ :=
  ∑ j : Fin t, b j * (α j : ℤ) ^ n

/-- Defining equation of `beukersU`. -/
theorem beukersU_def {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) :
    beukersU b α n = ∑ j : Fin t, b j * (α j : ℤ) ^ n :=
  rfl

/-- Factorial-weighted partial sum sequence $v_n = n! \sum_{r=0}^n u_r / r! \in \mathbb{Z}$. -/
@[expose]
def beukersV {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n + 1), ((n ! / r ! : ℕ) : ℤ) * beukersU b α r

/-- Defining equation of `beukersV`. -/
theorem beukersV_def {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) :
    beukersV b α n = ∑ r ∈ Finset.range (n + 1), ((n ! / r ! : ℕ) : ℤ) * beukersU b α r :=
  rfl

/-- Rational representation $(v_n : \mathbb{Q}) = n! \sum_{r=0}^n u_r / r!$. -/
theorem beukersV_rat_eq {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) :
    (beukersV b α n : ℚ) =
      (n ! : ℚ) * ∑ r ∈ Finset.range (n + 1), (beukersU b α r : ℚ) / (r ! : ℚ) := by
  rw [beukersV, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hdvd : r ! ∣ n ! := Nat.factorial_dvd_factorial hrn
  have hne : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.cast_div hdvd hne]
  ring

/-- Base case $v_0 = u_0$. -/
@[simp]
theorem beukersV_zero {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) :
    beukersV b α 0 = beukersU b α 0 := by
  simp [beukersV]

/-- Recurrence $v_{n+1} = u_{n+1} + (n + 1) v_n$. -/
theorem beukersV_succ {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) :
    beukersV b α (n + 1) = beukersU b α (n + 1) + (n + 1 : ℤ) * beukersV b α n := by
  apply Int.cast_injective (α := ℚ)
  rw [beukersV_rat_eq, Finset.sum_range_succ, mul_add]
  have hsucc : ((n + 1)! : ℚ) = (n + 1 : ℚ) * (n ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hne : ((n + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hterm : ((n + 1)! : ℚ) * ((beukersU b α (n + 1) : ℚ) / ((n + 1)! : ℚ)) =
      (beukersU b α (n + 1) : ℚ) := mul_div_cancel₀ _ hne
  have hrest : ((n + 1)! : ℚ) * ∑ r ∈ Finset.range (n + 1), (beukersU b α r : ℚ) / (r ! : ℚ) =
      (n + 1 : ℚ) * (beukersV b α n : ℚ) := by
    rw [beukersV_rat_eq, hsucc, mul_assoc]
  rw [hterm, hrest]
  push_cast
  ring

private theorem beukersV_descFactorial_step {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ)
    (k n : ℕ) :
    (Nat.descFactorial n k : ℤ) * beukersV b α (n - k) =
      (Nat.descFactorial n k : ℤ) * beukersU b α (n - k) +
        (Nat.descFactorial n (k + 1) : ℤ) * beukersV b α (n - (k + 1)) := by
  rcases le_or_gt n k with hnk | hkn
  · have hlt : n < k + 1 := Nat.lt_succ_of_le hnk
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul, add_zero]
    rcases lt_or_eq_of_le hnk with hlt0 | rfl
    · rw [Nat.descFactorial_of_lt hlt0, Nat.cast_zero, zero_mul, zero_mul]
    · rw [Nat.sub_self, beukersV_zero]
  · obtain ⟨m, hm⟩ : ∃ m, n = m + (k + 1) := ⟨n - (k + 1), (Nat.sub_add_cancel hkn).symm⟩
    have hsub_k : n - k = m + 1 := by omega
    have hsub_k1 : n - (k + 1) = m := by omega
    have hm1 : ((m + 1 : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) := by rw [hsub_k]
    rw [hsub_k, hsub_k1, beukersV_succ, mul_add]
    congr 1
    rw [← Nat.cast_succ, hm1, ← mul_assoc, ← Nat.cast_mul,
      mul_comm (Nat.descFactorial n k) (n - k), ← Nat.descFactorial_succ]

/-- Falling-factorial expansion
$v_n = \sum_{r=0}^{k-1} (n)_r u_{n - r} + (n)_k v_{n - k}$ for all $k \ge 1$ and $n \in \mathbb{N}$.
-/
theorem beukersV_eq_sum_descFactorial {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    beukersV b α n =
      (∑ r ∈ Finset.range k, (Nat.descFactorial n r : ℤ) * beukersU b α (n - r)) +
        (Nat.descFactorial n k : ℤ) * beukersV b α (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.descFactorial_zero,
      Nat.cast_one, one_mul, Nat.sub_zero, Nat.descFactorial_one]
    rcases n with _ | n
    · simp
    · simp [beukersV_succ]
  | succ m ih =>
    rw [ih (Nat.succ_pos m), beukersV_descFactorial_step b α (m + 1) n, ← add_assoc,
      ← Finset.sum_range_succ]

/-- Denominator polynomial $Q(X) = \prod_{j=1}^t (1 - \alpha_j X) \in \mathbb{Z}[X]$. -/
@[expose]
noncomputable def beukersQ {t : ℕ} (α : Fin t → ℕ) : ℤ[X] :=
  ∏ j : Fin t, (1 - Polynomial.C (α j : ℤ) * Polynomial.X)

/-- Defining equation of `beukersQ`. -/
theorem beukersQ_def {t : ℕ} (α : Fin t → ℕ) :
    beukersQ α = ∏ j : Fin t, (1 - Polynomial.C (α j : ℤ) * Polynomial.X) :=
  rfl

private theorem natDegree_beukersQ_le {t : ℕ} (α : Fin t → ℕ) :
    (beukersQ α).natDegree ≤ t := by
  rw [beukersQ]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin t)),
      (1 - Polynomial.C (α j : ℤ) * Polynomial.X).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_max]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  exact (Finset.sum_le_sum hle).trans (by simp)

private theorem coeff_zero_beukersQ {t : ℕ} (α : Fin t → ℕ) :
    (beukersQ α).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, beukersQ, Polynomial.eval_prod]
  simp

/-- Normalized expansion $Q(X) = 1 - \sum_{j=0}^{t-1} a_{j+1} X^{j+1}$ with
$a_{j+1} = -[X^{j+1}] Q(X)$. -/
theorem beukersQ_eq_one_sub {t : ℕ} (α : Fin t → ℕ) :
    beukersQ α =
      1 - ∑ j : Fin t,
        Polynomial.C (-((beukersQ α).coeff (j.1 + 1))) * Polynomial.X ^ (j.1 + 1) := by
  have has := Polynomial.as_sum_range' (beukersQ α) (t + 1)
    (Nat.lt_succ_of_le (natDegree_beukersQ_le α))
  rw [Finset.sum_range_succ', coeff_zero_beukersQ, Polynomial.monomial_zero_left,
    Polynomial.C_1] at has
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at has
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    Polynomial.C ((beukersQ α).coeff (j + 1)) * Polynomial.X ^ (j + 1)) t] at has
  rw [sub_eq_add_neg, add_comm (1 : ℤ[X]), ← Finset.sum_neg_distrib]
  have hneg_sum :
      (∑ x : Fin t, -(Polynomial.C (-((beukersQ α).coeff (x.1 + 1))) *
        Polynomial.X ^ (x.1 + 1))) =
        ∑ j : Fin t, Polynomial.C ((beukersQ α).coeff (j.1 + 1)) * Polynomial.X ^ (j.1 + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_neg, neg_mul, neg_neg]
  rw [hneg_sum]
  exact has

/-! ### 2. Rationality theorem for factorial-weighted partial sums -/

private theorem exists_beukersU_ne_zero {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ)
    (hb : ∀ j, b j ≠ 0) (α : Fin t → ℕ) (hα : Function.Injective α) :
    ∃ r : ℕ, beukersU b α r ≠ 0 := by
  by_contra hall
  push Not at hall
  let j₀ : Fin t := ⟨0, ht⟩
  let R : ℤ[X] := ∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (α j : ℤ))
  have hsum_zero : ∑ r ∈ Finset.range (R.natDegree + 1), R.coeff r * beukersU b α r = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hall r, mul_zero]
  have hsum_eval :
      (∑ r ∈ Finset.range (R.natDegree + 1), R.coeff r * beukersU b α r) =
        ∑ j : Fin t, b j * R.eval (α j : ℤ) := by
    simp only [beukersU, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hcollapse : (∑ j : Fin t, b j * R.eval (α j : ℤ)) = b j₀ * R.eval (α j₀ : ℤ) := by
    refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)
    have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have heval0 : R.eval (α j : ℤ) = 0 := by
      dsimp only [R]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj_mem (by simp)
    rw [heval0, mul_zero]
  have hprod_ne : b j₀ * R.eval (α j₀ : ℤ) ≠ 0 := by
    refine mul_ne_zero (hb j₀) ?_
    dsimp only [R]
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hα_ne : (α j₀ : ℤ) ≠ (α j : ℤ) := by
      intro h
      apply hj_ne
      symm
      exact hα (by exact_mod_cast h)
    simpa [sub_eq_zero] using hα_ne
  exact hprod_ne (hcollapse.symm.trans (hsum_eval.symm.trans hsum_zero))

private theorem pos_const_of_beukersV_bound {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ)
    (hb : ∀ j, b j ≠ 0) (α : Fin t → ℕ) (hα : Function.Injective α)
    {A c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ n : ℕ, |(beukersV b α n : ℝ)| ≤ c * A ^ n) :
    0 < c := by
  by_contra hc_not_pos
  have hc_eq : c = 0 := le_antisymm (not_lt.mp hc_not_pos) hc0
  have hv_zero : ∀ n : ℕ, beukersV b α n = 0 := by
    intro n
    have h1 := hc n
    rw [hc_eq, zero_mul, abs_nonpos_iff] at h1
    exact_mod_cast h1
  obtain ⟨r, hr⟩ := exists_beukersU_ne_zero ht b hb α hα
  cases r with
  | zero =>
    have h0 := hv_zero 0
    rw [beukersV_zero] at h0
    exact hr h0
  | succ m =>
    have h1 := hv_zero (m + 1)
    rw [beukersV_succ, hv_zero m, mul_zero, add_zero] at h1
    exact hr h1

private noncomputable def beukersVSeq {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ)
    (k n : ℕ) : ℤ :=
  PowerSeries.coeff n (((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mk (beukersV b α))

private theorem beukersVSeq_zero {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ) (n : ℕ) :
    beukersVSeq b α 0 n = beukersV b α n := by
  simp [beukersVSeq]

private theorem beukersVSeq_succ {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ)
    (k : ℕ) {n : ℕ} (hn : t ≤ n) :
    beukersVSeq b α (k + 1) n =
      beukersVSeq b α k n -
        ∑ j : Fin t, -((beukersQ α).coeff (j.1 + 1)) * beukersVSeq b α k (n - (j.1 + 1)) := by
  let V : ℤ⟦X⟧ := PowerSeries.mk (beukersV b α)
  let F : ℤ⟦X⟧ := ((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * V
  let a : Fin t → ℤ := fun j ↦ -((beukersQ α).coeff (j.1 + 1))
  have hQ_ps : ((beukersQ α : ℤ[X]) : ℤ⟦X⟧) =
      1 - ∑ j : Fin t, PowerSeries.C (a j) * PowerSeries.X ^ (j.1 + 1) := by
    have hq := congrArg Polynomial.coeToPowerSeries.ringHom (beukersQ_eq_one_sub α)
    simp only [map_sub, map_one, map_sum, map_mul, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hq
    exact hq
  have hmul : ((beukersQ α ^ (k + 1) : ℤ[X]) : ℤ⟦X⟧) * V =
      F - ∑ j : Fin t, PowerSeries.C (a j) * (PowerSeries.X ^ (j.1 + 1) * F) := by
    calc
      ((beukersQ α ^ (k + 1) : ℤ[X]) : ℤ⟦X⟧) * V
        = ((beukersQ α * beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * V := by rw [pow_succ']
      _ = ((beukersQ α : ℤ[X]) : ℤ⟦X⟧) * F := by
          dsimp only [F]
          push_cast
          rw [mul_assoc]
      _ = (1 - ∑ j : Fin t, PowerSeries.C (a j) * PowerSeries.X ^ (j.1 + 1)) * F := by
          rw [hQ_ps]
      _ = F - ∑ j : Fin t, PowerSeries.C (a j) * (PowerSeries.X ^ (j.1 + 1) * F) := by
          rw [sub_mul, one_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc]
  change PowerSeries.coeff n (((beukersQ α ^ (k + 1) : ℤ[X]) : ℤ⟦X⟧) * V) = _
  rw [hmul, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_le : j.1 + 1 ≤ n := Nat.le_trans (Nat.succ_le_of_lt j.isLt) hn
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim)]
  rfl

private theorem abs_beukersVSeq_le {t : ℕ} (b : Fin t → ℤ) (α : Fin t → ℕ)
    {A : ℝ} (hA : 1 ≤ A) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, |(beukersV b α n : ℝ)| ≤ c * A ^ n) :
    let C : ℝ := 1 + ∑ j : Fin t, |((-((beukersQ α).coeff (j.1 + 1)) : ℤ) : ℝ)|
    ∀ k n : ℕ, t * k ≤ n → |(beukersVSeq b α k n : ℝ)| ≤ c * A ^ n * C ^ k := by
  intro C k
  let a : Fin t → ℤ := fun j ↦ -((beukersQ α).coeff (j.1 + 1))
  have hC0 : 0 ≤ C := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin t, |(a j : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  induction k with
  | zero =>
    intro n _
    rw [beukersVSeq_zero, pow_zero, mul_one]
    exact hc n
  | succ k ih =>
    intro n hn
    have htn : t ≤ n := Nat.le_trans (Nat.le_add_left t (t * k)) (by
      rw [Nat.mul_succ] at hn
      exact hn)
    have htkn : t * k ≤ n := Nat.le_trans (Nat.le_add_right (t * k) t) (by
      rw [Nat.mul_succ] at hn
      exact hn)
    rw [beukersVSeq_succ b α k htn]
    dsimp only [C, a]
    push_cast
    have hC_eq : C = 1 + ∑ i : Fin t, |(-((beukersQ α).coeff (i.1 + 1) : ℝ))| := by
      dsimp only [C]; push_cast; rfl
    have hsum_abs :
        |∑ j : Fin t, (-((beukersQ α).coeff (j.1 + 1) : ℝ)) *
            (beukersVSeq b α k (n - (j.1 + 1)) : ℝ)| ≤
          ∑ j : Fin t, |(-((beukersQ α).coeff (j.1 + 1) : ℝ))| *
            |(beukersVSeq b α k (n - (j.1 + 1)) : ℝ)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
    have hterm_le : ∀ j : Fin t,
        |(-((beukersQ α).coeff (j.1 + 1) : ℝ))| * |(beukersVSeq b α k (n - (j.1 + 1)) : ℝ)| ≤
          |(-((beukersQ α).coeff (j.1 + 1) : ℝ))| * (c * A ^ n * C ^ k) := by
      intro j
      have hsub_ge : t * k ≤ n - (j.1 + 1) := by
        have hj : j.1 + 1 ≤ t := Nat.succ_le_of_lt j.isLt
        rw [Nat.mul_succ] at hn; omega
      have hApow : A ^ (n - (j.1 + 1)) ≤ A ^ n :=
        pow_le_pow_right₀ hA (Nat.sub_le n (j.1 + 1))
      refine mul_le_mul_of_nonneg_left ((ih (n - (j.1 + 1)) hsub_ge).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hApow hc0) (pow_nonneg hC0 k)
    rw [← hC_eq]
    calc
      |(beukersVSeq b α k n : ℝ) -
          ∑ j : Fin t, (-((beukersQ α).coeff (j.1 + 1) : ℝ)) *
            (beukersVSeq b α k (n - (j.1 + 1)) : ℝ)|
        ≤ |(beukersVSeq b α k n : ℝ)| +
            |∑ j : Fin t, (-((beukersQ α).coeff (j.1 + 1) : ℝ)) *
              (beukersVSeq b α k (n - (j.1 + 1)) : ℝ)| := abs_sub _ _
      _ ≤ |(beukersVSeq b α k n : ℝ)| +
            ∑ j : Fin t, |(-((beukersQ α).coeff (j.1 + 1) : ℝ))| *
              |(beukersVSeq b α k (n - (j.1 + 1)) : ℝ)| := by gcongr
      _ ≤ c * A ^ n * C ^ k +
            ∑ j : Fin t, |(-((beukersQ α).coeff (j.1 + 1) : ℝ))| * (c * A ^ n * C ^ k) :=
          add_le_add (ih n htkn) (Finset.sum_le_sum fun j _ ↦ hterm_le j)
      _ = (1 + ∑ j : Fin t, |(-((beukersQ α).coeff (j.1 + 1) : ℝ))|) * (c * A ^ n * C ^ k) := by
          rw [← Finset.sum_mul]; ring
      _ = c * A ^ n * C ^ (k + 1) := by rw [← hC_eq, pow_succ']; ring

private theorem factorial_dvd_beukersVSeq {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ)
    (α : Fin t → ℕ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : t * k ≤ n) :
    ((k ! : ℕ) : ℤ) ∣ beukersVSeq b α k n := by
  let V : ℤ⟦X⟧ := PowerSeries.mk (beukersV b α)
  let w : ℕ → ℤ := fun m ↦ (Nat.descFactorial m k : ℤ) * beukersV b α (m - k)
  let W : ℤ⟦X⟧ := PowerSeries.mk w
  have hw_dvd : ∀ m : ℕ, ((k ! : ℕ) : ℤ) ∣ PowerSeries.coeff m W := by
    intro m
    rw [PowerSeries.coeff_mk]
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.factorial_dvd_descFactorial m k)) _
  have hW_mul_dvd :
      ((k ! : ℕ) : ℤ) ∣ PowerSeries.coeff n (((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * W) := by
    rw [PowerSeries.coeff_mul]
    exact Finset.dvd_sum fun ij _ ↦ dvd_mul_of_dvd_right (hw_dvd ij.2) _
  let term : ℕ → Fin t → ℤ⟦X⟧ := fun r j ↦
    PowerSeries.C ((r ! : ℤ) * b j) * (PowerSeries.X ^ r *
      PowerSeries.rescale (α j : ℤ) (PowerSeries.invOneSubPow ℤ (r + 1)).val)
  have hdiff_eq :
      V - W = ∑ r ∈ Finset.range k, ∑ j : Fin t, term r j := by
    ext m
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      beukersV_eq_sum_descFactorial b α hk m, add_sub_cancel_right]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases lt_or_ge m r with hmr | hrm
    · rw [Nat.descFactorial_of_lt hmr, Nat.cast_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [term]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hmr h).elim), mul_zero]
    · obtain ⟨s, rfl⟩ : ∃ s, m = s + r := ⟨m - r, (Nat.sub_add_cancel hrm).symm⟩
      rw [Nat.add_sub_cancel_right, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        beukersU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left r s)).elim), Nat.add_sub_cancel_right,
        PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        PowerSeries.coeff_mk, Nat.add_comm r s]
      ring
  have hterm_poly : ∀ r ∈ Finset.range k, ∀ j : Fin t,
      ∃ P : ℤ[X], P.natDegree < t * k ∧
        ((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * term r j = (P : ℤ⟦X⟧) := by
    intro r hr j
    have hrk : r < k := Finset.mem_range.mp hr
    have hr1 : r + 1 ≤ k := Nat.succ_le_of_lt hrk
    let qfac : Fin t → ℤ[X] := fun i ↦ 1 - Polynomial.C (α i : ℤ) * Polynomial.X
    have hqfac_deg : ∀ i : Fin t, (qfac i).natDegree ≤ 1 := by
      intro i
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, zero_max]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    let Qrest : ℤ[X] :=
      qfac j ^ (k - (r + 1)) * (∏ i ∈ Finset.univ.erase j, qfac i) ^ k
    have hQpow : beukersQ α ^ k = qfac j ^ (r + 1) * Qrest := by
      have hQ1 : beukersQ α = qfac j * ∏ i ∈ Finset.univ.erase j, qfac i := by
        rw [beukersQ]
        exact (Finset.mul_prod_erase Finset.univ qfac (Finset.mem_univ j)).symm
      rw [hQ1, mul_pow]
      have hsplit : qfac j ^ k = qfac j ^ (r + 1) * qfac j ^ (k - (r + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hr1]
      rw [hsplit]
      dsimp only [Qrest]
      ring
    let P : ℤ[X] := Qrest * Polynomial.C ((r ! : ℤ) * b j) * Polynomial.X ^ r
    refine ⟨P, ?_, ?_⟩
    · have hdeg_rest : Qrest.natDegree ≤ (k - (r + 1)) + k * (t - 1) := by
        refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
        · simpa using (Polynomial.natDegree_pow_le (p := qfac j) (n := k - (r + 1))).trans
            (Nat.mul_le_mul_left (k - (r + 1)) (hqfac_deg j))
        · refine (Polynomial.natDegree_pow_le (n := k)).trans (Nat.mul_le_mul_left k ?_)
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have hsum1 : ∑ i ∈ Finset.univ.erase j, (qfac i).natDegree ≤
              ∑ _i ∈ Finset.univ.erase j, 1 :=
            Finset.sum_le_sum fun i _ ↦ hqfac_deg i
          refine hsum1.trans ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have hdeg_P : P.natDegree ≤ Qrest.natDegree + 0 + r := by
        refine (Polynomial.natDegree_mul_le (p := Qrest * Polynomial.C ((r ! : ℤ) * b j))
          (q := Polynomial.X ^ r)).trans
          (add_le_add ?_ (Polynomial.natDegree_X_pow_le r))
        refine (Polynomial.natDegree_mul_le (p := Qrest)
          (q := Polynomial.C ((r ! : ℤ) * b j))).trans (add_le_add_right ?_ Qrest.natDegree)
        rw [Polynomial.natDegree_C]
      have hkt : k - (r + 1) + k * (t - 1) + r < t * k := by
        have hmul_sub : k * (t - 1) = k * t - k := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hkt_ge : k ≤ k * t := Nat.le_mul_of_pos_right k ht
        rw [hmul_sub, Nat.mul_comm t k]
        omega
      omega
    · have hinv : ((qfac j ^ (r + 1) : ℤ[X]) : ℤ⟦X⟧) *
          PowerSeries.rescale (α j : ℤ) (PowerSeries.invOneSubPow ℤ (r + 1)).val = 1 := by
        have h := congrArg (PowerSeries.rescale (α j : ℤ))
          (PowerSeries.invOneSubPow ℤ (r + 1)).inv_val
        rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_mul, map_pow, map_sub, map_one,
          PowerSeries.rescale_X] at h
        have hq_coe : ((qfac j ^ (r + 1) : ℤ[X]) : ℤ⟦X⟧) =
            (1 - PowerSeries.C (α j : ℤ) * PowerSeries.X) ^ (r + 1) := by
          dsimp only [qfac]
          push_cast
          rfl
        rw [hq_coe]
        exact h
      calc
        ((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * term r j
          = ((Qrest * Polynomial.C ((r ! : ℤ) * b j) * Polynomial.X ^ r : ℤ[X]) : ℤ⟦X⟧) *
              (((qfac j ^ (r + 1) : ℤ[X]) : ℤ⟦X⟧) *
                PowerSeries.rescale (α j : ℤ) (PowerSeries.invOneSubPow ℤ (r + 1)).val) := by
            dsimp only [term]
            rw [hQpow]
            push_cast
            ring
        _ = (P : ℤ⟦X⟧) * 1 := by
            dsimp only [P]
            rw [hinv]
        _ = (P : ℤ⟦X⟧) := mul_one _
  choose P_rj hdeg_rj hmul_rj using hterm_poly
  have hdiff_zero :
      PowerSeries.coeff n (((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * (V - W)) = 0 := by
    rw [hdiff_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hmul_rj r hr j, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg_rj r hr j) hn)
  have hV_split :
      beukersVSeq b α k n =
        PowerSeries.coeff n (((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * (V - W)) +
          PowerSeries.coeff n (((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * W) := by
    rw [← map_add, ← mul_add, sub_add_cancel]
    rfl
  rw [hV_split, hdiff_zero, zero_add]
  exact hW_mul_dvd

/-- Rationality of $\sum_{n \ge 0} v_n x^n$ when $v_n = O(A^n)$ for some $A \ge 1$. -/
theorem isRational_sum_factorial_mul_partial_sum
    {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ) (hb : ∀ j, b j ≠ 0)
    (α : Fin t → ℕ) (hα : Function.Injective α)
    {A : ℝ} (hA : 1 ≤ A)
    (hbound : ∃ c ≥ 0, ∀ n : ℕ, |(beukersV b α n : ℝ)| ≤ c * A ^ n) :
    ∃ (k : ℕ) (P : ℤ[X]), 0 < k ∧
      ((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mk (beukersV b α) = (P : ℤ⟦X⟧) ∧
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (beukersV b α))).IsRational := by
  obtain ⟨c, hc0, hc⟩ := hbound
  have hc_pos : 0 < c := pos_const_of_beukersV_bound ht b hb α hα hc0 hc
  let a : Fin t → ℤ := fun j ↦ -((beukersQ α).coeff (j.1 + 1))
  let C : ℝ := 1 + ∑ j : Fin t, |(a j : ℝ)|
  have hC0 : 0 ≤ C := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin t, |(a j : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hVbound := abs_beukersVSeq_le b α hA hc0 hc
  let K : ℝ := A ^ (2 * t) * C
  have htend :
      Filter.Tendsto (fun k : ℕ ↦ K ^ k / (k ! : ℝ)) Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop K
  have hev : ∀ᶠ k : ℕ in Filter.atTop, K ^ k / (k ! : ℝ) < c⁻¹ :=
    htend.eventually (gt_mem_nhds (inv_pos.mpr hc_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₁, hk₁⟩ := hev
  let k₀ : ℕ := max k₁ 1
  have hk₀_pos : 1 ≤ k₀ := le_max_right k₁ 1
  have hstrict : ∀ k : ℕ, k₀ ≤ k → c * A ^ (2 * t * k) * C ^ k < (k ! : ℝ) := by
    intro k hk
    have hrf_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlt1 : K ^ k / (k ! : ℝ) < c⁻¹ := hk₁ k (le_trans (le_max_left k₁ 1) hk)
    have hlt2 : c * K ^ k < (k ! : ℝ) := by
      calc
        c * K ^ k = (c * (K ^ k / (k ! : ℝ))) * (k ! : ℝ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hrf_pos.ne']
        _ < (c * c⁻¹) * (k ! : ℝ) := by gcongr
        _ = (k ! : ℝ) := by rw [mul_inv_cancel₀ hc_pos.ne', one_mul]
    have hKpow : c * K ^ k = c * A ^ (2 * t * k) * C ^ k := by
      dsimp only [K]
      rw [mul_pow, ← pow_mul]
      ring
    rwa [← hKpow]
  have hN : ∀ k n : ℕ, k₀ ≤ k → t * k ≤ n → n ≤ 2 * t * k →
      beukersVSeq b α k n = 0 := by
    intro k n hk hlo hhi
    by_contra hne
    have hk1 : 1 ≤ k := le_trans hk₀_pos hk
    obtain ⟨m, hm⟩ := factorial_dvd_beukersVSeq ht b α hk1 hlo
    have hm_ne : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      exact hne hm
    have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    have hfact_le : (k ! : ℝ) ≤ |(beukersVSeq b α k n : ℝ)| := by
      have hk_nonneg : (0 : ℤ) ≤ (k ! : ℤ) := Int.natCast_nonneg _
      have habs : (k ! : ℤ) ≤ |beukersVSeq b α k n| := by
        rw [hm, abs_mul, abs_of_nonneg hk_nonneg]
        exact le_mul_of_one_le_right hk_nonneg hm_abs
      exact_mod_cast habs
    have hApow : A ^ n ≤ A ^ (2 * t * k) := pow_le_pow_right₀ hA hhi
    have hupper : |(beukersVSeq b α k n : ℝ)| ≤ c * A ^ (2 * t * k) * C ^ k := by
      refine (hVbound k n hlo).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hApow hc0) (pow_nonneg hC0 k)
    linarith [hstrict k hk]
  have hM : ∀ d : ℕ, ∀ k : ℕ, k₀ ≤ k → beukersVSeq b α k (2 * t * k + d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk
      have hk1 : 1 ≤ k := le_trans hk₀_pos hk
      have htk_le_2tk : t * k ≤ 2 * t * k := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left (t * k) (by decide)
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · rw [add_zero]
        exact hN k (2 * t * k) hk htk_le_2tk le_rfl
      · have htn : t ≤ 2 * t * k + d := by
          have h1 : t ≤ t * k := Nat.le_mul_of_pos_right t hk1
          omega
        have hrec := beukersVSeq_succ b α k htn
        have hk_eq : beukersVSeq b α k (2 * t * k + d) =
            beukersVSeq b α (k + 1) (2 * t * k + d) +
              ∑ j : Fin t, a j * beukersVSeq b α k (2 * t * k + d - (j.1 + 1)) := by
          dsimp only [a]
          linarith
        have h2tk_assoc : 2 * t * k = t * k + t * k := by ring
        have h2tk_succ : 2 * t * (k + 1) = t * k + t * k + 2 * t := by ring
        have htk_succ : t * (k + 1) = t * k + t := by ring
        have ht_le_tk : t ≤ t * k := Nat.le_mul_of_pos_right t hk1
        have hterm0 : beukersVSeq b α (k + 1) (2 * t * k + d) = 0 := by
          by_cases hle : 2 * t * k + d ≤ 2 * t * (k + 1)
          · have hlo : t * (k + 1) ≤ 2 * t * k + d := by
              rw [h2tk_assoc, htk_succ]
              omega
            exact hN (k + 1) (2 * t * k + d) (by omega) hlo hle
          · have hd_gt : 2 * t < d := by
              rw [h2tk_assoc, h2tk_succ] at hle
              omega
            let d' := d - 2 * t
            have hd'_lt : d' < d := by omega
            have hn_eq : 2 * t * k + d = 2 * t * (k + 1) + d' := by
              rw [h2tk_assoc, h2tk_succ]
              omega
            rw [hn_eq]
            exact ih d' hd'_lt (k + 1) (by omega)
        have hsum0 :
            (∑ j : Fin t, a j * beukersVSeq b α k (2 * t * k + d - (j.1 + 1))) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
          have hjt : j.1 + 1 ≤ t := Nat.succ_le_of_lt j.isLt
          have hsub0 : beukersVSeq b α k (2 * t * k + d - (j.1 + 1)) = 0 := by
            by_cases hdj : d < j.1 + 1
            · have hlo : t * k ≤ 2 * t * k + d - (j.1 + 1) := by
                rw [h2tk_assoc]
                omega
              have hhi : 2 * t * k + d - (j.1 + 1) ≤ 2 * t * k := by
                rw [h2tk_assoc]
                omega
              exact hN k (2 * t * k + d - (j.1 + 1)) hk hlo hhi
            · let d' := d - (j.1 + 1)
              have hd'_lt : d' < d := by omega
              have hn_eq : 2 * t * k + d - (j.1 + 1) = 2 * t * k + d' := by omega
              rw [hn_eq]
              exact ih d' hd'_lt k hk
          rw [hsub0, mul_zero]
        rw [hk_eq, hterm0, hsum0, add_zero]
  let P : ℤ[X] := ∑ m ∈ Finset.range (2 * t * k₀),
    Polynomial.C (beukersVSeq b α k₀ m) * Polynomial.X ^ m
  have hmul : ((beukersQ α ^ k₀ : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mk (beukersV b α) = (P : ℤ⟦X⟧) := by
    have hP_coe : (P : ℤ⟦X⟧) =
        ∑ m ∈ Finset.range (2 * t * k₀),
          PowerSeries.C (beukersVSeq b α k₀ m) * PowerSeries.X ^ m := by
      change Polynomial.coeToPowerSeries.ringHom P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X]
    ext n
    change beukersVSeq b α k₀ n = PowerSeries.coeff n (P : ℤ⟦X⟧)
    rw [hP_coe, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < 2 * t * k₀
    · symm
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        simp [hmn.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [not_lt] at hn
      obtain ⟨d, hd⟩ : ∃ d, n = 2 * t * k₀ + d :=
        ⟨n - 2 * t * k₀, (Nat.add_sub_of_le hn).symm⟩
      rw [hd, hM d k₀ le_rfl]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < 2 * t * k₀ := Finset.mem_range.mp hm
      have hne : 2 * t * k₀ + d ≠ m := by omega
      simp [hne]
  refine ⟨k₀, P, hk₀_pos, hmul, ?_⟩
  rw [PowerSeries.isRational_def]
  let Q_C : ℂ[X] := Polynomial.map (Int.castRingHom ℂ) (beukersQ α ^ k₀)
  let P_C : ℂ[X] := Polynomial.map (Int.castRingHom ℂ) P
  have hQ_ne : Q_C ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    have hQ0 : (beukersQ α ^ k₀).eval 0 = 1 := by
      rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_beukersQ, one_pow]
    dsimp only [Q_C] at hev
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hQ0,
      map_one, Polynomial.eval_zero] at hev
    exact one_ne_zero hev
  have hmap_poly : ∀ R : ℤ[X],
      PowerSeries.map (Int.castRingHom ℂ) (R : ℤ⟦X⟧) =
        ((Polynomial.map (Int.castRingHom ℂ) R : ℂ[X]) : ℂ⟦X⟧) := by
    intro R
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  refine ⟨P_C, Q_C, hQ_ne, ?_⟩
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hmul
  rw [map_mul, hmap_poly, hmap_poly] at hmap
  exact hmap

/-- Asymptotic `IsBigO` formulation of `isRational_sum_factorial_mul_partial_sum`: if
$v_n = O(A^n)$ as $n \to \infty$ for some $A \ge 1$, then $Q(X)^k V(X) \in \mathbb{Z}[X]$ for some
$k \ge 1$ and $V(X) \in \mathbb{C}\llbracket X \rrbracket$ is rational. -/
theorem isRational_sum_factorial_mul_partial_sum_of_isBigO
    {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ) (hb : ∀ j, b j ≠ 0)
    (α : Fin t → ℕ) (hα : Function.Injective α)
    {A : ℝ} (hA : 1 ≤ A)
    (hbound : (fun n : ℕ ↦ (beukersV b α n : ℝ)) =O[Filter.atTop] fun n ↦ A ^ n) :
    ∃ (k : ℕ) (P : ℤ[X]), 0 < k ∧
      ((beukersQ α ^ k : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mk (beukersV b α) = (P : ℤ⟦X⟧) ∧
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (beukersV b α))).IsRational := by
  rw [Asymptotics.isBigO_iff] at hbound
  obtain ⟨c, hc⟩ := hbound
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  let c₀ : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun m ↦ |(beukersV b α m : ℝ)|
  let C : ℝ := max (max c 0) c₀
  refine isRational_sum_factorial_mul_partial_sum ht b hb α hα hA ⟨C, ?_, fun n ↦ ?_⟩
  · exact le_trans (le_max_right c 0) (le_max_left _ _)
  · have hA_pow_one : (1 : ℝ) ≤ A ^ n := one_le_pow₀ hA
    have hA_pow_nonneg : (0 : ℝ) ≤ A ^ n := le_trans zero_le_one hA_pow_one
    rcases le_or_gt N n with hn | hn
    · have h1 := hN n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA_pow_nonneg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left c 0).trans (le_max_left _ _)) hA_pow_nonneg)
    · have hm : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)
      have hle : |(beukersV b α n : ℝ)| ≤ C :=
        (Finset.le_sup' (fun m ↦ |(beukersV b α m : ℝ)|) hm).trans (le_max_right _ _)
      have hC_nonneg : 0 ≤ C := le_trans (le_max_right c 0) (le_max_left _ _)
      exact hle.trans (le_mul_of_one_le_right hC_nonneg hA_pow_one)

/-! ### 3. Concrete benchmark evaluations -/

/-- Concrete evaluation of `beukersV` for $t = 2$, $b = (1, -1)$, $\alpha = (1, 2)$, and $n = 2$:
$v_2 = 2!(0 / 0! - 1 / 1! - 3 / 2!) = -5$. -/
theorem benchmark_beukersV_two :
    beukersV ![1, -1] ![1, 2] 2 = -5 := by
  decide

/-- Concrete evaluation of `beukersQ` for $\alpha = (1, 2)$:
$(1 - X)(1 - 2X) = 1 - 3X + 2X^2$. -/
theorem benchmark_beukersQ_two :
    beukersQ ![1, 2] = 1 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 := by
  rw [beukersQ_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one,
    Nat.cast_ofNat, Polynomial.C_1, one_mul]
  rw [show (3 : ℤ) = 1 + 2 from rfl, map_add, Polynomial.C_1]
  ring

/-- Concrete evaluation exercising `beukersV_eq_sum_descFactorial` for $b = (1, -1)$,
$\alpha = (1, 2)$, $k = 2$, and $n = 4$:
$v_4 = (4)_0 u_4 + (4)_1 u_3 + (4)_2 v_2 = -15 - 28 - 60 = -103$. -/
theorem benchmark_beukersV_descFactorial :
    beukersV ![1, -1] ![1, 2] 4 =
      (∑ r ∈ Finset.range 2,
        (Nat.descFactorial 4 r : ℤ) * beukersU ![1, -1] ![1, 2] (4 - r)) +
        (Nat.descFactorial 4 2 : ℤ) * beukersV ![1, -1] ![1, 2] (4 - 2) ∧
      beukersV ![1, -1] ![1, 2] 4 = -103 :=
  ⟨beukersV_eq_sum_descFactorial ![1, -1] ![1, 2] (by decide : 1 ≤ 2) 4, by decide⟩

end Papers.arxiv_2601_01019

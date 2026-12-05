module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2607_11568.CommutingPermutations
public import Papers.arxiv_2607_11568.GeneralCriterion

import TauCeti.RingTheory.PowerSeries.Log

/-!
# Applications of Generalized D'Arcais Polynomials to Divisor Sums and Partitions

This module formalizes Section 4 (Subsections 4.1, 4.2, and 4.3) of Krystian Gajdzica,
Bernhard Heim, Markus Neuhauser, and Błażej Żmija, *Submultiplicative Polynomials in
Combinatorics* (`arXiv:2607.11568`), establishing power-sum divisor bounds, generating-function
and colored-partition interpretations, the repaired Bryan--Fulman bridge for commuting
permutations, and submultiplicativity for $\sigma_d$, $\lambda_\ell$, $\psi_\ell$, and the
overpartition weight $\bar{\sigma}$ (Theorem of Li and overpartition counts $\overline{p}(n)$).

## Main declarations

- **Power-sum divisor bounds and $\sigma_d$ submultiplicativity (Subsection 4.1)**:
  - `Combinatorics.pow_le_sigma`, `Combinatorics.sigma_one_le_mul_succ_div_two`,
    `Combinatorics.sigma_one_le_sq`, `Combinatorics.sigma_eq_mul_sum_divisors_inv_pow`,
    `Combinatorics.sigma_real_le_pow_mul_two_sub_inv`, `Combinatorics.sigma_lt_pow_succ`,
    `Combinatorics.sigma_le_pow_succ`: lower and upper bounds for
    `ArithmeticFunction.sigma d n`.
  - `Combinatorics.darcaisPoly_sigma_two_eval_one_eq_planePartition`,
    `Combinatorics.darcaisPoly_sigma_one_eq_iteratedDivisorSum_one`,
    `Combinatorics.darcaisPoly_sigma_submultiplicative`: plane-partition evaluation of
    $P_n^{\sigma_2}(1)$, identification $P_n^{\sigma_1} = P_n^{\lambda_1}$, and submultiplicativity
    of $n \mapsto P_n^{\sigma_d}(x)$ for $d \ge 1$ and $x \ge 2^d + 1$.
- **Iterated divisor sums, generating series, and Bryan--Fulman bridge (Subsection 4.1)**:
  - `Combinatorics.weightedDivisorSum_mul_iteratedDivisorSum`,
    `Combinatorics.eval_natCast_darcaisPoly_weightedDivisorSum`,
    `Combinatorics.eval_natCast_darcaisPoly_iteratedDivisorSum_eq_weightedPartitionCount`,
    `Combinatorics.eval_natCast_darcaisPoly_iteratedDivisorSum_eq_card_coloredPartition`:
    colored-partition and $A$-partition interpretation of $P_n^{\lambda_\ell}(k)$.
  - `Combinatorics.logOf_mk_eval_darcaisPoly`, `Combinatorics.mk_eval_darcaisPoly_eq_subst_exp`,
    `Combinatorics.darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries`,
    `Combinatorics.darcaisPoly_iteratedDivisorSum_series_eq_tprod`,
    `Combinatorics.darcaisPoly_iteratedDivisorSum_series_eq_plethysticExp`,
    `Combinatorics.logOf_darcaisPoly_iteratedDivisorSum_series`,
    `Combinatorics.mk_eval_darcaisPoly_iteratedDivisorSum_eq_subst_exp`: Euler product,
    plethystic exponential, formal logarithm, and exponential generating-series identities.
  - `Combinatorics.card_commutingPermTuples_div_factorial_eq_darcaisPoly`,
    `Combinatorics.card_commutingPermTuples_one_two_div_factorial_ne_darcaisPoly_one`,
    `Combinatorics.darcaisPoly_iteratedDivisorSum_submultiplicative`: repaired Bryan--Fulman
    formula $\#C_{\ell, n} / n! = P_n^{\lambda_{\ell-1}}(1)$ and submultiplicativity of
    $n \mapsto P_n^{\lambda_\ell}(x)$ for $\ell \ge 1$ and $x \ge 2^{\ell+1} - 1$.
- **Power sequences $\psi_\ell$ (Subsection 4.2)**:
  - `Combinatorics.darcaisPoly_psiSeq_submultiplicative`: submultiplicativity of
    $n \mapsto P_n^{\psi_\ell}(x)$ for all $\ell \ge 0$ and $x \ge 2^\ell$.
- **Overpartition function (Subsection 4.3)**:
  - `Combinatorics.overpartitionDivisorWeight`, `Combinatorics.overpartitionDivisorWeight_def`,
    `Combinatorics.halfOverpartitionDivisorWeight`,
    `Combinatorics.halfOverpartitionDivisorWeight_def`,
    `Combinatorics.overpartitionDivisorWeight_two_pow_mul`,
    `Combinatorics.halfOverpartitionDivisorWeight_two_pow_mul`,
    `Combinatorics.halfOverpartitionDivisorWeight_one`,
    `Combinatorics.halfOverpartitionDivisorWeight_two`,
    `Combinatorics.overpartitionDivisorWeight_eq_two_mul_half`,
    `Combinatorics.eval_darcaisPoly_overpartitionDivisorWeight`,
    `Combinatorics.le_halfOverpartitionDivisorWeight`,
    `Combinatorics.halfOverpartitionDivisorWeight_le_sq`: weights $\bar{\sigma}$ and
    $\hat{\sigma}$, scaling identity $P_n^{\bar{\sigma}}(x) = P_n^{\hat{\sigma}}(2x)$, and
    polynomial bounds $n \le \hat{\sigma}(n) \le n^2$.
  - `Combinatorics.eval_one_darcaisPoly_overpartitionDivisorWeight`,
    `Combinatorics.darcaisPoly_overpartition_submultiplicative`,
    `Combinatorics.overpartitionCount_submultiplicative`: bridge
    $P_n^{\bar{\sigma}}(1) = \overline{p}(n)$, Theorem of Li ($x \ge 1$), and submultiplicativity
    of $\overline{p}(n)$.

## Source correspondence

`GHNZ_09072026.tex` (Section 4, lines 620–713):

- Subsection 4.1 (`\label{remark:p_A}`, `\label{Corollary: B-O (1) for sigma}`,
  `\label{Corollary: B-O (2) for gl}`, lines 622–677):
  `Combinatorics.darcaisPoly_sigma_two_eval_one_eq_planePartition`,
  `Combinatorics.darcaisPoly_sigma_one_eq_iteratedDivisorSum_one`,
  `Combinatorics.darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries`,
  `Combinatorics.darcaisPoly_iteratedDivisorSum_series_eq_tprod`,
  `Combinatorics.logOf_darcaisPoly_iteratedDivisorSum_series`,
  `Combinatorics.mk_eval_darcaisPoly_iteratedDivisorSum_eq_subst_exp`,
  `Combinatorics.card_commutingPermTuples_div_factorial_eq_darcaisPoly`,
  `Combinatorics.eval_natCast_darcaisPoly_iteratedDivisorSum_eq_weightedPartitionCount`,
  `Combinatorics.eval_natCast_darcaisPoly_iteratedDivisorSum_eq_card_coloredPartition`,
  `Combinatorics.darcaisPoly_sigma_submultiplicative`,
  `Combinatorics.darcaisPoly_iteratedDivisorSum_submultiplicative`,
  `Combinatorics.pow_le_sigma`, `Combinatorics.sigma_le_pow_succ`.
- Subsection 4.2 (lines 680–690):
  `Combinatorics.darcaisPoly_psiSeq_submultiplicative`.
- Subsection 4.3 (`\label{bounds hat:sigma}`, lines 695–712):
  `Combinatorics.overpartitionDivisorWeight`, `Combinatorics.halfOverpartitionDivisorWeight`,
  `Combinatorics.overpartitionDivisorWeight_two_pow_mul`,
  `Combinatorics.eval_darcaisPoly_overpartitionDivisorWeight`,
  `Combinatorics.le_halfOverpartitionDivisorWeight`,
  `Combinatorics.halfOverpartitionDivisorWeight_le_sq`,
  `Combinatorics.eval_one_darcaisPoly_overpartitionDivisorWeight`,
  `Combinatorics.darcaisPoly_overpartition_submultiplicative`,
  `Combinatorics.overpartitionCount_submultiplicative`.

-/

@[expose] public section

open Finset Polynomial
open scoped Nat PowerSeries PowerSeries.WithPiTopology

namespace Papers.«arxiv_2607_11568»

open Combinatorics

/-! ### Pure-`Nat` Evaluator for Finite `(*_n)` Verification -/

section FiniteVerification

private def darcaisDotNat (f : ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ
  | _, _, [], acc => acc
  | k, c, v :: vs, acc => darcaisDotNat f (k + 1) (c * vs.length) vs (acc + f k * c * v)

private lemma darcaisDotNat_eq (f : ℕ → ℕ) (k c : ℕ) (l : List ℕ) (acc : ℕ) :
    (darcaisDotNat f k c l acc : ℝ) =
      (acc : ℝ) + (c : ℝ) * (((l.length - 1)! : ℕ) : ℝ) *
        ∑ i ∈ Finset.range l.length,
          (f (k + i) : ℝ) * ((l.getD i 0 : ℝ) / (((l.length - 1 - i)! : ℕ) : ℝ)) := by
  induction l generalizing k c acc with
  | nil => simp [darcaisDotNat]
  | cons v vs ih =>
    rw [darcaisDotNat, ih (k + 1) (c * vs.length) (acc + f k * c * v), List.length_cons,
      Nat.add_sub_cancel, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, add_zero]
    have hshift :
        (∑ i ∈ Finset.range vs.length,
          (f (k + 1 + i) : ℝ) * ((vs.getD i 0 : ℝ) / (((vs.length - (i + 1))! : ℕ) : ℝ))) =
          ∑ i ∈ Finset.range vs.length,
            (f (k + 1 + i) : ℝ) * ((vs.getD i 0 : ℝ) / (((vs.length - 1 - i)! : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show vs.length - (i + 1) = vs.length - 1 - i by omega]
    have hshift_k :
        (∑ i ∈ Finset.range vs.length,
          (f (k + (i + 1)) : ℝ) * ((vs.getD i 0 : ℝ) / (((vs.length - (i + 1))! : ℕ) : ℝ))) =
          ∑ i ∈ Finset.range vs.length,
            (f (k + 1 + i) : ℝ) * ((vs.getD i 0 : ℝ) / (((vs.length - 1 - i)! : ℕ) : ℝ)) := by
      rw [← hshift]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]
    rw [hshift_k]
    cases hlen : vs.length with
    | zero =>
      have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
      push_cast
      ring
    | succ r =>
      have hfac_eq : (r + 1)! = (r + 1) * r ! := Nat.factorial_succ r
      have hfac_real : (((r + 1)! : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * ((r ! : ℕ) : ℝ) := by
        exact_mod_cast hfac_eq
      have hfac_ne : (((r + 1)! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
      have hr1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      rw [Nat.add_sub_cancel, hfac_real, hr1]
      push_cast
      field_simp [hfac_ne]
      ring

private def darcaisRevListNat (f : ℕ → ℕ) (x : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := darcaisRevListNat f x n
    (x * darcaisDotNat f 1 1 prev 0) :: prev

private lemma darcaisRevListNat_spec (f : ℕ → ℕ) (x n : ℕ) :
    (darcaisRevListNat f x n).length = n + 1 ∧
      ∀ i ≤ n, ((darcaisRevListNat f x n).getD i 0 : ℝ) =
        (((n - i)! : ℕ) : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) (n - i)).eval (x : ℝ) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [darcaisRevListNat]
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih
    set prev := darcaisRevListNat f x m
    have hhead :
        ((x * darcaisDotNat f 1 1 prev 0 : ℕ) : ℝ) =
          (((m + 1)! : ℕ) : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) (m + 1)).eval (x : ℝ) := by
      rw [Nat.cast_mul, darcaisDotNat_eq, hlen, Nat.add_sub_cancel]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, one_mul]
      have hsum :
          (∑ i ∈ Finset.range (m + 1),
            (f (1 + i) : ℝ) * ((prev.getD i 0 : ℝ) / (((m - i)! : ℕ) : ℝ))) =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x : ℝ) := by
        refine Finset.sum_bij (fun i _ ↦ 1 + i) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩
        · intro _ _ _ _ h
          omega
        · intro k hk
          obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_range] at hi
          have hfac_ne : (((m - i)! : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
          rw [hget i (by omega), mul_div_cancel_left₀ _ hfac_ne, eval_mul, eval_C,
            show m + 1 - (1 + i) = m - i by omega]
      rw [hsum, darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, eq_ratCast]
      simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
      have hfac_succ : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m ! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hinv : ((m : ℝ) + 1) * (((m : ℝ) + 1)⁻¹) = 1 :=
        mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)
      rw [hfac_succ]
      calc (x : ℝ) * (((m ! : ℕ) : ℝ) *
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x : ℝ))
          = ((m ! : ℕ) : ℝ) * 1 * ((x : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
              (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x : ℝ)) := by
              ring
        _ = ((m ! : ℕ) : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹) *
              ((x : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
                (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x : ℝ)) := by
              rw [hinv]
        _ = ((m : ℝ) + 1) * ((m ! : ℕ) : ℝ) *
              (((m : ℝ) + 1)⁻¹ * (x : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
                (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x : ℝ)) := by
              ring
    refine ⟨by simp [darcaisRevListNat, prev, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [darcaisRevListNat, List.getD_cons_zero, Nat.sub_zero]
      exact hhead
    | succ j =>
      simp only [darcaisRevListNat, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (by omega)

private lemma darcaisRevListNat_headD_eq (f : ℕ → ℕ) (x n : ℕ) :
    ((darcaisRevListNat f x n).headD 0 : ℝ) =
      (((n ! : ℕ) : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) n).eval (x : ℝ)) := by
  obtain ⟨hlen, hget⟩ := darcaisRevListNat_spec f x n
  have h0 := hget 0 (Nat.zero_le n)
  cases h : darcaisRevListNat f x n with
  | nil => rw [h] at hlen; simp at hlen
  | cons a as => simpa [h] using h0

private def checkStepNat (f : ℕ → ℕ) (n qn : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkStepNat f n qn k && decide (n ! * f (n + (k + 1)) ≤ qn * f (k + 1))

private lemma checkStepNat_spec {f : ℕ → ℕ} {n qn M : ℕ}
    (h : checkStepNat f n qn M = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M → n ! * f (n + k) ≤ qn * f k := by
  induction M with
  | zero => intro k hk1 hk0; omega
  | succ m ih =>
    simp only [checkStepNat, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk1 hkm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact h.2
    · exact ih h.1 k hk1 (by omega)

private def checkPrefixListNat (f : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ => true
  | n + 1, qn :: rest => checkStepNat f (n + 1) qn (n + 1) && checkPrefixListNat f n rest

private lemma checkPrefixListNat_spec {f : ℕ → ℕ} {x₀ N : ℕ}
    (h : checkPrefixListNat f N (darcaisRevListNat f x₀ N) = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      n ! * f (n + k) ≤ (darcaisRevListNat f x₀ n).headD 0 * f k := by
  induction N with
  | zero => intro n hn1 hn0; omega
  | succ m ih =>
    change checkPrefixListNat f (m + 1)
      ((x₀ * darcaisDotNat f 1 1 (darcaisRevListNat f x₀ m) 0) ::
        darcaisRevListNat f x₀ m) = true at h
    simp only [checkPrefixListNat, Bool.and_eq_true] at h
    intro n hn1 hnm k hk1 hkn
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simpa [darcaisRevListNat] using checkStepNat_spec h.1 k hk1 hkn
    · exact ih h.2 n hn1 (by omega) k hk1 hkn

private lemma satisfiesMaxQuotientBound_of_decide (g_nat g_loop : ℕ → ℕ) (x₀ N : ℕ)
    (h_eq : ∀ k : ℕ, 1 ≤ k → g_loop k = g_nat k)
    (h_pos : ∀ k : ℕ, 1 ≤ k → 0 < g_nat k)
    (h_dec : checkPrefixListNat g_loop N (darcaisRevListNat g_loop x₀ N) = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → SatisfiesMaxQuotientBound (fun k ↦ (g_nat k : ℝ)) (x₀ : ℝ) n := by
  have hspec := checkPrefixListNat_spec h_dec
  intro n hn1 hnN
  rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_le_iff hn1]
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hnat : n ! * g_loop (n + k) ≤ (darcaisRevListNat g_loop x₀ n).headD 0 * g_loop k :=
    hspec n hn1 hnN k hk1 hkn
  have hreal : ((n ! : ℕ) : ℝ) * (g_loop (n + k) : ℝ) ≤
      ((darcaisRevListNat g_loop x₀ n).headD 0 : ℝ) * (g_loop k : ℝ) := by
    exact_mod_cast hnat
  rw [darcaisRevListNat_headD_eq, h_eq (n + k) (by omega), h_eq k hk1] at hreal
  have hcongr : darcaisPoly (fun j ↦ (g_loop j : ℝ)) n =
      darcaisPoly (fun j ↦ (g_nat j : ℝ)) n :=
    darcaisPoly_congr fun j hj ↦ by rw [h_eq j (Finset.mem_Icc.mp hj).1]
  rw [hcongr] at hreal
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hk_pos : (0 : ℝ) < (g_nat k : ℝ) := Nat.cast_pos.mpr (h_pos k hk1)
  have hmul : (g_nat (n + k) : ℝ) ≤ (darcaisPoly (fun j ↦ (g_nat j : ℝ)) n).eval (x₀ : ℝ) *
      (g_nat k : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hfac_pos
    linarith
  exact (div_le_iff₀ hk_pos).mpr hmul

private lemma satisfiesMaxQuotientBound_congr {g₁ g₂ : ℕ → ℝ} {x₀ : ℝ} {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 (2 * n), g₁ k = g₂ k)
    (hsat : SatisfiesMaxQuotientBound g₁ x₀ n) :
    SatisfiesMaxQuotientBound g₂ x₀ n := by
  rw [satisfiesMaxQuotientBound_iff] at hsat ⊢
  rw [← maxQuotientRatio_congr h]
  have hpoly : darcaisPoly g₁ n = darcaisPoly g₂ n :=
    darcaisPoly_congr fun k hk ↦ h k (Finset.Icc_subset_Icc_right (by omega) hk)
  rwa [← hpoly]

private def dvdSumLoop (term : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dvdSumLoop term n k + if n % (k + 1) = 0 then term (k + 1) else 0

private lemma dvdSumLoop_eq_filter (term : ℕ → ℕ) (n m : ℕ) :
    dvdSumLoop term n m = ∑ k ∈ (Finset.Icc 1 m).filter (· ∣ n), term k := by
  induction m with
  | zero => simp [dvdSumLoop]
  | succ k ih =>
    rw [dvdSumLoop, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    have hdvd_iff : n % (k + 1) = 0 ↔ k + 1 ∣ n := Nat.dvd_iff_mod_eq_zero.symm
    by_cases hd : k + 1 ∣ n
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd, Finset.sum_insert, add_comm]
      exact fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1
    · rw [ite_eq_right (fun h ↦ hd (hdvd_iff.mp h)), ite_eq_right hd, add_zero]

private lemma dvdSumLoop_self (term : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dvdSumLoop term n n = ∑ k ∈ n.divisors, term k := by
  rw [dvdSumLoop_eq_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hkn⟩ ↦ ⟨hkn, by omega⟩,
    fun ⟨hkn, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hkn (by omega), Nat.le_of_dvd (by omega) hkn⟩, hkn⟩⟩

private lemma sigmaLoop_self (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dvdSumLoop (fun k ↦ k ^ d) n n = ArithmeticFunction.sigma d n := by
  rw [dvdSumLoop_self _ hn, ArithmeticFunction.sigma_apply]

private def lamLoop : ℕ → ℕ → ℕ
  | 0, _ => 1
  | ℓ + 1, n => dvdSumLoop (fun k ↦ k * lamLoop ℓ k) n n

private lemma lamLoop_self (ℓ : ℕ) :
    ∀ n : ℕ, 1 ≤ n → lamLoop ℓ n = iteratedDivisorSum ℓ n := by
  induction ℓ with
  | zero => intro _ _; rw [lamLoop, iteratedDivisorSum_zero_left]
  | succ ℓ ih =>
    intro n hn
    rw [lamLoop, dvdSumLoop_self _ hn, iteratedDivisorSum_succ]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Nat.pos_of_mem_divisors hk)]

end FiniteVerification

/-! ### Power-Sum Divisor Bounds and Corollary for $\sigma_d$ -/

section SigmaBoundsAndCorollary

/-- Lower bound for the power-sum divisor function: `n ^ d ≤ σ_d(n)` for `1 ≤ d` and `1 ≤ n`. -/
theorem pow_le_sigma {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    n ^ d ≤ ArithmeticFunction.sigma d n := by
  rw [← weightedDivisorSum_pow_pred hd n, weightedDivisorSum_def]
  calc n ^ d = n * n ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    _ ≤ ∑ k ∈ n.divisors, k * k ^ (d - 1) :=
        Finset.single_le_sum (f := fun k ↦ k * k ^ (d - 1))
          (fun _ _ ↦ Nat.zero_le _) (n.mem_divisors_self (by omega))

/-- Triangular upper bound for `σ₁(n)`: `σ₁(n) ≤ n * (n + 1) / 2` for every `n : ℕ`. -/
theorem sigma_one_le_mul_succ_div_two (n : ℕ) :
    ArithmeticFunction.sigma 1 n ≤ n * (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk, Nat.divisor_le hk⟩
    have hsum_le : ArithmeticFunction.sigma 1 (m + 1) ≤ ∑ k ∈ Finset.Icc 1 (m + 1), k := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsub
    have htri : ∑ k ∈ Finset.Icc 1 (m + 1), k = (m + 1) * (m + 2) / 2 := by
      have hico : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hrange : ∑ k ∈ Finset.Icc 1 (m + 1), k = ∑ k ∈ Finset.range (m + 2), k := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 2), zero_add,
          hico]
      rw [hrange, Finset.sum_range_id, show m + 2 - 1 = m + 1 by omega, mul_comm]
    exact hsum_le.trans_eq htri

/-- Quadratic upper bound for `σ₁(n)`: `σ₁(n) ≤ n ^ 2` for `1 ≤ n`. -/
theorem sigma_one_le_sq {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
  have h1 := sigma_one_le_mul_succ_div_two n
  have h2 : n * (n + 1) ≤ 2 * n ^ 2 := by
    have hlin : n + 1 ≤ 2 * n := by omega
    calc n * (n + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n hlin
      _ = 2 * n ^ 2 := by ring
  exact h1.trans ((Nat.div_le_div_right h2).trans_eq (Nat.mul_div_right _ (by decide)))

/-- Reciprocal divisor-sum identity:
`(σ_d(n) : ℝ) = n ^ d * ∑ j ∈ n.divisors, ((j : ℝ) ^ d)⁻¹`. -/
theorem sigma_eq_mul_sum_divisors_inv_pow (d n : ℕ) :
    (ArithmeticFunction.sigma d n : ℝ) = (n : ℝ) ^ d * ∑ j ∈ n.divisors, ((j : ℝ) ^ d)⁻¹ := by
  rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hj).ne'
  rw [Nat.cast_pow, Nat.cast_div (Nat.dvd_of_mem_divisors hj) hj0, div_pow, div_eq_mul_inv]

private lemma sum_Icc_two_sub_inv_telescope {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (((j : ℝ) - 1)⁻¹ - (j : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Sharper real upper bound for `2 ≤ d` and `1 ≤ n`:
`(σ_d(n) : ℝ) ≤ (n : ℝ) ^ d * (2 - (n : ℝ)⁻¹)`. -/
theorem sigma_real_le_pow_mul_two_sub_inv {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma d n : ℝ) ≤ (n : ℝ) ^ d * (2 - (n : ℝ)⁻¹) := by
  rw [sigma_eq_mul_sum_divisors_inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1mem]
  have h1term : ((1 : ℕ) : ℝ) ^ d = 1 := by simp
  rw [h1term, inv_one]
  have hsub : n.divisors.erase 1 ⊆ Finset.Icc 2 n := fun j hj ↦ by
    rw [Finset.mem_erase] at hj
    have hj_pos := Nat.pos_of_mem_divisors hj.2
    have hj_le := Nat.divisor_le hj.2
    exact Finset.mem_Icc.mpr ⟨by omega, hj_le⟩
  have hle1 : ∑ j ∈ n.divisors.erase 1, ((j : ℝ) ^ d)⁻¹ ≤
      ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ d)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hle2 : ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ d)⁻¹ ≤
      ∑ j ∈ Finset.Icc 2 n, (((j : ℝ) - 1)⁻¹ - (j : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hpow : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ d :=
      pow_le_pow_right₀ (by linarith) hd
    have hinv1 : ((j : ℝ) ^ d)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have hprod : ((j : ℝ) - 1) * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hinv2 : ((j : ℝ) ^ 2)⁻¹ ≤ (((j : ℝ) - 1) * (j : ℝ))⁻¹ :=
      inv_anti₀ (mul_pos (by linarith) (by linarith)) hprod
    have htel : (((j : ℝ) - 1) * (j : ℝ))⁻¹ = ((j : ℝ) - 1)⁻¹ - (j : ℝ)⁻¹ := by
      have h1 : (j : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (j : ℝ) ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    exact hinv1.trans (hinv2.trans_eq htel)
  rw [sum_Icc_two_sub_inv_telescope hn] at hle2
  linarith [hle1.trans hle2]

/-- Strict power-sum bound for `2 ≤ d` and `2 ≤ n`: `σ_d(n) < n ^ (d + 1)`.
(At `n = 1`, equality `σ_d(1) = 1 = 1 ^ (d + 1)` holds.) -/
theorem sigma_lt_pow_succ {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ArithmeticFunction.sigma d n < n ^ (d + 1) := by
  have hreal := sigma_real_le_pow_mul_two_sub_inv hd (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt_fac : 2 - (n : ℝ)⁻¹ < (n : ℝ) := by linarith
  have hlt_real : (ArithmeticFunction.sigma d n : ℝ) < (n : ℝ) ^ (d + 1) := by
    calc (ArithmeticFunction.sigma d n : ℝ)
        ≤ (n : ℝ) ^ d * (2 - (n : ℝ)⁻¹) := hreal
      _ < (n : ℝ) ^ d * (n : ℝ) := mul_lt_mul_of_pos_left hlt_fac (pow_pos hn_pos d)
      _ = (n : ℝ) ^ (d + 1) := by rw [pow_succ]
  exact_mod_cast hlt_real

/-- Power-sum divisor upper bound: `σ_d(n) ≤ n ^ (d + 1)` for `1 ≤ d` and `1 ≤ n`. -/
theorem sigma_le_pow_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ArithmeticFunction.sigma d n ≤ n ^ (d + 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact sigma_one_le_sq hn
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · exact (sigma_lt_pow_succ hd2 hn2).le

private lemma sigma_two (d : ℕ) : ArithmeticFunction.sigma d 2 = 2 ^ d + 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by decide),
    one_pow, add_comm]

/-- Master bridge between generalized D'Arcais polynomials of weighted divisor sums and
sequence-weighted colored partition counts over any commutative `ℚ`-algebra `A`. -/
theorem eval_natCast_darcaisPoly_weightedDivisorSum {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ℕ → ℕ) (k n : ℕ) :
    (darcaisPoly (fun j ↦ (weightedDivisorSum α j : A)) n).eval (k : A) =
      (weightedPartitionCount (fun j ↦ k * α j) n : A) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hmul :
          ((m + 1 : ℕ) : A) *
            (darcaisPoly (fun j ↦ (weightedDivisorSum α j : A)) (m + 1)).eval (k : A) =
          ((m + 1 : ℕ) : A) * (weightedPartitionCount (fun j ↦ k * α j) (m + 1) : A) := by
        rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum]
        have hinv : ((m + 1 : ℕ) : A) * algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹) = 1 := by
          rw [← map_natCast (algebraMap ℚ A), ← map_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
        have hsum :
            ∑ j ∈ Finset.Icc 1 (m + 1),
                (C (weightedDivisorSum α j : A) *
                  darcaisPoly (fun r ↦ (weightedDivisorSum α r : A)) (m + 1 - j)).eval (k : A) =
              ∑ j ∈ Finset.Icc 1 (m + 1),
                (weightedDivisorSum α j : A) *
                  (weightedPartitionCount (fun r ↦ k * α r) (m + 1 - j) : A) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 := (Finset.mem_Icc.mp hj).1
          rw [eval_mul, eval_C, ih (m + 1 - j) (by omega)]
        have hrec := congrArg (Nat.cast (R := A))
          (mul_weightedPartitionCount_eq_sum_Icc (fun j ↦ k * α j) (m + 1))
        rw [Nat.cast_mul, Nat.cast_sum] at hrec
        have hw : ∀ j : ℕ, weightedDivisorSum (fun r ↦ k * α r) j = k * weightedDivisorSum α j :=
          fun j ↦ by
            rw [weightedDivisorSum_def, weightedDivisorSum_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        calc ((m + 1 : ℕ) : A) *
              (algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * (k : A) *
                ∑ j ∈ Finset.Icc 1 (m + 1),
                  (C (weightedDivisorSum α j : A) *
                    darcaisPoly (fun r ↦ (weightedDivisorSum α r : A)) (m + 1 - j)).eval
                    (k : A))
            = (((m + 1 : ℕ) : A) * algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹)) * (k : A) *
                ∑ j ∈ Finset.Icc 1 (m + 1),
                  (weightedDivisorSum α j : A) *
                    (weightedPartitionCount (fun r ↦ k * α r) (m + 1 - j) : A) := by
                push_cast at hsum ⊢; rw [hsum]; ring
          _ = ∑ j ∈ Finset.Icc 1 (m + 1),
                ((weightedDivisorSum (fun r ↦ k * α r) j : ℕ) : A) *
                  (weightedPartitionCount (fun r ↦ k * α r) (m + 1 - j) : A) := by
                rw [hinv, one_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hw j, Nat.cast_mul]
                ring
          _ = ((m + 1 : ℕ) : A) * (weightedPartitionCount (fun r ↦ k * α r) (m + 1) : A) := by
                simpa only [Nat.cast_mul] using hrec.symm
      have hres := congrArg (algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ·) hmul
      have hinv' : algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : A) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add, Nat.cast_one,
          inv_mul_cancel₀ (by positivity : (m : ℚ) + 1 ≠ 0), map_one]
      rwa [← mul_assoc, ← mul_assoc, hinv', one_mul, one_mul] at hres

/-- Plane-partition specialization: `P_n^{σ₂}(1)` equals the number of plane partitions of
volume `n`. -/
theorem darcaisPoly_sigma_two_eval_one_eq_planePartition (n : ℕ) :
    (darcaisPoly (fun k ↦ (ArithmeticFunction.sigma 2 k : ℝ)) n).eval 1 =
      (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
  have hd : darcaisPoly (fun k ↦ (ArithmeticFunction.sigma 2 k : ℝ)) n =
      darcaisPoly (fun k ↦ (weightedDivisorSum (fun j ↦ j ^ (2 - 1)) k : ℝ)) n :=
    darcaisPoly_congr fun k _ ↦ by rw [weightedDivisorSum_pow_pred (by decide : 1 ≤ 2) k]
  rw [hd, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    eval_natCast_darcaisPoly_weightedDivisorSum (fun j ↦ j ^ (2 - 1)) 1 n,
    weightedPartitionCount_congr (β := id) (fun m _ _ ↦ by simp), weightedPartitionCount_id]

/-- Identification `P_n^{σ₁}(X) = P_n^{λ₁}(X)` over any commutative `ℚ`-algebra `A`. -/
theorem darcaisPoly_sigma_one_eq_iteratedDivisorSum_one {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) :
    darcaisPoly (fun k ↦ (ArithmeticFunction.sigma 1 k : A)) n =
      darcaisPoly (fun k ↦ (iteratedDivisorSum 1 k : A)) n :=
  darcaisPoly_congr fun k _ ↦ by rw [iteratedDivisorSum_one_left k]

/-- For `1 ≤ d` and `2 ^ d + 1 ≤ x`, the sequence `n ↦ P_n^{σ_d}(x)` is submultiplicative. -/
theorem darcaisPoly_sigma_submultiplicative {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : (2 : ℝ) ^ d + 1 ≤ x) :
    IsSubmultiplicativeSeq
      (fun n ↦ (darcaisPoly (fun k ↦ (ArithmeticFunction.sigma d k : ℝ)) n).eval x) := by
  have hg1 : (ArithmeticFunction.sigma d 1 : ℝ) = 1 := by simp
  have hg2 : (ArithmeticFunction.sigma d 2 : ℝ) = (2 : ℝ) ^ d + 1 := by
    rw [sigma_two d]; push_cast; rfl
  have hg_bounds : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ d ≤ (ArithmeticFunction.sigma d n : ℝ) ∧
        (ArithmeticFunction.sigma d n : ℝ) ≤ (n : ℝ) ^ (d + 1) := fun n hn ↦
    ⟨by exact_mod_cast pow_le_sigma hd hn, by exact_mod_cast sigma_le_pow_succ hd hn⟩
  have hx' : (ArithmeticFunction.sigma d 2 : ℝ) ≤ x := hg2 ▸ hx
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < ArithmeticFunction.sigma d k := fun k hk ↦
    ArithmeticFunction.sigma_pos d k (by omega)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine darcaisPoly_submultiplicative_of_pow_bounds
        (g := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)) (ℓ := 1) le_rfl hg1 hg_bounds ?_ hx'
    rw [hg2, mainSubmultiplicativeCutoff_one, show (2 : ℝ) ^ 1 + 1 = ((3 : ℕ) : ℝ) by norm_num]
    exact satisfiesMaxQuotientBound_of_decide (ArithmeticFunction.sigma 1)
      (fun n ↦ dvdSumLoop (fun k ↦ k ^ 1) n n) 3 8 (fun _ hn ↦ sigmaLoop_self 1 hn) hpos
      (by decide)
  · rcases eq_or_lt_of_le (by omega : 2 ≤ d) with rfl | hd3
    · refine darcaisPoly_submultiplicative_of_pow_bounds
          (g := fun k ↦ (ArithmeticFunction.sigma 2 k : ℝ)) (ℓ := 2)
          (by decide) hg1 hg_bounds ?_ hx'
      rw [hg2, mainSubmultiplicativeCutoff_two, show (2 : ℝ) ^ 2 + 1 = ((5 : ℕ) : ℝ) by norm_num]
      exact satisfiesMaxQuotientBound_of_decide (ArithmeticFunction.sigma 2)
        (fun n ↦ dvdSumLoop (fun k ↦ k ^ 2) n n) 5 3 (fun _ hn ↦ sigmaLoop_self 2 hn) hpos
        (by decide)
    · rcases eq_or_lt_of_le (by omega : 3 ≤ d) with rfl | hd4
      · refine darcaisPoly_submultiplicative_of_pow_bounds
            (g := fun k ↦ (ArithmeticFunction.sigma 3 k : ℝ)) (ℓ := 3)
            (by decide) hg1 hg_bounds ?_ hx'
        rw [hg2, mainSubmultiplicativeCutoff_three,
          show (2 : ℝ) ^ 3 + 1 = ((9 : ℕ) : ℝ) by norm_num]
        exact satisfiesMaxQuotientBound_of_decide (ArithmeticFunction.sigma 3)
          (fun n ↦ dvdSumLoop (fun k ↦ k ^ 3) n n) 9 2 (fun _ hn ↦ sigmaLoop_self 3 hn) hpos
          (by decide)
      · exact darcaisPoly_submultiplicative_of_pow_bounds_ge_four
          (g := fun k ↦ (ArithmeticFunction.sigma d k : ℝ)) hd4 hg1 hg_bounds hx'

end SigmaBoundsAndCorollary

/-! ### Iterated Divisor Sums, Generating Series, Bryan--Fulman, and $\lambda_\ell$ Corollary -/

section IteratedDivisorApplications

/-- For `1 ≤ ℓ`, scaling `iteratedDivisorSum (ℓ - 1)` by `k` in `weightedDivisorSum` yields
`k * iteratedDivisorSum ℓ m`. -/
theorem weightedDivisorSum_mul_iteratedDivisorSum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k m : ℕ) :
    weightedDivisorSum (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) m =
      k * iteratedDivisorSum ℓ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, weightedDivisorSum_def, iteratedDivisorSum_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `1 ≤ ℓ` and `k, n : ℕ`, `P_n^{λ_ℓ}(k)` equals the sequence-weighted partition count
`weightedPartitionCount (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) n`. -/
theorem eval_natCast_darcaisPoly_iteratedDivisorSum_eq_weightedPartitionCount
    {A : Type*} [CommRing A] [Algebra ℚ A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k n : ℕ) :
    (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A) =
      (weightedPartitionCount (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) n : A) := by
  have hd : darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n =
      darcaisPoly (fun j ↦ (weightedDivisorSum (iteratedDivisorSum (ℓ - 1)) j : A)) n :=
    darcaisPoly_congr fun j _ ↦ by
      have h1 := weightedDivisorSum_mul_iteratedDivisorSum hℓ 1 j
      simp only [one_mul] at h1
      rw [h1]
  rw [hd, eval_natCast_darcaisPoly_weightedDivisorSum]

/-- Colored-partition interpretation of `P_n^{λ_ℓ}(k)` for `1 ≤ ℓ`: evaluation at `(k : A)` equals
the cardinality of `ColoredPartition (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) n`. -/
theorem eval_natCast_darcaisPoly_iteratedDivisorSum_eq_card_coloredPartition
    {A : Type*} [CommRing A] [Algebra ℚ A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k n : ℕ) :
    (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A) =
      (Fintype.card (ColoredPartition (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) n) : A) := by
  rw [eval_natCast_darcaisPoly_iteratedDivisorSum_eq_weightedPartitionCount hℓ k n,
    card_coloredPartition]

private lemma constantCoeff_mk_eval_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) (x : A) :
    PowerSeries.constantCoeff (PowerSeries.mk fun n ↦ (darcaisPoly g n).eval x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, darcaisPoly_zero,
    eval_one]

/-- Formal logarithm of the generating series `∑ P_n^g(x) q^n` for an arbitrary sequence `g` and
parameter `x : A`. -/
theorem logOf_mk_eval_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (x : A) :
    PowerSeries.logOf (PowerSeries.mk fun n ↦ (darcaisPoly g n).eval x) =
      PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℚ)⁻¹ • (x * g m) := by
  have hrhs : (PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℚ)⁻¹ • (x * g m)) =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • (x * g m) := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm]
  rw [hrhs, PowerSeries.logOf_eq_mk_iff (constantCoeff_mk_eval_darcaisPoly g x) (fun m ↦ x * g m)]
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun r ↦ x * g (r + 1)) *
        PowerSeries.coeff j (PowerSeries.mk fun r ↦ (darcaisPoly g r).eval x))]
  simp only [PowerSeries.coeff_mk]
  have hL : (∑ i ∈ Finset.range (m + 1), x * g (i + 1) * (darcaisPoly g (m - i)).eval x) =
      x * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩
    · intro _ _ _ _ h
      omega
    · intro k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rw [show m + 1 - (i + 1) = m - i by omega]
      ring
  have hR : (darcaisPoly g (m + 1)).eval x * ((m : A) + 1) =
      x * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x := by
    rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum]
    have hinv : algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m : A) + 1) = 1 := by
      rw [← map_one (algebraMap ℚ A), ← map_natCast (algebraMap ℚ A), ← map_add, ← map_mul,
        inv_mul_cancel₀ (by positivity : (m : ℚ) + 1 ≠ 0), map_one]
    have hsum : (∑ k ∈ Finset.Icc 1 (m + 1), (C (g k) * darcaisPoly g (m + 1 - k)).eval x) =
        ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C]
    rw [hsum]
    calc (algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * x *
            ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x) * ((m : A) + 1)
        = (algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m : A) + 1)) *
            (x * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x) := by ring
      _ = x * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x := by
            rw [hinv, one_mul]
  rw [hL, hR]

/-- Exponential generating-series identity for generalized D'Arcais polynomials:
`∑ P_n^g(x) q^n = exp (∑_{m ≥ 1} (x * g m / m) q^m)`. -/
theorem mk_eval_darcaisPoly_eq_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) (x : A) :
    PowerSeries.mk (fun n ↦ (darcaisPoly g n).eval x) =
      (PowerSeries.exp A).subst
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℚ)⁻¹ • (x * g m)) := by
  rw [← logOf_mk_eval_darcaisPoly g x,
    PowerSeries.subst_exp_logOf (constantCoeff_mk_eval_darcaisPoly g x)]

/-- Generating-series equality with `PowerSeries.weightedPartitionSeries` for `1 ≤ ℓ` and
`k : ℕ`. -/
theorem darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries
    {A : Type*} [CommRing A] [Algebra ℚ A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    PowerSeries.mk (fun n ↦ (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A)) =
      PowerSeries.weightedPartitionSeries A (fun j ↦ k * iteratedDivisorSum (ℓ - 1) j) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries,
    eval_natCast_darcaisPoly_iteratedDivisorSum_eq_weightedPartitionCount hℓ k n]

/-- Euler product identity for `∑ P_n^{λ_ℓ}(k) q^n` (`1 ≤ ℓ`, `k : ℕ`) over a Hausdorff
commutative `ℚ`-algebra `A`. -/
theorem darcaisPoly_iteratedDivisorSum_series_eq_tprod
    {A : Type*} [CommRing A] [Algebra ℚ A] [TopologicalSpace A] [T2Space A]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    PowerSeries.mk (fun n ↦ (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A)) =
      ∏' m : ℕ, (((PowerSeries.oneSubXPowUnit A (m + 1) m.succ_ne_zero)⁻¹ ^
        (k * iteratedDivisorSum (ℓ - 1) (m + 1)) : (PowerSeries A)ˣ) : PowerSeries A) := by
  rw [darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries hℓ k,
    PowerSeries.weightedPartitionSeries_eq_tprod]

/-- Plethystic exponential identity for `∑ P_n^{λ_ℓ}(k) q^n` (`1 ≤ ℓ`, `k : ℕ`). -/
theorem darcaisPoly_iteratedDivisorSum_series_eq_plethysticExp
    {A : Type*} [CommRing A] [Algebra ℚ A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    PowerSeries.mk (fun n ↦ (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A)) =
      PowerSeries.plethysticExp
        (PowerSeries.mk fun m ↦
          if m = 0 then (0 : A) else ((k * iteratedDivisorSum (ℓ - 1) m : ℕ) : A)) := by
  rw [darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries hℓ k,
    PowerSeries.weightedPartitionSeries_eq_plethysticExp]

/-- Formal logarithm identity for `∑ P_n^{λ_ℓ}(k) q^n` (`1 ≤ ℓ`, `k : ℕ`). -/
theorem logOf_darcaisPoly_iteratedDivisorSum_series
    {A : Type*} [CommRing A] [Algebra ℚ A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    PowerSeries.logOf
        (PowerSeries.mk fun n ↦
          (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval (k : A)) =
      PowerSeries.mk fun m ↦ (k : A) * ((m : ℚ)⁻¹ • (iteratedDivisorSum ℓ m : A)) := by
  rw [darcaisPoly_iteratedDivisorSum_series_eq_weightedPartitionSeries hℓ k,
    PowerSeries.logOf_weightedPartitionSeries]
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, weightedDivisorSum_mul_iteratedDivisorSum hℓ k m,
    Nat.cast_mul, Algebra.smul_def, Algebra.smul_def]
  ring

/-- Exponential generating-function identity for arbitrary parameter `x : A`:
`∑_{n ≥ 0} P_n^{λ_ℓ}(x) q^n = exp (x * ∑_{m ≥ 1} λ_ℓ(m) q^m / m)`. -/
theorem mk_eval_darcaisPoly_iteratedDivisorSum_eq_subst_exp
    {A : Type*} [CommRing A] [Algebra ℚ A] (ℓ : ℕ) (x : A) :
    PowerSeries.mk (fun n ↦ (darcaisPoly (fun j ↦ (iteratedDivisorSum ℓ j : A)) n).eval x) =
      (PowerSeries.exp A).subst
        (PowerSeries.mk fun m ↦ x * ((m : ℚ)⁻¹ • (iteratedDivisorSum ℓ m : A))) := by
  rw [mk_eval_darcaisPoly_eq_subst_exp]
  congr 1
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hm, Algebra.smul_def,
      Algebra.smul_def]
    ring

/-- Bryan--Fulman identity for commuting permutation tuples: for `1 ≤ ℓ` and `n : ℕ`,
`#(commutingPermTuples ℓ n) / n! = P_n^{λ_{ℓ-1}}(1)`. -/
theorem card_commutingPermTuples_div_factorial_eq_darcaisPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (#(commutingPermTuples ℓ n) : ℝ) / (n ! : ℝ) =
      (darcaisPoly (fun j ↦ (iteratedDivisorSum (ℓ - 1) j : ℝ)) n).eval 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [card_commutingPermTuples_div_factorial_recurrence hℓ (Nat.succ_pos m),
        darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, eq_ratCast]
      push_cast
      rw [mul_one, one_div]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 := (Finset.mem_Icc.mp hd).1
      rw [eval_mul, eval_C, ih (m + 1 - d) (by omega)]

/-- Concrete index-shift witness at `ℓ = 1, n = 2` comparing `#C_{1,2} / 2! = 1` against
`P_2^{λ_1}(1) = 2`. -/
theorem card_commutingPermTuples_one_two_div_factorial_ne_darcaisPoly_one :
    (#(commutingPermTuples 1 2) : ℝ) / ((2 : ℕ)! : ℝ) = 1 ∧
      (darcaisPoly (fun j ↦ (iteratedDivisorSum 1 j : ℝ)) 2).eval 1 = 2 ∧
      (#(commutingPermTuples 1 2) : ℝ) / ((2 : ℕ)! : ℝ) ≠
        (darcaisPoly (fun j ↦ (iteratedDivisorSum 1 j : ℝ)) 2).eval 1 := by
  have hc : (#(commutingPermTuples 1 2) : ℝ) / ((2 : ℕ)! : ℝ) = 1 := by
    rw [card_commutingPermTuples_one_two]
    norm_num [Nat.factorial]
  have hp : (darcaisPoly (fun j ↦ (iteratedDivisorSum 1 j : ℝ)) 2).eval 1 = 2 := by
    rw [darcaisPoly_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eq_ratCast, mul_one, one_pow,
      iteratedDivisorSum_one_right, iteratedDivisorSum_two_right]
    norm_num
  refine ⟨hc, hp, ?_⟩
  rw [hc, hp]
  norm_num

/-- For `1 ≤ ℓ` and `2 ^ (ℓ + 1) - 1 ≤ x`, the sequence `n ↦ P_n^{λ_ℓ}(x)` is
submultiplicative. -/
theorem darcaisPoly_iteratedDivisorSum_submultiplicative {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hx : (2 : ℝ) ^ (ℓ + 1) - 1 ≤ x) :
    IsSubmultiplicativeSeq
      (fun n ↦ (darcaisPoly (fun k ↦ (iteratedDivisorSum ℓ k : ℝ)) n).eval x) := by
  have hg1 : (iteratedDivisorSum ℓ 1 : ℝ) = 1 := by simp
  have hg2 : (iteratedDivisorSum ℓ 2 : ℝ) = (2 : ℝ) ^ (ℓ + 1) - 1 := by
    have hpow : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ _ (by decide)
    rw [iteratedDivisorSum_two_right ℓ, Nat.cast_sub hpow]
    push_cast
    rfl
  have hg_bounds : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ℓ ≤ (iteratedDivisorSum ℓ n : ℝ) ∧
        (iteratedDivisorSum ℓ n : ℝ) ≤ (n : ℝ) ^ (ℓ + 1) := fun n hn ↦
    ⟨by exact_mod_cast pow_le_iteratedDivisorSum ℓ hn,
      by exact_mod_cast iteratedDivisorSum_le_pow_succ ℓ hn⟩
  have hx' : (iteratedDivisorSum ℓ 2 : ℝ) ≤ x := hg2 ▸ hx
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < iteratedDivisorSum ℓ k := fun _ hk ↦
    iteratedDivisorSum_pos ℓ hk
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · refine darcaisPoly_submultiplicative_of_pow_bounds
        (g := fun k ↦ (iteratedDivisorSum 1 k : ℝ)) (ℓ := 1) le_rfl hg1 hg_bounds ?_ hx'
    rw [hg2, mainSubmultiplicativeCutoff_one,
      show (2 : ℝ) ^ (1 + 1) - 1 = ((3 : ℕ) : ℝ) by norm_num]
    exact satisfiesMaxQuotientBound_of_decide (iteratedDivisorSum 1) (lamLoop 1)
      3 8 (fun _ hn ↦ lamLoop_self 1 _ hn) hpos (by decide)
  · rcases eq_or_lt_of_le (by omega : 2 ≤ ℓ) with rfl | hℓ3
    · refine darcaisPoly_submultiplicative_of_pow_bounds
          (g := fun k ↦ (iteratedDivisorSum 2 k : ℝ)) (ℓ := 2) (by decide) hg1 hg_bounds ?_ hx'
      rw [hg2, mainSubmultiplicativeCutoff_two,
        show (2 : ℝ) ^ (2 + 1) - 1 = ((7 : ℕ) : ℝ) by norm_num]
      exact satisfiesMaxQuotientBound_of_decide (iteratedDivisorSum 2) (lamLoop 2)
        7 3 (fun _ hn ↦ lamLoop_self 2 _ hn) hpos (by decide)
    · rcases eq_or_lt_of_le (by omega : 3 ≤ ℓ) with rfl | hℓ4
      · refine darcaisPoly_submultiplicative_of_pow_bounds
            (g := fun k ↦ (iteratedDivisorSum 3 k : ℝ)) (ℓ := 3)
            (by decide) hg1 hg_bounds ?_ hx'
        rw [hg2, mainSubmultiplicativeCutoff_three,
          show (2 : ℝ) ^ (3 + 1) - 1 = ((15 : ℕ) : ℝ) by norm_num]
        exact satisfiesMaxQuotientBound_of_decide (iteratedDivisorSum 3) (lamLoop 3)
          15 2 (fun _ hn ↦ lamLoop_self 3 _ hn) hpos (by decide)
      · exact darcaisPoly_submultiplicative_of_pow_bounds_ge_four
          (g := fun k ↦ (iteratedDivisorSum ℓ k : ℝ)) hℓ4 hg1 hg_bounds hx'

end IteratedDivisorApplications

/-! ### Subsection 4.2: Submultiplicativity for Power Sequences $\psi_\ell(n) = n^\ell$ -/

section PsiSeqApplication

/-- For every `ℓ : ℕ` and `2 ^ ℓ ≤ x`, the sequence `n ↦ P_n^{ψ_ℓ}(x)` is submultiplicative. -/
theorem darcaisPoly_psiSeq_submultiplicative (ℓ : ℕ) {x : ℝ} (hx : (2 : ℝ) ^ ℓ ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval x) := by
  cases ℓ with
  | zero =>
    rw [pow_zero] at hx
    exact isSubmultiplicativeSeq_eval_darcaisPoly_psiSeq_zero hx
  | succ m =>
    have hℓ : 1 ≤ m + 1 := Nat.succ_pos m
    have hg1 : (psiSeq (m + 1) 1 : ℝ) = 1 := by simp
    have hg2 : (psiSeq (m + 1) 2 : ℝ) = (2 : ℝ) ^ (m + 1) := by simp
    have hg_bounds : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (m + 1) ≤ (psiSeq (m + 1) n : ℝ) ∧
          (psiSeq (m + 1) n : ℝ) ≤ (n : ℝ) ^ (m + 2) := fun n hn ↦ by
      rw [psiSeq_apply]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine ⟨le_rfl, ?_⟩
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hn1
    have hx' : (psiSeq (m + 1) 2 : ℝ) ≤ x := hg2 ▸ hx
    rcases eq_or_lt_of_le hℓ with hm1 | hℓ2
    · obtain rfl : m = 0 := by omega
      refine darcaisPoly_submultiplicative_of_pow_bounds
          (g := (psiSeq 1 : ℕ → ℝ)) (ℓ := 1) le_rfl hg1 hg_bounds ?_ hx'
      rw [hg2, pow_one, mainSubmultiplicativeCutoff_one]
      intro n hn1 hn8
      refine satisfiesMaxQuotientBound_congr (g₁ := fun k ↦ ((k ^ 1 : ℕ) : ℝ))
        (fun k _ ↦ by simp [psiSeq_apply]) ?_
      exact satisfiesMaxQuotientBound_of_decide (fun k ↦ k ^ 1) (fun k ↦ k ^ 1)
        2 8 (fun _ _ ↦ rfl) (fun k hk ↦ pow_pos hk 1) (by decide) n hn1 hn8
    · rcases eq_or_lt_of_le (by omega : 2 ≤ m + 1) with hm2 | hℓ3
      · obtain rfl : m = 1 := by omega
        refine darcaisPoly_submultiplicative_of_pow_bounds
            (g := (psiSeq 2 : ℕ → ℝ)) (ℓ := 2) (by decide) hg1 hg_bounds ?_ hx'
        rw [hg2, mainSubmultiplicativeCutoff_two, show (2 : ℝ) ^ 2 = ((4 : ℕ) : ℝ) by norm_num]
        intro n hn1 hn3
        refine satisfiesMaxQuotientBound_congr (g₁ := fun k ↦ ((k ^ 2 : ℕ) : ℝ))
          (fun k _ ↦ by simp [psiSeq_apply]) ?_
        exact satisfiesMaxQuotientBound_of_decide (fun k ↦ k ^ 2) (fun k ↦ k ^ 2)
          4 3 (fun _ _ ↦ rfl) (fun k hk ↦ pow_pos hk 2) (by decide) n hn1 hn3
      · rcases eq_or_lt_of_le (by omega : 3 ≤ m + 1) with hm3 | hℓ4
        · obtain rfl : m = 2 := by omega
          refine darcaisPoly_submultiplicative_of_pow_bounds
              (g := (psiSeq 3 : ℕ → ℝ)) (ℓ := 3) (by decide) hg1 hg_bounds ?_ hx'
          rw [hg2, mainSubmultiplicativeCutoff_three,
            show (2 : ℝ) ^ 3 = ((8 : ℕ) : ℝ) by norm_num]
          intro n hn1 hn2
          refine satisfiesMaxQuotientBound_congr (g₁ := fun k ↦ ((k ^ 3 : ℕ) : ℝ))
            (fun k _ ↦ by simp [psiSeq_apply]) ?_
          exact satisfiesMaxQuotientBound_of_decide (fun k ↦ k ^ 3) (fun k ↦ k ^ 3)
            8 2 (fun _ _ ↦ rfl) (fun k hk ↦ pow_pos hk 3) (by decide) n hn1 hn2
        · exact darcaisPoly_submultiplicative_of_pow_bounds_ge_four
            (g := (psiSeq (m + 1) : ℕ → ℝ)) hℓ4 hg1 hg_bounds hx'

end PsiSeqApplication

/-! ### Subsection 4.3: Overpartition Divisor Weight and Li's Theorem -/

section OverpartitionApplication

/-- The overpartition divisor weight `\bar{\sigma}(n)`, equal to
`2 * σ₁(n) - 2 * σ₁(n / 2)` when `2 ∣ n` and `2 * σ₁(n)` when `¬ 2 ∣ n` (and `0` at `n = 0`). -/
def overpartitionDivisorWeight (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    2 * ArithmeticFunction.sigma 1 n -
      if 2 ∣ n then 2 * ArithmeticFunction.sigma 1 (n / 2) else 0

/-- Definitional expansion of `overpartitionDivisorWeight`. -/
theorem overpartitionDivisorWeight_def (n : ℕ) :
    overpartitionDivisorWeight n =
      if n = 0 then 0
      else 2 * ArithmeticFunction.sigma 1 n -
        if 2 ∣ n then 2 * ArithmeticFunction.sigma 1 (n / 2) else 0 :=
  rfl

/-- At `n = 0`, `overpartitionDivisorWeight 0 = 0`. -/
@[simp, grind =]
theorem overpartitionDivisorWeight_zero : overpartitionDivisorWeight 0 = 0 :=
  rfl

/-- At `n = 1`, `overpartitionDivisorWeight 1 = 2`. -/
@[simp]
theorem overpartitionDivisorWeight_one : overpartitionDivisorWeight 1 = 2 := by
  decide

/-- The normalized overpartition divisor weight `\hat{\sigma}(n) = \bar{\sigma}(n) / 2`. -/
def halfOverpartitionDivisorWeight (n : ℕ) : ℕ :=
  overpartitionDivisorWeight n / 2

/-- Definitional expansion of `halfOverpartitionDivisorWeight`. -/
theorem halfOverpartitionDivisorWeight_def (n : ℕ) :
    halfOverpartitionDivisorWeight n = overpartitionDivisorWeight n / 2 :=
  rfl

/-- At `n = 0`, `halfOverpartitionDivisorWeight 0 = 0`. -/
@[simp, grind =]
theorem halfOverpartitionDivisorWeight_zero : halfOverpartitionDivisorWeight 0 = 0 :=
  rfl

/-- At `n = 1`, `halfOverpartitionDivisorWeight 1 = 1`. -/
@[simp, grind =]
theorem halfOverpartitionDivisorWeight_one : halfOverpartitionDivisorWeight 1 = 1 := by
  decide

/-- At `n = 2`, `halfOverpartitionDivisorWeight 2 = 2`. -/
@[simp, grind =]
theorem halfOverpartitionDivisorWeight_two : halfOverpartitionDivisorWeight 2 = 2 := by
  decide

/-- Multiplicative evaluation of `\bar{\sigma}` at `2 ^ m * l` for odd `l` (`¬ 2 ∣ l`):
`overpartitionDivisorWeight (2 ^ m * l) = 2 ^ (m + 1) * σ₁(l)`. -/
theorem overpartitionDivisorWeight_two_pow_mul (m : ℕ) {l : ℕ} (hl : ¬ 2 ∣ l) :
    overpartitionDivisorWeight (2 ^ m * l) = 2 ^ (m + 1) * ArithmeticFunction.sigma 1 l := by
  have hl0 : l ≠ 0 := fun h ↦ hl (h ▸ dvd_zero 2)
  have hne0 : 2 ^ m * l ≠ 0 := mul_ne_zero (pow_ne_zero m two_ne_zero) hl0
  have hcop : ∀ k : ℕ, Nat.Coprime (2 ^ k) l := fun k ↦
    Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr hl)
  cases m with
  | zero =>
    rw [pow_zero, one_mul, pow_one, overpartitionDivisorWeight_def, ite_eq_right hl0,
      ite_eq_right hl, Nat.sub_zero]
  | succ r =>
    have hdvd : 2 ∣ 2 ^ (r + 1) * l := ⟨2 ^ r * l, by rw [pow_succ']; ring⟩
    have hdiv : (2 ^ (r + 1) * l) / 2 = 2 ^ r * l := by
      rw [show 2 ^ (r + 1) * l = 2 * (2 ^ r * l) by rw [pow_succ']; ring,
        Nat.mul_div_right _ (by decide)]
    have hsig_step : ArithmeticFunction.sigma 1 (2 ^ (r + 1)) =
        ArithmeticFunction.sigma 1 (2 ^ r) + 2 ^ (r + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
        ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Finset.sum_range_succ]
    rw [overpartitionDivisorWeight_def, ite_eq_right hne0, ite_eq_left hdvd, hdiv,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop (r + 1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop r), hsig_step]
    have hmul_eq :
        2 * ((ArithmeticFunction.sigma 1 (2 ^ r) + 2 ^ (r + 1)) * ArithmeticFunction.sigma 1 l) =
          2 * (ArithmeticFunction.sigma 1 (2 ^ r) * ArithmeticFunction.sigma 1 l) +
            2 ^ (r + 1 + 1) * ArithmeticFunction.sigma 1 l := by
      rw [pow_succ']
      ring
    rw [hmul_eq, Nat.add_sub_cancel_left]

/-- Multiplicative evaluation of `\hat{\sigma}` at `2 ^ m * l` for odd `l` (`¬ 2 ∣ l`):
`halfOverpartitionDivisorWeight (2 ^ m * l) = 2 ^ m * σ₁(l)`. -/
theorem halfOverpartitionDivisorWeight_two_pow_mul (m : ℕ) {l : ℕ} (hl : ¬ 2 ∣ l) :
    halfOverpartitionDivisorWeight (2 ^ m * l) = 2 ^ m * ArithmeticFunction.sigma 1 l := by
  rw [halfOverpartitionDivisorWeight_def, overpartitionDivisorWeight_two_pow_mul m hl,
    pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]

/-- Exact doubling relation
`overpartitionDivisorWeight n = 2 * halfOverpartitionDivisorWeight n`. -/
theorem overpartitionDivisorWeight_eq_two_mul_half (n : ℕ) :
    overpartitionDivisorWeight n = 2 * halfOverpartitionDivisorWeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsplit : 2 ^ (n.factorization 2) * ordCompl[2] n = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 2
    have hl : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn
    rw [← hsplit, overpartitionDivisorWeight_two_pow_mul _ hl,
      halfOverpartitionDivisorWeight_two_pow_mul _ hl, pow_succ', mul_assoc]

/-- Scaling identity between the overpartition and half-overpartition D'Arcais polynomials:
`P_n^{\bar{\sigma}}(x) = P_n^{\hat{\sigma}}(2 * x)`. -/
theorem eval_darcaisPoly_overpartitionDivisorWeight (n : ℕ) (x : ℝ) :
    (darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n).eval x =
      (darcaisPoly (fun k ↦ (halfOverpartitionDivisorWeight k : ℝ)) n).eval (2 * x) := by
  have hcongr : darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n =
      darcaisPoly (fun k ↦ 2 * (halfOverpartitionDivisorWeight k : ℝ)) n :=
    darcaisPoly_congr fun k _ ↦ by
      rw [overpartitionDivisorWeight_eq_two_mul_half k, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcongr, eval_darcaisPoly_smul]

/-- Lower bound `n ≤ \hat{\sigma}(n)` for every `n : ℕ`. -/
theorem le_halfOverpartitionDivisorWeight (n : ℕ) :
    n ≤ halfOverpartitionDivisorWeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsplit : 2 ^ (n.factorization 2) * ordCompl[2] n = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 2
    have hl : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn
    have hl1 : 1 ≤ ordCompl[2] n := Nat.pos_of_ne_zero fun h ↦ hl (h ▸ dvd_zero 2)
    rw [← hsplit, halfOverpartitionDivisorWeight_two_pow_mul _ hl]
    exact Nat.mul_le_mul_left _ (by simpa using pow_le_sigma le_rfl hl1)

/-- Quadratic upper bound `\hat{\sigma}(n) ≤ n ^ 2` for every `n : ℕ`. -/
theorem halfOverpartitionDivisorWeight_le_sq (n : ℕ) :
    halfOverpartitionDivisorWeight n ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsplit : 2 ^ (n.factorization 2) * ordCompl[2] n = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 2
    have hl : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn
    have hl1 : 1 ≤ ordCompl[2] n := Nat.pos_of_ne_zero fun h ↦ hl (h ▸ dvd_zero 2)
    rw [← hsplit, halfOverpartitionDivisorWeight_two_pow_mul _ hl]
    calc 2 ^ (n.factorization 2) * ArithmeticFunction.sigma 1 (ordCompl[2] n)
        ≤ 2 ^ (n.factorization 2) * (ordCompl[2] n) ^ 2 :=
            Nat.mul_le_mul_left _ (sigma_one_le_sq hl1)
      _ ≤ (2 ^ (n.factorization 2)) ^ 2 * (ordCompl[2] n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = (2 ^ (n.factorization 2) * ordCompl[2] n) ^ 2 := by ring

private lemma logOf_expand {A : Type*} [CommRing A] [Algebra ℚ A] {p : ℕ} (hp : p ≠ 0)
    {f : A⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.logOf (PowerSeries.expand p hp f) =
      PowerSeries.expand p hp (PowerSeries.logOf f) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.logOf f) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_logOf hf)
  have hexp : PowerSeries.expand p hp f =
      (PowerSeries.exp A).subst (PowerSeries.expand p hp (PowerSeries.logOf f)) := by
    conv_lhs => rw [← PowerSeries.subst_exp_logOf hf]
    rw [PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply hsub
      (PowerSeries.HasSubst.X_pow hp), ← PowerSeries.expand_apply]
  rw [hexp, PowerSeries.logOf_subst_exp (by simp [PowerSeries.constantCoeff_logOf hf])]

private lemma sigma_one_half_le {n : ℕ} (hn : 2 ∣ n) :
    ArithmeticFunction.sigma 1 (n / 2) ≤ ArithmeticFunction.sigma 1 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_le_sum_of_subset
      (Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hn))

/-- Bridge to overpartition counts: `P_n^{\bar{\sigma}}(1) = \overline{p}(n)` for all `n : ℕ`. -/
theorem eval_one_darcaisPoly_overpartitionDivisorWeight (n : ℕ) :
    (darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n).eval 1 =
      (Nat.Partition.overpartitionCount n : ℝ) := by
  have hseries_rel :
      Nat.Partition.overpartitionSeries ℝ *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ) =
        Nat.Partition.partitionSeries ℝ ^ 2 := by
    have hexp : PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℝ) *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ) = 1 := by
      rw [← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one]
    calc Nat.Partition.overpartitionSeries ℝ *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ)
        = (Nat.Partition.overpartitionSeries ℝ *
            PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ)) *
            (PowerSeries.pentagonalSeries ℝ * Nat.Partition.partitionSeries ℝ) ^ 2 := by
            rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_pow, mul_one]
      _ = (Nat.Partition.overpartitionSeries ℝ * PowerSeries.pentagonalSeries ℝ ^ 2) *
            PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ) *
            Nat.Partition.partitionSeries ℝ ^ 2 := by ring
      _ = (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℝ) *
            PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ)) *
            Nat.Partition.partitionSeries ℝ ^ 2 := by
            rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq]
      _ = Nat.Partition.partitionSeries ℝ ^ 2 := by rw [hexp, one_mul]
  have hlog_eq := congrArg PowerSeries.logOf hseries_rel
  have hc_over : PowerSeries.constantCoeff (Nat.Partition.overpartitionSeries ℝ) = 1 :=
    Nat.Partition.constantCoeff_overpartitionSeries ℝ
  have hc_part : PowerSeries.constantCoeff (Nat.Partition.partitionSeries ℝ) = 1 :=
    Nat.Partition.constantCoeff_partitionSeries ℝ
  have hc_exp : PowerSeries.constantCoeff
      (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℝ)) = 1 := by
    simp [hc_part]
  rw [PowerSeries.logOf_mul hc_over hc_exp, sq, PowerSeries.logOf_mul hc_part hc_part,
    logOf_expand (NeZero.ne 2) hc_part] at hlog_eq
  have hlog_part : PowerSeries.logOf (Nat.Partition.partitionSeries ℝ) =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 m : ℝ) := by
    rw [← PowerSeries.weightedPartitionSeries_const_one ℝ,
      PowerSeries.logOf_weightedPartitionSeries]
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, weightedDivisorSum_def,
      ArithmeticFunction.sigma_one_apply]
    simp
  have hlog_over : PowerSeries.logOf (Nat.Partition.overpartitionSeries ℝ) =
      PowerSeries.mk fun m ↦ if m = 0 then (0 : ℝ) else
        (m : ℚ)⁻¹ • (1 * (overpartitionDivisorWeight m : ℝ)) := by
    have hsub := eq_sub_of_add_eq hlog_eq
    rw [hsub, hlog_part]
    ext m
    rw [map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [PowerSeries.constantCoeff_expand]
    · simp only [ite_eq_right hm, one_mul, Algebra.smul_def, eq_ratCast, Rat.cast_inv,
        Rat.cast_natCast]
      rw [overpartitionDivisorWeight_def, ite_eq_right hm]
      by_cases h2 : 2 ∣ m
      · obtain ⟨r, hr⟩ := h2
        have hm2 : m = 2 * r := hr
        have hm_div : m / 2 = r := by rw [hm2, Nat.mul_div_right _ (by decide)]
        have hr0 : r ≠ 0 := fun h ↦ hm (by rw [hm2, h, mul_zero])
        have hcoeff_exp : PowerSeries.coeff m
            (PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.mk fun j ↦ (j : ℝ)⁻¹ * (ArithmeticFunction.sigma 1 j : ℝ))) =
            (r : ℝ)⁻¹ * (ArithmeticFunction.sigma 1 r : ℝ) := by
          rw [hm2, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
        have hle : 2 * ArithmeticFunction.sigma 1 (m / 2) ≤ 2 * ArithmeticFunction.sigma 1 m :=
          Nat.mul_le_mul_left 2 (sigma_one_half_le ⟨r, hr⟩)
        rw [hcoeff_exp, ite_eq_left ⟨r, hr⟩, Nat.cast_sub hle, hm_div]
        push_cast
        have hr_real : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        have hm_real : (m : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hm2
        rw [hm_real]
        field_simp [hr_real]
        ring
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, sub_zero, ite_eq_right h2,
          Nat.sub_zero]
        push_cast
        ring
  have hlog_darcais :=
    logOf_mk_eval_darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) (1 : ℝ)
  have hseries_eq :
      PowerSeries.mk (fun n ↦ (darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n).eval 1) =
        Nat.Partition.overpartitionSeries ℝ :=
    (PowerSeries.logOf_inj (constantCoeff_mk_eval_darcaisPoly _ _) hc_over).mp
      (hlog_darcais.trans hlog_over.symm)
  simpa using congrArg (PowerSeries.coeff n) hseries_eq

private lemma halfOverLoop_eq (n : ℕ) (hn : 1 ≤ n) :
    (2 * dvdSumLoop (fun k ↦ k ^ 1) n n -
      if n % 2 = 0 then 2 * dvdSumLoop (fun k ↦ k ^ 1) (n / 2) (n / 2) else 0) / 2 =
      halfOverpartitionDivisorWeight n := by
  have hn0 : n ≠ 0 := by omega
  have hdvd : n % 2 = 0 ↔ 2 ∣ n := Nat.dvd_iff_mod_eq_zero.symm
  rw [halfOverpartitionDivisorWeight_def, overpartitionDivisorWeight_def, ite_eq_right hn0,
    sigmaLoop_self 1 hn]
  by_cases h2 : 2 ∣ n
  · have hdiv_pos : 1 ≤ n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2) (by decide)
    rw [ite_eq_left (hdvd.mpr h2), ite_eq_left h2, sigmaLoop_self 1 hdiv_pos]
  · rw [ite_eq_right (fun h ↦ h2 (hdvd.mp h)), ite_eq_right h2]

/-- Li's submultiplicativity theorem for overpartition D'Arcais polynomials: for all `1 ≤ x`,
the sequence `n ↦ P_n^{\bar{\sigma}}(x)` is submultiplicative. -/
theorem darcaisPoly_overpartition_submultiplicative {x : ℝ} (hx : 1 ≤ x) :
    IsSubmultiplicativeSeq
      (fun n ↦ (darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n).eval x) := by
  have hsub_hat : IsSubmultiplicativeSeq
      (fun n ↦ (darcaisPoly (fun k ↦ (halfOverpartitionDivisorWeight k : ℝ)) n).eval (2 * x)) := by
    have hg1 : (halfOverpartitionDivisorWeight 1 : ℝ) = 1 := by simp
    have hg2 : (halfOverpartitionDivisorWeight 2 : ℝ) = 2 := by simp
    have hg_bounds : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ 1 ≤ (halfOverpartitionDivisorWeight n : ℝ) ∧
          (halfOverpartitionDivisorWeight n : ℝ) ≤ (n : ℝ) ^ (1 + 1) := fun n _ ↦
      ⟨by simpa using (by exact_mod_cast le_halfOverpartitionDivisorWeight n :
          (n : ℝ) ≤ (halfOverpartitionDivisorWeight n : ℝ)),
        by exact_mod_cast halfOverpartitionDivisorWeight_le_sq n⟩
    have hx' : (halfOverpartitionDivisorWeight 2 : ℝ) ≤ 2 * x := by rw [hg2]; linarith
    refine darcaisPoly_submultiplicative_of_pow_bounds
        (g := fun k ↦ (halfOverpartitionDivisorWeight k : ℝ)) (ℓ := 1)
        le_rfl hg1 hg_bounds ?_ hx'
    rw [hg2, mainSubmultiplicativeCutoff_one]
    exact satisfiesMaxQuotientBound_of_decide halfOverpartitionDivisorWeight
      (fun n ↦ (2 * dvdSumLoop (fun k ↦ k ^ 1) n n -
        if n % 2 = 0 then 2 * dvdSumLoop (fun k ↦ k ^ 1) (n / 2) (n / 2) else 0) / 2)
      2 8 halfOverLoop_eq
      (fun k hk ↦ lt_of_lt_of_le hk (le_halfOverpartitionDivisorWeight k)) (by decide)
  intro a b ha hb
  dsimp only
  rw [eval_darcaisPoly_overpartitionDivisorWeight, eval_darcaisPoly_overpartitionDivisorWeight,
    eval_darcaisPoly_overpartitionDivisorWeight]
  exact hsub_hat a b ha hb

/-- Submultiplicativity of the overpartition counting function `n ↦ \overline{p}(n)`. -/
theorem overpartitionCount_submultiplicative :
    IsSubmultiplicativeSeq (fun n ↦ (Nat.Partition.overpartitionCount n : ℝ)) :=
  (darcaisPoly_overpartition_submultiplicative le_rfl).congr fun n _ ↦
    eval_one_darcaisPoly_overpartitionDivisorWeight n

end OverpartitionApplication

end Papers.«arxiv_2607_11568»

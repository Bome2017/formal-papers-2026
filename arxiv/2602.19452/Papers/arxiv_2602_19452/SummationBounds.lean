module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Recurrences and Forward Error Bounds for Compensated Summation

This module formalizes the perturbation-step accumulators, two-step error propagation recurrences,
exact closed-form product characterizations, Higham $\theta_{n-k}$ representations, and sharp and
concise forward error bounds for uncompensated and 6op-compensated recursive summation from
Longfei Gao and Frimpong Baidoo, *"Dekker's floating point number system and compensated summation
algorithms"* (`arXiv:2602.19452v1`), under standard Lean axioms.

Across single, double, and triple 6op-compensated summation, the combined state $S_i = s_i + e_i$
obeys a unified linear perturbation recurrence $S_i = (1 + \sigma_i) S_{i-1} + (1 + \tau_i) x_i$
with $S_0 = 0$, while the final error-free transformation satisfies $s_n = (1 + \rho_n)(s_n + e_n)$
and $e_n = -\rho_n(s_n + e_n)$.

## Main declarations

- Uncompensated summation: `recSumPerturbed`, `recSumPerturbed_eq_flSum_of_zero_first`,
  `recSumPerturbed_eq_sum_prod`, `exists_theta_recSumPerturbed`,
  `abs_recSumPerturbed_sub_sum_le_gammaConst`, `abs_recSumPerturbed_sub_sum_le`.
- Unified linear perturbation recurrence: `predOfLt`, `val_predOfLt_add_one`, `linPerturbedSum`,
  `linPerturbedSum_eq_sum_prod`, `exists_theta_linPerturbedSum`,
  `abs_linPerturbedSum_sub_sum_le_sharp`, `abs_linPerturbedSum_sub_sum_le`.
- Single 6op compensation: `compSum6opPerturbed`, `compSum6opPerturbed_add_one`,
  `compSum6opPerturbed_add_succ_succ`, `compSum6opPerturbed_add_eq_sum_prod`,
  `exists_theta_compSum6opPerturbed`, `abs_compSum6opPerturbed_add_sub_sum_le_sharp`,
  `abs_compSum6opPerturbed_add_sub_sum_le`, `abs_compSum6opPerturbed_fst_sub_sum_le`.
- Double 6op compensation: `double6opSigma`, `double6opTau`, `compSumDouble6opPerturbed`,
  `compSumDouble6opPerturbed_add_one`, `compSumDouble6opPerturbed_add_succ_succ`,
  `compSumDouble6opPerturbed_add_eq_sum_prod`, `exists_theta_compSumDouble6opPerturbed`,
  `abs_compSumDouble6opPerturbed_add_sub_sum_le_sharp`,
  `abs_compSumDouble6opPerturbed_add_sub_sum_le`, `isBigO_double6opConciseCoeff_sub_leading`,
  `abs_compSumDouble6opPerturbed_fst_sub_sum_le`.
- Triple 6op compensation: `triple6opSigma`, `triple6opTau`, `compSumTriple6opPerturbed`,
  `compSumTriple6opPerturbed_add_one`, `compSumTriple6opPerturbed_add_succ_succ`,
  `compSumTriple6opPerturbed_add_eq_sum_prod`, `exists_theta_compSumTriple6opPerturbed`,
  `abs_compSumTriple6opPerturbed_add_sub_sum_le_sharp`,
  `abs_compSumTriple6opPerturbed_add_sub_sum_le`, `isBigO_triple6opConciseCoeff_sub_leading`,
  `abs_compSumTriple6opPerturbed_fst_sub_sum_le`, `exists_strict_hierarchy_compensated_bounds`.

## Source correspondence

- `arXiv:2602.19452v1`, Section 4.1:
  `\label{alg:recursive_summation}`, `\label{forwardErrorBoundRecursiveSummation}`:
  `recSumPerturbed`, `recSumPerturbed_eq_flSum_of_zero_first`, `recSumPerturbed_eq_sum_prod`,
  `exists_theta_recSumPerturbed`, `abs_recSumPerturbed_sub_sum_le_gammaConst`,
  `abs_recSumPerturbed_sub_sum_le`.
- `arXiv:2602.19452v1`, Section 4.3:
  `\label{alg:recursive_summation_6op}`,
  `\label{eqn:recursive_summation_6op_sn_error_bound}`: `compSum6opPerturbed`,
  `compSum6opPerturbed_add_succ`, `compSum6opPerturbed_fst_succ`, `compSum6opPerturbed_snd_succ`,
  `compSum6opPerturbed_add_one`, `compSum6opPerturbed_add_succ_succ`,
  `compSum6opPerturbed_add_eq_sum_prod`, `exists_theta_compSum6opPerturbed`,
  `abs_compSum6opPerturbed_add_sub_sum_le_sharp`, `abs_compSum6opPerturbed_add_sub_sum_le`,
  `compSum6opPerturbed_fst_sub_sum_succ`, `abs_compSum6opPerturbed_fst_sub_sum_le`.
- `arXiv:2602.19452v1`, Section 4.4:
  `\label{alg:recursive_summation_double_6op}`,
  `\label{eqn:recursive_summation_double_6op_sn_error_bound}`: `double6opSigma`, `double6opTau`,
  `compSumDouble6opPerturbed`, `compSumDouble6opPerturbed_add_one`,
  `compSumDouble6opPerturbed_add_succ_succ`, `compSumDouble6opPerturbed_add_eq_sum_prod`,
  `exists_theta_compSumDouble6opPerturbed`, `abs_compSumDouble6opPerturbed_add_sub_sum_le_sharp`,
  `abs_compSumDouble6opPerturbed_add_sub_sum_le`, `isBigO_double6opConciseCoeff_sub_leading`,
  `compSumDouble6opPerturbed_fst_sub_sum_succ`, `abs_compSumDouble6opPerturbed_fst_sub_sum_le`.
- `arXiv:2602.19452v1`, Section 4.5:
  `\label{alg:recursive_summation_triple_6op}`,
  `\label{eqn:recursive_summation_triple_6op_sn+en_error_bound_leading_order}`: `triple6opSigma`,
  `triple6opTau`, `compSumTriple6opPerturbed`, `compSumTriple6opPerturbed_add_one`,
  `compSumTriple6opPerturbed_add_succ_succ`, `compSumTriple6opPerturbed_add_eq_sum_prod`,
  `exists_theta_compSumTriple6opPerturbed`, `abs_compSumTriple6opPerturbed_add_sub_sum_le_sharp`,
  `abs_compSumTriple6opPerturbed_add_sub_sum_le`, `isBigO_triple6opConciseCoeff_sub_leading`,
  `compSumTriple6opPerturbed_fst_sub_sum_succ`, `abs_compSumTriple6opPerturbed_fst_sub_sum_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19452

open Filter Topology

/-! ### Uncompensated recursive summation -/

/-- Perturbed accumulator for uncompensated recursive summation starting from `s = 0`, updating
`s ← (s + x_i) * (1 + δ_i)` at each step. -/
def recSumPerturbed : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | n + 1, x, δ =>
    (recSumPerturbed (Fin.init x) (Fin.init δ) + x (Fin.last n)) * (1 + δ (Fin.last n))

@[simp, grind =] theorem recSumPerturbed_zero (x δ : Fin 0 → ℝ) : recSumPerturbed x δ = 0 := by rfl

@[simp, grind =] theorem recSumPerturbed_succ {n : ℕ} (x δ : Fin (n + 1) → ℝ) :
    recSumPerturbed x δ =
      (recSumPerturbed (Fin.init x) (Fin.init δ) + x (Fin.last n)) * (1 + δ (Fin.last n)) := by
  rfl

/-- Single-element uncompensated recursive sum `s_1 = x_0 * (1 + δ_0)`. -/
theorem recSumPerturbed_one (x δ : Fin 1 → ℝ) :
    recSumPerturbed x δ = x 0 * (1 + δ 0) := by
  rw [recSumPerturbed_succ, recSumPerturbed_zero, zero_add]; rfl

/-- With zero rounding perturbations, `recSumPerturbed x 0` equals `∑ i, x i`. -/
@[simp, grind =] theorem recSumPerturbed_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    recSumPerturbed x 0 = ∑ i : Fin n, x i
  | 0, _ => by simp
  | n + 1, x => by
    rw [recSumPerturbed_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, recSumPerturbed_zero_pert (Fin.init x)]; simp [Fin.init]

/-- When the initial addition `0 + x_0` incurs zero rounding error (`δ 0 = 0`),
`recSumPerturbed` coincides with `FloatingPoint.flSum`. -/
theorem recSumPerturbed_eq_flSum_of_zero_first : ∀ {n : ℕ} (x δ : Fin (n + 1) → ℝ),
    δ 0 = 0 → recSumPerturbed x δ = FloatingPoint.flSum x δ
  | 0, x, δ, h0 => by rw [recSumPerturbed_one, FloatingPoint.flSum_one, h0]; ring
  | n + 1, x, δ, h0 => by
    rw [recSumPerturbed_succ, FloatingPoint.flSum_succ_succ,
      recSumPerturbed_eq_flSum_of_zero_first (Fin.init x) (Fin.init δ) h0]

private lemma prod_filter_le_castSucc {n : ℕ} (k : Fin n) (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ k.castSucc ≤ i), f i =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), f j.castSucc) * f (Fin.last n) := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Finset.prod_filter]
  simp only [Fin.castSucc_le_castSucc_iff, Fin.le_last, ↓reduceIte]

private lemma prod_filter_le_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ Fin.last n ≤ i), f i = f (Fin.last n) := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc]
  simp [fun j : Fin n ↦ not_le.mpr (Fin.castSucc_lt_last j)]

/-- Exact closed-form product formula for uncompensated recursive summation:
`s_n = ∑ k, (∏_{i ≥ k} (1 + δ_i)) * x_k`. -/
theorem recSumPerturbed_eq_sum_prod {n : ℕ} (x δ : Fin n → ℝ) :
    recSumPerturbed x δ =
      ∑ k : Fin n, (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), (1 + δ i)) * x k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [recSumPerturbed_succ, ih (Fin.init x) (Fin.init δ), Fin.sum_univ_castSucc,
      prod_filter_le_last (fun i ↦ 1 + δ i)]
    have hsum : (∑ k : Fin m,
        (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ k.castSucc ≤ i), (1 + δ i)) *
          x k.castSucc) =
        (∑ k : Fin m, (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j), (1 + Fin.init δ j)) *
          Fin.init x k) * (1 + δ (Fin.last m)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [prod_filter_le_castSucc k (fun i ↦ 1 + δ i)]; simp only [Fin.init]; ring
    rw [hsum]; ring

/-- Higham `θ` representation for uncompensated recursive summation: when `0 ≤ ε`,
`(n : ℝ) * ε < 1`, and `|δ i| ≤ ε`, each product factor equals `1 + θ_k` with
`|θ_k| ≤ gammaConst n ε`. -/
theorem exists_theta_recSumPerturbed {n : ℕ} (x δ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε < 1) (hδ : ∀ i : Fin n, |δ i| ≤ ε) :
    ∃ θ : Fin n → ℝ, (∀ k : Fin n, |θ k| ≤ FloatingPoint.gammaConst n ε) ∧
      recSumPerturbed x δ = ∑ k : Fin n, (1 + θ k) * x k := by
  refine ⟨fun k ↦ (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), (1 + δ i)) - 1,
    fun k ↦ ?_, ?_⟩
  · set s := Finset.univ.filter (fun i : Fin n ↦ k ≤ i)
    have hcard : s.card ≤ n := by simpa using s.card_le_univ
    have hsε : (s.card : ℝ) * ε < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε) hnε
    exact le_trans (FloatingPoint.abs_prod_one_add_sub_one_le_gammaConst s δ hε hsε
      (fun i _ ↦ hδ i)) (FloatingPoint.gammaConst_mono_left hcard hε hnε)
  · rw [recSumPerturbed_eq_sum_prod]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Forward error bound for uncompensated recursive summation in terms of
`FloatingPoint.gammaConst n ε`. -/
theorem abs_recSumPerturbed_sub_sum_le_gammaConst {n : ℕ} (x δ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε < 1) (hδ : ∀ i : Fin n, |δ i| ≤ ε) :
    |recSumPerturbed x δ - ∑ i : Fin n, x i| ≤
      FloatingPoint.gammaConst n ε * ∑ i : Fin n, |x i| := by
  rcases exists_theta_recSumPerturbed x δ hε hnε hδ with ⟨θ, hθ, heq⟩
  rw [heq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [show (1 + θ k) * x k - x k = θ k * x k by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ k) (abs_nonneg (x k))

/-- Forward error bound for uncompensated recursive summation:
`|s_n - ∑ i, x_i| ≤ (n * ε / (1 - n * ε)) * ∑ i, |x_i|` whenever `0 ≤ ε`, `(n : ℝ) * ε < 1`,
and `|δ i| ≤ ε`. -/
theorem abs_recSumPerturbed_sub_sum_le {n : ℕ} (x δ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε < 1) (hδ : ∀ i : Fin n, |δ i| ≤ ε) :
    |recSumPerturbed x δ - ∑ i : Fin n, x i| ≤
      ((n : ℝ) * ε / (1 - (n : ℝ) * ε)) * ∑ i : Fin n, |x i| := by
  rw [← FloatingPoint.gammaConst_def]
  exact abs_recSumPerturbed_sub_sum_le_gammaConst x δ hε hnε hδ

/-! ### Unified two-parameter linear perturbation recurrence -/

/-- Predecessor in `Fin n` of an index `i` strictly greater than `k`, satisfying
`(predOfLt h).val + 1 = i.val`. -/
def predOfLt {n : ℕ} {k i : Fin n} (h : k < i) : Fin n :=
  match i, h with
  | ⟨0, _⟩, h => absurd (Fin.lt_def.mp h) (Nat.not_lt_zero k.val)
  | ⟨m + 1, hm⟩, _ => ⟨m, Nat.lt_of_succ_lt hm⟩

/-- The predecessor `predOfLt h` satisfies `(predOfLt h).val + 1 = i.val`. -/
@[simp, grind =] theorem val_predOfLt_add_one {n : ℕ} {k i : Fin n} (h : k < i) :
    (predOfLt h).val + 1 = i.val := by
  rcases i with ⟨_ | m, hj⟩
  · exact absurd (Fin.lt_def.mp h) (Nat.not_lt_zero k.val)
  · rfl

/-- Linear two-parameter perturbed accumulator starting from `0` and updating at each step by
`S ← (1 + σ_i) * S + (1 + τ_i) * x_i`. At step `0`, `σ 0` multiplies `0`. -/
def linPerturbedSum : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 0
  | n + 1, x, σ, τ =>
    (1 + σ (Fin.last n)) * linPerturbedSum (Fin.init x) (Fin.init σ) (Fin.init τ) +
      (1 + τ (Fin.last n)) * x (Fin.last n)

@[simp, grind =] theorem linPerturbedSum_zero (x σ τ : Fin 0 → ℝ) :
    linPerturbedSum x σ τ = 0 := by rfl

@[simp, grind =] theorem linPerturbedSum_succ {n : ℕ} (x σ τ : Fin (n + 1) → ℝ) :
    linPerturbedSum x σ τ =
      (1 + σ (Fin.last n)) * linPerturbedSum (Fin.init x) (Fin.init σ) (Fin.init τ) +
        (1 + τ (Fin.last n)) * x (Fin.last n) := by rfl

/-- Single-element evaluation `linPerturbedSum x σ τ = (1 + τ 0) * x 0`, independent of `σ 0`. -/
theorem linPerturbedSum_one (x σ τ : Fin 1 → ℝ) :
    linPerturbedSum x σ τ = (1 + τ 0) * x 0 := by
  rw [linPerturbedSum_succ, linPerturbedSum_zero, mul_zero, zero_add]; rfl

/-- With zero step perturbations, `linPerturbedSum x 0 0` equals `∑ i, x i`. -/
@[simp, grind =] theorem linPerturbedSum_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    linPerturbedSum x 0 0 = ∑ i : Fin n, x i
  | 0, _ => by simp
  | n + 1, x => by
    rw [linPerturbedSum_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, linPerturbedSum_zero_pert (Fin.init x)]; simp [Fin.init]

private lemma prod_filter_lt_castSucc {n : ℕ} (k : Fin n) (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ k.castSucc < i), f i =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), f j.castSucc) * f (Fin.last n) := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Finset.prod_filter]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]

private lemma prod_filter_lt_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ Fin.last n < i), f i = 1 := by
  rw [Finset.prod_filter]; simp [fun i : Fin (n + 1) ↦ not_lt.mpr (Fin.le_last i)]

/-- Closed-form product characterization for the linear two-parameter perturbed accumulator:
`S_n = ∑ k, (∏_{i > k} (1 + σ_i)) * (1 + τ_k) * x_k`. -/
theorem linPerturbedSum_eq_sum_prod {n : ℕ} (x σ τ : Fin n → ℝ) :
    linPerturbedSum x σ τ =
      ∑ k : Fin n,
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i), (1 + σ i)) * (1 + τ k) * x k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [linPerturbedSum_succ, ih (Fin.init x) (Fin.init σ) (Fin.init τ), Fin.sum_univ_castSucc,
      prod_filter_lt_last (fun i ↦ 1 + σ i), one_mul]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_filter_lt_castSucc k (fun i ↦ 1 + σ i)]; simp only [Fin.init]; ring

private lemma card_filter_lt_eq_real : ∀ {n : ℕ} (k : Fin n),
    ((Finset.univ.filter (fun i : Fin n ↦ k < i)).card : ℝ) = (n : ℝ) - 1 - (k.val : ℝ)
  | 0, k => k.elim0
  | m + 1, k => by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    cases k using Fin.lastCases with
    | last =>
      have hnot : ∀ x : Fin m, ¬ (Fin.last m < x.castSucc) := fun x ↦
        not_lt.mpr (Fin.le_last x.castSucc)
      simp only [hnot, Fin.lt_irrefl, ↓reduceIte, Finset.sum_const_zero, add_zero,
        Nat.cast_zero, Nat.cast_add, Nat.cast_one, Fin.val_last]
      ring
    | cast k₀ =>
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte,
        ← Finset.card_filter, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
      linarith [card_filter_lt_eq_real k₀]

/-- Higham `θ` characterization for `linPerturbedSum` under `(n : ℝ) * σBound < 1`. -/
theorem exists_theta_linPerturbedSum {n : ℕ} (x σ τ : Fin n → ℝ) {σBound : ℝ}
    (hσ₀ : 0 ≤ σBound) (hnσ : (n : ℝ) * σBound < 1)
    (hσ : ∀ i : Fin n, 0 < i.val → |σ i| ≤ σBound) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin n, |θ k| ≤ ((n : ℝ) - 1 - (k.val : ℝ)) * σBound /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * σBound)) ∧
      linPerturbedSum x σ τ = ∑ k : Fin n, (1 + θ k) * (1 + τ k) * x k := by
  refine ⟨fun k ↦ (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i), (1 + σ i)) - 1,
    fun k ↦ ?_, ?_⟩
  · set s := Finset.univ.filter (fun i : Fin n ↦ k < i)
    have hcard : (s.card : ℝ) = (n : ℝ) - 1 - (k.val : ℝ) := card_filter_lt_eq_real k
    have hcard_le : (s.card : ℝ) ≤ (n : ℝ) := by
      linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ (k.val : ℝ))]
    have hsσ : (s.card : ℝ) * σBound < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard_le hσ₀) hnσ
    have hprod := FloatingPoint.abs_prod_one_add_sub_one_le_gammaConst s σ hσ₀ hsσ fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      exact hσ i (Nat.lt_of_le_of_lt (Nat.zero_le k.val) (Fin.lt_def.mp hi.2))
    rwa [FloatingPoint.gammaConst_def, hcard] at hprod
  · rw [linPerturbedSum_eq_sum_prod]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sharp index-dependent forward error bound for `linPerturbedSum`. -/
theorem abs_linPerturbedSum_sub_sum_le_sharp {n : ℕ} (x σ τ : Fin n → ℝ) {σBound τBound : ℝ}
    (hσ₀ : 0 ≤ σBound) (hnσ : (n : ℝ) * σBound < 1)
    (hσ : ∀ i : Fin n, 0 < i.val → |σ i| ≤ σBound) (hτ : ∀ k : Fin n, |τ k| ≤ τBound) :
    |linPerturbedSum x σ τ - ∑ k : Fin n, x k| ≤
      τBound * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * σBound /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * σBound)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * σBound * τBound /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * σBound)) * |x k|) := by
  rcases exists_theta_linPerturbedSum x σ τ hσ₀ hnσ hσ with ⟨θ, hθ, heq⟩
  rw [heq, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  set g : ℝ := ((n : ℝ) - 1 - (k.val : ℝ)) * σBound /
    (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * σBound)
  rw [show (1 + θ k) * (1 + τ k) * x k - x k = (τ k + θ k + θ k * τ k) * x k by ring, abs_mul]
  have htri : |τ k + θ k + θ k * τ k| ≤ |τ k| + |θ k| + |θ k| * |τ k| := by
    have h1 := abs_add_le (τ k + θ k) (θ k * τ k)
    have h2 := abs_add_le (τ k) (θ k)
    rw [abs_mul] at h1; linarith
  have hmul : |θ k| * |τ k| ≤ g * τBound :=
    mul_le_mul (hθ k) (hτ k) (abs_nonneg _) (le_trans (abs_nonneg _) (hθ k))
  have hcoeff : |τ k + θ k + θ k * τ k| ≤ τBound + g + g * τBound := by linarith [hτ k, hθ k]
  have hres := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (x k))
  have hrew : (τBound + g + g * τBound) * |x k| = τBound * |x k| + g * |x k| +
      (((n : ℝ) - 1 - (k.val : ℝ)) * σBound * τBound /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * σBound)) * |x k| := by simp only [g]; ring
  linarith

/-- Concise forward error bound for `linPerturbedSum` replacing each `n - 1 - k` by `n - 1`. -/
theorem abs_linPerturbedSum_sub_sum_le {n : ℕ} (x σ τ : Fin n → ℝ) {σBound τBound : ℝ}
    (hσ₀ : 0 ≤ σBound) (hτ₀ : 0 ≤ τBound) (hnσ : (n : ℝ) * σBound < 1)
    (hσ : ∀ i : Fin n, 0 < i.val → |σ i| ≤ σBound) (hτ : ∀ k : Fin n, |τ k| ≤ τBound) :
    |linPerturbedSum x σ τ - ∑ k : Fin n, x k| ≤
      τBound * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * σBound / (1 - ((n : ℝ) - 1) * σBound)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * σBound * τBound / (1 - ((n : ℝ) - 1) * σBound)) *
          (∑ k : Fin n, |x k|) := by
  cases n with
  | zero => simp
  | succ m =>
    refine le_trans (abs_linPerturbedSum_sub_sum_le_sharp x σ τ hσ₀ hnσ hσ hτ) ?_
    have hn1_lt : (((m + 1 : ℕ) : ℝ) - 1) * σBound < 1 := by linarith
    have hmono : ∀ k : Fin (m + 1),
        (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound /
            (1 - (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound) ≤
          (((m + 1 : ℕ) : ℝ) - 1) * σBound / (1 - (((m + 1 : ℕ) : ℝ) - 1) * σBound) := by
      intro k
      have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
      have hs0 : 0 ≤ (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one] at hk_le; linarith
      have hst : (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
        linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ (k.val : ℝ))]
      have hg := FloatingPoint.gammaReal_mono_left hs0 hst hσ₀ hn1_lt
      rwa [FloatingPoint.gammaReal_def, FloatingPoint.gammaReal_def] at hg
    have hsum1 : (∑ k : Fin (m + 1), ((((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound /
          (1 - (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound)) * |x k|) ≤
        ((((m + 1 : ℕ) : ℝ) - 1) * σBound / (1 - (((m + 1 : ℕ) : ℝ) - 1) * σBound)) *
          ∑ k : Fin (m + 1), |x k| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmono k) (abs_nonneg _)
    have hsum2 : (∑ k : Fin (m + 1), ((((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound * τBound /
          (1 - (((m + 1 : ℕ) : ℝ) - 1 - (k.val : ℝ)) * σBound)) * |x k|) ≤
        ((((m + 1 : ℕ) : ℝ) - 1) * σBound * τBound / (1 - (((m + 1 : ℕ) : ℝ) - 1) * σBound)) *
          ∑ k : Fin (m + 1), |x k| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right (hmono k) hτ₀
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hmul
      exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
    linarith

private def liftStepPerturb {n : ℕ} (step : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨m + 1, hm⟩ => step ⟨m + 1, hm⟩ ⟨m, Nat.lt_of_succ_lt hm⟩

private lemma init_liftStepPerturb {n : ℕ} (step : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin.init (liftStepPerturb step) =
      liftStepPerturb (fun a b : Fin n ↦ step a.castSucc b.castSucc) := by
  ext ⟨_ | m, hj⟩ <;> rfl

private lemma liftStepPerturb_last_succ {n : ℕ} (step : Fin (n + 2) → Fin (n + 2) → ℝ) :
    liftStepPerturb step (Fin.last (n + 1)) =
      step (Fin.last (n + 1)) (Fin.last n).castSucc := by rfl

private lemma prod_filter_liftStepPerturb {n : ℕ} (step : Fin n → Fin n → ℝ) (k : Fin n) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i), (1 + liftStepPerturb step i) =
      ∏ i : Fin n, (if h : k < i then 1 + step i (predOfLt h) else 1) := by
  rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rcases i with ⟨_ | m, hj⟩
    · exact absurd (Fin.lt_def.mp h) (Nat.not_lt_zero k.val)
    · rfl
  · rfl

private lemma abs_final_sum_sub_le_of_eft {s e sTilde ρ ε B : ℝ}
    (hε : 0 ≤ ε) (hρ : |ρ| ≤ ε) (hs : s = (1 + ρ) * (s + e)) (hB : |s + e - sTilde| ≤ B) :
    |s - sTilde| ≤ (1 + ε) * B + ε * |sTilde| := by
  have hid : s - sTilde = (1 + ρ) * (s + e - sTilde) + ρ * sTilde := by linarith
  rw [hid]
  have h1ρ : |1 + ρ| ≤ 1 + ε := by
    have := abs_add_le 1 ρ; simp only [abs_one] at this; linarith
  have hmul1 : |1 + ρ| * |s + e - sTilde| ≤ (1 + ε) * B :=
    mul_le_mul h1ρ hB (abs_nonneg _) (by positivity)
  have hmul2 : |ρ| * |sTilde| ≤ ε * |sTilde| := mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
  have htri := abs_add_le ((1 + ρ) * (s + e - sTilde)) (ρ * sTilde)
  rw [abs_mul, abs_mul] at htri; linarith

private lemma abs_mul_le_of_le {a b u v : ℝ} (hu : 0 ≤ u) (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a * b| ≤ u * v := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hu

private lemma isBigO_conciseCoeff_sub_leading {n : ℕ} (hn : 1 ≤ n)
    (σ τ : ℝ → ℝ) (a b cσ cτ : ℝ) (hcσ : 0 ≤ cσ) (hcτ : 0 ≤ cτ)
    (hσ_cont : Continuous σ) (hσ0 : σ 0 = 0) (hσ_nonneg : ∀ ε, 0 ≤ ε → 0 ≤ σ ε)
    (hσ_rem : ∀ ε, 0 ≤ ε → ε ≤ 1 → |σ ε - a * ε ^ 2| ≤ cσ * ε ^ 3)
    (hτ_rem : ∀ ε, 0 ≤ ε → ε ≤ 1 → |τ ε - b * ε ^ 2| ≤ cτ * ε ^ 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun ε : ℝ ↦
      (τ ε + ((n : ℝ) - 1) * σ ε / (1 - ((n : ℝ) - 1) * σ ε) +
        ((n : ℝ) - 1) * σ ε * τ ε / (1 - ((n : ℝ) - 1) * σ ε)) -
      (b + ((n : ℝ) - 1) * a) * ε ^ 2) =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
  set m : ℝ := (n : ℝ) - 1
  have hm : 0 ≤ m := by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]
  have hopen : IsOpen {ε : ℝ | ε < 1 ∧ m * σ ε < 1 / 2} :=
    (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (continuous_const.mul hσ_cont) continuous_const)
  have hmem : {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ m * σ ε ≤ 1 / 2} ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨{ε : ℝ | ε < 1 ∧ m * σ ε < 1 / 2}, hopen, by simp [hσ0],
      fun ε ⟨⟨h1, h2⟩, h0⟩ ↦ ⟨h0, h1.le, h2.le⟩⟩
  rw [Asymptotics.isBigO_iff]
  set K : ℝ := cτ + m * cσ + m * (a + cσ) * (b + m * a)
  refine ⟨2 * K, ?_⟩
  filter_upwards [hmem] with ε ⟨hε0, hε1, hmσ⟩
  have hden : 1 / 2 ≤ 1 - m * σ ε := by linarith
  have hden_pos : 0 < 1 - m * σ ε := by linarith
  have hσ_le : σ ε ≤ (a + cσ) * ε ^ 2 := by
    have hr := le_of_abs_le (hσ_rem ε hε0 hε1)
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by
      rw [show ε ^ 3 = ε ^ 2 * ε by ring]; nlinarith [sq_nonneg ε]
    linarith [mul_le_mul_of_nonneg_left hε3 hcσ]
  have hfrac : (τ ε + m * σ ε / (1 - m * σ ε) + m * σ ε * τ ε / (1 - m * σ ε)) -
      (b + m * a) * ε ^ 2 =
      ((τ ε - b * ε ^ 2) + m * (σ ε - a * ε ^ 2) +
        m * (b + m * a) * σ ε * ε ^ 2) / (1 - m * σ ε) := by
    have hne : 1 - m * σ ε ≠ 0 := ne_of_gt hden_pos
    field_simp [hne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfrac, abs_div, abs_of_pos hden_pos,
    abs_of_nonneg (pow_nonneg hε0 3), div_le_iff₀ hden_pos]
  have ht2 : |m * (σ ε - a * ε ^ 2)| ≤ m * cσ * ε ^ 3 := by
    rw [abs_mul, abs_of_nonneg hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hσ_rem ε hε0 hε1) hm
  have ht3 : |m * (b + m * a) * σ ε * ε ^ 2| ≤ m * (a + cσ) * (b + m * a) * ε ^ 3 := by
    have hc_pos : 0 ≤ m * (b + m * a) := by positivity
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos (hσ_nonneg ε hε0)) (sq_nonneg ε))]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le hc_pos) (sq_nonneg ε)
    have hε4 : ε ^ 4 ≤ ε ^ 3 := by
      rw [show ε ^ 4 = ε ^ 3 * ε by ring]; nlinarith [pow_nonneg hε0 3]
    have h2 := mul_le_mul_of_nonneg_left hε4 (show 0 ≤ m * (a + cσ) * (b + m * a) by positivity)
    linarith [show m * (b + m * a) * ((a + cσ) * ε ^ 2) * ε ^ 2 =
      m * (a + cσ) * (b + m * a) * ε ^ 4 by ring]
  have htri1 := abs_add_le ((τ ε - b * ε ^ 2) + m * (σ ε - a * ε ^ 2))
    (m * (b + m * a) * σ ε * ε ^ 2)
  have htri2 := abs_add_le (τ ε - b * ε ^ 2) (m * (σ ε - a * ε ^ 2))
  have hnum : |(τ ε - b * ε ^ 2) + m * (σ ε - a * ε ^ 2) + m * (b + m * a) * σ ε * ε ^ 2| ≤
      K * ε ^ 3 := by simp only [K]; linarith [hτ_rem ε hε0 hε1]
  have hK0 : 0 ≤ 2 * K * ε ^ 3 := by simp only [K]; positivity
  linarith [mul_le_mul_of_nonneg_left hden hK0]

/-! ### Recursive summation with single 6op compensation -/

/-- Perturbed state `(s_n, e_n)` for recursive summation with single 6op compensation, starting
from `(0, 0)` and updating via `y_i = (1 + α_i)(e_{i-1} + x_i)`, `s_i = (1 + β_i)(s_{i-1} + y_i)`,
and `e_i = -β_i(s_{i-1} + y_i)`. -/
def compSum6opPerturbed : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _, _, _ => (0, 0)
  | n + 1, x, α, β =>
    let prev := compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)
    let y := (1 + α (Fin.last n)) * (prev.2 + x (Fin.last n))
    ((1 + β (Fin.last n)) * (prev.1 + y), -β (Fin.last n) * (prev.1 + y))

@[simp, grind =] theorem compSum6opPerturbed_zero (x α β : Fin 0 → ℝ) :
    compSum6opPerturbed x α β = (0, 0) := by rfl

@[simp, grind =] theorem compSum6opPerturbed_succ {n : ℕ} (x α β : Fin (n + 1) → ℝ) :
    compSum6opPerturbed x α β =
      let prev := compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)
      let y := (1 + α (Fin.last n)) * (prev.2 + x (Fin.last n))
      ((1 + β (Fin.last n)) * (prev.1 + y), -β (Fin.last n) * (prev.1 + y)) := by rfl

/-- Error-free transformation identity `s_{n+1} + e_{n+1} = s_n + (1 + α_n)(e_n + x_n)` for single
6op compensation. -/
theorem compSum6opPerturbed_add_succ {n : ℕ} (x α β : Fin (n + 1) → ℝ) :
    (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 =
      (compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).1 +
        (1 + α (Fin.last n)) *
          ((compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).2 + x (Fin.last n)) := by
  rw [compSum6opPerturbed_succ]; dsimp only; ring

/-- Output rounding identity `s_{n+1} = (1 + β_n) * (s_{n+1} + e_{n+1})` for single 6op
compensation. -/
theorem compSum6opPerturbed_fst_succ {n : ℕ} (x α β : Fin (n + 1) → ℝ) :
    (compSum6opPerturbed x α β).1 =
      (1 + β (Fin.last n)) *
        ((compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2) := by
  rw [compSum6opPerturbed_add_succ, compSum6opPerturbed_succ]

/-- Compensation error identity `e_{n+1} = -β_n * (s_{n+1} + e_{n+1})` for single 6op
compensation. -/
theorem compSum6opPerturbed_snd_succ {n : ℕ} (x α β : Fin (n + 1) → ℝ) :
    (compSum6opPerturbed x α β).2 =
      -β (Fin.last n) *
        ((compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2) := by
  rw [compSum6opPerturbed_add_succ, compSum6opPerturbed_succ]

/-- With zero rounding perturbations, `compSum6opPerturbed x 0 0 = (∑ i, x i, 0)`. -/
@[simp, grind =] theorem compSum6opPerturbed_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    compSum6opPerturbed x 0 0 = (∑ i : Fin n, x i, 0)
  | 0, _ => by simp
  | n + 1, x => by
    rw [compSum6opPerturbed_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, compSum6opPerturbed_zero_pert (Fin.init x)]; simp [Fin.init]

/-- First-step relation `s_1 + e_1 = (1 + α_0) * x_0` for single 6op compensation. -/
theorem compSum6opPerturbed_add_one (x α β : Fin 1 → ℝ) :
    (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 = (1 + α 0) * x 0 := by
  rw [compSum6opPerturbed_add_succ, compSum6opPerturbed_zero,
    show Fin.last 0 = (0 : Fin 1) from rfl]
  ring

/-- Two-step propagation recurrence for single 6op compensation:
`s_{n+2} + e_{n+2} = (1 - α_{n+1} * β_n) * (s_{n+1} + e_{n+1}) + (1 + α_{n+1}) * x_{n+1}`. -/
theorem compSum6opPerturbed_add_succ_succ {n : ℕ} (x α β : Fin (n + 2) → ℝ) :
    (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 =
      (1 - α (Fin.last (n + 1)) * β (Fin.last n).castSucc) *
        ((compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).1 +
          (compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).2) +
      (1 + α (Fin.last (n + 1))) * x (Fin.last (n + 1)) := by
  rw [compSum6opPerturbed_add_succ]
  have hs := compSum6opPerturbed_fst_succ (Fin.init x) (Fin.init α) (Fin.init β)
  have he := compSum6opPerturbed_snd_succ (Fin.init x) (Fin.init α) (Fin.init β)
  dsimp only [Fin.init] at hs he
  generalize (compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).1 +
    (compSum6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β)).2 = S at hs he ⊢
  rw [hs, he]; ring

private lemma compSum6opPerturbed_add_eq_linPerturbedSum : ∀ {n : ℕ} (x α β : Fin n → ℝ),
    (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 =
      linPerturbedSum x (liftStepPerturb fun i j ↦ -α i * β j) α
  | 0, _, _, _ => by simp
  | 1, x, α, β => by rw [compSum6opPerturbed_add_one, linPerturbedSum_one]
  | n + 2, x, α, β => by
    rw [compSum6opPerturbed_add_succ_succ, linPerturbedSum_succ, init_liftStepPerturb,
      liftStepPerturb_last_succ]
    have ih := compSum6opPerturbed_add_eq_linPerturbedSum (Fin.init x) (Fin.init α) (Fin.init β)
    dsimp only [Fin.init] at ih ⊢
    rw [ih]; ring

/-- Exact closed-form product characterization for single 6op compensated summation:
`s_n + e_n = ∑ k, (∏_{i > k} (1 - α_i * β_{i-1})) * (1 + α_k) * x_k`. -/
theorem compSum6opPerturbed_add_eq_sum_prod {n : ℕ} (x α β : Fin n → ℝ) :
    (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 =
      ∑ k : Fin n,
        (∏ i : Fin n, if h : k < i then 1 - α i * β (predOfLt h) else 1) * (1 + α k) * x k := by
  rw [compSum6opPerturbed_add_eq_linPerturbedSum, linPerturbedSum_eq_sum_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_filter_liftStepPerturb]
  congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs with h <;> ring

private lemma abs_liftStep_6op_le {n : ℕ} {α β : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ i, |α i| ≤ ε) (hβ : ∀ i, |β i| ≤ ε) (i : Fin n) (hi : 0 < i.val) :
    |liftStepPerturb (fun a b ↦ -α a * β b) i| ≤ ε ^ 2 := by
  rcases i with ⟨_ | m, hj⟩
  · exact absurd hi (Nat.lt_irrefl 0)
  · change |-α ⟨m + 1, hj⟩ * β ⟨m, Nat.lt_of_succ_lt hj⟩| ≤ ε ^ 2
    rw [neg_mul, abs_neg, sq]; exact abs_mul_le_of_le hε (hα _) (hβ _)

/-- Higham `θ` characterization for single 6op compensated summation under `(n : ℝ) * ε ^ 2 < 1`. -/
theorem exists_theta_compSum6opPerturbed {n : ℕ} (x α β : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε ^ 2 < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin n, |θ k| ≤ ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2 /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2)) ∧
      (compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 =
        ∑ k : Fin n, (1 + θ k) * (1 + α k) * x k := by
  rw [compSum6opPerturbed_add_eq_linPerturbedSum]
  exact exists_theta_linPerturbedSum x _ α (sq_nonneg ε) hnε (abs_liftStep_6op_le hε hα hβ)

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for single 6op
compensated summation. -/
theorem abs_compSum6opPerturbed_add_sub_sum_le_sharp {n : ℕ} (x α β : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε ^ 2 < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) :
    |(compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 - ∑ k : Fin n, x k| ≤
      ε * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 3 /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2)) * |x k|) := by
  rw [compSum6opPerturbed_add_eq_linPerturbedSum]
  refine le_trans (abs_linPerturbedSum_sub_sum_le_sharp x _ α (sq_nonneg ε) hnε
    (abs_liftStep_6op_le hε hα hβ) hα) ?_
  have hpow : ∀ k : Fin n,
      (((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2 * ε /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2)) * |x k| =
      (((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 3 /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * ε ^ 2)) * |x k| := fun _ ↦ by ring
  simp only [hpow, le_refl]

/-- Concise forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for single 6op compensated
summation. -/
theorem abs_compSum6opPerturbed_add_sub_sum_le {n : ℕ} (x α β : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε ^ 2 < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) :
    |(compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 - ∑ k : Fin n, x k| ≤
      ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * ε ^ 2 / (1 - ((n : ℝ) - 1) * ε ^ 2)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * ε ^ 3 / (1 - ((n : ℝ) - 1) * ε ^ 2)) * (∑ k : Fin n, |x k|) := by
  rw [compSum6opPerturbed_add_eq_linPerturbedSum]
  have h := abs_linPerturbedSum_sub_sum_le x _ α (sq_nonneg ε) hε hnε
    (abs_liftStep_6op_le hε hα hβ) hα
  rwa [show ((n : ℝ) - 1) * ε ^ 2 * ε = ((n : ℝ) - 1) * ε ^ 3 by ring] at h

/-- Exact decomposition of the final error `s_{n+1} - ∑ k, x_k` for single 6op compensated
summation. -/
theorem compSum6opPerturbed_fst_sub_sum_succ {n : ℕ} (x α β : Fin (n + 1) → ℝ) :
    (compSum6opPerturbed x α β).1 - ∑ k : Fin (n + 1), x k =
      (1 + β (Fin.last n)) *
        ((compSum6opPerturbed x α β).1 + (compSum6opPerturbed x α β).2 -
          ∑ k : Fin (n + 1), x k) +
      β (Fin.last n) * ∑ k : Fin (n + 1), x k := by
  linarith [compSum6opPerturbed_fst_succ x α β]

/-- Forward error bound on `|s_n - ∑ k, x_k|` for single 6op compensated summation when only `s_n`
is retained. -/
theorem abs_compSum6opPerturbed_fst_sub_sum_le {n : ℕ} (x α β : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : (n : ℝ) * ε ^ 2 < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) :
    |(compSum6opPerturbed x α β).1 - ∑ k : Fin n, x k| ≤
      (1 + ε) * (ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * ε ^ 2 / (1 - ((n : ℝ) - 1) * ε ^ 2)) * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * ε ^ 3 / (1 - ((n : ℝ) - 1) * ε ^ 2)) * (∑ k : Fin n, |x k|)) +
      ε * |∑ k : Fin n, x k| := by
  rcases n with _ | m
  · simp
  · exact abs_final_sum_sub_le_of_eft hε (hβ (Fin.last m)) (compSum6opPerturbed_fst_succ x α β)
      (abs_compSum6opPerturbed_add_sub_sum_le x α β hε hnε hα hβ)

/-! ### Recursive summation with double 6op compensation -/

/-- Propagation perturbation bound `σ = 2 * ε ^ 2 + ε ^ 3` for double 6op compensated summation. -/
def double6opSigma (ε : ℝ) : ℝ := 2 * ε ^ 2 + ε ^ 3

@[simp, grind =] theorem double6opSigma_def (ε : ℝ) :
    double6opSigma ε = 2 * ε ^ 2 + ε ^ 3 := by rfl

/-- Nonnegativity of `double6opSigma ε` for `0 ≤ ε`. -/
theorem double6opSigma_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ double6opSigma ε := by
  rw [double6opSigma_def]; positivity

/-- Addend perturbation bound `τ = ε ^ 2` for double 6op compensated summation. -/
def double6opTau (ε : ℝ) : ℝ := ε ^ 2

@[simp, grind =] theorem double6opTau_def (ε : ℝ) : double6opTau ε = ε ^ 2 := by rfl

/-- Nonnegativity of `double6opTau ε`. -/
theorem double6opTau_nonneg (ε : ℝ) : 0 ≤ double6opTau ε := sq_nonneg ε

/-- Perturbed state `(s_n, e_n)` for recursive summation with double 6op compensation, starting
from `(0, 0)` and updating via `t_i = (1 + α_i)(s_{i-1} + x_i)`, `v_i = -α_i(s_{i-1} + x_i)`,
`w_i = (1 + β_i)(e_{i-1} + v_i)`, `s_i = (1 + γ_i)(t_i + w_i)`, and `e_i = -γ_i(t_i + w_i)`. -/
def compSumDouble6opPerturbed :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _, _, _, _ => (0, 0)
  | n + 1, x, α, β, γ =>
    let p := compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
    let t := (1 + α (Fin.last n)) * (p.1 + x (Fin.last n))
    let v := -α (Fin.last n) * (p.1 + x (Fin.last n))
    let w := (1 + β (Fin.last n)) * (p.2 + v)
    ((1 + γ (Fin.last n)) * (t + w), -γ (Fin.last n) * (t + w))

@[simp, grind =] theorem compSumDouble6opPerturbed_zero (x α β γ : Fin 0 → ℝ) :
    compSumDouble6opPerturbed x α β γ = (0, 0) := by rfl

@[simp, grind =] theorem compSumDouble6opPerturbed_succ {n : ℕ} (x α β γ : Fin (n + 1) → ℝ) :
    compSumDouble6opPerturbed x α β γ =
      let p := compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
      let t := (1 + α (Fin.last n)) * (p.1 + x (Fin.last n))
      let v := -α (Fin.last n) * (p.1 + x (Fin.last n))
      let w := (1 + β (Fin.last n)) * (p.2 + v)
      ((1 + γ (Fin.last n)) * (t + w), -γ (Fin.last n) * (t + w)) := by rfl

/-- Error-free transformation identity `s_{n+1} + e_{n+1} = t_{n+1} + w_{n+1}` for double 6op
compensation. -/
theorem compSumDouble6opPerturbed_add_succ {n : ℕ} (x α β γ : Fin (n + 1) → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
      let p := compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
      (1 + α (Fin.last n)) * (p.1 + x (Fin.last n)) +
        (1 + β (Fin.last n)) * (p.2 + -α (Fin.last n) * (p.1 + x (Fin.last n))) := by
  rw [compSumDouble6opPerturbed_succ]; dsimp only; ring

/-- Output rounding identity `s_{n+1} = (1 + γ_n) * (s_{n+1} + e_{n+1})` for double 6op
compensation. -/
theorem compSumDouble6opPerturbed_fst_succ {n : ℕ} (x α β γ : Fin (n + 1) → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 =
      (1 + γ (Fin.last n)) *
        ((compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2) := by
  rw [compSumDouble6opPerturbed_add_succ, compSumDouble6opPerturbed_succ]

/-- Compensation error identity `e_{n+1} = -γ_n * (s_{n+1} + e_{n+1})` for double 6op
compensation. -/
theorem compSumDouble6opPerturbed_snd_succ {n : ℕ} (x α β γ : Fin (n + 1) → ℝ) :
    (compSumDouble6opPerturbed x α β γ).2 =
      -γ (Fin.last n) *
        ((compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2) := by
  rw [compSumDouble6opPerturbed_add_succ, compSumDouble6opPerturbed_succ]

/-- With zero rounding perturbations, `compSumDouble6opPerturbed x 0 0 0 = (∑ i, x i, 0)`. -/
@[simp, grind =] theorem compSumDouble6opPerturbed_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    compSumDouble6opPerturbed x 0 0 0 = (∑ i : Fin n, x i, 0)
  | 0, _ => by simp
  | n + 1, x => by
    rw [compSumDouble6opPerturbed_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, compSumDouble6opPerturbed_zero_pert (Fin.init x)]; simp [Fin.init]

/-- First-step relation `s_1 + e_1 = (1 - α_0 * β_0) * x_0` for double 6op compensation. -/
theorem compSumDouble6opPerturbed_add_one (x α β γ : Fin 1 → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
      (1 - α 0 * β 0) * x 0 := by
  rw [compSumDouble6opPerturbed_add_succ, compSumDouble6opPerturbed_zero,
    show Fin.last 0 = (0 : Fin 1) from rfl]
  dsimp only; ring

/-- Two-step propagation recurrence for double 6op compensation:
`s_{n+2} + e_{n+2} = (1 - α_{n+1} * β_{n+1} - β_{n+1} * γ_n - α_{n+1} * β_{n+1} * γ_n) *
(s_{n+1} + e_{n+1}) + (1 - α_{n+1} * β_{n+1}) * x_{n+1}`. -/
theorem compSumDouble6opPerturbed_add_succ_succ {n : ℕ} (x α β γ : Fin (n + 2) → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
      (1 - α (Fin.last (n + 1)) * β (Fin.last (n + 1)) -
          β (Fin.last (n + 1)) * γ (Fin.last n).castSucc -
          α (Fin.last (n + 1)) * β (Fin.last (n + 1)) * γ (Fin.last n).castSucc) *
        ((compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)).1 +
          (compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)).2) +
      (1 - α (Fin.last (n + 1)) * β (Fin.last (n + 1))) * x (Fin.last (n + 1)) := by
  rw [compSumDouble6opPerturbed_add_succ]; dsimp only
  have hs := compSumDouble6opPerturbed_fst_succ (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
  have he := compSumDouble6opPerturbed_snd_succ (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
  dsimp only [Fin.init] at hs he
  generalize (compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)).1 +
    (compSumDouble6opPerturbed (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)).2 = S
    at hs he ⊢
  rw [hs, he]; ring

private lemma compSumDouble6opPerturbed_add_eq_linPerturbedSum :
    ∀ {n : ℕ} (x α β γ : Fin n → ℝ),
      (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
        linPerturbedSum x
          (liftStepPerturb fun i j ↦ -α i * β i - β i * γ j - α i * β i * γ j)
          (fun k ↦ -α k * β k)
  | 0, _, _, _, _ => by simp
  | 1, x, α, β, γ => by rw [compSumDouble6opPerturbed_add_one, linPerturbedSum_one]; ring
  | n + 2, x, α, β, γ => by
    rw [compSumDouble6opPerturbed_add_succ_succ, linPerturbedSum_succ, init_liftStepPerturb,
      liftStepPerturb_last_succ]
    have ih := compSumDouble6opPerturbed_add_eq_linPerturbedSum
      (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ)
    have hinit : (fun k : Fin (n + 1) ↦ -Fin.init α k * Fin.init β k) =
        Fin.init (fun k : Fin (n + 2) ↦ -α k * β k) := by ext k; rfl
    rw [hinit] at ih
    dsimp only [Fin.init] at ih ⊢
    rw [ih]; ring

/-- Exact closed-form product characterization for double 6op compensated summation:
`s_n + e_n = ∑ k, (∏_{i > k} (1 - α_i β_i - β_i γ_{i-1} - α_i β_i γ_{i-1})) * (1 - α_k β_k) * x_k`.
-/
theorem compSumDouble6opPerturbed_add_eq_sum_prod {n : ℕ} (x α β γ : Fin n → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
      ∑ k : Fin n,
        (∏ i : Fin n, if h : k < i then
            1 - α i * β i - β i * γ (predOfLt h) - α i * β i * γ (predOfLt h)
          else 1) *
        (1 - α k * β k) * x k := by
  rw [compSumDouble6opPerturbed_add_eq_linPerturbedSum, linPerturbedSum_eq_sum_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_filter_liftStepPerturb]
  have hp : (∏ i : Fin n, if h : k < i then
      1 + (-α i * β i - β i * γ (predOfLt h) - α i * β i * γ (predOfLt h)) else 1) =
      ∏ i : Fin n, if h : k < i then
        1 - α i * β i - β i * γ (predOfLt h) - α i * β i * γ (predOfLt h) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs with h <;> ring
  rw [hp]; ring

private lemma abs_liftStep_double6op_le {n : ℕ} {α β γ : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ i, |α i| ≤ ε) (hβ : ∀ i, |β i| ≤ ε) (hγ : ∀ i, |γ i| ≤ ε)
    (i : Fin n) (hi : 0 < i.val) :
    |liftStepPerturb (fun a b ↦ -α a * β a - β a * γ b - α a * β a * γ b) i| ≤
      double6opSigma ε := by
  rcases i with ⟨_ | m, hj⟩
  · exact absurd hi (Nat.lt_irrefl 0)
  · set i' : Fin n := ⟨m + 1, hj⟩; set j' : Fin n := ⟨m, Nat.lt_of_succ_lt hj⟩
    change |-α i' * β i' - β i' * γ j' - α i' * β i' * γ j'| ≤ double6opSigma ε
    rw [show -α i' * β i' - β i' * γ j' - α i' * β i' * γ j' =
        -(α i' * β i' + β i' * γ j' + α i' * β i' * γ j') by ring, abs_neg, double6opSigma_def]
    have h1 := abs_mul_le_of_le hε (hα i') (hβ i')
    have h2 := abs_mul_le_of_le hε (hβ i') (hγ j')
    have h3 := abs_mul_le_of_le (mul_nonneg hε hε) h1 (hγ j')
    have ht1 := abs_add_le (α i' * β i' + β i' * γ j') (α i' * β i' * γ j')
    have ht2 := abs_add_le (α i' * β i') (β i' * γ j')
    linarith [show 2 * ε ^ 2 + ε ^ 3 = ε * ε + ε * ε + ε * ε * ε by ring]

private lemma abs_tau_double6op_le {n : ℕ} {α β : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ i, |α i| ≤ ε) (hβ : ∀ i, |β i| ≤ ε) (k : Fin n) :
    |-α k * β k| ≤ double6opTau ε := by
  rw [neg_mul, abs_neg, double6opTau_def, sq]; exact abs_mul_le_of_le hε (hα k) (hβ k)

/-- Higham `θ` characterization for double 6op compensated summation under
`(n : ℝ) * double6opSigma ε < 1`: `s_n + e_n = ∑ k, (1 + θ k) * (1 - α_k * β_k) * x_k`. -/
theorem exists_theta_compSumDouble6opPerturbed {n : ℕ} (x α β γ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * double6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) (hγ : ∀ i : Fin n, |γ i| ≤ ε) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin n, |θ k| ≤ ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε)) ∧
      (compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 =
        ∑ k : Fin n, (1 + θ k) * (1 - α k * β k) * x k := by
  rw [compSumDouble6opPerturbed_add_eq_linPerturbedSum]
  rcases exists_theta_linPerturbedSum x _ (fun k ↦ -α k * β k) (double6opSigma_nonneg hε) hnσ
    (abs_liftStep_double6op_le hε hα hβ hγ) with ⟨θ, hθ, heq⟩
  exact ⟨θ, hθ, heq.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for double 6op
compensated summation. -/
theorem abs_compSumDouble6opPerturbed_add_sub_sum_le_sharp {n : ℕ} (x α β γ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * double6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) (hγ : ∀ i : Fin n, |γ i| ≤ ε) :
    |(compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 -
        ∑ k : Fin n, x k| ≤
      double6opTau ε * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε * double6opTau ε /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * double6opSigma ε)) * |x k|) := by
  rw [compSumDouble6opPerturbed_add_eq_linPerturbedSum]
  exact abs_linPerturbedSum_sub_sum_le_sharp x _ _ (double6opSigma_nonneg hε) hnσ
    (abs_liftStep_double6op_le hε hα hβ hγ) (abs_tau_double6op_le hε hα hβ)

/-- Concise forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for double 6op compensated
summation. -/
theorem abs_compSumDouble6opPerturbed_add_sub_sum_le {n : ℕ} (x α β γ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * double6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) (hγ : ∀ i : Fin n, |γ i| ≤ ε) :
    |(compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 -
        ∑ k : Fin n, x k| ≤
      double6opTau ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma ε / (1 - ((n : ℝ) - 1) * double6opSigma ε)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma ε * double6opTau ε /
          (1 - ((n : ℝ) - 1) * double6opSigma ε)) * (∑ k : Fin n, |x k|) := by
  rw [compSumDouble6opPerturbed_add_eq_linPerturbedSum]
  exact abs_linPerturbedSum_sub_sum_le x _ _ (double6opSigma_nonneg hε) (double6opTau_nonneg ε)
    hnσ (abs_liftStep_double6op_le hε hα hβ hγ) (abs_tau_double6op_le hε hα hβ)

/-- Leading-order asymptotic expansion of the double 6op concise error coefficient: for `1 ≤ n`,
the difference from `(2 * n - 1) * ε ^ 2` is $O(\varepsilon^3)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_double6opConciseCoeff_sub_leading {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦
      (double6opTau ε +
        ((n : ℝ) - 1) * double6opSigma ε / (1 - ((n : ℝ) - 1) * double6opSigma ε) +
        ((n : ℝ) - 1) * double6opSigma ε * double6opTau ε /
          (1 - ((n : ℝ) - 1) * double6opSigma ε)) -
      (2 * (n : ℝ) - 1) * ε ^ 2) =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
  simp_rw [show ∀ ε : ℝ, (2 * (n : ℝ) - 1) * ε ^ 2 = (1 + ((n : ℝ) - 1) * 2) * ε ^ 2
    from fun _ ↦ by ring]
  refine isBigO_conciseCoeff_sub_leading hn double6opSigma double6opTau 2 1 1 0
    (by norm_num) (by norm_num) (by rw [funext double6opSigma_def]; fun_prop) (by simp)
    (fun ε hε ↦ double6opSigma_nonneg hε) ?_ (fun _ _ _ ↦ by simp [double6opTau_def])
    (by norm_num) (by norm_num)
  intro ε hε0 _
  rw [double6opSigma_def, show 2 * ε ^ 2 + ε ^ 3 - 2 * ε ^ 2 = ε ^ 3 by ring,
    abs_of_nonneg (pow_nonneg hε0 3), one_mul]

/-- Exact decomposition of the final error `s_{n+1} - ∑ k, x_k` for double 6op compensated
summation. -/
theorem compSumDouble6opPerturbed_fst_sub_sum_succ {n : ℕ} (x α β γ : Fin (n + 1) → ℝ) :
    (compSumDouble6opPerturbed x α β γ).1 - ∑ k : Fin (n + 1), x k =
      (1 + γ (Fin.last n)) *
        ((compSumDouble6opPerturbed x α β γ).1 + (compSumDouble6opPerturbed x α β γ).2 -
          ∑ k : Fin (n + 1), x k) +
      γ (Fin.last n) * ∑ k : Fin (n + 1), x k := by
  linarith [compSumDouble6opPerturbed_fst_succ x α β γ]

/-- Forward error bound on `|s_n - ∑ k, x_k|` for double 6op compensated summation when only `s_n`
is retained. -/
theorem abs_compSumDouble6opPerturbed_fst_sub_sum_le {n : ℕ} (x α β γ : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * double6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε) (hγ : ∀ i : Fin n, |γ i| ≤ ε) :
    |(compSumDouble6opPerturbed x α β γ).1 - ∑ k : Fin n, x k| ≤
      (1 + ε) * (double6opTau ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma ε / (1 - ((n : ℝ) - 1) * double6opSigma ε)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * double6opSigma ε * double6opTau ε /
          (1 - ((n : ℝ) - 1) * double6opSigma ε)) * (∑ k : Fin n, |x k|)) +
      ε * |∑ k : Fin n, x k| := by
  rcases n with _ | m
  · simp
  · exact abs_final_sum_sub_le_of_eft hε (hγ (Fin.last m))
      (compSumDouble6opPerturbed_fst_succ x α β γ)
      (abs_compSumDouble6opPerturbed_add_sub_sum_le x α β γ hε hnσ hα hβ hγ)

/-! ### Recursive summation with triple 6op compensation -/

/-- Propagation perturbation bound `σ = ε ^ 2 + ε ^ 3 + ε ^ 4` for triple 6op compensated
summation. -/
def triple6opSigma (ε : ℝ) : ℝ := ε ^ 2 + ε ^ 3 + ε ^ 4

@[simp, grind =] theorem triple6opSigma_def (ε : ℝ) :
    triple6opSigma ε = ε ^ 2 + ε ^ 3 + ε ^ 4 := by rfl

/-- Nonnegativity of `triple6opSigma ε` for `0 ≤ ε`. -/
theorem triple6opSigma_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ triple6opSigma ε := by
  rw [triple6opSigma_def]; positivity

/-- Addend perturbation bound `τ = 2 * ε ^ 2 + ε ^ 3` for triple 6op compensated summation. -/
def triple6opTau (ε : ℝ) : ℝ := 2 * ε ^ 2 + ε ^ 3

@[simp, grind =] theorem triple6opTau_def (ε : ℝ) :
    triple6opTau ε = 2 * ε ^ 2 + ε ^ 3 := by rfl

/-- Nonnegativity of `triple6opTau ε` for `0 ≤ ε`. -/
theorem triple6opTau_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ triple6opTau ε := by
  rw [triple6opTau_def]; positivity

/-- Perturbed state `(s_n, e_n)` for recursive summation with triple 6op compensation, starting
from `(0, 0)` and updating via `y_i = (1 + α_i)(e_{i-1} + x_i)`, `u_i = -α_i(e_{i-1} + x_i)`,
`t_i = (1 + β_i)(s_{i-1} + y_i)`, `v_i = -β_i(s_{i-1} + y_i)`, `w_i = (1 + γ_i)(u_i + v_i)`,
`s_i = (1 + η_i)(t_i + w_i)`, and `e_i = -η_i(t_i + w_i)`. -/
def compSumTriple6opPerturbed : {n : ℕ} →
    (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _, _, _, _, _ => (0, 0)
  | n + 1, x, α, β, γ, η =>
    let p := compSumTriple6opPerturbed
      (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
    let y := (1 + α (Fin.last n)) * (p.2 + x (Fin.last n))
    let u := -α (Fin.last n) * (p.2 + x (Fin.last n))
    let t := (1 + β (Fin.last n)) * (p.1 + y)
    let v := -β (Fin.last n) * (p.1 + y)
    let w := (1 + γ (Fin.last n)) * (u + v)
    ((1 + η (Fin.last n)) * (t + w), -η (Fin.last n) * (t + w))

@[simp, grind =] theorem compSumTriple6opPerturbed_zero (x α β γ η : Fin 0 → ℝ) :
    compSumTriple6opPerturbed x α β γ η = (0, 0) := by rfl

@[simp, grind =] theorem compSumTriple6opPerturbed_succ {n : ℕ} (x α β γ η : Fin (n + 1) → ℝ) :
    compSumTriple6opPerturbed x α β γ η =
      let p := compSumTriple6opPerturbed
        (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
      let y := (1 + α (Fin.last n)) * (p.2 + x (Fin.last n))
      let u := -α (Fin.last n) * (p.2 + x (Fin.last n))
      let t := (1 + β (Fin.last n)) * (p.1 + y)
      let v := -β (Fin.last n) * (p.1 + y)
      let w := (1 + γ (Fin.last n)) * (u + v)
      ((1 + η (Fin.last n)) * (t + w), -η (Fin.last n) * (t + w)) := by rfl

/-- Error-free transformation identity `s_{n+1} + e_{n+1} = t_{n+1} + w_{n+1}` for triple 6op
compensation. -/
theorem compSumTriple6opPerturbed_add_succ {n : ℕ} (x α β γ η : Fin (n + 1) → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
      let p := compSumTriple6opPerturbed
        (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
      let y := (1 + α (Fin.last n)) * (p.2 + x (Fin.last n))
      let u := -α (Fin.last n) * (p.2 + x (Fin.last n))
      (1 + β (Fin.last n)) * (p.1 + y) +
        (1 + γ (Fin.last n)) * (u + -β (Fin.last n) * (p.1 + y)) := by
  rw [compSumTriple6opPerturbed_succ]; dsimp only; ring

/-- Output rounding identity `s_{n+1} = (1 + η_n) * (s_{n+1} + e_{n+1})` for triple 6op
compensation. -/
theorem compSumTriple6opPerturbed_fst_succ {n : ℕ} (x α β γ η : Fin (n + 1) → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 =
      (1 + η (Fin.last n)) *
        ((compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2) := by
  rw [compSumTriple6opPerturbed_add_succ, compSumTriple6opPerturbed_succ]

/-- Compensation error identity `e_{n+1} = -η_n * (s_{n+1} + e_{n+1})` for triple 6op
compensation. -/
theorem compSumTriple6opPerturbed_snd_succ {n : ℕ} (x α β γ η : Fin (n + 1) → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).2 =
      -η (Fin.last n) *
        ((compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2) := by
  rw [compSumTriple6opPerturbed_add_succ, compSumTriple6opPerturbed_succ]

/-- With zero rounding perturbations, `compSumTriple6opPerturbed x 0 0 0 0 = (∑ i, x i, 0)`. -/
@[simp, grind =] theorem compSumTriple6opPerturbed_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    compSumTriple6opPerturbed x 0 0 0 0 = (∑ i : Fin n, x i, 0)
  | 0, _ => by simp
  | n + 1, x => by
    rw [compSumTriple6opPerturbed_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, compSumTriple6opPerturbed_zero_pert (Fin.init x)]; simp [Fin.init]

/-- First-step relation
`s_1 + e_1 = (1 - γ_0 * α_0 - γ_0 * β_0 - γ_0 * β_0 * α_0) * x_0` for triple 6op compensation. -/
theorem compSumTriple6opPerturbed_add_one (x α β γ η : Fin 1 → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
      (1 - γ 0 * α 0 - γ 0 * β 0 - γ 0 * β 0 * α 0) * x 0 := by
  rw [compSumTriple6opPerturbed_add_succ, compSumTriple6opPerturbed_zero,
    show Fin.last 0 = (0 : Fin 1) from rfl]
  dsimp only; ring

/-- Two-step propagation recurrence for triple 6op compensation:
`s_{n+2} + e_{n+2} = (1 - γ_{n+1} β_{n+1} + γ_{n+1} α_{n+1} η_n + γ_{n+1} β_{n+1} α_{n+1} η_n) *
(s_{n+1} + e_{n+1}) + (1 - γ_{n+1} α_{n+1} - γ_{n+1} β_{n+1} - γ_{n+1} β_{n+1} α_{n+1}) * x_{n+1}`.
-/
theorem compSumTriple6opPerturbed_add_succ_succ {n : ℕ} (x α β γ η : Fin (n + 2) → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
      (1 - γ (Fin.last (n + 1)) * β (Fin.last (n + 1)) +
          γ (Fin.last (n + 1)) * α (Fin.last (n + 1)) * η (Fin.last n).castSucc +
          γ (Fin.last (n + 1)) * β (Fin.last (n + 1)) * α (Fin.last (n + 1)) *
            η (Fin.last n).castSucc) *
        ((compSumTriple6opPerturbed
            (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)).1 +
          (compSumTriple6opPerturbed
            (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)).2) +
      (1 - γ (Fin.last (n + 1)) * α (Fin.last (n + 1)) -
        γ (Fin.last (n + 1)) * β (Fin.last (n + 1)) -
        γ (Fin.last (n + 1)) * β (Fin.last (n + 1)) * α (Fin.last (n + 1))) *
          x (Fin.last (n + 1)) := by
  rw [compSumTriple6opPerturbed_add_succ]; dsimp only
  have hs := compSumTriple6opPerturbed_fst_succ
    (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
  have he := compSumTriple6opPerturbed_snd_succ
    (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
  dsimp only [Fin.init] at hs he
  generalize (compSumTriple6opPerturbed
      (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)).1 +
    (compSumTriple6opPerturbed
      (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)).2 = S at hs he ⊢
  rw [hs, he]; ring

private lemma compSumTriple6opPerturbed_add_eq_linPerturbedSum :
    ∀ {n : ℕ} (x α β γ η : Fin n → ℝ),
      (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
        linPerturbedSum x
          (liftStepPerturb fun i j ↦ -γ i * β i + γ i * α i * η j + γ i * β i * α i * η j)
          (fun k ↦ -γ k * α k - γ k * β k - γ k * β k * α k)
  | 0, _, _, _, _, _ => by simp
  | 1, x, α, β, γ, η => by rw [compSumTriple6opPerturbed_add_one, linPerturbedSum_one]; ring
  | n + 2, x, α, β, γ, η => by
    rw [compSumTriple6opPerturbed_add_succ_succ, linPerturbedSum_succ, init_liftStepPerturb,
      liftStepPerturb_last_succ]
    have ih := compSumTriple6opPerturbed_add_eq_linPerturbedSum
      (Fin.init x) (Fin.init α) (Fin.init β) (Fin.init γ) (Fin.init η)
    have hinit : (fun k : Fin (n + 1) ↦ -Fin.init γ k * Fin.init α k -
        Fin.init γ k * Fin.init β k - Fin.init γ k * Fin.init β k * Fin.init α k) =
        Fin.init (fun k : Fin (n + 2) ↦ -γ k * α k - γ k * β k - γ k * β k * α k) := by ext k; rfl
    rw [hinit] at ih
    dsimp only [Fin.init] at ih ⊢
    rw [ih]; ring

/-- Exact closed-form product characterization for triple 6op compensated summation:
`s_n + e_n = ∑ k, (∏_{i > k} (1 - γ_i β_i + γ_i α_i η_{i-1} + γ_i β_i α_i η_{i-1})) *
(1 - γ_k α_k - γ_k β_k - γ_k β_k α_k) * x_k`. -/
theorem compSumTriple6opPerturbed_add_eq_sum_prod {n : ℕ} (x α β γ η : Fin n → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
      ∑ k : Fin n,
        (∏ i : Fin n, if h : k < i then
            1 - γ i * β i + γ i * α i * η (predOfLt h) + γ i * β i * α i * η (predOfLt h)
          else 1) *
        (1 - γ k * α k - γ k * β k - γ k * β k * α k) * x k := by
  rw [compSumTriple6opPerturbed_add_eq_linPerturbedSum, linPerturbedSum_eq_sum_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_filter_liftStepPerturb]
  have hp : (∏ i : Fin n, if h : k < i then
      1 + (-γ i * β i + γ i * α i * η (predOfLt h) + γ i * β i * α i * η (predOfLt h)) else 1) =
      ∏ i : Fin n, if h : k < i then
        1 - γ i * β i + γ i * α i * η (predOfLt h) + γ i * β i * α i * η (predOfLt h) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs with h <;> ring
  rw [hp]; ring

private lemma abs_liftStep_triple6op_le {n : ℕ} {α β γ η : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ i, |α i| ≤ ε) (hβ : ∀ i, |β i| ≤ ε) (hγ : ∀ i, |γ i| ≤ ε) (hη : ∀ i, |η i| ≤ ε)
    (i : Fin n) (hi : 0 < i.val) :
    |liftStepPerturb (fun a b ↦ -γ a * β a + γ a * α a * η b + γ a * β a * α a * η b) i| ≤
      triple6opSigma ε := by
  rcases i with ⟨_ | m, hj⟩
  · exact absurd hi (Nat.lt_irrefl 0)
  · set i' : Fin n := ⟨m + 1, hj⟩; set j' : Fin n := ⟨m, Nat.lt_of_succ_lt hj⟩
    change |-γ i' * β i' + γ i' * α i' * η j' + γ i' * β i' * α i' * η j'| ≤ triple6opSigma ε
    rw [triple6opSigma_def]
    have hgb := abs_mul_le_of_le hε (hγ i') (hβ i')
    have h1 : |-γ i' * β i'| ≤ ε * ε := by rwa [neg_mul, abs_neg]
    have h2 := abs_mul_le_of_le (mul_nonneg hε hε) (abs_mul_le_of_le hε (hγ i') (hα i')) (hη j')
    have h3 := abs_mul_le_of_le (by positivity)
      (abs_mul_le_of_le (mul_nonneg hε hε) hgb (hα i')) (hη j')
    have ht1 := abs_add_le (-γ i' * β i' + γ i' * α i' * η j') (γ i' * β i' * α i' * η j')
    have ht2 := abs_add_le (-γ i' * β i') (γ i' * α i' * η j')
    linarith [show ε ^ 2 + ε ^ 3 + ε ^ 4 = ε * ε + ε * ε * ε + ε * ε * ε * ε by ring]

private lemma abs_tau_triple6op_le {n : ℕ} {α β γ : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ i, |α i| ≤ ε) (hβ : ∀ i, |β i| ≤ ε) (hγ : ∀ i, |γ i| ≤ ε) (k : Fin n) :
    |-γ k * α k - γ k * β k - γ k * β k * α k| ≤ triple6opTau ε := by
  rw [show -γ k * α k - γ k * β k - γ k * β k * α k =
      -(γ k * α k + γ k * β k + γ k * β k * α k) by ring, abs_neg, triple6opTau_def]
  have h1 := abs_mul_le_of_le hε (hγ k) (hα k)
  have h2 := abs_mul_le_of_le hε (hγ k) (hβ k)
  have h3 := abs_mul_le_of_le (mul_nonneg hε hε) h2 (hα k)
  have ht1 := abs_add_le (γ k * α k + γ k * β k) (γ k * β k * α k)
  have ht2 := abs_add_le (γ k * α k) (γ k * β k)
  linarith [show 2 * ε ^ 2 + ε ^ 3 = ε * ε + ε * ε + ε * ε * ε by ring]

/-- Higham `θ` characterization for triple 6op compensated summation under
`(n : ℝ) * triple6opSigma ε < 1`. -/
theorem exists_theta_compSumTriple6opPerturbed {n : ℕ} (x α β γ η : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * triple6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε)
    (hγ : ∀ i : Fin n, |γ i| ≤ ε) (hη : ∀ i : Fin n, |η i| ≤ ε) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin n, |θ k| ≤ ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε /
        (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε)) ∧
      (compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 =
        ∑ k : Fin n, (1 + θ k) * (1 - γ k * α k - γ k * β k - γ k * β k * α k) * x k := by
  rw [compSumTriple6opPerturbed_add_eq_linPerturbedSum]
  rcases exists_theta_linPerturbedSum x _
    (fun k ↦ -γ k * α k - γ k * β k - γ k * β k * α k) (triple6opSigma_nonneg hε) hnσ
    (abs_liftStep_triple6op_le hε hα hβ hγ hη) with ⟨θ, hθ, heq⟩
  exact ⟨θ, hθ, heq.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩

/-- Sharp index-dependent forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for triple 6op
compensated summation. -/
theorem abs_compSumTriple6opPerturbed_add_sub_sum_le_sharp {n : ℕ} (x α β γ η : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * triple6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε)
    (hγ : ∀ i : Fin n, |γ i| ≤ ε) (hη : ∀ i : Fin n, |η i| ≤ ε) :
    |(compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 -
        ∑ k : Fin n, x k| ≤
      triple6opTau ε * (∑ k : Fin n, |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε)) * |x k|) +
        (∑ k : Fin n, (((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε * triple6opTau ε /
          (1 - ((n : ℝ) - 1 - (k.val : ℝ)) * triple6opSigma ε)) * |x k|) := by
  rw [compSumTriple6opPerturbed_add_eq_linPerturbedSum]
  exact abs_linPerturbedSum_sub_sum_le_sharp x _ _ (triple6opSigma_nonneg hε) hnσ
    (abs_liftStep_triple6op_le hε hα hβ hγ hη) (abs_tau_triple6op_le hε hα hβ hγ)

/-- Concise forward error bound on `|(s_n + e_n) - ∑ k, x_k|` for triple 6op compensated
summation. -/
theorem abs_compSumTriple6opPerturbed_add_sub_sum_le {n : ℕ} (x α β γ η : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * triple6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε)
    (hγ : ∀ i : Fin n, |γ i| ≤ ε) (hη : ∀ i : Fin n, |η i| ≤ ε) :
    |(compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 -
        ∑ k : Fin n, x k| ≤
      triple6opTau ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma ε / (1 - ((n : ℝ) - 1) * triple6opSigma ε)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma ε * triple6opTau ε /
          (1 - ((n : ℝ) - 1) * triple6opSigma ε)) * (∑ k : Fin n, |x k|) := by
  rw [compSumTriple6opPerturbed_add_eq_linPerturbedSum]
  exact abs_linPerturbedSum_sub_sum_le x _ _ (triple6opSigma_nonneg hε) (triple6opTau_nonneg hε)
    hnσ (abs_liftStep_triple6op_le hε hα hβ hγ hη) (abs_tau_triple6op_le hε hα hβ hγ)

/-- Leading-order asymptotic expansion of the triple 6op concise error coefficient: for `1 ≤ n`,
the difference from `(n + 1) * ε ^ 2` is $O(\varepsilon^3)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_triple6opConciseCoeff_sub_leading {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦
      (triple6opTau ε +
        ((n : ℝ) - 1) * triple6opSigma ε / (1 - ((n : ℝ) - 1) * triple6opSigma ε) +
        ((n : ℝ) - 1) * triple6opSigma ε * triple6opTau ε /
          (1 - ((n : ℝ) - 1) * triple6opSigma ε)) -
      ((n : ℝ) + 1) * ε ^ 2) =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
  simp_rw [show ∀ ε : ℝ, ((n : ℝ) + 1) * ε ^ 2 = (2 + ((n : ℝ) - 1) * 1) * ε ^ 2
    from fun _ ↦ by ring]
  refine isBigO_conciseCoeff_sub_leading hn triple6opSigma triple6opTau 1 2 2 1
    (by norm_num) (by norm_num) (by rw [funext triple6opSigma_def]; fun_prop) (by simp)
    (fun ε hε ↦ triple6opSigma_nonneg hε) ?_ ?_ (by norm_num) (by norm_num)
  · intro ε hε0 hε1
    rw [triple6opSigma_def, show ε ^ 2 + ε ^ 3 + ε ^ 4 - 1 * ε ^ 2 = ε ^ 3 + ε ^ 4 by ring,
      abs_of_nonneg (by positivity)]
    have hε4 : ε ^ 4 ≤ ε ^ 3 := by
      rw [show ε ^ 4 = ε ^ 3 * ε by ring]; nlinarith [pow_nonneg hε0 3]
    linarith
  · intro ε hε0 _
    rw [triple6opTau_def, show 2 * ε ^ 2 + ε ^ 3 - 2 * ε ^ 2 = ε ^ 3 by ring,
      abs_of_nonneg (pow_nonneg hε0 3), one_mul]

/-- Exact decomposition of the final error `s_{n+1} - ∑ k, x_k` for triple 6op compensated
summation. -/
theorem compSumTriple6opPerturbed_fst_sub_sum_succ {n : ℕ} (x α β γ η : Fin (n + 1) → ℝ) :
    (compSumTriple6opPerturbed x α β γ η).1 - ∑ k : Fin (n + 1), x k =
      (1 + η (Fin.last n)) *
        ((compSumTriple6opPerturbed x α β γ η).1 + (compSumTriple6opPerturbed x α β γ η).2 -
          ∑ k : Fin (n + 1), x k) +
      η (Fin.last n) * ∑ k : Fin (n + 1), x k := by
  linarith [compSumTriple6opPerturbed_fst_succ x α β γ η]

/-- Forward error bound on `|s_n - ∑ k, x_k|` for triple 6op compensated summation when only `s_n`
is retained. -/
theorem abs_compSumTriple6opPerturbed_fst_sub_sum_le {n : ℕ} (x α β γ η : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hnσ : (n : ℝ) * triple6opSigma ε < 1)
    (hα : ∀ i : Fin n, |α i| ≤ ε) (hβ : ∀ i : Fin n, |β i| ≤ ε)
    (hγ : ∀ i : Fin n, |γ i| ≤ ε) (hη : ∀ i : Fin n, |η i| ≤ ε) :
    |(compSumTriple6opPerturbed x α β γ η).1 - ∑ k : Fin n, x k| ≤
      (1 + ε) * (triple6opTau ε * (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma ε / (1 - ((n : ℝ) - 1) * triple6opSigma ε)) *
          (∑ k : Fin n, |x k|) +
        (((n : ℝ) - 1) * triple6opSigma ε * triple6opTau ε /
          (1 - ((n : ℝ) - 1) * triple6opSigma ε)) * (∑ k : Fin n, |x k|)) +
      ε * |∑ k : Fin n, x k| := by
  rcases n with _ | m
  · simp
  · exact abs_final_sum_sub_le_of_eft hε (hη (Fin.last m))
      (compSumTriple6opPerturbed_fst_succ x α β γ η)
      (abs_compSumTriple6opPerturbed_add_sub_sum_le x α β γ η hε hnσ hα hβ hγ hη)

/-- Joint non-vacuity and strict hierarchy of concise `s_n + e_n` forward error coefficients:
there exist `n ≥ 4` and `0 < ε` simultaneously satisfying `(n : ℝ) * ε < 1`,
`(n : ℝ) * double6opSigma ε < 1`, and `(n : ℝ) * triple6opSigma ε < 1` for which the concise error
factors strictly improve across uncompensated, single 6op, double 6op, and triple 6op summation. -/
theorem exists_strict_hierarchy_compensated_bounds :
    ∃ (n : ℕ) (ε : ℝ), 4 ≤ n ∧ 0 < ε ∧ (n : ℝ) * ε < 1 ∧
      (n : ℝ) * double6opSigma ε < 1 ∧ (n : ℝ) * triple6opSigma ε < 1 ∧
      (triple6opTau ε +
          ((n : ℝ) - 1) * triple6opSigma ε / (1 - ((n : ℝ) - 1) * triple6opSigma ε) +
          ((n : ℝ) - 1) * triple6opSigma ε * triple6opTau ε /
            (1 - ((n : ℝ) - 1) * triple6opSigma ε)) <
        (double6opTau ε +
          ((n : ℝ) - 1) * double6opSigma ε / (1 - ((n : ℝ) - 1) * double6opSigma ε) +
          ((n : ℝ) - 1) * double6opSigma ε * double6opTau ε /
            (1 - ((n : ℝ) - 1) * double6opSigma ε)) ∧
      (double6opTau ε +
          ((n : ℝ) - 1) * double6opSigma ε / (1 - ((n : ℝ) - 1) * double6opSigma ε) +
          ((n : ℝ) - 1) * double6opSigma ε * double6opTau ε /
            (1 - ((n : ℝ) - 1) * double6opSigma ε)) <
        (ε + ((n : ℝ) - 1) * ε ^ 2 / (1 - ((n : ℝ) - 1) * ε ^ 2) +
          ((n : ℝ) - 1) * ε ^ 3 / (1 - ((n : ℝ) - 1) * ε ^ 2)) ∧
      (ε + ((n : ℝ) - 1) * ε ^ 2 / (1 - ((n : ℝ) - 1) * ε ^ 2) +
          ((n : ℝ) - 1) * ε ^ 3 / (1 - ((n : ℝ) - 1) * ε ^ 2)) <
        (n : ℝ) * ε / (1 - (n : ℝ) * ε) := by
  refine ⟨4, 1 / 16, by decide, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [double6opSigma_def, double6opTau_def, triple6opSigma_def, triple6opTau_def]

end Papers.arxiv_2602_19452

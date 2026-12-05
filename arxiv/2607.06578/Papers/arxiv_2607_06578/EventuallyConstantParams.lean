module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.SymmetricDependence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventually Constant Parameters and Linear Combinations of GKP Polynomials

Formalizes the binomial expansion `\eqref{cdir}` and the characterization of eventually constant
parameter sequences (Lemma 4.5, `\label{eqp}`) from Section 4 of Durán, Pérez, and Varona,
including counterexamples to the omitted non-vanishing and initial-segment hypotheses in
`arXiv:2607.06578v1` and sharp repaired equivalences under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.06578».gkpSeq_const_eq_sum_choose`: binomial expansion `\eqref{cdir}` for
  doubly constant parameter sequences.
* `Papers.«arxiv-2607.06578».gkpSeq_linear_comb_of_eventually_const`: forward direction of
  Lemma 4.5 (`\label{eqp}`).
* `Papers.«arxiv-2607.06578».lemma_4_5_counterexample`,
  `Papers.«arxiv-2607.06578».lemma_4_5_converse_counterexample`: counterexamples to the
  unrepaired forward and converse statements of Lemma 4.5 in `arXiv:2607.06578v1`.
* `Papers.«arxiv-2607.06578».gkpSeq_eventually_const_iff_linear_comb`,
  `Papers.«arxiv-2607.06578».gkpSeq_eventually_const_iff_linear_comb_repaired`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_eventually_const_iff_linear_comb`: sharp repaired
  equivalences for Lemma 4.5 (`\label{eqp}`).

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 4 (`\label{sec4}`): `\eqref{cdir}` and Lemma `\ref{eqp}`.

## Formalization notes

* In `arXiv:2607.06578v1`, Lemma `\ref{eqp}` omits `∀ i ∈ Icc 1 K, φ i ≠ v` (needed for
  `γ_K ≠ 0`) and leaves `φ_1, ..., φ_K, ψ_1, ..., ψ_K` underdetermined when `K ≥ 2` (since the
  linear-combination identity only constrains `s_n^{φ, ψ}` for `n ≥ K`). Both counterexamples and
  sharp repaired equivalences are formalized below.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section EventuallyConstantLemma45

/-- Private helper: linear map sending `∑_j a_j X^j` to `∑_j a_j s_j^{0, u}`. -/
private def evalGkpZero (u : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P.sum fun j a ↦ C a * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j

private lemma evalGkpZero_zero (u : ℝ) : evalGkpZero u 0 = 0 := by
  simp [evalGkpZero]

private lemma evalGkpZero_add (u : ℝ) (P Q : ℝ[X]) :
    evalGkpZero u (P + Q) = evalGkpZero u P + evalGkpZero u Q :=
  sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])

private lemma evalGkpZero_C_mul (u c : ℝ) (P : ℝ[X]) :
    evalGkpZero u (C c * P) = C c * evalGkpZero u P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, evalGkpZero_add, evalGkpZero_add, ihP, ihQ, mul_add]
  | monomial n a =>
    rw [C_mul_monomial, evalGkpZero, evalGkpZero,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      map_mul, mul_assoc]

private lemma evalGkpZero_X_mul (u : ℝ) (P : ℝ[X]) :
    evalGkpZero u (X * P) = gkpStepOp 0 u (evalGkpZero u P) := by
  have hgkp_add : ∀ p q : ℝ[X], gkpStepOp 0 u (p + q) = gkpStepOp 0 u p + gkpStepOp 0 u q := by
    intro p q; simp only [gkpStepOp_def, derivative_add]; ring
  have hgkp_smul : ∀ (a : ℝ) (p : ℝ[X]), gkpStepOp 0 u (C a * p) = C a * gkpStepOp 0 u p := by
    intro a p; simp only [gkpStepOp_def, derivative_C_mul]; ring
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, evalGkpZero_add, evalGkpZero_add, ihP, ihQ, hgkp_add]
  | monomial n a =>
    have hmul : X * monomial n a = monomial (n + 1) a := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ']
      ring
    rw [hmul, evalGkpZero, evalGkpZero,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      hgkp_smul, gkpSeq_succ_eq_gkpStepOp]

private lemma evalGkpZero_X_add_C_mul (u c : ℝ) (P : ℝ[X]) :
    evalGkpZero u ((X + C c) * P) = gkpStepOp c u (evalGkpZero u P) := by
  rw [add_mul, evalGkpZero_add, evalGkpZero_X_mul, evalGkpZero_C_mul]
  simp only [gkpStepOp_def, map_zero]
  ring

private lemma evalGkpZero_prod_X_add_C (φ : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    evalGkpZero u (∏ k ∈ Icc 1 n, (X + C (φ k))) = gkpSeq φ (fun _ ↦ u) n := by
  have hicc : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by
    ext k; simp; omega
  induction n with
  | zero =>
    rw [Icc_eq_empty_of_lt zero_lt_one, prod_empty, evalGkpZero, ← map_one C,
      ← monomial_zero_left,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      map_one, gkpSeq_zero, one_mul, gkpSeq_zero]
  | succ n ih =>
    rw [hicc n, prod_insert (by simp), evalGkpZero_X_add_C_mul, ih, gkpSeq_succ_eq_gkpStepOp]

/-- Binomial expansion `\eqref{cdir}` for doubly constant parameters `φ = v, ψ = u`:
`s_n^{v, u} = ∑_{j=0}^n C (n.choose j * v ^ j) * s_{n - j}^{0, u}`. -/
theorem gkpSeq_const_eq_sum_choose (u v : ℝ) (n : ℕ) :
    gkpSeq (fun _ ↦ v) (fun _ ↦ u) n =
      ∑ j ∈ range (n + 1),
        C ((n.choose j : ℝ) * v ^ j) * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) (n - j) := by
  rw [gkpSeq_const_psi_eq_sum_elemSymmSeq, ← sum_flip]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.sub_sub_self hj_le]
  congr 2
  rw [elemSymmSeq_eq_sum_powersetCard _ hj_le]
  have hterm : ∀ s ∈ (Icc 1 n).powersetCard j, ∏ _k ∈ s, v = v ^ j := fun s hs ↦ by
    rw [prod_const, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl hterm, sum_const, Finset.card_powersetCard, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_eq_mul]

private lemma prod_X_add_C_eq_pow_mul_shift (φ : ℕ → ℝ) {K n : ℕ} {v : ℝ}
    (hφ : ∀ i ≥ K + 1, φ i = v) (hn : K ≤ n) :
    ∏ i ∈ Icc 1 n, (X + C (φ i)) =
      (X + C v) ^ (n - K) * ∏ i ∈ Icc 1 K, (X + C (φ i - v) + C v) := by
  have hsplit : Icc 1 n = Icc 1 K ∪ Icc (K + 1) n := by
    ext i; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 K) (Icc (K + 1) n) := by
    rw [disjoint_left]; intro i h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, prod_union hdisj, mul_comm]
  congr 1
  · have hconst : ∀ i ∈ Icc (K + 1) n, X + C (φ i) = X + C v := fun i hi ↦ by
      rw [hφ i (mem_Icc.mp hi).1]
    rw [prod_congr rfl hconst, prod_const, Nat.card_Icc]
    simp [show n + 1 - (K + 1) = n - K by omega]
  · refine prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub]
    ring

private lemma evalGkpZero_pow_X_add_C (u v : ℝ) (m : ℕ) :
    evalGkpZero u ((X + C v) ^ m) = gkpSeq (fun _ ↦ v) (fun _ ↦ u) m := by
  have hprod : ∏ _k ∈ Icc 1 m, (X + C v) = (X + C v) ^ m := by
    rw [prod_const, Nat.card_Icc]; simp
  rw [← hprod, evalGkpZero_prod_X_add_C]

private lemma evalGkpZero_pow_mul_comp_X_add_C (u v : ℝ) (m : ℕ) (P : ℝ[X]) :
    evalGkpZero u ((X + C v) ^ m * P.comp (X + C v)) =
      P.sum fun r a ↦ C a * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (m + r) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, mul_add, evalGkpZero_add, ihP, ihQ,
      sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])]
  | monomial r a =>
    rw [sum_monomial_index _ (fun k b ↦ C b * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (m + k)) (by simp),
      ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp,
      show (X + C v) ^ m * (C a * (X + C v) ^ r) = C a * (X + C v) ^ (m + r) by
        rw [pow_add]; ring,
      evalGkpZero_C_mul, evalGkpZero_pow_X_add_C]

/-- Forward direction of Lemma 4.5 (`\label{eqp}`): if `ψ_i = u` for all `i ≥ 1` and `φ_i = v` for
all `i ≥ K + 1`, then with `γ_j = elemSymmSeq (fun i ↦ φ i - v) K j`, we have `γ_0 = 1`,
`γ_K = ∏_{i=1}^K (φ_i - v)`, `s_n^{φ, ψ} = ∑_{j=0}^K γ_j s_{n-j}^{v, u}` for all `n ≥ K`, and
`∑_{j=0}^K γ_j X^{K-j}` splits over `ℝ`. -/
theorem gkpSeq_linear_comb_of_eventually_const {K : ℕ} {u v : ℝ} {φ ψ : ℕ → ℝ}
    (hψ : ∀ i ≥ 1, ψ i = u) (hφ : ∀ i ≥ K + 1, φ i = v) :
    let γ : ℕ → ℝ := elemSymmSeq (fun i ↦ φ i - v) K
    γ 0 = 1 ∧
      γ K = ∏ i ∈ Icc 1 K, (φ i - v) ∧
      (∀ n ≥ K, gkpSeq φ ψ n =
        ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j)) ∧
      (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits := by
  dsimp only
  set γ : ℕ → ℝ := elemSymmSeq (fun i ↦ φ i - v) K
  set P : ℝ[X] := ∏ i ∈ Icc 1 K, (X + C (φ i - v))
  have hP_eq : P = ∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j) := by
    dsimp only [P]
    rw [prod_X_add_C_eq_sum_elemSymmSeq, ← sum_flip]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.sub_sub_self hj_le]
  have hγ0 : γ 0 = 1 := elemSymmSeq_zero _ K
  have hγK : γ K = ∏ i ∈ Icc 1 K, (φ i - v) := by
    dsimp only [γ]
    have hcard : (Icc 1 K).card = K := by simp
    rw [elemSymmSeq_eq_sum_powersetCard _ le_rfl]
    nth_rw 1 [← hcard]
    rw [powersetCard_self, sum_singleton]
  have hP_splits : (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits := by
    rw [← hP_eq]
    exact Splits.prod fun i _ ↦ Splits.X_add_C (φ i - v)
  have hseq_ψ : ∀ n, gkpSeq φ ψ n = gkpSeq φ (fun _ ↦ u) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [gkpSeq_succ, ih, hψ (n + 1) (by omega)]
  refine ⟨hγ0, hγK, ?_, hP_splits⟩
  intro n hn
  rw [hseq_ψ n, ← evalGkpZero_prod_X_add_C, prod_X_add_C_eq_pow_mul_shift φ hφ hn]
  have hcomp : ∏ i ∈ Icc 1 K, (X + C (φ i - v) + C v) = P.comp (X + C v) := by
    simp only [P, Polynomial.prod_comp, add_comp, X_comp, C_comp]
    refine prod_congr rfl fun i _ ↦ by ring
  rw [hcomp, evalGkpZero_pow_mul_comp_X_add_C, hP_eq]
  have hsum_terms : (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).sum
      (fun r a ↦ C a * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + r)) =
      ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + (K - j)) := by
    induction range (K + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha,
        sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul]), ih]
      congr 1
      rw [C_mul_X_pow_eq_monomial,
        sum_monomial_index _ (fun r b ↦ C b * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + r))
          (by simp)]
  rw [hsum_terms]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n - K + (K - j) = n - j by omega]

/-- Counterexample to the forward direction of Lemma 4.5 (`\label{eqp}`) as stated in
`arXiv:2607.06578v1` without `∀ i ∈ Icc 1 K, φ i ≠ v`: for `K = 1`, `v = 0`, `u = -2`, `φ = 0`,
`ψ = -2`, the parameter hypotheses hold yet no `γ` with `γ 0 = 1` and `γ 1 ≠ 0` can satisfy
`s_1^{φ, ψ} = γ_0 s_1^{0, -2} + γ_1 s_0^{0, -2}`. -/
theorem lemma_4_5_counterexample :
    let K : ℕ := 1
    let v : ℝ := 0
    let u : ℝ := -2
    let φ : ℕ → ℝ := fun _ ↦ 0
    let ψ : ℕ → ℝ := fun _ ↦ -2
    ((∀ i ≥ 1, ψ i = u) ∧ (∀ i ≥ K + 1, φ i = v)) ∧
      ¬ ∃ γ : ℕ → ℝ, γ 0 = 1 ∧ γ K ≠ 0 ∧
        ∀ n ≥ K, gkpSeq φ ψ n =
          ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j) := by
  dsimp only
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨γ, hγ0, hγ1, hlin⟩
  have h1 := hlin 1 le_rfl
  simp only [sum_range_succ, sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, hγ0, map_one,
    one_mul, gkpSeq_zero, mul_one] at h1
  have hC0 : (C (γ 1) : ℝ[X]) = 0 := by
    have h1' : gkpSeq (fun _ ↦ (0 : ℝ)) (fun _ ↦ (-2 : ℝ)) 1 + C (γ 1) =
        gkpSeq (fun _ ↦ (0 : ℝ)) (fun _ ↦ (-2 : ℝ)) 1 + 0 := by
      simpa [add_zero] using h1.symm
    exact add_left_cancel h1'
  exact hγ1 (C_eq_zero.mp hC0)

/-- Counterexample to the converse direction of Lemma 4.5 (`\label{eqp}`) in `arXiv:2607.06578v1`
for `K ≥ 2`: for `K = 2`, `v = 0`, `u = -2`, the sequences `φ = (-2, 1, 0, ...)` and
`ψ = (2, 4, -2, ...)` satisfy the linear-combination identity for all `n ≥ 2` with
`γ = (1, 3, 2)` (`γ_0 = 1`, `γ_2 = 2 ≠ 0`, and `X^2 + 3 X + 2 = (X + 1)(X + 2)` splits over `ℝ`),
yet `ψ 1 = 2 ≠ -2` and `ψ 2 = 4 ≠ -2`. -/
theorem lemma_4_5_converse_counterexample :
    let K : ℕ := 2
    let v : ℝ := 0
    let u : ℝ := -2
    let φ : ℕ → ℝ := fun i ↦ if i = 1 then -2 else if i = 2 then 1 else 0
    let ψ : ℕ → ℝ := fun i ↦ if i = 1 then 2 else if i = 2 then 4 else -2
    (∃ γ : ℕ → ℝ, γ 0 = 1 ∧ γ K ≠ 0 ∧
      (∀ n ≥ K, gkpSeq φ ψ n =
        ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j)) ∧
      (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits) ∧
    ¬ (∀ i ≥ 1, ψ i = u) := by
  dsimp only
  set φ : ℕ → ℝ := fun i ↦ if i = 1 then -2 else if i = 2 then 1 else 0
  set ψ : ℕ → ℝ := fun i ↦ if i = 1 then 2 else if i = 2 then 4 else -2
  set φ' : ℕ → ℝ := fun i ↦ if i = 1 then 1 else if i = 2 then 2 else 0
  have hs2_eq : gkpSeq φ ψ 2 = gkpSeq φ' (fun _ ↦ (-2 : ℝ)) 2 := by
    simp only [gkpSeq_succ, gkpSeq_zero, derivative_one, mul_zero, zero_add, mul_one,
      derivative_add, derivative_C, derivative_C_mul, derivative_X, φ, ψ, φ']
    norm_num
    simp only [show (4 : ℝ) = 2 + 2 by norm_num, map_add]
    ring_nf
    simp only [show C (2 : ℝ) ^ 2 = C 2 + C 2 by
      rw [← C_pow, show (2 : ℝ) ^ 2 = 2 + 2 by norm_num, map_add]]
    ring
  have hsn_eq : ∀ n ≥ 2, gkpSeq φ ψ n = gkpSeq φ' (fun _ ↦ (-2 : ℝ)) n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hs2_eq
    | succ m hm ih =>
      have hm1 : m ≠ 0 := by omega
      have hm2 : m ≠ 1 := by omega
      simp [gkpSeq_succ, ih, φ, ψ, φ', hm1, hm2]
  have hfwd := gkpSeq_linear_comb_of_eventually_const (K := 2) (u := -2) (v := 0)
    (φ := φ') (ψ := fun _ ↦ (-2 : ℝ)) (fun _ _ ↦ rfl) (fun i hi ↦ by
      simp [φ', show i ≠ 1 by omega, show i ≠ 2 by omega])
  obtain ⟨hγ0, hγK, hlin', hsp⟩ := hfwd
  have hγ2_ne : elemSymmSeq (fun i ↦ φ' i - 0) 2 2 ≠ 0 := by
    rw [hγK, show Icc 1 2 = {1, 2} by ext x; simp; omega, prod_pair (by norm_num)]
    simp [φ']
  refine ⟨⟨_, hγ0, hγ2_ne, fun n hn ↦ (hsn_eq n hn).trans (hlin' n hn), hsp⟩, ?_⟩
  intro hall
  have h1 := hall 1 le_rfl
  simp at h1
  norm_num at h1

private lemma natDegree_gkpSeq_const_of_ne_nat {u v : ℝ} (hu : ∀ m : ℕ, u ≠ (m : ℝ)) (n : ℕ) :
    (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).natDegree = n := by
  refine natDegree_gkpSeq fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have h := hu (j - 1)
  rw [Nat.cast_sub hj1, Nat.cast_one] at h
  exact h

private lemma gkpSeq_const_ne_zero_of_ne_nat {u v : ℝ} (hu : ∀ m : ℕ, u ≠ (m : ℝ)) (n : ℕ) :
    gkpSeq (fun _ ↦ v) (fun _ ↦ u) n ≠ 0 := by
  intro hz
  rcases n with _ | m
  · simp at hz
  · have hd := natDegree_gkpSeq_const_of_ne_nat (v := v) hu (m + 1)
    rw [hz, natDegree_zero] at hd
    omega

private lemma evalGkpZero_injective_of_ne_nat {u : ℝ} (hu : ∀ m : ℕ, u ≠ (m : ℝ)) :
    Function.Injective (evalGkpZero u) := by
  have hlin : ∀ P Q : ℝ[X], evalGkpZero u (P - Q) = evalGkpZero u P - evalGkpZero u Q := by
    intro P Q
    rw [sub_eq_add_neg, evalGkpZero_add, show -Q = C (-1) * Q by simp, evalGkpZero_C_mul]
    simp [sub_eq_add_neg]
  intro P Q heq
  rw [← sub_eq_zero]
  by_contra hne
  set R := P - Q
  have hR0 : evalGkpZero u R = 0 := by rw [hlin, heq, sub_self]
  set d := R.natDegree
  have hR_sum : evalGkpZero u R =
      ∑ j ∈ range (d + 1), C (R.coeff j) * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j := by
    have has : R = ∑ j ∈ range (d + 1), C (R.coeff j) * X ^ j := by
      nth_rw 1 [R.as_sum_range' (d + 1) (Nat.lt_succ_self d)]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial]
    conv_lhs => rw [has]
    induction range (d + 1) using Finset.induction_on with
    | empty => simp [evalGkpZero_zero]
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, evalGkpZero_add, ih]
      congr 1
      rw [evalGkpZero, C_mul_X_pow_eq_monomial,
        sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp)]
  have hcoeff_d : (evalGkpZero u R).coeff d =
      R.leadingCoeff * (gkpSeq (fun _ ↦ 0) (fun _ ↦ u) d).leadingCoeff := by
    rw [hR_sum]
    change (Polynomial.lcoeff ℝ d)
      (∑ j ∈ range (d + 1), C (R.coeff j) * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) = _
    rw [map_sum, sum_eq_single d]
    · simp only [lcoeff_apply, coeff_C_mul]
      nth_rw 2 [leadingCoeff]
      rw [natDegree_gkpSeq_const_of_ne_nat (v := 0) hu d]
      rfl
    · intro j hj hjd
      have hj_lt : j < d := by have := Nat.lt_succ_iff.mp (mem_range.mp hj); omega
      have hz_j : (gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j).coeff d = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_gkpSeq_const_of_ne_nat (v := 0) hu j]; exact hj_lt)
      simp only [lcoeff_apply, coeff_C_mul, hz_j, mul_zero]
    · intro hd_not; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hd_not
  have hzero_coeff : (evalGkpZero u R).coeff d = 0 := by rw [hR0]; simp
  rw [hcoeff_d] at hzero_coeff
  rcases mul_eq_zero.mp hzero_coeff with h1 | h2
  · exact leadingCoeff_ne_zero.mpr hne h1
  · exact leadingCoeff_ne_zero.mpr (gkpSeq_const_ne_zero_of_ne_nat (v := 0) hu d) h2

private lemma exists_seq_of_monic_splits {K : ℕ} {v : ℝ} {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = K) (hsp : P.Splits) :
    ∃ φ' : ℕ → ℝ, (∀ i ≥ K + 1, φ' i = v) ∧
      ∏ i ∈ Icc 1 K, (X + C (φ' i - v)) = P := by
  have hroots_card : P.roots.card = K := by rw [splits_iff_card_roots.mp hsp, hdeg]
  have hprod_roots : P = (P.roots.map fun a ↦ X - C a).prod :=
    hsp.eq_prod_roots_of_monic hmon
  let L : List ℝ := P.roots.toList
  have hL_len : L.length = K := by simp [L, hroots_card]
  let φ' : ℕ → ℝ := fun i ↦
    if hi : 1 ≤ i ∧ i ≤ K then -(L.getD (i - 1) 0) + v else v
  refine ⟨φ', fun i hi ↦ dite_eq_right_iff.mpr (by omega), ?_⟩
  have hprod_Icc : ∏ i ∈ Icc 1 K, (X + C (φ' i - v)) =
      ∏ j ∈ range K, (X - C (L.getD j 0)) := by
    refine prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range]; have := mem_Icc.mp hi; omega
    · intro i₁ hi₁ i₂ hi₂ heq; have := mem_Icc.mp hi₁; have := mem_Icc.mp hi₂; omega
    · intro j hj; refine ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by simp⟩
    · intro i hi
      have hmem := mem_Icc.mp hi
      simp only [φ', dite_eq_left_iff.mpr fun h ↦ absurd hmem h, add_sub_cancel_right, map_neg]
      ring
  have hprod_range : ∏ j ∈ range K, (X - C (L.getD j 0)) = (L.map fun a ↦ X - C a).prod := by
    rw [← hL_len]
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, prod_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.prod_cons, ih]
      ring
  rw [hprod_Icc, hprod_range, hprod_roots]
  simp [L]

/-- **Repaired Lemma 4.5** (`\label{eqp}`, without `γ_K ≠ 0`): assuming `u ∉ ℕ` (so `s_m^{v, u}` has
exact degree `m` for every `m`), `s_n^{φ, ψ} = ∑_{j=0}^K γ_j s_{n-j}^{v, u}` holds for all `n ≥ K`
with `γ_0 = 1` and `∑_{j=0}^K γ_j X^{K-j}` splitting over `ℝ` if and only if `ψ_i = u` and
`φ_i = v` for all `i ≥ K + 1` and `s_K^{φ, ψ} = s_K^{φ', u}` for some `φ'`. -/
theorem gkpSeq_eventually_const_iff_linear_comb {K : ℕ} {u v : ℝ}
    (hu : ∀ m : ℕ, u ≠ (m : ℝ)) (φ ψ : ℕ → ℝ) :
    ((∀ i ≥ K + 1, ψ i = u ∧ φ i = v) ∧
      ∃ φ' : ℕ → ℝ, gkpSeq φ ψ K = gkpSeq φ' (fun _ ↦ u) K) ↔
      ∃ γ : ℕ → ℝ, γ 0 = 1 ∧
        (∀ n ≥ K, gkpSeq φ ψ n =
          ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j)) ∧
        (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits := by
  constructor
  · rintro ⟨htail, φ', hK_eq⟩
    let φ'' : ℕ → ℝ := fun i ↦ if i ≤ K then φ' i else v
    have hφ''_tail : ∀ i ≥ K + 1, φ'' i = v := fun i hi ↦ ite_eq_right_iff.mpr (by omega)
    have hK_eq'' : gkpSeq φ ψ K = gkpSeq φ'' (fun _ ↦ u) K := by
      rw [hK_eq]
      have hlt : ∀ m ≤ K, gkpSeq φ' (fun _ ↦ u) m = gkpSeq φ'' (fun _ ↦ u) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => simp [gkpSeq_succ, ih (by omega), φ'', show m + 1 ≤ K by omega]
      exact hlt K le_rfl
    have hsn_eq : ∀ n ≥ K, gkpSeq φ ψ n = gkpSeq φ'' (fun _ ↦ u) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hK_eq''
      | succ m hm ih =>
        obtain ⟨hψm, hφm⟩ := htail (m + 1) (by omega)
        simp [gkpSeq_succ, ih, hψm, hφm, hφ''_tail (m + 1) (by omega)]
    obtain ⟨hγ0, _, hlin, hsp⟩ := gkpSeq_linear_comb_of_eventually_const (K := K) (u := u) (v := v)
      (φ := φ'') (ψ := fun _ ↦ u) (fun _ _ ↦ rfl) hφ''_tail
    exact ⟨_, hγ0, fun n hn ↦ (hsn_eq n hn).trans (hlin n hn), hsp⟩
  · rintro ⟨γ, hγ0, hlin, hsp⟩
    set P : ℝ[X] := ∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)
    have hP_deg_le : P.natDegree ≤ K := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_C, natDegree_X_pow, zero_add]
      omega
    have hP_coeff_K : P.coeff K = 1 := by
      change (Polynomial.lcoeff ℝ K) (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)) = 1
      rw [map_sum, sum_eq_single 0]
      · simp [hγ0]
      · intro j hj hj0
        have hj_le : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
      · intro h0; exact absurd (mem_range.mpr (Nat.zero_lt_succ K)) h0
    have hP_deg : P.natDegree = K :=
      le_antisymm hP_deg_le (le_natDegree_of_ne_zero (by rw [hP_coeff_K]; exact one_ne_zero))
    have hP_mon : P.Monic := by
      rw [Monic, leadingCoeff, hP_deg, hP_coeff_K]
    obtain ⟨φ', hφ'_tail, hφ'_prod⟩ :=
      exists_seq_of_monic_splits (K := K) (v := v) hP_mon hP_deg hsp
    have hφ'_lin : ∀ n ≥ K, gkpSeq φ' (fun _ ↦ u) n =
        ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j) := by
      intro n hn
      rw [← evalGkpZero_prod_X_add_C, prod_X_add_C_eq_pow_mul_shift φ' hφ'_tail hn]
      have hcomp : ∏ i ∈ Icc 1 K, (X + C (φ' i - v) + C v) = P.comp (X + C v) := by
        have hshift : ∏ i ∈ Icc 1 K, (X + C (φ' i - v) + C v) =
            (∏ i ∈ Icc 1 K, (X + C (φ' i - v))).comp (X + C v) := by
          simp only [Polynomial.prod_comp, add_comp, X_comp, C_comp]
          refine prod_congr rfl fun i _ ↦ by ring
        rw [hshift, hφ'_prod]
      rw [hcomp, evalGkpZero_pow_mul_comp_X_add_C]
      have hsum_terms : P.sum (fun r a ↦ C a * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + r)) =
          ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + (K - j)) := by
        dsimp only [P]
        induction range (K + 1) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha,
            sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul]), ih]
          congr 1
          rw [C_mul_X_pow_eq_monomial,
            sum_monomial_index _ (fun r b ↦ C b * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - K + r))
              (by simp)]
      rw [hsum_terms]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show n - K + (K - j) = n - j by omega]
    have hsn_eq : ∀ n ≥ K, gkpSeq φ ψ n = gkpSeq φ' (fun _ ↦ u) n := fun n hn ↦
      (hlin n hn).trans (hφ'_lin n hn).symm
    refine ⟨?_, ⟨φ', hsn_eq K le_rfl⟩⟩
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hm_ge : K ≤ m := by omega
    have h1 := hsn_eq (m + 1) (by omega)
    have hm_eq := hsn_eq m hm_ge
    rw [gkpSeq_succ, gkpSeq_succ, hm_eq] at h1
    set sm := gkpSeq φ' (fun _ ↦ u) m
    have hsm_ne : sm ≠ 0 := by
      intro hz
      dsimp only [sm] at hz
      rcases m with _ | m'
      · simp at hz
      · have hd := natDegree_gkpSeq (φ := φ') (ψ := fun _ ↦ u) (n := m' + 1) fun j hj ↦ by
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          have h := hu (j - 1)
          rw [Nat.cast_sub hj1, Nat.cast_one] at h
          exact h
        rw [hz, natDegree_zero] at hd
        omega
    have hdiff : (C (φ (m + 1) - v) + C (ψ (m + 1) - u) * X) * sm = 0 := by
      have hφ'm : φ' (m + 1) = v := hφ'_tail (m + 1) hi
      rw [hφ'm] at h1
      simp only [map_sub]
      have h1' : ((1 - X ^ 2) * derivative sm + (C (φ (m + 1)) + C (ψ (m + 1)) * X) * sm) -
          ((1 - X ^ 2) * derivative sm + (C v + C u * X) * sm) = 0 := sub_eq_zero.mpr h1
      calc (C (φ (m + 1)) - C v + (C (ψ (m + 1)) - C u) * X) * sm
          = ((1 - X ^ 2) * derivative sm + (C (φ (m + 1)) + C (ψ (m + 1)) * X) * sm) -
              ((1 - X ^ 2) * derivative sm + (C v + C u * X) * sm) := by ring
        _ = 0 := h1'
    have hlin0 : C (φ (m + 1) - v) + C (ψ (m + 1) - u) * X = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hsm_ne
    have hc0 : φ (m + 1) - v = 0 := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hlin0
      simpa [coeff_X] using this
    have hc1 : ψ (m + 1) - u = 0 := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hlin0
      simpa [coeff_X] using this
    exact ⟨sub_eq_zero.mp hc1, sub_eq_zero.mp hc0⟩

/-- **Repaired Lemma 4.5** (`\label{eqp}`, with `γ_K ≠ 0`): assuming `u ∉ ℕ`, `γ_K ≠ 0` holds in
addition to the splitting linear-combination representation if and only if the matching initial
sequence `φ'` further satisfies `φ' i ≠ v` for all `1 ≤ i ≤ K`. -/
theorem gkpSeq_eventually_const_iff_linear_comb_repaired {K : ℕ} {u v : ℝ}
    (hu : ∀ m : ℕ, u ≠ (m : ℝ)) (φ ψ : ℕ → ℝ) :
    ((∀ i ≥ K + 1, ψ i = u ∧ φ i = v) ∧
      ∃ φ' : ℕ → ℝ, (∀ i ∈ Icc 1 K, φ' i ≠ v) ∧
        gkpSeq φ ψ K = gkpSeq φ' (fun _ ↦ u) K) ↔
      ∃ γ : ℕ → ℝ, γ 0 = 1 ∧ γ K ≠ 0 ∧
        (∀ n ≥ K, gkpSeq φ ψ n =
          ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j)) ∧
        (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits := by
  constructor
  · rintro ⟨htail, φ', hφ'_ne, hK_eq⟩
    let φ'' : ℕ → ℝ := fun i ↦ if i ≤ K then φ' i else v
    have hφ''_tail : ∀ i ≥ K + 1, φ'' i = v := fun i hi ↦ ite_eq_right_iff.mpr (by omega)
    have hK_eq'' : gkpSeq φ ψ K = gkpSeq φ'' (fun _ ↦ u) K := by
      rw [hK_eq]
      have hlt : ∀ m ≤ K, gkpSeq φ' (fun _ ↦ u) m = gkpSeq φ'' (fun _ ↦ u) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => simp [gkpSeq_succ, ih (by omega), φ'', show m + 1 ≤ K by omega]
      exact hlt K le_rfl
    have hsn_eq : ∀ n ≥ K, gkpSeq φ ψ n = gkpSeq φ'' (fun _ ↦ u) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hK_eq''
      | succ m hm ih =>
        obtain ⟨hψm, hφm⟩ := htail (m + 1) (by omega)
        simp [gkpSeq_succ, ih, hψm, hφm, hφ''_tail (m + 1) (by omega)]
    obtain ⟨hγ0, hγK, hlin, hsp⟩ :=
      gkpSeq_linear_comb_of_eventually_const (K := K) (u := u) (v := v)
        (φ := φ'') (ψ := fun _ ↦ u) (fun _ _ ↦ rfl) hφ''_tail
    have hγK_ne : elemSymmSeq (fun i ↦ φ'' i - v) K K ≠ 0 := by
      rw [hγK, prod_ne_zero_iff]
      intro i hi
      have hmem := mem_Icc.mp hi
      simp only [φ'', hmem.2, ↓reduceIte]
      exact sub_ne_zero.mpr (hφ'_ne i hi)
    exact ⟨_, hγ0, hγK_ne, fun n hn ↦ (hsn_eq n hn).trans (hlin n hn), hsp⟩
  · rintro ⟨γ, hγ0, hγK, hlin, hsp⟩
    obtain ⟨htail, φ', hK_eq⟩ :=
      (gkpSeq_eventually_const_iff_linear_comb hu φ ψ).mpr ⟨γ, hγ0, hlin, hsp⟩
    refine ⟨htail, φ', ?_, hK_eq⟩
    let φ'' : ℕ → ℝ := fun i ↦ if i ≤ K then φ' i else v
    have hφ''_tail : ∀ i ≥ K + 1, φ'' i = v := fun i hi ↦ ite_eq_right_iff.mpr (by omega)
    have hK_eq'' : gkpSeq φ ψ K = gkpSeq φ'' (fun _ ↦ u) K := by
      rw [hK_eq]
      have hlt : ∀ m ≤ K, gkpSeq φ' (fun _ ↦ u) m = gkpSeq φ'' (fun _ ↦ u) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => simp [gkpSeq_succ, ih (by omega), φ'', show m + 1 ≤ K by omega]
      exact hlt K le_rfl
    have hsn_eq : ∀ n ≥ K, gkpSeq φ ψ n = gkpSeq φ'' (fun _ ↦ u) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hK_eq''
      | succ m hm ih =>
        obtain ⟨hψm, hφm⟩ := htail (m + 1) (by omega)
        simp [gkpSeq_succ, ih, hψm, hφm, hφ''_tail (m + 1) (by omega)]
    obtain ⟨hγ'0, hγ'K, hlin', _⟩ :=
      gkpSeq_linear_comb_of_eventually_const (K := K) (u := u) (v := v)
        (φ := φ'') (ψ := fun _ ↦ u) (fun _ _ ↦ rfl) hφ''_tail
    set γ' : ℕ → ℝ := elemSymmSeq (fun i ↦ φ'' i - v) K
    have hsum_eq : ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j) =
        ∑ j ∈ range (K + 1), C (γ' j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j) := by
      rw [← hlin K le_rfl, hsn_eq K le_rfl, hlin' K le_rfl]
    -- Show `γ j = γ' j` for all `j ≤ K` by strong induction on `j` using degree `K - j`
    have hγ_eq : ∀ j ≤ K, γ j = γ' j := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hjK
        have hj_lt : ∀ r < j, γ r = γ' r := fun r hr ↦ ih r hr (by omega)
        have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (K - j)) hsum_eq
        change (Polynomial.lcoeff ℝ (K - j))
          (∑ r ∈ range (K + 1), C (γ r) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)) =
          (Polynomial.lcoeff ℝ (K - j))
          (∑ r ∈ range (K + 1), C (γ' r) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)) at hcoeff
        simp only [map_sum, lcoeff_apply, coeff_C_mul] at hcoeff
        have hsplit_sum : ∀ c : ℕ → ℝ,
            ∑ r ∈ range (K + 1),
              c r * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)).coeff (K - j) =
              (∑ r ∈ range j,
                c r * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)).coeff (K - j)) +
              c j * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).leadingCoeff := by
          intro c
          have hsub : range (j + 1) ⊆ range (K + 1) := range_mono (by omega)
          rw [← sum_subset hsub (fun r hr hr_not ↦ by
            have hr_gt : j + 1 ≤ r := not_lt.mp fun hlt ↦ hr_not (mem_range.mpr hlt)
            have hr_le : r ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hr)
            rw [coeff_eq_zero_of_natDegree_lt
              (by rw [natDegree_gkpSeq_const_of_ne_nat (v := v) hu (K - r)]; omega), mul_zero]),
            sum_range_succ]
          congr 1
          change c j * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).coeff (K - j) =
            c j * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).coeff
              (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).natDegree
          rw [natDegree_gkpSeq_const_of_ne_nat (v := v) hu (K - j)]
        rw [hsplit_sum γ, hsplit_sum γ'] at hcoeff
        have hpref : ∑ r ∈ range j,
            γ r * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)).coeff (K - j) =
            ∑ r ∈ range j,
              γ' r * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - r)).coeff (K - j) :=
          sum_congr rfl fun r hr ↦ by rw [hj_lt r (mem_range.mp hr)]
        rw [hpref] at hcoeff
        have hmul_eq : γ j * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).leadingCoeff =
            γ' j * (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (K - j)).leadingCoeff := by
          linarith
        exact mul_right_cancel₀
          (leadingCoeff_ne_zero.mpr (gkpSeq_const_ne_zero_of_ne_nat (v := v) hu (K - j)))
          hmul_eq
    have hγ'K_ne : γ' K ≠ 0 := by rwa [← hγ_eq K le_rfl]
    rw [hγ'K] at hγ'K_ne
    intro i hi
    have hmem := mem_Icc.mp hi
    have hfac := (prod_ne_zero_iff.mp hγ'K_ne) i hi
    simp only [φ'', hmem.2, ↓reduceIte] at hfac
    exact sub_ne_zero.mp hfac

/-- **Lemma 4.5** (`\label{eqp}`) specialized to the Section 4 standing hypothesis `ψ_i = u` for
all `i ≥ 1`: assuming `u ∉ ℕ`, `(∀ i ≥ K + 1, φ i = v) ∧ (∀ i ∈ Icc 1 K, φ i ≠ v)` holds if and
only if there exist `γ_0, ..., γ_K` with `γ_0 = 1`, `γ_K ≠ 0`, `∑_{j=0}^K γ_j X^{K-j}` splitting
over `ℝ`, and `s_n^{φ, u} = ∑_{j=0}^K γ_j s_{n-j}^{v, u}` for all `n ≥ K`. -/
theorem gkpSeq_const_psi_eventually_const_iff_linear_comb {K : ℕ} {u v : ℝ}
    (hu : ∀ m : ℕ, u ≠ (m : ℝ)) {φ ψ : ℕ → ℝ} (hψ : ∀ i ≥ 1, ψ i = u) :
    ((∀ i ≥ K + 1, φ i = v) ∧ (∀ i ∈ Icc 1 K, φ i ≠ v)) ↔
      ∃ γ : ℕ → ℝ, γ 0 = 1 ∧ γ K ≠ 0 ∧
        (∀ n ≥ K, gkpSeq φ ψ n =
          ∑ j ∈ range (K + 1), C (γ j) * gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n - j)) ∧
        (∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)).Splits := by
  rw [← gkpSeq_eventually_const_iff_linear_comb_repaired hu φ ψ]
  constructor
  · rintro ⟨hφ, hne⟩
    exact ⟨fun i hi ↦ ⟨hψ i (by omega), hφ i hi⟩,
      ⟨φ, hne, by
        have hlt : ∀ m ≤ K, gkpSeq φ ψ m = gkpSeq φ (fun _ ↦ u) m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih => simp [gkpSeq_succ, ih (by omega), hψ (m + 1) (by omega)]
        exact hlt K le_rfl⟩⟩
  · rintro ⟨htail, φ', hφ'_ne, hK_eq⟩
    refine ⟨fun i hi ↦ (htail i hi).2, ?_⟩
    have hK_const : gkpSeq φ ψ K = gkpSeq φ (fun _ ↦ u) K := by
      have hlt : ∀ m ≤ K, gkpSeq φ ψ m = gkpSeq φ (fun _ ↦ u) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => simp [gkpSeq_succ, ih (by omega), hψ (m + 1) (by omega)]
      exact hlt K le_rfl
    rw [hK_const, ← evalGkpZero_prod_X_add_C, ← evalGkpZero_prod_X_add_C] at hK_eq
    have hprod_eq : ∏ k ∈ Icc 1 K, (X + C (φ k)) = ∏ k ∈ Icc 1 K, (X + C (φ' k)) :=
      evalGkpZero_injective_of_ne_nat hu hK_eq
    have hev_neg_v := congrArg (fun p : ℝ[X] ↦ p.eval (-v)) hprod_eq
    simp only [eval_prod, eval_add, eval_X, eval_C] at hev_neg_v
    have hrhs_ne : ∏ k ∈ Icc 1 K, (-v + φ' k) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro k hk
      have := hφ'_ne k hk
      intro h0
      apply this
      linarith
    have hlhs_ne : ∏ k ∈ Icc 1 K, (-v + φ k) ≠ 0 := hev_neg_v ▸ hrhs_ne
    intro k hk
    have := (prod_ne_zero_iff.mp hlhs_ne) k hk
    intro h0
    apply this
    linarith

end EventuallyConstantLemma45

end Papers.arxiv_2607_06578

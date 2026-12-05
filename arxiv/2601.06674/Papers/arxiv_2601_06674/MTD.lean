module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06674.Classification

/-!
# Mixture Transition Distribution (MTD) Models and Essential Irreducibility

This module formalizes Mixture Transition Distribution (MTD) transition kernels and their
associated first-order mixture matrices, following C. Gallesco, C. T. Genovese Huss Oliveira, and
D. Y. Takahashi, *Reduction and classification of higher-order Markov chains*
(`arXiv:2601.06674v2`, Section 5, Remark 2, `main.tex`, lines 414–421).

It proves under standard Lean axioms that:

1. For $\lambda_0 = 0$ with distinct lag-dependent component kernels $p_i$, irreducibility and
   aperiodicity of the mixture matrix $\tilde{P}(a, b) = \sum_{i=1}^m \lambda_i p_i(a, b)$ do not
   imply essential irreducibility of the $m$-th order MTD chain (witnessed on `Fin 3` at order
   $m = 4$ by two disjoint closed deterministic cycles of lengths $6$ and $3$).
2. Essential irreducibility of the $m$-th order MTD chain holds under each of three sharp
   sufficient conditions:
   - positive lag-1 weight $\lambda_1 > 0$ and irreducibility of $\tilde{P}$ (without requiring
     aperiodicity),
   - identical component kernels $p_i = P$ with $P$ irreducible and aperiodic (the finite-order
     imitation model), or
   - positive baseline weight $\lambda_0 > 0$.

## Main definitions

* `Papers.arxiv_2601_06674.mtdKernel`: $m$-th order MTD transition kernel
  $p(x, a) = \lambda_0 p_0(a) + \sum_{i=1}^m \lambda_i p_i(x_{m+1-i}, a)$.
* `Papers.arxiv_2601_06674.mtdMixtureMatrix`: associated first-order mixture matrix
  $\tilde{P}(a, b) = \sum_{i=1}^m \lambda_i p_i(a, b)$.
* `Papers.arxiv_2601_06674.mtdCounterexampleLam`,
  `Papers.arxiv_2601_06674.mtdCounterexampleStep`,
  `Papers.arxiv_2601_06674.mtdCounterexampleKernel`: order-$4$ MTD model on `Fin 3` with
  $\lambda_0 = 0$ whose mixture matrix is irreducible and aperiodic while its reduced chain has
  two disjoint closed classes.

## Main results

* `Papers.arxiv_2601_06674.isOrderMarkovKernel_mtdKernel`,
  `Papers.arxiv_2601_06674.mtdMixtureMatrix_mem_rowStochastic`: stochasticity of MTD kernels and
  mixture matrices.
* `Papers.arxiv_2601_06674.isIrreducible_mtdMixtureMatrix_counterexample`,
  `Papers.arxiv_2601_06674.boolStatePeriod_mtdMixtureMatrix_counterexample`,
  `Papers.arxiv_2601_06674.not_isEssentiallyIrreducibleOrder_mtdCounterexampleKernel`,
  `Papers.arxiv_2601_06674.not_forall_isEssentiallyIrreducibleOrder_mtdKernel`: counterexample and
  universal negation showing that the $\lambda_0 = 0$ criterion in Remark 2 fails when component
  kernels vary across lags.
* `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_lag_one_pos`: sharp repair
  under positive lag-1 weight $\lambda_1 > 0$ and irreducible $\tilde{P}$.
* `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_const_kernel`: sharp repair
  for identical component kernels $p_i = P$ when $P$ is irreducible and aperiodic.
* `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_noise_pos`: essential
  irreducibility whenever the independent noise weight $\lambda_0$ is strictly positive.

## Source correspondence

* `main.tex` Section 5, Remark 2 (lines 414–421):
  `Papers.arxiv_2601_06674.mtdKernel`, `Papers.arxiv_2601_06674.mtdMixtureMatrix`,
  `Papers.arxiv_2601_06674.not_forall_isEssentiallyIrreducibleOrder_mtdKernel`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_lag_one_pos`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_const_kernel`, and
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_noise_pos`.
-/

public section

namespace Papers.arxiv_2601_06674

open Filter
open scoped Matrix Papers.arxiv_2601_06674

/-! ### MTD Transition Kernel and Mixture Matrix -/

section MTDDefs

/-- The $m$-th order Mixture Transition Distribution (MTD) kernel
$p(x, a) = \lambda_0 p_0(a) + \sum_{i=1}^m \lambda_i p_i(x_{m+1-i}, a)$ on an alphabet `A`,
indexed with $0$-based lag offset `i : Fin m` corresponding to lag `i.1 + 1`. -/
def mtdKernel {A : Type*} {m : ℕ} (lam0 : ℝ) (p0 : A → ℝ)
    (lam : Fin m → ℝ) (q : Fin m → Matrix A A ℝ) (x : Fin m → A) (a : A) : ℝ :=
  lam0 * p0 a + ∑ i : Fin m, lam i * q i (x ⟨m - 1 - i.1, by omega⟩) a

/-- Unfolding formula for `mtdKernel`. -/
theorem mtdKernel_def {A : Type*} {m : ℕ} (lam0 : ℝ) (p0 : A → ℝ)
    (lam : Fin m → ℝ) (q : Fin m → Matrix A A ℝ) (x : Fin m → A) (a : A) :
    mtdKernel lam0 p0 lam q x a =
      lam0 * p0 a + ∑ i : Fin m, lam i * q i (x ⟨m - 1 - i.1, by omega⟩) a := by
  unfold mtdKernel; rfl

/-- The first-order mixture matrix $\tilde{P}(a, b) = \sum_{i=1}^m \lambda_i p_i(a, b)$ associated
with an MTD model. -/
def mtdMixtureMatrix {A : Type*} {m : ℕ} (lam : Fin m → ℝ) (q : Fin m → Matrix A A ℝ) :
    Matrix A A ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin m, lam i * q i a b

/-- Entrywise evaluation of `mtdMixtureMatrix`. -/
@[simp]
theorem mtdMixtureMatrix_apply {A : Type*} {m : ℕ} (lam : Fin m → ℝ)
    (q : Fin m → Matrix A A ℝ) (a b : A) :
    mtdMixtureMatrix lam q a b = ∑ i : Fin m, lam i * q i a b := by
  unfold mtdMixtureMatrix; rfl

/-- Any MTD model with nonnegative weights summing to `1`, a probability distribution `p0` on `A`,
and row-stochastic component matrices `q i` defines a valid $m$-th order Markov transition kernel.
-/
theorem isOrderMarkovKernel_mtdKernel {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {lam0 : ℝ} {p0 : A → ℝ} {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ}
    (hlam0 : 0 ≤ lam0) (hlam : ∀ i, 0 ≤ lam i) (hsum : lam0 + ∑ i, lam i = 1)
    (hp0_nn : ∀ a, 0 ≤ p0 a) (hp0_sum : ∑ a, p0 a = 1)
    (hq : ∀ i, q i ∈ Matrix.rowStochastic ℝ A) :
    IsOrderMarkovKernel (mtdKernel lam0 p0 lam q) := by
  rw [isOrderMarkovKernel_def]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rw [mtdKernel_def]
    exact add_nonneg (mul_nonneg hlam0 (hp0_nn a))
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam i) (Matrix.nonneg_of_mem_rowStochastic (hq i)))
  · simp_rw [mtdKernel_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp0_sum, mul_one, Finset.sum_comm]
    have hinner :
        ∑ i : Fin m, ∑ a : A, lam i * q i (x ⟨m - 1 - i.1, by omega⟩) a = ∑ i : Fin m, lam i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (hq i), mul_one]
    rw [hinner, hsum]

/-- When nonnegative weights `lam` sum to `1` and each `q i` is row-stochastic, the mixture matrix
`mtdMixtureMatrix lam q` is row-stochastic. -/
theorem mtdMixtureMatrix_mem_rowStochastic {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hq : ∀ i, q i ∈ Matrix.rowStochastic ℝ A) :
    mtdMixtureMatrix lam q ∈ Matrix.rowStochastic ℝ A := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [mtdMixtureMatrix_apply]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlam i) (Matrix.nonneg_of_mem_rowStochastic (hq i))
  · simp_rw [mtdMixtureMatrix_apply]
    rw [Finset.sum_comm]
    have hinner : ∑ i : Fin m, ∑ b : A, lam i * q i a b = ∑ i : Fin m, lam i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (hq i), mul_one]
    rw [hinner, hsum]

end MTDDefs

/-! ### Counterexample to the Literal $\lambda_0 = 0$ Remark with Distinct Component Kernels -/

section Counterexample

/-- Mixture weights $(\lambda_1, \lambda_2, \lambda_3, \lambda_4) = (0, 1/2, 0, 1/2)$ for the
order-$4$ MTD counterexample on `Fin 3`. -/
noncomputable def mtdCounterexampleLam : Fin 4 → ℝ :=
  ![0, 1 / 2, 0, 1 / 2]

/-- Unfolding equation for `mtdCounterexampleLam`. -/
theorem mtdCounterexampleLam_def :
    mtdCounterexampleLam = ![0, 1 / 2, 0, 1 / 2] := by
  unfold mtdCounterexampleLam; rfl

/-- Every weight in `mtdCounterexampleLam` is nonnegative. -/
theorem mtdCounterexampleLam_nonneg (i : Fin 4) : 0 ≤ mtdCounterexampleLam i := by
  fin_cases i
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1 / 2; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1 / 2; norm_num

/-- The weights in `mtdCounterexampleLam` sum to `1`. -/
theorem sum_mtdCounterexampleLam : ∑ i : Fin 4, mtdCounterexampleLam i = 1 := by
  rw [Fin.sum_univ_four]
  change (0 : ℝ) + 1 / 2 + 0 + 1 / 2 = 1
  norm_num

/-- Component stochastic matrices on `Fin 3` for the order-$4$ MTD counterexample: `q 1` is the
shift $a \mapsto a + 1$, `q 3` is the shift $a \mapsto a + 2$, and `q 0 = q 2 = 1`. -/
def mtdCounterexampleStep : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | 1 => Matrix.of fun a b ↦ if b = a + 1 then 1 else 0
  | 2 => 1
  | 3 => Matrix.of fun a b ↦ if b = a + 2 then 1 else 0

/-- Unfolding equation for `mtdCounterexampleStep`. -/
theorem mtdCounterexampleStep_def (i : Fin 4) :
    mtdCounterexampleStep i =
      match i with
      | 0 => 1
      | 1 => Matrix.of fun a b ↦ if b = a + 1 then 1 else 0
      | 2 => 1
      | 3 => Matrix.of fun a b ↦ if b = a + 2 then 1 else 0 := by
  fin_cases i <;> rfl

private lemma fin3ShiftMatrix_mem_rowStochastic (k : Fin 3) :
    (Matrix.of fun a b : Fin 3 ↦ if b = a + k then (1 : ℝ) else 0) ∈
      Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun a b ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun a ↦ by simp⟩

/-- Every component matrix in `mtdCounterexampleStep` is row-stochastic. -/
theorem mtdCounterexampleStep_mem_rowStochastic (i : Fin 4) :
    mtdCounterexampleStep i ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  fin_cases i
  · exact one_mem _
  · exact fin3ShiftMatrix_mem_rowStochastic 1
  · exact one_mem _
  · exact fin3ShiftMatrix_mem_rowStochastic 2

/-- Order-$4$ MTD transition kernel on `Fin 3` with $\lambda_0 = 0$, weights
`mtdCounterexampleLam`, and lag kernels `mtdCounterexampleStep`. -/
noncomputable def mtdCounterexampleKernel : (Fin 4 → Fin 3) → Fin 3 → ℝ :=
  mtdKernel 0 (fun a ↦ if a = 0 then 1 else 0) mtdCounterexampleLam mtdCounterexampleStep

/-- Unfolding equation for `mtdCounterexampleKernel`. -/
theorem mtdCounterexampleKernel_def :
    mtdCounterexampleKernel =
      mtdKernel 0 (fun a ↦ if a = 0 then 1 else 0) mtdCounterexampleLam mtdCounterexampleStep := by
  unfold mtdCounterexampleKernel; rfl

/-- `mtdCounterexampleKernel` is a valid $4$-th order Markov transition kernel on `Fin 3`. -/
theorem isOrderMarkovKernel_mtdCounterexampleKernel :
    IsOrderMarkovKernel mtdCounterexampleKernel := by
  rw [mtdCounterexampleKernel_def]
  exact isOrderMarkovKernel_mtdKernel le_rfl mtdCounterexampleLam_nonneg
    (by rw [zero_add, sum_mtdCounterexampleLam]) (fun a ↦ by split_ifs <;> norm_num) (by simp)
    mtdCounterexampleStep_mem_rowStochastic

private lemma mtdMixtureMatrix_counterexample_apply (a b : Fin 3) :
    mtdMixtureMatrix mtdCounterexampleLam mtdCounterexampleStep a b =
      if a = b then 0 else 1 / 2 := by
  rw [mtdMixtureMatrix_apply, Fin.sum_univ_four]
  change (0 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b +
    (1 / 2) * (if b = a + 1 then 1 else 0) +
    0 * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b +
    (1 / 2) * (if b = a + 2 then 1 else 0) = if a = b then 0 else 1 / 2
  by_cases hab : a = b
  · subst hab
    have h1 : a ≠ a + 1 := by fin_cases a <;> decide
    have h2 : a ≠ a + 2 := by fin_cases a <;> decide
    simp [h1, h2]
  · have hcases : (b = a + 1 ∧ b ≠ a + 2) ∨ (b ≠ a + 1 ∧ b = a + 2) := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private lemma boolSupport_mtdMixtureMatrix_counterexample_eq_one_iff (a b : Fin 3) :
    boolSupport (mtdMixtureMatrix mtdCounterexampleLam mtdCounterexampleStep) a b = 1 ↔ a ≠ b := by
  rw [boolSupport_eq_one_iff, mtdMixtureMatrix_counterexample_apply]
  split_ifs with h
  · simp [h]
  · norm_num [h]

/-- The first-order mixture matrix of the counterexample MTD model is irreducible. -/
theorem isIrreducible_mtdMixtureMatrix_counterexample :
    (mtdMixtureMatrix mtdCounterexampleLam mtdCounterexampleStep).IsIrreducible := by
  have hP := mtdMixtureMatrix_mem_rowStochastic mtdCounterexampleLam_nonneg
    sum_mtdCounterexampleLam mtdCounterexampleStep_mem_rowStochastic
  rw [isIrreducible_iff_forall_boolReaches hP]
  intro a b
  by_cases hab : a = b
  · exact hab ▸ BoolReaches.refl a
  · exact boolReaches_of_eq_one
      ((boolSupport_mtdMixtureMatrix_counterexample_eq_one_iff a b).mpr hab)

/-- Every state has period `1` (aperiodicity) in the mixture matrix of the counterexample MTD model.
-/
theorem boolStatePeriod_mtdMixtureMatrix_counterexample (a : Fin 3) :
    boolStatePeriod (boolSupport (mtdMixtureMatrix mtdCounterexampleLam mtdCounterexampleStep)) a =
      1 := by
  let B := boolSupport (mtdMixtureMatrix mtdCounterexampleLam mtdCounterexampleStep)
  have hstep : ∀ x y : Fin 3, x ≠ y → B x y = 1 := fun x y hxy ↦
    (boolSupport_mtdMixtureMatrix_counterexample_eq_one_iff x y).mpr hxy
  have hne1 : a ≠ a + 1 := by fin_cases a <;> decide
  have hne2 : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have hne3 : a + 2 ≠ a := by fin_cases a <;> decide
  have hret2 : 2 ∈ boolReturnLengths B a := (mem_boolReturnLengths_iff B a 2).mpr ⟨by omega, by
    change (B ^ (1 + 1)) a a = 1
    rw [bool_pow_add_apply_eq_one_iff B 1 1 a a, pow_one]
    exact ⟨a + 1, hstep a (a + 1) hne1, hstep (a + 1) a hne1.symm⟩⟩
  have hret3 : 3 ∈ boolReturnLengths B a := (mem_boolReturnLengths_iff B a 3).mpr ⟨by omega, by
    change (B ^ (2 + 1)) a a = 1
    rw [bool_pow_add_apply_eq_one_iff B 2 1 a a, pow_one]
    refine ⟨a + 2, ?_, hstep (a + 2) a hne3⟩
    change (B ^ (1 + 1)) a (a + 2) = 1
    rw [bool_pow_add_apply_eq_one_iff B 1 1 a (a + 2), pow_one]
    exact ⟨a + 1, hstep a (a + 1) hne1, hstep (a + 1) (a + 2) hne2⟩⟩
  have hdvd : boolStatePeriod B a ∣ Nat.gcd 2 3 := Nat.dvd_gcd
    (boolStatePeriod_dvd_of_mem_boolReturnLengths hret2)
    (boolStatePeriod_dvd_of_mem_boolReturnLengths hret3)
  rw [show Nat.gcd 2 3 = 1 by decide] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

private lemma mtdCounterexampleKernel_pos_iff (x : Fin 4 → Fin 3) (a : Fin 3) :
    0 < mtdCounterexampleKernel x a ↔ a = x 2 + 1 ∨ a = x 0 + 2 := by
  have hval : mtdCounterexampleKernel x a =
      (1 / 2 : ℝ) * (if a = x 2 + 1 then 1 else 0) +
        (1 / 2 : ℝ) * (if a = x 0 + 2 then 1 else 0) := by
    rw [mtdCounterexampleKernel_def, mtdKernel_def, Fin.sum_univ_four]
    change (0 : ℝ) * _ +
      ((0 : ℝ) * _ + (1 / 2) * (if a = x 2 + 1 then 1 else 0) +
        (0 : ℝ) * _ + (1 / 2) * (if a = x 0 + 2 then 1 else 0)) = _
    ring
  rw [hval]
  by_cases h1 : a = x 2 + 1
  · by_cases h2 : a = x 0 + 2
    · rw [ite_eq_left h1, ite_eq_left h2]; simp [h1]
    · rw [ite_eq_left h1, ite_eq_right h2]; simp [h1]
  · by_cases h2 : a = x 0 + 2
    · rw [ite_eq_right h1, ite_eq_left h2]; simp [h2]
    · rw [ite_eq_right h1, ite_eq_right h2]; simp [h1, h2]

private lemma shiftAppend_fin4_eq (a b c d e : Fin 3) :
    shiftAppend ![a, b, c, d] e = ![b, c, d, e] := by
  funext j
  fin_cases j
  · exact shiftAppend_apply_lt ![a, b, c, d] e 0 (by decide)
  · exact shiftAppend_apply_lt ![a, b, c, d] e 1 (by decide)
  · exact shiftAppend_apply_lt ![a, b, c, d] e 2 (by decide)
  · exact shiftAppend_apply_last (by decide : 1 ≤ 4) ![a, b, c, d] e

/-- The reduced $4$-th order Markov chain of `mtdCounterexampleKernel` is not essentially
irreducible, as it traps two disjoint deterministic cycles of lengths `6` and `3`. -/
theorem not_isEssentiallyIrreducibleOrder_mtdCounterexampleKernel :
    ¬ IsEssentiallyIrreducibleOrder mtdCounterexampleKernel := by
  let B := boolSupport (reducedMatrix mtdCounterexampleKernel)
  let C1 : Set (Fin 4 → Fin 3) :=
    {![0, 0, 1, 1], ![0, 1, 1, 2], ![1, 1, 2, 2], ![1, 2, 2, 0], ![2, 2, 0, 0], ![2, 0, 0, 1]}
  let C2 : Set (Fin 4 → Fin 3) :=
    {![0, 2, 1, 0], ![2, 1, 0, 2], ![1, 0, 2, 1]}
  have hstep_mem : ∀ x y : Fin 4 → Fin 3, B x y = 1 →
      ∃ a : Fin 3, shiftAppend x a = y ∧ (a = x 2 + 1 ∨ a = x 0 + 2) := by
    intro x y hxy
    rw [boolSupport_eq_one_iff,
      reducedMatrix_pos_iff (by decide : 1 ≤ 4) isOrderMarkovKernel_mtdCounterexampleKernel.nonneg]
      at hxy
    obtain ⟨a, ha_sh, ha_pos⟩ := hxy
    exact ⟨a, ha_sh, (mtdCounterexampleKernel_pos_iff x a).mp ha_pos⟩
  have hC1_closed : IsBoolClosedSet B C1 := by
    rw [isBoolClosedSet_iff_one_step]
    intro x hx y hy
    by_contra hne
    obtain ⟨a, rfl, ha⟩ := hstep_mem x y (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    apply hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have ha' : a = 2 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
    · have ha' : a = 2 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
    · have ha' : a = 0 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
    · have ha' : a = 0 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
    · have ha' : a = 1 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
    · have ha' : a = 1 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C1]
  have hC2_closed : IsBoolClosedSet B C2 := by
    rw [isBoolClosedSet_iff_one_step]
    intro x hx y hy
    by_contra hne
    obtain ⟨a, rfl, ha⟩ := hstep_mem x y (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    apply hy
    rcases hx with rfl | rfl | rfl
    · have ha' : a = 2 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C2]
    · have ha' : a = 1 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C2]
    · have ha' : a = 0 := ha.elim (·.trans (by decide)) (·.trans (by decide))
      rw [ha', shiftAppend_fin4_eq]; simp [C2]
  have hdisj : Disjoint C1 C2 := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 : x 0 = x 1 ∨ x 1 = x 2 := by
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : x 0 ≠ x 1 ∧ x 1 ≠ x 2 := by
      rcases hx2 with rfl | rfl | rfl <;> decide
    exact h1.elim h2.1 h2.2
  intro hEss
  obtain ⟨R, -, hR_uniq⟩ := (isEssentiallyIrreducibleOrder_def mtdCounterexampleKernel).mp hEss
  obtain ⟨R₁, hR₁, y₁, hy₁R₁, hx₁y₁⟩ :=
    exists_boolReaches_isBoolClosedClass B (![0, 0, 1, 1] : Fin 4 → Fin 3)
  obtain ⟨R₂, hR₂, y₂, hy₂R₂, hx₂y₂⟩ :=
    exists_boolReaches_isBoolClosedClass B (![0, 2, 1, 0] : Fin 4 → Fin 3)
  have hy₁C1 : y₁ ∈ C1 :=
    (isBoolClosedSet_iff_forall_reaches B C1).mp hC1_closed _ (by simp [C1]) y₁ hx₁y₁
  have hy₂C2 : y₂ ∈ C2 :=
    (isBoolClosedSet_iff_forall_reaches B C2).mp hC2_closed _ (by simp [C2]) y₂ hx₂y₂
  have hR₁₂ : R₁ = R₂ := (hR_uniq R₁ hR₁).trans (hR_uniq R₂ hR₂).symm
  have hreach12 : BoolReaches B y₁ y₂ :=
    ((boolCommunicates_iff B y₁ y₂).mp (hR₁.boolCommunicates_of_mem hy₁R₁ (hR₁₂ ▸ hy₂R₂))).1
  exact Set.disjoint_left.mp hdisj
    ((isBoolClosedSet_iff_forall_reaches B C1).mp hC1_closed y₁ hy₁C1 y₂ hreach12) hy₂C2

/-- Universal negation of the literal $\lambda_0 = 0$ Remark 2 criterion: irreducibility and
aperiodicity of the mixture matrix $\tilde{P}$ do not in general imply essential irreducibility of
an $m$-th order MTD model when component kernels vary across lags. -/
theorem not_forall_isEssentiallyIrreducibleOrder_mtdKernel :
    ¬ ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ}
        {p0 : A → ℝ} {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ},
        1 ≤ m →
        (∀ a, 0 ≤ p0 a) →
        (∑ a, p0 a = 1) →
        (∀ i, 0 ≤ lam i) →
        (∑ i, lam i = 1) →
        (∀ i, q i ∈ Matrix.rowStochastic ℝ A) →
        (mtdMixtureMatrix lam q).IsIrreducible →
        (∀ a, boolStatePeriod (boolSupport (mtdMixtureMatrix lam q)) a = 1) →
        IsEssentiallyIrreducibleOrder (mtdKernel 0 p0 lam q) := by
  intro hall
  have hEss := hall (m := 4) (p0 := fun a : Fin 3 ↦ if a = 0 then 1 else 0)
    (lam := mtdCounterexampleLam) (q := mtdCounterexampleStep)
    (by decide) (fun a ↦ by split_ifs <;> norm_num) (by simp)
    mtdCounterexampleLam_nonneg sum_mtdCounterexampleLam mtdCounterexampleStep_mem_rowStochastic
    isIrreducible_mtdMixtureMatrix_counterexample boolStatePeriod_mtdMixtureMatrix_counterexample
  exact not_isEssentiallyIrreducibleOrder_mtdCounterexampleKernel
    (mtdCounterexampleKernel_def.symm ▸ hEss)

end Counterexample

/-! ### Sharp Repairs of Remark 2 -/

section Repairs

private lemma isEssentiallyIrreducibleOrder_of_exists_forall_boolReaches
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} {p : (Fin m → A) → A → ℝ}
    (hw : ∃ w : Fin m → A, ∀ x : Fin m → A, BoolReaches (boolSupport (reducedMatrix p)) x w) :
    IsEssentiallyIrreducibleOrder p := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨C, hC, k, hkC, -⟩ :=
    exists_boolReaches_isBoolClosedClass (boolSupport (reducedMatrix p)) w
  have hwC : w ∈ C := hC.mem_of_boolReaches hkC (hw k)
  rw [isEssentiallyIrreducibleOrder_def]
  refine ⟨C, hC, fun C' hC' ↦ ?_⟩
  obtain ⟨x, hxC'⟩ := hC'.nonempty
  exact (hC'.disjoint_or_eq hC).resolve_left
    (Set.not_disjoint_iff.mpr ⟨w, hC'.mem_of_boolReaches hxC' (hw x), hwC⟩)

private lemma exists_pos_of_mem_rowStochastic {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} (hM : M ∈ Matrix.rowStochastic ℝ A) (a : A) :
    ∃ b : A, 0 < M a b := by
  obtain ⟨b, hb⟩ := (isBoolRowTotal_def _).mp (isBoolRowTotal_boolSupport_of_mem_rowStochastic hM) a
  exact ⟨b, (boolSupport_eq_one_iff M a b).mp hb⟩

private lemma exists_walk_of_bool_pow_eq_one {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E BoolSemifield} {n : ℕ} {i j : E} (h : (B ^ n) i j = 1) :
    ∃ f : ℕ → E, f 0 = i ∧ f n = j ∧ ∀ t < n, B (f t) (f (t + 1)) = 1 := by
  induction n generalizing i j with
  | zero =>
    have hij : i = j := by by_contra hne; simp [hne] at h
    exact ⟨fun _ ↦ i, rfl, hij, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [bool_pow_add_apply_eq_one_iff B k 1 i j, pow_one] at h
    obtain ⟨u, hku, huj⟩ := h
    obtain ⟨f, hf0, hfk, hstep⟩ := ih hku
    refine ⟨fun t ↦ if t ≤ k then f t else j, by simp [hf0], by simp, fun t ht ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · simp only [Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]
      exact hstep t hlt
    · simp [hfk, huj]

private lemma boolReaches_block_of_mtd_steps
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} (hm : 1 ≤ m)
    {p0 : A → ℝ} {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, q i ∈ Matrix.rowStochastic ℝ A)
    (Y : ℕ → A)
    (hstep : ∀ t : ℕ, m ≤ t →
      ∃ i : Fin m, 0 < lam i ∧ 0 < q i (Y (t - (i.1 + 1))) (Y t)) :
    ∀ n : ℕ, BoolReaches (boolSupport (reducedMatrix (mtdKernel 0 p0 lam q)))
      (fun j : Fin m ↦ Y j.1) (fun j : Fin m ↦ Y (n + j.1)) := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.zero_add] using
      BoolReaches.refl (B := boolSupport (reducedMatrix (mtdKernel 0 p0 lam q)))
        (fun j : Fin m ↦ Y j.1)
  | succ k ih =>
    refine ih.trans (boolReaches_of_eq_one ((boolSupport_eq_one_iff _ _ _).mpr ?_))
    have hsh :
        shiftAppend (fun j : Fin m ↦ Y (k + j.1)) (Y (k + m)) =
          (fun j : Fin m ↦ Y (k + 1 + j.1)) := by
      funext j
      by_cases hj : j.1 + 1 < m
      · rw [shiftAppend_apply_lt _ _ j hj]; exact congrArg Y (by dsimp; omega)
      · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), shiftAppend_apply_last hm]
        exact congrArg Y (by dsimp; omega)
    rw [← hsh, reducedMatrix_shiftAppend hm, mtdKernel_def, zero_mul, zero_add]
    obtain ⟨i, hi_lam, hi_q⟩ := hstep (k + m) (by omega)
    have hidx : k + (m - 1 - i.1) = k + m - (i.1 + 1) := by omega
    refine lt_of_lt_of_le (mul_pos hi_lam (hidx.symm ▸ hi_q)) ?_
    exact Finset.single_le_sum
      (f := fun r : Fin m ↦ lam r * q r (Y (k + (m - 1 - r.1))) (Y (k + m)))
      (fun r _ ↦ mul_nonneg (hlam r) (Matrix.nonneg_of_mem_rowStochastic (hq r)))
      (Finset.mem_univ i)

/-- Sharp repair (a) of Remark 2: when $\lambda_0 = 0$ and the lag-$1$ weight $\lambda_1$ is
strictly positive, irreducibility of the mixture matrix $\tilde{P}$ alone (without aperiodicity)
suffices for essential irreducibility of the $m$-th order MTD chain. -/
theorem isEssentiallyIrreducibleOrder_mtdKernel_of_lag_one_pos
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p0 : A → ℝ} {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hlam0_pos : 0 < lam ⟨0, hm⟩)
    (hq : ∀ i, q i ∈ Matrix.rowStochastic ℝ A)
    (hirr : (mtdMixtureMatrix lam q).IsIrreducible) :
    IsEssentiallyIrreducibleOrder (mtdKernel 0 p0 lam q) := by
  classical
  let next : A → A := fun a ↦ Classical.choose (exists_pos_of_mem_rowStochastic (hq ⟨0, hm⟩) a)
  have hnext : ∀ a : A, 0 < q ⟨0, hm⟩ a (next a) :=
    fun a ↦ Classical.choose_spec (exists_pos_of_mem_rowStochastic (hq ⟨0, hm⟩) a)
  let c : A := Classical.arbitrary A
  let w : Fin m → A := fun k ↦ next^[k.1] c
  have hPmix := mtdMixtureMatrix_mem_rowStochastic hlam hsum hq
  refine isEssentiallyIrreducibleOrder_of_exists_forall_boolReaches ⟨w, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := (boolReaches_iff _ _ _).mp
    ((isIrreducible_iff_forall_boolReaches hPmix).mp hirr (x ⟨m - 1, by omega⟩) c)
  obtain ⟨a, ha0, har, hastep⟩ := exists_walk_of_bool_pow_eq_one hr
  have hlag_ex : ∀ s < r, ∃ i : Fin m, 0 < lam i ∧ 0 < q i (a s) (a (s + 1)) := by
    intro s hs
    have hpos : 0 < ∑ i : Fin m, lam i * q i (a s) (a (s + 1)) := by
      simpa only [mtdMixtureMatrix_apply] using (boolSupport_eq_one_iff _ _ _).mp (hastep s hs)
    obtain ⟨i, -, hmul⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hlam i) (Matrix.nonneg_of_mem_rowStochastic (hq i)))).mp hpos
    refine ⟨i, lt_of_le_of_ne (hlam i) fun h0 ↦ hmul.ne' (by simp [← h0]),
      lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic (hq i)) fun h0 ↦
        hmul.ne' (by simp [← h0])⟩
  let j : ℕ → Fin m := fun s ↦ if hs : s < r then Classical.choose (hlag_ex s hs) else ⟨0, hm⟩
  have hj_spec : ∀ s < r, 0 < lam (j s) ∧ 0 < q (j s) (a s) (a (s + 1)) := fun s hs ↦ by
    simpa only [j, hs, ↓reduceDIte] using Classical.choose_spec (hlag_ex s hs)
  let T : ℕ → ℕ := Nat.rec (m - 1) (fun s ts ↦ ts + (j s).1 + 1)
  have hT_zero : T 0 = m - 1 := rfl
  have hT_succ : ∀ s : ℕ, T (s + 1) = T s + (j s).1 + 1 := fun _ ↦ rfl
  have hT_strictMono : StrictMono T := strictMono_nat_of_lt_succ fun s ↦ by rw [hT_succ]; omega
  have hT_ge : ∀ s : ℕ, m - 1 ≤ T s := fun s ↦ by
    simpa only [hT_zero] using hT_strictMono.monotone (Nat.zero_le s)
  let stepY : ℕ → A → A := fun t prev ↦
    if ht : t + 1 < m then x ⟨t + 1, ht⟩
    else if hkey : ∃ s < r, T (s + 1) = t + 1 then a (Classical.choose hkey + 1)
    else @dite _ (T r < t + 1 ∧ t + 1 < T r + m) (Classical.propDecidable _)
      (fun htail ↦ w ⟨t + 1 - T r, by omega⟩) (fun _ ↦ next prev)
  let Y : ℕ → A := Nat.rec (x ⟨0, hm⟩) stepY
  have hY_lt : ∀ (t : ℕ) (ht : t < m), Y t = x ⟨t, ht⟩ := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t' => change stepY t' (Y t') = x ⟨t' + 1, ht⟩; simp only [stepY, ht, ↓reduceDIte]
  have hY_key : ∀ s ≤ r, Y (T s) = a s := by
    intro s hs
    cases s with
    | zero => rw [hT_zero, hY_lt (m - 1) (by omega), ha0]
    | succ s' =>
      have hTs_ge : m ≤ T (s' + 1) := by have := hT_ge s'; rw [hT_succ]; omega
      have hpred : T (s' + 1) = (T (s' + 1) - 1) + 1 := by omega
      have hnot_lt : ¬ (T (s' + 1) - 1 + 1 < m) := by omega
      have hex : ∃ u < r, T (u + 1) = T (s' + 1) - 1 + 1 := ⟨s', by omega, by omega⟩
      have hchoose : Classical.choose hex = s' :=
        Nat.succ_injective
          (hT_strictMono.injective ((Classical.choose_spec hex).2.trans hpred.symm))
      calc
        Y (T (s' + 1)) = stepY (T (s' + 1) - 1) (Y (T (s' + 1) - 1)) := congrArg Y hpred
        _ = a (Classical.choose hex + 1) := by simp only [stepY, hnot_lt, hex, ↓reduceDIte]
        _ = a (s' + 1) := by rw [hchoose]
  have hY_tail : ∀ t : ℕ, (ht : T r < t ∧ t < T r + m) → Y t = w ⟨t - T r, by omega⟩ := by
    intro t ht
    have hTr_ge := hT_ge r
    have hpred : t = (t - 1) + 1 := by omega
    have hnot_lt : ¬ (t - 1 + 1 < m) := by omega
    have hnot_key : ¬ ∃ s < r, T (s + 1) = t - 1 + 1 := by
      rintro ⟨s, hs, hEq⟩; have := hT_strictMono.monotone (show s + 1 ≤ r by omega); omega
    have htail' : T r < t - 1 + 1 ∧ t - 1 + 1 < T r + m := ⟨by omega, by omega⟩
    calc
      Y t = stepY (t - 1) (Y (t - 1)) := congrArg Y hpred
      _ = w ⟨t - 1 + 1 - T r, by omega⟩ := by
        dsimp only [stepY]
        rw [dite_eq_right hnot_lt, dite_eq_right hnot_key, dite_eq_left_of_eq_true (eq_true htail')]
      _ = w ⟨t - T r, by omega⟩ := congrArg w (Fin.ext (by dsimp; omega))
  have hY_block : ∀ k : Fin m, Y (T r + k.1) = w k := by
    intro k
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · rw [hk0, Nat.add_zero, hY_key r le_rfl, har, show k = ⟨0, hm⟩ from Fin.ext hk0]; rfl
    · rw [hY_tail (T r + k.1) ⟨by omega, by omega⟩]
      exact congrArg w (Fin.ext (by dsimp; omega))
  have hY_steps : ∀ t : ℕ, m ≤ t →
      ∃ i : Fin m, 0 < lam i ∧ 0 < q i (Y (t - (i.1 + 1))) (Y t) := by
    intro t ht
    have hpred : t = (t - 1) + 1 := by omega
    have hnot_lt : ¬ (t - 1 + 1 < m) := by omega
    by_cases hkey : ∃ s < r, T (s + 1) = t - 1 + 1
    · let s := Classical.choose hkey
      have hs : s < r := (Classical.choose_spec hkey).1
      have hTs : T (s + 1) = t := (Classical.choose_spec hkey).2.trans hpred.symm
      have hsub : t - ((j s).1 + 1) = T s := by rw [← hTs, hT_succ]; omega
      refine ⟨j s, (hj_spec s hs).1, ?_⟩
      rw [hsub, ← hTs, hY_key s (by omega), hY_key (s + 1) (by omega)]
      exact (hj_spec s hs).2
    · rcases em (T r < t - 1 + 1 ∧ t - 1 + 1 < T r + m) with htail | htail
      · have htail_t : T r < t ∧ t < T r + m := ⟨by omega, by omega⟩
        have hYt : Y t = w ⟨t - T r, by omega⟩ := hY_tail t htail_t
        have hprev : Y (t - 1) = w ⟨t - 1 - T r, by omega⟩ :=
          (congrArg Y (show t - 1 = T r + (t - 1 - T r) by omega)).trans
            (hY_block ⟨t - 1 - T r, by omega⟩)
        refine ⟨⟨0, hm⟩, hlam0_pos, ?_⟩
        rw [show t - ((⟨0, hm⟩ : Fin m).1 + 1) = t - 1 by dsimp, hprev, hYt]
        dsimp only [w]
        rw [show t - T r = (t - 1 - T r) + 1 by omega, Function.iterate_succ_apply']
        exact hnext _
      · have hYt : Y t = next (Y (t - 1)) := by
          calc
            Y t = stepY (t - 1) (Y (t - 1)) := congrArg Y hpred
            _ = next (Y (t - 1)) := by
              dsimp only [stepY]
              rw [dite_eq_right hnot_lt, dite_eq_right hkey,
                dite_eq_right_of_eq_false (eq_false htail)]
        refine ⟨⟨0, hm⟩, hlam0_pos, ?_⟩
        rw [show t - ((⟨0, hm⟩ : Fin m).1 + 1) = t - 1 by dsimp, hYt]
        exact hnext _
  have hreach := boolReaches_block_of_mtd_steps (p0 := p0) hm hlam hq Y hY_steps (T r)
  rwa [show (fun k : Fin m ↦ Y k.1) = x from funext fun k ↦ hY_lt k.1 k.2,
    show (fun k : Fin m ↦ Y (T r + k.1)) = w from funext hY_block] at hreach

/-- Sharp repair (b) of Remark 2: when $\lambda_0 = 0$ and all lag kernels coincide with a single
irreducible and aperiodic row-stochastic matrix $P$, the $m$-th order MTD chain is essentially
irreducible. -/
theorem isEssentiallyIrreducibleOrder_mtdKernel_of_const_kernel
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p0 : A → ℝ} {lam : Fin m → ℝ} {P : Matrix A A ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hP : P ∈ Matrix.rowStochastic ℝ A)
    (hirr : P.IsIrreducible)
    (haper : ∀ a : A, boolStatePeriod (boolSupport P) a = 1) :
    IsEssentiallyIrreducibleOrder (mtdKernel 0 p0 lam (fun _ ↦ P)) := by
  classical
  obtain ⟨i₀, -, hi₀_pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hlam i)).mp
    (by rw [hsum]; exact zero_lt_one)
  let L : ℕ := i₀.1 + 1
  have hL_pos : 0 < L := Nat.succ_pos i₀.1
  have hL_le : L ≤ m := i₀.2
  let s₀ : ℕ := m - L
  have hs₀L : s₀ + L = m := Nat.sub_add_cancel hL_le
  let c : A := Classical.arbitrary A
  let B := boolSupport P
  have hret_ev : ∀ᶠ k in atTop, k ∈ boolReturnLengths B c := by
    have hper : 0 < boolStatePeriod B c := by rw [haper c]; exact Nat.one_pos
    have hev := eventually_mem_boolReturnLengths_of_pos hper
    rw [haper c] at hev
    simpa only [mul_one] using hev
  obtain ⟨K, hK⟩ := eventually_atTop.mp hret_ev
  have hreach_c : ∀ a : A, ∃ d : ℕ, (B ^ d) a c = 1 :=
    fun a ↦ (boolReaches_iff B a c).mp ((isIrreducible_iff_forall_boolReaches hP).mp hirr a c)
  let d : A → ℕ := fun a ↦ Classical.choose (hreach_c a)
  have hd : ∀ a : A, (B ^ d a) a c = 1 := fun a ↦ Classical.choose_spec (hreach_c a)
  let N : ℕ := Finset.univ.sup d + K
  have hpow_c : ∀ a : A, (B ^ N) a c = 1 := fun a ↦ by
    have hda_le : d a ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ a)
    rw [show N = d a + (N - d a) by omega, bool_pow_add_apply_eq_one_iff B (d a) (N - d a) a c]
    exact ⟨c, hd a, ((mem_boolReturnLengths_iff B c _).mp (hK (N - d a) (by omega))).2⟩
  let path : A → ℕ → A := fun a ↦ Classical.choose (exists_walk_of_bool_pow_eq_one (hpow_c a))
  have hpath0 : ∀ a : A, path a 0 = a :=
    fun a ↦ (Classical.choose_spec (exists_walk_of_bool_pow_eq_one (hpow_c a))).1
  have hpathN : ∀ a : A, path a N = c :=
    fun a ↦ (Classical.choose_spec (exists_walk_of_bool_pow_eq_one (hpow_c a))).2.1
  have hpath_step : ∀ (a : A) (s : ℕ), s < N → 0 < P (path a s) (path a (s + 1)) :=
    fun a s hs ↦ (boolSupport_eq_one_iff P _ _).mp
      ((Classical.choose_spec (exists_walk_of_bool_pow_eq_one (hpow_c a))).2.2 s hs)
  let next : A → A := fun a ↦ Classical.choose (exists_pos_of_mem_rowStochastic hP a)
  have hnext : ∀ a : A, 0 < P a (next a) :=
    fun a ↦ Classical.choose_spec (exists_pos_of_mem_rowStochastic hP a)
  let w : Fin m → A := fun k ↦ next^[k.1 / L] c
  refine isEssentiallyIrreducibleOrder_of_exists_forall_boolReaches ⟨w, fun x ↦ ?_⟩
  let Y : ℕ → A := fun t ↦
    if ht : t < m then x ⟨t, ht⟩
    else if t < m + N * L then
      path (x ⟨s₀ + (t - s₀) % L, by have := Nat.mod_lt (t - s₀) hL_pos; omega⟩) ((t - s₀) / L)
    else next^[(t - (s₀ + N * L)) / L] c
  have hY_lt : ∀ (t : ℕ) (ht : t < m), Y t = x ⟨t, ht⟩ := fun t ht ↦ by
    simp only [Y, ht, ↓reduceDIte]
  have hY_mid_c : ∀ t : ℕ, s₀ + N * L ≤ t → t < m + N * L → Y t = c := by
    intro t hlo hhi
    by_cases ht : t < m
    · have hN0 : N = 0 := by
        by_contra hN_ne
        have := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hN_ne)
        omega
      rw [hY_lt t ht, ← hpath0 (x ⟨t, ht⟩), ← hN0, hpathN]
    · simp only [Y, ht, ↓reduceDIte, hhi, ↓reduceIte]
      have hdiv : (t - s₀) / L = N := by
        rw [show t - s₀ = (t - (s₀ + N * L)) + L * N by rw [mul_comm L N]; omega,
          Nat.add_mul_div_left _ _ hL_pos,
          Nat.div_eq_of_lt (by omega : t - (s₀ + N * L) < L), zero_add]
      rw [hdiv, hpathN]
  have hY_steps : ∀ t : ℕ, m ≤ t →
      ∃ i : Fin m, 0 < lam i ∧ 0 < P (Y (t - (i.1 + 1))) (Y t) := by
    intro t ht
    refine ⟨i₀, hi₀_pos, ?_⟩
    change 0 < P (Y (t - L)) (Y t)
    have hnot_m : ¬ t < m := by omega
    by_cases hlt : t < m + N * L
    · have hYt : Y t = path (x ⟨s₀ + (t - s₀) % L, by
          have := Nat.mod_lt (t - s₀) hL_pos; omega⟩) ((t - s₀) / L) := by
        simp only [Y, hnot_m, ↓reduceDIte, hlt, ↓reduceIte]
      have hsub_eq : t - s₀ = (t - L - s₀) + L := by omega
      have hmod : (t - s₀) % L = (t - L - s₀) % L := by rw [hsub_eq, Nat.add_mod_right]
      have hdiv : (t - s₀) / L = (t - L - s₀) / L + 1 := by rw [hsub_eq, Nat.add_div_right _ hL_pos]
      have hq_lt : (t - L - s₀) / L < N := by rw [Nat.div_lt_iff_lt_mul hL_pos]; omega
      have hYprev : Y (t - L) = path (x ⟨s₀ + (t - L - s₀) % L, by
          have := Nat.mod_lt (t - L - s₀) hL_pos; omega⟩) ((t - L - s₀) / L) := by
        by_cases hp_m : t - L < m
        · rw [hY_lt (t - L) hp_m, Nat.div_eq_of_lt (by omega : t - L - s₀ < L), hpath0]
          have hrem : (t - L - s₀) % L = t - L - s₀ := Nat.mod_eq_of_lt (by omega)
          exact congrArg x (Fin.ext (by dsimp; omega))
        · simp only [Y, hp_m, ↓reduceDIte, show t - L < m + N * L by omega, ↓reduceIte]
      rw [hYprev, hYt, show (⟨s₀ + (t - s₀) % L, by
          have := Nat.mod_lt (t - s₀) hL_pos; omega⟩ : Fin m) =
        ⟨s₀ + (t - L - s₀) % L, by have := Nat.mod_lt (t - L - s₀) hL_pos; omega⟩ from
        Fin.ext (by dsimp; exact congrArg (s₀ + ·) hmod), hdiv]
      exact hpath_step _ _ hq_lt
    · have hYt : Y t = next^[(t - (s₀ + N * L)) / L] c := by
        simp only [Y, hnot_m, ↓reduceDIte, hlt, ↓reduceIte]
      have hdiv : (t - (s₀ + N * L)) / L = (t - L - (s₀ + N * L)) / L + 1 := by
        rw [show t - (s₀ + N * L) = (t - L - (s₀ + N * L)) + L by omega,
          Nat.add_div_right _ hL_pos]
      have hYprev : Y (t - L) = next^[(t - L - (s₀ + N * L)) / L] c := by
        by_cases hp_lt : t - L < m + N * L
        · rw [hY_mid_c (t - L) (by omega) hp_lt,
            Nat.div_eq_of_lt (by omega : t - L - (s₀ + N * L) < L)]
          rfl
        · simp only [Y, show ¬ t - L < m by omega, ↓reduceDIte, hp_lt, ↓reduceIte]
      rw [hYprev, hYt, hdiv, Function.iterate_succ_apply']
      exact hnext _
  have hreach := boolReaches_block_of_mtd_steps (p0 := p0) hm hlam (fun _ ↦ hP) Y hY_steps
    (s₀ + N * L)
  have hend : (fun k : Fin m ↦ Y (s₀ + N * L + k.1)) = w := by
    funext k
    by_cases hk : k.1 < L
    · rw [hY_mid_c (s₀ + N * L + k.1) (by omega) (by omega)]
      dsimp only [w]
      rw [Nat.div_eq_of_lt hk]; rfl
    · simp only [Y, show ¬ s₀ + N * L + k.1 < m by omega, ↓reduceDIte,
        show ¬ s₀ + N * L + k.1 < m + N * L by omega, ↓reduceIte, w, Nat.add_sub_cancel_left]
  rwa [show (fun k : Fin m ↦ Y k.1) = x from funext fun k ↦ hY_lt k.1 k.2, hend] at hreach

/-- Sharp repair (c) of Remark 2: whenever the independent noise weight $\lambda_0$ is strictly
positive, the $m$-th order MTD chain is automatically essentially irreducible without any
irreducibility or aperiodicity assumption on the lag matrices `q i`. -/
theorem isEssentiallyIrreducibleOrder_mtdKernel_of_noise_pos
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {lam0 : ℝ} {p0 : A → ℝ} {lam : Fin m → ℝ} {q : Fin m → Matrix A A ℝ}
    (hlam0_pos : 0 < lam0) (hlam : ∀ i, 0 ≤ lam i)
    (hp0_nn : ∀ a, 0 ≤ p0 a) (hp0_sum : ∑ a, p0 a = 1)
    (hq : ∀ i, q i ∈ Matrix.rowStochastic ℝ A) :
    IsEssentiallyIrreducibleOrder (mtdKernel lam0 p0 lam q) := by
  obtain ⟨a₀, -, ha₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ ↦ hp0_nn a)).mp
    (by rw [hp0_sum]; exact zero_lt_one)
  let w : Fin m → A := fun _ ↦ a₀
  refine isEssentiallyIrreducibleOrder_of_exists_forall_boolReaches ⟨w, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hxw : x = w := funext fun j ↦ Fin.elim0 j
    rw [hxw]
    exact BoolReaches.refl w
  · let step : (Fin m → A) → (Fin m → A) := fun y ↦ shiftAppend y a₀
    have hstep_reach : ∀ y : Fin m → A,
        BoolReaches (boolSupport (reducedMatrix (mtdKernel lam0 p0 lam q))) y (step y) := by
      intro y
      refine boolReaches_of_eq_one ((boolSupport_eq_one_iff _ _ _).mpr ?_)
      rw [reducedMatrix_shiftAppend hm, mtdKernel_def]
      exact add_pos_of_pos_of_nonneg (mul_pos hlam0_pos ha₀)
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hlam i) (Matrix.nonneg_of_mem_rowStochastic (hq i)))
    have hiter_reach : ∀ k : ℕ,
        BoolReaches (boolSupport (reducedMatrix (mtdKernel lam0 p0 lam q))) x (step^[k] x) := by
      intro k
      induction k with
      | zero => exact BoolReaches.refl x
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_reach _)
    have hiter_coord : ∀ (k : ℕ) (j : Fin m), m - k ≤ j.1 → step^[k] x j = a₀ := by
      intro k
      induction k with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj
        rw [Function.iterate_succ_apply']
        dsimp only [step]
        by_cases hlt : j.1 + 1 < m
        · rw [shiftAppend_apply_lt _ _ j hlt]; exact ih ⟨j.1 + 1, hlt⟩ (by dsimp; omega)
        · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), shiftAppend_apply_last hm]
    exact (funext fun j ↦ hiter_coord m j (by omega) : step^[m] x = w) ▸ hiter_reach m

end Repairs

end Papers.arxiv_2601_06674

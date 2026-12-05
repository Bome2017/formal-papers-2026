module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# Definitions for the Finite Weighted Discrete $l_2$ Hardy Inequality

This module defines the weighted Cesàro quadratic form, the optimal finite weighted Hardy constant
$d(n, \epsilon)$, the extremal frequency $\alpha(n, \epsilon)$ solving
$\tan(\alpha \ln(n + 1)) + \frac{2\alpha}{1 - \epsilon} = 0$, the extremal kernel $h_\epsilon(x)$,
and the almost-extremal sequence $a_k = \int_k^{k+1} h_\epsilon(x)\,dx$.

## Main declarations

* `Papers.arxiv_2606_09057.weightedHardyLhs`, `Papers.arxiv_2606_09057.weightedHardyRhs`:
  left-hand and right-hand quadratic forms in the finite weighted $l_2$ Hardy inequality.
* `Papers.arxiv_2606_09057.IsWeightedHardyConst`,
  `Papers.arxiv_2606_09057.weightedHardyConst`, `Papers.arxiv_2606_09057.finiteHardyConst`:
  admissible constants and the sharp finite weighted Hardy constant $d(n, \epsilon)$ (with
  $d_n = d(n, 0)$).
* `Papers.arxiv_2606_09057.IsExtremalFreq`, `Papers.arxiv_2606_09057.extremalFreq`:
  the unique root $\alpha \in (\pi / (2\ln(n+1)), \pi / \ln(n+1))$ of
  $\tan(\alpha \ln(n+1)) + 2\alpha/(1-\epsilon) = 0$.
* `Papers.arxiv_2606_09057.extremalKernel`, `Papers.arxiv_2606_09057.extremalSeq`:
  the continuous kernel $h_\epsilon(x)$ and discretized sequence $a_k = \int_k^{k+1} h_\epsilon$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Abstract & Eq. `\eqref{S221}`: `weightedHardyLhs`, `weightedHardyRhs`,
    `IsWeightedHardyConst`, `weightedHardyConst`.
  - Eq. `\eqref{eq16}`: `finiteHardyConst`.
  - Theorem `\ref{th2}` (`\eqref{S20}`, `\eqref{S21}`, `\eqref{S6}`, `\eqref{eq20}`):
    `IsExtremalFreq`, `extremalFreq`, `extremalKernel`, `extremalSeq`.
-/

public section

open Filter Finset Set
open scoped BigOperators

namespace Papers.arxiv_2606_09057

/-- The left-hand side $\sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 k^\epsilon$ of
the finite weighted discrete $l_2$ Hardy inequality. -/
@[expose] noncomputable def weightedHardyLhs (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε

/-- Unfolding lemma for `weightedHardyLhs`. -/
theorem weightedHardyLhs_def (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) :
    weightedHardyLhs n ε a =
      ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε :=
  rfl

/-- The weighted $l_2$ energy $\sum_{k=1}^n a_k^2 k^\epsilon$ on the right-hand side of the
finite weighted discrete $l_2$ Hardy inequality. -/
@[expose] noncomputable def weightedHardyRhs (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 * (k : ℝ) ^ ε

/-- Unfolding lemma for `weightedHardyRhs`. -/
theorem weightedHardyRhs_def (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) :
    weightedHardyRhs n ε a = ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 * (k : ℝ) ^ ε :=
  rfl

/-- `IsWeightedHardyConst n ε C` holds when `C` is a valid constant in the $n$-term
$\epsilon$-weighted discrete $l_2$ Hardy inequality for all real sequences `a : ℕ → ℝ`. -/
def IsWeightedHardyConst (n : ℕ) (ε C : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, weightedHardyLhs n ε a ≤ C * weightedHardyRhs n ε a

/-- Unfolding lemma for `IsWeightedHardyConst`. -/
theorem isWeightedHardyConst_iff (n : ℕ) (ε C : ℝ) :
    IsWeightedHardyConst n ε C ↔
      ∀ a : ℕ → ℝ, weightedHardyLhs n ε a ≤ C * weightedHardyRhs n ε a :=
  Iff.rfl

/-- The optimal constant $d(n, \epsilon)$ in the $n$-term $\epsilon$-weighted discrete $l_2$
Hardy inequality. -/
@[expose] noncomputable def weightedHardyConst (n : ℕ) (ε : ℝ) : ℝ :=
  sInf { C : ℝ | IsWeightedHardyConst n ε C }

/-- Unfolding lemma for `weightedHardyConst`. -/
theorem weightedHardyConst_def (n : ℕ) (ε : ℝ) :
    weightedHardyConst n ε = sInf { C : ℝ | IsWeightedHardyConst n ε C } :=
  rfl

/-- The optimal constant $d_n = d(n, 0)$ in the unweighted finite discrete $l_2$ Hardy
inequality. -/
@[expose] noncomputable def finiteHardyConst (n : ℕ) : ℝ :=
  weightedHardyConst n 0

/-- Unfolding lemma for `finiteHardyConst`. -/
theorem finiteHardyConst_def (n : ℕ) :
    finiteHardyConst n = weightedHardyConst n 0 :=
  rfl

/-- Nonnegativity of the left-hand side `weightedHardyLhs`. -/
theorem weightedHardyLhs_nonneg (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) :
    0 ≤ weightedHardyLhs n ε a := by
  rw [weightedHardyLhs_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) ε)

/-- Nonnegativity of the right-hand side `weightedHardyRhs`. -/
theorem weightedHardyRhs_nonneg (n : ℕ) (ε : ℝ) (a : ℕ → ℝ) :
    0 ≤ weightedHardyRhs n ε a := by
  rw [weightedHardyRhs_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) ε)

/-- Positivity of `weightedHardyRhs` when `1 ≤ n` and `a 1 ≠ 0`. -/
theorem weightedHardyRhs_pos_of_one_ne_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {a : ℕ → ℝ}
    (ha1 : a 1 ≠ 0) : 0 < weightedHardyRhs n ε a := by
  rw [weightedHardyRhs_def]
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hterm : 0 < (a 1) ^ 2 * ((1 : ℕ) : ℝ) ^ ε := by
    simp [sq_pos_iff.mpr ha1]
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun k _ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) ε)) hmem)

/-- The set of admissible weighted Hardy constants is bounded below by `0` when `1 ≤ n`. -/
theorem weightedHardyConst_bddBelow {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    BddBelow { C : ℝ | IsWeightedHardyConst n ε C } := by
  refine ⟨(0 : ℝ), fun C hC ↦ ?_⟩
  have h := hC (fun _ ↦ 1)
  have hlhs : 0 ≤ weightedHardyLhs n ε (fun _ ↦ 1) := weightedHardyLhs_nonneg n ε _
  have hrhs : 0 < weightedHardyRhs n ε (fun _ ↦ 1) :=
    weightedHardyRhs_pos_of_one_ne_zero hn ε one_ne_zero
  nlinarith

/-- For every `n : ℕ` and `ε ≤ 1`, the crude constant `(n : ℝ)` is an admissible weighted
Hardy constant, so the admissible set is nonempty. -/
theorem isWeightedHardyConst_natCast (n : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    IsWeightedHardyConst n ε (n : ℝ) := by
  rw [isWeightedHardyConst_iff]
  intro a
  rw [weightedHardyLhs_def, weightedHardyRhs_def]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε ≤
        ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 * (j : ℝ) ^ ε := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hcs : (∑ j ∈ Finset.Icc 1 k, a j) ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k) (fun _ ↦ (1 : ℝ)) a
      simpa [Nat.card_Icc] using h
    have hdiv : ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 ≤
        (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hk_pos)]
      calc (∑ j ∈ Finset.Icc 1 k, a j) ^ 2
          ≤ (k : ℝ) * ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 := hcs
        _ = (1 / (k : ℝ) * ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2) * (k : ℝ) ^ 2 := by
          field_simp [hk_ne]
    have hmul : ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε ≤
        ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * (k : ℝ) ^ (ε - 1) := by
      calc ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε
          ≤ ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2) * (k : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hk_pos.le ε)
        _ = ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * ((1 / (k : ℝ)) * (k : ℝ) ^ ε) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * (k : ℝ) ^ (ε - 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.rpow_sub hk_pos, Real.rpow_one]
            ring
    have hsub : ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * (k : ℝ) ^ (ε - 1) ≤
        ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * (j : ℝ) ^ ε := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hjk_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hr1 : (k : ℝ) ^ (ε - 1) ≤ (j : ℝ) ^ (ε - 1) :=
        Real.rpow_le_rpow_of_nonpos hj_pos hjk_le (by linarith)
      have hr2 : (j : ℝ) ^ (ε - 1) ≤ (j : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hj_ge1 (by linarith)
      exact mul_le_mul_of_nonneg_left (hr1.trans hr2) (sq_nonneg _)
    have hext : ∑ j ∈ Finset.Icc 1 k, (a j) ^ 2 * (j : ℝ) ^ ε ≤
        ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 * (j : ℝ) ^ ε :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkn)
        fun j _ _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg j) ε)
    exact (hmul.trans hsub).trans hext
  calc ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε
      ≤ ∑ _k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 * (j : ℝ) ^ ε :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 * (j : ℝ) ^ ε := by
        simp [Nat.card_Icc]

/-- The optimal constant `weightedHardyConst n ε` itself satisfies the weighted Hardy
inequality for every `ε ≤ 1`. -/
theorem isWeightedHardyConst_weightedHardyConst (n : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    IsWeightedHardyConst n ε (weightedHardyConst n ε) := by
  rw [isWeightedHardyConst_iff, weightedHardyConst_def]
  intro a
  rcases eq_or_lt_of_le (weightedHardyRhs_nonneg n ε a) with hrhs0 | hrhs_pos
  · have h1 := isWeightedHardyConst_natCast n hε a
    rw [← hrhs0, mul_zero] at h1 ⊢
    exact h1
  · rw [← div_le_iff₀ hrhs_pos]
    refine le_csInf ⟨(n : ℝ), isWeightedHardyConst_natCast n hε⟩ fun C hC ↦ ?_
    rw [div_le_iff₀ hrhs_pos]
    exact hC a

/-- Any admissible constant `C` bounds `weightedHardyConst n ε` from above when `1 ≤ n`. -/
theorem weightedHardyConst_le_of_isWeightedHardyConst {n : ℕ} (hn : 1 ≤ n) {ε C : ℝ}
    (hC : IsWeightedHardyConst n ε C) : weightedHardyConst n ε ≤ C := by
  rw [weightedHardyConst_def]
  exact csInf_le (weightedHardyConst_bddBelow hn ε) hC

/-- A sequence `a` with positive weighted $l_2$ energy yields a lower bound on
`weightedHardyConst n ε`. -/
theorem le_weightedHardyConst_of_witness {n : ℕ} {ε c : ℝ} (hε : ε ≤ 1) {a : ℕ → ℝ}
    (hrhs : 0 < weightedHardyRhs n ε a)
    (hw : c * weightedHardyRhs n ε a ≤ weightedHardyLhs n ε a) :
    c ≤ weightedHardyConst n ε := by
  have hopt := isWeightedHardyConst_weightedHardyConst n hε a
  have hmul : c * weightedHardyRhs n ε a ≤ weightedHardyConst n ε * weightedHardyRhs n ε a :=
    hw.trans hopt
  exact le_of_mul_le_mul_right hmul hrhs

/-- `IsExtremalFreq n ε α` asserts that `α ∈ (π / (2 ln(n+1)), π / ln(n+1))` solves the
transcendental equation $\tan(\alpha \ln(n+1)) + \frac{2\alpha}{1-\epsilon} = 0$. -/
def IsExtremalFreq (n : ℕ) (ε α : ℝ) : Prop :=
  α ∈ Set.Ioo (Real.pi / (2 * Real.log (n + 1))) (Real.pi / Real.log (n + 1)) ∧
    Real.tan (α * Real.log (n + 1)) + 2 * α / (1 - ε) = 0

/-- Unfolding lemma for `IsExtremalFreq`. -/
theorem isExtremalFreq_iff (n : ℕ) (ε α : ℝ) :
    IsExtremalFreq n ε α ↔
      α ∈ Set.Ioo (Real.pi / (2 * Real.log (n + 1))) (Real.pi / Real.log (n + 1)) ∧
        Real.tan (α * Real.log (n + 1)) + 2 * α / (1 - ε) = 0 :=
  Iff.rfl

/-- The unique extremal frequency $\alpha(n, \epsilon)$ solving
$\tan(\alpha \ln(n+1)) + \frac{2\alpha}{1-\epsilon} = 0$ in
$(\pi/(2\ln(n+1)), \pi/\ln(n+1))$. -/
@[expose] noncomputable def extremalFreq (n : ℕ) (ε : ℝ) : ℝ :=
  Classical.epsilon (fun α ↦ IsExtremalFreq n ε α)

/-- Unfolding lemma for `extremalFreq`. -/
theorem extremalFreq_def (n : ℕ) (ε : ℝ) :
    extremalFreq n ε = Classical.epsilon (fun α ↦ IsExtremalFreq n ε α) :=
  rfl

/-- The continuous extremal kernel
$h_\epsilon(x) = x^{-(1+\epsilon)/2}(\frac{2\alpha}{1-\epsilon}\cos(\alpha \ln x) +
\sin(\alpha \ln x))$. -/
@[expose] noncomputable def extremalKernel (ε α x : ℝ) : ℝ :=
  x ^ (-(1 + ε) / 2) * (2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x))

/-- Unfolding lemma for `extremalKernel`. -/
theorem extremalKernel_def (ε α x : ℝ) :
    extremalKernel ε α x =
      x ^ (-(1 + ε) / 2) *
        (2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) :=
  rfl

/-- The discretized almost-extremal sequence $a_k = \int_k^{k+1} h_\epsilon(x)\,dx$. -/
@[expose] noncomputable def extremalSeq (ε α : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), extremalKernel ε α x

/-- Unfolding lemma for `extremalSeq`. -/
theorem extremalSeq_def (ε α : ℝ) (k : ℕ) :
    extremalSeq ε α k = ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), extremalKernel ε α x :=
  rfl

end Papers.arxiv_2606_09057

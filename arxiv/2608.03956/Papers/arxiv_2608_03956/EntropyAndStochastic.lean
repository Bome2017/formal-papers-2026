module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Ali Mengütürk, "From Triangular
   Array Progression to Near-Log-Concave State Transitions", arXiv:2608.03956,
   https://arxiv.org/abs/2608.03956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Toeplitz
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2608_03956.ArrayProgression

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Triangular Array Properties, Toeplitz Total Nonnegativity, Shannon Sums,
and Stochastic Transformations

This module formalizes the probabilistic, Toeplitz total-nonnegativity, Shannon-entropy, and
Tychonoff-cube stochastic-matrix results for the normalized triangular array $\mathcal{T}^{(1)}$
and scaled arrays $\mathcal{T}^{(y)}$ from Levent Ali Mengütürk's preprint *From Triangular Array
Progression to Near-Log-Concave State Transitions* (`arXiv:2608.03956`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `probTriRow`, `probTriRow_isModeOfFin`, `probTriRow_isUnimodalFin`, `probTriRow_le_diag`,
  `probTriArray_diag_eq_add`, `probTriArray_col_le_diag`: row probability mass functions of
  $\mathcal{T}^{(1)}$, diagonal mode, stationary diagonal maximum for $n \ge 5$, and column
  suprema for $j \ge 2$.
* `subProbTriArray`, `subProbTriRow`, `subProbTriRow_isLogConcaveFin`, `subProbTriColSeq`,
  `subProbTriColSeq_eq`, `subProbTriArray_eq_lowerTriangularToeplitz`,
  `subProbTriColSeq_isLogConcaveSeq`, `subProbTriToeplitz_isTotallyNonnegOfOrder_two`:
  normalized sub-array $\tau^{(1)}$, log-concavity of rows and first column, infinite
  lower-triangular Toeplitz structure upon zeroing the outer diagonal, and total nonnegativity of
  order $2$ ($\mathrm{TN}_2$).
* `shannonSum`, `unscaledShannonSum`, `shannonEntropy`, `shannonSum_eq_unscaled`,
  `shannonEntropy_eq_unscaled`, `unscaledShannonSum_bounds`, `shannonSum_eq_shannonEntropy`:
  Shannon sums $\mathcal{S}^{(y,n)}$, unscaled sum $\mathcal{S}^{(n)}$, Shannon entropy
  $\mathcal{S}^{(1,n)}$, scaling identities, and sharp bounds
  $-2^n n \log 2 \le \mathcal{S}^{(n)} < 0$.
* `IsRightStochasticThreeChar`, `probTriArray_isRightStochasticThreeChar`, `thresholdRow_isLeast`,
  `tychonoffTransform`, `tychonoffTransform_zero`, `tychonoffTransform_isRightStochasticThreeChar`:
  infinite-dimensional right-stochastic matrices with the three state-transition characteristics,
  minimal threshold row $n^* = 5$, and the Tychonoff-cube transformation
  $\mathcal{T}^{(1)}(\lambda)$.

## Source correspondence

Source file: `Triangular_Array_Progression.tex` (Sections 2–3):

* `\label{propforTprobproperties}`, `\label{transitionmatrix}`, `\label{threemaincharacteristics}`:
  `probTriRow`, `probTriRow_isModeOfFin`, `probTriRow_isUnimodalFin`, `probTriRow_le_diag`,
  `probTriArray_diag_eq_add`, `probTriArray_col_le_diag`, `IsRightStochasticThreeChar`,
  `probTriArray_isRightStochasticThreeChar`.
* Normalized sub-array $\tau^{(1)}$ and $\mathrm{TN}_2$ Toeplitz remark (lines 500–513):
  `subProbTriArray`, `subProbTriRow`, `subProbTriRow_isLogConcaveFin`, `subProbTriColSeq`,
  `subProbTriColSeq_eq`, `subProbTriArray_eq_lowerTriangularToeplitz`,
  `subProbTriColSeq_isLogConcaveSeq`, `subProbTriToeplitz_isTotallyNonnegOfOrder_two`.
* `\label{shannonsum}`, `\label{generalshannonsumresult}`, `\label{shannonentropyspecificres}`,
  `\label{shannonexpressionformula}`, `\label{shannonpropallsums}`: `shannonSum`,
  `unscaledShannonSum`, `shannonEntropy`, `shannonSum_eq_unscaled`, `shannonEntropy_eq_unscaled`,
  `unscaledShannonSum_bounds`, `shannonSum_eq_shannonEntropy`.
* `\label{smallestnsatisfy}`, `\label{propstochastictransformation}`,
  `\label{infinitemanystochasticconstruct}`: `thresholdRow_isLeast`, `tychonoffTransform`,
  `tychonoffTransform_zero`, `tychonoffTransform_isRightStochasticThreeChar`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03956

/-! ### 1. Mode, Stationary Diagonal Maximum, and Column Suprema of T^(1) -/

section ProbTriProperties

/-- Row $n$ of the probability-normalized triangular array $\mathcal{T}^{(1)}$ as a finite
sequence `Fin (n + 1) → ℝ` indexing columns $1, \dots, n + 1$. -/
noncomputable def probTriRow (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k ↦ probTriArray n (k.1 + 1)

/-- Definitional equation for `probTriRow`. -/
lemma probTriRow_def (n : ℕ) : probTriRow n = fun k ↦ probTriArray n (k.1 + 1) := rfl

/-- Entrywise evaluation of `probTriRow`. -/
@[simp, grind =]
lemma probTriRow_apply (n : ℕ) (k : Fin (n + 1)) :
    probTriRow n k = probTriArray n (k.1 + 1) := rfl

/-- Every entry of `probTriRow n` is strictly positive. -/
lemma probTriRow_pos (n : ℕ) (k : Fin (n + 1)) : 0 < probTriRow n k :=
  probTriArray_pos (by omega) (by omega)

/-- For `1 ≤ n`, the main-diagonal index `⟨n - 1, _⟩` is a mode of `probTriRow n`. -/
theorem probTriRow_isModeOfFin {n : ℕ} (hn : 1 ≤ n) :
    IsModeOfFin (probTriRow n) ⟨n - 1, by omega⟩ := by
  refine IsModeOfFin.of_adjacent ?_ ?_
  · intro i hi hik
    rw [Fin.lt_def] at hik
    dsimp only at hik
    rw [probTriRow_apply, probTriRow_apply]
    dsimp only
    exact probTriArray_mono_le_diag hn (by omega) (by omega) (by omega)
  · intro j hj hkj
    rw [Fin.le_def] at hkj
    dsimp only at hkj
    have hj_is := j.isLt
    have hj_eq : j.1 = n - 1 := by omega
    have hj1' : (⟨j.1 + 1, hj⟩ : Fin (n + 1)).1 + 1 = n + 1 := by dsimp; omega
    have hj' : j.1 + 1 = n := by omega
    rw [probTriRow_apply, probTriRow_apply, hj1', hj']
    exact probTriArray_le_diag hn (by omega) (by omega)

/-- Every row `probTriRow n` with `1 ≤ n` is unimodal. -/
theorem probTriRow_isUnimodalFin {n : ℕ} (hn : 1 ≤ n) : IsUnimodalFin (probTriRow n) :=
  ⟨⟨n - 1, by omega⟩, probTriRow_isModeOfFin hn⟩

/-- Every entry of `probTriRow n` (`1 ≤ n`) is bounded above by the diagonal entry
`probTriArray n n`. -/
theorem probTriRow_le_diag {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    probTriRow n k ≤ probTriArray n n := by
  simpa only [probTriRow_apply, show n - 1 + 1 = n by omega] using
    (probTriRow_isModeOfFin hn).le_mode k

/-- Stationary diagonal maximum: `probTriArray (n + k) (n + k) = probTriArray n n` for all
`5 ≤ n` and `k : ℕ`. -/
theorem probTriArray_diag_eq_add {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    probTriArray (n + k) (n + k) = probTriArray n n := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, probTriArray_diag_eq_prev (by omega), Nat.add_sub_cancel, ih]

/-- Column-supremum bound: `probTriArray (j - 1 + k) j ≤ probTriArray j j` for all `2 ≤ j` and
`k : ℕ`. -/
theorem probTriArray_col_le_diag {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    probTriArray (j - 1 + k) j ≤ probTriArray j j := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    have hsucc : j = j - 1 + 1 := by omega
    have h1 : probTriArray (j - 1) j = 1 / (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [hsucc]
      exact probTriArray_superdiag (j - 1)
    rw [h1, probTriArray_eq_div_two_pow]
    have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      rw [← pow_succ', ← hsucc]
    have htri : (2 : ℝ) ≤ (triArray j j : ℝ) := by
      rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | hj4
      · rw [triArray_two_two]; norm_num
      · rw [triArray_three_three]; norm_num
      · rw [triArray_diag_eq_five_mul_pow hj4]
        have hp : 1 ≤ 2 ^ (j - 4) := Nat.one_le_two_pow
        exact_mod_cast (by omega : 2 ≤ 5 * 2 ^ (j - 4))
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
    nlinarith
  | succ m ih =>
    rcases m with _ | m
    · rw [show j - 1 + 1 = j by omega]
    · have hlt : probTriArray (j - 1 + (m + 1 + 1)) j < probTriArray (j - 1 + (m + 1)) j := by
        simpa only [show j - 1 + (m + 1 + 1) - 1 = j - 1 + (m + 1) by omega] using
          probTriArray_lt_prev (by omega : 1 ≤ j - 1 + (m + 1 + 1)) (by omega : 1 ≤ j)
            (by omega : j ≤ j - 1 + (m + 1 + 1) - 1)
      exact hlt.le.trans ih

end ProbTriProperties

/-! ### 2. Normalized Sub-Array τ^(1), Lower-Triangular Toeplitz Matrix, and TN_2 -/

section SubProbToeplitz

/-- Normalized sub-triangular array $\tau^{(1)}_{n,j} = \mathcal{T}^{(1)}_{n+3, j+3}$. -/
noncomputable def subProbTriArray (n j : ℕ) : ℝ :=
  probTriArray (n + 3) (j + 3)

/-- Definitional equation for `subProbTriArray`. -/
lemma subProbTriArray_def (n j : ℕ) :
    subProbTriArray n j = probTriArray (n + 3) (j + 3) := rfl

/-- Entrywise evaluation of `subProbTriArray`. -/
@[simp, grind =]
lemma subProbTriArray_apply (n j : ℕ) :
    subProbTriArray n j = probTriArray (n + 3) (j + 3) := rfl

/-- Relation between `subProbTriArray` and `subTriArray`:
`subProbTriArray n j = (subTriArray n j : ℝ) / 2 ^ (n + 3)`. -/
lemma subProbTriArray_eq_div_two_pow (n j : ℕ) :
    subProbTriArray n j = (subTriArray n j : ℝ) / 2 ^ (n + 3) := by
  rw [subProbTriArray_apply, probTriArray_eq_div_two_pow, subTriArray_apply]

/-- Row $n$ of the normalized sub-triangular array $\tau^{(1)}$ as a finite sequence
`Fin (n + 1) → ℝ`. -/
noncomputable def subProbTriRow (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k ↦ subProbTriArray n (k.1 + 1)

/-- Definitional equation for `subProbTriRow`. -/
lemma subProbTriRow_def (n : ℕ) :
    subProbTriRow n = fun k ↦ subProbTriArray n (k.1 + 1) := rfl

/-- Entrywise evaluation of `subProbTriRow`. -/
@[simp, grind =]
lemma subProbTriRow_apply (n : ℕ) (k : Fin (n + 1)) :
    subProbTriRow n k = subProbTriArray n (k.1 + 1) := rfl

/-- Every entry of `subProbTriRow n` is strictly positive. -/
lemma subProbTriRow_pos (n : ℕ) (k : Fin (n + 1)) : 0 < subProbTriRow n k :=
  probTriArray_pos (by omega) (by omega)

/-- Every row `subProbTriRow n` with `2 ≤ n` is log-concave. -/
theorem subProbTriRow_isLogConcaveFin {n : ℕ} (hn : 2 ≤ n) :
    IsLogConcaveFin (subProbTriRow n) := by
  intro k hk
  rw [subProbTriRow_apply, subProbTriRow_apply, subProbTriRow_apply,
    subProbTriArray_eq_div_two_pow, subProbTriArray_eq_div_two_pow,
    subProbTriArray_eq_div_two_pow, div_mul_div_comm, div_pow, ← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlc : (subTriRow n ⟨k, by omega⟩ : ℝ) * (subTriRow n ⟨k + 2, hk⟩ : ℝ) ≤
      (subTriRow n ⟨k + 1, by omega⟩ : ℝ) ^ 2 := by
    exact_mod_cast subTriRow_isLogConcaveFin hn k hk
  simpa only [subTriRow_apply] using hlc

/-- First-column sequence $[\tau^{(1)}_{1,1}, \tau^{(1)}_{2,1}, \dots]$ indexed from `0`:
`subProbTriColSeq k = subProbTriArray (k + 1) 1`. -/
noncomputable def subProbTriColSeq (k : ℕ) : ℝ :=
  subProbTriArray (k + 1) 1

/-- Definitional equation for `subProbTriColSeq`. -/
lemma subProbTriColSeq_def (k : ℕ) :
    subProbTriColSeq k = subProbTriArray (k + 1) 1 := rfl

/-- Entrywise evaluation of `subProbTriColSeq`. -/
@[simp, grind =]
lemma subProbTriColSeq_apply (k : ℕ) :
    subProbTriColSeq k = subProbTriArray (k + 1) 1 := rfl

/-- Closed form `subProbTriColSeq k = (5 + 3 * k) / 2 ^ (k + 4)`. -/
theorem subProbTriColSeq_eq (k : ℕ) :
    subProbTriColSeq k = (5 + 3 * (k : ℝ)) / 2 ^ (k + 4) := by
  rw [subProbTriColSeq_apply, subProbTriArray_apply,
    probTriArray_closedForm (by omega : 4 ≤ 1 + 3) (by omega : 1 + 3 ≤ k + 1 + 3)]
  have hsub : k + 1 + 3 - (1 + 3) = k := by omega
  rw [← Nat.cast_sub (by omega : 1 + 3 ≤ k + 1 + 3), hsub]

/-- Every term of `subProbTriColSeq` is strictly positive. -/
lemma subProbTriColSeq_pos (k : ℕ) : 0 < subProbTriColSeq k := by
  rw [subProbTriColSeq_eq]
  positivity

/-- Lower-triangular entries of $\tau^{(1)}$ (with outer diagonal $j = n + 1$ set to $0$) match
the infinite lower-triangular Toeplitz matrix of `subProbTriColSeq`. -/
theorem subProbTriArray_eq_lowerTriangularToeplitz {i c : ℕ} (hci : c ≤ i) :
    subProbTriArray (i + 1) (c + 1) =
      Matrix.lowerTriangularToeplitz subProbTriColSeq i c := by
  rw [Matrix.lowerTriangularToeplitz_apply_of_le subProbTriColSeq hci, subProbTriColSeq_eq,
    subProbTriArray_apply,
    probTriArray_closedForm (by omega : 4 ≤ c + 1 + 3) (by omega : c + 1 + 3 ≤ i + 1 + 3)]
  have hsub : i + 1 + 3 - (c + 1 + 3) = i - c := by omega
  rw [← Nat.cast_sub (by omega : c + 1 + 3 ≤ i + 1 + 3), hsub]

/-- The first-column sequence `subProbTriColSeq` is globally log-concave. -/
theorem subProbTriColSeq_isLogConcaveSeq : IsLogConcaveSeq subProbTriColSeq := by
  rw [isLogConcaveSeq_iff_succ]
  intro k
  rw [subProbTriColSeq_eq, subProbTriColSeq_eq, subProbTriColSeq_eq, div_mul_div_comm, div_pow]
  have hpow1 : (2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 2 + 4) = (2 : ℝ) ^ (2 * k + 10) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : ((2 : ℝ) ^ (k + 1 + 4)) ^ 2 = (2 : ℝ) ^ (2 * k + 10) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow1, hpow2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  nlinarith

/-- The infinite lower-triangular Toeplitz matrix generated by `subProbTriColSeq` is totally
nonnegative of order $2$ ($\mathrm{TN}_2$). -/
theorem subProbTriToeplitz_isTotallyNonnegOfOrder_two :
    (Matrix.lowerTriangularToeplitz subProbTriColSeq).IsTotallyNonnegOfOrder 2 :=
  (Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff
    (fun k ↦ (subProbTriColSeq_pos k).le)
    (fun _ j _ _ _ _ _ ↦ subProbTriColSeq_pos j)).mpr
    subProbTriColSeq_isLogConcaveSeq

end SubProbToeplitz

/-! ### 3. Shannon Sums and Shannon Entropy -/

section ShannonEntropy

/-- Shannon sum $\mathcal{S}^{(y,n)} = -\sum_{j=1}^{n+1} \mathcal{T}^{(y)}_{n,j}
\log \mathcal{T}^{(y)}_{n,j}$. -/
noncomputable def shannonSum (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n + 1), Real.negMulLog (scaledTriArray y n j)

/-- Definitional equation for `shannonSum`. -/
lemma shannonSum_def (y : ℝ) (n : ℕ) :
    shannonSum y n = ∑ j ∈ Finset.Icc 1 (n + 1), Real.negMulLog (scaledTriArray y n j) := rfl

/-- Unscaled Shannon sum $\mathcal{S}^{(n)} = \mathcal{S}^{(2,n)}$ over $\mathcal{T} =
\mathcal{T}^{(2)}$. -/
noncomputable def unscaledShannonSum (n : ℕ) : ℝ :=
  shannonSum 2 n

/-- Definitional equation for `unscaledShannonSum`. -/
lemma unscaledShannonSum_def (n : ℕ) :
    unscaledShannonSum n = shannonSum 2 n := rfl

/-- Shannon entropy $\mathcal{S}^{(1,n)}$ of row $n$ of $\mathcal{T}^{(1)}$. -/
noncomputable def shannonEntropy (n : ℕ) : ℝ :=
  shannonSum 1 n

/-- Definitional equation for `shannonEntropy`. -/
lemma shannonEntropy_def (n : ℕ) :
    shannonEntropy n = shannonSum 1 n := rfl

private lemma scaledTriArray_two (n j : ℕ) :
    scaledTriArray 2 n j = (triArray n j : ℝ) := by
  rw [scaledTriArray_def, div_self two_ne_zero, one_pow, one_mul]

/-- Scaling identity expressing $\mathcal{S}^{(y,n)}$ in terms of the unscaled Shannon sum
$\mathcal{S}^{(n)}$ for any $y > 0$ and $n \ge 2$. -/
theorem shannonSum_eq_unscaled {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 2 ≤ n) :
    shannonSum y n =
      (y / 2) ^ n * unscaledShannonSum n + y ^ n * (Real.log 2 - Real.log y) * n := by
  have _ := hn
  rw [shannonSum_def, unscaledShannonSum_def, shannonSum_def]
  have hterm : ∀ j ∈ Finset.Icc 1 (n + 1),
      Real.negMulLog (scaledTriArray y n j) =
        (y / 2) ^ n * Real.negMulLog (triArray n j : ℝ) +
          Real.negMulLog ((y / 2) ^ n) * (triArray n j : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hpos : (0 : ℝ) < (triArray n j : ℝ) := by exact_mod_cast triArray_pos hj.1 hj.2
    have hsc : 0 < (y / 2) ^ n := by positivity
    rw [scaledTriArray_def]
    simp only [Real.negMulLog_def]
    rw [Real.log_mul hsc.ne' hpos.ne']
    ring
  simp_rw [scaledTriArray_two]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Nat.cast_sum, ← triRowSum_def, triRowSum_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  simp only [Real.negMulLog_def]
  rw [Real.log_pow, Real.log_div hy.ne' two_ne_zero]
  have hp : (2 : ℝ) ^ n * (y / 2) ^ n = y ^ n := by
    rw [← mul_pow]
    ring
  calc -((y / 2) ^ n) * ((n : ℝ) * (Real.log y - Real.log 2)) * (2 : ℝ) ^ n
      = ((2 : ℝ) ^ n * (y / 2) ^ n) * (Real.log 2 - Real.log y) * (n : ℝ) := by ring
    _ = y ^ n * (Real.log 2 - Real.log y) * (n : ℝ) := by rw [hp]

/-- Shannon entropy formula $\mathcal{S}^{(1,n)} = 2^{-n} \mathcal{S}^{(n)} + n \log 2$ for
$n \ge 2$. -/
theorem shannonEntropy_eq_unscaled {n : ℕ} (hn : 2 ≤ n) :
    shannonEntropy n = (2 : ℝ)⁻¹ ^ n * unscaledShannonSum n + n * Real.log 2 := by
  rw [shannonEntropy_def, shannonSum_eq_unscaled zero_lt_one hn, Real.log_one, one_div, one_pow]
  ring

/-- Sharp two-sided bounds $-2^n n \log 2 \le \mathcal{S}^{(n)} < 0$ for all $n \ge 2$. -/
theorem unscaledShannonSum_bounds {n : ℕ} (hn : 2 ≤ n) :
    -(2 : ℝ) ^ n * n * Real.log 2 ≤ unscaledShannonSum n ∧ unscaledShannonSum n < 0 := by
  refine ⟨?_, ?_⟩
  · have hent : 0 ≤ shannonEntropy n := by
      rw [shannonEntropy_def, shannonSum_def]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      refine Real.negMulLog_nonneg (probTriArray_pos hj.1 hj.2).le ?_
      calc probTriArray n j
          ≤ ∑ i ∈ Finset.Icc 1 (n + 1), probTriArray n i :=
            Finset.single_le_sum
              (fun i hi ↦ (probTriArray_pos (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le)
              (Finset.mem_Icc.mpr hj)
        _ = 1 := probTriArray_sum_eq_one n
    rw [shannonEntropy_eq_unscaled hn] at hent
    have hmul := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) hent
    have hp : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hlin : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * unscaledShannonSum n + (n : ℝ) * Real.log 2) =
        unscaledShannonSum n + (2 : ℝ) ^ n * (n : ℝ) * Real.log 2 := by
      calc (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * unscaledShannonSum n + (n : ℝ) * Real.log 2)
          = ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) * unscaledShannonSum n +
              (2 : ℝ) ^ n * (n : ℝ) * Real.log 2 := by ring
        _ = unscaledShannonSum n + (2 : ℝ) ^ n * (n : ℝ) * Real.log 2 := by rw [hp, one_mul]
    linarith
  · rw [unscaledShannonSum_def, shannonSum_def]
    simp_rw [scaledTriArray_two]
    have hle : ∀ j ∈ Finset.Icc 1 (n + 1), Real.negMulLog (triArray n j : ℝ) ≤ 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      simp only [Real.negMulLog_def, neg_mul, Left.neg_nonpos_iff]
      refine Real.mul_log_nonneg ?_
      exact_mod_cast triArray_pos hj.1 hj.2
    have hlt2 : Real.negMulLog (triArray n 2 : ℝ) < 0 := by
      have hc2 : triArray n 2 = n := triArray_col_two (by omega : 1 ≤ n)
      rw [hc2, Real.negMulLog_def]
      dsimp only
      rw [neg_mul, neg_lt_zero]
      refine Real.mul_log_pos ?_
      exact_mod_cast (by omega : 1 < n)
    have hsum := Finset.sum_lt_sum hle ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt2⟩
    simpa only [Finset.sum_const_zero] using hsum

/-- Expression of every Shannon sum $\mathcal{S}^{(y,n)}$ ($y > 0$, $n \ge 2$) in terms of the
Shannon entropy $\mathcal{S}^{(1,n)}$. -/
theorem shannonSum_eq_shannonEntropy {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 2 ≤ n) :
    shannonSum y n = y ^ n * (shannonEntropy n - n * Real.log y) := by
  rw [shannonSum_eq_unscaled hy hn, shannonEntropy_eq_unscaled hn, div_eq_mul_inv, mul_pow]
  ring

end ShannonEntropy

/-! ### 4. Tychonoff-Cube Stochastic Matrix Transformation -/

section TychonoffStochastic

/-- Predicate characterizing infinite-dimensional right-stochastic matrices `M : ℕ → ℕ → ℝ`
(indexed by rows $n \ge 1$ and columns $j \ge 1$) satisfying the three state-transition
characteristics: entrywise nonnegativity, unit row sums over $1 \le j \le n + 1$, vanishing
strictly above the superdiagonal $j > n + 1$, diagonal maximality $M_{n,j} \le M_{n,n}$ for
$1 \le j \le n + 1$, and non-decreasing monotonicity along $1 \le j \le n$. -/
def IsRightStochasticThreeChar (M : ℕ → ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, ∀ j ≥ 1, 0 ≤ M n j) ∧
  (∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 (n + 1), M n j = 1) ∧
  (∀ n ≥ 1, ∀ j, n + 1 < j → M n j = 0) ∧
  (∀ n ≥ 1, ∀ j, 1 ≤ j → j ≤ n + 1 → M n j ≤ M n n) ∧
  (∀ n ≥ 1, ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ n → M n j₁ ≤ M n j₂)

/-- Definitional equation for `IsRightStochasticThreeChar`. -/
lemma isRightStochasticThreeChar_def (M : ℕ → ℕ → ℝ) :
    IsRightStochasticThreeChar M =
      ((∀ n ≥ 1, ∀ j ≥ 1, 0 ≤ M n j) ∧
       (∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 (n + 1), M n j = 1) ∧
       (∀ n ≥ 1, ∀ j, n + 1 < j → M n j = 0) ∧
       (∀ n ≥ 1, ∀ j, 1 ≤ j → j ≤ n + 1 → M n j ≤ M n n) ∧
       (∀ n ≥ 1, ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ n → M n j₁ ≤ M n j₂)) := rfl

/-- Characterization of `IsRightStochasticThreeChar`. -/
@[simp, grind =]
lemma isRightStochasticThreeChar_iff {M : ℕ → ℕ → ℝ} :
    IsRightStochasticThreeChar M ↔
      (∀ n ≥ 1, ∀ j ≥ 1, 0 ≤ M n j) ∧
      (∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 (n + 1), M n j = 1) ∧
      (∀ n ≥ 1, ∀ j, n + 1 < j → M n j = 0) ∧
      (∀ n ≥ 1, ∀ j, 1 ≤ j → j ≤ n + 1 → M n j ≤ M n n) ∧
      (∀ n ≥ 1, ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ n → M n j₁ ≤ M n j₂) := Iff.rfl

/-- The normalized triangular array $\mathcal{T}^{(1)}$ defines a right-stochastic matrix
satisfying the three state-transition characteristics. -/
theorem probTriArray_isRightStochasticThreeChar :
    IsRightStochasticThreeChar probTriArray := by
  refine ⟨fun n _ j hj1 ↦ ?_, fun n _ ↦ probTriArray_sum_eq_one n,
    fun n _ j hj ↦ probTriArray_of_gt_succ hj,
    fun n hn j hj1 hjn ↦ probTriArray_le_diag hn hj1 hjn,
    fun n hn j₁ j₂ h1 h12 h2 ↦ probTriArray_mono_le_diag hn h1 h12 h2⟩
  rcases le_or_gt j (n + 1) with hjn | hjgt
  · exact (probTriArray_pos hj1 hjn).le
  · exact (probTriArray_of_gt_succ hjgt).ge

private lemma probTriArray_col_one_mul_le_diag {n : ℕ} (hn : 5 ≤ n) :
    probTriArray n 1 * ((n : ℝ) + 2) ≤ probTriArray n n := by
  rw [probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow, triArray_col_one,
    triArray_diag_eq_five_mul_pow (by omega : 4 ≤ n)]
  have hnat : n + 2 ≤ 5 * 2 ^ (n - 4) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [show m + 1 - 4 = m - 4 + 1 by omega, pow_succ']
      omega
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  have hreal : (n : ℝ) + 2 ≤ 5 * (2 : ℝ) ^ (n - 4) := by exact_mod_cast hnat
  linarith

/-- Minimal threshold row $n^* = 5$ satisfying
$\mathcal{T}^{(1)}_{n,n} - \mathcal{T}^{(1)}_{n,1}(n + 2) \ge 0$. -/
theorem thresholdRow_isLeast :
    IsLeast {n : ℕ | 1 ≤ n ∧ 0 ≤ probTriArray n n - probTriArray n 1 * (n + 2)} 5 := by
  refine ⟨⟨by omega, sub_nonneg.mpr (probTriArray_col_one_mul_le_diag le_rfl)⟩, ?_⟩
  rintro n ⟨hn1, hnonneg⟩
  by_contra hlt
  have hn5 : n < 5 := Nat.lt_of_not_ge hlt
  rw [sub_nonneg, probTriArray_eq_div_two_pow, probTriArray_eq_div_two_pow, triArray_col_one]
    at hnonneg
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · rw [triArray_one_one] at hnonneg; norm_num at hnonneg
  · rw [triArray_two_two] at hnonneg; norm_num at hnonneg
  · rw [triArray_three_three] at hnonneg; norm_num at hnonneg
  · rw [triArray_diag_eq_five_mul_pow le_rfl] at hnonneg; norm_num at hnonneg

/-- Tychonoff-cube family of right-stochastic matrix transformations $\mathcal{T}^{(1)}(\lambda)$
indexed by $\lambda \in \prod_{n \in \mathbb{N}} [0, 1]$, leaving rows $n < 5$ unchanged and
redistributing mass $\lambda_n \mathcal{T}^{(1)}_{n,1}$ from each column $1 \le j \le n$ onto column
$n + 1$ for $n \ge 5$. -/
noncomputable def tychonoffTransform (lam : ℕ → Set.Icc (0 : ℝ) 1) (n j : ℕ) : ℝ :=
  if n < 5 then probTriArray n j
  else if 1 ≤ j ∧ j ≤ n then probTriArray n j - (lam n : ℝ) * probTriArray n 1
  else if j = n + 1 then probTriArray n j + (n : ℝ) * (lam n : ℝ) * probTriArray n 1
  else 0

/-- Definitional equation for `tychonoffTransform`. -/
lemma tychonoffTransform_def (lam : ℕ → Set.Icc (0 : ℝ) 1) :
    tychonoffTransform lam = fun n j ↦
      if n < 5 then probTriArray n j
      else if 1 ≤ j ∧ j ≤ n then probTriArray n j - (lam n : ℝ) * probTriArray n 1
      else if j = n + 1 then probTriArray n j + (n : ℝ) * (lam n : ℝ) * probTriArray n 1
      else 0 := rfl

/-- Entrywise evaluation of `tychonoffTransform`. -/
lemma tychonoffTransform_apply (lam : ℕ → Set.Icc (0 : ℝ) 1) (n j : ℕ) :
    tychonoffTransform lam n j =
      if n < 5 then probTriArray n j
      else if 1 ≤ j ∧ j ≤ n then probTriArray n j - (lam n : ℝ) * probTriArray n 1
      else if j = n + 1 then probTriArray n j + (n : ℝ) * (lam n : ℝ) * probTriArray n 1
      else 0 := rfl

private lemma tychonoffTransform_of_lt_five (lam : ℕ → Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n < 5)
    (j : ℕ) : tychonoffTransform lam n j = probTriArray n j := by
  rw [tychonoffTransform_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

private lemma tychonoffTransform_of_le_diag (lam : ℕ → Set.Icc (0 : ℝ) 1) {n j : ℕ} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    tychonoffTransform lam n j = probTriArray n j - (lam n : ℝ) * probTriArray n 1 := by
  rw [tychonoffTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj1, hjn⟩ h]

private lemma tychonoffTransform_superdiag (lam : ℕ → Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 5 ≤ n) :
    tychonoffTransform lam n (n + 1) =
      probTriArray n (n + 1) + (n : ℝ) * (lam n : ℝ) * probTriArray n 1 := by
  rw [tychonoffTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma tychonoffTransform_of_gt_succ (lam : ℕ → Set.Icc (0 : ℝ) 1) {n j : ℕ} (hn : 5 ≤ n)
    (hj : n + 1 < j) : tychonoffTransform lam n j = 0 := by
  rw [tychonoffTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Evaluating `tychonoffTransform` at the all-zeros sequence recovers `probTriArray`. -/
theorem tychonoffTransform_zero :
    tychonoffTransform (fun _ ↦ ⟨0, le_rfl, zero_le_one⟩) = probTriArray := by
  let lam₀ : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  change tychonoffTransform lam₀ = probTriArray
  ext n j
  rcases lt_or_ge n 5 with hn5 | hn5
  · rw [tychonoffTransform_of_lt_five lam₀ hn5]
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [tychonoffTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), probTriArray_zero_col]
    · rcases le_or_gt j n with hjn | hjgt
      · rw [tychonoffTransform_of_le_diag lam₀ hn5 (by omega) hjn]
        dsimp [lam₀]
        ring
      · rcases eq_or_lt_of_le (by omega : n + 1 ≤ j) with rfl | hjgt1
        · rw [tychonoffTransform_superdiag lam₀ hn5]
          dsimp [lam₀]
          ring
        · rw [tychonoffTransform_of_gt_succ lam₀ hn5 hjgt1, probTriArray_of_gt_succ hjgt1]

/-- Every Tychonoff-cube transform $\mathcal{T}^{(1)}(\lambda)$ defines a right-stochastic matrix
satisfying the three state-transition characteristics. -/
theorem tychonoffTransform_isRightStochasticThreeChar (lam : ℕ → Set.Icc (0 : ℝ) 1) :
    IsRightStochasticThreeChar (tychonoffTransform lam) := by
  obtain ⟨hpos0, hsum0, hvan0, hdiag0, hmono0⟩ := probTriArray_isRightStochasticThreeChar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn j hj1
    rcases lt_or_ge n 5 with hn5 | hn5
    · rw [tychonoffTransform_of_lt_five lam hn5]; exact hpos0 n hn j hj1
    · rcases le_or_gt j n with hjn | hjgt
      · rw [tychonoffTransform_of_le_diag lam hn5 hj1 hjn]
        have h1j : probTriArray n 1 ≤ probTriArray n j := hmono0 n hn 1 j le_rfl hj1 hjn
        have h1nonneg : 0 ≤ probTriArray n 1 := hpos0 n hn 1 le_rfl
        have hlam1 : (lam n : ℝ) ≤ 1 := (lam n).2.2
        nlinarith
      · rcases eq_or_lt_of_le (by omega : n + 1 ≤ j) with rfl | hjgt1
        · rw [tychonoffTransform_superdiag lam hn5]
          have h1nonneg : 0 ≤ probTriArray n 1 := hpos0 n hn 1 le_rfl
          have hlam0 : 0 ≤ (lam n : ℝ) := (lam n).2.1
          have hsupnonneg : 0 ≤ probTriArray n (n + 1) := hpos0 n hn (n + 1) (by omega)
          positivity
        · rw [tychonoffTransform_of_gt_succ lam hn5 hjgt1]
  · intro n hn
    rcases lt_or_ge n 5 with hn5 | hn5
    · simp_rw [tychonoffTransform_of_lt_five lam hn5]; exact hsum0 n hn
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        tychonoffTransform_superdiag lam hn5]
      have hsub : ∑ j ∈ Finset.Icc 1 n, tychonoffTransform lam n j =
          (∑ j ∈ Finset.Icc 1 n, probTriArray n j) -
            (n : ℝ) * ((lam n : ℝ) * probTriArray n 1) := by
        have hcongr : ∑ j ∈ Finset.Icc 1 n, tychonoffTransform lam n j =
            ∑ j ∈ Finset.Icc 1 n, (probTriArray n j - (lam n : ℝ) * probTriArray n 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact tychonoffTransform_of_le_diag lam hn5 hj.1 hj.2
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul]
      rw [hsub]
      have htot := hsum0 n hn
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at htot
      linarith
  · intro n hn j hj
    rcases lt_or_ge n 5 with hn5 | hn5
    · rw [tychonoffTransform_of_lt_five lam hn5]; exact hvan0 n hn j hj
    · exact tychonoffTransform_of_gt_succ lam hn5 hj
  · intro n hn j hj1 hjn
    rcases lt_or_ge n 5 with hn5 | hn5
    · rw [tychonoffTransform_of_lt_five lam hn5, tychonoffTransform_of_lt_five lam hn5]
      exact hdiag0 n hn j hj1 hjn
    · rw [tychonoffTransform_of_le_diag lam hn5 (by omega) le_rfl]
      rcases eq_or_lt_of_le hjn with rfl | hjlt
      · rw [tychonoffTransform_superdiag lam hn5]
        have heq1 : probTriArray n (n + 1) = probTriArray n 1 := by
          rw [probTriArray_superdiag, probTriArray_eq_div_two_pow, triArray_col_one, Nat.cast_one]
        have hthresh := probTriArray_col_one_mul_le_diag hn5
        have h1nonneg : 0 ≤ probTriArray n 1 := hpos0 n hn 1 le_rfl
        have hlam0 : 0 ≤ (lam n : ℝ) := (lam n).2.1
        have hlam1 : (lam n : ℝ) ≤ 1 := (lam n).2.2
        have hle : ((n : ℝ) + 1) * (lam n : ℝ) * probTriArray n 1 ≤
            ((n : ℝ) + 1) * probTriArray n 1 := by
          have h1 := mul_le_mul_of_nonneg_right hlam1 h1nonneg
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          linarith
        rw [heq1]
        linarith
      · rw [tychonoffTransform_of_le_diag lam hn5 hj1 (by omega)]
        linarith [hdiag0 n hn j hj1 (by omega)]
  · intro n hn j₁ j₂ h1 h12 h2
    rcases lt_or_ge n 5 with hn5 | hn5
    · rw [tychonoffTransform_of_lt_five lam hn5, tychonoffTransform_of_lt_five lam hn5]
      exact hmono0 n hn j₁ j₂ h1 h12 h2
    · rw [tychonoffTransform_of_le_diag lam hn5 h1 (h12.trans h2),
        tychonoffTransform_of_le_diag lam hn5 (h1.trans h12) h2]
      linarith [hmono0 n hn j₁ j₂ h1 h12 h2]

end TychonoffStochastic

end Papers.arxiv_2608_03956

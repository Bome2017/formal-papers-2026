module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Barycentric Rational Representation, Instability of Schneider--Werner, and Shifted Expansion

This module formalizes Section 2 of Tobin A. Driscoll and Yuxing Zhou,
*Stable evaluation of derivatives for barycentric and continued fraction representations of
rational functions* (`arXiv:2601.10667v2`, compiled lines 65--131 of
`main.tex`), covering the barycentric rational representation,
regularity and local shifted quotient identification across nodes, the first-order
Schneider--Werner formula, its near-node subtractive cancellation analysis, the double-sum
reformulation, and the shifted first-derivative and nodal formulas.

## Main declarations

* **Core representation and $\mathbb{C}$ bridges**:
  `Papers.arxiv_2601_10667.baryNum`, `Papers.arxiv_2601_10667.baryDen`,
  `Papers.arxiv_2601_10667.baryEval`, `Papers.arxiv_2601_10667.baryEval_support`,
  `Papers.arxiv_2601_10667.baryEval_of_forall_ne`, `Papers.arxiv_2601_10667.baryNum_eq_complex`,
  `Papers.arxiv_2601_10667.baryDen_eq_complex`, `Papers.arxiv_2601_10667.baryEval_eq_complex`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_of_ne_complex`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_support_complex`.
* **Excluded-node and shifted factors, smoothness, and derivatives**:
  `Papers.arxiv_2601_10667.baryExclNum`, `Papers.arxiv_2601_10667.baryExclDen`,
  `Papers.arxiv_2601_10667.baryShiftedNum`, `Papers.arxiv_2601_10667.baryShiftedDen`,
  `Papers.arxiv_2601_10667.contDiffAt_baryExclNum`,
  `Papers.arxiv_2601_10667.contDiffAt_baryExclDen`,
  `Papers.arxiv_2601_10667.contDiffAt_baryShiftedNum`,
  `Papers.arxiv_2601_10667.contDiffAt_baryShiftedDen`,
  `Papers.arxiv_2601_10667.baryEval_eventuallyEq_baryShifted_div`,
  `Papers.arxiv_2601_10667.contDiffAt_baryEval`.
* **Schneider--Werner formula and near-node cancellation**:
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_of_forall_ne`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_schneiderWerner`,
  `Papers.arxiv_2601_10667.baryEval_eq_split`,
  `Papers.arxiv_2601_10667.baryEval_eq_factorized_split`,
  `Papers.arxiv_2601_10667.baryEval_isBigO_sq_nhds`,
  `Papers.arxiv_2601_10667.baryEval_isBigO_sq_nhds_const`,
  `Papers.arxiv_2601_10667.deriv_baryNum_sub_baryEval_mul_deriv_baryDen_eq`,
  `Papers.arxiv_2601_10667.exists_isBigO_bary_eq7`.
* **Double-sum, shifted derivative, nodal formula, and 3-node witness**:
  `Papers.arxiv_2601_10667.deriv_baryNum_mul_baryDen_sub_eq_double_sum`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_double_sum`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_eq_shifted_sw1`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_shifted_sw1`,
  `Papers.arxiv_2601_10667.deriv_baryShiftedNum_sub_baryEval_mul_deriv_baryShiftedDen_eq`,
  `Papers.arxiv_2601_10667.exists_isBigO_shifted_sw1_num`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_support`,
  `Papers.arxiv_2601_10667.deriv_baryEval_support_eq_excl`,
  `Papers.arxiv_2601_10667.deriv_baryEval_support`,
  `Papers.arxiv_2601_10667.tendsto_deriv_baryEval_support`,
  `Papers.arxiv_2601_10667.bary_three_node_witness`.

## Source correspondence

In `main.tex` (, compiled lines 65--131):

*  (lines 69--73): `Papers.arxiv_2601_10667.baryNum`,
  `Papers.arxiv_2601_10667.baryDen`, `Papers.arxiv_2601_10667.baryEval`,
  `Papers.arxiv_2601_10667.baryEval_support`,
  `Papers.arxiv_2601_10667.baryEval_of_forall_ne`, `Papers.arxiv_2601_10667.baryNum_eq_complex`,
  `Papers.arxiv_2601_10667.baryDen_eq_complex`, `Papers.arxiv_2601_10667.baryEval_eq_complex`.
*  (lines 75--80): `Papers.arxiv_2601_10667.hasDerivAt_baryEval_of_forall_ne`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_schneiderWerner`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_of_ne_complex`.
*  (lines 80--85): `Papers.arxiv_2601_10667.baryExclNum`,
  `Papers.arxiv_2601_10667.baryExclDen`.
* Near-node splits and quadratic expansion (lines 86--91):
  `Papers.arxiv_2601_10667.baryEval_eq_split`,
  `Papers.arxiv_2601_10667.baryEval_eq_factorized_split`,
  `Papers.arxiv_2601_10667.baryEval_isBigO_sq_nhds`,
  `Papers.arxiv_2601_10667.baryEval_isBigO_sq_nhds_const`.
* Dominant-term expansion `N'(z) - r(z) D'(z)` (lines 92--96):
  `Papers.arxiv_2601_10667.deriv_baryNum_sub_baryEval_mul_deriv_baryDen_eq`,
  `Papers.arxiv_2601_10667.exists_isBigO_bary_eq7`.
*  (lines 107--111):
  `Papers.arxiv_2601_10667.deriv_baryNum_mul_baryDen_sub_eq_double_sum`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_double_sum`.
* Shifted representation and  (lines 114--131):
  `Papers.arxiv_2601_10667.baryShiftedNum`, `Papers.arxiv_2601_10667.baryShiftedDen`,
  `Papers.arxiv_2601_10667.baryShiftedNum_eq_sub_mul`,
  `Papers.arxiv_2601_10667.baryShiftedDen_eq_sub_mul`,
  `Papers.arxiv_2601_10667.baryEval_eventuallyEq_baryShifted_div`,
  `Papers.arxiv_2601_10667.contDiffAt_baryEval`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_eq_shifted_sw1`,
  `Papers.arxiv_2601_10667.deriv_baryEval_eq_shifted_sw1`,
  `Papers.arxiv_2601_10667.deriv_baryShiftedNum_sub_baryEval_mul_deriv_baryShiftedDen_eq`,
  `Papers.arxiv_2601_10667.exists_isBigO_shifted_sw1_num`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_support`,
  `Papers.arxiv_2601_10667.deriv_baryEval_support_eq_excl`,
  `Papers.arxiv_2601_10667.deriv_baryEval_support`,
  `Papers.arxiv_2601_10667.tendsto_deriv_baryEval_support`,
  `Papers.arxiv_2601_10667.hasDerivAt_baryEval_support_complex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10667

open Filter Set Topology

/-! ### Barycentric Representation and Algebraic Splits -/

section Algebraic

variable {𝕜 : Type*} [Field 𝕜]

/-- Barycentric numerator `N(ζ) = ∑ k, w k * f k / (ζ - z k)`. -/
def baryNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (ζ : 𝕜) : 𝕜 :=
  ∑ k, w k * f k / (ζ - z k)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryNum`. -/
theorem baryNum_def {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryNum z f w ζ = ∑ k, w k * f k / (ζ - z k) := by rfl

@[simp]
theorem baryNum_zero_weights {m : ℕ} (z f : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryNum z f 0 ζ = 0 := by simp [baryNum_def]

@[simp]
theorem baryNum_zero_values {m : ℕ} (z w : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryNum z 0 w ζ = 0 := by simp [baryNum_def]

/-- Barycentric denominator `D(ζ) = ∑ k, w k / (ζ - z k)`. -/
def baryDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (ζ : 𝕜) : 𝕜 :=
  ∑ k, w k / (ζ - z k)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryDen`. -/
theorem baryDen_def {m : ℕ} (z w : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryDen z w ζ = ∑ k, w k / (ζ - z k) := by rfl

@[simp]
theorem baryDen_zero_weights {m : ℕ} (z : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryDen z 0 ζ = 0 := by simp [baryDen_def]

/-- Evaluation of a barycentric rational function with nodes `z`, nodal values `f`, and weights
`w`, returning `f k` at any node `z k` with `w k ≠ 0` and `baryNum z f w ζ / baryDen z w ζ`
elsewhere. -/
noncomputable def baryEval {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (ζ : 𝕜) : 𝕜 :=
  @dite 𝕜 (∃ k, ζ = z k ∧ w k ≠ 0) (Classical.propDecidable _)
    (fun h ↦ f (Classical.choose h))
    (fun _ ↦ baryNum z f w ζ / baryDen z w ζ)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryEval`. -/
theorem baryEval_def {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (ζ : 𝕜) :
    baryEval z f w ζ =
      @dite 𝕜 (∃ k, ζ = z k ∧ w k ≠ 0) (Classical.propDecidable _)
        (fun h ↦ f (Classical.choose h))
        (fun _ ↦ baryNum z f w ζ / baryDen z w ζ) := by rfl

/-- At a support node `z k` with nonzero weight `w k`, `baryEval` interpolates `f k` when `z` is
injective. -/
@[simp]
theorem baryEval_support {m : ℕ} {z f w : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    {k : Fin (m + 1)} (hw : w k ≠ 0) :
    baryEval z f w (z k) = f k := by
  rw [baryEval_def]
  split_ifs with h
  · exact congrArg f (hz (Classical.choose_spec h).1).symm
  · exact absurd ⟨k, rfl, hw⟩ h

/-- Away from all support nodes `z k`, `baryEval` equals `baryNum z f w ζ / baryDen z w ζ`. -/
@[simp]
theorem baryEval_of_forall_ne {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) :
    baryEval z f w ζ = baryNum z f w ζ / baryDen z w ζ := by
  rw [baryEval_def]
  split_ifs with h
  · obtain ⟨k, hk, _⟩ := h
    exact absurd hk (hζ k)
  · rfl

/-- Excluded-node barycentric numerator
`N_j(ζ) = ∑ k ∈ Finset.univ.erase j, w k * f k / (ζ - z k)`. -/
def baryExclNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.univ.erase j, w k * f k / (ζ - z k)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryExclNum`. -/
theorem baryExclNum_def {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryExclNum z f w j ζ = ∑ k ∈ Finset.univ.erase j, w k * f k / (ζ - z k) := by rfl

@[simp]
theorem baryExclNum_zero_weights {m : ℕ} (z f : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryExclNum z f 0 j ζ = 0 := by simp [baryExclNum_def]

@[simp]
theorem baryExclNum_zero_values {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryExclNum z 0 w j ζ = 0 := by simp [baryExclNum_def]

/-- Excluded-node barycentric denominator
`D_j(ζ) = ∑ k ∈ Finset.univ.erase j, w k / (ζ - z k)`. -/
def baryExclDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.univ.erase j, w k / (ζ - z k)

/-- Definitional formula for `Papers.arxiv_2601_10667.baryExclDen`. -/
theorem baryExclDen_def {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryExclDen z w j ζ = ∑ k ∈ Finset.univ.erase j, w k / (ζ - z k) := by rfl

@[simp]
theorem baryExclDen_zero_weights {m : ℕ} (z : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryExclDen z 0 j ζ = 0 := by simp [baryExclDen_def]

/-- Decomposition of `baryNum` into the `j`-th pole term and the excluded-node sum `baryExclNum`. -/
theorem baryNum_eq_add_baryExclNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryNum z f w ζ = w j * f j / (ζ - z j) + baryExclNum z f w j ζ := by
  rw [baryNum_def, baryExclNum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Decomposition of `baryDen` into the `j`-th pole term and the excluded-node sum `baryExclDen`. -/
theorem baryDen_eq_add_baryExclDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryDen z w ζ = w j / (ζ - z j) + baryExclDen z w j ζ := by
  rw [baryDen_def, baryExclDen_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Combining `baryExclNum` and `baryExclDen` into a single excluded-node sum. -/
theorem baryExclNum_sub_mul_baryExclDen {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1))
    (ζ : 𝕜) :
    baryExclNum z f w j ζ - f j * baryExclDen z w j ζ =
      ∑ k ∈ Finset.univ.erase j, w k * (f k - f j) / (ζ - z k) := by
  rw [baryExclNum_def, baryExclDen_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Shifted barycentric numerator `\tilde{N}_j(ζ) = w j * f j + (ζ - z j) * N_j(ζ)`. -/
def baryShiftedNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) : 𝕜 :=
  w j * f j + (ζ - z j) * baryExclNum z f w j ζ

/-- Definitional formula for `Papers.arxiv_2601_10667.baryShiftedNum`. -/
theorem baryShiftedNum_def {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryShiftedNum z f w j ζ = w j * f j + (ζ - z j) * baryExclNum z f w j ζ := by rfl

@[simp]
theorem baryShiftedNum_self {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) :
    baryShiftedNum z f w j (z j) = w j * f j := by simp [baryShiftedNum_def]

@[simp]
theorem baryShiftedNum_zero_weights {m : ℕ} (z f : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryShiftedNum z f 0 j ζ = 0 := by simp [baryShiftedNum_def]

@[simp]
theorem baryShiftedNum_zero_values {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryShiftedNum z 0 w j ζ = 0 := by simp [baryShiftedNum_def]

/-- Shifted barycentric denominator `\tilde{D}_j(ζ) = w j + (ζ - z j) * D_j(ζ)`. -/
def baryShiftedDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) : 𝕜 :=
  w j + (ζ - z j) * baryExclDen z w j ζ

/-- Definitional formula for `Papers.arxiv_2601_10667.baryShiftedDen`. -/
theorem baryShiftedDen_def {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryShiftedDen z w j ζ = w j + (ζ - z j) * baryExclDen z w j ζ := by rfl

@[simp]
theorem baryShiftedDen_self {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) :
    baryShiftedDen z w j (z j) = w j := by simp [baryShiftedDen_def]

@[simp]
theorem baryShiftedDen_zero_weights {m : ℕ} (z : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) (ζ : 𝕜) :
    baryShiftedDen z 0 j ζ = 0 := by simp [baryShiftedDen_def]

/-- Away from `z j`, `baryShiftedNum z f w j ζ = (ζ - z j) * baryNum z f w ζ`. -/
theorem baryShiftedNum_eq_sub_mul {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ζ ≠ z j) :
    baryShiftedNum z f w j ζ = (ζ - z j) * baryNum z f w ζ := by
  rw [baryShiftedNum_def, baryNum_eq_add_baryExclNum z f w j ζ, mul_add,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hζ)]

/-- Away from `z j`, `baryShiftedDen z w j ζ = (ζ - z j) * baryDen z w ζ`. -/
theorem baryShiftedDen_eq_sub_mul {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ζ ≠ z j) :
    baryShiftedDen z w j ζ = (ζ - z j) * baryDen z w ζ := by
  rw [baryShiftedDen_def, baryDen_eq_add_baryExclDen z w j ζ, mul_add,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hζ)]

/-- Pointwise shifted quotient representation of `baryEval` covering both off-node points and
the node `z j` itself. -/
theorem baryEval_eq_baryShifted_div {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) :
    baryEval z f w ζ = baryShiftedNum z f w j ζ / baryShiftedDen z w j ζ := by
  by_cases hzj : ζ = z j
  · subst hzj
    have hw : w j ≠ 0 := by simpa only [baryShiftedDen_self] using hden
    rw [baryEval_support hz hw, baryShiftedNum_self, baryShiftedDen_self, mul_div_cancel_left₀ _ hw]
  · have hall : ∀ k, ζ ≠ z k := fun k ↦ if hkj : k = j then hkj ▸ hzj else hζ k hkj
    rw [baryEval_of_forall_ne hall, baryShiftedNum_eq_sub_mul z f w j hzj,
      baryShiftedDen_eq_sub_mul z w j hzj, mul_div_mul_left _ _ (sub_ne_zero.mpr hzj)]

/-- Algebraic near-node split of `baryEval` isolating the `j`-th pole term. -/
theorem baryEval_eq_split {m : ℕ} {z f w : Fin (m + 1) → 𝕜} (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) :
    baryEval z f w ζ =
      (w j * f j / (ζ - z j) + baryExclNum z f w j ζ) *
        (w j / (ζ - z j) + baryExclDen z w j ζ)⁻¹ := by
  rw [baryEval_of_forall_ne hζ, div_eq_mul_inv, baryNum_eq_add_baryExclNum z f w j ζ,
    baryDen_eq_add_baryExclDen z w j ζ]

/-- Factorized near-node split of `baryEval` after factoring out `w j / (ζ - z j)` when
`w j ≠ 0`. -/
theorem baryEval_eq_factorized_split {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {j : Fin (m + 1)}
    {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) (hw : w j ≠ 0) :
    baryEval z f w ζ =
      (f j + ((ζ - z j) / w j) * baryExclNum z f w j ζ) *
        (1 + ((ζ - z j) / w j) * baryExclDen z w j ζ)⁻¹ := by
  rw [baryEval_eq_split j hζ]
  have hε : ζ - z j ≠ 0 := sub_ne_zero.mpr (hζ j)
  have heq : 1 + ((ζ - z j) / w j) * baryExclDen z w j ζ =
      ((ζ - z j) / w j) * (w j / (ζ - z j) + baryExclDen z w j ζ) := by
    field_simp [hw, hε]
  by_cases hden : w j / (ζ - z j) + baryExclDen z w j ζ = 0
  · have hden' : 1 + ((ζ - z j) / w j) * baryExclDen z w j ζ = 0 := by
      rw [heq, hden, mul_zero]
    rw [hden, hden', inv_zero, mul_zero, mul_zero]
  · have hden' : 1 + ((ζ - z j) / w j) * baryExclDen z w j ζ ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (div_ne_zero hε hw) hden
    field_simp [hw, hε, hden, hden']

end Algebraic

/-! ### Exact Bridges to `Complex.barycentric*` -/

section ComplexBridges

/-- `Papers.arxiv_2601_10667.baryNum` agrees over `ℂ` with `Complex.barycentricNum`. -/
theorem baryNum_eq_complex {m : ℕ} (z f w : Fin (m + 1) → ℂ) (ζ : ℂ) :
    baryNum z f w ζ = Complex.barycentricNum z f w ζ := by
  rw [baryNum_def, Complex.barycentricNum_def]

/-- `Papers.arxiv_2601_10667.baryDen` agrees over `ℂ` with `Complex.barycentricDen`. -/
theorem baryDen_eq_complex {m : ℕ} (z w : Fin (m + 1) → ℂ) (ζ : ℂ) :
    baryDen z w ζ = Complex.barycentricDen z w ζ := by
  rw [baryDen_def, Complex.barycentricDen_def]

/-- `Papers.arxiv_2601_10667.baryEval` agrees over `ℂ` with `Complex.barycentricEval`. -/
theorem baryEval_eq_complex {m : ℕ} (z f w : Fin (m + 1) → ℂ) (ζ : ℂ) :
    baryEval z f w ζ = Complex.barycentricEval z f w ζ := by
  rw [baryEval_def, Complex.barycentricEval_def, baryNum_eq_complex, baryDen_eq_complex]

end ComplexBridges

/-! ### Regularity, Derivatives, Near-Node Cancellation, and Shifted Formulas -/

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma eventually_forall_ne_erase_nhds {m : ℕ} {z : Fin (m + 1) → 𝕜}
    {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) :
    ∀ᶠ x in 𝓝 ζ, ∀ k ≠ j, x ≠ z k := by
  refine eventually_all.mpr fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    exact Eventually.of_forall fun _ h ↦ (h rfl).elim
  · exact Eventually.mono (isOpen_ne.mem_nhds (hζ k hkj)) fun _ hx _ ↦ hx

private lemma eventually_forall_ne_nhds {m : ℕ} {z : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) :
    ∀ᶠ x in 𝓝 ζ, ∀ k, x ≠ z k :=
  eventually_all.mpr fun k ↦ isOpen_ne.mem_nhds (hζ k)

private lemma contDiffAt_barySum_finset {m : ℕ} (s : Finset (Fin (m + 1))) (z g : Fin (m + 1) → 𝕜)
    {ζ : 𝕜} (hζ : ∀ k ∈ s, ζ ≠ z k) (n : WithTop ℕ∞) :
    ContDiffAt 𝕜 n (fun x ↦ ∑ k ∈ s, g k / (x - z k)) ζ := by
  refine ContDiffAt.sum fun k hk ↦ ?_
  exact contDiffAt_const.div ((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const)
    (sub_ne_zero.mpr (hζ k hk))

private lemma hasDerivAt_barySum_finset {m : ℕ} (s : Finset (Fin (m + 1))) (z g : Fin (m + 1) → 𝕜)
    {ζ : 𝕜} (hζ : ∀ k ∈ s, ζ ≠ z k) :
    HasDerivAt (fun x ↦ ∑ k ∈ s, g k / (x - z k)) (-(∑ k ∈ s, g k / (ζ - z k) ^ 2)) ζ := by
  have hterm : ∀ k ∈ s, HasDerivAt (fun x ↦ g k / (x - z k)) (-g k / (ζ - z k) ^ 2) ζ := by
    intro k hk
    have hsub : HasDerivAt (fun x : 𝕜 ↦ x - z k) 1 ζ := by
      simpa only [id_eq, sub_zero] using (hasDerivAt_id ζ).sub_const (z k)
    have hdiv := (hasDerivAt_const ζ (g k)).div hsub (sub_ne_zero.mpr (hζ k hk))
    convert hdiv using 1
    simp only [zero_mul, mul_one, zero_sub]
  simpa only [Finset.sum_neg_distrib, neg_div] using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_baryShifted_finset {m : ℕ} (z g : Fin (m + 1) → 𝕜) (j : Fin (m + 1))
    {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) :
    HasDerivAt (fun x ↦ g j + (x - z j) * ∑ k ∈ Finset.univ.erase j, g k / (x - z k))
      ((∑ k ∈ Finset.univ.erase j, g k / (ζ - z k)) +
        (ζ - z j) * deriv (fun x ↦ ∑ k ∈ Finset.univ.erase j, g k / (x - z k)) ζ) ζ := by
  have hsum : HasDerivAt (fun x ↦ ∑ k ∈ Finset.univ.erase j, g k / (x - z k))
      (-(∑ k ∈ Finset.univ.erase j, g k / (ζ - z k) ^ 2)) ζ :=
    hasDerivAt_barySum_finset (Finset.univ.erase j) z g fun k hk ↦
      hζ k (Finset.ne_of_mem_erase hk)
  have hlin : HasDerivAt (fun x : 𝕜 ↦ x - z j) 1 ζ := by
    simpa only [id_eq, sub_zero] using (hasDerivAt_id ζ).sub_const (z j)
  have hmul : HasDerivAt
      (fun x ↦ g j + (x - z j) * ∑ k ∈ Finset.univ.erase j, g k / (x - z k))
      (1 * (∑ k ∈ Finset.univ.erase j, g k / (ζ - z k)) +
        (ζ - z j) * -(∑ k ∈ Finset.univ.erase j, g k / (ζ - z k) ^ 2)) ζ :=
    (hlin.mul hsum).const_add (g j)
  rw [hsum.deriv]
  simpa only [one_mul] using hmul

/-- Smoothness (`ContDiffAt 𝕜 s`) of `baryExclNum` whenever `ζ ≠ z k` for all `k ≠ j`. -/
theorem contDiffAt_baryExclNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (baryExclNum z f w j) ζ :=
  contDiffAt_barySum_finset (Finset.univ.erase j) z (fun k ↦ w k * f k)
    (fun k hk ↦ hζ k (Finset.ne_of_mem_erase hk)) s

/-- Smoothness (`ContDiffAt 𝕜 s`) of `baryExclDen` whenever `ζ ≠ z k` for all `k ≠ j`. -/
theorem contDiffAt_baryExclDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (baryExclDen z w j) ζ :=
  contDiffAt_barySum_finset (Finset.univ.erase j) z w
    (fun k hk ↦ hζ k (Finset.ne_of_mem_erase hk)) s

/-- Smoothness (`ContDiffAt 𝕜 s`) of `baryShiftedNum` whenever `ζ ≠ z k` for all `k ≠ j`. -/
theorem contDiffAt_baryShiftedNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (baryShiftedNum z f w j) ζ :=
  contDiffAt_const.add
    (((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const).mul (contDiffAt_baryExclNum z f w j hζ s))

/-- Smoothness (`ContDiffAt 𝕜 s`) of `baryShiftedDen` whenever `ζ ≠ z k` for all `k ≠ j`. -/
theorem contDiffAt_baryShiftedDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (baryShiftedDen z w j) ζ :=
  contDiffAt_const.add
    (((contDiffAt_id (𝕜 := 𝕜)).sub contDiffAt_const).mul (contDiffAt_baryExclDen z w j hζ s))

/-- Local identification of `baryEval z f w` with the shifted quotient
`baryShiftedNum z f w j / baryShiftedDen z w j` on a neighborhood of `ζ`, covering both
`ζ ≠ z j` and `ζ = z j`. -/
theorem baryEval_eventuallyEq_baryShifted_div {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) :
    baryEval z f w =ᶠ[𝓝 ζ] fun x ↦ baryShiftedNum z f w j x / baryShiftedDen z w j x := by
  have hcont : ContinuousAt (baryShiftedDen z w j) ζ :=
    (contDiffAt_baryShiftedDen z w j hζ 0).continuousAt
  have hden_nhds : ∀ᶠ x in 𝓝 ζ, baryShiftedDen z w j x ≠ 0 := hcont.eventually_ne hden
  filter_upwards [eventually_forall_ne_erase_nhds hζ, hden_nhds] with x hx hdenx
  exact baryEval_eq_baryShifted_div hz hx hdenx

/-- Arbitrary-order regularity (`ContDiffAt 𝕜 s`) of `baryEval` wherever `∀ k ≠ j, ζ ≠ z k` and
`baryShiftedDen z w j ζ ≠ 0`, covering both off-node points and interpolation nodes. -/
theorem contDiffAt_baryEval {m : ℕ} {z f w : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) (hden : baryShiftedDen z w j ζ ≠ 0)
    (s : WithTop ℕ∞) :
    ContDiffAt 𝕜 s (baryEval z f w) ζ := by
  have hdiv : ContDiffAt 𝕜 s (fun x ↦ baryShiftedNum z f w j x / baryShiftedDen z w j x) ζ :=
    (contDiffAt_baryShiftedNum z f w j hζ s).div (contDiffAt_baryShiftedDen z w j hζ s) hden
  exact hdiv.congr_of_eventuallyEq (baryEval_eventuallyEq_baryShifted_div hz hζ hden)

/-- Explicit `HasDerivAt` formula for `baryNum` away from all support nodes. -/
theorem hasDerivAt_baryNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) :
    HasDerivAt (baryNum z f w) (-(∑ k, w k * f k / (ζ - z k) ^ 2)) ζ :=
  hasDerivAt_barySum_finset Finset.univ z (fun k ↦ w k * f k) fun k _ ↦ hζ k

/-- Derivative formula for `baryNum` away from all support nodes. -/
theorem deriv_baryNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) :
    deriv (baryNum z f w) ζ = -(∑ k, w k * f k / (ζ - z k) ^ 2) :=
  (hasDerivAt_baryNum z f w hζ).deriv

/-- Explicit `HasDerivAt` formula for `baryDen` away from all support nodes. -/
theorem hasDerivAt_baryDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) :
    HasDerivAt (baryDen z w) (-(∑ k, w k / (ζ - z k) ^ 2)) ζ :=
  hasDerivAt_barySum_finset Finset.univ z w fun k _ ↦ hζ k

/-- Derivative formula for `baryDen` away from all support nodes. -/
theorem deriv_baryDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) :
    deriv (baryDen z w) ζ = -(∑ k, w k / (ζ - z k) ^ 2) :=
  (hasDerivAt_baryDen z w hζ).deriv

/-- Explicit `HasDerivAt` formula for `baryExclNum` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem hasDerivAt_baryExclNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    HasDerivAt (baryExclNum z f w j)
      (-(∑ k ∈ Finset.univ.erase j, w k * f k / (ζ - z k) ^ 2)) ζ :=
  hasDerivAt_barySum_finset (Finset.univ.erase j) z (fun k ↦ w k * f k)
    fun k hk ↦ hζ k (Finset.ne_of_mem_erase hk)

/-- Derivative formula for `baryExclNum` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem deriv_baryExclNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    deriv (baryExclNum z f w j) ζ = -(∑ k ∈ Finset.univ.erase j, w k * f k / (ζ - z k) ^ 2) :=
  (hasDerivAt_baryExclNum z f w j hζ).deriv

/-- Explicit `HasDerivAt` formula for `baryExclDen` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem hasDerivAt_baryExclDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    HasDerivAt (baryExclDen z w j) (-(∑ k ∈ Finset.univ.erase j, w k / (ζ - z k) ^ 2)) ζ :=
  hasDerivAt_barySum_finset (Finset.univ.erase j) z w
    fun k hk ↦ hζ k (Finset.ne_of_mem_erase hk)

/-- Derivative formula for `baryExclDen` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem deriv_baryExclDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    deriv (baryExclDen z w j) ζ = -(∑ k ∈ Finset.univ.erase j, w k / (ζ - z k) ^ 2) :=
  (hasDerivAt_baryExclDen z w j hζ).deriv

/-- Explicit `HasDerivAt` formula for `baryShiftedNum` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem hasDerivAt_baryShiftedNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    HasDerivAt (baryShiftedNum z f w j)
      (baryExclNum z f w j ζ + (ζ - z j) * deriv (baryExclNum z f w j) ζ) ζ :=
  hasDerivAt_baryShifted_finset z (fun k ↦ w k * f k) j hζ

/-- Derivative formula for `baryShiftedNum` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem deriv_baryShiftedNum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    deriv (baryShiftedNum z f w j) ζ =
      baryExclNum z f w j ζ + (ζ - z j) * deriv (baryExclNum z f w j) ζ :=
  (hasDerivAt_baryShiftedNum z f w j hζ).deriv

/-- Explicit `HasDerivAt` formula for `baryShiftedDen` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem hasDerivAt_baryShiftedDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    HasDerivAt (baryShiftedDen z w j)
      (baryExclDen z w j ζ + (ζ - z j) * deriv (baryExclDen z w j) ζ) ζ :=
  hasDerivAt_baryShifted_finset z w j hζ

/-- Derivative formula for `baryShiftedDen` whenever `∀ k ≠ j, ζ ≠ z k`. -/
theorem deriv_baryShiftedDen {m : ℕ} (z w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜}
    (hζ : ∀ k ≠ j, ζ ≠ z k) :
    deriv (baryShiftedDen z w j) ζ =
      baryExclDen z w j ζ + (ζ - z j) * deriv (baryExclDen z w j) ζ :=
  (hasDerivAt_baryShiftedDen z w j hζ).deriv

/-- Schneider--Werner first-derivative `HasDerivAt` formula away from all support nodes. -/
theorem hasDerivAt_baryEval_of_forall_ne {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    HasDerivAt (baryEval z f w)
      ((deriv (baryNum z f w) ζ - baryEval z f w ζ * deriv (baryDen z w) ζ) / baryDen z w ζ)
      ζ := by
  have hN := hasDerivAt_baryNum z f w hζ
  have hD := hasDerivAt_baryDen z w hζ
  have hdiv := hN.div hD hden
  have heq_ev : baryEval z f w =ᶠ[𝓝 ζ] fun x ↦ baryNum z f w x / baryDen z w x := by
    filter_upwards [eventually_forall_ne_nhds hζ] with x hx
    exact baryEval_of_forall_ne hx
  refine (hdiv.congr_of_eventuallyEq heq_ev).congr_deriv ?_
  rw [hN.deriv, hD.deriv, baryEval_of_forall_ne hζ]
  field_simp [hden]

/-- Schneider--Werner first-derivative formula away from all support nodes. -/
theorem deriv_baryEval_eq_schneiderWerner {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    deriv (baryEval z f w) ζ =
      (deriv (baryNum z f w) ζ - baryEval z f w ζ * deriv (baryDen z w) ζ) / baryDen z w ζ :=
  (hasDerivAt_baryEval_of_forall_ne hζ hden).deriv

/-- Sum-form Schneider--Werner first-derivative `HasDerivAt` formula away from all support
nodes. -/
theorem hasDerivAt_baryEval_of_forall_ne_sum {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    HasDerivAt (baryEval z f w)
      ((∑ k, w k * (baryEval z f w ζ - f k) / (ζ - z k) ^ 2) / baryDen z w ζ) ζ := by
  have hsw := hasDerivAt_baryEval_of_forall_ne (f := f) hζ hden
  refine hsw.congr_deriv ?_
  rw [deriv_baryNum z f w hζ, deriv_baryDen z w hζ]
  congr 1
  rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_neg_distrib, add_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Near-node $O((\zeta - z_j)^2)$ expansion of `baryEval` around `z j` using `N_j(ζ)` and
`D_j(ζ)`. -/
theorem baryEval_isBigO_sq_nhds {m : ℕ} {z f w : Fin (m + 1) → 𝕜} (hz : Function.Injective z)
    {j : Fin (m + 1)} (hw : w j ≠ 0) :
    (fun ζ ↦ baryEval z f w ζ -
      (f j + ((baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) / w j) * (ζ - z j)))
      =O[𝓝 (z j)] fun ζ ↦ (ζ - z j) ^ 2 := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  have hden0 : baryShiftedDen z w j (z j) ≠ 0 := by simpa only [baryShiftedDen_self] using hw
  have hev : baryEval z f w =ᶠ[𝓝 (z j)]
      fun ζ ↦ baryShiftedNum z f w j ζ / baryShiftedDen z w j ζ :=
    baryEval_eventuallyEq_baryShifted_div hz h_excl hden0
  have hden_nhds : ∀ᶠ ζ in 𝓝 (z j), baryShiftedDen z w j ζ ≠ 0 :=
    (contDiffAt_baryShiftedDen z w j h_excl 0).continuousAt.eventually_ne hden0
  let K : 𝕜 → 𝕜 := fun ζ ↦
    -(baryExclDen z w j ζ * (baryExclNum z f w j ζ - f j * baryExclDen z w j ζ)) /
      (w j * baryShiftedDen z w j ζ)
  have hK_cont : ContinuousAt K (z j) := by
    have hN := (contDiffAt_baryExclNum z f w j h_excl 0).continuousAt
    have hD := (contDiffAt_baryExclDen z w j h_excl 0).continuousAt
    have hSD := (contDiffAt_baryShiftedDen z w j h_excl 0).continuousAt
    exact ((hD.mul (hN.sub (continuousAt_const.mul hD))).neg).div
      (continuousAt_const.mul hSD) (mul_ne_zero hw hden0)
  have hK_bigO : K =O[𝓝 (z j)] fun _ ↦ (1 : 𝕜) :=
    Asymptotics.isBigO_const_of_tendsto hK_cont.tendsto one_ne_zero
  have hsq : (fun ζ ↦ K ζ * (ζ - z j) ^ 2) =O[𝓝 (z j)] fun ζ ↦ (ζ - z j) ^ 2 := by
    simpa only [one_mul] using hK_bigO.mul (Asymptotics.isBigO_refl (fun ζ ↦ (ζ - z j) ^ 2) _)
  refine hsq.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev, hden_nhds] with ζ hζ hζ_den
  have hnum_eq : baryShiftedNum z f w j ζ -
      (f j + ((baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) / w j) * (ζ - z j)) *
        baryShiftedDen z w j ζ =
      -(baryExclDen z w j ζ * (baryExclNum z f w j ζ - f j * baryExclDen z w j ζ)) / w j *
        (ζ - z j) ^ 2 := by
    rw [baryShiftedNum_def, baryShiftedDen_def]; field_simp [hw]; ring
  have hsub_div : baryShiftedNum z f w j ζ / baryShiftedDen z w j ζ -
      (f j + ((baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) / w j) * (ζ - z j)) =
      (baryShiftedNum z f w j ζ -
        (f j + ((baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) / w j) * (ζ - z j)) *
          baryShiftedDen z w j ζ) / baryShiftedDen z w j ζ := by
    field_simp [hζ_den]
  rw [hζ, hsub_div, hnum_eq]; simp only [K]; ring

/-- Near-node $O((\zeta - z_j)^2)$ expansion of `baryEval` around `z j` with the constant
first-order coefficient `(N_j(z j) - f j * D_j(z j)) / w j`. -/
theorem baryEval_isBigO_sq_nhds_const {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    (fun ζ ↦ baryEval z f w ζ -
      (f j + ((baryExclNum z f w j (z j) - f j * baryExclDen z w j (z j)) / w j) *
        (ζ - z j)))
      =O[𝓝 (z j)] fun ζ ↦ (ζ - z j) ^ 2 := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  have hlin : (fun ζ ↦ (baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) -
      (baryExclNum z f w j (z j) - f j * baryExclDen z w j (z j)))
      =O[𝓝 (z j)] fun ζ ↦ ζ - z j :=
    ((hasDerivAt_baryExclNum z f w j h_excl).sub
      ((hasDerivAt_baryExclDen z w j h_excl).const_mul (f j))).isBigO_sub
  have hdiff : (fun ζ ↦ ((baryExclNum z f w j ζ - f j * baryExclDen z w j ζ) / w j) * (ζ - z j) -
      ((baryExclNum z f w j (z j) - f j * baryExclDen z w j (z j)) / w j) * (ζ - z j))
      =O[𝓝 (z j)] fun ζ ↦ (ζ - z j) ^ 2 := by
    have hcoeff := (hlin.const_mul_left (w j)⁻¹).mul (Asymptotics.isBigO_refl (fun ζ ↦ ζ - z j) _)
    exact hcoeff.congr' (Eventually.of_forall fun ζ ↦ by ring)
      (Eventually.of_forall fun ζ ↦ by ring)
  exact ((baryEval_isBigO_sq_nhds (f := f) hz hw).add hdiff).congr'
    (Eventually.of_forall fun ζ ↦ by ring) EventuallyEq.rfl

/-- Exact decomposition of `deriv (baryNum z f w) ζ - baryEval z f w ζ * deriv (baryDen z w) ζ`
with the true plus signs on `deriv (baryExclNum z f w j) ζ` and `deriv (baryExclDen z w j) ζ`. -/
theorem deriv_baryNum_sub_baryEval_mul_deriv_baryDen_eq {m : ℕ} (z f w : Fin (m + 1) → 𝕜)
    (j : Fin (m + 1)) {ζ : 𝕜} (hζ : ∀ k, ζ ≠ z k) :
    deriv (baryNum z f w) ζ - baryEval z f w ζ * deriv (baryDen z w) ζ =
      (-w j * f j / (ζ - z j) ^ 2 + deriv (baryExclNum z f w j) ζ) -
        baryEval z f w ζ * (-w j / (ζ - z j) ^ 2 + deriv (baryExclDen z w j) ζ) := by
  have h_excl : ∀ k ≠ j, ζ ≠ z k := fun k _ ↦ hζ k
  rw [deriv_baryNum z f w hζ, deriv_baryDen z w hζ, deriv_baryExclNum z f w j h_excl,
    deriv_baryExclDen z w j h_excl]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

private lemma differentiableAt_baryEval_node {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    DifferentiableAt 𝕜 (baryEval z f w) (z j) :=
  (contDiffAt_baryEval hz (fun k hk ↦ (hz.ne hk).symm)
    (by simpa only [baryShiftedDen_self] using hw) 1).differentiableAt one_ne_zero

/-- Near-node asymptotic expansion of `deriv (baryNum z f w) ζ -
baryEval z f w ζ * deriv (baryDen z w) ζ` around `z j` in terms of `+ N_j'(ζ)` and `+ D_j'(ζ)`,
where the literal remainder `g ζ = baryEval z f w ζ - f j` satisfies
`g =O[𝓝 (z j)] (fun ζ ↦ ζ - z j)`. -/
theorem exists_isBigO_bary_eq7 {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    ∃ g : 𝕜 → 𝕜, g =O[𝓝 (z j)] (fun ζ ↦ ζ - z j) ∧
      ∀ᶠ ζ in 𝓝[≠] (z j),
        deriv (baryNum z f w) ζ - baryEval z f w ζ * deriv (baryDen z w) ζ =
          (-w j * f j / (ζ - z j) ^ 2 + deriv (baryExclNum z f w j) ζ) -
            (f j + g ζ) * (-w j / (ζ - z j) ^ 2 + deriv (baryExclDen z w j) ζ) := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  refine ⟨fun ζ ↦ baryEval z f w ζ - f j, ?_, ?_⟩
  · simpa only [baryEval_support hz hw] using (differentiableAt_baryEval_node hz hw).isBigO_sub
  · have hall_ne : ∀ᶠ ζ in 𝓝[≠] (z j), ∀ k, ζ ≠ z k := by
      filter_upwards [(eventually_forall_ne_erase_nhds h_excl).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with ζ hζ hzj k
      exact if hkj : k = j then hkj ▸ hzj else hζ k hkj
    filter_upwards [hall_ne] with ζ hζ
    rw [deriv_baryNum_sub_baryEval_mul_deriv_baryDen_eq z f w j hζ, add_sub_cancel]

/-- Cancellation-free double-sum numerator identity:
`N'(ζ) * D(ζ) - N(ζ) * D'(ζ) = ∑ j, ∑ k, w j * w k * (f k - f j) / ((ζ - z j)^2 * (ζ - z k))`. -/
theorem deriv_baryNum_mul_baryDen_sub_eq_double_sum {m : ℕ} (z f w : Fin (m + 1) → 𝕜) {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) :
    deriv (baryNum z f w) ζ * baryDen z w ζ - baryNum z f w ζ * deriv (baryDen z w) ζ =
      ∑ j, ∑ k, w j * w k * (f k - f j) / ((ζ - z j) ^ 2 * (ζ - z k)) := by
  rw [deriv_baryNum z f w hζ, deriv_baryDen z w hζ, baryNum_def, baryDen_def]
  have h1 : (-(∑ j, w j * f j / (ζ - z j) ^ 2)) * (∑ k, w k / (ζ - z k)) =
      ∑ j, ∑ k, -(w j * f j / (ζ - z j) ^ 2 * (w k / (ζ - z k))) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have h2 : (∑ k, w k * f k / (ζ - z k)) * (-(∑ j, w j / (ζ - z j) ^ 2)) =
      ∑ j, ∑ k, -(w j / (ζ - z j) ^ 2 * (w k * f k / (ζ - z k))) := by
    rw [mul_neg, mul_comm, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnej : ζ - z j ≠ 0 := sub_ne_zero.mpr (hζ j)
  have hnek : ζ - z k ≠ 0 := sub_ne_zero.mpr (hζ k)
  field_simp [hnej, hnek]; ring

/-- Double-sum formula for `deriv (baryEval z f w) ζ` away from all support nodes. -/
theorem deriv_baryEval_eq_double_sum {m : ℕ} {z f w : Fin (m + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    deriv (baryEval z f w) ζ =
      (∑ j, ∑ k, w j * w k * (f k - f j) / ((ζ - z j) ^ 2 * (ζ - z k))) /
        baryDen z w ζ ^ 2 := by
  rw [deriv_baryEval_eq_schneiderWerner hζ hden, baryEval_of_forall_ne hζ,
    ← deriv_baryNum_mul_baryDen_sub_eq_double_sum z f w hζ]
  field_simp [hden]

/-- Shifted first-derivative `HasDerivAt` formula valid for all `ζ` with `∀ k ≠ j, ζ ≠ z k`
and `baryShiftedDen z w j ζ ≠ 0`, including `ζ = z j`. -/
theorem hasDerivAt_baryEval_eq_shifted_sw1 {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) :
    HasDerivAt (baryEval z f w)
      ((deriv (baryShiftedNum z f w j) ζ -
          baryEval z f w ζ * deriv (baryShiftedDen z w j) ζ) /
        baryShiftedDen z w j ζ) ζ := by
  have hN := hasDerivAt_baryShiftedNum z f w j hζ
  have hD := hasDerivAt_baryShiftedDen z w j hζ
  refine ((hN.div hD hden).congr_of_eventuallyEq
    (baryEval_eventuallyEq_baryShifted_div hz hζ hden)).congr_deriv ?_
  rw [baryEval_eq_baryShifted_div hz hζ hden, deriv_baryShiftedNum z f w j hζ,
    deriv_baryShiftedDen z w j hζ]
  field_simp [hden]

/-- Shifted first-derivative formula valid for all `ζ` with `∀ k ≠ j, ζ ≠ z k` and
`baryShiftedDen z w j ζ ≠ 0`, including `ζ = z j`. -/
theorem deriv_baryEval_eq_shifted_sw1 {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k)
    (hden : baryShiftedDen z w j ζ ≠ 0) :
    deriv (baryEval z f w) ζ =
      (deriv (baryShiftedNum z f w j) ζ -
          baryEval z f w ζ * deriv (baryShiftedDen z w j) ζ) /
        baryShiftedDen z w j ζ :=
  (hasDerivAt_baryEval_eq_shifted_sw1 hz hζ hden).deriv

/-- Exact numerator expansion for the shifted first-derivative formula in terms of
`N_j`, `N_j'`, `D_j`, and `D_j'`. -/
theorem deriv_baryShiftedNum_sub_baryEval_mul_deriv_baryShiftedDen_eq {m : ℕ}
    (z f w : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) {ζ : 𝕜} (hζ : ∀ k ≠ j, ζ ≠ z k) :
    deriv (baryShiftedNum z f w j) ζ - baryEval z f w ζ * deriv (baryShiftedDen z w j) ζ =
      (baryExclNum z f w j ζ + (ζ - z j) * deriv (baryExclNum z f w j) ζ) -
        baryEval z f w ζ *
          (baryExclDen z w j ζ + (ζ - z j) * deriv (baryExclDen z w j) ζ) := by
  rw [deriv_baryShiftedNum z f w j hζ, deriv_baryShiftedDen z w j hζ]

/-- Near-node Landau expansion of the shifted numerator `Ñ_j'(ζ) - r(ζ) D̃_j'(ζ)` around `z j`. -/
theorem exists_isBigO_shifted_sw1_num {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    ∃ g : 𝕜 → 𝕜, g =O[𝓝 (z j)] (fun ζ ↦ ζ - z j) ∧
      ∀ᶠ ζ in 𝓝 (z j),
        deriv (baryShiftedNum z f w j) ζ - baryEval z f w ζ * deriv (baryShiftedDen z w j) ζ =
          (baryExclNum z f w j ζ + (ζ - z j) * deriv (baryExclNum z f w j) ζ) -
            (f j + g ζ) *
              (baryExclDen z w j ζ + (ζ - z j) * deriv (baryExclDen z w j) ζ) := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  refine ⟨fun ζ ↦ baryEval z f w ζ - f j, ?_, ?_⟩
  · simpa only [baryEval_support hz hw] using (differentiableAt_baryEval_node hz hw).isBigO_sub
  · filter_upwards [eventually_forall_ne_erase_nhds h_excl] with ζ hζ
    rw [deriv_baryShiftedNum_sub_baryEval_mul_deriv_baryShiftedDen_eq z f w j hζ, add_sub_cancel]

/-- Nodal Schneider--Werner `HasDerivAt` formula at a support node `z j` with `w j ≠ 0`. -/
theorem hasDerivAt_baryEval_support {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    HasDerivAt (baryEval z f w)
      ((∑ k ∈ Finset.univ.erase j, w k * (f k - f j) / (z j - z k)) / w j) (z j) := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  have hden0 : baryShiftedDen z w j (z j) ≠ 0 := by
    simpa only [baryShiftedDen_self] using hw
  have hsw := hasDerivAt_baryEval_eq_shifted_sw1 (f := f) hz h_excl hden0
  refine hsw.congr_deriv ?_
  rw [deriv_baryShiftedNum z f w j h_excl, deriv_baryShiftedDen z w j h_excl,
    baryShiftedDen_self, baryEval_support hz hw]
  simp only [sub_self, zero_mul, add_zero, baryExclNum_sub_mul_baryExclDen]

/-- Nodal Schneider--Werner formula `r'(z j) = (N_j(z j) - f j * D_j(z j)) / w j`. -/
theorem deriv_baryEval_support_eq_excl {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    deriv (baryEval z f w) (z j) =
      (baryExclNum z f w j (z j) - f j * baryExclDen z w j (z j)) / w j := by
  rw [(hasDerivAt_baryEval_support hz hw).deriv, baryExclNum_sub_mul_baryExclDen]

/-- Nodal Schneider--Werner derivative formula at a support node `z j` with `w j ≠ 0`. -/
theorem deriv_baryEval_support {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    deriv (baryEval z f w) (z j) =
      (∑ k ∈ Finset.univ.erase j, w k * (f k - f j) / (z j - z k)) / w j :=
  (hasDerivAt_baryEval_support hz hw).deriv

/-- Limit of the first derivative `deriv (baryEval z f w) ζ` as `ζ → z j`, recovering the
nodal Schneider--Werner derivative formula. -/
theorem tendsto_deriv_baryEval_support {m : ℕ} {z f w : Fin (m + 1) → 𝕜}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    Tendsto (deriv (baryEval z f w)) (𝓝 (z j))
      (𝓝 ((∑ k ∈ Finset.univ.erase j, w k * (f k - f j) / (z j - z k)) / w j)) := by
  have h_excl : ∀ k ≠ j, z j ≠ z k := fun k hk ↦ (hz.ne hk).symm
  have hden0 : baryShiftedDen z w j (z j) ≠ 0 := by
    simpa only [baryShiftedDen_self] using hw
  have hcont : ContinuousAt (deriv (baryEval z f w)) (z j) :=
    ((contDiffAt_baryEval (f := f) hz h_excl hden0 2).derivWithin (m := 1) le_rfl).continuousAt
  simpa only [deriv_baryEval_support (f := f) hz hw] using hcont.tendsto

end Analytic

/-! ### Complex Derivative Bridges and Intended-Domain Witnesses -/

section ComplexDerivativeAndWitnesses

/-- Complex Schneider--Werner off-node derivative formula obtained directly via
`Complex.hasDerivAt_barycentricEval_of_ne`. -/
theorem hasDerivAt_baryEval_of_ne_complex {m : ℕ} {z f w : Fin (m + 1) → ℂ} {ζ : ℂ}
    (hζ : ζ ∉ Set.range z) (hden : baryDen z w ζ ≠ 0) :
    HasDerivAt (baryEval z f w)
      ((∑ k, w k * (baryEval z f w ζ - f k) / (ζ - z k) ^ 2) / baryDen z w ζ) ζ := by
  have hb : baryEval z f w = Complex.barycentricEval z f w :=
    funext (baryEval_eq_complex z f w)
  have hd : Complex.barycentricDen z w ζ ≠ 0 := by
    rwa [← baryDen_eq_complex]
  simpa only [hb, baryEval_eq_complex, baryDen_eq_complex] using
    Complex.hasDerivAt_barycentricEval_of_ne hζ hd

/-- Complex Schneider--Werner nodal derivative formula obtained directly via
`Complex.hasDerivAt_barycentricEval_support`. -/
theorem hasDerivAt_baryEval_support_complex {m : ℕ} {z f w : Fin (m + 1) → ℂ}
    (hz : Function.Injective z) {j : Fin (m + 1)} (hw : w j ≠ 0) :
    HasDerivAt (baryEval z f w)
      (-(∑ k ∈ Finset.univ.erase j, w k * (f j - f k) / (z j - z k)) / w j) (z j) := by
  have hb : baryEval z f w = Complex.barycentricEval z f w :=
    funext (baryEval_eq_complex z f w)
  simpa only [hb] using Complex.hasDerivAt_barycentricEval_support hz hw

/-- Non-degenerate 3-node complex sanity witness (`m = 2`) with distinct nodes, nonconstant
nodal values, and nonzero weights verifying interpolation at all three nodes, agreement of
double-sum and shifted `sw1mod` with `deriv (baryEval z f w) 2`, and the nodal derivative at
`z 1 = 0`. -/
theorem bary_three_node_witness :
    let z : Fin 3 → ℂ := ![-1, 0, 1]
    let f : Fin 3 → ℂ := ![0, 1, 3]
    let w : Fin 3 → ℂ := ![1, 2, 3]
    let j : Fin 3 := 1
    let ζ : ℂ := 2
    Function.Injective z ∧
      f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ (∀ k, w k ≠ 0) ∧
      (∀ k, baryEval z f w (z k) = f k) ∧
      (∀ k, ζ ≠ z k) ∧ baryDen z w ζ ≠ 0 ∧ baryShiftedDen z w j ζ ≠ 0 ∧
      baryEval z f w ζ = 30 / 13 ∧
      (∑ a, ∑ b, w a * w b * (f b - f a) / ((ζ - z a) ^ 2 * (ζ - z b))) /
          baryDen z w ζ ^ 2 =
        (deriv (baryShiftedNum z f w j) ζ -
            baryEval z f w ζ * deriv (baryShiftedDen z w j) ζ) /
          baryShiftedDen z w j ζ ∧
      deriv (baryEval z f w) ζ = -7 / 26 ∧
      deriv (baryEval z f w) (z j) = -7 / 2 ∧
      deriv (baryEval z f w) (z j) =
        (∑ k ∈ Finset.univ.erase j, w k * (f k - f j) / (z j - z k)) / w j := by
  intro z f w j ζ
  have hz : Function.Injective z := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z] at hab
    all_goals first | rfl | norm_num at hab
  have hf01 : f 0 ≠ f 1 := by simp [f]
  have hf12 : f 1 ≠ f 2 := by simp [f]
  have hw : ∀ k, w k ≠ 0 := by
    intro k
    fin_cases k <;> simp [w]
  have hinterp : ∀ k, baryEval z f w (z k) = f k := fun k ↦ baryEval_support hz (hw k)
  have hζ : ∀ k, ζ ≠ z k := by
    intro k
    fin_cases k <;> simp [z, ζ]; norm_num
  have hden : baryDen z w ζ ≠ 0 := by
    rw [baryDen_def, Fin.sum_univ_three]
    simp [z, w, ζ]
    norm_num
  have hshden : baryShiftedDen z w j ζ ≠ 0 := by
    rw [baryShiftedDen_eq_sub_mul z w j (hζ j)]
    exact mul_ne_zero (sub_ne_zero.mpr (hζ j)) hden
  have heval : baryEval z f w ζ = 30 / 13 := by
    rw [baryEval_of_forall_ne hζ, baryNum_def, baryDen_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [z, f, w, ζ]
    norm_num
  have hds := deriv_baryEval_eq_double_sum (f := f) hζ hden
  have hsh := deriv_baryEval_eq_shifted_sw1 (f := f) hz (fun k _ ↦ hζ k) hshden
  have hderiv_off : deriv (baryEval z f w) ζ = -7 / 26 := by
    rw [deriv_baryEval_eq_schneiderWerner hζ hden, deriv_baryNum z f w hζ,
      deriv_baryDen z w hζ, heval, baryDen_def, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [z, f, w, ζ]
    norm_num
  have hnodal := deriv_baryEval_support (f := f) hz (hw j)
  have hderiv_nodal : deriv (baryEval z f w) (z j) = -7 / 2 := by
    rw [hnodal]
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    simp only [j, herase]
    rw [Finset.sum_pair (by decide)]
    simp [z, f, w, Fin.isValue]
    norm_num
  refine ⟨hz, hf01, hf12, hw, hinterp, hζ, hden, hshden, heval, ?_, hderiv_off, hderiv_nodal,
    hnodal⟩
  rw [← hds, ← hsh]

end ComplexDerivativeAndWitnesses

end Papers.arxiv_2601_10667

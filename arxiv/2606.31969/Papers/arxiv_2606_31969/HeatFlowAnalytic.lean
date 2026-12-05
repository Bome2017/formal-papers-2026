module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2606_31969.TruncatedTransition

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Extended Heat Flow, Entire Analyticity, and Index-Reversal Symmetry

This module defines the infinite-level upper and lower transition matrices $G^+(\beta)$ and
$G^-(\beta)$, the upper and lower heat flows $Q_{\mathrm{A}}^+(\beta)$ and
$Q_{\mathrm{A}}^-(\beta)$, their entire complex extensions, and the continuous extended heat flow
$\bar Q_{\mathrm{A}}(\beta)$ across all $\beta \in \mathbb{R}$, following Joye and Merkli,
*The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`), Subsection 3.2 and
Appendix A.2.

## Main declarations

- `upperTransitionMatrix`, `lowerTransitionMatrix`, `upperTransitionMatrix_zero`,
  `lowerTransitionMatrix_zero`: infinite-level transition matrices $G^+(\beta)$ and $G^-(\beta)$.
- `upperHeatFlow`, `lowerHeatFlow`, `extendedHeatFlow`, `upperHeatFlowℂ`, `lowerHeatFlowℂ`:
  upper, lower, and extended heat flows and their complex extensions.
- `analyticOnNhd_upperHeatFlow`, `analyticOnNhd_lowerHeatFlow`, `analyticOnNhd_upperHeatFlowℂ`,
  `analyticOnNhd_lowerHeatFlowℂ`, `continuous_extendedHeatFlow`: entire analyticity of both
  branches and global continuity across $\beta = 0$.
- `revVec`, `revNeg`, `strictMono_revNeg`, `lowerTransitionMatrix_eq_upperTransitionMatrix_revVec`,
  `lowerHeatFlow_eq_upperHeatFlow_revVec`, `lowerHeatFlow_eq_neg_upperHeatFlow_revNeg`:
  index-reversal and negated-reversal symmetries.
- `sum_upperTransitionMatrix_eq_upperHeatFlow`, `sum_lowerTransitionMatrix_eq_lowerHeatFlow`,
  `upperHeatFlow_zero`, `lowerHeatFlow_zero`, `upperHeatFlow_zero_eq_lowerHeatFlow_zero`,
  `extendedHeatFlow_zero_of_sum_eq_one`: exact summation-by-parts identities and $\beta = 0$
  values.

## Source correspondence

Corresponds to Subsection 3.2 and Appendix A.2 of
`arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2606_31969

section ExtendedHeatFlow

/-- Infinite-level upper ($\beta \ge 0$) transition matrix $G^+(\beta)$. -/
def upperTransitionMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦
    Real.exp (β * ε j') *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) *
          (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
      ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d)))

/-- Definitional expansion of `upperTransitionMatrix`. -/
theorem upperTransitionMatrix_def {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    upperTransitionMatrix ε β =
      Matrix.of fun j j' ↦
        Real.exp (β * ε j') *
          ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
            ((s.1 + 1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
          ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d))) := by
  rfl

/-- Entrywise evaluation of `upperTransitionMatrix`. -/
@[simp, grind =]
theorem upperTransitionMatrix_apply {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    upperTransitionMatrix ε β j j' =
      Real.exp (β * ε j') *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((s.1 + 1 : ℝ)⁻¹) *
            (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
        ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d))) := by
  rfl

/-- Infinite-level lower ($\beta \le 0$) transition matrix $G^-(\beta)$. -/
def lowerTransitionMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦
    Real.exp (β * ε j') *
      (-(∑ s : Fin d, if h : s.1 < (min j j').1 then
        ((d - 1 - s.1 : ℝ)⁻¹) *
          (Real.exp (-β * ε s) -
            Real.exp (-β * ε
              ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)) else 0) +
      ((d : ℝ)⁻¹) * Real.exp (-β * ε 0))

/-- Definitional expansion of `lowerTransitionMatrix`. -/
theorem lowerTransitionMatrix_def {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    lowerTransitionMatrix ε β =
      Matrix.of fun j j' ↦
        Real.exp (β * ε j') *
          (-(∑ s : Fin d, if h : s.1 < (min j j').1 then
            ((d - 1 - s.1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) -
                Real.exp (-β * ε
                  ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)) else 0) +
          ((d : ℝ)⁻¹) * Real.exp (-β * ε 0)) := by
  rfl

/-- Entrywise evaluation of `lowerTransitionMatrix`. -/
@[simp, grind =]
theorem lowerTransitionMatrix_apply {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    lowerTransitionMatrix ε β j j' =
      Real.exp (β * ε j') *
        (-(∑ s : Fin d, if h : s.1 < (min j j').1 then
          ((d - 1 - s.1 : ℝ)⁻¹) *
            (Real.exp (-β * ε s) -
              Real.exp (-β * ε
                ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)) else 0) +
        ((d : ℝ)⁻¹) * Real.exp (-β * ε 0)) := by
  rfl

/-- At $\beta = 0$, every entry of `upperTransitionMatrix` equals $1 / d$. -/
theorem upperTransitionMatrix_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (j j' : Fin d) :
    upperTransitionMatrix ε 0 j j' = (d : ℝ)⁻¹ := by
  simp [upperTransitionMatrix_apply]

/-- At $\beta = 0$, every entry of `lowerTransitionMatrix` equals $1 / d$. -/
theorem lowerTransitionMatrix_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (j j' : Fin d) :
    lowerTransitionMatrix ε 0 j j' = (d : ℝ)⁻¹ := by
  simp [lowerTransitionMatrix_apply]

/-- Upper ($\beta > 0$) heat flow $Q_{\mathrm{A}}^+(\beta)$. -/
def upperHeatFlow {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ j : Fin d, if j < k then
    ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
      ∑ m : Fin d, if m < k then (ε k - ε m) else 0
  else 0

/-- Definitional expansion of `upperHeatFlow`. -/
theorem upperHeatFlow_def {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 := by
  rfl

/-- Evaluation of `upperHeatFlow`. -/
@[simp, grind =]
theorem upperHeatFlow_apply {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 := by
  rfl

/-- Entire complex extension of `upperHeatFlow` to $\beta \in \mathbb{C}$. -/
def upperHeatFlowℂ {d : ℕ} (ε p : Fin d → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin d, ∑ j : Fin d, if j < k then
    ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
      (((k.1 + 1 : ℝ) * (k.1 : ℝ) : ℝ) : ℂ)) *
      ∑ m : Fin d, if m < k then ((ε k - ε m : ℝ) : ℂ) else 0
  else 0

/-- Definitional expansion of `upperHeatFlowℂ`. -/
theorem upperHeatFlowℂ_def {d : ℕ} (ε p : Fin d → ℝ) (z : ℂ) :
    upperHeatFlowℂ ε p z =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
          (((k.1 + 1 : ℝ) * (k.1 : ℝ) : ℝ) : ℂ)) *
          ∑ m : Fin d, if m < k then ((ε k - ε m : ℝ) : ℂ) else 0
      else 0 := by
  rfl

/-- Restriction of `upperHeatFlowℂ` to $\mathbb{R}$ coincides with `upperHeatFlow`. -/
@[simp, grind =]
theorem upperHeatFlowℂ_ofReal {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    upperHeatFlowℂ ε p (β : ℂ) = (upperHeatFlow ε p β : ℂ) := by
  rw [upperHeatFlowℂ_def, upperHeatFlow_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j < k
  · rw [ite_eq_left hjk, ite_eq_left hjk,
      show -(β : ℂ) * ((ε k - ε j : ℝ) : ℂ) = ((-β * (ε k - ε j) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  · simp [hjk]

/-- Lower ($\beta \le 0$) heat flow $Q_{\mathrm{A}}^-(\beta)$. -/
def lowerHeatFlow {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ j : Fin d, if k < j then
    ((Real.exp (-β * (ε k - ε j)) * p j - p k) /
      (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
      ∑ m : Fin d, if k < m then (ε k - ε m) else 0
  else 0

/-- Definitional expansion of `lowerHeatFlow`. -/
theorem lowerHeatFlow_def {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β =
      ∑ k : Fin d, ∑ j : Fin d, if k < j then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) /
          (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
          ∑ m : Fin d, if k < m then (ε k - ε m) else 0
      else 0 := by rfl

/-- Evaluation of `lowerHeatFlow`. -/
@[simp, grind =]
theorem lowerHeatFlow_apply {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β =
      ∑ k : Fin d, ∑ j : Fin d, if k < j then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) /
          (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
          ∑ m : Fin d, if k < m then (ε k - ε m) else 0
      else 0 := by rfl

/-- Entire complex extension of `lowerHeatFlow` to $\beta \in \mathbb{C}$. -/
def lowerHeatFlowℂ {d : ℕ} (ε p : Fin d → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin d, ∑ j : Fin d, if k < j then
    ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
      ((((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑ m : Fin d, if k < m then ((ε k - ε m : ℝ) : ℂ) else 0
  else 0

/-- Definitional expansion of `lowerHeatFlowℂ`. -/
theorem lowerHeatFlowℂ_def {d : ℕ} (ε p : Fin d → ℝ) (z : ℂ) :
    lowerHeatFlowℂ ε p z =
      ∑ k : Fin d, ∑ j : Fin d, if k < j then
        ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
          ((((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          ∑ m : Fin d, if k < m then ((ε k - ε m : ℝ) : ℂ) else 0
      else 0 := by rfl

/-- Restriction of `lowerHeatFlowℂ` to $\mathbb{R}$ coincides with `lowerHeatFlow`. -/
@[simp, grind =]
theorem lowerHeatFlowℂ_ofReal {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlowℂ ε p (β : ℂ) = (lowerHeatFlow ε p β : ℂ) := by
  rw [lowerHeatFlowℂ_def, lowerHeatFlow_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkj : k < j
  · rw [ite_eq_left hkj, ite_eq_left hkj,
      show -(β : ℂ) * ((ε k - ε j : ℝ) : ℂ) = ((-β * (ε k - ε j) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  · simp [hkj]

/-- Extended heat flow $\bar Q_{\mathrm{A}}(\beta)$ on $\beta \in \mathbb{R}$, given by
$Q_{\mathrm{A}}^+(\beta)$ for $\beta > 0$ and $Q_{\mathrm{A}}^-(\beta)$ for $\beta \le 0$. -/
def extendedHeatFlow {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) : ℝ :=
  if 0 < β then upperHeatFlow ε p β else lowerHeatFlow ε p β

/-- Definitional expansion of `extendedHeatFlow`. -/
theorem extendedHeatFlow_def {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    extendedHeatFlow ε p β = if 0 < β then upperHeatFlow ε p β else lowerHeatFlow ε p β := by
  rfl

/-- For $\beta > 0$, `extendedHeatFlow ε p β` equals `upperHeatFlow ε p β`. -/
@[simp, grind =]
theorem extendedHeatFlow_of_pos {d : ℕ} (ε p : Fin d → ℝ) {β : ℝ} (hβ : 0 < β) :
    extendedHeatFlow ε p β = upperHeatFlow ε p β := by
  simp [extendedHeatFlow_def, hβ]

/-- For $\beta \le 0$, `extendedHeatFlow ε p β` equals `lowerHeatFlow ε p β`. -/
@[simp, grind =]
theorem extendedHeatFlow_of_nonpos {d : ℕ} (ε p : Fin d → ℝ) {β : ℝ} (hβ : β ≤ 0) :
    extendedHeatFlow ε p β = lowerHeatFlow ε p β := by
  simp [extendedHeatFlow_def, not_lt.mpr hβ]

private lemma analyticOnNhd_finset_sum {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Finset ι) {f : ι → E → F} {U : Set E}
    (hf : ∀ i ∈ s, AnalyticOnNhd 𝕜 (f i) U) :
    AnalyticOnNhd 𝕜 (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert a s has ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext x; simp [Finset.sum_insert has]

/-- Real analyticity of `upperHeatFlow` on all of $\mathbb{R}$. -/
theorem analyticOnNhd_upperHeatFlow {d : ℕ} (ε p : Fin d → ℝ) :
    AnalyticOnNhd ℝ (upperHeatFlow ε p) Set.univ := by
  rw [show upperHeatFlow ε p = fun β ↦ ∑ k : Fin d, ∑ j : Fin d, if j < k then
      ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 from funext (upperHeatFlow_def ε p)]
  refine analyticOnNhd_finset_sum _ fun k _ ↦ analyticOnNhd_finset_sum _ fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte, div_eq_mul_inv]
    exact ((((analyticOnNhd_id.neg.mul analyticOnNhd_const).rexp.mul
      analyticOnNhd_const).sub analyticOnNhd_const).mul analyticOnNhd_const).mul analyticOnNhd_const
  · simp only [hjk, ↓reduceIte]; exact analyticOnNhd_const

/-- Entire complex analyticity of `upperHeatFlowℂ` on all of $\mathbb{C}$. -/
theorem analyticOnNhd_upperHeatFlowℂ {d : ℕ} (ε p : Fin d → ℝ) :
    AnalyticOnNhd ℂ (upperHeatFlowℂ ε p) Set.univ := by
  rw [show upperHeatFlowℂ ε p = fun z ↦ ∑ k : Fin d, ∑ j : Fin d, if j < k then
      ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
        (((k.1 + 1 : ℝ) * (k.1 : ℝ) : ℝ) : ℂ)) *
        ∑ m : Fin d, if m < k then ((ε k - ε m : ℝ) : ℂ) else 0
      else 0 from funext (upperHeatFlowℂ_def ε p)]
  refine analyticOnNhd_finset_sum _ fun k _ ↦ analyticOnNhd_finset_sum _ fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte, div_eq_mul_inv]
    exact ((((analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp.mul
      analyticOnNhd_const).sub analyticOnNhd_const).mul analyticOnNhd_const).mul analyticOnNhd_const
  · simp only [hjk, ↓reduceIte]; exact analyticOnNhd_const

/-- Real analyticity of `lowerHeatFlow` on all of $\mathbb{R}$. -/
theorem analyticOnNhd_lowerHeatFlow {d : ℕ} (ε p : Fin d → ℝ) :
    AnalyticOnNhd ℝ (lowerHeatFlow ε p) Set.univ := by
  rw [show lowerHeatFlow ε p = fun β ↦ ∑ k : Fin d, ∑ j : Fin d, if k < j then
      ((Real.exp (-β * (ε k - ε j)) * p j - p k) /
        (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
        ∑ m : Fin d, if k < m then (ε k - ε m) else 0
      else 0 from funext (lowerHeatFlow_def ε p)]
  refine analyticOnNhd_finset_sum _ fun k _ ↦ analyticOnNhd_finset_sum _ fun j _ ↦ ?_
  by_cases hkj : k < j
  · simp only [hkj, ↓reduceIte, div_eq_mul_inv]
    exact ((((analyticOnNhd_id.neg.mul analyticOnNhd_const).rexp.mul
      analyticOnNhd_const).sub analyticOnNhd_const).mul analyticOnNhd_const).mul analyticOnNhd_const
  · simp only [hkj, ↓reduceIte]; exact analyticOnNhd_const

/-- Entire complex analyticity of `lowerHeatFlowℂ` on all of $\mathbb{C}$. -/
theorem analyticOnNhd_lowerHeatFlowℂ {d : ℕ} (ε p : Fin d → ℝ) :
    AnalyticOnNhd ℂ (lowerHeatFlowℂ ε p) Set.univ := by
  rw [show lowerHeatFlowℂ ε p = fun z ↦ ∑ k : Fin d, ∑ j : Fin d, if k < j then
      ((Complex.exp (-z * ((ε k - ε j : ℝ) : ℂ)) * (p j : ℂ) - (p k : ℂ)) /
        ((((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ∑ m : Fin d, if k < m then ((ε k - ε m : ℝ) : ℂ) else 0
      else 0 from funext (lowerHeatFlowℂ_def ε p)]
  refine analyticOnNhd_finset_sum _ fun k _ ↦ analyticOnNhd_finset_sum _ fun j _ ↦ ?_
  by_cases hkj : k < j
  · simp only [hkj, ↓reduceIte, div_eq_mul_inv]
    exact ((((analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp.mul
      analyticOnNhd_const).sub analyticOnNhd_const).mul analyticOnNhd_const).mul analyticOnNhd_const
  · simp only [hkj, ↓reduceIte]; exact analyticOnNhd_const

/-- Index-reversal coordinate map $V \vec{v}$ sending $j \mapsto v_{d - 1 - j}$. -/
def revVec {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : ℝ := v (Fin.rev j)

/-- Definitional expansion of `revVec`. -/
theorem revVec_def {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : revVec v j = v (Fin.rev j) := by rfl

/-- Evaluation of `revVec`. -/
@[simp, grind =]
theorem revVec_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : revVec v j = v (Fin.rev j) := by rfl

/-- Negated index-reversal energy map $j \mapsto -\varepsilon_{d - 1 - j}$, preserving strict
monotonicity of system energies. -/
def revNeg {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : ℝ := -v (Fin.rev j)

/-- Definitional expansion of `revNeg`. -/
theorem revNeg_def {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : revNeg v j = -v (Fin.rev j) := by rfl

/-- Evaluation of `revNeg`. -/
@[simp, grind =]
theorem revNeg_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : revNeg v j = -v (Fin.rev j) := by rfl

/-- Reversing indices and negating preserves strict monotonicity of energies. -/
theorem strictMono_revNeg {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) :
    StrictMono (revNeg ε) := fun _ _ hab ↦ neg_lt_neg (hε (Fin.rev_lt_rev.mpr hab))

/-- Index-reversal symmetry of transition matrices: $G^-(\beta, \vec{\varepsilon}) =
V^* G^+(\beta, V\vec{\varepsilon}) V$. -/
theorem lowerTransitionMatrix_eq_upperTransitionMatrix_revVec {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    lowerTransitionMatrix ε β j j' =
      upperTransitionMatrix (revVec ε) β (Fin.rev j) (Fin.rev j') := by
  rw [lowerTransitionMatrix_apply, upperTransitionMatrix_apply]
  have hd_pos := NeZero.pos d
  have hrev0 : revVec ε (lastIdx d) = ε 0 := by
    rw [revVec_apply]; congr 1; ext; simp only [Fin.val_rev, val_lastIdx, Fin.val_zero]; omega
  have hmax : (max (Fin.rev j) (Fin.rev j')).1 = d - 1 - (min j j').1 := by
    have hrev_max : max (Fin.rev j) (Fin.rev j') = Fin.rev (min j j') := by
      rcases le_total j j' with h | h
      · rw [min_eq_left h, max_eq_left (Fin.rev_le_rev.mpr h)]
      · rw [min_eq_right h, max_eq_right (Fin.rev_le_rev.mpr h)]
    rw [hrev_max, Fin.val_rev]; omega
  have hrev_j' : revVec ε (Fin.rev j') = ε j' := by rw [revVec_apply, Fin.rev_rev]
  rw [hrev0, hmax, hrev_j']
  congr 1; congr 1; symm
  let g1 : Fin d → ℝ := fun s ↦
    if h : d - 1 - (min j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * revVec ε s) - Real.exp (-β * revVec ε ⟨s.1 + 1, h.2⟩))
    else 0
  let g2 : Fin d → ℝ := fun s ↦
    if h : s.1 < (min j j').1 then -((d - 1 - s.1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) -
        Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)))
    else 0
  have hg1_sum : (∑ s : Fin d, g1 s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin d ↦ d - 1 - (min j j').1 ≤ s.1 ∧ s.1 + 1 < d),
        g1 s := (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦
    dite_eq_right (by simpa using hs)).symm
  have hg2_sum : (∑ s : Fin d, g2 s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin d ↦ s.1 < (min j j').1), g2 s :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦
      dite_eq_right (by simpa using hs)).symm
  have hrhs_eq : -(∑ s : Fin d, if h : s.1 < (min j j').1 then ((d - 1 - s.1 : ℝ)⁻¹) *
      (Real.exp (-β * ε s) -
        Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
      else 0) = ∑ s : Fin d, g2 s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.1 < (min j j').1
    · simp only [g2, dite_eq_left h]
    · simp only [g2, dite_eq_right h, neg_zero]
  change (∑ s : Fin d, g1 s) = _
  rw [hrhs_eq, hg1_sum, hg2_sum]
  refine Finset.sum_bij'
    (fun s hs ↦ ⟨d - 2 - s.1, by have hs1 := (Finset.mem_filter.mp hs).2; dsimp at hs1; omega⟩)
    (fun s hs ↦ ⟨d - 2 - s.1, by
      have hs1 := (Finset.mem_filter.mp hs).2; have hm := (min j j').isLt; dsimp at hs1; omega⟩)
    (fun s hs ↦ by
      have hs1 := (Finset.mem_filter.mp hs).2; have hm := (min j j').isLt
      dsimp at hs1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun s hs ↦ by
      have hs1 := (Finset.mem_filter.mp hs).2; have hm := (min j j').isLt
      dsimp at hs1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun s hs ↦ Fin.ext (by
      have hs1 := (Finset.mem_filter.mp hs).2; dsimp at hs1 ⊢; omega))
    (fun s hs ↦ Fin.ext (by
      have hs1 := (Finset.mem_filter.mp hs).2; have hm := (min j j').isLt; dsimp at hs1 ⊢; omega))
    (fun s hs ↦ by
      have hs' : d - 1 - (min j j').1 ≤ s.1 ∧ s.1 + 1 < d := (Finset.mem_filter.mp hs).2
      have hm := (min j j').isLt
      let t : Fin d := ⟨d - 2 - s.1, by omega⟩
      have ht_lt : t.1 < (min j j').1 := by change d - 2 - s.1 < (min j j').1; omega
      have h1 : Fin.rev s = ⟨t.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht_lt) hm⟩ := by
        ext; simp only [Fin.val_rev, t]; omega
      have h2 : Fin.rev ⟨s.1 + 1, hs'.2⟩ = t := by ext; simp only [Fin.val_rev, t]; omega
      have hden : (s.1 + 1 : ℝ) = (d - 1 - t.1 : ℝ) := by
        have hcast : ((d - 2 - s.1 : ℕ) : ℝ) = (d : ℝ) - 2 - (s.1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        change (s.1 + 1 : ℝ) = (d : ℝ) - 1 - ((d - 2 - s.1 : ℕ) : ℝ); rw [hcast]; ring
      change g1 s = g2 t
      simp only [g1, g2, dite_eq_left hs', dite_eq_left ht_lt, revVec_apply, h1, h2, hden]; ring)

/-- Index-reversal symmetry of heat flows: $Q_{\mathrm{A}}^-(\beta, \vec{\varepsilon}, \vec{p}) =
Q_{\mathrm{A}}^+(\beta, V\vec{\varepsilon}, V\vec{p})$. -/
theorem lowerHeatFlow_eq_upperHeatFlow_revVec {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β = upperHeatFlow (revVec ε) (revVec p) β := by
  rw [lowerHeatFlow_def, upperHeatFlow_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, revVec_apply, Fin.rev_rev]
  by_cases hkj : k < j
  · have hrev_lt : Fin.rev j < Fin.rev k := Fin.rev_lt_rev.mpr hkj
    rw [ite_eq_left hkj, ite_eq_left hrev_lt]
    have hden : ((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ) =
        (((Fin.rev k).1 + 1 : ℝ) * ((Fin.rev k).1 : ℝ)) := by
      have := k.isLt; simp only [Fin.val_rev]
      rw [show d - k.1 = d - (k.1 + 1) + 1 by omega, show d - 1 - k.1 = d - (k.1 + 1) by omega]
      push_cast; rfl
    have hsum : (∑ m : Fin d, if k < m then (ε k - ε m) else 0) =
        ∑ m : Fin d, if m < Fin.rev k then (ε k - ε (Fin.rev m)) else 0 :=
      Fintype.sum_equiv Fin.revPerm _ _ fun m ↦ by
        simp only [Fin.revPerm_apply]
        by_cases hkm : k < m
        · rw [ite_eq_left hkm, ite_eq_left (Fin.rev_lt_rev.mpr hkm), Fin.rev_rev]
        · rw [ite_eq_right hkm, ite_eq_right (fun h ↦ hkm (Fin.rev_lt_rev.mp h))]
    rw [hden, hsum]
  · rw [ite_eq_right hkj, ite_eq_right (fun h ↦ hkj (Fin.rev_lt_rev.mp h))]

/-- Negated index-reversal symmetry:
$Q_{\mathrm{A}}^-(\beta, \vec{\varepsilon}, \vec{p}) =
-Q_{\mathrm{A}}^+(-\beta, -\mathrm{rev}(\vec{\varepsilon}), \mathrm{rev}(\vec{p}))$. -/
theorem lowerHeatFlow_eq_neg_upperHeatFlow_revNeg {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β = -upperHeatFlow (revNeg ε) (revVec p) (-β) := by
  rw [lowerHeatFlow_eq_upperHeatFlow_revVec, upperHeatFlow_def, upperHeatFlow_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j < k
  · rw [ite_eq_left hjk, ite_eq_left hjk, ← mul_neg]
    congr 1
    · simp only [revVec_apply, revNeg_apply]
      rw [show - -β * (-ε k.rev - -ε j.rev) = -β * (ε k.rev - ε j.rev) by ring]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmk : m < k
      · rw [ite_eq_left hmk, ite_eq_left hmk, revVec_apply, revVec_apply, revNeg_apply,
          revNeg_apply]; ring
      · rw [ite_eq_right hmk, ite_eq_right hmk, neg_zero]
  · rw [ite_eq_right hjk, ite_eq_right hjk, neg_zero]

private lemma sum_Ico_summation_by_parts (f : ℕ → ℝ) {M d : ℕ} (hMd : M ≤ d) (hfd : f d = 0) :
    (∑ s ∈ Finset.Ico M d, ((s + 1 : ℝ)⁻¹) * (f s - f (s + 1))) =
      (if M < d then ((M + 1 : ℝ)⁻¹) * f M else 0) -
        ∑ k ∈ Finset.Ico (M + 1) d, (((k + 1 : ℝ) * (k : ℝ))⁻¹) * f k := by
  induction hMd using Nat.decreasingInduction with
  | self => simp
  | of_succ m hm ih =>
    have hm_lt : m < d := hm
    rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt, ih]
    simp only [hm_lt, ↓reduceIte]
    by_cases hm1 : m + 1 < d
    · simp only [hm1, ↓reduceIte, Finset.sum_eq_sum_Ico_succ_bot hm1]
      have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      have hterm : -(((m + 1 : ℝ)⁻¹) * f (m + 1)) + (((m : ℝ) + 1 + 1)⁻¹) * f (m + 1) =
          -((((((m : ℝ) + 1 + 1) * ((m : ℝ) + 1))⁻¹)) * f (m + 1)) := by
        field_simp [hm0, hm2]; ring
      push_cast; linear_combination hterm
    · have heq : m + 1 = d := by omega
      subst heq
      rw [Finset.Ico_eq_empty_of_le (by omega : m + 1 + 1 ≥ m + 1)]
      simp only [lt_self_iff_false, ↓reduceIte, Finset.Ico_self, Finset.sum_empty, hfd]; ring

private lemma sum_ite_lt_one {d : ℕ} (k : Fin d) :
    (∑ m : Fin d, if m < k then (1 : ℝ) else 0) = (k.1 : ℝ) := by
  have hbij : (∑ m : Fin d, if m < k then (1 : ℝ) else 0) = ∑ _ ∈ Finset.range k.1, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij' (fun m _ ↦ m.1)
      (fun n hn ↦ ⟨n, lt_trans (Finset.mem_range.mp hn) k.isLt⟩)
      (fun m hm ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hm).2))
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (Finset.mem_range.mp hn)⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_ite_lt_sub {d : ℕ} (ε : Fin d → ℝ) (k : Fin d) :
    (∑ m : Fin d, if m < k then (ε k - ε m) else 0) =
      (k.1 : ℝ) * ε k - ∑ m : Fin d, if m < k then ε m else 0 := by
  have h : ∀ m : Fin d, (if m < k then (ε k - ε m) else 0) =
      (if m < k then (1 : ℝ) else 0) * ε k - (if m < k then ε m else 0) := fun m ↦ by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_lt_one]

/-- Exact identity between the matrix-induced flow $\vec{\varepsilon} \cdot G^+(\beta)\vec{p} -
\vec{\varepsilon} \cdot \vec{p}$ and `upperHeatFlow ε p β`. -/
theorem sum_upperTransitionMatrix_eq_upperHeatFlow {d : ℕ} [NeZero d]
    (ε p : Fin d → ℝ) (β : ℝ) :
    (∑ j : Fin d, ∑ j' : Fin d, ε j * upperTransitionMatrix ε β j j' * p j') -
      ∑ j : Fin d, ε j * p j = upperHeatFlow ε p β := by
  let f : ℕ → ℝ := fun s ↦ if h : s < d then Real.exp (-β * ε ⟨s, h⟩) else 0
  have hG : ∀ j j' : Fin d, upperTransitionMatrix ε β j j' = Real.exp (β * ε j') *
      (((max j j').1 + 1 : ℝ)⁻¹ * Real.exp (-β * ε (max j j')) -
        ∑ k ∈ Finset.Ico ((max j j').1 + 1) d, (((k + 1 : ℝ) * (k : ℝ))⁻¹) * f k) := fun j j' ↦ by
    rw [upperTransitionMatrix_apply]; congr 1
    set M := (max j j').1; have hM_lt : M < d := (max j j').isLt
    have hIco : (∑ s : Fin d, if h : M ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℝ)⁻¹) *
        (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
        ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d)) =
        ∑ s ∈ Finset.Ico M d, ((s + 1 : ℝ)⁻¹) * (f s - f (s + 1)) := by
      have hd_pos := NeZero.pos d
      have hcons := Finset.sum_Ico_consecutive
        (fun s ↦ ((s + 1 : ℝ)⁻¹) * (f s - f (s + 1))) (by omega : M ≤ d - 1) (by omega : d - 1 ≤ d)
      have hsing : Finset.Ico (d - 1) d = {d - 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [← hcons, hsing, Finset.sum_singleton]; congr 1
      · have hdite : ∀ s : Fin d, (if h : M ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℝ)⁻¹) *
            (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) =
            if M ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℝ)⁻¹) * (f s.1 - f (s.1 + 1)) else 0 :=
          fun s ↦ by
            by_cases h : M ≤ s.1 ∧ s.1 + 1 < d
            · rw [dite_eq_left h, ite_eq_left h]; simp [f, s.isLt, h.2]
            · rw [dite_eq_right h, ite_eq_right h]
        simp_rw [hdite, ← Finset.sum_filter]
        exact Finset.sum_bij' (fun s _ ↦ s.1)
          (fun s hs ↦ ⟨s, by have := (Finset.mem_Ico.mp hs).2; omega⟩)
          (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2.1,
            by have := (Finset.mem_filter.mp hs).2.2; omega⟩)
          (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(Finset.mem_Ico.mp hs).1, by dsimp; have := (Finset.mem_Ico.mp hs).2; omega⟩⟩)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · rw [show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by rw [Nat.cast_sub hd_pos]; ring,
          show f (d - 1) = Real.exp (-β * ε (lastIdx d)) by
            simp [f, Nat.sub_lt hd_pos Nat.one_pos, lastIdx_def],
          Nat.sub_add_cancel hd_pos, show f d = 0 by simp [f], sub_zero]
    rw [hIco, sum_Ico_summation_by_parts f hM_lt.le (by simp [f]), ite_eq_left hM_lt]
    simp only [f, dite_eq_left hM_lt, show (⟨M, hM_lt⟩ : Fin d) = max j j' from rfl]
  simp_rw [hG]
  have hexp_mul : ∀ j j' : Fin d, ε j * (Real.exp (β * ε j') *
      (((max j j').1 + 1 : ℝ)⁻¹ * Real.exp (-β * ε (max j j')) -
        ∑ k ∈ Finset.Ico ((max j j').1 + 1) d, (((k + 1 : ℝ) * (k : ℝ))⁻¹) * f k)) * p j' =
      (ε j * p j' * Real.exp (-β * (ε (max j j') - ε j')) / ((max j j').1 + 1 : ℝ)) -
        ∑ k ∈ Finset.Ico ((max j j').1 + 1) d,
          ε j * p j' * (Real.exp (β * ε j') * f k) / ((k + 1 : ℝ) * (k : ℝ)) := fun j j' ↦ by
    have hexp1 : Real.exp (β * ε j') * Real.exp (-β * ε (max j j')) =
        Real.exp (-β * (ε (max j j') - ε j')) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; congr 1
    · rw [div_eq_mul_inv, ← hexp1]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp_mul, Finset.sum_sub_distrib]
  have htermA : (∑ j : Fin d, ∑ j' : Fin d,
      ε j * p j' * Real.exp (-β * (ε (max j j') - ε j')) / ((max j j').1 + 1 : ℝ)) =
      (∑ k : Fin d, ∑ j' : Fin d, if j' < k then
        ε k * p j' * Real.exp (-β * (ε k - ε j')) / (k.1 + 1 : ℝ) else 0) +
      ∑ k : Fin d, (p k / (k.1 + 1 : ℝ)) * ∑ j : Fin d, if j ≤ k then ε j else 0 := by
    have hsplit_j' : ∀ j : Fin d, (∑ j' : Fin d,
        ε j * p j' * Real.exp (-β * (ε (max j j') - ε j')) / ((max j j').1 + 1 : ℝ)) =
        (∑ j' : Fin d, if j' < j then
          ε j * p j' * Real.exp (-β * (ε j - ε j')) / (j.1 + 1 : ℝ) else 0) +
        ∑ j' : Fin d, if j ≤ j' then ε j * p j' / (j'.1 + 1 : ℝ) else 0 := fun j ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hj'j : j' < j
      · rw [ite_eq_left hj'j, ite_eq_right (not_le.mpr hj'j), max_eq_left hj'j.le, add_zero]
      · have hjj' : j ≤ j' := not_lt.mp hj'j
        rw [ite_eq_right hj'j, ite_eq_left hjj', max_eq_right hjj', sub_self, mul_zero,
          Real.exp_zero, mul_one, zero_add]
    simp_rw [hsplit_j', Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have htermB : (∑ j : Fin d, ∑ j' : Fin d, ∑ k ∈ Finset.Ico ((max j j').1 + 1) d,
      ε j * p j' * (Real.exp (β * ε j') * f k) / ((k + 1 : ℝ) * (k : ℝ))) =
      ∑ k : Fin d, ∑ j' : Fin d, if j' < k then
        ((Real.exp (-β * (ε k - ε j')) * p j') / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then ε m else 0
      else 0 := by
    have hreidx : ∀ j j' : Fin d, (∑ k ∈ Finset.Ico ((max j j').1 + 1) d,
        ε j * p j' * (Real.exp (β * ε j') * f k) / ((k + 1 : ℝ) * (k : ℝ))) =
        ∑ k : Fin d, if j < k ∧ j' < k then
          ε j * p j' * Real.exp (-β * (ε k - ε j')) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))
        else 0 := fun j j' ↦ by
      have hjM : j.1 ≤ (max j j').1 := Fin.le_iff_val_le_val.mp (le_max_left j j')
      have hj'M : j'.1 ≤ (max j j').1 := Fin.le_iff_val_le_val.mp (le_max_right j j')
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩) (fun k _ ↦ k.1)
        (fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩⟩)
        (fun k hk ↦ Finset.mem_Ico.mpr
          ⟨Nat.succ_le_of_lt (Fin.lt_def.mp (max_lt (Finset.mem_filter.mp hk).2.1
            (Finset.mem_filter.mp hk).2.2)), k.isLt⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ Fin.ext rfl)
        (fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          rw [show Real.exp (β * ε j') * f k = Real.exp (-β * (ε ⟨k, hk'.2⟩ - ε j')) by
            simp only [f, hk'.2, ↓reduceDIte, ← Real.exp_add]; congr 1; ring])
    simp_rw [hreidx]; rw [Finset.sum_comm]; conv_lhs => enter [2, j']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases hj'k : j' < k
    · rw [ite_eq_left hj'k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmk : m < k
      · rw [ite_eq_left ⟨hmk, hj'k⟩, ite_eq_left hmk]; ring
      · rw [ite_eq_right (fun h ↦ hmk h.1), ite_eq_right hmk, mul_zero]
    · rw [ite_eq_right hj'k]; exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦ hj'k h.2
  rw [htermA, htermB, upperHeatFlow_def]
  have hpk_sub : (∑ k : Fin d, (p k / (k.1 + 1 : ℝ)) * ∑ j : Fin d, if j ≤ k then ε j else 0) -
      (∑ k : Fin d, ε k * p k) =
      -(∑ k : Fin d, ∑ j' : Fin d, if j' < k then
        (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0; simp; ring
    · have hle_split : (∑ j : Fin d, if j ≤ k then ε j else 0) =
          ε k + ∑ m : Fin d, if m < k then ε m else 0 := by
        have h1 : ∀ j : Fin d, (if j ≤ k then ε j else 0) =
            (if j = k then ε k else 0) + (if j < k then ε j else 0) := fun j ↦ by
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · simp [hlt.le, hlt.ne, hlt]
          · simp
          · simp [not_le.mpr hgt, hgt.ne', not_lt.mpr hgt.le]
        simp_rw [h1, Finset.sum_add_distrib]; simp
      have hk_ne : (k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hk1_ne : (k.1 : ℝ) + 1 ≠ 0 := by positivity
      have hconst_sum : (∑ j' : Fin d, if j' < k then
          (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0
          else 0) = (k.1 : ℝ) * ((p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
            ∑ m : Fin d, if m < k then (ε k - ε m) else 0) := by
        have hmul1 : ∀ j' : Fin d, (if j' < k then
            (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0
            else 0) = (if j' < k then (1 : ℝ) else 0) * ((p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
              ∑ m : Fin d, if m < k then (ε k - ε m) else 0) := fun j' ↦ by split_ifs <;> ring
        simp_rw [hmul1, ← Finset.sum_mul, sum_ite_lt_one]
      rw [hle_split, hconst_sum, sum_ite_lt_sub]; field_simp [hk_ne, hk1_ne]; ring
  have hcombine : (∑ k : Fin d, ∑ j' : Fin d, if j' < k then
      ε k * p j' * Real.exp (-β * (ε k - ε j')) / (k.1 + 1 : ℝ) else 0) -
      (∑ k : Fin d, ∑ j' : Fin d, if j' < k then
        ((Real.exp (-β * (ε k - ε j')) * p j') / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then ε m else 0
      else 0) + ((∑ k : Fin d, (p k / (k.1 + 1 : ℝ)) * ∑ j : Fin d, if j ≤ k then ε j else 0) -
        ∑ k : Fin d, ε k * p k) =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 := by
    rw [hpk_sub, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j < k
    · rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk, sum_ite_lt_sub]
      have hk_ne : (k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le j.1) hjk).ne'
      field_simp [hk_ne]
    · simp [hjk]
  linear_combination hcombine

/-- Exact identity between the matrix-induced flow $\vec{\varepsilon} \cdot G^-(\beta)\vec{p} -
\vec{\varepsilon} \cdot \vec{p}$ and `lowerHeatFlow ε p β`. -/
theorem sum_lowerTransitionMatrix_eq_lowerHeatFlow {d : ℕ} [NeZero d]
    (ε p : Fin d → ℝ) (β : ℝ) :
    (∑ j : Fin d, ∑ j' : Fin d, ε j * lowerTransitionMatrix ε β j j' * p j') -
      ∑ j : Fin d, ε j * p j = lowerHeatFlow ε p β := by
  rw [lowerHeatFlow_eq_upperHeatFlow_revVec,
    ← sum_upperTransitionMatrix_eq_upperHeatFlow (revVec ε) (revVec p) β]
  congr 1
  · refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ Fintype.sum_equiv Fin.revPerm _ _ fun j' ↦ ?_
    simp only [Fin.revPerm_apply, revVec_apply, Fin.rev_rev,
      lowerTransitionMatrix_eq_upperTransitionMatrix_revVec]
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by simp

/-- Unconditional $\beta = 0$ value of `upperHeatFlow`. -/
theorem upperHeatFlow_zero {d : ℕ} [NeZero d] (ε p : Fin d → ℝ) :
    upperHeatFlow ε p 0 = ∑ j : Fin d, ε j * ((∑ j', p j') / (d : ℝ) - p j) := by
  rw [← sum_upperTransitionMatrix_eq_upperHeatFlow ε p 0]
  simp only [upperTransitionMatrix_zero, mul_sub, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]; ring

/-- Unconditional $\beta = 0$ value of `lowerHeatFlow`. -/
theorem lowerHeatFlow_zero {d : ℕ} [NeZero d] (ε p : Fin d → ℝ) :
    lowerHeatFlow ε p 0 = ∑ j : Fin d, ε j * ((∑ j', p j') / (d : ℝ) - p j) := by
  rw [lowerHeatFlow_eq_upperHeatFlow_revVec, upperHeatFlow_zero]
  rw [show (∑ j' : Fin d, revVec p j') = ∑ j' : Fin d, p j' from
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by simp

/-- Continuity across $\beta = 0$: $Q_{\mathrm{A}}^+(0) = Q_{\mathrm{A}}^-(0)$. -/
theorem upperHeatFlow_zero_eq_lowerHeatFlow_zero {d : ℕ} (ε p : Fin d → ℝ) :
    upperHeatFlow ε p 0 = lowerHeatFlow ε p 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have : NeZero d := ⟨hd⟩; rw [upperHeatFlow_zero, lowerHeatFlow_zero]

/-- At $\beta = 0$, $Q_{\mathrm{A}}^+(0) = \sum_{j=1}^d \varepsilon_j (\frac{1}{d} - p_j)$ for
any normalized population vector $\sum_j p_j = 1$. -/
theorem upperHeatFlow_zero_of_sum_eq_one {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {p : Fin d → ℝ} (hp : ∑ j, p j = 1) :
    upperHeatFlow ε p 0 = ∑ j : Fin d, ε j * (1 / (d : ℝ) - p j) := by
  rw [upperHeatFlow_zero, hp]

/-- At $\beta = 0$, $Q_{\mathrm{A}}^-(0) = \sum_{j=1}^d \varepsilon_j (\frac{1}{d} - p_j)$ for
any normalized population vector $\sum_j p_j = 1$. -/
theorem lowerHeatFlow_zero_of_sum_eq_one {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {p : Fin d → ℝ} (hp : ∑ j, p j = 1) :
    lowerHeatFlow ε p 0 = ∑ j : Fin d, ε j * (1 / (d : ℝ) - p j) := by
  rw [lowerHeatFlow_zero, hp]

/-- At $\beta = 0$, $\bar Q_{\mathrm{A}}(0) = \sum_{j=1}^d \varepsilon_j (\frac{1}{d} - p_j)$
for any normalized population vector $\sum_j p_j = 1$. -/
theorem extendedHeatFlow_zero_of_sum_eq_one {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {p : Fin d → ℝ} (hp : ∑ j, p j = 1) :
    extendedHeatFlow ε p 0 = ∑ j : Fin d, ε j * (1 / (d : ℝ) - p j) := by
  rw [extendedHeatFlow_of_nonpos ε p le_rfl, lowerHeatFlow_zero_of_sum_eq_one ε hp]

/-- Continuity of the extended heat flow $\beta \mapsto \bar Q_{\mathrm{A}}(\beta)$ on all of
$\mathbb{R}$, including across $\beta = 0$. -/
theorem continuous_extendedHeatFlow {d : ℕ} (ε p : Fin d → ℝ) :
    Continuous (extendedHeatFlow ε p) := by
  have hup : Continuous (upperHeatFlow ε p) :=
    continuousOn_univ.mp (analyticOnNhd_upperHeatFlow ε p).continuousOn
  have hlo : Continuous (lowerHeatFlow ε p) :=
    continuousOn_univ.mp (analyticOnNhd_lowerHeatFlow ε p).continuousOn
  rw [show extendedHeatFlow ε p = fun β ↦ if 0 < β then upperHeatFlow ε p β else
      lowerHeatFlow ε p β from funext (extendedHeatFlow_def ε p)]
  refine Continuous.if (fun β hβ ↦ ?_) hup hlo
  change β ∈ frontier (Set.Ioi (0 : ℝ)) at hβ
  rw [frontier_Ioi, Set.mem_singleton_iff] at hβ
  subst hβ; exact upperHeatFlow_zero_eq_lowerHeatFlow_zero ε p

end ExtendedHeatFlow

end Papers.arxiv_2606_31969

end

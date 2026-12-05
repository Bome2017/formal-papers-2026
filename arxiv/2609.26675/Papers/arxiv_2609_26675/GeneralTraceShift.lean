module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Lei-Hong Zhang,
   Zhaojun Bai, "NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm
   Regularization", arXiv:2609.26675, https://arxiv.org/abs/2609.26675. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26675.AtomicTraces

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Matrix.Spectrum

/-!
# General Three-Block Trace-Power Family and Quadratic Spectral Shift

Formalization of Subsection 6.5 (`\label{ssec:GL+L21}`) and `\eqref{eq:obj-common}` from
`arXiv:2609.26675v1` under standard Lean axioms:

1. The three-block trace tuple `generalTraceMap` combining higher quadratic trace powers
   $T_1(P)_i = \mathrm{tr}((P^\top A_i P)^{m_{1,i}})$, linear quadratic traces
   $T_2(P)_j = \mathrm{tr}(P^\top B_j P)$, and optional selector trace power
   $T_3(P) = \mathrm{tr}((P^\top D)^m)$, together with the selector-free `quadGeneralTraceMap`
   (covering any combination of present blocks, including empty index types `Empty` or `Fin 0`),
   their consistent atomic family theorems, and smoothed $(2,1)$-regularized `NEPvAnsatz` and
   global-maximizer optimality.
2. The $m_i = 2$ spectral shift $A_i \mapsto A_i + \|A_i\|_{\mathrm{F}} I_n$ removing the positive
   semidefiniteness assumption $A_i \succeq 0$ in favor of symmetry, both with and without the
   selector block $T_3$, and its specialization to uniform multidimensional scaling (UMDS)
   $\sum_i \|P^\top A_i P\|_{\mathrm{F}}^2$ (`\eqref{eq:obj-common}`).

## Main declarations

* `generalTraceMap`, `generalNEPvMatrixFam`, `isAtomicNEPvFamily_generalTraceMap`,
  `smoothedRegObj_generalTraceMap_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_generalTraceMap_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `quadGeneralTraceMap`, `quadGeneralNEPvMatrixFam`, `isAtomicNEPvFamily_quadGeneralTraceMap`,
  `smoothedRegObj_quadGeneralTraceMap_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_quadGeneralTraceMap_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `trace_quad_sq_shift`, `frobenius_norm_quad_sq_eq_trace_sq`, `posSemidef_add_norm_smul_one`,
  `exists_nonneg_add_smul_one_posSemidef`.
* `quadSqShiftCoord`, `quadSqShiftCoord_quadGeneralTraceMap`,
  `smoothedRegObj_quadSqShift_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_quadSqShift_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `generalQuadSqShiftCoord`, `generalQuadSqShiftCoord_generalTraceMap`,
  `smoothedRegObj_generalQuadSqShift_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_generalQuadSqShift_imp_isNEPvSolution_and_eigenvalues₀_eq`.
* `umdsShiftedOuterFn`, `sum_frobenius_norm_quad_sq_eq_umdsShiftedOuterFn`,
  `smoothedRegObj_umds_nepvAnsatz`,
  `isMaxOn_smoothedRegObj_umds_imp_isNEPvSolution_and_eigenvalues₀_eq`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* `\label{ssec:GL+L21}` (lines 1744--1776) and `\eqref{eq:obj-common}` (UMDS, line 329).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2609_26675

private lemma trace_quad_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * A * (P * Q)).trace = (Pᵀ * A * P).trace := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  calc ((P * Q)ᵀ * A * (P * Q)).trace
      = (Qᵀ * (Pᵀ * A * P * Q)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Pᵀ * A * P * Q) * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ _
    _ = ((Pᵀ * A * P) * (Q * Qᵀ)).trace := by rw [Matrix.mul_assoc]
    _ = (Pᵀ * A * P).trace := by rw [hQQt, Matrix.mul_one]

/-! ### 1. General three-block trace-power family with optional selector -/

section GeneralTraceFamily

/-- Three-block trace tuple $T_0(P) = [T_1(P); T_2(P); T_3(P)]$ combining higher quadratic trace
powers $T_{1,i}(P) = \mathrm{tr}((P^\top A_i P)^{m_{1,i}})$, linear quadratic traces
$T_{2,j}(P) = \mathrm{tr}(P^\top B_j P)$, and selector trace power
$T_3(P) = \mathrm{tr}((P^\top D)^m)$. -/
def generalTraceMap {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) : (ι₁ ⊕ ι₂) ⊕ Unit → ℝ :=
  Sum.elim
    (Sum.elim (fun i ↦ ((Pᵀ * A i * P) ^ (m₁ i)).trace) (fun j ↦ (Pᵀ * B j * P).trace))
    (fun _ ↦ ((Pᵀ * D) ^ m).trace)

/-- Definitional expansion of `generalTraceMap`. -/
theorem generalTraceMap_def {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) :
    generalTraceMap A m₁ B D m P =
      Sum.elim
        (Sum.elim (fun i ↦ ((Pᵀ * A i * P) ^ (m₁ i)).trace) (fun j ↦ (Pᵀ * B j * P).trace))
        (fun _ ↦ ((Pᵀ * D) ^ m).trace) := by rfl

/-- Evaluation of `generalTraceMap` on block $T_1$. -/
@[simp, grind =]
theorem generalTraceMap_inl_inl {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) (i : ι₁) :
    generalTraceMap A m₁ B D m P (Sum.inl (Sum.inl i)) = ((Pᵀ * A i * P) ^ (m₁ i)).trace := by rfl

/-- Evaluation of `generalTraceMap` on block $T_2$. -/
@[simp, grind =]
theorem generalTraceMap_inl_inr {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) (j : ι₂) :
    generalTraceMap A m₁ B D m P (Sum.inl (Sum.inr j)) = (Pᵀ * B j * P).trace := by rfl

/-- Evaluation of `generalTraceMap` on selector block $T_3$. -/
@[simp, grind =]
theorem generalTraceMap_inr {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) (u : Unit) :
    generalTraceMap A m₁ B D m P (Sum.inr u) = ((Pᵀ * D) ^ m).trace := by rfl

/-- Symmetric NEPv matrix family associated with `generalTraceMap`. -/
def generalNEPvMatrixFam {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) : (ι₁ ⊕ ι₂) ⊕ Unit → Matrix n k ℝ → Matrix n n ℝ :=
  Sum.elim
    (Sum.elim (fun i ↦ quadPowNEPvMatrix (A i) (m₁ i)) (fun j _ ↦ (2 : ℝ) • B j))
    (fun _ ↦ selectorPowNEPvMatrix D m)

/-- Definitional expansion of `generalNEPvMatrixFam`. -/
theorem generalNEPvMatrixFam_def {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (r : (ι₁ ⊕ ι₂) ⊕ Unit) (P : Matrix n k ℝ) :
    generalNEPvMatrixFam A m₁ B D m r P =
      Sum.elim
        (Sum.elim (fun i ↦ quadPowNEPvMatrix (A i) (m₁ i)) (fun j _ ↦ (2 : ℝ) • B j))
        (fun _ ↦ selectorPowNEPvMatrix D m) r P := by rfl

/-- Evaluation of `generalNEPvMatrixFam` on block $T_1$. -/
@[simp, grind =]
theorem generalNEPvMatrixFam_inl_inl {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (i : ι₁) (P : Matrix n k ℝ) :
    generalNEPvMatrixFam A m₁ B D m (Sum.inl (Sum.inl i)) P =
      quadPowNEPvMatrix (A i) (m₁ i) P := by rfl

/-- Evaluation of `generalNEPvMatrixFam` on block $T_2$. -/
@[simp, grind =]
theorem generalNEPvMatrixFam_inl_inr {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (j : ι₂) (P : Matrix n k ℝ) :
    generalNEPvMatrixFam A m₁ B D m (Sum.inl (Sum.inr j)) P = (2 : ℝ) • B j := by rfl

/-- Evaluation of `generalNEPvMatrixFam` on selector block $T_3$. -/
@[simp, grind =]
theorem generalNEPvMatrixFam_inr {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (D : Matrix n k ℝ) (m : ℕ) (u : Unit) (P : Matrix n k ℝ) :
    generalNEPvMatrixFam A m₁ B D m (Sum.inr u) P = selectorPowNEPvMatrix D m P := by rfl

/-- Consistent atomic family property for `generalTraceMap`: a single orthogonal polar alignment
factor $Q$ of $\widehat{P}^\top D$ simultaneously serves all components of $T_1$, $T_2$ (with
equality), and $T_3$ on `stiefelPosSelectorSet D` with $\underline{\alpha} = 2$. -/
theorem isAtomicNEPvFamily_generalTraceMap {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ}
    {B : ι₂ → Matrix n n ℝ} (D : Matrix n k ℝ) {m : ℕ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm) (hm : 1 ≤ m) :
    IsAtomicNEPvFamily (generalTraceMap A m₁ B D m) (generalNEPvMatrixFam A m₁ B D m)
      (stiefelPosSelectorSet D) 2
      (Sum.elim (Sum.elim (fun i ↦ 2 * ((m₁ i - 1 : ℕ) : ℝ)) (fun _ ↦ 0))
        (fun _ ↦ 2 * ((m - 1 : ℕ) : ℝ)))
      (Sum.elim (Sum.elim (fun _ ↦ False) (fun _ ↦ True)) (fun _ ↦ False)) := by
  have hAsymm : ∀ i, (A i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hA i).isHermitian.eq
  have hone : (1 : Matrix k k ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.mul_one]
  have hsel := (isAtomicNEPv_def _ _ _ _ _).mp (isAtomicNEPv_trace_transpose_mul_pow D hm)
  rw [isAtomicNEPvFamily_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro ((i | j) | _)
    · exact mul_nonneg zero_le_two (Nat.cast_nonneg _)
    · exact le_rfl
    · exact mul_nonneg zero_le_two (Nat.cast_nonneg _)
  · rintro ((i | j) | _) P _
    · exact isSymm_quadPowNEPvMatrix (hAsymm i) (m₁ i) P
    · rw [generalNEPvMatrixFam_inl_inr, Matrix.IsSymm, Matrix.transpose_smul, (hB j).eq]
    · exact isSymm_selectorPowNEPvMatrix D m P
  · rintro ((i | j) | _) P hP
    · exact (quadPow_cross_trace_le_and_diag (hA i) (hm₁ i) P P hone).1
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · exact hsel.2.2.2.2.1 P hP
  · intro P_hat hPh P hP
    obtain ⟨Q, hQ, hPQ, hsel_le⟩ := hsel.2.2.2.2.2 hPh hP
    refine ⟨Q, hQ, hPQ, ?_, ?_⟩
    · rintro ((i | j) | _)
      · exact (quadPow_cross_trace_le_and_diag (hA i) (hm₁ i) P_hat P hQ).2
      · simp only [generalNEPvMatrixFam_inl_inr, generalTraceMap_inl_inr, Sum.elim_inl,
          Sum.elim_inr, zero_mul, add_zero]
        rw [trace_quad_mul_orthogonal (B j) P_hat hQ, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      · exact hsel_le
    · rintro ((i | j) | _) hi
      · exact False.elim hi
      · simp only [generalNEPvMatrixFam_inl_inr, generalTraceMap_inl_inr, Sum.elim_inl,
          Sum.elim_inr, zero_mul, add_zero]
        rw [trace_quad_mul_orthogonal (B j) P_hat hQ, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      · exact False.elim hi

/-- Smoothed $(2,1)$-regularized `NEPvAnsatz` for `generalTraceMap` on `stiefelPosSelectorSet D`:
partial-derivative nonnegativity is required only on blocks $T_1$ and $T_3$. -/
theorem smoothedRegObj_generalTraceMap_nepvAnsatz
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ} {B : ι₂ → Matrix n n ℝ}
    (D : Matrix n k ℝ) {m : ℕ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm) (hm : 1 ≤ m)
    {ψ : ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ) → ℝ} {Dom : Set ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ)}
    (hmem : ∀ P ∈ stiefelPosSelectorSet D, generalTraceMap A m₁ B D m P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ stiefelPosSelectorSet D,
      DifferentiableAt ℝ ψ (generalTraceMap A m₁ B D m P))
    (hψ_T₁ : ∀ P ∈ stiefelPosSelectorSet D, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl (Sum.inl i)) (generalTraceMap A m₁ B D m P))
    (hψ_T₃ : ∀ P ∈ stiefelPosSelectorSet D,
      0 ≤ partialDeriv ψ (Sum.inr ()) (generalTraceMap A m₁ B D m P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (ψ ∘ generalTraceMap A m₁ B D m) α ε₀)
      (smoothedNEPvMatrix ψ (generalTraceMap A m₁ B D m) (generalNEPvMatrixFam A m₁ B D m) α ε₀)
      (stiefelPosSelectorSet D) (1 / 2) := by
  refine smoothedRegObj_nepvAnsatz (isAtomicNEPvFamily_generalTraceMap D hA hm₁ hB hm)
    hmem hψ_cvx hψ_diff ?_ hα hε₀
  rintro P hP ((i | j) | ⟨⟩) hnot
  · exact hψ_T₁ P hP i
  · exact absurd trivial hnot
  · exact hψ_T₃ P hP

/-- Global-maximizer NEPv and top-$|k|$-eigenvalue optimality for `generalTraceMap` with selector
$D$. -/
theorem isMaxOn_smoothedRegObj_generalTraceMap_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ} {B : ι₂ → Matrix n n ℝ}
    (D : Matrix n k ℝ) {m : ℕ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm) (hm : 1 ≤ m)
    {ψ : ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ) → ℝ} {Dom : Set ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ)}
    (hmem : ∀ P ∈ stiefelPosSelectorSet D, generalTraceMap A m₁ B D m P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ stiefelPosSelectorSet D,
      DifferentiableAt ℝ ψ (generalTraceMap A m₁ B D m P))
    (hψ_T₁ : ∀ P ∈ stiefelPosSelectorSet D, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl (Sum.inl i)) (generalTraceMap A m₁ B D m P))
    (hψ_T₃ : ∀ P ∈ stiefelPosSelectorSet D,
      0 ≤ partialDeriv ψ (Sum.inr ()) (generalTraceMap A m₁ B D m P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ stiefelPosSelectorSet D)
    (hmax : IsMaxOn (smoothedRegObj (ψ ∘ generalTraceMap A m₁ B D m) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution
      (smoothedNEPvMatrix ψ (generalTraceMap A m₁ B D m) (generalNEPvMatrixFam A m₁ B D m) α ε₀)
      P_star ∧
      ∀ (hH : (smoothedNEPvMatrix ψ (generalTraceMap A m₁ B D m)
          (generalNEPvMatrixFam A m₁ B D m) α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * smoothedNEPvMatrix ψ (generalTraceMap A m₁ B D m)
          (generalNEPvMatrixFam A m₁ B D m) α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := smoothedRegObj_generalTraceMap_nepvAnsatz D hA hm₁ hB hm hmem hψ_cvx hψ_diff
    hψ_T₁ hψ_T₃ hα hε₀
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hP_mem
    (isMaxOn_iff.mpr fun Q hQ ↦
      isMaxOn_iff.mp hmax Q (stiefelPosSelectorSet_subset_stiefelMatrixSet D hQ))

/-- Two-block quadratic trace tuple $T_0(P) = [T_1(P); T_2(P)]$ when no selector term $T_3$ is
present ($\mathbb{P} = \mathbb{O}^{n \times k}$). -/
def quadGeneralTraceMap {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (P : Matrix n k ℝ) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim (fun i ↦ ((Pᵀ * A i * P) ^ (m₁ i)).trace) (fun j ↦ (Pᵀ * B j * P).trace)

/-- Definitional expansion of `quadGeneralTraceMap`. -/
theorem quadGeneralTraceMap_def {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ) (P : Matrix n k ℝ) :
    quadGeneralTraceMap A m₁ B P =
      Sum.elim (fun i ↦ ((Pᵀ * A i * P) ^ (m₁ i)).trace) (fun j ↦ (Pᵀ * B j * P).trace) := by rfl

/-- Evaluation of `quadGeneralTraceMap` on block $T_1$. -/
@[simp, grind =]
theorem quadGeneralTraceMap_inl {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (P : Matrix n k ℝ) (i : ι₁) :
    quadGeneralTraceMap A m₁ B P (Sum.inl i) = ((Pᵀ * A i * P) ^ (m₁ i)).trace := by rfl

/-- Evaluation of `quadGeneralTraceMap` on block $T_2$. -/
@[simp, grind =]
theorem quadGeneralTraceMap_inr {ι₁ ι₂ n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (P : Matrix n k ℝ) (j : ι₂) :
    quadGeneralTraceMap A m₁ B P (Sum.inr j) = (Pᵀ * B j * P).trace := by rfl

/-- Symmetric NEPv matrix family associated with `quadGeneralTraceMap`. -/
def quadGeneralNEPvMatrixFam {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ) :
    ι₁ ⊕ ι₂ → Matrix n k ℝ → Matrix n n ℝ :=
  Sum.elim (fun i ↦ quadPowNEPvMatrix (A i) (m₁ i)) (fun j _ ↦ (2 : ℝ) • B j)

/-- Definitional expansion of `quadGeneralNEPvMatrixFam`. -/
theorem quadGeneralNEPvMatrixFam_def {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (r : ι₁ ⊕ ι₂) (P : Matrix n k ℝ) :
    quadGeneralNEPvMatrixFam A m₁ B r P =
      Sum.elim (fun i ↦ quadPowNEPvMatrix (A i) (m₁ i)) (fun j _ ↦ (2 : ℝ) • B j) r P := by rfl

/-- Evaluation of `quadGeneralNEPvMatrixFam` on block $T_1$. -/
@[simp, grind =]
theorem quadGeneralNEPvMatrixFam_inl {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (i : ι₁) (P : Matrix n k ℝ) :
    quadGeneralNEPvMatrixFam A m₁ B (Sum.inl i) P = quadPowNEPvMatrix (A i) (m₁ i) P := by rfl

/-- Evaluation of `quadGeneralNEPvMatrixFam` on block $T_2$. -/
@[simp, grind =]
theorem quadGeneralNEPvMatrixFam_inr {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : ι₁ → Matrix n n ℝ) (m₁ : ι₁ → ℕ) (B : ι₂ → Matrix n n ℝ)
    (j : ι₂) (P : Matrix n k ℝ) :
    quadGeneralNEPvMatrixFam A m₁ B (Sum.inr j) P = (2 : ℝ) • B j := by rfl

/-- Consistent atomic family property for `quadGeneralTraceMap` on `Matrix.stiefelMatrixSet n k`
(postprocessing factor $Q = I_k$). -/
theorem isAtomicNEPvFamily_quadGeneralTraceMap {ι₁ ι₂ n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ}
    {B : ι₂ → Matrix n n ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm) :
    IsAtomicNEPvFamily (quadGeneralTraceMap A m₁ B) (quadGeneralNEPvMatrixFam A m₁ B)
      (Matrix.stiefelMatrixSet n k) 2
      (Sum.elim (fun i ↦ 2 * ((m₁ i - 1 : ℕ) : ℝ)) (fun _ ↦ 0))
      (Sum.elim (fun _ ↦ False) (fun _ ↦ True)) := by
  have hAsymm : ∀ i, (A i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hA i).isHermitian.eq
  have hone : (1 : Matrix k k ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.mul_one]
  rw [isAtomicNEPvFamily_def]
  refine ⟨Set.Subset.rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact mul_nonneg zero_le_two (Nat.cast_nonneg _)
    · exact le_rfl
  · rintro (i | j) P _
    · exact isSymm_quadPowNEPvMatrix (hAsymm i) (m₁ i) P
    · rw [quadGeneralNEPvMatrixFam_inr, Matrix.IsSymm, Matrix.transpose_smul, (hB j).eq]
  · rintro (i | j) P _
    · exact (quadPow_cross_trace_le_and_diag (hA i) (hm₁ i) P P hone).1
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  · intro P_hat hPh P _
    refine ⟨1, hone, by simpa only [Matrix.mul_one] using hPh, ?_, ?_⟩
    · rintro (i | j)
      · exact (quadPow_cross_trace_le_and_diag (hA i) (hm₁ i) P_hat P hone).2
      · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · rintro (i | j) hi
      · exact False.elim hi
      · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Smoothed $(2,1)$-regularized `NEPvAnsatz` for the selector-free `quadGeneralTraceMap` family on
`Matrix.stiefelMatrixSet n k`. -/
theorem smoothedRegObj_quadGeneralTraceMap_nepvAnsatz
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ} {B : ι₂ → Matrix n n ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm)
    {ψ : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {Dom : Set (ι₁ ⊕ ι₂ → ℝ)}
    (hmem : ∀ P ∈ Matrix.stiefelMatrixSet n k, quadGeneralTraceMap A m₁ B P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ Matrix.stiefelMatrixSet n k,
      DifferentiableAt ℝ ψ (quadGeneralTraceMap A m₁ B P))
    (hψ_T₁ : ∀ P ∈ Matrix.stiefelMatrixSet n k, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl i) (quadGeneralTraceMap A m₁ B P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (ψ ∘ quadGeneralTraceMap A m₁ B) α ε₀)
      (smoothedNEPvMatrix ψ (quadGeneralTraceMap A m₁ B) (quadGeneralNEPvMatrixFam A m₁ B) α ε₀)
      (Matrix.stiefelMatrixSet n k) (1 / 2) := by
  refine smoothedRegObj_nepvAnsatz (isAtomicNEPvFamily_quadGeneralTraceMap hA hm₁ hB)
    hmem hψ_cvx hψ_diff ?_ hα hε₀
  rintro P hP (i | _) hnot
  · exact hψ_T₁ P hP i
  · exact absurd trivial hnot

/-- Unconditional global-maximizer NEPv and top-$|k|$-eigenvalue optimality on
`Matrix.stiefelMatrixSet n k` for the selector-free `quadGeneralTraceMap` family. -/
theorem isMaxOn_smoothedRegObj_quadGeneralTraceMap_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {m₁ : ι₁ → ℕ} {B : ι₂ → Matrix n n ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hm₁ : ∀ i, 1 ≤ m₁ i) (hB : ∀ j, (B j).IsSymm)
    {ψ : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {Dom : Set (ι₁ ⊕ ι₂ → ℝ)}
    (hmem : ∀ P ∈ Matrix.stiefelMatrixSet n k, quadGeneralTraceMap A m₁ B P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ Matrix.stiefelMatrixSet n k,
      DifferentiableAt ℝ ψ (quadGeneralTraceMap A m₁ B P))
    (hψ_T₁ : ∀ P ∈ Matrix.stiefelMatrixSet n k, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl i) (quadGeneralTraceMap A m₁ B P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (ψ ∘ quadGeneralTraceMap A m₁ B) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    IsNEPvSolution
      (smoothedNEPvMatrix ψ (quadGeneralTraceMap A m₁ B) (quadGeneralNEPvMatrixFam A m₁ B) α ε₀)
      P_star ∧
      ∀ (hH : (smoothedNEPvMatrix ψ (quadGeneralTraceMap A m₁ B)
          (quadGeneralNEPvMatrixFam A m₁ B) α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * smoothedNEPvMatrix ψ (quadGeneralTraceMap A m₁ B)
          (quadGeneralNEPvMatrixFam A m₁ B) α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) :=
  isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq
    (smoothedRegObj_quadGeneralTraceMap_nepvAnsatz hA hm₁ hB hmem hψ_cvx hψ_diff hψ_T₁ hα hε₀)
    hP_mem hmax

end GeneralTraceFamily

/-! ### 2. Spectral shift for `m_i = 2` (with and without selector) and UMDS -/

section SpectralShiftAndUMDS

/-- Stiefel spectral-shift identity for $m = 2$: for any $A \in \mathbb{R}^{n \times n}$,
$\mu \in \mathbb{R}$, and $P \in \mathbb{O}^{n \times k}$,
$\mathrm{tr}((P^\top A P)^2) = \mathrm{tr}((P^\top (A + \mu I_n) P)^2) -
2 \mu \, \mathrm{tr}(P^\top A P) - |k| \mu^2$. -/
theorem trace_quad_sq_shift {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (μ : ℝ) {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    ((Pᵀ * A * P) ^ 2).trace =
      ((Pᵀ * (A + μ • (1 : Matrix n n ℝ)) * P) ^ 2).trace -
        2 * μ * (Pᵀ * A * P).trace - (Fintype.card k : ℝ) * μ ^ 2 := by
  have hPtP : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  set S : Matrix k k ℝ := Pᵀ * A * P
  have hshift : Pᵀ * (A + μ • (1 : Matrix n n ℝ)) * P = S + μ • (1 : Matrix k k ℝ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPtP]
  have hsq : (S + μ • (1 : Matrix k k ℝ)) ^ 2 =
      S ^ 2 + (2 * μ) • S + (μ ^ 2) • (1 : Matrix k k ℝ) := by
    have h11 : (μ • (1 : Matrix k k ℝ)) * (μ • (1 : Matrix k k ℝ)) =
        (μ ^ 2) • (1 : Matrix k k ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, sq]
    rw [sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h11, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← add_assoc,
      add_assoc (S * S) (μ • S) (μ • S), ← add_smul]
    congr 2
    noncomm_ring
  rw [hshift, hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  ring

/-- For symmetric $A \in \mathbb{R}^{n \times n}$, the squared Frobenius norm
$\|P^\top A P\|_{\mathrm{F}}^2$ equals $\mathrm{tr}((P^\top A P)^2)$. -/
theorem frobenius_norm_quad_sq_eq_trace_sq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Matrix n k ℝ) :
    ‖Pᵀ * A * P‖ ^ 2 = ((Pᵀ * A * P) ^ 2).trace := by
  have hsymm : (Pᵀ * A * P)ᵀ = Pᵀ * A * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hnorm : ‖Pᵀ * A * P‖ ^ 2 = ⟪Pᵀ * A * P, Pᵀ * A * P⟫ := (real_inner_self_eq_norm_sq _).symm
  rw [hnorm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsymm, sq]

/-- Adding $\|A\|_{\mathrm{F}} I_n$ shifts any symmetric matrix $A \in \mathbb{R}^{n \times n}$
into the positive semidefinite cone. -/
theorem posSemidef_add_norm_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A + ‖A‖ • (1 : Matrix n n ℝ)).PosSemidef := by
  have hHerm : (A + ‖A‖ • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, hA.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hnormA : ‖A‖ ^ 2 = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [sq]
  have hrow_cs : ∀ i : n, (∑ j : n, A i j * x j) ^ 2 ≤
      (∑ j : n, (A i j) ^ 2) * (∑ j : n, (x j) ^ 2) := fun i ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) x
  have hAx_sq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
    have hlhs : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i : n, (∑ j : n, A i j * x j) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sq]
    have hrhs : ‖A‖ ^ 2 * (x ⬝ᵥ x) =
        ∑ i : n, (∑ j : n, (A i j) ^ 2) * (∑ j : n, (x j) ^ 2) := by
      rw [hnormA, Finset.sum_mul]
      simp [dotProduct, sq]
    rw [hlhs, hrhs]
    exact Finset.sum_le_sum fun i _ ↦ hrow_cs i
  have hxx_nn : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
  have hcs_quad : (x ⬝ᵥ (A *ᵥ x)) ^ 2 ≤ (‖A‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (A *ᵥ x)) ^ 2
        = (∑ i : n, x i * (A *ᵥ x) i) ^ 2 := rfl
      _ ≤ (∑ i : n, (x i) ^ 2) * (∑ i : n, ((A *ᵥ x) i) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ x)
      _ = (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by simp [dotProduct, sq]
      _ ≤ (x ⬝ᵥ x) * (‖A‖ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hAx_sq hxx_nn
      _ = (‖A‖ * (x ⬝ᵥ x)) ^ 2 := by ring
  have habs : |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (x ⬝ᵥ x) := by
    have hnn : 0 ≤ ‖A‖ * (x ⬝ᵥ x) := mul_nonneg (norm_nonneg A) hxx_nn
    nlinarith [sq_abs (x ⬝ᵥ (A *ᵥ x)), sq_nonneg (|x ⬝ᵥ (A *ᵥ x)| - ‖A‖ * (x ⬝ᵥ x))]
  linarith [neg_abs_le (x ⬝ᵥ (A *ᵥ x))]

/-- Every symmetric matrix $A \in \mathbb{R}^{n \times n}$ admits $\mu \ge 0$ such that
$A + \mu I_n$ is positive semidefinite. -/
theorem exists_nonneg_add_smul_one_posSemidef {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (A + μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  exact ⟨‖A‖, norm_nonneg A, posSemidef_add_norm_smul_one hA⟩

/-- Affine coordinate map rewriting `quadGeneralTraceMap A (fun _ ↦ 2) B P` on
$\mathbb{O}^{n \times k}$ in terms of the spectrally shifted positive semidefinite trace tuple
`quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • 1) (fun _ ↦ 2) (Sum.elim A B) P`. -/
noncomputable def quadSqShiftCoord {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ)
    (y : ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim
    (fun i ↦ y (Sum.inl i) - 2 * ‖A i‖ * y (Sum.inr (Sum.inl i)) - (card_k : ℝ) * ‖A i‖ ^ 2)
    (fun j ↦ y (Sum.inr (Sum.inr j)))

/-- Definitional expansion of `quadSqShiftCoord`. -/
theorem quadSqShiftCoord_def {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) :
    quadSqShiftCoord A card_k y =
      Sum.elim
        (fun i ↦ y (Sum.inl i) - 2 * ‖A i‖ * y (Sum.inr (Sum.inl i)) -
          (card_k : ℝ) * ‖A i‖ ^ 2)
        (fun j ↦ y (Sum.inr (Sum.inr j))) := by rfl

@[simp, grind =]
theorem quadSqShiftCoord_inl {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) (i : ι₁) :
    quadSqShiftCoord A card_k y (Sum.inl i) =
      y (Sum.inl i) - 2 * ‖A i‖ * y (Sum.inr (Sum.inl i)) - (card_k : ℝ) * ‖A i‖ ^ 2 := by rfl

@[simp, grind =]
theorem quadSqShiftCoord_inr {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) (j : ι₂) :
    quadSqShiftCoord A card_k y (Sum.inr j) = y (Sum.inr (Sum.inr j)) := by rfl

/-- On `Matrix.stiefelMatrixSet n k`, `quadSqShiftCoord` recovers the unshifted quadratic-square
trace tuple `quadGeneralTraceMap A (fun _ ↦ 2) B P` from the positive semidefinite shifted tuple.
-/
theorem quadSqShiftCoord_quadGeneralTraceMap {ι₁ ι₂ n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (B : ι₂ → Matrix n n ℝ)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    quadSqShiftCoord A (Fintype.card k)
        (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B) P) =
      quadGeneralTraceMap A (fun _ ↦ 2) B P := by
  ext (i | j)
  · simp only [quadSqShiftCoord_inl, quadGeneralTraceMap_inl, quadGeneralTraceMap_inr,
      Sum.elim_inl]
    exact (trace_quad_sq_shift (A i) ‖A i‖ hP).symm
  · simp [quadSqShiftCoord_inr, quadGeneralTraceMap_inr]

private lemma nepvAnsatz_of_eqOn {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {f g : Matrix n k ℝ → ℝ} {H : Matrix n k ℝ → Matrix n n ℝ}
    {ℙ_set : Set (Matrix n k ℝ)} {ω : ℝ} (hans : NEPvAnsatz g H ℙ_set ω)
    (heq : ∀ P ∈ ℙ_set, f P = g P) : NEPvAnsatz f H ℙ_set ω := by
  obtain ⟨hsub, hω, hsymm, hstep⟩ := nepvAnsatz_iff.mp hans
  refine nepvAnsatz_iff.mpr ⟨hsub, hω, hsymm, fun P_hat hPh P hP η htr ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ, hle⟩ := hstep hPh hP η htr
  exact ⟨Q, hQ, hPQ, by rw [heq P hP, heq (P_hat * Q) hPQ]; exact hle⟩

/-- General $m_i = 2$ spectral-shift `NEPvAnsatz` theorem (selector-free case): when every higher
exponent in block $T_1$ equals $2$, the positive semidefiniteness assumption $A_i \succeq 0$ can be
dropped in favor of mere symmetry of $A_i$ by shifting $A_i \mapsto A_i + \|A_i\|_{\mathrm{F}} I_n$.
-/
theorem smoothedRegObj_quadSqShift_nepvAnsatz
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {B : ι₂ → Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ j, (B j).IsSymm)
    {ψ : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {Dom : Set (ι₁ ⊕ ι₂ → ℝ)}
    (hmem : ∀ P ∈ Matrix.stiefelMatrixSet n k, quadGeneralTraceMap A (fun _ ↦ 2) B P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ Matrix.stiefelMatrixSet n k,
      DifferentiableAt ℝ ψ (quadGeneralTraceMap A (fun _ ↦ 2) B P))
    (hψ_T₁ : ∀ P ∈ Matrix.stiefelMatrixSet n k, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl i) (quadGeneralTraceMap A (fun _ ↦ 2) B P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (ψ ∘ quadGeneralTraceMap A (fun _ ↦ 2) B) α ε₀)
      (smoothedNEPvMatrix (ψ ∘ quadSqShiftCoord A (Fintype.card k))
        (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B))
        (quadGeneralNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B)) α ε₀)
      (Matrix.stiefelMatrixSet n k) (1 / 2) := by
  let L : (ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) →L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim
      (fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl i : ι₁ ⊕ (ι₁ ⊕ ι₂)) -
        (2 * ‖A i‖) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inl i) : ι₁ ⊕ (ι₁ ⊕ ι₂)))
      (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr j) : ι₁ ⊕ (ι₁ ⊕ ι₂))))
  let c : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun i ↦ (Fintype.card k : ℝ) * ‖A i‖ ^ 2) (fun _ ↦ 0)
  have hcoord_eq : quadSqShiftCoord A (Fintype.card k) = fun y ↦ L y - c := by
    ext y (i | j) <;> simp [L, c, smul_eq_mul]
  have hfderiv_coord : ∀ y, HasFDerivAt (quadSqShiftCoord A (Fintype.card k)) L y := fun y ↦ by
    rw [hcoord_eq]
    exact L.hasFDerivAt.sub_const c
  have hcoord_aff : ∀ (x y : ι₁ ⊕ (ι₁ ⊕ ι₂) → ℝ) {a b : ℝ}, a + b = 1 →
      quadSqShiftCoord A (Fintype.card k) (a • x + b • y) =
        a • quadSqShiftCoord A (Fintype.card k) x +
          b • quadSqShiftCoord A (Fintype.card k) y := fun x y {a b} hab ↦ by
    rw [hcoord_eq]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    have hc : c r = (a + b) * c r := by rw [hab, one_mul]
    linarith
  have hcvx_comp :
      ConvexOn ℝ (quadSqShiftCoord A (Fintype.card k) ⁻¹' Dom)
        (ψ ∘ quadSqShiftCoord A (Fintype.card k)) := by
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · simp only [Set.mem_preimage, hcoord_aff x y hab]
      exact hψ_cvx.1 hx hy ha hb hab
    · simp only [Function.comp_apply, hcoord_aff x y hab, smul_eq_mul]
      exact hψ_cvx.2 hx hy ha hb hab
  have hL_single : ∀ i : ι₁,
      L (Pi.single (Sum.inl i : ι₁ ⊕ (ι₁ ⊕ ι₂)) (1 : ℝ)) =
        Pi.single (Sum.inl i : ι₁ ⊕ ι₂) (1 : ℝ) := fun i ↦ by
    ext (i' | j)
    · simp [L, Pi.single_apply]
    · simp [L]
  have hB' : ∀ r : ι₁ ⊕ ι₂, (Sum.elim A B r).IsSymm := by
    rintro (i | j)
    · exact hA i
    · exact hB j
  have hans := smoothedRegObj_quadGeneralTraceMap_nepvAnsatz (k := k) (m₁ := fun _ ↦ 2)
    (fun i ↦ posSemidef_add_norm_smul_one (hA i)) (fun _ ↦ by norm_num) hB'
    (Dom := quadSqShiftCoord A (Fintype.card k) ⁻¹' Dom)
    (fun P hP ↦ by
      simp only [Set.mem_preimage, quadSqShiftCoord_quadGeneralTraceMap A B hP]
      exact hmem P hP)
    hcvx_comp
    (fun P hP ↦ by
      have hd := hψ_diff P hP
      rw [← quadSqShiftCoord_quadGeneralTraceMap A B hP] at hd
      exact hd.comp _ (hfderiv_coord _).differentiableAt)
    (fun P hP i ↦ by
      set y := quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B) P
      have hd := hψ_diff P hP
      rw [← quadSqShiftCoord_quadGeneralTraceMap A B hP] at hd
      have hfc := hd.hasFDerivAt.comp y (hfderiv_coord y)
      rw [partialDeriv_apply, hfc.fderiv, ContinuousLinearMap.comp_apply, hL_single i,
        ← partialDeriv_apply, quadSqShiftCoord_quadGeneralTraceMap A B hP]
      exact hψ_T₁ P hP i)
    hα hε₀
  exact nepvAnsatz_of_eqOn hans fun Q hQ ↦ by
    simp only [smoothedRegObj_apply, Function.comp_apply,
      quadSqShiftCoord_quadGeneralTraceMap A B hQ]

/-- Global-maximizer NEPv and top-$|k|$-eigenvalue optimality for the general $m_i = 2$
spectrally shifted trace-power family (selector-free case) with arbitrary symmetric matrices $A_i$.
-/
theorem isMaxOn_smoothedRegObj_quadSqShift_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {B : ι₂ → Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ j, (B j).IsSymm)
    {ψ : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {Dom : Set (ι₁ ⊕ ι₂ → ℝ)}
    (hmem : ∀ P ∈ Matrix.stiefelMatrixSet n k, quadGeneralTraceMap A (fun _ ↦ 2) B P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ Matrix.stiefelMatrixSet n k,
      DifferentiableAt ℝ ψ (quadGeneralTraceMap A (fun _ ↦ 2) B P))
    (hψ_T₁ : ∀ P ∈ Matrix.stiefelMatrixSet n k, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl i) (quadGeneralTraceMap A (fun _ ↦ 2) B P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (ψ ∘ quadGeneralTraceMap A (fun _ ↦ 2) B) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    let H_shift := smoothedNEPvMatrix (ψ ∘ quadSqShiftCoord A (Fintype.card k))
      (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B))
      (quadGeneralNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B)) α ε₀
    IsNEPvSolution H_shift P_star ∧
      ∀ (hH : (H_shift P_star).IsHermitian)
        (hΩ : (P_starᵀ * H_shift P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) :=
  isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq
    (smoothedRegObj_quadSqShift_nepvAnsatz hA hB hmem hψ_cvx hψ_diff hψ_T₁ hα hε₀)
    hP_mem hmax

/-- Affine coordinate map rewriting `generalTraceMap A (fun _ ↦ 2) B D m P` on
$\mathbb{O}_{D+}^{n \times k}$ in terms of the spectrally shifted positive semidefinite trace
tuple `generalTraceMap (fun i ↦ A i + ‖A i‖ • 1) (fun _ ↦ 2) (Sum.elim A B) D m P`. -/
noncomputable def generalQuadSqShiftCoord {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ)
    (y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) : (ι₁ ⊕ ι₂) ⊕ Unit → ℝ :=
  Sum.elim
    (Sum.elim
      (fun i ↦ y (Sum.inl (Sum.inl i)) - 2 * ‖A i‖ * y (Sum.inl (Sum.inr (Sum.inl i))) -
        (card_k : ℝ) * ‖A i‖ ^ 2)
      (fun j ↦ y (Sum.inl (Sum.inr (Sum.inr j)))))
    (fun u ↦ y (Sum.inr u))

/-- Definitional expansion of `generalQuadSqShiftCoord`. -/
theorem generalQuadSqShiftCoord_def {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) :
    generalQuadSqShiftCoord A card_k y =
      Sum.elim
        (Sum.elim
          (fun i ↦ y (Sum.inl (Sum.inl i)) - 2 * ‖A i‖ * y (Sum.inl (Sum.inr (Sum.inl i))) -
            (card_k : ℝ) * ‖A i‖ ^ 2)
          (fun j ↦ y (Sum.inl (Sum.inr (Sum.inr j)))))
        (fun u ↦ y (Sum.inr u)) := by rfl

@[simp, grind =]
theorem generalQuadSqShiftCoord_inl_inl {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) (i : ι₁) :
    generalQuadSqShiftCoord A card_k y (Sum.inl (Sum.inl i)) =
      y (Sum.inl (Sum.inl i)) - 2 * ‖A i‖ * y (Sum.inl (Sum.inr (Sum.inl i))) -
        (card_k : ℝ) * ‖A i‖ ^ 2 := by rfl

@[simp, grind =]
theorem generalQuadSqShiftCoord_inl_inr {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) (j : ι₂) :
    generalQuadSqShiftCoord A card_k y (Sum.inl (Sum.inr j)) =
      y (Sum.inl (Sum.inr (Sum.inr j))) := by rfl

@[simp, grind =]
theorem generalQuadSqShiftCoord_inr {ι₁ ι₂ n : Type*} [Fintype n]
    (A : ι₁ → Matrix n n ℝ) (card_k : ℕ) (y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) (u : Unit) :
    generalQuadSqShiftCoord A card_k y (Sum.inr u) = y (Sum.inr u) := by rfl

/-- On `Matrix.stiefelMatrixSet n k`, `generalQuadSqShiftCoord` recovers `generalTraceMap A
(fun _ ↦ 2) B D m P` from the positive semidefinite shifted tuple. -/
theorem generalQuadSqShiftCoord_generalTraceMap {ι₁ ι₂ n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : ι₁ → Matrix n n ℝ) (B : ι₂ → Matrix n n ℝ) (D : Matrix n k ℝ) (m : ℕ)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    generalQuadSqShiftCoord A (Fintype.card k)
        (generalTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B) D m P) =
      generalTraceMap A (fun _ ↦ 2) B D m P := by
  ext ((i | j) | ⟨⟩)
  · simp only [generalQuadSqShiftCoord_inl_inl, generalTraceMap_inl_inl, generalTraceMap_inl_inr,
      Sum.elim_inl]
    exact (trace_quad_sq_shift (A i) ‖A i‖ hP).symm
  · simp [generalQuadSqShiftCoord_inl_inr, generalTraceMap_inl_inr]
  · simp [generalQuadSqShiftCoord_inr, generalTraceMap_inr]

/-- General $m_i = 2$ spectral-shift `NEPvAnsatz` theorem with selector block $T_3$ present on
`stiefelPosSelectorSet D`: every $A_i$ need only be symmetric. -/
theorem smoothedRegObj_generalQuadSqShift_nepvAnsatz
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {B : ι₂ → Matrix n n ℝ} (D : Matrix n k ℝ) {m : ℕ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ j, (B j).IsSymm) (hm : 1 ≤ m)
    {ψ : ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ) → ℝ} {Dom : Set ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ)}
    (hmem : ∀ P ∈ stiefelPosSelectorSet D, generalTraceMap A (fun _ ↦ 2) B D m P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ stiefelPosSelectorSet D,
      DifferentiableAt ℝ ψ (generalTraceMap A (fun _ ↦ 2) B D m P))
    (hψ_T₁ : ∀ P ∈ stiefelPosSelectorSet D, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl (Sum.inl i)) (generalTraceMap A (fun _ ↦ 2) B D m P))
    (hψ_T₃ : ∀ P ∈ stiefelPosSelectorSet D,
      0 ≤ partialDeriv ψ (Sum.inr ()) (generalTraceMap A (fun _ ↦ 2) B D m P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (ψ ∘ generalTraceMap A (fun _ ↦ 2) B D m) α ε₀)
      (smoothedNEPvMatrix (ψ ∘ generalQuadSqShiftCoord A (Fintype.card k))
        (generalTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B) D m)
        (generalNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
          (Sum.elim A B) D m) α ε₀)
      (stiefelPosSelectorSet D) (1 / 2) := by
  let L : ((ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) →L[ℝ] ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim
      (Sum.elim
        (fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl i)) -
          (2 * ‖A i‖) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr (Sum.inl i))))
        (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr (Sum.inr j)))))
      (fun u ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr u)))
  let c : (ι₁ ⊕ ι₂) ⊕ Unit → ℝ :=
    Sum.elim (Sum.elim (fun i ↦ (Fintype.card k : ℝ) * ‖A i‖ ^ 2) (fun _ ↦ 0)) (fun _ ↦ 0)
  have hcoord_eq : generalQuadSqShiftCoord A (Fintype.card k) = fun y ↦ L y - c := by
    ext y ((i | j) | u) <;> simp [L, c, smul_eq_mul]
  have hfderiv_coord : ∀ y, HasFDerivAt (generalQuadSqShiftCoord A (Fintype.card k)) L y :=
    fun y ↦ by rw [hcoord_eq]; exact L.hasFDerivAt.sub_const c
  have hcoord_aff : ∀ (x y : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit → ℝ) {a b : ℝ}, a + b = 1 →
      generalQuadSqShiftCoord A (Fintype.card k) (a • x + b • y) =
        a • generalQuadSqShiftCoord A (Fintype.card k) x +
          b • generalQuadSqShiftCoord A (Fintype.card k) y := fun x y {a b} hab ↦ by
    rw [hcoord_eq]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    have hc : c r = (a + b) * c r := by rw [hab, one_mul]
    linarith
  have hcvx_comp :
      ConvexOn ℝ (generalQuadSqShiftCoord A (Fintype.card k) ⁻¹' Dom)
        (ψ ∘ generalQuadSqShiftCoord A (Fintype.card k)) := by
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · simp only [Set.mem_preimage, hcoord_aff x y hab]
      exact hψ_cvx.1 hx hy ha hb hab
    · simp only [Function.comp_apply, hcoord_aff x y hab, smul_eq_mul]
      exact hψ_cvx.2 hx hy ha hb hab
  have hL_single_T₁ : ∀ i : ι₁,
      L (Pi.single (Sum.inl (Sum.inl i) : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit) (1 : ℝ)) =
        Pi.single (Sum.inl (Sum.inl i) : (ι₁ ⊕ ι₂) ⊕ Unit) (1 : ℝ) := fun i ↦ by
    ext ((i' | j) | u)
    · simp [L, Pi.single_apply]
    · simp [L]
    · simp [L]
  have hL_single_T₃ :
      L (Pi.single (Sum.inr () : (ι₁ ⊕ (ι₁ ⊕ ι₂)) ⊕ Unit) (1 : ℝ)) =
        Pi.single (Sum.inr () : (ι₁ ⊕ ι₂) ⊕ Unit) (1 : ℝ) := by
    ext ((i' | j) | u) <;> simp [L]
  have hB' : ∀ r : ι₁ ⊕ ι₂, (Sum.elim A B r).IsSymm := by
    rintro (i | j)
    · exact hA i
    · exact hB j
  have hans := smoothedRegObj_generalTraceMap_nepvAnsatz (k := k) (m₁ := fun _ ↦ 2) D
    (fun i ↦ posSemidef_add_norm_smul_one (hA i)) (fun _ ↦ by norm_num) hB' hm
    (Dom := generalQuadSqShiftCoord A (Fintype.card k) ⁻¹' Dom)
    (fun P hP ↦ by
      simp only [Set.mem_preimage, generalQuadSqShiftCoord_generalTraceMap A B D m hP.1]
      exact hmem P hP)
    hcvx_comp
    (fun P hP ↦ by
      have hd := hψ_diff P hP
      rw [← generalQuadSqShiftCoord_generalTraceMap A B D m hP.1] at hd
      exact hd.comp _ (hfderiv_coord _).differentiableAt)
    (fun P hP i ↦ by
      set y := generalTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B) D m P
      have hd := hψ_diff P hP
      rw [← generalQuadSqShiftCoord_generalTraceMap A B D m hP.1] at hd
      have hfc := hd.hasFDerivAt.comp y (hfderiv_coord y)
      rw [partialDeriv_apply, hfc.fderiv, ContinuousLinearMap.comp_apply, hL_single_T₁ i,
        ← partialDeriv_apply, generalQuadSqShiftCoord_generalTraceMap A B D m hP.1]
      exact hψ_T₁ P hP i)
    (fun P hP ↦ by
      set y := generalTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B) D m P
      have hd := hψ_diff P hP
      rw [← generalQuadSqShiftCoord_generalTraceMap A B D m hP.1] at hd
      have hfc := hd.hasFDerivAt.comp y (hfderiv_coord y)
      rw [partialDeriv_apply, hfc.fderiv, ContinuousLinearMap.comp_apply, hL_single_T₃,
        ← partialDeriv_apply, generalQuadSqShiftCoord_generalTraceMap A B D m hP.1]
      exact hψ_T₃ P hP)
    hα hε₀
  exact nepvAnsatz_of_eqOn hans fun Q hQ ↦ by
    simp only [smoothedRegObj_apply, Function.comp_apply,
      generalQuadSqShiftCoord_generalTraceMap A B D m hQ.1]

/-- Global-maximizer NEPv and top-$|k|$-eigenvalue optimality for the general $m_i = 2$
spectrally shifted trace-power family with selector block $T_3$ and arbitrary symmetric matrices
$A_i$. -/
theorem isMaxOn_smoothedRegObj_generalQuadSqShift_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι₁ ι₂ n k : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι₁ → Matrix n n ℝ} {B : ι₂ → Matrix n n ℝ} (D : Matrix n k ℝ) {m : ℕ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ j, (B j).IsSymm) (hm : 1 ≤ m)
    {ψ : ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ) → ℝ} {Dom : Set ((ι₁ ⊕ ι₂) ⊕ Unit → ℝ)}
    (hmem : ∀ P ∈ stiefelPosSelectorSet D, generalTraceMap A (fun _ ↦ 2) B D m P ∈ Dom)
    (hψ_cvx : ConvexOn ℝ Dom ψ)
    (hψ_diff : ∀ P ∈ stiefelPosSelectorSet D,
      DifferentiableAt ℝ ψ (generalTraceMap A (fun _ ↦ 2) B D m P))
    (hψ_T₁ : ∀ P ∈ stiefelPosSelectorSet D, ∀ i : ι₁,
      0 ≤ partialDeriv ψ (Sum.inl (Sum.inl i)) (generalTraceMap A (fun _ ↦ 2) B D m P))
    (hψ_T₃ : ∀ P ∈ stiefelPosSelectorSet D,
      0 ≤ partialDeriv ψ (Sum.inr ()) (generalTraceMap A (fun _ ↦ 2) B D m P))
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0)
    {P_star : Matrix n k ℝ} (hP_mem : P_star ∈ stiefelPosSelectorSet D)
    (hmax : IsMaxOn (smoothedRegObj (ψ ∘ generalTraceMap A (fun _ ↦ 2) B D m) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    let H_shift := smoothedNEPvMatrix (ψ ∘ generalQuadSqShiftCoord A (Fintype.card k))
      (generalTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B) D m)
      (generalNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2)
        (Sum.elim A B) D m) α ε₀
    IsNEPvSolution H_shift P_star ∧
      ∀ (hH : (H_shift P_star).IsHermitian)
        (hΩ : (P_starᵀ * H_shift P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := smoothedRegObj_generalQuadSqShift_nepvAnsatz D hA hB hm hmem hψ_cvx hψ_diff
    hψ_T₁ hψ_T₃ hα hε₀
  exact isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hP_mem
    (isMaxOn_iff.mpr fun Q hQ ↦
      isMaxOn_iff.mp hmax Q (stiefelPosSelectorSet_subset_stiefelMatrixSet D hQ))

/-- Affine outer function rewriting $\sum_i \mathrm{tr}((P^\top A_i P)^2)$ on
$\mathbb{O}^{n \times k}$ in terms of $T_1(P)_i = \mathrm{tr}((P^\top (A_i + \|A_i\|_{\mathrm{F}}
I_n) P)^2)$ and $T_2(P)_i = \mathrm{tr}(P^\top A_i P)$. -/
noncomputable def umdsShiftedOuterFn {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℝ) (card_k : ℕ) (x : ι ⊕ ι → ℝ) : ℝ :=
  (∑ i : ι, x (Sum.inl i)) - (∑ i : ι, 2 * ‖A i‖ * x (Sum.inr i)) -
    ∑ i : ι, (card_k : ℝ) * ‖A i‖ ^ 2

/-- Definitional expansion of `umdsShiftedOuterFn`. -/
theorem umdsShiftedOuterFn_def {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℝ) (card_k : ℕ) (x : ι ⊕ ι → ℝ) :
    umdsShiftedOuterFn A card_k x =
      (∑ i : ι, x (Sum.inl i)) - (∑ i : ι, 2 * ‖A i‖ * x (Sum.inr i)) -
        ∑ i : ι, (card_k : ℝ) * ‖A i‖ ^ 2 := by rfl

/-- Evaluation of `umdsShiftedOuterFn`. -/
@[simp, grind =]
theorem umdsShiftedOuterFn_apply {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℝ) (card_k : ℕ) (x : ι ⊕ ι → ℝ) :
    umdsShiftedOuterFn A card_k x =
      (∑ i : ι, x (Sum.inl i)) - (∑ i : ι, 2 * ‖A i‖ * x (Sum.inr i)) -
        ∑ i : ι, (card_k : ℝ) * ‖A i‖ ^ 2 := by rfl

/-- On `Matrix.stiefelMatrixSet n k`, the UMDS objective $\sum_i \|P^\top A_i P\|_{\mathrm{F}}^2$
for symmetric $A_i$ coincides with the affine convex composition
`umdsShiftedOuterFn A (Fintype.card k)` composed with `quadGeneralTraceMap`. -/
theorem sum_frobenius_norm_quad_sq_eq_umdsShiftedOuterFn {ι n k : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    (∑ i : ι, ‖Pᵀ * A i * P‖ ^ 2) =
      umdsShiftedOuterFn A (Fintype.card k)
        (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2) A P) := by
  simp only [umdsShiftedOuterFn_apply, quadGeneralTraceMap_inl, quadGeneralTraceMap_inr]
  have hterm : ∀ i : ι, ‖Pᵀ * A i * P‖ ^ 2 =
      ((Pᵀ * (A i + ‖A i‖ • (1 : Matrix n n ℝ)) * P) ^ 2).trace -
        2 * ‖A i‖ * (Pᵀ * A i * P).trace - (Fintype.card k : ℝ) * ‖A i‖ ^ 2 := fun i ↦ by
    rw [frobenius_norm_quad_sq_eq_trace_sq (hA i) P, trace_quad_sq_shift (A i) ‖A i‖ hP]
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- Via spectral shifting, the smoothed $(2,1)$-regularized UMDS objective for arbitrary symmetric
matrices $A_i$ (without assuming $A_i \succeq 0$) satisfies `NEPvAnsatz` on
`Matrix.stiefelMatrixSet n k` with $\omega = 1 / 2$. -/
theorem smoothedRegObj_umds_nepvAnsatz {ι n k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz
      (smoothedRegObj (fun P : Matrix n k ℝ ↦ ∑ i : ι, ‖Pᵀ * A i * P‖ ^ 2) α ε₀)
      (smoothedNEPvMatrix (umdsShiftedOuterFn A (Fintype.card k))
        (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2) A)
        (quadGeneralNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2) A)
        α ε₀)
      (Matrix.stiefelMatrixSet n k) (1 / 2) := by
  set L : (ι ⊕ ι → ℝ) →L[ℝ] ℝ :=
    (∑ i : ι, ContinuousLinearMap.proj (R := ℝ) (Sum.inl i : ι ⊕ ι)) -
      ∑ i : ι, (2 * ‖A i‖) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr i : ι ⊕ ι)
  set c : ℝ := ∑ i : ι, (Fintype.card k : ℝ) * ‖A i‖ ^ 2
  have hψ_eq : umdsShiftedOuterFn A (Fintype.card k) = fun x ↦ L x - c := by
    ext x
    simp [L, c, umdsShiftedOuterFn_apply, smul_eq_mul]
  have hfderiv : ∀ x, HasFDerivAt (umdsShiftedOuterFn A (Fintype.card k)) L x := fun x ↦ by
    rw [hψ_eq]
    exact L.hasFDerivAt.sub_const c
  have hcvx : ConvexOn ℝ Set.univ (umdsShiftedOuterFn A (Fintype.card k)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    rw [hψ_eq]
    simp only [map_add, map_smul, smul_eq_mul]
    have hc : c = (a + b) * c := by rw [hab, one_mul]
    linarith
  have hans := smoothedRegObj_quadGeneralTraceMap_nepvAnsatz (k := k) (m₁ := fun _ ↦ 2)
    (fun i ↦ posSemidef_add_norm_smul_one (hA i)) (fun _ ↦ by norm_num) hA
    (Dom := Set.univ) (fun _ _ ↦ Set.mem_univ _) hcvx
    (fun P _ ↦ (hfderiv _).differentiableAt)
    (fun P _ i ↦ by
      rw [partialDeriv_apply, (hfderiv _).fderiv]
      have hval : L (Pi.single (Sum.inl i : ι ⊕ ι) (1 : ℝ)) = 1 := by
        dsimp only [L]
        simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        simp [Pi.single_apply]
      rw [hval]
      exact zero_le_one)
    hα hε₀
  exact nepvAnsatz_of_eqOn hans fun Q hQ ↦ by
    simp only [smoothedRegObj_apply, Function.comp_apply,
      sum_frobenius_norm_quad_sq_eq_umdsShiftedOuterFn hA hQ]

/-- Unconditional global-maximizer NEPv and top-$|k|$-eigenvalue optimality for the smoothed
$(2,1)$-regularized UMDS objective with arbitrary symmetric matrices $A_i$. -/
theorem isMaxOn_smoothedRegObj_umds_imp_isNEPvSolution_and_eigenvalues₀_eq
    {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_mem : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (fun P : Matrix n k ℝ ↦ ∑ i : ι, ‖Pᵀ * A i * P‖ ^ 2) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    let H_umds := smoothedNEPvMatrix (umdsShiftedOuterFn A (Fintype.card k))
      (quadGeneralTraceMap (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2) A)
      (quadGeneralNEPvMatrixFam (fun i ↦ A i + ‖A i‖ • (1 : Matrix n n ℝ)) (fun _ ↦ 2) A) α ε₀
    IsNEPvSolution H_umds P_star ∧
      ∀ (hH : (H_umds P_star).IsHermitian)
        (hΩ : (P_starᵀ * H_umds P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) :=
  isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq (smoothedRegObj_umds_nepvAnsatz hA hα hε₀)
    hP_mem hmax

end SpectralShiftAndUMDS

end Papers.arxiv_2609_26675

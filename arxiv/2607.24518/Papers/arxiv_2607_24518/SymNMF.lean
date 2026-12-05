module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Symmetric Non-negative Matrix Factorization: Objective, Identifiability, and Gradients

This module formalizes the Symmetric Non-negative Matrix Factorization (SymNMF) problem, its
identifiability symmetries and non-symmetries, the $O(nk)$-intermediate trace-identity
reformulation, and the exact Fréchet derivative and analytic gradient over the canonical Frobenius
normed space (`Matrix.Norms.Frobenius`) from Sections 2, 2.1, and 3.3 of Lavinia Ghita, Dhruv
Desai, Jake Goldberg, and Roman Yokunda Enzmann, *"Low-Rank Dependence Decomposition via
Accelerated Symmetric Non-negative Matrix Factorization"* (`arXiv:2607.24518v1`), under standard
Lean axioms.

## Main declarations

* Canonical carriers reused from `PaperLib` and `Mathlib`: `Matrix.IsEntrywiseNonneg`
  (entrywise non-negativity $A \ge 0$), `Matrix.IsStrictlyPositive` (entrywise strict
  positivity $A > 0$, bridged via `isEntrywiseNonneg_of_isStrictlyPositive`), and
  `Equiv.Perm.permMatrix` (permutation matrices $\Pi_\sigma$, with
  `isEntrywiseNonneg_permMatrix` and `isEntrywiseNonneg_mul_permMatrix`).
* `Papers.«arxiv-2607.24518».frobeniusNormSq_eq_sum_sq`,
  `Papers.«arxiv-2607.24518».frobeniusNormSq_eq_trace_transpose_mul`,
  `Papers.«arxiv-2607.24518».trace_eq_card_of_unit_diag`, and
  `Papers.«arxiv-2607.24518».card_le_frobeniusNormSq_of_unit_diag`: canonical Frobenius
  norm-squared identities and the unit-diagonal trace inequality $n = \mathrm{tr}(S) \le \|S\|_F^2$.
* `Papers.«arxiv-2607.24518».symnmfLoss`: SymNMF objective $f(H) = \|S - H H^\top\|_F^2$, with
  orthogonal-group rotational invariance (`symnmfLoss_mul_orthogonalGroup`), column-permutation
  invariance (`symnmfLoss_mul_permMatrix`), exact rigidity of non-negative orthogonal matrices as
  permutation matrices (`mem_orthogonalGroup_and_isEntrywiseNonneg_iff_exists_permMatrix`), lack
  of diagonal-scaling freedom (`mul_uniform_diagonal_ne_self`,
  `mul_diagonal_ne_self_of_orthonormal_cols`), and the memory-efficient trace identity
  `symnmfLoss_eq_trace_identity`:
  $\|S - H H^\top\|_F^2 = \|S\|_F^2 - 2\,\mathrm{tr}(H^\top S H) + \|H^\top H\|_F^2$.
* `Papers.«arxiv-2607.24518».symnmfGrad` and `Papers.«arxiv-2607.24518».frobeniusTraceCLM`: exact
  analytic gradient $\nabla_H f(H) = 4(H(H^\top H) - S H)$ and Frobenius trace pairing, together
  with total Fréchet differentiability `hasFDerivAt_symnmfLoss`, directional derivative
  `hasDerivAt_symnmfLoss_line`, and coordinate partial derivative `hasDerivAt_symnmfLoss_coord`.

## Source correspondence

* Section 2 (`\label{snmf}`, `\label{eq:symnmf}`, lines 183–205): `Matrix.IsEntrywiseNonneg`,
  `Matrix.IsStrictlyPositive`, `isEntrywiseNonneg_of_isStrictlyPositive`, `symnmfLoss`,
  `symnmfLoss_mul_orthogonal`, `symnmfLoss_mul_orthogonalGroup`, `Equiv.Perm.permMatrix`,
  `isEntrywiseNonneg_permMatrix`, `isEntrywiseNonneg_mul_permMatrix`,
  `mul_permMatrix_mul_transpose`, `symnmfLoss_mul_permMatrix`,
  `mem_orthogonalGroup_and_isEntrywiseNonneg_iff_exists_permMatrix`,
  `mul_diagonal_mul_transpose`, `mul_uniform_diagonal_ne_self`,
  `mul_diagonal_ne_self_of_orthonormal_cols`.
* Section 2.1 (`\label{snmf:loss}`, `\label{eq:trace_loss}`, lines 207–238):
  `symnmfLoss_eq_trace_identity`, `symnmfLoss_eq_trace_form`, `symnmfGrad`, `symnmfGrad_assoc`,
  `frobeniusTraceCLM`, `hasFDerivAt_symnmfLoss`, `hasDerivAt_symnmfLoss_line`,
  `hasDerivAt_symnmfLoss_coord`.
* Section 3.3 (lines 398–403): `trace_eq_card_of_unit_diag`,
  `trace_le_frobeniusNormSq_of_unit_diag`, `card_le_frobeniusNormSq_of_unit_diag`.
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ## 1. Canonical Frobenius Norm-Squared Identities and Unit-Diagonal Trace Bounds -/

/-- Under the canonical Frobenius norm `Matrix.Norms.Frobenius`,
$\|A\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
theorem frobeniusNormSq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Every squared entry $A_{ij}^2$ is bounded above by the squared Frobenius norm $\|A\|_F^2$. -/
theorem entry_sq_le_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [frobeniusNormSq_eq_sum_sq]
  refine le_trans (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum
    (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j')) (Finset.mem_univ i)

/-- The squared Frobenius norm equals the trace of $A^\top A$. -/
theorem frobeniusNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_eq_sum_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- The squared Frobenius norm equals the trace of $A A^\top$. -/
theorem frobeniusNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← Matrix.frobenius_norm_transpose A, frobeniusNormSq_eq_trace_transpose_mul,
    Matrix.transpose_transpose]

/-- Cauchy–Schwarz inequality for the Frobenius trace pairing:
$|\mathrm{tr}(A^\top B)| \le \|A\|_F \|B\|_F$. -/
theorem abs_trace_transpose_mul_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have htr : (Aᵀ * B).trace = ∑ p : m × n, A p.1 p.2 * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  have hA : ‖A‖ ^ 2 = ∑ p : m × n, (A p.1 p.2) ^ 2 := by
    rw [frobeniusNormSq_eq_sum_sq, ← Finset.sum_product', Finset.univ_product_univ]
  have hB : ‖B‖ ^ 2 = ∑ p : m × n, (B p.1 p.2) ^ 2 := by
    rw [frobeniusNormSq_eq_sum_sq, ← Finset.sum_product', Finset.univ_product_univ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : m × n ↦ A p.1 p.2) (fun p : m × n ↦ B p.1 p.2)
  rw [← htr, ← hA, ← hB, ← mul_pow] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg B))] at hsqrt

/-- Quadratic expansion of the squared Frobenius norm of a difference:
$\|A - B\|_F^2 = \|A\|_F^2 - 2\,\mathrm{tr}(A^\top B) + \|B\|_F^2$. -/
theorem frobeniusNormSq_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * (Aᵀ * B).trace + ‖B‖ ^ 2 := by
  rw [frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq]
  have htr : (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [htr, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic expansion of the squared Frobenius norm of a sum:
$\|A + B\|_F^2 = \|A\|_F^2 + 2\,\mathrm{tr}(A^\top B) + \|B\|_F^2$. -/
theorem frobeniusNormSq_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (Aᵀ * B).trace + ‖B‖ ^ 2 := by
  have h := frobeniusNormSq_sub A (-B)
  simp only [sub_neg_eq_add, Matrix.mul_neg, Matrix.trace_neg, norm_neg] at h
  linarith

/-- A square matrix with unit diagonal ($S_{ii} = 1$ for all $i$) has trace equal to the
dimension $n$. -/
theorem trace_eq_card_of_unit_diag {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (hS : ∀ i : n, S i i = 1) : S.trace = (Fintype.card n : ℝ) := by
  simp [Matrix.trace, hS]

/-- For a square matrix with unit diagonal ($S_{ii} = 1$), the squared Frobenius norm dominates
the trace: $\mathrm{tr}(S) \le \|S\|_F^2$. -/
theorem trace_le_frobeniusNormSq_of_unit_diag {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (hS : ∀ i : n, S i i = 1) : S.trace ≤ ‖S‖ ^ 2 := by
  rw [frobeniusNormSq_eq_sum_sq]
  simp only [Matrix.trace]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : S i i = (S i i) ^ 2 := by rw [hS i]; norm_num
  rw [Matrix.diag_apply, h1]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (S i j)) (Finset.mem_univ i)

/-- For a square matrix with unit diagonal ($S_{ii} = 1$), the dimension $n$ is bounded above
by the squared Frobenius norm: $n \le \|S\|_F^2$. -/
theorem card_le_frobeniusNormSq_of_unit_diag {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (hS : ∀ i : n, S i i = 1) : (Fintype.card n : ℝ) ≤ ‖S‖ ^ 2 := by
  rw [← trace_eq_card_of_unit_diag S hS]
  exact trace_le_frobeniusNormSq_of_unit_diag S hS

/-! ## 2. SymNMF Objective, Identifiability, and Memory-Efficient Trace Reformulation -/

/-- Every entrywise strictly positive real matrix is entrywise non-negative. -/
theorem isEntrywiseNonneg_of_isStrictlyPositive {m n : Type*} {A : Matrix m n ℝ}
    (hA : A.IsStrictlyPositive) : A.IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ (Matrix.isStrictlyPositive_iff.mp hA i j).le

/-- The Symmetric Non-negative Matrix Factorization (SymNMF) objective
$f(H) = \|S - H H^\top\|_F^2$ measured in the canonical Frobenius norm `Matrix.Norms.Frobenius`. -/
noncomputable def symnmfLoss {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : ℝ :=
  ‖S - H * Hᵀ‖ ^ 2

theorem symnmfLoss_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : symnmfLoss S H = ‖S - H * Hᵀ‖ ^ 2 := by rfl

/-- The SymNMF objective is always non-negative. -/
theorem symnmfLoss_nonneg {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : 0 ≤ symnmfLoss S H := by
  rw [symnmfLoss_def]
  exact sq_nonneg _

/-- At $H = 0$, the SymNMF objective equals the squared Frobenius norm of $S$. -/
@[simp, grind =]
theorem symnmfLoss_zero_right {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) :
    symnmfLoss S (0 : Matrix n k ℝ) = ‖S‖ ^ 2 := by
  simp [symnmfLoss_def]

/-- The SymNMF objective vanishes if and only if $S = H H^\top$. -/
theorem symnmfLoss_eq_zero_iff {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : symnmfLoss S H = 0 ↔ S = H * Hᵀ := by
  rw [symnmfLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Right-multiplying $H$ by a matrix $Q$ with $Q Q^\top = I_k$ leaves the Gram reconstruction
$H H^\top$ invariant: $(H Q)(H Q)^\top = H H^\top$. -/
theorem mul_transpose_mul_self_of_orthogonal {n k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Q * Qᵀ = 1) :
    (H * Q) * (H * Q)ᵀ = H * Hᵀ := by
  calc
    (H * Q) * (H * Q)ᵀ = H * (Q * Qᵀ) * Hᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc H Q, ← Matrix.mul_assoc Q Qᵀ Hᵀ,
        ← Matrix.mul_assoc H (Q * Qᵀ) Hᵀ]
    _ = H * Hᵀ := by rw [hQ, Matrix.mul_one]

/-- Rotational invariance of the unconstrained SymNMF objective under right-multiplication by any
matrix $Q$ satisfying $Q Q^\top = I_k$. -/
theorem symnmfLoss_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Q * Qᵀ = 1) :
    symnmfLoss S (H * Q) = symnmfLoss S H := by
  rw [symnmfLoss_def, symnmfLoss_def, mul_transpose_mul_self_of_orthogonal H hQ]

/-- Rotational invariance of the unconstrained SymNMF objective under right-multiplication by any
orthogonal matrix $Q \in O(k)$ (`Matrix.orthogonalGroup k ℝ`). -/
theorem symnmfLoss_mul_orthogonalGroup {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (Q : Matrix.orthogonalGroup k ℝ) :
    symnmfLoss S (H * (Q : Matrix k k ℝ)) = symnmfLoss S H := by
  refine symnmfLoss_mul_orthogonal S H ?_
  have hQ : (Q : Matrix k k ℝ) * star (Q : Matrix k k ℝ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp Q.2
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

/-- Every permutation matrix has non-negative entries. -/
theorem isEntrywiseNonneg_permMatrix {k : Type*} [DecidableEq k] (σ : Equiv.Perm k) :
    (σ.permMatrix ℝ).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr (Equiv.Perm.permMatrix_nonneg σ)

/-- Right-multiplying an entrywise non-negative factor $H$ by a permutation matrix preserves
entrywise non-negativity. -/
theorem isEntrywiseNonneg_mul_permMatrix {n k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) (σ : Equiv.Perm k) :
    (H * σ.permMatrix ℝ).IsEntrywiseNonneg :=
  hH.mul (isEntrywiseNonneg_permMatrix σ)

/-- Permuting the columns of $H$ leaves the outer product $H H^\top$ invariant:
$(H \Pi)(H \Pi)^\top = H H^\top$. -/
theorem mul_permMatrix_mul_transpose {n k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ) (σ : Equiv.Perm k) :
    (H * σ.permMatrix ℝ) * (H * σ.permMatrix ℝ)ᵀ = H * Hᵀ :=
  mul_transpose_mul_self_of_orthogonal H
    ((Matrix.mem_orthogonalGroup_iff k ℝ).mp (Matrix.permMatrix_mem_orthogonalGroup ℝ σ))

/-- Column-permutation invariance of the SymNMF objective:
$f(H \Pi) = f(H)$ for every permutation matrix $\Pi$. -/
theorem symnmfLoss_mul_permMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (σ : Equiv.Perm k) :
    symnmfLoss S (H * σ.permMatrix ℝ) = symnmfLoss S H :=
  symnmfLoss_mul_orthogonal S H
    ((Matrix.mem_orthogonalGroup_iff k ℝ).mp (Matrix.permMatrix_mem_orthogonalGroup ℝ σ))

/-- Identifiability rigidity of non-negativity on the orthogonal group: a matrix $Q \in O(k)$ is
entrywise non-negative (equivalently, right-multiplication by $Q$ preserves non-negativity on
$\mathbb{R}_+^{k \times k}$) if and only if $Q$ is a permutation matrix $Q = \Pi_\sigma$. -/
theorem mem_orthogonalGroup_and_isEntrywiseNonneg_iff_exists_permMatrix
    {k : Type*} [Fintype k] [DecidableEq k] (Q : Matrix k k ℝ) :
    (Q ∈ Matrix.orthogonalGroup k ℝ ∧ Q.IsEntrywiseNonneg) ↔
      ∃ σ : Equiv.Perm k, Q = σ.permMatrix ℝ := by
  constructor
  · rintro ⟨hQ_orth, hQ_nn⟩
    rw [Matrix.isEntrywiseNonneg_iff] at hQ_nn
    have hQ_right : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ_orth
    have hQ_left : Qᵀ * Q = 1 := (Matrix.mem_unitaryGroup_iff').mp hQ_orth
    have hrow_orth : ∀ (i : k) {j₁ j₂ : k}, j₁ ≠ j₂ → Q i j₁ * Q i j₂ = 0 := by
      intro i j₁ j₂ hne
      have h0 : ∑ r : k, Q r j₁ * Q r j₂ = 0 := by
        have hmul := congrFun (congrFun hQ_left j₁) j₂
        simpa [Matrix.mul_apply, hne] using hmul
      exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hQ_nn r j₁) (hQ_nn r j₂)).mp
        h0 i (Finset.mem_univ i)
    have hcol_orth : ∀ (j : k) {i₁ i₂ : k}, i₁ ≠ i₂ → Q i₁ j * Q i₂ j = 0 := by
      intro j i₁ i₂ hne
      have h0 : ∑ c : k, Q i₁ c * Q i₂ c = 0 := by
        have hmul := congrFun (congrFun hQ_right i₁) i₂
        simpa [Matrix.mul_apply, hne] using hmul
      exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ mul_nonneg (hQ_nn i₁ c) (hQ_nn i₂ c)).mp
        h0 j (Finset.mem_univ j)
    have hrow_sq : ∀ i : k, ∑ j : k, (Q i j) ^ 2 = 1 := by
      intro i
      have hmul := congrFun (congrFun hQ_right i) i
      simpa [Matrix.mul_apply, sq] using hmul
    have hrow_pos : ∀ i : k, ∃ j : k, 0 < Q i j := by
      intro i
      by_contra h
      push Not at h
      have h0 : ∀ j : k, Q i j = 0 := fun j ↦ le_antisymm (h j) (hQ_nn i j)
      have h1 := hrow_sq i
      simp [h0] at h1
    choose f hf using hrow_pos
    have hQ_eq_zero : ∀ (i j : k), j ≠ f i → Q i j = 0 := by
      intro i j hj
      have hmul := hrow_orth i hj
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (hf i))
    have hQ_eq_one : ∀ i : k, Q i (f i) = 1 := by
      intro i
      have h1 := hrow_sq i
      rw [Finset.sum_eq_single (f i) (fun j _ hj ↦ by rw [hQ_eq_zero i j hj]; ring)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))] at h1
      nlinarith [hf i]
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have hmul := hcol_orth (f i₁) hne
      have h2 : Q i₂ (f i₁) = 1 := heq ▸ hQ_eq_one i₂
      rw [hQ_eq_one i₁, h2] at hmul
      norm_num at hmul
    let σ : Equiv.Perm k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    change Q i j = if j ∈ (some (f i) : Option k) then (1 : ℝ) else 0
    simp only [Option.mem_def, Option.some.injEq]
    split_ifs with hj
    · exact hj ▸ hQ_eq_one i
    · exact hQ_eq_zero i j (Ne.symm hj)
  · rintro ⟨σ, rfl⟩
    exact ⟨Matrix.permMatrix_mem_orthogonalGroup ℝ σ, isEntrywiseNonneg_permMatrix σ⟩

/-- Diagonal column scaling $H \mapsto H\,\mathrm{diag}(c)$ weights the Gram product by $c_j^2$:
$(H\,\mathrm{diag}(c))(H\,\mathrm{diag}(c))^\top = H\,\mathrm{diag}(c^2)\,H^\top$. -/
theorem mul_diagonal_mul_transpose {n k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ) (c : k → ℝ) :
    (H * Matrix.diagonal c) * (H * Matrix.diagonal c)ᵀ =
      H * Matrix.diagonal (fun j ↦ (c j) ^ 2) * Hᵀ := by
  have hdiag :
      Matrix.diagonal c * (Matrix.diagonal c)ᵀ = Matrix.diagonal (fun j ↦ (c j) ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  calc
    (H * Matrix.diagonal c) * (H * Matrix.diagonal c)ᵀ =
        H * (Matrix.diagonal c * (Matrix.diagonal c)ᵀ) * Hᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc H,
        ← Matrix.mul_assoc (Matrix.diagonal c), ← Matrix.mul_assoc H]
    _ = H * Matrix.diagonal (fun j ↦ (c j) ^ 2) * Hᵀ := by rw [hdiag]

/-- Uniform diagonal scaling $H \mapsto H\,\mathrm{diag}(\alpha,\dots,\alpha)$ scales $H H^\top$
by $\alpha^2$. -/
theorem mul_uniform_diagonal_mul_transpose {n k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix n k ℝ) (α : ℝ) :
    (H * Matrix.diagonal (fun _ ↦ α)) * (H * Matrix.diagonal (fun _ ↦ α))ᵀ =
      (α ^ 2) • (H * Hᵀ) := by
  rw [mul_diagonal_mul_transpose]
  have hscalar : (Matrix.diagonal (fun _ : k ↦ α ^ 2)) = (α ^ 2) • (1 : Matrix k k ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hscalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Lack of uniform diagonal-scaling freedom in SymNMF: whenever $H H^\top \ne 0$ and
$\alpha^2 \ne 1$, uniform diagonal column scaling strictly alters $H H^\top$. -/
theorem mul_uniform_diagonal_ne_self {n k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n k ℝ} {α : ℝ} (hH : H * Hᵀ ≠ 0) (hα : α ^ 2 ≠ 1) :
    (H * Matrix.diagonal (fun _ ↦ α)) * (H * Matrix.diagonal (fun _ ↦ α))ᵀ ≠ H * Hᵀ := by
  rw [mul_uniform_diagonal_mul_transpose]
  intro h
  have hsub : (α ^ 2 - 1) • (H * Hᵀ) = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hscalar | hmat
  · exact hα (sub_eq_zero.mp hscalar)
  · exact hH hmat

/-- Lack of general diagonal-scaling freedom $H \mapsto H\,\mathrm{diag}(c)$: when $H$ has
orthonormal columns ($H^\top H = I_k$), $(H\,\mathrm{diag}(c))(H\,\mathrm{diag}(c))^\top = H H^\top$
forces $c_j^2 = 1$ for every column $j$. -/
theorem mul_diagonal_ne_self_of_orthonormal_cols {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {H : Matrix n k ℝ} (hH : Hᵀ * H = 1) {c : k → ℝ} (hc : ∃ j, (c j) ^ 2 ≠ 1) :
    (H * Matrix.diagonal c) * (H * Matrix.diagonal c)ᵀ ≠ H * Hᵀ := by
  intro heq
  rw [mul_diagonal_mul_transpose] at heq
  have hconj := congrArg (fun M : Matrix n n ℝ ↦ Hᵀ * M * H) heq
  have hlhs : Hᵀ * (H * Matrix.diagonal (fun j ↦ (c j) ^ 2) * Hᵀ) * H =
      Matrix.diagonal (fun j ↦ (c j) ^ 2) := by
    calc
      Hᵀ * (H * Matrix.diagonal (fun j ↦ (c j) ^ 2) * Hᵀ) * H =
          (Hᵀ * H) * Matrix.diagonal (fun j ↦ (c j) ^ 2) * (Hᵀ * H) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (c j) ^ 2) := by rw [hH, Matrix.one_mul, Matrix.mul_one]
  have hrhs : Hᵀ * (H * Hᵀ) * H = 1 := by
    calc
      Hᵀ * (H * Hᵀ) * H = (Hᵀ * H) * (Hᵀ * H) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hH, Matrix.mul_one]
  change Hᵀ * (H * Matrix.diagonal (fun j ↦ (c j) ^ 2) * Hᵀ) * H = Hᵀ * (H * Hᵀ) * H at hconj
  rw [hlhs, hrhs] at hconj
  rcases hc with ⟨j, hj⟩
  have hj_eq := congrFun (congrFun hconj j) j
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hj_eq
  exact hj hj_eq

/-- Memory-efficient trace-identity reformulation of the SymNMF objective:
$\|S - H H^\top\|_F^2 = \|S\|_F^2 - 2\,\mathrm{tr}(H^\top S H) + \|H^\top H\|_F^2$,
eliminating all $n \times n$ intermediate matrices. -/
theorem symnmfLoss_eq_trace_identity {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    symnmfLoss S H = ‖S‖ ^ 2 - 2 * (Hᵀ * S * H).trace + ‖Hᵀ * H‖ ^ 2 := by
  rw [symnmfLoss_def, frobeniusNormSq_sub]
  have htr1 : (Sᵀ * (H * Hᵀ)).trace = (Hᵀ * S * H).trace := by
    have h1 : (Sᵀ * (H * Hᵀ)).trace = ((Sᵀ * (H * Hᵀ))ᵀ).trace :=
      (Matrix.trace_transpose _).symm
    have h2 : (Sᵀ * (H * Hᵀ))ᵀ = H * (Hᵀ * S) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have htr2 : ‖H * Hᵀ‖ ^ 2 = ‖Hᵀ * H‖ ^ 2 := by
    rw [frobeniusNormSq_eq_trace_transpose_mul (H * Hᵀ),
      frobeniusNormSq_eq_trace_transpose_mul (Hᵀ * H)]
    have h3 : (H * Hᵀ)ᵀ * (H * Hᵀ) = H * (Hᵀ * H * Hᵀ) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have h4 : (Hᵀ * H)ᵀ * (Hᵀ * H) = (Hᵀ * H * Hᵀ) * H := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h3, h4, Matrix.trace_mul_comm]
  rw [htr1, htr2]

/-- Equivalent pure-trace form of the memory-efficient SymNMF loss:
$\|S - H H^\top\|_F^2 = \|S\|_F^2 - 2\,\mathrm{tr}(H^\top S H) + \mathrm{tr}((H^\top H)^2)$. -/
theorem symnmfLoss_eq_trace_form {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    symnmfLoss S H = ‖S‖ ^ 2 - 2 * (Hᵀ * S * H).trace + ((Hᵀ * H) * (Hᵀ * H)).trace := by
  rw [symnmfLoss_eq_trace_identity, frobeniusNormSq_eq_trace_transpose_mul (Hᵀ * H)]
  simp [Matrix.transpose_mul]

/-- The SymNMF gradient $\nabla_H f(H) = 4(H(H^\top H) - S H)$, evaluated via the $k \times k$
intermediate $H^\top H$ without forming $H H^\top$. -/
def symnmfGrad {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : Matrix n k ℝ :=
  (4 : ℝ) • (H * (Hᵀ * H) - S * H)

theorem symnmfGrad_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    symnmfGrad S H = (4 : ℝ) • (H * (Hᵀ * H) - S * H) := by rfl

@[simp, grind =]
theorem symnmfGrad_apply {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (i : n) (j : k) :
    symnmfGrad S H i j = 4 * ((H * (Hᵀ * H)) i j - (S * H) i j) := by rfl

/-- The origin $H = 0$ is a critical point of the SymNMF objective: $\nabla_H f(0) = 0$. -/
@[simp, grind =]
theorem symnmfGrad_zero_right {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) :
    symnmfGrad S (0 : Matrix n k ℝ) = 0 := by simp [symnmfGrad_def]

/-- Associativity identity connecting the memory-efficient right-to-left gradient
$4(H(H^\top H) - S H)$ to the left-to-right product $4((H H^\top) H - S H)$. -/
theorem symnmfGrad_assoc {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    symnmfGrad S H = (4 : ℝ) • ((H * Hᵀ) * H - S * H) := by
  rw [symnmfGrad_def, Matrix.mul_assoc]

/-! ## 3. Total Fréchet Derivative and Coordinate Partial Derivatives -/

/-- The continuous linear functional $\Delta \mapsto \mathrm{tr}(G^\top \Delta)$ representing the
Frobenius inner product against $G \in \mathbb{R}^{n \times k}$ on `Matrix n k ℝ`. -/
noncomputable def frobeniusTraceCLM {n k : Type*} [Fintype n] [Fintype k]
    (G : Matrix n k ℝ) : Matrix n k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ (Gᵀ * Δ).trace
      map_add' := fun Δ₁ Δ₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Δ ↦ by
        simp [Matrix.mul_smul, Matrix.trace_smul] }
    ‖G‖ fun Δ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_trace_transpose_mul_le G Δ

theorem frobeniusTraceCLM_def {n k : Type*} [Fintype n] [Fintype k]
    (G : Matrix n k ℝ) :
    (frobeniusTraceCLM G : Matrix n k ℝ → ℝ) = fun Δ ↦ (Gᵀ * Δ).trace := by rfl

@[simp, grind =]
theorem frobeniusTraceCLM_apply {n k : Type*} [Fintype n] [Fintype k]
    (G Δ : Matrix n k ℝ) : frobeniusTraceCLM G Δ = (Gᵀ * Δ).trace := by rfl

private theorem trace_grad_mul_eq {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (H Δ : Matrix n k ℝ) :
    ((symnmfGrad S H)ᵀ * Δ).trace =
      -2 * ((S - H * Hᵀ)ᵀ * (H * Δᵀ + Δ * Hᵀ)).trace := by
  let A : Matrix n n ℝ := S - H * Hᵀ
  have hA_symm : Aᵀ = A := by
    dsimp [A]; rw [Matrix.transpose_sub, hS.eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAB : (Aᵀ * (H * Δᵀ + Δ * Hᵀ)).trace = 2 * ((A * H)ᵀ * Δ).trace := by
    rw [hA_symm, Matrix.mul_add, Matrix.trace_add]
    have hterm1 : (A * (H * Δᵀ)).trace = ((A * H)ᵀ * Δ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      have htr : (Δᵀ * (A * H)).trace = ((Δᵀ * (A * H))ᵀ).trace :=
        (Matrix.trace_transpose _).symm
      rw [htr, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hterm2 : (A * (Δ * Hᵀ)).trace = ((A * H)ᵀ * Δ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Δ) Hᵀ, ← Matrix.mul_assoc]
      congr 2; rw [Matrix.transpose_mul, hA_symm]
    rw [hterm1, hterm2]; ring
  have hgrad : ((symnmfGrad S H)ᵀ * Δ).trace = -4 * ((A * H)ᵀ * Δ).trace := by
    have hsub : symnmfGrad S H = (-4 : ℝ) • (A * H) := by
      dsimp [symnmfGrad, A]
      rw [Matrix.sub_mul, Matrix.mul_assoc, smul_sub, neg_smul, ← smul_neg, neg_sub, ← smul_sub]
    rw [hsub, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hgrad, hAB]; ring

/-- Total Fréchet derivative of the SymNMF objective $f(H) = \|S - H H^\top\|_F^2$ with respect
to $H$ over the canonical Frobenius normed space `Matrix.Norms.Frobenius`: for symmetric $S$,
$Df(H)(\Delta) = \mathrm{tr}((\nabla_H f(H))^\top \Delta)$. -/
theorem hasFDerivAt_symnmfLoss {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (H : Matrix n k ℝ) :
    HasFDerivAt (fun X : Matrix n k ℝ ↦ symnmfLoss S X)
      (frobeniusTraceCLM (symnmfGrad S H)) H := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  let A : Matrix n n ℝ := S - H * Hᵀ
  let B : Matrix n k ℝ → Matrix n n ℝ := fun Δ ↦ H * Δᵀ + Δ * Hᵀ
  have hexpand : ∀ Δ : Matrix n k ℝ,
      symnmfLoss S (H + Δ) - symnmfLoss S H - frobeniusTraceCLM (symnmfGrad S H) Δ =
        ‖B Δ‖ ^ 2 - 2 * (Aᵀ * (Δ * Δᵀ)).trace +
          2 * ((B Δ)ᵀ * (Δ * Δᵀ)).trace + ‖Δ * Δᵀ‖ ^ 2 := by
    intro Δ
    have hsplit : S - (H + Δ) * (H + Δ)ᵀ = (A - B Δ) - Δ * Δᵀ := by
      dsimp [A, B]
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      abel
    rw [symnmfLoss_def, symnmfLoss_def, frobeniusTraceCLM_apply, hsplit,
      frobeniusNormSq_sub (A - B Δ) (Δ * Δᵀ), frobeniusNormSq_sub A (B Δ),
      Matrix.transpose_sub A (B Δ), Matrix.sub_mul, Matrix.trace_sub,
      trace_grad_mul_eq hS H Δ]
    dsimp only [A, B]
    ring
  have hB_bound : ∀ Δ : Matrix n k ℝ, ‖B Δ‖ ≤ 2 * ‖H‖ * ‖Δ‖ := by
    intro Δ
    dsimp [B]
    calc
      ‖H * Δᵀ + Δ * Hᵀ‖ ≤ ‖H * Δᵀ‖ + ‖Δ * Hᵀ‖ := norm_add_le _ _
      _ ≤ ‖H‖ * ‖Δᵀ‖ + ‖Δ‖ * ‖Hᵀ‖ :=
        add_le_add (Matrix.frobenius_norm_mul H Δᵀ) (Matrix.frobenius_norm_mul Δ Hᵀ)
      _ = 2 * ‖H‖ * ‖Δ‖ := by
        rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring
  have hΔ2 : ∀ Δ : Matrix n k ℝ, ‖Δ * Δᵀ‖ ≤ ‖Δ‖ ^ 2 := by
    intro Δ
    simpa only [Matrix.frobenius_norm_transpose, sq] using Matrix.frobenius_norm_mul Δ Δᵀ
  let C : ℝ := 4 * ‖H‖ ^ 2 + 2 * ‖A‖ + 4 * ‖H‖ + 1
  have hbigO :
      (fun Δ : Matrix n k ℝ ↦
        ‖B Δ‖ ^ 2 - 2 * (Aᵀ * (Δ * Δᵀ)).trace +
          2 * ((B Δ)ᵀ * (Δ * Δᵀ)).trace + ‖Δ * Δᵀ‖ ^ 2) =O[nhds 0]
        fun Δ ↦ ‖Δ‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix n k ℝ) one_pos] with Δ hΔ
    rw [Metric.mem_ball, dist_zero_right] at hΔ
    have hΔ_le1 : ‖Δ‖ ≤ 1 := le_of_lt hΔ
    have h1 : ‖B Δ‖ ^ 2 ≤ 4 * ‖H‖ ^ 2 * ‖Δ‖ ^ 2 := by
      have hb := hB_bound Δ
      nlinarith [norm_nonneg (B Δ), norm_nonneg H, norm_nonneg Δ]
    have h2 : |2 * (Aᵀ * (Δ * Δᵀ)).trace| ≤ 2 * ‖A‖ * ‖Δ‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |(Aᵀ * (Δ * Δᵀ)).trace| ≤ 2 * (‖A‖ * ‖Δ * Δᵀ‖) :=
          mul_le_mul_of_nonneg_left (abs_trace_transpose_mul_le A (Δ * Δᵀ)) (by norm_num)
        _ ≤ 2 * (‖A‖ * ‖Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΔ2 Δ) (norm_nonneg A)) (by norm_num)
        _ = 2 * ‖A‖ * ‖Δ‖ ^ 2 := by ring
    have h3 : |2 * ((B Δ)ᵀ * (Δ * Δᵀ)).trace| ≤ 4 * ‖H‖ * ‖Δ‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have htr := abs_trace_transpose_mul_le (B Δ) (Δ * Δᵀ)
      have hb := hB_bound Δ
      have hd := hΔ2 Δ
      have hprod : ‖B Δ‖ * ‖Δ * Δᵀ‖ ≤ (2 * ‖H‖ * ‖Δ‖) * ‖Δ‖ ^ 2 :=
        mul_le_mul hb hd (norm_nonneg _) (by positivity)
      have hcube : ‖Δ‖ * ‖Δ‖ ^ 2 ≤ 1 * ‖Δ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hΔ_le1 (sq_nonneg ‖Δ‖)
      nlinarith [norm_nonneg H]
    have h4 : ‖Δ * Δᵀ‖ ^ 2 ≤ 1 * ‖Δ‖ ^ 2 := by
      have hd := hΔ2 Δ
      have hd_le1 : ‖Δ * Δᵀ‖ ≤ 1 := by nlinarith [norm_nonneg Δ]
      nlinarith [norm_nonneg (Δ * Δᵀ)]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖Δ‖)]
    rcases abs_le.mp h2 with ⟨h2l, h2u⟩
    rcases abs_le.mp h3 with ⟨h3l, h3u⟩
    refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp [C] <;>
      linarith [sq_nonneg ‖B Δ‖, sq_nonneg ‖Δ * Δᵀ‖, sq_nonneg ‖Δ‖,
        norm_nonneg A, norm_nonneg H]
  have hlittle : (fun Δ : Matrix n k ℝ ↦ ‖Δ‖ ^ 2) =o[nhds 0] fun Δ ↦ Δ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix n k ℝ) hc] with Δ hΔ
    rw [Metric.mem_ball, dist_zero_right] at hΔ
    rw [Real.norm_of_nonneg (sq_nonneg ‖Δ‖), sq]
    exact mul_le_mul_of_nonneg_right (le_of_lt hΔ) (norm_nonneg Δ)
  exact (hbigO.trans_isLittleO hlittle).congr_left fun Δ ↦ (hexpand Δ).symm

/-- Exact directional derivative of the SymNMF objective along any perturbation $\Delta$:
for symmetric $S$,
$\frac{d}{dt}\big|_{t=0} f(H + t\Delta) = \mathrm{tr}((\nabla_H f(H))^\top \Delta)$. -/
theorem hasDerivAt_symnmfLoss_line {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (H Δ : Matrix n k ℝ) :
    HasDerivAt (fun t : ℝ ↦ symnmfLoss S (H + t • Δ)) (((symnmfGrad S H)ᵀ * Δ).trace) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ H + t • Δ) Δ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add H
    rwa [one_smul] at h1
  have hf : HasFDerivAt (fun X : Matrix n k ℝ ↦ symnmfLoss S X)
      (frobeniusTraceCLM (symnmfGrad S H)) (H + (0 : ℝ) • Δ) := by
    have h0 : H + (0 : ℝ) • Δ = H := by rw [zero_smul, add_zero]
    exact h0.symm ▸ hasFDerivAt_symnmfLoss hS H
  have hcomp := hf.comp_hasDerivAt 0 hcurve
  exact hcomp

/-- Partial derivative of the SymNMF objective with respect to a single matrix entry $H_{ij}$:
for symmetric $S$, $\frac{\partial f}{\partial H_{ij}}(H) = [\nabla_H f(H)]_{ij}$. -/
theorem hasDerivAt_symnmfLoss_coord {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (H : Matrix n k ℝ) (i : n) (j : k) :
    HasDerivAt (fun t : ℝ ↦ symnmfLoss S (H + t • Matrix.single i j 1))
      (symnmfGrad S H i j) 0 := by
  have hline := hasDerivAt_symnmfLoss_line hS H (Matrix.single i j 1)
  have htr : ((symnmfGrad S H)ᵀ * Matrix.single i j (1 : ℝ)).trace = symnmfGrad S H i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      simp [Ne.symm hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rwa [htr] at hline

end Papers.arxiv_2607_24518

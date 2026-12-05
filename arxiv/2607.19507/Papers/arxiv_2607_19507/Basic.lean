module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bilinear Systems with Quadratic Outputs: Core Realizations, Identities, and Spectral Decay

Foundational definitions and algebraic/analytic machinery for Sections 1–3 of
`arXiv:2607.19507` (*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis,
Optimality Conditions for Model Reduction, and Algorithmic Solutions* by Heike Faßbender,
Serkan Gugercin, and Till Peters).

## Main declarations

* `Papers.«arxiv-2607.19507».BqoRealization`, `ReachCol`, `BqoRealization.Nmat`,
  `BqoRealization.NTmat`, `BqoRealization.Mmat`, `BqoRealization.Mfrak`, `stackRows`,
  `concatCols`, `BqoRealization.err`, `BqoRealization.similarityTransform`,
  `BqoRealization.petrovGalerkin`: BQO state-space realizations, block matrix forms, error
  systems, similarity transformations, and Petrov–Galerkin projections.
* `mul_one_kronecker`, `mul_one_kronecker_mul`, `Nmat_mul_one_kronecker_mul_transpose`,
  `NTmat_mul_one_kronecker_mul_transpose`, `trace_Mfrak_kronecker_MhatFrak`,
  `trace_Mfrak_kronecker_MhatFrak_of_isSymm`, `trace_transpose_mul_eq_of_biquadSylv`,
  `trace_adjoint_of_existsUnique_sylv`: Section 2–3 Kronecker, quadratic-output trace, and
  Sylvester adjoint trace identities.
* `hasGradientAt_trace_mul_transpose`, `gradient_trace_mul_transpose`,
  `hasGradientAt_trace_mul_mul_transpose`, `gradient_trace_mul_mul_transpose`: Frobenius
  matrix-trace gradient identities (`\label{lem:gradtr}`).
* `l2OpNorm`, `expMat`, `expMat_fromBlocks_diag`, `IsExpDecay`,
  `isHurwitzStable_exists_isExpDecay`, `IsExpDecay.isHurwitzStable`,
  `IsExpDecay.perturbation`, `frobNormSq`, `vecNormSq`: spectral operator norm, matrix
  exponential, Hurwitz-to-exponential-decay bridge, and Frobenius/Euclidean square norms.

## Source correspondence

* Section 1 (`\label{sec:1}`): `BqoRealization`, `BqoRealization.Nmat`,
  `BqoRealization.Mmat`, `BqoRealization.Mfrak`, `BqoRealization.err`,
  `BqoRealization.petrovGalerkin`.
* Section 2 (`\label{sec:2}`): `mul_one_kronecker_mul` (`\label{lem:lem1}`),
  `trace_Mfrak_kronecker_MhatFrak_of_isSymm` (`\label{lem:id_M}`),
  `BqoRealization.NTmat` (`\eqref{eq:mathcalNT}`), `hasGradientAt_trace_mul_transpose` and
  `hasGradientAt_trace_mul_mul_transpose` (`\label{lem:gradtr}`).
* Section 3 (`\label{sec:3}`): `IsExpDecay`, `isHurwitzStable_exists_isExpDecay`,
  `IsExpDecay.isHurwitzStable`, `trace_transpose_mul_eq_of_biquadSylv`,
  `trace_adjoint_of_existsUnique_sylv` (`\label{lem:sylv_tr}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix

/-! ### 1. State-Space Realizations, Column Types, and Transformations -/

/-- State-space realization `(A, B, C, N, M)` of a bilinear system with quadratic outputs (BQO)
on state space `n → ℝ`, input space `m → ℝ`, and output space `p → ℝ`. -/
@[ext]
structure BqoRealization (n m p : Type*) where
  /-- State dynamics matrix `A`. -/
  A : Matrix n n ℝ
  /-- Input matrix `B`. -/
  B : Matrix n m ℝ
  /-- Linear output matrix `C`. -/
  C : Matrix p n ℝ
  /-- Bilinear state-input matrices `N k` for `k : m`. -/
  N : m → Matrix n n ℝ
  /-- Quadratic output matrices `M j` for `j : p`. -/
  M : p → Matrix n n ℝ

/-- Column index type for the `k`-th reachability mapping (`k = 0` gives `m`, `k + 1` gives
`m × ReachCol m k`, matching `(m^{k+1})`). -/
def ReachCol (m : Type*) : ℕ → Type _
  | 0 => m
  | k + 1 => m × ReachCol m k

instance instFintypeReachCol {m : Type*} [Fintype m] (k : ℕ) : Fintype (ReachCol m k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype m)
  | succ k ih => exact @instFintypeProd m (ReachCol m k) _ ih

instance instDecidableEqReachCol {m : Type*} [DecidableEq m] (k : ℕ) :
    DecidableEq (ReachCol m k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq m)
  | succ k ih => exact @instDecidableEqProd m (ReachCol m k) _ ih

instance instNonemptyReachCol {m : Type*} [Nonempty m] (k : ℕ) : Nonempty (ReachCol m k) := by
  induction k with
  | zero => exact inferInstanceAs (Nonempty m)
  | succ k ih => exact @instNonemptyProd m (ReachCol m k) _ ih

section RealizationBlocks

variable {n m p r c : Type*}

/-- Aggregated bilinear block matrix `Nmat = [N_1 ... N_m] : Matrix n (m × n) ℝ`. -/
def BqoRealization.Nmat (S : BqoRealization n m p) : Matrix n (m × n) ℝ :=
  Matrix.of fun i kj ↦ S.N kj.1 i kj.2

theorem BqoRealization.Nmat_def (S : BqoRealization n m p) :
    S.Nmat = Matrix.of fun i kj ↦ S.N kj.1 i kj.2 := rfl

@[simp, grind =]
theorem BqoRealization.Nmat_apply (S : BqoRealization n m p) (i : n) (k : m) (j : n) :
    S.Nmat i (k, j) = S.N k i j := rfl

/-- Aggregated transposed bilinear block matrix `NTmat = [N_1ᵀ ... N_mᵀ] : Matrix n (m × n) ℝ`. -/
def BqoRealization.NTmat (S : BqoRealization n m p) : Matrix n (m × n) ℝ :=
  Matrix.of fun i kj ↦ (S.N kj.1)ᵀ i kj.2

theorem BqoRealization.NTmat_def (S : BqoRealization n m p) :
    S.NTmat = Matrix.of fun i kj ↦ (S.N kj.1)ᵀ i kj.2 := rfl

@[simp, grind =]
theorem BqoRealization.NTmat_apply (S : BqoRealization n m p) (i : n) (k : m) (j : n) :
    S.NTmat i (k, j) = S.N k j i := rfl

/-- Aggregated quadratic-output block matrix `Mmat = [M_1 ... M_p] : Matrix n (p × n) ℝ`. -/
def BqoRealization.Mmat (S : BqoRealization n m p) : Matrix n (p × n) ℝ :=
  Matrix.of fun i jj' ↦ S.M jj'.1 i jj'.2

theorem BqoRealization.Mmat_def (S : BqoRealization n m p) :
    S.Mmat = Matrix.of fun i jj' ↦ S.M jj'.1 i jj'.2 := rfl

@[simp, grind =]
theorem BqoRealization.Mmat_apply (S : BqoRealization n m p) (i : n) (j : p) (c : n) :
    S.Mmat i (j, c) = S.M j i c := rfl

/-- Vectorized quadratic-output matrix `Mfrak = [vec(M_1) ... vec(M_p)]ᵀ : Matrix p (n × n) ℝ`. -/
def BqoRealization.Mfrak (S : BqoRealization n m p) : Matrix p (n × n) ℝ :=
  Matrix.of fun j ij ↦ (S.M j).vec ij

theorem BqoRealization.Mfrak_def (S : BqoRealization n m p) :
    S.Mfrak = Matrix.of fun j ij ↦ (S.M j).vec ij := rfl

@[simp, grind =]
theorem BqoRealization.Mfrak_apply (S : BqoRealization n m p) (j : p) (a b : n) :
    S.Mfrak j (a, b) = S.M j b a := rfl

/-- Stack two matrices vertically into `Matrix (n ⊕ r) c ℝ`. -/
def stackRows {a b c : Type*} (X : Matrix a c ℝ) (Y : Matrix b c ℝ) : Matrix (a ⊕ b) c ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ X i₁ j) (fun i₂ ↦ Y i₂ j) i

theorem stackRows_def {a b c : Type*} (X : Matrix a c ℝ) (Y : Matrix b c ℝ) :
    stackRows X Y = Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ X i₁ j) (fun i₂ ↦ Y i₂ j) i := rfl

@[simp, grind =]
theorem stackRows_apply_inl {a b c : Type*} (X : Matrix a c ℝ) (Y : Matrix b c ℝ)
    (i : a) (j : c) : stackRows X Y (Sum.inl i) j = X i j := rfl

@[simp, grind =]
theorem stackRows_apply_inr {a b c : Type*} (X : Matrix a c ℝ) (Y : Matrix b c ℝ)
    (i : b) (j : c) : stackRows X Y (Sum.inr i) j = Y i j := rfl

/-- Concatenate two matrices horizontally into `Matrix l (a ⊕ b) ℝ`. -/
def concatCols {l a b : Type*} (X : Matrix l a ℝ) (Y : Matrix l b ℝ) : Matrix l (a ⊕ b) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun j₁ ↦ X i j₁) (fun j₂ ↦ Y i j₂) j

theorem concatCols_def {l a b : Type*} (X : Matrix l a ℝ) (Y : Matrix l b ℝ) :
    concatCols X Y = Matrix.of fun i j ↦ Sum.elim (fun j₁ ↦ X i j₁) (fun j₂ ↦ Y i j₂) j := rfl

@[simp, grind =]
theorem concatCols_apply_inl {l a b : Type*} (X : Matrix l a ℝ) (Y : Matrix l b ℝ)
    (i : l) (j : a) : concatCols X Y i (Sum.inl j) = X i j := rfl

@[simp, grind =]
theorem concatCols_apply_inr {l a b : Type*} (X : Matrix l a ℝ) (Y : Matrix l b ℝ)
    (i : l) (j : b) : concatCols X Y i (Sum.inr j) = Y i j := rfl

theorem transpose_stackRows {a b c : Type*} (X : Matrix a c ℝ) (Y : Matrix b c ℝ) :
    (stackRows X Y)ᵀ = concatCols Xᵀ Yᵀ := by
  ext j i; cases i <;> rfl

theorem transpose_concatCols {l a b : Type*} (X : Matrix l a ℝ) (Y : Matrix l b ℝ) :
    (concatCols X Y)ᵀ = stackRows Xᵀ Yᵀ := by
  ext i j; cases i <;> rfl

theorem fromBlocks_diag_mul_stackRows [Fintype n] [Fintype r]
    (D₁ : Matrix n n ℝ) (D₂ : Matrix r r ℝ) (X : Matrix n c ℝ) (Y : Matrix r c ℝ) :
    Matrix.fromBlocks D₁ 0 0 D₂ * stackRows X Y = stackRows (D₁ * X) (D₂ * Y) := by
  ext i j
  cases i with
  | inl i₁ => simp [Matrix.mul_apply, Fintype.sum_sum_type]
  | inr i₂ => simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem stackRows_mul_transpose [Fintype m]
    (X : Matrix n m ℝ) (Y : Matrix r m ℝ) (Z₁ : Matrix n m ℝ) (Z₂ : Matrix r m ℝ) :
    stackRows X Y * (stackRows Z₁ Z₂)ᵀ =
      Matrix.fromBlocks (X * Z₁ᵀ) (X * Z₂ᵀ) (Y * Z₁ᵀ) (Y * Z₂ᵀ) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply]

theorem concatCols_transpose_mul [Fintype p] (X : Matrix p n ℝ) (Y : Matrix p r ℝ)
    (Z₁ : Matrix p n ℝ) (Z₂ : Matrix p r ℝ) :
    (concatCols X Y)ᵀ * concatCols Z₁ Z₂ =
      Matrix.fromBlocks (Xᵀ * Z₁) (Xᵀ * Z₂) (Yᵀ * Z₁) (Yᵀ * Z₂) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply]

theorem concatCols_mul_stackRows [Fintype n] [Fintype r]
    (C₁ : Matrix p n ℝ) (C₂ : Matrix p r ℝ) (X₁ : Matrix n c ℝ) (X₂ : Matrix r c ℝ) :
    concatCols C₁ C₂ * stackRows X₁ X₂ = C₁ * X₁ + C₂ * X₂ := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Error BQO realization `S_e = S - Ŝ` on state space `(n ⊕ r) → ℝ`. -/
def BqoRealization.err (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    BqoRealization (n ⊕ r) m p where
  A := Matrix.fromBlocks S.A 0 0 Shat.A
  B := stackRows S.B Shat.B
  C := concatCols S.C (-Shat.C)
  N := fun k ↦ Matrix.fromBlocks (S.N k) 0 0 (Shat.N k)
  M := fun j ↦ Matrix.fromBlocks (S.M j) 0 0 (-Shat.M j)

theorem BqoRealization.err_def (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    S.err Shat =
      { A := Matrix.fromBlocks S.A 0 0 Shat.A
        B := stackRows S.B Shat.B
        C := concatCols S.C (-Shat.C)
        N := fun k ↦ Matrix.fromBlocks (S.N k) 0 0 (Shat.N k)
        M := fun j ↦ Matrix.fromBlocks (S.M j) 0 0 (-Shat.M j) } := rfl

@[simp, grind =]
theorem BqoRealization.err_A (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    (S.err Shat).A = Matrix.fromBlocks S.A 0 0 Shat.A := rfl

@[simp, grind =]
theorem BqoRealization.err_B (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    (S.err Shat).B = stackRows S.B Shat.B := rfl

@[simp, grind =]
theorem BqoRealization.err_C (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    (S.err Shat).C = concatCols S.C (-Shat.C) := rfl

@[simp, grind =]
theorem BqoRealization.err_N (S : BqoRealization n m p) (Shat : BqoRealization r m p) (k : m) :
    (S.err Shat).N k = Matrix.fromBlocks (S.N k) 0 0 (Shat.N k) := rfl

@[simp, grind =]
theorem BqoRealization.err_M (S : BqoRealization n m p) (Shat : BqoRealization r m p) (j : p) :
    (S.err Shat).M j = Matrix.fromBlocks (S.M j) 0 0 (-Shat.M j) := rfl

theorem BqoRealization.isSymm_err_M {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm) (j : p) :
    ((S.err Shat).M j).IsSymm := by
  rw [Matrix.IsSymm, BqoRealization.err_M, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.transpose_neg, (hM j).eq, (hMhat j).eq]

/-- State-space transformation `(T⁻¹ A T, T⁻¹ B, C T, T⁻¹ N_k T, Tᵀ M_j T)` for `T`. -/
def BqoRealization.similarityTransform [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) : BqoRealization r m p where
  A := T⁻¹ * S.A * T
  B := T⁻¹ * S.B
  C := S.C * T
  N := fun k ↦ T⁻¹ * S.N k * T
  M := fun j ↦ Tᵀ * S.M j * T

theorem BqoRealization.similarityTransform_def [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) :
    S.similarityTransform T =
      { A := T⁻¹ * S.A * T
        B := T⁻¹ * S.B
        C := S.C * T
        N := fun k ↦ T⁻¹ * S.N k * T
        M := fun j ↦ Tᵀ * S.M j * T } := rfl

@[simp, grind =]
theorem BqoRealization.similarityTransform_A [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) :
    (S.similarityTransform T).A = T⁻¹ * S.A * T := rfl

@[simp, grind =]
theorem BqoRealization.similarityTransform_B [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) :
    (S.similarityTransform T).B = T⁻¹ * S.B := rfl

@[simp, grind =]
theorem BqoRealization.similarityTransform_C [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) :
    (S.similarityTransform T).C = S.C * T := rfl

@[simp, grind =]
theorem BqoRealization.similarityTransform_N [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) (k : m) :
    (S.similarityTransform T).N k = T⁻¹ * S.N k * T := rfl

@[simp, grind =]
theorem BqoRealization.similarityTransform_M [Fintype r] [DecidableEq r]
    (S : BqoRealization r m p) (T : Matrix r r ℝ) (j : p) :
    (S.similarityTransform T).M j = Tᵀ * S.M j * T := rfl

/-- Petrov–Galerkin projected reduced BQO realization using projection matrices
`V, W : Matrix n r ℝ`. -/
def BqoRealization.petrovGalerkin [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) : BqoRealization r m p where
  A := (Wᵀ * V)⁻¹ * Wᵀ * S.A * V
  B := (Wᵀ * V)⁻¹ * Wᵀ * S.B
  C := S.C * V
  N := fun k ↦ (Wᵀ * V)⁻¹ * Wᵀ * S.N k * V
  M := fun j ↦ Vᵀ * S.M j * V

theorem BqoRealization.petrovGalerkin_def [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) :
    S.petrovGalerkin V W =
      { A := (Wᵀ * V)⁻¹ * Wᵀ * S.A * V
        B := (Wᵀ * V)⁻¹ * Wᵀ * S.B
        C := S.C * V
        N := fun k ↦ (Wᵀ * V)⁻¹ * Wᵀ * S.N k * V
        M := fun j ↦ Vᵀ * S.M j * V } := rfl

@[simp, grind =]
theorem BqoRealization.petrovGalerkin_A [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) :
    (S.petrovGalerkin V W).A = (Wᵀ * V)⁻¹ * Wᵀ * S.A * V := rfl

@[simp, grind =]
theorem BqoRealization.petrovGalerkin_B [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) :
    (S.petrovGalerkin V W).B = (Wᵀ * V)⁻¹ * Wᵀ * S.B := rfl

@[simp, grind =]
theorem BqoRealization.petrovGalerkin_C [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) :
    (S.petrovGalerkin V W).C = S.C * V := rfl

@[simp, grind =]
theorem BqoRealization.petrovGalerkin_N [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) (k : m) :
    (S.petrovGalerkin V W).N k = (Wᵀ * V)⁻¹ * Wᵀ * S.N k * V := rfl

@[simp, grind =]
theorem BqoRealization.petrovGalerkin_M [Fintype n] [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (V W : Matrix n r ℝ) (j : p) :
    (S.petrovGalerkin V W).M j = Vᵀ * S.M j * V := rfl

theorem BqoRealization.isSymm_petrovGalerkin_M [Fintype n] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} (hM : ∀ j, (S.M j).IsSymm) (V W : Matrix n r ℝ) (j : p) :
    ((S.petrovGalerkin V W).M j).IsSymm := by
  rw [Matrix.IsSymm, BqoRealization.petrovGalerkin_M, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hM j).eq, Matrix.mul_assoc]

end RealizationBlocks

/-! ### 2. Kronecker Block Identities, Quadratic-Output Traces, and Gradients -/

section KroneckerAndTraces

/-- Block Kronecker identity: `[G_1 ... G_q] * (I_q ⊗ B)` equals `[G_1 * B ... G_q * B]`. -/
theorem mul_one_kronecker {q l n p : Type*} [Fintype q] [DecidableEq q] [Fintype n]
    (G : q → Matrix l n ℝ) (B : Matrix n p ℝ) :
    (Matrix.of fun i (kj : q × n) ↦ G kj.1 i kj.2) * ((1 : Matrix q q ℝ) ⊗ₖ B) =
      Matrix.of fun i (kj : q × p) ↦ (G kj.1 * B) i kj.2 := by
  ext i ⟨k, j⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bilinear block Kronecker product identity:
`[G_1 ... G_q] * (I_q ⊗ R) * [H_1ᵀ ... H_qᵀ]ᵀ = ∑ k, G_k * R * H_k`. -/
theorem mul_one_kronecker_mul {q l n p r : Type*} [Fintype q] [DecidableEq q]
    [Fintype n] [Fintype p]
    (G : q → Matrix l n ℝ) (R : Matrix n p ℝ) (H : q → Matrix p r ℝ) :
    (Matrix.of fun i (kj : q × n) ↦ G kj.1 i kj.2) * ((1 : Matrix q q ℝ) ⊗ₖ R) *
        (Matrix.of fun (ki : q × p) j ↦ H ki.1 ki.2 j) =
      ∑ k : q, G k * R * H k := by
  rw [mul_one_kronecker]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Specialization of `mul_one_kronecker_mul` to `Nmat` and `Shat.Nmatᵀ`. -/
theorem Nmat_mul_one_kronecker_mul_transpose {n m p r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) (X : Matrix n r ℝ) :
    S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ X) * Shat.Nmatᵀ =
      ∑ k : m, S.N k * X * (Shat.N k)ᵀ := by
  have h : (Matrix.of fun (ki : m × r) j ↦ (Shat.N ki.1)ᵀ ki.2 j) = Shat.Nmatᵀ := by
    ext ⟨k, i⟩ j; rfl
  rw [BqoRealization.Nmat_def, ← h]
  exact mul_one_kronecker_mul S.N X (fun k ↦ (Shat.N k)ᵀ)

/-- Specialization of `mul_one_kronecker_mul` to `NTmat` and `Shat.NTmatᵀ`. -/
theorem NTmat_mul_one_kronecker_mul_transpose {n m p r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) (Y : Matrix n r ℝ) :
    S.NTmat * ((1 : Matrix m m ℝ) ⊗ₖ Y) * Shat.NTmatᵀ =
      ∑ k : m, (S.N k)ᵀ * Y * Shat.N k := by
  have h : (Matrix.of fun (ki : m × r) j ↦ Shat.N ki.1 ki.2 j) = Shat.NTmatᵀ := by
    ext ⟨k, i⟩ j; rfl
  rw [BqoRealization.NTmat_def, ← h]
  simpa only [Matrix.transpose_transpose] using
    mul_one_kronecker_mul (fun k ↦ (S.N k)ᵀ) Y Shat.N

/-- Unconditional trace identity for `Mfrak * (X ⊗ₖ X) * Shat.Mfrakᵀ`:
`tr(Mfrak (X ⊗ₖ X) Shat.Mfrakᵀ) = ∑ j, tr(Xᵀ (M j)ᵀ X M̂ j)`. -/
theorem trace_Mfrak_kronecker_MhatFrak {n m p r : Type*} [Fintype p] [Fintype n] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) (X : Matrix n r ℝ) :
    (S.Mfrak * (X ⊗ₖ X) * Shat.Mfrakᵀ).trace =
      ∑ j : p, (Xᵀ * (S.M j)ᵀ * X * Shat.M j).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, BqoRealization.Mfrak_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Trace identity for `Mfrak * (X ⊗ₖ X) * Shat.Mfrakᵀ` under symmetry of `S.M j`:
`tr(Mfrak (X ⊗ₖ X) Shat.Mfrakᵀ) = ∑ j, tr(Xᵀ M j X M̂ j)`. -/
theorem trace_Mfrak_kronecker_MhatFrak_of_isSymm {n m p r : Type*}
    [Fintype p] [Fintype n] [Fintype r]
    {S : BqoRealization n m p} (hM : ∀ j, (S.M j).IsSymm)
    (Shat : BqoRealization r m p) (X : Matrix n r ℝ) :
    (S.Mfrak * (X ⊗ₖ X) * Shat.Mfrakᵀ).trace =
      ∑ j : p, (Xᵀ * S.M j * X * Shat.M j).trace := by
  rw [trace_Mfrak_kronecker_MhatFrak]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hM j).eq]

/-- Frobenius adjoint trace identity for two dual multiterm Sylvester equations (without requiring
uniqueness): if `A * X + X * B + ∑ k, G k * X * (H k)ᵀ + E = 0` and
`Aᵀ * Y + Y * Bᵀ + ∑ k, (G k)ᵀ * Y * H k + F = 0`, then `tr(Eᵀ * Y) = tr(Fᵀ * X)`. -/
theorem trace_transpose_mul_eq_of_biquadSylv {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {G : m → Matrix n n ℝ} {H : m → Matrix r r ℝ}
    {E F X Y : Matrix n r ℝ}
    (hX : A * X + X * B + ∑ k : m, G k * X * (H k)ᵀ + E = 0)
    (hY : Aᵀ * Y + Y * Bᵀ + ∑ k : m, (G k)ᵀ * Y * H k + F = 0) :
    (Eᵀ * Y).trace = (Fᵀ * X).trace := by
  have hE : E = -(A * X + X * B + ∑ k : m, G k * X * (H k)ᵀ) := eq_neg_of_add_eq_zero_right hX
  have hF : F = -(Aᵀ * Y + Y * Bᵀ + ∑ k : m, (G k)ᵀ * Y * H k) := eq_neg_of_add_eq_zero_right hY
  rw [hE, hF, Matrix.transpose_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.trace_neg]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sum,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sum,
    Matrix.mul_assoc]
  have h1 : (Xᵀ * (Aᵀ * Y)).trace = (Yᵀ * (A * X)).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h2 : (Bᵀ * (Xᵀ * Y)).trace = (B * (Yᵀ * X)).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yᵀ X B, Matrix.trace_mul_comm _ B]
  have h3 : ∀ k : m, (H k * (Xᵀ * ((G k)ᵀ * Y))).trace = ((H k)ᵀ * (Yᵀ * (G k * X))).trace :=
    fun k ↦ by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hcomm : (Yᵀ * (G k * (X * (H k)ᵀ))).trace =
          ((Yᵀ * (G k * X)) * (H k)ᵀ).trace := by
        simp only [Matrix.mul_assoc]
      rw [hcomm, Matrix.trace_mul_comm]
  rw [h1, h2]
  exact congrArg (_ + _ + ·) (Finset.sum_congr rfl fun k _ ↦ h3 k)

/-- Dual trace identity for uniquely solvable generalized Sylvester equations. -/
theorem trace_adjoint_of_existsUnique_sylv {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (E F : Matrix n r ℝ)
    (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ)
    (hX : ∃! X : Matrix n r ℝ, A * X + X * B + ∑ k : m, G k * X * (H k)ᵀ + E = 0)
    (hY : ∃! Y : Matrix n r ℝ, Aᵀ * Y + Y * Bᵀ + ∑ k : m, (G k)ᵀ * Y * H k + F = 0) :
    (Eᵀ * hY.choose).trace = (Fᵀ * hX.choose).trace :=
  trace_transpose_mul_eq_of_biquadSylv hX.choose_spec.1 hY.choose_spec.1

end KroneckerAndTraces

section TraceGradients

open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_inner_eq_trace_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (U V : Matrix n m ℝ) : ⟪U, V⟫_ℝ = (U * Vᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm,
    ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Frobenius gradient of `X ↦ tr(A * Xᵀ)` is `A`. -/
theorem hasGradientAt_trace_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (A X : Matrix n m ℝ) :
    HasGradientAt (fun Y : Matrix n m ℝ ↦ (A * Yᵀ).trace) A X := by
  have _ : CompleteSpace (Matrix n m ℝ) := inferInstanceAs (CompleteSpace (n → m → ℝ))
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun Y : Matrix n m ℝ ↦ (A * Yᵀ).trace - (A * Xᵀ).trace - ⟪A, Y - X⟫_ℝ) = 0 := by
    ext Y
    rw [frobenius_inner_eq_trace_mul_transpose, Matrix.transpose_sub, Matrix.mul_sub,
      Matrix.trace_sub]
    simp
  rw [hrem]
  exact Asymptotics.isLittleO_zero _ _

/-- Explicit `gradient` formula `∇ (fun Y ↦ (A * Yᵀ).trace) X = A`. -/
@[simp]
theorem gradient_trace_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (A X : Matrix n m ℝ) :
    gradient (fun Y : Matrix n m ℝ ↦ (A * Yᵀ).trace) X = A :=
  (hasGradientAt_trace_mul_transpose A X).gradient

/-- Frobenius gradient of `X ↦ tr(B * X * C * Xᵀ)` is `B * X * C + Bᵀ * X * Cᵀ`. -/
theorem hasGradientAt_trace_mul_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n n ℝ) (C : Matrix m m ℝ) (X : Matrix n m ℝ) :
    HasGradientAt (fun Y : Matrix n m ℝ ↦ (B * Y * C * Yᵀ).trace) (B * X * C + Bᵀ * X * Cᵀ) X := by
  have _ : CompleteSpace (Matrix n m ℝ) := inferInstanceAs (CompleteSpace (n → m → ℝ))
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun Y : Matrix n m ℝ ↦ (B * Y * C * Yᵀ).trace - (B * X * C * Xᵀ).trace -
      ⟪B * X * C + Bᵀ * X * Cᵀ, Y - X⟫_ℝ) =
      fun Y ↦ ⟪B * (Y - X) * C, Y - X⟫_ℝ := by
    ext Y
    set H := Y - X
    have hY : Y = X + H := (add_sub_cancel X Y).symm
    have htr1 : ((Bᵀ * X * Cᵀ) * Hᵀ).trace = (B * H * C * Xᵀ).trace := by
      calc ((Bᵀ * X * Cᵀ) * Hᵀ).trace
          = (((Bᵀ * X * Cᵀ) * Hᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (H * (C * Xᵀ * B)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((C * Xᵀ * B) * H).trace := Matrix.trace_mul_comm _ _
        _ = ((C * Xᵀ) * (B * H)).trace := by simp only [Matrix.mul_assoc]
        _ = ((B * H) * (C * Xᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (B * H * C * Xᵀ).trace := by simp only [Matrix.mul_assoc]
    have hexp : (B * Y * C * Yᵀ).trace = (B * X * C * Xᵀ).trace + (B * X * C * Hᵀ).trace +
        (B * H * C * Xᵀ).trace + (B * H * C * Hᵀ).trace := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.trace_add,
        Matrix.mul_assoc]
      ring
    rw [hexp, inner_add_left, frobenius_inner_eq_trace_mul_transpose (B * X * C) H,
      frobenius_inner_eq_trace_mul_transpose (Bᵀ * X * Cᵀ) H, htr1,
      frobenius_inner_eq_trace_mul_transpose (B * H * C) H]
    simp only [Matrix.mul_assoc]
    ring
  have hbigO : (fun Y : Matrix n m ℝ ↦ ⟪B * (Y - X) * C, Y - X⟫_ℝ) =O[𝓝 X]
      (fun Y ↦ ‖Y - X‖ * ‖Y - X‖) := by
    refine Asymptotics.IsBigO.of_bound (‖B‖ * ‖C‖) (Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs]
    calc |⟪B * (Y - X) * C, Y - X⟫_ℝ|
        ≤ ‖B * (Y - X) * C‖ * ‖Y - X‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B * (Y - X)‖ * ‖C‖) * ‖Y - X‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖B‖ * ‖Y - X‖) * ‖C‖) * ‖Y - X‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖B‖ * ‖C‖ * (‖Y - X‖ * ‖Y - X‖) := by ring
  have h1 : (fun Y : Matrix n m ℝ ↦ ‖Y - X‖) =o[𝓝 X] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)
  rw [hrem]
  exact hbigO.trans_isLittleO (by
    simpa only [one_mul, Asymptotics.isLittleO_norm_right] using
      h1.mul_isBigO (Asymptotics.isBigO_refl (fun Y ↦ ‖Y - X‖) (𝓝 X)))

/-- Explicit `gradient` formula
`∇ (fun Y ↦ (B * Y * C * Yᵀ).trace) X = B * X * C + Bᵀ * X * Cᵀ`. -/
@[simp]
theorem gradient_trace_mul_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n n ℝ) (C : Matrix m m ℝ) (X : Matrix n m ℝ) :
    gradient (fun Y : Matrix n m ℝ ↦ (B * Y * C * Yᵀ).trace) X = B * X * C + Bᵀ * X * Cᵀ :=
  (hasGradientAt_trace_mul_mul_transpose B C X).gradient

end TraceGradients

/-! ### 3. Operator Norms, Matrix Exponential, Frobenius Norm, and Exponential Decay -/

section L2OpAndExp

open scoped Matrix.Norms.L2Operator

/-- Spectral (`ℓ²` operator) norm on real matrices, exposed cleanly without global norm-instance
ambiguity. -/
def l2OpNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) : ℝ :=
  ‖A‖

theorem l2OpNorm_def {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) :
    l2OpNorm A = ‖A‖ := rfl

@[simp, grind =]
theorem l2OpNorm_zero {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] :
    l2OpNorm (0 : Matrix a b ℝ) = 0 := norm_zero

theorem l2OpNorm_nonneg {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) :
    0 ≤ l2OpNorm A := norm_nonneg A

theorem l2OpNorm_eq_zero_iff {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {A : Matrix a b ℝ} : l2OpNorm A = 0 ↔ A = 0 := norm_eq_zero

theorem l2OpNorm_neg {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) :
    l2OpNorm (-A) = l2OpNorm A := norm_neg A

theorem l2OpNorm_smul {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (c : ℝ) (A : Matrix a b ℝ) : l2OpNorm (c • A) = |c| * l2OpNorm A := by
  simpa [l2OpNorm, Real.norm_eq_abs] using norm_smul c A

theorem l2OpNorm_add_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A B : Matrix a b ℝ) : l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := norm_add_le A B

theorem l2OpNorm_sub_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A B : Matrix a b ℝ) : l2OpNorm (A - B) ≤ l2OpNorm A + l2OpNorm B := norm_sub_le A B

theorem l2OpNorm_mul_le {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := Matrix.l2_opNorm_mul A B

@[simp]
theorem l2OpNorm_transpose {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a b ℝ) : l2OpNorm Aᵀ = l2OpNorm A := by
  simpa [l2OpNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

theorem l2OpNorm_one_le {a : Type*} [Fintype a] [DecidableEq a] :
    l2OpNorm (1 : Matrix a a ℝ) ≤ 1 := Matrix.l2_opNorm_one_le

theorem norm_apply_le_l2OpNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (i : a) (j : b) : |A i j| ≤ l2OpNorm A := by
  simpa [l2OpNorm, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j

@[simp]
theorem l2OpNorm_one {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a] :
    l2OpNorm (1 : Matrix a a ℝ) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty a›
  refine le_antisymm l2OpNorm_one_le ?_
  simpa using norm_apply_le_l2OpNorm (1 : Matrix a a ℝ) i₀ i₀

/-- Spectral norm of `I_q ⊗ X` is bounded above by `‖X‖_2`. -/
theorem l2OpNorm_one_kronecker_le {q a b : Type*} [Fintype q] [DecidableEq q]
    [Fintype a] [Fintype b] [DecidableEq b] (X : Matrix a b ℝ) :
    l2OpNorm ((1 : Matrix q q ℝ) ⊗ₖ X) ≤ l2OpNorm X := by
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (l2OpNorm_nonneg X) fun v ↦ ?_
  have hpt : ∀ (k : q) (i : a),
      (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        ((1 : Matrix q q ℝ) ⊗ₖ X)) v) (k, i) =
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X
        (WithLp.toLp 2 fun j ↦ v (k, j))) i := fun k i ↦ by
    change (((1 : Matrix q q ℝ) ⊗ₖ X) *ᵥ v.ofLp) (k, i) =
      (X *ᵥ (WithLp.toLp 2 fun j ↦ v (k, j)).ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hsq : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      ((1 : Matrix q q ℝ) ⊗ₖ X) v‖ ^ 2 ≤ (l2OpNorm X * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [mul_pow, EuclideanSpace.norm_sq_eq]
    have hlhs : (∑ ik : q × a, ‖(((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        ((1 : Matrix q q ℝ) ⊗ₖ X)) v) ik‖ ^ 2) =
        ∑ k : q, ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X
          (WithLp.toLp 2 fun j ↦ v (k, j))‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpt k i]
    rw [hlhs, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hX := X.l2_opNorm_mulVec (WithLp.toLp 2 fun j ↦ v (k, j))
    have hsqk := pow_le_pow_left₀ (norm_nonneg _) hX 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun j ↦ v (k, j))] at hsqk
    simpa [l2OpNorm_def] using hsqk
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    ((1 : Matrix q q ℝ) ⊗ₖ X) v), mul_nonneg (l2OpNorm_nonneg X) (norm_nonneg v)]

/-- For nonempty `q`, `‖I_q ⊗ X‖_2 = ‖X‖_2`. -/
theorem l2OpNorm_one_kronecker_eq {q a b : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype a] [Fintype b] [DecidableEq b] (X : Matrix a b ℝ) :
    l2OpNorm ((1 : Matrix q q ℝ) ⊗ₖ X) = l2OpNorm X := by
  refine le_antisymm (l2OpNorm_one_kronecker_le X) ?_
  obtain ⟨k₀⟩ := ‹Nonempty q›
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (l2OpNorm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℝ (q × b) := WithLp.toLp 2 fun kj ↦ if kj.1 = k₀ then v kj.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, w]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hpt : ∀ i : a,
      (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X) v) i =
      (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        ((1 : Matrix q q ℝ) ⊗ₖ X)) w) (k₀, i) := fun i ↦ by
    change (X *ᵥ v.ofLp) i = (((1 : Matrix q q ℝ) ⊗ₖ X) *ᵥ w.ofLp) (k₀, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single k₀]
    · simp [w]
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  have hleft : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X v‖ ≤
      ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        ((1 : Matrix q q ℝ) ⊗ₖ X) w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    let F : q → ℝ := fun k ↦ ∑ i : a,
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        ((1 : Matrix q q ℝ) ⊗ₖ X) w) (k, i)‖ ^ 2
    have hk0 : (∑ i : a,
        ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X v) i‖ ^ 2) =
        F k₀ := Finset.sum_congr rfl fun i _ ↦ by rw [hpt i]
    rw [hk0]
    exact Finset.single_le_sum (f := F)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  have heq_w : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      ((1 : Matrix q q ℝ) ⊗ₖ X)) w =
      WithLp.toLp 2 (((1 : Matrix q q ℝ) ⊗ₖ X) *ᵥ w.ofLp) := by
    ext ik; rfl
  calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X v‖
      ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          ((1 : Matrix q q ℝ) ⊗ₖ X) w‖ := hleft
    _ = ‖WithLp.toLp 2 (((1 : Matrix q q ℝ) ⊗ₖ X) *ᵥ w.ofLp)‖ := by rw [heq_w]
    _ ≤ l2OpNorm ((1 : Matrix q q ℝ) ⊗ₖ X) * ‖w‖ := by
          simpa [l2OpNorm_def, Matrix.l2_opNorm_def] using
            ((1 : Matrix q q ℝ) ⊗ₖ X).l2_opNorm_mulVec w
    _ = l2OpNorm ((1 : Matrix q q ℝ) ⊗ₖ X) * ‖v‖ := by rw [hw_norm]

/-- Loose Frobenius-style bound from Remark after `thm:SylvEq`:
`‖[G_1 ... G_q]‖_2 ^ 2 ≤ ∑ k, ‖G_k‖_2 ^ 2`. -/
theorem l2OpNorm_rowBlocks_sq_le_sum {q a b : Type*} [Fintype q] [DecidableEq q]
    [Fintype a] [Fintype b] [DecidableEq b] (G : q → Matrix a b ℝ) :
    l2OpNorm (Matrix.of fun i (kj : q × b) ↦ G kj.1 i kj.2) ^ 2 ≤
      ∑ k : q, l2OpNorm (G k) ^ 2 := by
  let M : Matrix a (q × b) ℝ := Matrix.of fun i kj ↦ G kj.1 i kj.2
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  have hbd : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ ≤
      Real.sqrt (∑ k : q, l2OpNorm (G k) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hmul : (M *ᵥ v.ofLp) = ∑ k : q, G k *ᵥ (fun j ↦ v (k, j)) := by
      ext i
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    let v_euc : q → EuclideanSpace ℝ b := fun k ↦ WithLp.toLp 2 fun j ↦ v (k, j)
    let out_vec : EuclideanSpace ℝ a :=
      (EuclideanSpace.equiv a ℝ).symm (M *ᵥ v.ofLp)
    have hout_eq : out_vec = ∑ k : q, (EuclideanSpace.equiv a ℝ).symm (G k *ᵥ (v_euc k).ofLp) := by
      ext i; simp [out_vec, hmul, Finset.sum_apply, v_euc]
    have htri : ‖out_vec‖ ≤ ∑ k : q, l2OpNorm (G k) * ‖v_euc k‖ := by
      rw [hout_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      simpa [l2OpNorm_def] using (G k).l2_opNorm_mulVec (v_euc k)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset q)
      (fun k ↦ l2OpNorm (G k)) (fun k ↦ ‖v_euc k‖)
    have hnorm_v : ∑ k : q, ‖v_euc k‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
    calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M v‖
        = ‖out_vec‖ := rfl
      _ ≤ ∑ k : q, l2OpNorm (G k) * ‖v_euc k‖ := htri
      _ ≤ Real.sqrt (∑ k : q, l2OpNorm (G k) ^ 2) * Real.sqrt (∑ k : q, ‖v_euc k‖ ^ 2) := hcs
      _ = Real.sqrt (∑ k : q, l2OpNorm (G k) ^ 2) * ‖v‖ := by
          rw [hnorm_v, Real.sqrt_sq (norm_nonneg v)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

theorem l2OpNorm_Nmat_sq_le_sum {n m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (S : BqoRealization n m p) :
    l2OpNorm S.Nmat ^ 2 ≤ ∑ k : m, l2OpNorm (S.N k) ^ 2 :=
  l2OpNorm_rowBlocks_sq_le_sum S.N

theorem l2OpNorm_NTmat_sq_le_sum {n m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (S : BqoRealization n m p) :
    l2OpNorm S.NTmat ^ 2 ≤ ∑ k : m, l2OpNorm (S.N k) ^ 2 := by
  have h := l2OpNorm_rowBlocks_sq_le_sum (fun k ↦ (S.N k)ᵀ)
  simpa [BqoRealization.NTmat_def] using h

/-- Matrix exponential under `Matrix.Norms.L2Operator`, exposed independently of norm scopes. -/
def expMat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Matrix n n ℝ :=
  NormedSpace.exp A

theorem expMat_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    expMat A = NormedSpace.exp A := rfl

@[simp, grind =]
theorem expMat_zero {n : Type*} [Fintype n] [DecidableEq n] :
    expMat (0 : Matrix n n ℝ) = 1 := by
  rw [expMat_def, NormedSpace.exp_zero]

theorem expMat_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : Commute A B) : expMat (A + B) = expMat A * expMat B :=
  Matrix.exp_add_of_commute A B h

theorem expMat_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (expMat A)ᵀ = expMat Aᵀ := by
  rw [expMat_def, expMat_def, Matrix.exp_transpose]

theorem continuous_expMat_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ expMat (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem hasDerivAt_expMat_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expMat (s • A)) (expMat (t • A) * A) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

theorem hasDerivAt_expMat_smul' {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expMat (s • A)) (A * expMat (t • A)) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

private lemma hasDerivAt_mul_const_mul {n r : Type*}
    [Fintype n] [Fintype r]
    {f : ℝ → Matrix n n ℝ} {f' : Matrix n n ℝ}
    {g : ℝ → Matrix r r ℝ} {g' : Matrix r r ℝ}
    (Q : Matrix n r ℝ) (t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ f s * Q * g s) (f' * Q * g t + f t * Q * g') t := by
  classical
  have hb : IsBoundedBilinearMap ℝ (fun p : Matrix n n ℝ × Matrix r r ℝ ↦ p.1 * Q * p.2) :=
    { add_left := fun x₁ x₂ y ↦ by rw [Matrix.add_mul, Matrix.add_mul]
      smul_left := fun c x y ↦ by rw [Matrix.smul_mul, Matrix.smul_mul]
      add_right := fun x y₁ y₂ ↦ by rw [Matrix.mul_add]
      smul_right := fun c x y ↦ by rw [Matrix.mul_smul]
      bound := ⟨‖Q‖ + 1, by positivity, fun x y ↦ by
        calc ‖x * Q * y‖ ≤ ‖x * Q‖ * ‖y‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖x‖ * ‖Q‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (‖Q‖ + 1) * ‖x‖ * ‖y‖ := by
              have h0 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
              nlinarith [norm_nonneg Q]⟩ }
  have hcomp := ((hb.hasFDerivAt (f t, g t)).comp t (hf.prodMk hg)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [add_comm]

theorem hasDerivAt_expMat_smul_mul_expMat_smul_transpose {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (Q : Matrix n r ℝ) (B : Matrix r r ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expMat (s • A) * Q * expMat (s • Bᵀ))
      (A * (expMat (t • A) * Q * expMat (t • Bᵀ)) +
        (expMat (t • A) * Q * expMat (t • Bᵀ)) * Bᵀ) t := by
  have h := hasDerivAt_mul_const_mul Q t (hasDerivAt_expMat_smul' A t) (hasDerivAt_expMat_smul Bᵀ t)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_assoc]

theorem hasDerivAt_expMat_smul_mul_expMat_smul_transpose' {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (Q : Matrix n r ℝ) (B : Matrix r r ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expMat (s • A) * Q * expMat (s • Bᵀ))
      (expMat (t • A) * (A * Q + Q * Bᵀ) * expMat (t • Bᵀ)) t := by
  have h := hasDerivAt_mul_const_mul Q t (hasDerivAt_expMat_smul A t) (hasDerivAt_expMat_smul' Bᵀ t)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Block-diagonal matrix exponential identity:
`exp (diag(A, B)) = diag(exp A, exp B)`. -/
theorem expMat_fromBlocks_diag {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix r r ℝ) :
    expMat (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (expMat A) 0 0 (expMat B) := by
  let f : ℝ → Matrix (n ⊕ r) (n ⊕ r) ℝ :=
    fun t ↦ Matrix.fromBlocks (expMat (t • A)) 0 0 (expMat (t • B))
  let D : Matrix (n ⊕ r) (n ⊕ r) ℝ := Matrix.fromBlocks A 0 0 B
  let injL : Matrix n n ℝ →L[ℝ] Matrix (n ⊕ r) (n ⊕ r) ℝ :=
    { toFun := fun X ↦ Matrix.fromBlocks X 0 0 0
      map_add' := fun X Y ↦ by ext i j; cases i <;> cases j <;> simp
      map_smul' := fun c X ↦ by ext i j; cases i <;> cases j <;> simp
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        cases i <;> cases j <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_id)
        all_goals exact continuous_const }
  let injR : Matrix r r ℝ →L[ℝ] Matrix (n ⊕ r) (n ⊕ r) ℝ :=
    { toFun := fun Y ↦ Matrix.fromBlocks 0 0 0 Y
      map_add' := fun X Y ↦ by ext i j; cases i <;> cases j <;> simp
      map_smul' := fun c X ↦ by ext i j; cases i <;> cases j <;> simp
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        cases i <;> cases j <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_id) }
  have hinjL : ∀ X, injL X = Matrix.fromBlocks X 0 0 0 := fun _ ↦ rfl
  have hinjR : ∀ Y, injR Y = Matrix.fromBlocks 0 0 0 Y := fun _ ↦ rfl
  have hfeq : ∀ t : ℝ, f t = injL (expMat (t • A)) + injR (expMat (t • B)) := fun t ↦ by
    ext i j
    cases i <;> cases j <;> simp [f, hinjL, hinjR]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (D * f t) t := fun t ↦ by
    have h1 := injL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expMat_smul' A t)
    have h2 := injR.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expMat_smul' B t)
    have hadd : HasDerivAt f (injL (A * expMat (t • A)) + injR (B * expMat (t • B))) t :=
      (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hfeq s)
    refine hadd.congr_deriv ?_
    ext i j
    cases i <;> cases j <;> simp [D, f, hinjL, hinjR, Matrix.fromBlocks_multiply]
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ expMat (-s • D) * f s) 0 t := fun t ↦ by
    have hleft : HasDerivAt (fun s : ℝ ↦ expMat (-s • D)) (-expMat (-t • D) * D) t := by
      have h := (hasDerivAt_expMat_smul D (-t)).scomp t (hasDerivAt_neg t)
      refine h.congr_deriv ?_; simp [neg_mul]
    have hprod := hleft.mul (hf_deriv t)
    refine hprod.congr_deriv ?_
    simp only [Matrix.mul_assoc, neg_mul, neg_add_cancel]
  have hconst : ∀ t : ℝ, expMat (-t • D) * f t = expMat (-(0 : ℝ) • D) * f 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) t 0
  have hf0 : f 0 = 1 := by simp [f]
  have h1 : expMat (-D) * f 1 = 1 := by
    have hc := hconst 1
    simpa [neg_zero, zero_smul, expMat_zero, hf0, Matrix.one_mul, neg_one_smul, one_smul] using hc
  have hinv : expMat D * expMat (-D) = 1 := by
    rw [← expMat_add_of_commute (Commute.neg_right (Commute.refl D)), add_neg_cancel, expMat_zero]
  calc expMat (Matrix.fromBlocks A 0 0 B)
      = expMat D := rfl
    _ = expMat D * 1 := (Matrix.mul_one _).symm
    _ = expMat D * (expMat (-D) * f 1) := by rw [h1]
    _ = (expMat D * expMat (-D)) * f 1 := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * f 1 := by rw [hinv]
    _ = f 1 := Matrix.one_mul _
    _ = Matrix.fromBlocks (expMat A) 0 0 (expMat B) := by simp [f]

/-- Spectral exponential decay predicate on `Matrix n n ℝ`:
`0 < α`, `0 < β`, and `‖exp (t • A)‖_2 ≤ β * exp (-α * t)` for all `t ≥ 0`. -/
def IsExpDecay {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → l2OpNorm (expMat (t • A)) ≤ β * Real.exp (-α * t)

theorem isExpDecay_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α β : ℝ) :
    IsExpDecay A α β =
      (0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → l2OpNorm (expMat (t • A)) ≤ β * Real.exp (-α * t)) :=
  rfl

@[simp, grind =]
theorem isExpDecay_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} :
    IsExpDecay A α β ↔
      0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → l2OpNorm (expMat (t • A)) ≤ β * Real.exp (-α * t) :=
  Iff.rfl

theorem IsExpDecay.alpha_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) : 0 < α := h.1

theorem IsExpDecay.beta_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) : 0 < β := h.2.1

theorem IsExpDecay.bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) {t : ℝ} (ht : 0 ≤ t) :
    l2OpNorm (expMat (t • A)) ≤ β * Real.exp (-α * t) := h.2.2 t ht

theorem IsExpDecay.transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) : IsExpDecay Aᵀ α β := by
  refine ⟨h.1, h.2.1, fun t ht ↦ ?_⟩
  rw [← Matrix.transpose_smul, ← expMat_transpose, l2OpNorm_transpose]
  exact h.bound ht

theorem IsExpDecay.tendsto_expMat_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) :
    Tendsto (fun t : ℝ ↦ expMat (t • A)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ β * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_apply_le_l2OpNorm (expMat (t • A)) i j).trans (h.bound ht)
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 h.alpha_pos)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul β

/-- Equivalence bridge: Hurwitz stability of `A` implies existence of exponential decay constants
`(α, β)`. -/
theorem isHurwitzStable_exists_isExpDecay {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ α β : ℝ, IsExpDecay A α β := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := Matrix.IsHurwitzStable.exists_l2_opNorm_exp_smul_le hA
  exact ⟨α, K, hα, hK, fun t ht ↦ hdecay t ht⟩

private lemma hasDerivAt_mulVec {n : Type*} [Fintype n]
    {f : ℝ → Matrix n n ℝ} {f' : Matrix n n ℝ}
    {v : ℝ → n → ℝ} {v' : n → ℝ} (t : ℝ)
    (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ f s *ᵥ v s) (f' *ᵥ v t + f t *ᵥ v') t := by
  classical
  have hb : IsBoundedBilinearMap ℝ (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2) :=
    { add_left := Matrix.add_mulVec
      smul_left := Matrix.smul_mulVec
      add_right := Matrix.mulVec_add
      smul_right := fun c x y ↦ Matrix.mulVec_smul x c y
      bound := ⟨(Fintype.card n : ℝ) + 1, by positivity, fun A x ↦ by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        calc ‖(A *ᵥ x) i‖ = |∑ j : n, A i j * x j| := Real.norm_eq_abs _
          _ ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : n, |A i j| * |x j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ _j : n, ‖A‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j)
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
                (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card n : ℝ) * ‖A‖ * ‖x‖ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ ((Fintype.card n : ℝ) + 1) * ‖A‖ * ‖x‖ := by
              have h0 : 0 ≤ ‖A‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
              nlinarith⟩ }
  have hcomp := ((hb.hasFDerivAt (f t, v t)).comp t (hf.prodMk hv)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [add_comm]

/-- Exponential decay `IsExpDecay A α β` implies `A.IsHurwitzStable` (and `z.re ≤ -α < 0` for
every complex eigenvalue). -/
theorem IsExpDecay.isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β) : A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let vr : n → ℝ := fun i ↦ (v i).re
  let vi : n → ℝ := fun i ↦ (v i).im
  have hv_norm : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    ext i
    exact Complex.ext (congrFun h0.1 i) (congrFun h0.2 i)
  let e : ℝ → n → ℂ := fun t ↦ (Complex.exp (z * t)) • v
  have he_deriv : ∀ t : ℝ, HasDerivAt e ((A.map (algebraMap ℝ ℂ)) *ᵥ e t) t := fun t ↦ by
    have hzt : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t := by
      have hmul := (hasDerivAt_id t).ofReal_comp.const_mul z
      simpa using hmul.cexp.congr_deriv (by simp [mul_comm])
    have he' : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * s) • v)
        ((Complex.exp (z * t) * z) • v) t := hzt.smul_const v
    refine he'.congr_deriv ?_
    simp only [e, Matrix.mulVec_smul, hmv, smul_smul, mul_comm z _]
  let L_re : (n → ℂ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)
  let L_im : (n → ℂ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.imCLM.comp (ContinuousLinearMap.proj i)
  have he_ode : ∀ t : ℝ,
      HasDerivAt (fun s ↦ fun i ↦ (e s i).re) (A *ᵥ (fun i ↦ (e t i).re)) t ∧
      HasDerivAt (fun s ↦ fun i ↦ (e s i).im) (A *ᵥ (fun i ↦ (e t i).im)) t := fun t ↦ by
    constructor
    · refine (L_re.hasFDerivAt.comp_hasDerivAt t (he_deriv t)).congr_deriv ?_
      ext i; simp [L_re, Matrix.mulVec, dotProduct, Complex.mul_re]
    · refine (L_im.hasFDerivAt.comp_hasDerivAt t (he_deriv t)).congr_deriv ?_
      ext i; simp [L_im, Matrix.mulVec, dotProduct, Complex.mul_im]
  have hsol_re : ∀ t : ℝ, (fun i ↦ (e t i).re) = expMat (t • A) *ᵥ vr := fun t ↦ by
    let g : ℝ → n → ℝ := fun s ↦ expMat ((-s) • A) *ᵥ (fun i ↦ (e s i).re)
    have hg0 : g 0 = vr := by simp [g, e, vr]
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ expMat ((-r) • A)) (-expMat ((-s) • A) * A) s := by
        have hd := (hasDerivAt_expMat_smul A (-s)).scomp s (hasDerivAt_neg s)
        exact hd.congr_deriv (by simp [neg_mul])
      have hpi : HasDerivAt (fun r ↦ expMat ((-r) • A) *ᵥ (fun i ↦ (e r i).re))
          ((-expMat ((-s) • A) * A) *ᵥ (fun i ↦ (e s i).re) +
            expMat ((-s) • A) *ᵥ (A *ᵥ (fun i ↦ (e s i).re))) s :=
        hasDerivAt_mulVec s h1 (he_ode s).1
      refine hpi.congr_deriv ?_
      rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
    have hgt : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
    have hinv : expMat (t • A) * expMat ((-t) • A) = 1 := by
      rw [← expMat_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, expMat_zero]
    calc (fun i ↦ (e t i).re) = 1 *ᵥ (fun i ↦ (e t i).re) := (Matrix.one_mulVec _).symm
      _ = expMat (t • A) *ᵥ g t := by rw [← hinv, ← Matrix.mulVec_mulVec]
      _ = expMat (t • A) *ᵥ vr := by rw [hgt, hg0]
  have hsol_im : ∀ t : ℝ, (fun i ↦ (e t i).im) = expMat (t • A) *ᵥ vi := fun t ↦ by
    let g : ℝ → n → ℝ := fun s ↦ expMat ((-s) • A) *ᵥ (fun i ↦ (e s i).im)
    have hg0 : g 0 = vi := by simp [g, e, vi]
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ expMat ((-r) • A)) (-expMat ((-s) • A) * A) s := by
        have hd := (hasDerivAt_expMat_smul A (-s)).scomp s (hasDerivAt_neg s)
        exact hd.congr_deriv (by simp [neg_mul])
      have hpi : HasDerivAt (fun r ↦ expMat ((-r) • A) *ᵥ (fun i ↦ (e r i).im))
          ((-expMat ((-s) • A) * A) *ᵥ (fun i ↦ (e s i).im) +
            expMat ((-s) • A) *ᵥ (A *ᵥ (fun i ↦ (e s i).im))) s :=
        hasDerivAt_mulVec s h1 (he_ode s).2
      refine hpi.congr_deriv ?_
      rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
    have hgt : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
    have hinv : expMat (t • A) * expMat ((-t) • A) = 1 := by
      rw [← expMat_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, expMat_zero]
    calc (fun i ↦ (e t i).im) = 1 *ᵥ (fun i ↦ (e t i).im) := (Matrix.one_mulVec _).symm
      _ = expMat (t • A) *ᵥ g t := by rw [← hinv, ← Matrix.mulVec_mulVec]
      _ = expMat (t • A) *ᵥ vi := by rw [hgt, hg0]
  have hre_bound : ∀ (w : n → ℝ) (t : ℝ), 0 ≤ t →
      ‖(WithLp.toLp 2 (expMat (t • A) *ᵥ w) : EuclideanSpace ℝ n)‖ ≤
        (β * Real.exp (-α * t)) * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ := fun w t ht ↦ by
    have hm := (expMat (t • A)).l2_opNorm_mulVec (WithLp.toLp 2 w)
    exact hm.trans (mul_le_mul_of_nonneg_right (h.bound ht) (norm_nonneg _))
  have hexp_le : ∀ t ≥ 0, Real.exp (z.re * t) ≤
      (2 * β * (Real.sqrt (Fintype.card n : ℝ) + 1) * ‖v‖) / ‖v‖ * Real.exp (-α * t) := by
    intro t ht
    have hα := h.alpha_pos
    have hβ := h.beta_pos
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm_e : ‖e t‖ = Real.exp (z.re * t) * ‖v‖ := by
      simp [e, norm_smul, Complex.norm_exp, mul_comm]
    have hre_le : ‖(WithLp.toLp 2 (expMat (t • A) *ᵥ vr) : EuclideanSpace ℝ n)‖ ≤
        β * Real.exp (-α * t) * ‖(WithLp.toLp 2 vr : EuclideanSpace ℝ n)‖ := hre_bound vr t ht
    have him_le : ‖(WithLp.toLp 2 (expMat (t • A) *ᵥ vi) : EuclideanSpace ℝ n)‖ ≤
        β * Real.exp (-α * t) * ‖(WithLp.toLp 2 vi : EuclideanSpace ℝ n)‖ := hre_bound vi t ht
    have hvr_le : ‖(WithLp.toLp 2 vr : EuclideanSpace ℝ n)‖ ≤
        Real.sqrt (Fintype.card n : ℝ) * ‖v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : n, ‖vr i‖ ^ 2
          ≤ ∑ _i : n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖vr i‖ ≤ ‖v‖ := by
              rw [Real.norm_eq_abs]
              exact (Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm v i)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hvi_le : ‖(WithLp.toLp 2 vi : EuclideanSpace ℝ n)‖ ≤
        Real.sqrt (Fintype.card n : ℝ) * ‖v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : n, ‖vi i‖ ^ 2
          ≤ ∑ _i : n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖vi i‖ ≤ ‖v‖ := by
              rw [Real.norm_eq_abs]
              exact (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm v i)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have he_le :
        ‖e t‖ ≤ 2 * β * (Real.sqrt (Fintype.card n : ℝ) + 1) * ‖v‖ * Real.exp (-α * t) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have htri : ‖e t i‖ ≤ |(e t i).re| + |(e t i).im| := by
        simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (e t i)
      have hre_i : |(e t i).re| ≤
          ‖(WithLp.toLp 2 (expMat (t • A) *ᵥ vr) : EuclideanSpace ℝ n)‖ := by
        rw [← hsol_re t, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦ (e t j).re) i
      have him_i : |(e t i).im| ≤
          ‖(WithLp.toLp 2 (expMat (t • A) *ᵥ vi) : EuclideanSpace ℝ n)‖ := by
        rw [← hsol_im t, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦ (e t j).im) i
      have hsum : |(e t i).re| + |(e t i).im| ≤
          2 * β * (Real.sqrt (Fintype.card n : ℝ)) * ‖v‖ * Real.exp (-α * t) := by
        have h1 := hre_i.trans (hre_le.trans (mul_le_mul_of_nonneg_left hvr_le (by positivity)))
        have h2 := him_i.trans (him_le.trans (mul_le_mul_of_nonneg_left hvi_le (by positivity)))
        linarith
      refine htri.trans (hsum.trans ?_)
      have hnn : 0 ≤ β * ‖v‖ * Real.exp (-α * t) := by positivity
      linarith
    rw [hnorm_e] at he_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hv_pos]
    exact he_le
  by_contra hnonneg
  push Not at hnonneg
  have hα := h.alpha_pos
  have hexp_ge : ∀ t ≥ 0, (1 : ℝ) ≤ Real.exp (z.re * t) := fun t ht ↦
    Real.one_le_exp (mul_nonneg hnonneg ht)
  have htend : Tendsto (fun t : ℝ ↦ (2 * β * (Real.sqrt (Fintype.card n : ℝ) + 1) * ‖v‖) / ‖v‖ *
      Real.exp (-α * t)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul _
  obtain ⟨t, ht0, hlt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and
    (htend.eventually (gt_mem_nhds zero_lt_one))).exists
  linarith [hexp_ge t ht0, hexp_le t ht0]

/-- Perturbation stability of `IsExpDecay`: if `IsExpDecay A α β` and
`β * l2OpNorm (A' - A) < α`, then `IsExpDecay A' (α - β * l2OpNorm (A' - A)) β`. -/
theorem IsExpDecay.perturbation {n : Type*} [Fintype n] [DecidableEq n]
    {A A' : Matrix n n ℝ} {α β : ℝ} (h : IsExpDecay A α β)
    (hδ : β * l2OpNorm (A' - A) < α) :
    IsExpDecay A' (α - β * l2OpNorm (A' - A)) β := by
  refine ⟨sub_pos.mpr hδ, h.beta_pos, fun t ht ↦ ?_⟩
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * s) * l2OpNorm (expMat (s • A'))
  have hu_cont : ContinuousOn u (Set.Icc 0 t) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_).continuousOn
    exact (continuous_expMat_smul A').norm
  have hk_int : IntegrableOn (fun _ : ℝ ↦ β * l2OpNorm (A' - A)) (Set.Icc 0 t) :=
    continuousOn_const.integrableOn_Icc
  have hgr : ∀ r ∈ Set.Icc 0 t,
      u r ≤ β + ∫ s in (0 : ℝ)..r, (β * l2OpNorm (A' - A)) * u s := by
    intro r hr
    let g : ℝ → Matrix n n ℝ := fun s ↦ expMat ((r - s) • A) * expMat (s • A')
    have hg_deriv : ∀ s : ℝ,
        HasDerivAt g (expMat ((r - s) • A) * (A' - A) * expMat (s • A')) s := fun s ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ expMat ((r - τ) • A))
          (-(expMat ((r - s) • A) * A)) s := by
        have hd := (hasDerivAt_expMat_smul A (r - s)).scomp s ((hasDerivAt_id s).const_sub r)
        refine hd.congr_deriv ?_; simp
      have h2 := hasDerivAt_expMat_smul' A' s
      refine (h1.mul h2).congr_deriv ?_
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_mul]
      abel
    have hg_int : IntervalIntegrable
        (fun s : ℝ ↦ expMat ((r - s) • A) * (A' - A) * expMat (s • A')) volume 0 r := by
      have hc : Continuous fun s : ℝ ↦ expMat ((r - s) • A) * (A' - A) * expMat (s • A') :=
        (((continuous_expMat_smul A).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_expMat_smul A')
      exact hc.intervalIntegrable 0 r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) hg_int
    have hexp_eq : expMat (r • A') = expMat (r • A) +
        ∫ s in (0 : ℝ)..r, expMat ((r - s) • A) * (A' - A) * expMat (s • A') := by
      have hgr0 : g r - g 0 = expMat (r • A') - expMat (r • A) := by simp [g]
      rw [hgr0] at hftc
      rw [hftc]
      abel
    have hdom_int : IntervalIntegrable (fun s : ℝ ↦ β * Real.exp (-α * (r - s)) *
        l2OpNorm (A' - A) * l2OpNorm (expMat (s • A'))) volume 0 r := by
      have hc : Continuous fun s : ℝ ↦ β * Real.exp (-α * (r - s)) *
          l2OpNorm (A' - A) * l2OpNorm (expMat (s • A')) :=
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          continuous_const).mul (continuous_expMat_smul A').norm)
      exact hc.intervalIntegrable 0 r
    have hnorm_int : l2OpNorm (∫ s in (0 : ℝ)..r, expMat ((r - s) • A) * (A' - A) *
          expMat (s • A')) ≤
        ∫ s in (0 : ℝ)..r, β * Real.exp (-α * (r - s)) * l2OpNorm (A' - A) *
          l2OpNorm (expMat (s • A')) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hdom_int
      filter_upwards with s hs
      have hsr : 0 ≤ r - s := sub_nonneg.mpr hs.2
      calc l2OpNorm (expMat ((r - s) • A) * (A' - A) * expMat (s • A'))
          ≤ l2OpNorm (expMat ((r - s) • A) * (A' - A)) * l2OpNorm (expMat (s • A')) :=
            l2OpNorm_mul_le _ _
        _ ≤ (l2OpNorm (expMat ((r - s) • A)) * l2OpNorm (A' - A)) * l2OpNorm (expMat (s • A')) :=
            mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
        _ ≤ (β * Real.exp (-α * (r - s)) * l2OpNorm (A' - A)) * l2OpNorm (expMat (s • A')) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (h.bound hsr) (l2OpNorm_nonneg _)) (l2OpNorm_nonneg _)
    have hexp_mul : Real.exp (α * r) * (β * Real.exp (-α * r)) = β := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    have hscale_int : Real.exp (α * r) *
        (∫ s in (0 : ℝ)..r, β * Real.exp (-α * (r - s)) * l2OpNorm (A' - A) *
          l2OpNorm (expMat (s • A'))) =
        ∫ s in (0 : ℝ)..r, (β * l2OpNorm (A' - A)) * u s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [u]
      have hid : Real.exp (α * r) * Real.exp (-α * (r - s)) = Real.exp (α * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show Real.exp (α * r) * (β * Real.exp (-α * (r - s)) * l2OpNorm (A' - A) *
          l2OpNorm (expMat (s • A'))) =
          β * (Real.exp (α * r) * Real.exp (-α * (r - s))) * l2OpNorm (A' - A) *
            l2OpNorm (expMat (s • A')) by ring, hid]
      ring
    have htri : l2OpNorm (expMat (r • A')) ≤ β * Real.exp (-α * r) +
        ∫ s in (0 : ℝ)..r, β * Real.exp (-α * (r - s)) * l2OpNorm (A' - A) *
          l2OpNorm (expMat (s • A')) := by
      rw [hexp_eq]
      exact (l2OpNorm_add_le _ _).trans (add_le_add (h.bound hr.1) hnorm_int)
    exact (mul_le_mul_of_nonneg_left htri (Real.exp_nonneg (α * r))).trans_eq
      (by rw [mul_add, hexp_mul, hscale_int])
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (Eventually.of_forall fun _ ↦ mul_nonneg h.beta_pos.le (l2OpNorm_nonneg _)) hgr t ⟨ht, le_rfl⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hres
  have hm : l2OpNorm (expMat (t • A')) ≤
      Real.exp (-α * t) * (β * Real.exp (t * (β * l2OpNorm (A' - A)))) := by
    have h1 := mul_le_mul_of_nonneg_left hres (Real.exp_nonneg (-α * t))
    have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
    rwa [← mul_assoc (Real.exp (-α * t)) (Real.exp (α * t)), hcancel, one_mul] at h1
  refine hm.trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add,
    show -α * t + t * (β * l2OpNorm (A' - A)) = -(α - β * l2OpNorm (A' - A)) * t by ring]

end L2OpAndExp

section FrobeniusSquare

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm squared `(Aᵀ * A).trace = ∑ i j, (A i j)^2`. -/
def frobNormSq {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℝ) : ℝ :=
  (Aᵀ * A).trace

theorem frobNormSq_def {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    frobNormSq A = (Aᵀ * A).trace := rfl

theorem frobNormSq_eq_sum_sq {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    frobNormSq A = ∑ i : a, ∑ j : b, (A i j) ^ 2 := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

theorem frobNormSq_eq_trace_mul_transpose {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  rw [frobNormSq_def, Matrix.trace_mul_comm]

theorem frobNormSq_nonneg {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_eq_frobenius_norm_sq {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : frobNormSq A = ‖A‖ ^ 2 := by
  rw [frobNormSq_eq_sum_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq (A i j)

/-- Euclidean norm squared of a vector `‖v‖₂² = ∑ i, (v i)²`. -/
def vecNormSq {a : Type*} [Fintype a] (v : a → ℝ) : ℝ := ∑ i : a, (v i) ^ 2

theorem vecNormSq_def {a : Type*} [Fintype a] (v : a → ℝ) :
    vecNormSq v = ∑ i : a, (v i) ^ 2 := rfl

theorem vecNormSq_nonneg {a : Type*} [Fintype a] (v : a → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecNormSq_mulVec_le_frobNormSq_mul {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) (v : b → ℝ) :
    vecNormSq (A *ᵥ v) ≤ frobNormSq A * vecNormSq v := by
  rw [vecNormSq_def, frobNormSq_eq_sum_sq, vecNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset b) (fun j ↦ A i j) v
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (by simpa [Matrix.mulVec, dotProduct] using
    (abs_le.mpr ⟨by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset b) (fun j ↦ -A i j) v
      simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
      linarith, hcs⟩)) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq

end FrobeniusSquare

end Papers.arxiv_2607_19507

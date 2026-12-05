module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney, "Learning to Discover Iterative
Spectral Algorithms", arXiv:2602.09530 (v2), https://arxiv.org/abs/2602.09530. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_09530/README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Core Definitions for the AutoSpec Iterative Spectral Algorithm Framework

This module formalizes the foundational state-transition parameterization of the `AutoSpec`
framework (`arXiv:2602.09530v2`, Section 3, Section 4.3, and Appendix A.1).

## Main declarations

- `Papers.arxiv_2602_09530.ThreeTermCoeffs`: scalar recurrence coefficient sequences
  `ρ`, `γ`, `η`, `α`, `β` produced by the neural network engine.
- `Papers.arxiv_2602_09530.initTransitionBlock`, `stateTransitionBlock`, and
  `readoutTransitionBlock`: block matrix operators `M_0`, `M_k` (`1 ≤ k < d`), and `M_d`
  parameterizing three-term polynomial recurrences in block state-space form.
- `Papers.arxiv_2602_09530.blockStateIterate`, `blockVecIterate`, `blockVecReadout`, and
  `threeTermMatrixOutput`: explicit matrix-state and matrix-free vector-state iterations
  computing the polynomial action `P(X)z` and operator `P(X)`.
- `Papers.arxiv_2602_09530.polyStateRecurrence` and `threeTermPoly`: polynomial-ring state
  recurrence and output polynomial `P ∈ R[X]`.
- `Papers.arxiv_2602_09530.normalizedStateIterate`: scale-invariant state normalization for
  training stability (Section 4.3).
- `Papers.arxiv_2602_09530.quadraticBlockUpdate`, `rationalResolventStep`, `heavyBallStep`,
  and `nesterovStep`: higher-order, rational resolvent, and gradient-driven extensions
  (Appendix A.1).

## Source correspondence

- `ThreeTermCoeffs`, `initTransitionBlock`, `stateTransitionBlock`, `readoutTransitionBlock`:
  `sections/problem_setup.tex` (Section 3.2, three-term recurrence).
- `blockStateIterate`, `blockVecIterate`, `threeTermMatrixOutput`:
  `sections/problem_setup.tex` (Section 3.1, general and modular linear updates).
- `normalizedStateIterate`: `sections/methodology_arxiv.tex` (Section 4.3, scale-invariant update).
- `quadraticBlockUpdate`, `rationalResolventStep`, `heavyBallStep`, `nesterovStep`:
  `sections/appendix.tex` (Appendix A.1, higher-order and nonlinear extensions).
-/

namespace Papers.arxiv_2602_09530

open Matrix Polynomial

@[expose] public section

/-- Scalar coefficient sequences `{ρ_k, γ_k, η_k, α_k, β_k}` parameterizing the three-term
state-transition blocks `M_k` in the `AutoSpec` framework. -/
@[ext]
structure ThreeTermCoeffs (R : Type*) where
  /-- Accumulator mixing weight `ρ_k` (`1 ≤ k < d`). -/
  ρ : ℕ → R
  /-- Constant injection weight `γ_k` (`1 ≤ k ≤ d`). -/
  γ : ℕ → R
  /-- Previous-state delay weight `η_k` (`1 ≤ k ≤ d`). -/
  η : ℕ → R
  /-- Current-state scalar weight `α_k` (`1 ≤ k ≤ d`). -/
  α : ℕ → R
  /-- Current-state operator weight `β_k` (`1 ≤ k ≤ d`). -/
  β : ℕ → R

/-- Initial block transition matrix `M_0(X) = [I, I, Xᵀ]ᵀ` stacking row blocks `I`, `I`, and
`(Xᵀ)ᵀ = X` into the three-block state space `(n ⊕ n) ⊕ n`. -/
def initTransitionBlock {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) : Matrix ((n ⊕ n) ⊕ n) n R :=
  Matrix.fromRows (Matrix.fromRows (1 : Matrix n n R) (1 : Matrix n n R)) X

theorem initTransitionBlock_def {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) :
    initTransitionBlock X =
      Matrix.fromRows (Matrix.fromRows (1 : Matrix n n R) (1 : Matrix n n R)) X :=
  rfl

/-- `initTransitionBlock X` equals the matrix transpose `(fromCols (fromCols 1 1) Xᵀ)ᵀ` of the
block-row `[I, I, Xᵀ]`. -/
theorem initTransitionBlock_eq_transpose_fromCols {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) :
    initTransitionBlock X =
      (Matrix.fromCols (Matrix.fromCols (1 : Matrix n n R) (1 : Matrix n n R)) Xᵀ)ᵀ := by
  ext idx j
  rcases idx with (i | i) | i <;> simp [initTransitionBlock_def, Matrix.one_apply, eq_comm]

@[simp]
theorem initTransitionBlock_inl_inl {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) (i j : n) :
    initTransitionBlock X (Sum.inl (Sum.inl i)) j = (1 : Matrix n n R) i j :=
  rfl

@[simp]
theorem initTransitionBlock_inl_inr {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) (i j : n) :
    initTransitionBlock X (Sum.inl (Sum.inr i)) j = (1 : Matrix n n R) i j :=
  rfl

@[simp]
theorem initTransitionBlock_inr {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (X : Matrix n n R) (i j : n) :
    initTransitionBlock X (Sum.inr i) j = X i j :=
  rfl

/-- Applying `initTransitionBlock X` to a vector `z` yields the three-block state
`[z, z, X *ᵥ z]ᵀ`. -/
@[simp]
theorem initTransitionBlock_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (X : Matrix n n R) (z : n → R) :
    initTransitionBlock X *ᵥ z = Matrix.vec3 z z (X *ᵥ z) := by
  ext idx
  rcases idx with (i | i) | i <;> simp [initTransitionBlock_def]

/-- Intermediate three-block state transition matrix `M_k(X)` for `1 ≤ k < d`. -/
def stateTransitionBlock {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (k : ℕ) (X : Matrix n n R) :
    Matrix ((n ⊕ n) ⊕ n) ((n ⊕ n) ⊕ n) R :=
  Matrix.fromBlocks3
    (1 : Matrix n n R) 0 (c.ρ k • (1 : Matrix n n R))
    0 0 (1 : Matrix n n R)
    (c.γ k • (1 : Matrix n n R)) (c.η k • (1 : Matrix n n R))
      (c.α k • (1 : Matrix n n R) + c.β k • X)

theorem stateTransitionBlock_def {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (k : ℕ) (X : Matrix n n R) :
    stateTransitionBlock c k X =
      Matrix.fromBlocks3
        (1 : Matrix n n R) 0 (c.ρ k • (1 : Matrix n n R))
        0 0 (1 : Matrix n n R)
        (c.γ k • (1 : Matrix n n R)) (c.η k • (1 : Matrix n n R))
          (c.α k • (1 : Matrix n n R) + c.β k • X) :=
  rfl

/-- Applying `stateTransitionBlock c k X` to a three-block state vector `[x, y, z]ᵀ` realizes
the block update `(x + ρ_k z, z, γ_k x + η_k y + (α_k I + β_k X) z)`. -/
@[simp]
theorem stateTransitionBlock_mulVec_vec3 {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (c : ThreeTermCoeffs R) (k : ℕ) (X : Matrix n n R) (x y z : n → R) :
    stateTransitionBlock c k X *ᵥ Matrix.vec3 x y z =
      Matrix.vec3 (x + c.ρ k • z) z
        (c.γ k • x + c.η k • y + (c.α k • (1 : Matrix n n R) + c.β k • X) *ᵥ z) := by
  rw [stateTransitionBlock_def, Matrix.fromBlocks3_mulVec_vec3]
  simp [Matrix.smul_mulVec]

/-- Terminal single-block-row readout transition `M_d(X) = [γ_d I, η_d I, α_d I + β_d X]`. -/
def readoutTransitionBlock {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) :
    Matrix n ((n ⊕ n) ⊕ n) R :=
  Matrix.fromCols
    (Matrix.fromCols (c.γ d • (1 : Matrix n n R)) (c.η d • (1 : Matrix n n R)))
    (c.α d • (1 : Matrix n n R) + c.β d • X)

theorem readoutTransitionBlock_def {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) :
    readoutTransitionBlock c d X =
      Matrix.fromCols
        (Matrix.fromCols (c.γ d • (1 : Matrix n n R)) (c.η d • (1 : Matrix n n R)))
        (c.α d • (1 : Matrix n n R) + c.β d • X) :=
  rfl

@[simp]
theorem readoutTransitionBlock_inl_inl {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (i j : n) :
    readoutTransitionBlock c d X i (Sum.inl (Sum.inl j)) = (c.γ d • (1 : Matrix n n R)) i j :=
  rfl

@[simp]
theorem readoutTransitionBlock_inl_inr {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (i j : n) :
    readoutTransitionBlock c d X i (Sum.inl (Sum.inr j)) = (c.η d • (1 : Matrix n n R)) i j :=
  rfl

@[simp]
theorem readoutTransitionBlock_inr {n R : Type*} [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (i j : n) :
    readoutTransitionBlock c d X i (Sum.inr j) = (c.α d • (1 : Matrix n n R) + c.β d • X) i j :=
  rfl

/-- Applying `readoutTransitionBlock c d X` to `[x, y, z]ᵀ` yields
`γ_d x + η_d y + (α_d I + β_d X) z`. -/
@[simp]
theorem readoutTransitionBlock_mulVec_vec3 {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (x y z : n → R) :
    readoutTransitionBlock c d X *ᵥ Matrix.vec3 x y z =
      c.γ d • x + c.η d • y + (c.α d • (1 : Matrix n n R) + c.β d • X) *ᵥ z := by
  ext i
  simp [readoutTransitionBlock_def, Matrix.vec3_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.one_apply, add_assoc]

/-- Explicit matrix state `V_k ∈ R^{((n ⊕ n) ⊕ n) × n}` starting from `V_0 = I`:
`V_1 = M_0(X)` and `V_{k+1} = M_k(X) V_k` for `k ≥ 1`. -/
def blockStateIterate {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) : ℕ → Matrix ((n ⊕ n) ⊕ n) n R
  | 0 => initTransitionBlock X
  | 1 => initTransitionBlock X
  | k + 2 => stateTransitionBlock c (k + 1) X * blockStateIterate c X (k + 1)

@[simp]
theorem blockStateIterate_zero {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateIterate c X 0 = initTransitionBlock X :=
  rfl

@[simp]
theorem blockStateIterate_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateIterate c X 1 = initTransitionBlock X :=
  rfl

@[simp]
theorem blockStateIterate_succ_succ {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) :
    blockStateIterate c X (k + 2) =
      stateTransitionBlock c (k + 1) X * blockStateIterate c X (k + 1) :=
  rfl

/-- Matrix-free vector state `V_k(z)` starting from `V_0 = z`, `V_1 = M_0(X) z`, and
`V_{k+1} = M_k(X) V_k` for `k ≥ 1`. -/
def blockVecIterate {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) : ℕ → (n ⊕ n) ⊕ n → R
  | 0 => initTransitionBlock X *ᵥ z
  | 1 => initTransitionBlock X *ᵥ z
  | k + 2 => stateTransitionBlock c (k + 1) X *ᵥ blockVecIterate c X z (k + 1)

@[simp]
theorem blockVecIterate_zero {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) :
    blockVecIterate c X z 0 = initTransitionBlock X *ᵥ z :=
  rfl

@[simp]
theorem blockVecIterate_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) :
    blockVecIterate c X z 1 = initTransitionBlock X *ᵥ z :=
  rfl

@[simp]
theorem blockVecIterate_succ_succ {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) (k : ℕ) :
    blockVecIterate c X z (k + 2) =
      stateTransitionBlock c (k + 1) X *ᵥ blockVecIterate c X z (k + 1) :=
  rfl

/-- Matrix-free vector output `V_{d+1} = M_d(X) V_d(z)` for `d ≥ 1` (and `z` for `d = 0`). -/
def blockVecReadout {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (z : n → R) : n → R :=
  match d with
  | 0 => z
  | d' + 1 => readoutTransitionBlock c (d' + 1) X *ᵥ blockVecIterate c X z (d' + 1)

@[simp]
theorem blockVecReadout_zero {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) :
    blockVecReadout c 0 X z = z :=
  rfl

@[simp]
theorem blockVecReadout_succ {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (z : n → R) :
    blockVecReadout c (d + 1) X z =
      readoutTransitionBlock c (d + 1) X *ᵥ blockVecIterate c X z (d + 1) :=
  rfl

/-- Explicit matrix output `V_{d+1} = M_d(X) V_d` (`d ≥ 1`, and `I` for `d = 0`). -/
def threeTermMatrixOutput {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) : Matrix n n R :=
  match d with
  | 0 => 1
  | d' + 1 => readoutTransitionBlock c (d' + 1) X * blockStateIterate c X (d' + 1)

@[simp]
theorem threeTermMatrixOutput_zero {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    threeTermMatrixOutput c 0 X = 1 :=
  rfl

@[simp]
theorem threeTermMatrixOutput_succ {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) :
    threeTermMatrixOutput c (d + 1) X =
      readoutTransitionBlock c (d + 1) X * blockStateIterate c X (d + 1) :=
  rfl

/-- Polynomial-ring three-term state recurrence `(A_k, B_k, C_k) ∈ R[X]^3` for `k ≥ 1`, starting
from `(A_1, B_1, C_1) = (1, 1, X)`. -/
noncomputable def polyStateRecurrence {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) :
    ℕ → R[X] × R[X] × R[X]
  | 0 => (1, 1, Polynomial.X)
  | 1 => (1, 1, Polynomial.X)
  | k + 2 =>
    let st := polyStateRecurrence c (k + 1)
    let A := st.1
    let B := st.2.1
    let Ck := st.2.2
    (A + Polynomial.C (c.ρ (k + 1)) * Ck, Ck,
      Polynomial.C (c.γ (k + 1)) * A + Polynomial.C (c.η (k + 1)) * B +
        (Polynomial.C (c.α (k + 1)) + Polynomial.C (c.β (k + 1)) * Polynomial.X) * Ck)

@[simp]
theorem polyStateRecurrence_zero {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) :
    polyStateRecurrence c 0 = (1, 1, Polynomial.X) :=
  rfl

@[simp]
theorem polyStateRecurrence_one {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) :
    polyStateRecurrence c 1 = (1, 1, Polynomial.X) :=
  rfl

@[simp]
theorem polyStateRecurrence_succ_succ {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (k : ℕ) :
    polyStateRecurrence c (k + 2) =
      let st := polyStateRecurrence c (k + 1)
      (st.1 + Polynomial.C (c.ρ (k + 1)) * st.2.2, st.2.2,
        Polynomial.C (c.γ (k + 1)) * st.1 + Polynomial.C (c.η (k + 1)) * st.2.1 +
          (Polynomial.C (c.α (k + 1)) + Polynomial.C (c.β (k + 1)) * Polynomial.X) * st.2.2) :=
  rfl

/-- Scalar polynomial `P ∈ R[X]` generated by `d` steps of the three-term state recurrence
and terminal readout `M_d` (`1` for `d = 0`). -/
noncomputable def threeTermPoly {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (d : ℕ) : R[X] :=
  match d with
  | 0 => 1
  | d' + 1 =>
    let st := polyStateRecurrence c (d' + 1)
    Polynomial.C (c.γ (d' + 1)) * st.1 + Polynomial.C (c.η (d' + 1)) * st.2.1 +
      (Polynomial.C (c.α (d' + 1)) + Polynomial.C (c.β (d' + 1)) * Polynomial.X) * st.2.2

@[simp]
theorem threeTermPoly_zero {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) :
    threeTermPoly c 0 = 1 :=
  rfl

@[simp]
theorem threeTermPoly_succ {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (d : ℕ) :
    threeTermPoly c (d + 1) =
      let st := polyStateRecurrence c (d + 1)
      Polynomial.C (c.γ (d + 1)) * st.1 + Polynomial.C (c.η (d + 1)) * st.2.1 +
        (Polynomial.C (c.α (d + 1)) + Polynomial.C (c.β (d + 1)) * Polynomial.X) * st.2.2 :=
  rfl

/-- Scale-normalized state iteration `\tilde{V}_{k+1} = s_k⁻¹ • (M_k(X) \tilde{V}_k)` rescaling
intermediate states at each recurrence step. -/
def normalizedStateIterate {n R : Type*} [Fintype n] [DecidableEq n] [Field R]
    (c : ThreeTermCoeffs R) (s : ℕ → R) (X : Matrix n n R) : ℕ → Matrix ((n ⊕ n) ⊕ n) n R
  | 0 => initTransitionBlock X
  | 1 => initTransitionBlock X
  | k + 2 =>
    (s (k + 1))⁻¹ • (stateTransitionBlock c (k + 1) X * normalizedStateIterate c s X (k + 1))

@[simp]
theorem normalizedStateIterate_zero {n R : Type*} [Fintype n] [DecidableEq n] [Field R]
    (c : ThreeTermCoeffs R) (s : ℕ → R) (X : Matrix n n R) :
    normalizedStateIterate c s X 0 = initTransitionBlock X :=
  rfl

@[simp]
theorem normalizedStateIterate_one {n R : Type*} [Fintype n] [DecidableEq n] [Field R]
    (c : ThreeTermCoeffs R) (s : ℕ → R) (X : Matrix n n R) :
    normalizedStateIterate c s X 1 = initTransitionBlock X :=
  rfl

@[simp]
theorem normalizedStateIterate_succ_succ {n R : Type*} [Fintype n] [DecidableEq n] [Field R]
    (c : ThreeTermCoeffs R) (s : ℕ → R) (X : Matrix n n R) (k : ℕ) :
    normalizedStateIterate c s X (k + 2) =
      (s (k + 1))⁻¹ • (stateTransitionBlock c (k + 1) X * normalizedStateIterate c s X (k + 1)) :=
  rfl

/-- Quadratic higher-order state transition `M_k(V, X) = I_k(X) * V * J_k(X) * Vᵀ * K_k(X)`. -/
def quadraticBlockUpdate {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (Ik : Matrix m m R) (Jk : Matrix n n R) (Kk : Matrix m m R) (V : Matrix m n R) :
    Matrix m m R :=
  Ik * V * Jk * Vᵀ * Kk

theorem quadraticBlockUpdate_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (Ik : Matrix m m R) (Jk : Matrix n n R) (Kk : Matrix m m R) (V : Matrix m n R) :
    quadraticBlockUpdate Ik Jk Kk V = Ik * V * Jk * Vᵀ * Kk :=
  rfl

/-- Rational resolvent three-term update replacing `(α_k I + β_k X)` by `(α_k I + β_k X)⁻¹`. -/
noncomputable def rationalResolventStep {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (k : ℕ) (X : Matrix n n R)
    (A B Ck : Matrix n n R) : Matrix n n R × Matrix n n R × Matrix n n R :=
  (A + c.ρ k • Ck, Ck,
    c.γ k • A + c.η k • B + (c.α k • (1 : Matrix n n R) + c.β k • X)⁻¹ * Ck)

theorem rationalResolventStep_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (k : ℕ) (X : Matrix n n R) (A B Ck : Matrix n n R) :
    rationalResolventStep c k X A B Ck =
      (A + c.ρ k • Ck, Ck,
        c.γ k • A + c.η k • B + (c.α k • (1 : Matrix n n R) + c.β k • X)⁻¹ * Ck) :=
  rfl

/-- Gradient-driven heavy-ball momentum transition on state `(θ, m)` with gradient map `gradF`. -/
def heavyBallStep {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α β : R) (state : E × E) : E × E :=
  let mNext := β • state.2 + gradF state.1
  (state.1 - α • mNext, mNext)

theorem heavyBallStep_def {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α β : R) (state : E × E) :
    heavyBallStep gradF α β state =
      (state.1 - α • (β • state.2 + gradF state.1), β • state.2 + gradF state.1) :=
  rfl

/-- Gradient-driven Nesterov accelerated transition evaluating `gradF` at the extrapolated point
`θ + γ m`. -/
def nesterovStep {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α β γ : R) (state : E × E) : E × E :=
  let mNext := β • state.2 + gradF (state.1 + γ • state.2)
  (state.1 - α • mNext, mNext)

theorem nesterovStep_def {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α β γ : R) (state : E × E) :
    nesterovStep gradF α β γ state =
      (state.1 - α • (β • state.2 + gradF (state.1 + γ • state.2)),
        β • state.2 + gradF (state.1 + γ • state.2)) :=
  rfl

end

end Papers.arxiv_2602_09530

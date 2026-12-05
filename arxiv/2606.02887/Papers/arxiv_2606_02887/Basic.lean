module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Swart, Johannes Brust, "A Nonmonotone
   Gradient-Based Algorithm for Symmetric Nonnegative Matrix Factorization and Graph
   Clustering", arXiv:2606.02887 (v1), https://arxiv.org/abs/2606.02887. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Nonnegative Orthant Projection, and Scaled Projected Gradients

Foundational definitions and lemmas for the formalization of Ryan Swart and Johannes J. Brust,
*A Nonmonotone Gradient-Based Algorithm for Symmetric Nonnegative Matrix Factorization and Graph
Clustering* (`arXiv:2606.02887v1`).

## Main declarations

* `Papers.«arxiv-2606.02887».frobeniusInner` and `Papers.«arxiv-2606.02887».frobeniusNorm`:
  the Frobenius inner product and Frobenius norm on real matrices.
* `Papers.«arxiv-2606.02887».spectralNorm`: the Euclidean `ℓ²` operator norm on real matrices.
* `Papers.«arxiv-2606.02887».frobeniusNorm_mul_le_mul_spectralNorm` and
  `Papers.«arxiv-2606.02887».frobeniusNorm_mul_le_spectralNorm_mul`: mixed Frobenius–spectral
  submultiplicativity bounds.
* `Papers.«arxiv-2606.02887».IsNonnegMatrix` and `Papers.«arxiv-2606.02887».nonnegProj`: entrywise
  nonnegativity and orthogonal projection onto the nonnegative orthant.
* `Papers.«arxiv-2606.02887».IsFirstOrderStationary` and
  `Papers.«arxiv-2606.02887».scaledProjGrad`: first-order variational stationarity on the
  nonnegative orthant and the scaled projected gradient direction `D_α(W)`.

## Source correspondence

* Section 1.2 (`sec:notation`): Frobenius inner product, Frobenius norm, spectral 2-norm, and
  elementwise nonnegative projection `Proj[A]`.
* Section 3.1 (`eq:conv`, lines 741–748): scaled projected gradient descent estimate and
  stationarity equivalence.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2606_02887

section SpectralNorm

variable {m n r : Type*} [Fintype m] [Fintype n]

/-- The Euclidean `ℓ²` operator (spectral) norm `‖A‖₂` of a real matrix. -/
def spectralNorm (A : Matrix m n ℝ) : ℝ := by
  classical
  open scoped Matrix.Norms.L2Operator in exact ‖A‖

/-- Definitional unfolding for `spectralNorm`. -/
theorem spectralNorm_def [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  unfold spectralNorm
  classical
  convert rfl

@[simp]
theorem spectralNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ spectralNorm A := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def]
  exact norm_nonneg _

@[simp]
theorem spectralNorm_transpose (A : Matrix m n ℝ) :
    spectralNorm Aᵀ = spectralNorm A := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def, spectralNorm_def]
  have h : Aᵀ = Aᴴ := rfl
  rw [h]
  exact Matrix.l2_opNorm_conjTranspose A

theorem spectralNorm_add_le (A B : Matrix m n ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def]
  exact norm_add_le A B

theorem spectralNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    spectralNorm (c • A) = |c| * spectralNorm A := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def, spectralNorm_def, ← Real.norm_eq_abs]
  exact norm_smul c A

theorem spectralNorm_one_le [Fintype r] [DecidableEq r] :
    spectralNorm (1 : Matrix r r ℝ) ≤ 1 := by
  rw [spectralNorm_def]
  exact Matrix.l2_opNorm_one_le

theorem spectralNorm_add_smul_one_le [Fintype r] [DecidableEq r] (A : Matrix r r ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    spectralNorm (A + lam • 1) ≤ spectralNorm A + lam := by
  calc
    spectralNorm (A + lam • 1)
      ≤ spectralNorm A + spectralNorm (lam • 1) := spectralNorm_add_le A (lam • 1)
    _ = spectralNorm A + |lam| * spectralNorm (1 : Matrix r r ℝ) := by rw [spectralNorm_smul]
    _ = spectralNorm A + lam * spectralNorm (1 : Matrix r r ℝ) := by rw [abs_of_nonneg hlam]
    _ ≤ spectralNorm A + lam * 1 := by gcongr; exact spectralNorm_one_le
    _ = spectralNorm A + lam := by ring

end SpectralNorm

section FrobeniusNorm

variable {m n r : Type*} [Fintype m] [Fintype n]

/-- The Frobenius inner product `⟪A, B⟫_F = ∑ i, ∑ j, A i j * B i j` of real matrices. -/
def frobeniusInner (A B : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Definitional unfolding for `frobeniusInner`. -/
theorem frobeniusInner_def (A B : Matrix m n ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j := by
  unfold frobeniusInner; rfl

/-- Bridge between `frobeniusInner` and `TauCeti`'s scoped Frobenius inner product. -/
theorem frobeniusInner_eq_inner (A B : Matrix m n ℝ) :
    frobeniusInner A B =
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
       let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
       inner ℝ A B) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
  exact (Matrix.frobenius_real_inner_eq_sum_mul A B).symm

/-- The Frobenius norm `‖A‖_F = √(⟪A, A⟫_F)` of a real matrix. -/
def frobeniusNorm (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobeniusInner A A)

/-- Definitional unfolding for `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusInner A A) := by
  unfold frobeniusNorm; rfl

/-- Bridge between `frobeniusNorm` and Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem frobeniusNorm_eq_norm (A : Matrix m n ℝ) :
    frobeniusNorm A =
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
       ‖A‖) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
  have hsq : ‖A‖ ^ 2 = frobeniusInner A A := by
    rw [← real_inner_self_eq_norm_sq, ← frobeniusInner_eq_inner]
  rw [frobeniusNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg A)]

@[simp]
theorem frobeniusNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

@[simp]
theorem frobeniusInner_self_nonneg (A : Matrix m n ℝ) : 0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

@[simp]
theorem frobeniusNorm_sq (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = frobeniusInner A A :=
  Real.sq_sqrt (frobeniusInner_self_nonneg A)

@[simp]
theorem frobeniusNorm_zero : frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNorm_def, frobeniusInner_def]

@[simp]
theorem frobeniusNorm_neg (A : Matrix m n ℝ) : frobeniusNorm (-A) = frobeniusNorm A := by
  simp [frobeniusNorm_def, frobeniusInner_def]

@[simp]
theorem frobeniusNorm_transpose (A : Matrix m n ℝ) : frobeniusNorm Aᵀ = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_def, frobeniusInner_def,
    Finset.sum_comm]
  rfl

@[simp]
theorem frobeniusInner_zero_left (B : Matrix m n ℝ) : frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp]
theorem frobeniusInner_zero_right (A : Matrix m n ℝ) : frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

theorem frobeniusInner_symm (A B : Matrix m n ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_def, mul_comm]

theorem frobeniusInner_add_left (A B C : Matrix m n ℝ) :
    frobeniusInner (A + B) C = frobeniusInner A C + frobeniusInner B C := by
  simp [frobeniusInner_def, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right (A B C : Matrix m n ℝ) :
    frobeniusInner A (B + C) = frobeniusInner A B + frobeniusInner A C := by
  simp [frobeniusInner_def, mul_add, Finset.sum_add_distrib]

theorem frobeniusInner_sub_left (A B C : Matrix m n ℝ) :
    frobeniusInner (A - B) C = frobeniusInner A C - frobeniusInner B C := by
  simp [frobeniusInner_def, sub_mul, Finset.sum_sub_distrib]

theorem frobeniusInner_sub_right (A B C : Matrix m n ℝ) :
    frobeniusInner A (B - C) = frobeniusInner A B - frobeniusInner A C := by
  simp [frobeniusInner_def, mul_sub, Finset.sum_sub_distrib]

theorem frobeniusInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp [frobeniusInner_def, mul_assoc, Finset.mul_sum]

theorem frobeniusInner_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_symm, frobeniusInner_smul_left, frobeniusInner_symm]

@[simp]
theorem frobeniusInner_neg_left (A B : Matrix m n ℝ) :
    frobeniusInner (-A) B = -frobeniusInner A B := by
  simpa using frobeniusInner_smul_left (-1) A B

@[simp]
theorem frobeniusInner_neg_right (A B : Matrix m n ℝ) :
    frobeniusInner A (-B) = -frobeniusInner A B := by
  simpa using frobeniusInner_smul_right (-1) A B

theorem frobeniusInner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_mul_left [Fintype r]
    (C : Matrix m r ℝ) (A : Matrix r n ℝ) (B : Matrix m n ℝ) :
    frobeniusInner (C * A) B = frobeniusInner A (Cᵀ * B) := by
  rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem frobeniusInner_mul_right [Fintype r]
    (A : Matrix m r ℝ) (C : Matrix r n ℝ) (B : Matrix m n ℝ) :
    frobeniusInner (A * C) B = frobeniusInner A (B * Cᵀ) := by
  rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.trace_mul_comm (Cᵀ * Aᵀ), ← Matrix.mul_assoc]
  exact Matrix.trace_mul_comm (B * Cᵀ) Aᵀ

theorem frobeniusNorm_sq_add (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ^ 2 =
      frobeniusNorm A ^ 2 + 2 * frobeniusInner A B + frobeniusNorm B ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq,
    frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
    frobeniusInner_symm B A]
  ring

theorem frobeniusNorm_sq_sub (A B : Matrix m n ℝ) :
    frobeniusNorm (A - B) ^ 2 =
      frobeniusNorm A ^ 2 - 2 * frobeniusInner A B + frobeniusNorm B ^ 2 := by
  rw [sub_eq_add_neg, frobeniusNorm_sq_add, frobeniusInner_neg_right, frobeniusNorm_neg]
  ring

theorem frobeniusNorm_eq_zero_iff (A : Matrix m n ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [frobeniusNorm_eq_norm]
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_eq_zero

theorem frobeniusNorm_add_le (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_add_le A B

theorem frobeniusNorm_sub_le (A B : Matrix m n ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [sub_eq_add_neg, ← frobeniusNorm_neg B]
  exact frobeniusNorm_add_le A (-B)

theorem frobeniusNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, ← Real.norm_eq_abs]
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
  exact norm_smul c A

theorem abs_frobeniusInner_le (A B : Matrix m n ℝ) :
    |frobeniusInner A B| ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [frobeniusInner_eq_inner, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
  exact abs_real_inner_le_norm A B

theorem frobeniusNorm_mul_le [Fintype r] (A : Matrix m r ℝ) (B : Matrix r n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg _)
    (frobeniusNorm_nonneg _)), mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq,
    frobeniusInner_def, frobeniusInner_def, frobeniusInner_def]
  have hrow : ∀ i : m,
      ∑ j : n, (A * B) i j * (A * B) i j ≤
        (∑ k : r, A i k * A i k) * ∑ k : r, ∑ j : n, B k j * B k j := by
    intro i
    have hcs : ∀ j : n, (A * B) i j * (A * B) i j ≤
        (∑ k : r, A i k * A i k) * ∑ k : r, B k j * B k j := by
      intro j
      rw [Matrix.mul_apply]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset r) (fun k ↦ A i k)
        (fun k ↦ B k j)
      simpa only [sq] using h1
    calc
      ∑ j : n, (A * B) i j * (A * B) i j
        ≤ ∑ j : n, (∑ k : r, A i k * A i k) * ∑ k : r, B k j * B k j :=
          Finset.sum_le_sum fun j _ ↦ hcs j
      _ = (∑ k : r, A i k * A i k) * ∑ j : n, ∑ k : r, B k j * B k j := by
          rw [← Finset.mul_sum]
      _ = (∑ k : r, A i k * A i k) * ∑ k : r, ∑ j : n, B k j * B k j := by
          rw [Finset.sum_comm]
  calc
    ∑ i : m, ∑ j : n, (A * B) i j * (A * B) i j
      ≤ ∑ i : m, (∑ k : r, A i k * A i k) * ∑ k : r, ∑ j : n, B k j * B k j :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ k : r, A i k * A i k) * ∑ k : r, ∑ j : n, B k j * B k j := by
        rw [← Finset.sum_mul]

/-- Mixed Frobenius–spectral norm bound: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖₂`. -/
theorem frobeniusNorm_mul_le_mul_spectralNorm [Fintype r] (A : Matrix m r ℝ) (B : Matrix r n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * spectralNorm B := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg _)
    (spectralNorm_nonneg _)), mul_pow, frobeniusNorm_sq, frobeniusNorm_sq,
    frobeniusInner_def, frobeniusInner_def]
  have hrow : ∀ i : m,
      ∑ j : n, (A * B) i j * (A * B) i j ≤
        (∑ k : r, A i k * A i k) * spectralNorm B ^ 2 := by
    intro i
    let x : EuclideanSpace ℝ r := (EuclideanSpace.equiv r ℝ).symm (A i)
    let y : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (Bᵀ *ᵥ (A i))
    have hy : ‖y‖ ≤ ‖Bᵀ‖ * ‖x‖ := Bᵀ.l2_opNorm_mulVec x
    have hy_sq : ‖y‖ ^ 2 = ∑ j : n, (A * B) i j * (A * B) i j := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hyj : y.ofLp j = (A * B) i j := by
        simp [y, Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
      rw [hyj, Real.norm_eq_abs, sq_abs, sq]
    have hx_sq : ‖x‖ ^ 2 = ∑ k : r, A i k * A i k := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hxk : x.ofLp k = A i k := rfl
      rw [hxk, Real.norm_eq_abs, sq_abs, sq]
    have hBT : ‖Bᵀ‖ = spectralNorm B := by
      rw [← spectralNorm_def, spectralNorm_transpose]
    rw [← hy_sq, ← hx_sq, mul_comm]
    calc
      ‖y‖ ^ 2 ≤ (‖Bᵀ‖ * ‖x‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2 hy
      _ = spectralNorm B ^ 2 * ‖x‖ ^ 2 := by rw [hBT, mul_pow]
  calc
    ∑ i : m, ∑ j : n, (A * B) i j * (A * B) i j
      ≤ ∑ i : m, (∑ k : r, A i k * A i k) * spectralNorm B ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ k : r, A i k * A i k) * spectralNorm B ^ 2 := by
        rw [← Finset.sum_mul]

/-- Mixed spectral–Frobenius norm bound: `‖A * B‖_F ≤ ‖A‖₂ * ‖B‖_F`. -/
theorem frobeniusNorm_mul_le_spectralNorm_mul [Fintype r] (A : Matrix m r ℝ) (B : Matrix r n ℝ) :
    frobeniusNorm (A * B) ≤ spectralNorm A * frobeniusNorm B := by
  calc
    frobeniusNorm (A * B) = frobeniusNorm ((A * B)ᵀ) := (frobeniusNorm_transpose _).symm
    _ = frobeniusNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ frobeniusNorm Bᵀ * spectralNorm Aᵀ := frobeniusNorm_mul_le_mul_spectralNorm Bᵀ Aᵀ
    _ = spectralNorm A * frobeniusNorm B := by
        rw [frobeniusNorm_transpose, spectralNorm_transpose, mul_comm]

end FrobeniusNorm

section NonnegDefs

variable {m n r : Type*}

/-- Entrywise nonnegativity predicate `W ≥ 0` on real matrices. -/
def IsNonnegMatrix (W : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 ≤ W i j

/-- Unfolding lemma for `IsNonnegMatrix`. -/
theorem isNonnegMatrix_iff (W : Matrix m n ℝ) :
    IsNonnegMatrix W ↔ ∀ i j, 0 ≤ W i j := by
  unfold IsNonnegMatrix; rfl

@[simp]
theorem isNonnegMatrix_zero : IsNonnegMatrix (0 : Matrix m n ℝ) := by
  rw [isNonnegMatrix_iff]; exact fun _ _ ↦ le_rfl

theorem isNonnegMatrix_transpose {W : Matrix m n ℝ} (hW : IsNonnegMatrix W) :
    IsNonnegMatrix Wᵀ := by
  rw [isNonnegMatrix_iff] at hW ⊢
  exact fun i j ↦ hW j i

theorem isNonnegMatrix_add {A B : Matrix m n ℝ}
    (hA : IsNonnegMatrix A) (hB : IsNonnegMatrix B) :
    IsNonnegMatrix (A + B) := by
  rw [isNonnegMatrix_iff] at hA hB ⊢
  exact fun i j ↦ add_nonneg (hA i j) (hB i j)

theorem isNonnegMatrix_smul {c : ℝ} (hc : 0 ≤ c) {W : Matrix m n ℝ} (hW : IsNonnegMatrix W) :
    IsNonnegMatrix (c • W) := by
  rw [isNonnegMatrix_iff] at hW ⊢
  exact fun i j ↦ mul_nonneg hc (hW i j)

theorem isNonnegMatrix_convex_combo {X Y : Matrix m n ℝ}
    (hX : IsNonnegMatrix X) (hY : IsNonnegMatrix Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsNonnegMatrix (X + t • (Y - X)) := by
  rw [isNonnegMatrix_iff] at hX hY ⊢
  intro i j
  have h : (X + t • (Y - X)) i j = (1 - t) * X i j + t * Y i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hX i j)) (mul_nonneg ht0 (hY i j))

/-- Orthogonal projection `Proj[A]` onto the nonnegative orthant, defined entrywise by
`(Proj[A])_{ij} = max(A_{ij}, 0)`. -/
def nonnegProj (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (A i j) 0

@[simp]
theorem nonnegProj_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    nonnegProj A i j = max (A i j) 0 := by
  unfold nonnegProj; rfl

@[simp]
theorem isNonnegMatrix_nonnegProj (A : Matrix m n ℝ) :
    IsNonnegMatrix (nonnegProj A) := by
  rw [isNonnegMatrix_iff]
  exact fun _ _ ↦ le_max_right _ _

theorem nonnegProj_eq_self_of_isNonnegMatrix {W : Matrix m n ℝ} (hW : IsNonnegMatrix W) :
    nonnegProj W = W := by
  rw [isNonnegMatrix_iff] at hW
  ext i j
  exact max_eq_left (hW i j)

theorem nonnegProj_eq_self_iff (W : Matrix m n ℝ) :
    nonnegProj W = W ↔ IsNonnegMatrix W :=
  ⟨fun h ↦ h ▸ isNonnegMatrix_nonnegProj W, nonnegProj_eq_self_of_isNonnegMatrix⟩

/-- The scaled projected gradient direction `D_α(W) = Proj[W - α g(W)] - W`. -/
def scaledProjGrad (g : Matrix m r ℝ → Matrix m r ℝ) (α : ℝ) (W : Matrix m r ℝ) :
    Matrix m r ℝ :=
  nonnegProj (W - α • g W) - W

theorem scaledProjGrad_def (g : Matrix m r ℝ → Matrix m r ℝ) (α : ℝ) (W : Matrix m r ℝ) :
    scaledProjGrad g α W = nonnegProj (W - α • g W) - W := by
  unfold scaledProjGrad; rfl

theorem isNonnegMatrix_add_scaledProjGrad (g : Matrix m r ℝ → Matrix m r ℝ)
    (α : ℝ) (W : Matrix m r ℝ) :
    IsNonnegMatrix (W + scaledProjGrad g α W) := by
  have h : W + scaledProjGrad g α W = nonnegProj (W - α • g W) := by
    rw [scaledProjGrad_def, add_sub_cancel]
  rw [h]
  exact isNonnegMatrix_nonnegProj _

end NonnegDefs

section NonnegProjectionAnalysis

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Variational inequality characterizing orthogonal projection onto the nonnegative orthant:
`⟪A - Proj[A], U - Proj[A]⟫_F ≤ 0` for every `U ≥ 0`. -/
theorem frobeniusInner_sub_nonnegProj_le_zero (A : Matrix m n ℝ)
    {U : Matrix m n ℝ} (hU : IsNonnegMatrix U) :
    frobeniusInner (A - nonnegProj A) (U - nonnegProj A) ≤ 0 := by
  rw [isNonnegMatrix_iff] at hU
  rw [frobeniusInner_def]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  simp only [Matrix.sub_apply, nonnegProj_apply]
  rcases le_total (A i j) 0 with hle | hge
  · rw [max_eq_right hle, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle (hU i j)
  · rw [max_eq_left hge, sub_self, zero_mul]

/-- Nonexpansiveness (1-Lipschitz continuity) of `nonnegProj` in the Frobenius norm. -/
theorem frobeniusNorm_nonnegProj_sub_le (A B : Matrix m n ℝ) :
    frobeniusNorm (nonnegProj A - nonnegProj B) ≤ frobeniusNorm (A - B) := by
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _),
    frobeniusNorm_sq, frobeniusNorm_sq, frobeniusInner_def, frobeniusInner_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, nonnegProj_apply]
  have hab : |max (A i j) 0 - max (B i j) 0| ≤ |A i j - B i j| := by
    rcases le_total (A i j) 0 with ha | ha <;> rcases le_total (B i j) 0 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
      calc
        B i j ≤ B i j - A i j := by linarith
        _ ≤ |B i j - A i j| := le_abs_self _
        _ = |A i j - B i j| := abs_sub_comm _ _
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
      calc
        A i j ≤ A i j - B i j := by linarith
        _ ≤ |A i j - B i j| := le_abs_self _
    · rw [max_eq_left ha, max_eq_left hb]
  calc
    (max (A i j) 0 - max (B i j) 0) * (max (A i j) 0 - max (B i j) 0)
      = |max (A i j) 0 - max (B i j) 0| ^ 2 := by rw [sq_abs, sq]
    _ ≤ |A i j - B i j| ^ 2 :=
      sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.2 hab
    _ = (A i j - B i j) * (A i j - B i j) := by rw [sq_abs, sq]

theorem continuous_nonnegProj :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
    Continuous (nonnegProj : Matrix m n ℝ → Matrix m n ℝ) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
  rw [dist_eq_norm, ← frobeniusNorm_eq_norm] at hB ⊢
  exact (frobeniusNorm_nonnegProj_sub_le B A).trans_lt hB

/-- First-order variational stationarity of `W ≥ 0` with respect to a gradient map `g`:
`W ≥ 0` and `⟪g(W), U - W⟫_F ≥ 0` for all `U ≥ 0`. -/
def IsFirstOrderStationary (g : Matrix m r ℝ → Matrix m r ℝ) (W : Matrix m r ℝ) : Prop :=
  IsNonnegMatrix W ∧ ∀ U : Matrix m r ℝ, IsNonnegMatrix U → 0 ≤ frobeniusInner (g W) (U - W)

/-- KKT complementarity characterization of `IsFirstOrderStationary`:
`W ≥ 0`, `g(W) ≥ 0`, and `W_{ij} * g(W)_{ij} = 0` for all `i, j`. -/
theorem isFirstOrderStationary_iff_kkt (g : Matrix m r ℝ → Matrix m r ℝ) (W : Matrix m r ℝ) :
    IsFirstOrderStationary g W ↔
      IsNonnegMatrix W ∧ (∀ i j, 0 ≤ g W i j) ∧ (∀ i j, W i j * g W i j = 0) := by
  classical
  constructor
  · rintro ⟨hW, hvar⟩
    have hW_entry : ∀ i j, 0 ≤ W i j := (isNonnegMatrix_iff W).mp hW
    have hg : ∀ i j, 0 ≤ g W i j := by
      intro i j
      have hU : IsNonnegMatrix (W + Matrix.single i j 1) := by
        rw [isNonnegMatrix_iff]
        intro a b
        simp only [Matrix.add_apply, Matrix.single_apply]
        split_ifs <;> linarith [hW_entry a b]
      have h1 := hvar (W + Matrix.single i j 1) hU
      rw [add_sub_cancel_left, frobeniusInner_def] at h1
      simp only [Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero] at h1
      exact h1
    refine ⟨hW, hg, fun i j ↦ ?_⟩
    have hU : IsNonnegMatrix (W - Matrix.single i j (W i j)) := by
      rw [isNonnegMatrix_iff]
      intro a b
      simp only [Matrix.sub_apply, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · linarith [hW_entry a b]
    have h1 := hvar (W - Matrix.single i j (W i j)) hU
    have h2 : W - Matrix.single i j (W i j) - W = -Matrix.single i j (W i j) :=
      sub_sub_cancel_left W _
    rw [h2, frobeniusInner_neg_right, frobeniusInner_def] at h1
    simp only [Matrix.single_apply, ite_and, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, Left.nonneg_neg_iff] at h1
    exact le_antisymm (by linarith) (mul_nonneg (hW_entry i j) (hg i j))
  · rintro ⟨hW, hg, hcomp⟩
    refine ⟨hW, fun U hU ↦ ?_⟩
    have hU_entry : ∀ i j, 0 ≤ U i j := (isNonnegMatrix_iff U).mp hU
    rw [frobeniusInner_def]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    have h1 : g W i j * (U i j - W i j) = g W i j * U i j - W i j * g W i j := by ring
    rw [h1, hcomp i j, sub_zero]
    exact mul_nonneg (hg i j) (hU_entry i j)

/-- Fundamental projected gradient descent inequality:
`⟪g(W), D_α(W)⟫_F ≤ -(1 / α) ‖D_α(W)‖_F²` for all `W ≥ 0` and `α > 0`. -/
theorem frobeniusInner_grad_scaledProjGrad_le {g : Matrix m r ℝ → Matrix m r ℝ}
    {W : Matrix m r ℝ} (hW : IsNonnegMatrix W) {α : ℝ} (hα : 0 < α) :
    frobeniusInner (g W) (scaledProjGrad g α W) ≤
      -(1 / α) * frobeniusNorm (scaledProjGrad g α W) ^ 2 := by
  set P := nonnegProj (W - α • g W)
  have hproj : frobeniusInner ((W - α • g W) - P) (W - P) ≤ 0 :=
    frobeniusInner_sub_nonnegProj_le_zero (W - α • g W) hW
  have hid : (W - α • g W) - P = -(P - W) - α • g W := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hW_sub : W - P = -(P - W) := (neg_sub P W).symm
  rw [hid, hW_sub, frobeniusInner_sub_left, frobeniusInner_neg_left,
    frobeniusInner_neg_right, neg_neg, frobeniusInner_smul_left,
    frobeniusInner_neg_right, ← frobeniusNorm_sq (P - W),
    frobeniusInner_symm (g W) (P - W)] at hproj
  rw [scaledProjGrad_def]
  change frobeniusInner (g W) (P - W) ≤ -(1 / α) * frobeniusNorm (P - W) ^ 2
  have hmul : frobeniusNorm (P - W) ^ 2 + α * frobeniusInner (P - W) (g W) ≤ 0 := by
    linarith
  have hdiv : (frobeniusNorm (P - W) ^ 2 + α * frobeniusInner (P - W) (g W)) / α ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hmul hα.le
  rw [add_div, mul_div_cancel_left₀ _ hα.ne', div_eq_mul_inv, mul_comm _ α⁻¹] at hdiv
  rw [frobeniusInner_symm, one_div]
  linarith

/-- Stationarity equivalence:
for `W ≥ 0` and `α > 0`, `D_α(W) = 0 ↔ W` is first-order stationary. -/
theorem scaledProjGrad_eq_zero_iff {g : Matrix m r ℝ → Matrix m r ℝ}
    {W : Matrix m r ℝ} (hW : IsNonnegMatrix W) {α : ℝ} (hα : 0 < α) :
    scaledProjGrad g α W = 0 ↔ IsFirstOrderStationary g W := by
  constructor
  · intro hD
    refine ⟨hW, fun U hU ↦ ?_⟩
    rw [scaledProjGrad_def] at hD
    have hP : nonnegProj (W - α • g W) = W := sub_eq_zero.mp hD
    have hproj := frobeniusInner_sub_nonnegProj_le_zero (W - α • g W) hU
    have hsub : W - α • g W - W = -(α • g W) := sub_sub_cancel_left W (α • g W)
    rw [hP, hsub] at hproj
    rw [frobeniusInner_neg_left, frobeniusInner_smul_left] at hproj
    have h1 : 0 ≤ α * frobeniusInner (g W) (U - W) := by linarith
    exact nonneg_of_mul_nonneg_right h1 hα
  · intro hstat
    have hdesc := frobeniusInner_grad_scaledProjGrad_le (g := g) hW hα
    have hvar := hstat.2 (W + scaledProjGrad g α W) (isNonnegMatrix_add_scaledProjGrad g α W)
    rw [add_sub_cancel_left] at hvar
    have hsq : frobeniusNorm (scaledProjGrad g α W) ^ 2 ≤ 0 := by
      have h1 : (1 / α) * frobeniusNorm (scaledProjGrad g α W) ^ 2 ≤ 0 := by linarith
      nlinarith [one_div_pos.mpr hα]
    have hsq0 : frobeniusNorm (scaledProjGrad g α W) ^ 2 = 0 :=
      le_antisymm hsq (sq_nonneg _)
    exact (frobeniusNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq0)

/-- Monotonicity of the scaled projected gradient norm with respect to the step size `α > 0`. -/
theorem frobeniusNorm_scaledProjGrad_mono (g : Matrix m r ℝ → Matrix m r ℝ)
    {W : Matrix m r ℝ} (hW : IsNonnegMatrix W) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    frobeniusNorm (scaledProjGrad g α₁ W) ≤ frobeniusNorm (scaledProjGrad g α₂ W) := by
  have hW_entry : ∀ i j, 0 ≤ W i j := (isNonnegMatrix_iff W).mp hW
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _),
    frobeniusNorm_sq, frobeniusNorm_sq, frobeniusInner_def, frobeniusInner_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [scaledProjGrad_def, Matrix.sub_apply, nonnegProj_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hw : 0 ≤ W i j := hW_entry i j
  have h1 : |max (W i j - α₁ * g W i j) 0 - W i j| ≤
      |max (W i j - α₂ * g W i j) 0 - W i j| := by
    rcases le_total (g W i j) 0 with hg | hg
    · have ha₁ : 0 ≤ W i j - α₁ * g W i j := by nlinarith
      have ha₂ : 0 ≤ W i j - α₂ * g W i j := by nlinarith
      rw [max_eq_left ha₁, max_eq_left ha₂, sub_sub_cancel_left, sub_sub_cancel_left,
        abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hα₁,
        abs_of_pos (lt_of_lt_of_le hα₁ hα)]
      exact mul_le_mul_of_nonneg_right hα (abs_nonneg _)
    · rcases le_total (W i j - α₁ * g W i j) 0 with hle₁ | hgt₁
      · have hle₂ : W i j - α₂ * g W i j ≤ 0 := by nlinarith
        rw [max_eq_right hle₁, max_eq_right hle₂]
      · rw [max_eq_left hgt₁, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hα₁,
          abs_of_nonneg hg]
        rcases le_total (W i j - α₂ * g W i j) 0 with hle₂ | hgt₂
        · rw [max_eq_right hle₂, zero_sub, abs_neg, abs_of_nonneg hw]
          linarith
        · rw [max_eq_left hgt₂, sub_sub_cancel_left, abs_neg, abs_mul,
            abs_of_pos (lt_of_lt_of_le hα₁ hα), abs_of_nonneg hg]
          exact mul_le_mul_of_nonneg_right hα hg
  calc
    (max (W i j - α₁ * g W i j) 0 - W i j) * (max (W i j - α₁ * g W i j) 0 - W i j)
      = |max (W i j - α₁ * g W i j) 0 - W i j| ^ 2 := by rw [sq_abs, sq]
    _ ≤ |max (W i j - α₂ * g W i j) 0 - W i j| ^ 2 :=
      sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.2 h1
    _ = (max (W i j - α₂ * g W i j) 0 - W i j) * (max (W i j - α₂ * g W i j) 0 - W i j) := by
      rw [sq_abs, sq]

theorem continuous_scaledProjGrad {g : Matrix m r ℝ → Matrix m r ℝ} (α : ℝ)
    (hg : let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r) (α := ℝ)
          Continuous g) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r) (α := ℝ)
    Continuous (scaledProjGrad g α) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := r) (α := ℝ)
  have heq : scaledProjGrad g α = fun W ↦ nonnegProj (W - α • g W) - W :=
    funext fun W ↦ scaledProjGrad_def g α W
  rw [heq]
  exact ((continuous_nonnegProj).comp
    (continuous_id.sub ((continuous_const (y := α)).smul hg))).sub continuous_id

end NonnegProjectionAnalysis

end Papers.arxiv_2606_02887

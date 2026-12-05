module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Preliminaries: Norms, Matrix Word Products, and Rank Left-Inverses

Foundational Euclidean vector norms, matrix $\ell^2$ operator norm inequalities, reversed-order
matrix word products $A_w = A_{w[|w|]} \cdots A_{w[1]}$, and full-rank left-inverse/invertibility
helpers for finite-dimensional real spaces.

## Main declarations

- `Papers.arxiv_2607_03849.euclidNorm`: Euclidean $\ell^2$ norm on `Fin k → ℝ`.
- `Papers.arxiv_2607_03849.l2Norm`: matrix spectral ($\ell^2$ operator) norm on
  `Matrix (Fin m) (Fin n) ℝ`.
- `Papers.arxiv_2607_03849.wordProd`: matrix word product along `List U` with
  $A_{vw} = A_w A_v$.
- `Papers.arxiv_2607_03849.isUnit_of_rank_eq`,
  `Papers.arxiv_2607_03849.exists_leftInv_of_rank_eq`: invertibility and left-inverse extraction
  from full column rank.

## Source correspondence

Corresponds to Section 2 (Preliminaries) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix InnerProductSpace

/-! ### 1. Euclidean Vector Norms -/

/-- The Euclidean $\ell^2$ norm of a vector `z : Fin k → ℝ`. -/
def euclidNorm {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  ‖WithLp.toLp 2 z‖

/-- Unfolded definition of `euclidNorm`. -/
theorem euclidNorm_def {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z = ‖WithLp.toLp 2 z‖ := rfl

@[simp, grind =]
theorem euclidNorm_zero {k : ℕ} : euclidNorm (0 : Fin k → ℝ) = 0 := by
  simp [euclidNorm_def]

@[simp, grind =]
theorem euclidNorm_neg {k : ℕ} (z : Fin k → ℝ) : euclidNorm (-z) = euclidNorm z := by
  simp [euclidNorm_def]

@[simp, grind =]
theorem euclidNorm_smul {k : ℕ} (c : ℝ) (z : Fin k → ℝ) :
    euclidNorm (c • z) = |c| * euclidNorm z := by
  simp [euclidNorm_def, norm_smul]

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {k : ℕ} (z : Fin k → ℝ) : 0 ≤ euclidNorm z :=
  norm_nonneg _

/-- Triangle inequality for `euclidNorm`. -/
theorem euclidNorm_add_le {k : ℕ} (x y : Fin k → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Subadditivity for differences under `euclidNorm`. -/
theorem euclidNorm_sub_le {k : ℕ} (x y : Fin k → ℝ) :
    euclidNorm (x - y) ≤ euclidNorm x + euclidNorm y :=
  norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Definiteness of `euclidNorm`. -/
theorem euclidNorm_eq_zero_iff {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z = 0 ↔ z = 0 := by
  simp only [euclidNorm_def, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) h
  · intro h; subst h; rfl

/-- Squared Euclidean norm equals the sum of squared coordinates. -/
theorem euclidNorm_sq_eq {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z ^ 2 = ∑ i : Fin k, z i ^ 2 := by
  rw [euclidNorm_def, EuclideanSpace.norm_sq_eq]
  simp

/-- Euclidean norm equals the square root of the sum of squared coordinates. -/
theorem euclidNorm_eq_sqrt_sum_sq {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z = Real.sqrt (∑ i : Fin k, z i ^ 2) := by
  rw [← euclidNorm_sq_eq, Real.sqrt_sq (euclidNorm_nonneg z)]

@[simp, grind =]
theorem euclidNorm_single {k : ℕ} (j : Fin k) (c : ℝ) :
    euclidNorm (Pi.single j c) = |c| := by
  rw [euclidNorm_eq_sqrt_sum_sq]
  have hsum : ∑ i : Fin k, (Pi.single j c : Fin k → ℝ) i ^ 2 = c ^ 2 := by
    simp [Pi.single_apply]
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Each coordinate magnitude is bounded by the Euclidean norm. -/
theorem abs_apply_le_euclidNorm {k : ℕ} (z : Fin k → ℝ) (i : Fin k) :
    |z i| ≤ euclidNorm z := by
  have hsq : |z i| ^ 2 ≤ euclidNorm z ^ 2 := by
    rw [sq_abs, euclidNorm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg z)).mp hsq

/-- Supremum (`Pi`) norm is bounded above by the Euclidean norm. -/
theorem norm_le_euclidNorm {k : ℕ} (z : Fin k → ℝ) :
    ‖z‖ ≤ euclidNorm z := by
  refine (pi_norm_le_iff_of_nonneg (euclidNorm_nonneg z)).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_apply_le_euclidNorm z i

/-- Euclidean norm is bounded above by `√k` times the supremum norm. -/
theorem euclidNorm_le_sqrt_card_mul_norm {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z ≤ Real.sqrt (k : ℝ) * ‖z‖ := by
  refine (sq_le_sq₀ (euclidNorm_nonneg z)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), euclidNorm_sq_eq]
  calc ∑ i : Fin k, z i ^ 2
      ≤ ∑ _i : Fin k, ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (z i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2
    _ = (k : ℝ) * ‖z‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Euclidean norm is bounded above by the $\ell^1$ sum of coordinate magnitudes. -/
theorem euclidNorm_le_sum_abs {k : ℕ} (z : Fin k → ℝ) :
    euclidNorm z ≤ ∑ i : Fin k, |z i| := by
  refine (sq_le_sq₀ (euclidNorm_nonneg z)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [euclidNorm_sq_eq]
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _)
  simpa only [sq_abs] using this

/-- The $\ell^1$ sum of coordinate magnitudes is bounded by `√k` times the Euclidean norm. -/
theorem sum_abs_le_sqrt_card_mul_euclidNorm {k : ℕ} (z : Fin k → ℝ) :
    ∑ i : Fin k, |z i| ≤ Real.sqrt (k : ℝ) * euclidNorm z := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |z i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq_abs, ← euclidNorm_sq_eq, Real.sqrt_sq (euclidNorm_nonneg z)] at hcs
  linarith

/-- Finite sum triangle inequality for `euclidNorm`. -/
theorem euclidNorm_sum_le {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Fin k → ℝ) :
    euclidNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, euclidNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclidNorm_add_le _ _).trans (add_le_add_right ih (euclidNorm (f a)))

/-! ### 2. Matrix Spectral ($\ell^2$ Operator) Norm -/

/-- The spectral ($\ell^2$ operator) norm of a real matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
def l2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Unfolded definition of `l2Norm`. -/
theorem l2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm A =
      @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

section L2NormAPI

open scoped Matrix.Norms.L2Operator

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ l2Norm A :=
  norm_nonneg A

@[simp, grind =]
theorem l2Norm_zero {m n : ℕ} : l2Norm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  norm_zero

@[simp, grind =]
theorem l2Norm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : l2Norm (-A) = l2Norm A :=
  norm_neg A

@[simp, grind =]
theorem l2Norm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm (c • A) = |c| * l2Norm A :=
  norm_smul c A

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm (A + B) ≤ l2Norm A + l2Norm B :=
  norm_add_le A B

/-- The spectral norm of the identity matrix is at most `1` (including `n = 0`). -/
theorem l2Norm_one_le {n : ℕ} : l2Norm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  Matrix.l2_opNorm_one_le

@[simp, grind =]
theorem l2Norm_one {n : ℕ} [NeZero n] : l2Norm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Matrix.l2_opNorm_one

/-- Submultiplicativity of the spectral norm under matrix multiplication. -/
theorem l2Norm_mul {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    l2Norm (A * B) ≤ l2Norm A * l2Norm B :=
  Matrix.l2_opNorm_mul A B

/-- Compatibility of the spectral norm with matrix-vector multiplication. -/
theorem l2Norm_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    euclidNorm (A *ᵥ x) ≤ l2Norm A * euclidNorm x :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-- Each column's Euclidean norm is bounded above by the matrix spectral norm. -/
theorem euclidNorm_col_le_l2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    euclidNorm (fun i ↦ A i j) ≤ l2Norm A := by
  have hcol : A *ᵥ Pi.single j (1 : ℝ) = fun i ↦ A i j := by
    ext i; simp [Matrix.mulVec_single]
  have hle := l2Norm_mulVec A (Pi.single j 1)
  rwa [hcol, euclidNorm_single, abs_one, mul_one] at hle

/-- Spectral norm is bounded above by the sum of column Euclidean norms. -/
theorem l2Norm_le_sum_euclidNorm_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm A ≤ ∑ j : Fin n, euclidNorm (fun i ↦ A i j) := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap A
  change ‖T‖ ≤ ∑ j : Fin n, euclidNorm (fun i ↦ A i j)
  refine ContinuousLinearMap.opNorm_le_bound T
    (Finset.sum_nonneg fun _ _ ↦ euclidNorm_nonneg _) fun x ↦ ?_
  have hvec : (T x).ofLp = ∑ j : Fin n, x j • (fun i ↦ A i j) := by
    ext i
    simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec_eq_sum, Finset.sum_apply, Pi.smul_apply]
    simp [smul_eq_mul, mul_comm]
  calc ‖T x‖ = euclidNorm (T x).ofLp := rfl
    _ = euclidNorm (∑ j : Fin n, x j • (fun i ↦ A i j)) := by rw [hvec]
    _ ≤ ∑ j : Fin n, euclidNorm (x j • (fun i ↦ A i j)) := euclidNorm_sum_le _ _
    _ = ∑ j : Fin n, |x j| * euclidNorm (fun i ↦ A i j) := by
        simp_rw [euclidNorm_smul]
    _ ≤ ∑ j : Fin n, ‖x‖ * euclidNorm (fun i ↦ A i j) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (euclidNorm_nonneg _)
        simpa only [← Real.norm_eq_abs] using PiLp.norm_apply_le x j
    _ = (∑ j : Fin n, euclidNorm (fun i ↦ A i j)) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- Spectral norm is bounded above by `√n` times the maximum column Euclidean norm. -/
theorem l2Norm_le_sqrt_mul_sup_euclidNorm_cols {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm A ≤ Real.sqrt (n : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ euclidNorm (fun i ↦ A i j)) := by
  let S := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ euclidNorm (fun i ↦ A i j))
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin n))
    exact (euclidNorm_nonneg _).trans (Finset.le_sup' (fun j ↦ euclidNorm (fun i ↦ A i j))
      (Finset.mem_univ j₀))
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap A
  change ‖T‖ ≤ Real.sqrt (n : ℝ) * S
  refine ContinuousLinearMap.opNorm_le_bound T
    (mul_nonneg (Real.sqrt_nonneg _) hS_nonneg) fun x ↦ ?_
  have hvec : (T x).ofLp = ∑ j : Fin n, x j • (fun i ↦ A i j) := by
    ext i
    simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec_eq_sum, Finset.sum_apply, Pi.smul_apply]
    simp [smul_eq_mul, mul_comm]
  calc ‖T x‖ = euclidNorm (T x).ofLp := rfl
    _ = euclidNorm (∑ j : Fin n, x j • (fun i ↦ A i j)) := by rw [hvec]
    _ ≤ ∑ j : Fin n, euclidNorm (x j • (fun i ↦ A i j)) := euclidNorm_sum_le _ _
    _ = ∑ j : Fin n, |x j| * euclidNorm (fun i ↦ A i j) := by
        simp_rw [euclidNorm_smul]
    _ ≤ ∑ j : Fin n, |x j| * S := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k ↦ euclidNorm (fun i ↦ A i k)) (Finset.mem_univ j))
          (abs_nonneg _)
    _ = (∑ j : Fin n, |x j|) * S := by rw [← Finset.sum_mul]
    _ ≤ (Real.sqrt (n : ℝ) * euclidNorm x.ofLp) * S :=
        mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_card_mul_euclidNorm x.ofLp) hS_nonneg
    _ = Real.sqrt (n : ℝ) * S * ‖x‖ := by
        rw [euclidNorm_def]; ring

/-- Finite sum triangle inequality for `l2Norm`. -/
theorem l2Norm_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add_right ih (l2Norm (f a)))

/-- Spectral norm is bounded above by the entrywise $\ell^1$ sum of absolute values. -/
theorem l2Norm_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2Norm A ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| := by
  refine (l2Norm_le_sum_euclidNorm_cols A).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ euclidNorm_le_sum_abs (fun i ↦ A i j)

/-- Spectral norm of a block-stacked `(p * q) × r` matrix is bounded above by the sum of Euclidean
norms of its `(l, j)` column sub-blocks. -/
theorem l2Norm_blockProd_le {p q r : ℕ} (A : Matrix (Fin (p * q)) (Fin r) ℝ) :
    l2Norm A ≤ ∑ l : Fin p, ∑ j : Fin r,
      euclidNorm (fun s : Fin q ↦ A (finProdFinEquiv (l, s)) j) := by
  refine (l2Norm_le_sum_euclidNorm_cols A).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heq : ∑ i : Fin (p * q), (A i j) ^ 2 =
      ∑ l : Fin p, ∑ s : Fin q, (A (finProdFinEquiv (l, s)) j) ^ 2 := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun x ↦ (A (finProdFinEquiv x) j) ^ 2) (fun i ↦ (A i j) ^ 2) (fun _ ↦ rfl)]
    exact Fintype.sum_prod_type _
  refine (sq_le_sq₀ (euclidNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ euclidNorm_nonneg _)).mp ?_
  rw [euclidNorm_sq_eq, heq]
  have h1 : ∀ l : Fin p, ∑ s : Fin q, (A (finProdFinEquiv (l, s)) j) ^ 2 =
      euclidNorm (fun s : Fin q ↦ A (finProdFinEquiv (l, s)) j) ^ 2 := fun l ↦ by
    rw [euclidNorm_sq_eq]
  simp_rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun l _ ↦ euclidNorm_nonneg _

end L2NormAPI

/-! ### 3. Reversed Matrix Word Products -/

/-- Matrix product along a word `w : List U`: `wordProd A (u₁ ⋯ u_k) = A u_k * ⋯ * A u₁`,
and `wordProd A [] = 1`. -/
def wordProd {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ) :
    List U → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | u :: w => wordProd A w * A u

@[simp, grind =]
theorem wordProd_nil {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ) :
    wordProd A [] = 1 := rfl

@[simp, grind =]
theorem wordProd_cons {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ)
    (u : U) (w : List U) :
    wordProd A (u :: w) = wordProd A w * A u := rfl

@[grind =]
theorem wordProd_singleton {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ) (u : U) :
    wordProd A [u] = A u := by
  simp [wordProd]

@[simp, grind =]
theorem wordProd_append {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ)
    (v w : List U) :
    wordProd A (v ++ w) = wordProd A w * wordProd A v := by
  induction v with
  | nil => simp
  | cons u v ih => simp [ih, Matrix.mul_assoc]

/-- Right-concatenating a single symbol `u` multiplies `wordProd A w` on the left by `A u`. -/
theorem wordProd_concat {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ)
    (w : List U) (u : U) :
    wordProd A (w ++ [u]) = A u * wordProd A w := by
  rw [wordProd_append, wordProd_singleton]

/-- Submultiplicativity of `l2Norm` along word concatenation. -/
theorem l2Norm_wordProd_append {U : Type*} {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ)
    (v w : List U) :
    l2Norm (wordProd A (v ++ w)) ≤ l2Norm (wordProd A w) * l2Norm (wordProd A v) := by
  rw [wordProd_append]
  exact l2Norm_mul _ _

/-- Intertwining a matrix family `T * A u = B u * T` extends to all word products. -/
theorem conj_wordProd {U : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (A B : U → Matrix (Fin n) (Fin n) ℝ) (hAB : ∀ u, T * A u = B u * T) (w : List U) :
    T * wordProd A w = wordProd B w * T := by
  induction w with
  | nil => simp
  | cons u w ih =>
    calc T * wordProd A (u :: w) = T * (wordProd A w * A u) := rfl
      _ = (T * wordProd A w) * A u := (Matrix.mul_assoc _ _ _).symm
      _ = (wordProd B w * T) * A u := by rw [ih]
      _ = wordProd B w * (T * A u) := Matrix.mul_assoc _ _ _
      _ = wordProd B w * (B u * T) := by rw [hAB u]
      _ = wordProd B (u :: w) * T := (Matrix.mul_assoc _ _ _).symm

/-! ### 4. Rank, Invertibility, and Basis Extraction -/

/-- A square real matrix of full rank is a unit in the matrix ring. -/
theorem isUnit_of_rank_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.rank = n) :
    IsUnit R := by
  have hfr : Module.finrank ℝ (LinearMap.range R.mulVecLin) = n := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hR]
  have hker : LinearMap.ker R.mulVecLin = ⊥ := by
    have hnull := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [hfr, Module.finrank_fin_fun] at hnull
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective R.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective R.mulVecLin :=
    ⟨hinj, R.mulVecLin.surjective_of_injective hinj⟩
  let E := LinearEquiv.ofBijective R.mulVecLin hbij
  let S : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' E.symm.toLinearMap
  refine ⟨⟨R, S, ?_, ?_⟩, rfl⟩
  · apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v ↦ E.apply_symm_apply v
  · apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one,
      show Matrix.toLin' S = E.symm.toLinearMap from Matrix.toLin'_toMatrix' _,
      Matrix.toLin'_apply']
    exact LinearMap.ext fun v ↦ E.symm_apply_apply v

/-- A real `p × n` matrix of full column rank `n` admits a matrix left inverse. -/
theorem exists_leftInv_of_rank_eq {p n : ℕ} {O : Matrix (Fin p) (Fin n) ℝ}
    (hO : O.rank = n) :
    ∃ O_left : Matrix (Fin n) (Fin p) ℝ, O_left * O = 1 := by
  have hfr : Module.finrank ℝ (LinearMap.range O.mulVecLin) = n := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hO]
  have hker : LinearMap.ker O.mulVecLin = ⊥ := by
    have hnull := LinearMap.finrank_range_add_finrank_ker O.mulVecLin
    rw [hfr, Module.finrank_fin_fun] at hnull
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective O.mulVecLin hker
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  exact hL

/-- Given a spanning subset `S` of `Fin n → ℝ`, extract `n` elements of `S` whose column matrix
has full rank `n`. -/
theorem exists_basis_cols_of_span_eq_top {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ s : Fin n → (Fin n → ℝ), (∀ i, s i ∈ S) ∧
      (Matrix.of fun i j ↦ s j i).rank = n := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S
  have htop : Submodule.span ℝ (Set.range ((↑) : b → (Fin n → ℝ))) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hS]
  let bas : Module.Basis b ℝ (Fin n → ℝ) := (Module.Basis.span hb_li).map
    (LinearEquiv.ofTop (Submodule.span ℝ (Set.range ((↑) : b → (Fin n → ℝ)))) htop)
  have hbas_apply : ∀ x : b, bas x = (x : Fin n → ℝ) := fun x ↦ by
    simp [bas, Module.Basis.span_apply]
  have hfin : Finite b := Module.Finite.finite_basis bas
  let := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i : Fin n → ℝ), fun i ↦ hb_sub (e i).2, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrng : Set.range (Matrix.of fun i j ↦ (e j : Fin n → ℝ) i).col = Set.range bas := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, by rw [hbas_apply]; ext i; rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨e.symm x, ?_⟩
      rw [hbas_apply]
      ext i
      simp
  rw [hrng, bas.span_eq, finrank_top, Module.finrank_fin_fun]

/-- Given a spanning subset `S` of `Fin n → ℝ`, extract `n` elements of `S` whose row matrix
has full rank `n`. -/
theorem exists_basis_rows_of_span_eq_top {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ s : Fin n → (Fin n → ℝ), (∀ i, s i ∈ S) ∧ (Matrix.of s).rank = n := by
  obtain ⟨s, hs_mem, hs_rank⟩ := exists_basis_cols_of_span_eq_top S hS
  refine ⟨s, hs_mem, ?_⟩
  have htr : (Matrix.of s)ᵀ = Matrix.of (fun i j ↦ s j i) := by ext i j; rfl
  rw [← Matrix.rank_transpose, htr, hs_rank]

end

end Papers.arxiv_2607_03849


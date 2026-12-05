module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Thies, Melven Röhrig-Zöllner,
   "Implementation of QR factorization of tall and very skinny matrices on current GPUs",
   arXiv:2603.20889 (v1), https://arxiv.org/abs/2603.20889v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Two-Stage Q-less Householder TSQR and Streaming Shared-Memory Kernels

This module formalizes the Householder Tall-and-Skinny QR (TSQR) algorithms and paired rank-2
compact-WY microkernel identities for real tall-and-skinny matrices `X ∈ ℝ^{(k p b) × n}`:

1. **Paired Householder compact-WY update**: defines the scalar reflection factor `householderTau`,
   the `d × 2` reflector basis `pairedHouseholderV`, and the upper-triangular `2 × 2` coupling
   matrix `pairedHouseholderT`, proving the exact rank-2 compact-WY identity
   `H(v) H(w) = I - V T Vᵀ`, its transpose block application `(H(v) H(w))ᵀ B = B - V (Tᵀ (Vᵀ B))`
   (including the `b × 4` microkernel specialization), and orthogonal group membership.
2. **In-place trapezoidal Householder QR**: stacks a `b × n` block `W` over an `n × n` upper
   triangular matrix `R` via `stackRows` and extracts an orthogonal matrix
   `Q ∈ O(b + n)` together with an upper-triangular factor `R' ∈ ℝ^{n × n}` with nonnegative
   diagonal satisfying `Qᵀ [W; R] = [R'; 0]` and `R'ᵀ R' = Wᵀ W + Rᵀ R`.
3. **Streaming shared-memory block TSQR kernel**: defines the recursive accumulator
   `streamingBlockTSQRAccum` and final factor `streamingBlockTSQRR` over `p` chunks of size
   `b × n`, proving upper-triangularity, diagonal nonnegativity, exact Gram preservation
   `Rᵀ R = ∑ t, X_tᵀ X_t`, and existence of an orthonormal-column factor `Q` with `X = Q R` when
   `n ≤ p * b`. Also formalizes the literal 1-based loop-bound variant
   `streamingBlockTSQRR_literalOneBased` and exhibits a `2 × 2` counterexample showing that the
   strict inequality `i + 1 < m/k/b` omits the final chunk.
4. **Two-stage Q-less Householder TSQR**: partitions `X ∈ ℝ^{(k p b) × n}` into `k` thread-block
   slices (`threadBlockSlice`, `chunkSlice`), applies Stage 1 (`twoStageTSQRStage1`) independently
   on each thread block, and reduces the `k` resulting `n × n` factors in Stage 2
   (`twoStageTSQRR`), proving upper-triangularity, diagonal nonnegativity, exact Gram
   preservation `Rᵀ R = Xᵀ X`, explicit two-stage orthonormal-column factorization
   `X = (diag(Q_{1,0}, ..., Q_{1,k-1}) * Q₂) * R`, and exact algebraic agreement with the
   canonical upper Cholesky factor `(Xᵀ X).choleskyUpper` whenever `Xᵀ X` is positive definite.
5. **Non-vacuity witness**: constructs an explicit `8 × 2` tall-skinny matrix (`k = 2, p = 2,
   b = 2, n = 2`) with non-diagonal upper-triangular factor `[[5, 2], [0, 3]]`.

## Main declarations

* `householderTau`, `pairedHouseholderV`, `pairedHouseholderT`, `householder_mul_householder_eq_wy`,
  `pairedHouseholder_transpose_mul_block`, `pairedHouseholder_microkernel4`,
  `pairedHouseholder_mem_orthogonalGroup`.
* `stackRows`, `trapezoidalHHQR`, `trapezoidalHHQR_mem_orthogonalGroup`,
  `trapezoidalHHQR_isUpperTriangular`, `trapezoidalHHQR_diag_nonneg`, `trapezoidalHHQR_eq`,
  `trapezoidalHHQR_gram`.
* `blockMatrix`, `streamingBlockTSQRAccum`, `streamingBlockTSQRR`,
  `streamingBlockTSQRR_isUpperTriangular`, `streamingBlockTSQRR_diag_nonneg`,
  `streamingBlockTSQRR_gram`, `streamingBlockTSQRR_exists_isUnitaryCols`,
  `streamingBlockTSQRR_literalOneBased`, `exists_counterexample_alg3_literalOneBased`.
* `threadBlockSlice`, `chunkSlice`, `twoStageTSQRStage1`, `twoStageTSQRR`,
  `twoStageTSQRR_isUpperTriangular`, `twoStageTSQRR_diag_nonneg`, `twoStageTSQRR_gram`,
  `twoStageTSQRR_exists_isUnitaryCols`, `twoStageTSQRR_eq_choleskyUpper`,
  `twoStageTSQRR_witness_fin_eight_two`.

## Source correspondence

- `methodology_EP.tex`, Subsection `\subsection{Householder TSQR}`:
  - Algorithm `\label{alg:hhTSQR2}` (lines 110–124) & microkernel note (line 136):
    `householderTau`, `pairedHouseholderV`, `pairedHouseholderT`,
    `householder_mul_householder_eq_wy`, `pairedHouseholder_transpose_mul_block`,
    `pairedHouseholder_microkernel4`, `pairedHouseholder_mem_orthogonalGroup`,
    `stackRows`, `trapezoidalHHQR`, `trapezoidalHHQR_mem_orthogonalGroup`,
    `trapezoidalHHQR_isUpperTriangular`, `trapezoidalHHQR_diag_nonneg`,
    `trapezoidalHHQR_eq`, `trapezoidalHHQR_gram`.
  - Algorithm `\label{alg:hhTSQR1}` (lines 89–107):
    `blockMatrix`, `streamingBlockTSQRAccum`, `streamingBlockTSQRR`,
    `streamingBlockTSQRR_isUpperTriangular`, `streamingBlockTSQRR_diag_nonneg`,
    `streamingBlockTSQRR_gram`, `streamingBlockTSQRR_exists_isUnitaryCols`,
    `streamingBlockTSQRR_literalOneBased`, `exists_counterexample_alg3_literalOneBased`.
  - Algorithm `\label{alg:Qless_HouseholderTSQR_outerCalls}` (lines 71–82):
    `threadBlockSlice`, `chunkSlice`, `twoStageTSQRStage1`, `twoStageTSQRR`,
    `twoStageTSQRR_isUpperTriangular`, `twoStageTSQRR_diag_nonneg`, `twoStageTSQRR_gram`,
    `twoStageTSQRR_exists_isUnitaryCols`, `twoStageTSQRR_eq_choleskyUpper`.

## Formalization Notes

- In `methodology_EP.tex` (`arXiv:2603.20889v1`), Algorithm
  `\label{alg:hhTSQR1}` (lines 97–103) uses 1-based loop index `i = 1, ..., m/k/b` together with
  the strict guard `if i + 1 < m/k/b` before loading `X_{(i+1)b+1:(i+2)b,:}`. When `p = m/k/b = 2`,
  at `i = 1` the condition `1 + 1 < 2` is false, so the second chunk `X_{b+1:2b,:}` is never
  loaded (and in general the `p`-th chunk is dropped). Replacing the guard with `i + 1 ≤ m/k/b`
  (or 0-based `i + 1 < m/k/b` for `i = 0, ..., m/k/b - 1`) processes all `p` chunks; see
  `streamingBlockTSQRR_literalOneBased` and `exists_counterexample_alg3_literalOneBased`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2603_20889

/-! ### 1. Paired Householder Compact-WY Update -/

section PairedHouseholder

/-- Scalar Householder reflection factor `τ(v) = 2 / ‖v‖²` when `v ≠ 0` and `0` when `v = 0`. -/
noncomputable def householderTau {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if v = 0 then 0 else 2 / ‖v‖ ^ 2

/-- Definitional expansion of `householderTau`. -/
theorem householderTau_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    householderTau v = if v = 0 then 0 else 2 / ‖v‖ ^ 2 := by rfl

/-- At `v = 0`, `householderTau 0 = 0`. -/
@[simp, grind =] theorem householderTau_zero {d : ℕ} :
    householderTau (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [householderTau]

/-- For nonzero `v`, `householderTau v = 2 / ‖v‖²`. -/
theorem householderTau_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    householderTau v = 2 / ‖v‖ ^ 2 := by simp [householderTau, hv]

private lemma householder_real_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.householder v = 1 - householderTau v • Matrix.vecMulVec v.ofLp v.ofLp := by
  by_cases hv : v = 0
  · subst hv; simp [householderTau]
  · simp [Matrix.householder_of_ne_zero hv, householderTau_of_ne_zero hv]

/-- The `d × 2` reflector basis matrix `V = [v, w]` pairing two Euclidean Householder vectors. -/
def pairedHouseholderV {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then v.ofLp i else w.ofLp i

/-- Definitional expansion of `pairedHouseholderV`. -/
theorem pairedHouseholderV_def {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderV v w = Matrix.of fun i j ↦ if j = 0 then v.ofLp i else w.ofLp i := by rfl

/-- First column evaluation of `pairedHouseholderV v w`. -/
@[simp, grind =] theorem pairedHouseholderV_apply_zero {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pairedHouseholderV v w i 0 = v.ofLp i := by simp [pairedHouseholderV]

/-- Second column evaluation of `pairedHouseholderV v w`. -/
@[simp, grind =] theorem pairedHouseholderV_apply_one {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pairedHouseholderV v w i 1 = w.ofLp i := by simp [pairedHouseholderV]

/-- Upper-triangular `2 × 2` compact-WY factor `T` coupling two Householder vectors `(v, w)`,
with diagonal `(τ(v), τ(w))` and superdiagonal `-τ(v) τ(w) ⟪v, w⟫`. -/
noncomputable def pairedHouseholderT {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then householderTau v
      else -householderTau v * householderTau w * inner ℝ v w
    else
      if j = 0 then 0 else householderTau w

/-- Definitional expansion of `pairedHouseholderT`. -/
theorem pairedHouseholderT_def {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderT v w =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then householderTau v
          else -householderTau v * householderTau w * inner ℝ v w
        else
          if j = 0 then 0 else householderTau w := by rfl

/-- Entry `(0, 0)` of `pairedHouseholderT v w` equals `householderTau v`. -/
@[simp, grind =] theorem pairedHouseholderT_apply_zero_zero {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderT v w 0 0 = householderTau v := by simp [pairedHouseholderT]

/-- Entry `(0, 1)` of `pairedHouseholderT v w` equals `-τ(v) τ(w) ⟪v, w⟫`. -/
@[simp, grind =] theorem pairedHouseholderT_apply_zero_one {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderT v w 0 1 = -householderTau v * householderTau w * inner ℝ v w := by
  simp [pairedHouseholderT]

/-- Entry `(1, 0)` of `pairedHouseholderT v w` equals `0`. -/
@[simp, grind =] theorem pairedHouseholderT_apply_one_zero {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderT v w 1 0 = 0 := by simp [pairedHouseholderT]

/-- Entry `(1, 1)` of `pairedHouseholderT v w` equals `householderTau w`. -/
@[simp, grind =] theorem pairedHouseholderT_apply_one_one {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) :
    pairedHouseholderT v w 1 1 = householderTau w := by simp [pairedHouseholderT]

/-- `pairedHouseholderT v w` is upper triangular. -/
theorem pairedHouseholderT_isUpperTriangular {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    (pairedHouseholderT v w).IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Paired Householder compact-WY identity**: the product of two real Householder reflections
`H(v) H(w)` equals `I - V T Vᵀ`, where `V = [v, w]` and `T` is upper triangular `2 × 2`. -/
theorem householder_mul_householder_eq_wy {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    Matrix.householder v * Matrix.householder w =
      1 - pairedHouseholderV v w * pairedHouseholderT v w * (pairedHouseholderV v w)ᵀ := by
  rw [householder_real_eq v, householder_real_eq w]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, pairedHouseholderV_apply_zero,
    pairedHouseholderV_apply_one, pairedHouseholderT_apply_zero_zero,
    pairedHouseholderT_apply_zero_one, pairedHouseholderT_apply_one_zero,
    pairedHouseholderT_apply_one_one]
  have hsum : ∑ x : Fin d,
      householderTau v * (v.ofLp i * v.ofLp x) * (householderTau w * (w.ofLp x * w.ofLp j)) =
      householderTau v * householderTau w * inner ℝ v w * (v.ofLp i * w.ofLp j) := by
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum]
  ring

/-- **Transpose block application of a paired Householder reflection**: applying `(H(v) H(w))ᵀ`
to a trailing block `B : Matrix (Fin d) (Fin c) ℝ` reduces to `B - V (Tᵀ (Vᵀ B))`. -/
theorem pairedHouseholder_transpose_mul_block {d c : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin c) ℝ) :
    (Matrix.householder v * Matrix.householder w)ᵀ * B =
      B - pairedHouseholderV v w *
        ((pairedHouseholderT v w)ᵀ * ((pairedHouseholderV v w)ᵀ * B)) := by
  rw [householder_mul_householder_eq_wy, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Four-column paired Householder microkernel**: specialization of
`pairedHouseholder_transpose_mul_block` to a `d × 4` block `B` (`2 × d` times `d × 4`). -/
theorem pairedHouseholder_microkernel4 {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin 4) ℝ) :
    (Matrix.householder v * Matrix.householder w)ᵀ * B =
      B - pairedHouseholderV v w *
        ((pairedHouseholderT v w)ᵀ * ((pairedHouseholderV v w)ᵀ * B)) :=
  pairedHouseholder_transpose_mul_block v w B

/-- The product of two real Householder reflections lies in `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem pairedHouseholder_mem_orthogonalGroup {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    Matrix.householder v * Matrix.householder w ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  have hv : Matrix.householder v ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    Matrix.householder_mem_unitaryGroup v
  have hw : Matrix.householder w ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    Matrix.householder_mem_unitaryGroup w
  exact Submonoid.mul_mem _ hv hw

end PairedHouseholder

/-! ### 2. Trapezoidal Householder QR -/

section TrapezoidalHHQR

/-- Vertical concatenation of a top `r₁ × c` matrix `A` and a bottom `r₂ × c` matrix `B` into a
single `(r₁ + r₂) × c` matrix via `finSumFinEquiv`. -/
def stackRows {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ) (B : Matrix (Fin r₂) (Fin c) ℝ) :
    Matrix (Fin (r₁ + r₂)) (Fin c) ℝ :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `stackRows`. -/
theorem stackRows_def {r₁ r₂ c : ℕ}
    (A : Matrix (Fin r₁) (Fin c) ℝ) (B : Matrix (Fin r₂) (Fin c) ℝ) :
    stackRows A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by rfl

/-- Evaluation of `stackRows A B` on top block indices `Fin.castAdd r₂ i`. -/
@[simp, grind =] theorem stackRows_castAdd {r₁ r₂ c : ℕ}
    (A : Matrix (Fin r₁) (Fin c) ℝ) (B : Matrix (Fin r₂) (Fin c) ℝ) (i : Fin r₁) (j : Fin c) :
    stackRows A B (Fin.castAdd r₂ i) j = A i j := by
  simp [stackRows]

/-- Evaluation of `stackRows A B` on bottom block indices `Fin.natAdd r₁ i`. -/
@[simp, grind =] theorem stackRows_natAdd {r₁ r₂ c : ℕ}
    (A : Matrix (Fin r₁) (Fin c) ℝ) (B : Matrix (Fin r₂) (Fin c) ℝ) (i : Fin r₂) (j : Fin c) :
    stackRows A B (Fin.natAdd r₁ i) j = B i j := by
  simp [stackRows]

/-- Gram matrix of `stackRows A B` splits additively as `Aᵀ * A + Bᵀ * B`. -/
theorem stackRows_transpose_mul_self {r₁ r₂ c : ℕ}
    (A : Matrix (Fin r₁) (Fin c) ℝ) (B : Matrix (Fin r₂) (Fin c) ℝ) :
    (stackRows A B)ᵀ * stackRows A B = Aᵀ * A + Bᵀ * B := by
  ext i j
  simp only [stackRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.add_apply]
  let f : Fin r₁ ⊕ Fin r₂ → ℝ := fun k ↦ Matrix.fromRows A B k i * Matrix.fromRows A B k j
  change ∑ k : Fin (r₁ + r₂), f (finSumFinEquiv.symm k) = _
  rw [finSumFinEquiv.symm.sum_comp f, Fintype.sum_sum_type]
  simp [f]

/-- Given `W : Matrix (Fin b) (Fin n) ℝ` and `R : Matrix (Fin n) (Fin n) ℝ`, computes an
orthogonal matrix `Q ∈ O(b + n)` and an upper-triangular factor `R' : Matrix (Fin n) (Fin n) ℝ`
with nonnegative diagonal entries such that `Qᵀ * stackRows W R` places `R'` in the top `n` rows
and `0` in the bottom `b` rows. -/
noncomputable def trapezoidalHHQR {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (b + n)) (Fin (b + n)) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let h := Matrix.exists_qr_factorization (stackRows W R)
  let Q := h.choose
  let R' : Matrix (Fin n) (Fin n) ℝ :=
    (Qᵀ * stackRows W R).submatrix (finCongr (Nat.add_comm n b) ∘ Fin.castAdd b) id
  (Q, R')

/-- The orthogonal factor `(trapezoidalHHQR W R).1` lies in
`Matrix.orthogonalGroup (Fin (b + n)) ℝ`. -/
theorem trapezoidalHHQR_mem_orthogonalGroup {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    (trapezoidalHHQR W R).1 ∈ Matrix.orthogonalGroup (Fin (b + n)) ℝ := by
  dsimp only [trapezoidalHHQR]
  have hmem := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.exists_qr_factorization (stackRows W R)).choose_spec.1
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hmem

private lemma trapezoidalHHQR_full_eq {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    let h := Matrix.exists_qr_factorization (stackRows W R)
    (trapezoidalHHQR W R).1ᵀ * stackRows W R = h.choose_spec.2.choose := by
  dsimp only [trapezoidalHHQR]
  set h := Matrix.exists_qr_factorization (stackRows W R)
  obtain ⟨_, _, hfac⟩ := h.choose_spec.2.choose_spec
  have hQunit : h.chooseᵀ * h.choose = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp h.choose_spec.1
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmem
  calc h.chooseᵀ * stackRows W R
      = h.chooseᵀ * (h.choose * h.choose_spec.2.choose) := congrArg (h.chooseᵀ * ·) hfac
    _ = (h.chooseᵀ * h.choose) * h.choose_spec.2.choose := by rw [Matrix.mul_assoc]
    _ = h.choose_spec.2.choose := by rw [hQunit, Matrix.one_mul]

/-- The reduced factor `(trapezoidalHHQR W R).2` is upper triangular. -/
theorem trapezoidalHHQR_isUpperTriangular {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    (trapezoidalHHQR W R).2.IsUpperTriangular := by
  intro i j hji
  set h := Matrix.exists_qr_factorization (stackRows W R)
  obtain ⟨htrap, _, _⟩ := h.choose_spec.2.choose_spec
  change ((trapezoidalHHQR W R).1ᵀ * stackRows W R)
    (finCongr (Nat.add_comm n b) (Fin.castAdd b i)) j = 0
  rw [trapezoidalHHQR_full_eq W R]
  exact Matrix.isUpperTrapezoidal_iff.mp htrap _ _ (by simpa using hji)

/-- Every diagonal entry of `(trapezoidalHHQR W R).2` is nonnegative. -/
theorem trapezoidalHHQR_diag_nonneg {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    0 ≤ (trapezoidalHHQR W R).2 j j := by
  set h := Matrix.exists_qr_factorization (stackRows W R)
  obtain ⟨_, hdiag, _⟩ := h.choose_spec.2.choose_spec
  change 0 ≤ ((trapezoidalHHQR W R).1ᵀ * stackRows W R)
    (finCongr (Nat.add_comm n b) (Fin.castAdd b j)) j
  rw [trapezoidalHHQR_full_eq W R]
  exact hdiag _ j (by simp)

/-- **Exact trapezoidal elimination identity**: `Qᵀ * stackRows W R` agrees with `stackRows R' 0`
(under the row-count commutativity equivalence `finCongr (Nat.add_comm b n)`), placing `R'` in
the top `n` rows and `0` in the bottom `b` rows. -/
theorem trapezoidalHHQR_eq {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    (trapezoidalHHQR W R).1ᵀ * stackRows W R =
      (stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ)).submatrix
        (finCongr (Nat.add_comm b n)) id := by
  set h := Matrix.exists_qr_factorization (stackRows W R)
  obtain ⟨htrap, _, _⟩ := h.choose_spec.2.choose_spec
  ext k j
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hkn : (k : ℕ) < n
  · have hk_eq : finCongr (Nat.add_comm b n) k = Fin.castAdd b ⟨k.val, hkn⟩ := by
      ext; simp
    rw [hk_eq, stackRows_castAdd]
    change ((trapezoidalHHQR W R).1ᵀ * stackRows W R) k j =
      ((trapezoidalHHQR W R).1ᵀ * stackRows W R)
        (finCongr (Nat.add_comm n b) (Fin.castAdd b ⟨k.val, hkn⟩)) j
    congr 1
  · have hnk : n ≤ (k : ℕ) := Nat.not_lt.mp hkn
    have hk_eq : finCongr (Nat.add_comm b n) k =
        Fin.natAdd n ⟨k.val - n, by omega⟩ := by
      ext; simp [Nat.add_sub_of_le hnk]
    rw [hk_eq, stackRows_natAdd, Matrix.zero_apply, trapezoidalHHQR_full_eq W R]
    exact Matrix.isUpperTrapezoidal_iff.mp htrap k j (lt_of_lt_of_le j.isLt hnk)

/-- Reconstruction of the stacked input `[W; R]` as `Q * [R'; 0]`. -/
theorem stackRows_eq_mul_trapezoidalHHQR {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    stackRows W R =
      (trapezoidalHHQR W R).1 *
        (stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ)).submatrix
          (finCongr (Nat.add_comm b n)) id := by
  have hQunit : (trapezoidalHHQR W R).1 * (trapezoidalHHQR W R).1ᵀ = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff.mp (trapezoidalHHQR_mem_orthogonalGroup W R)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmem
  calc stackRows W R
      = ((trapezoidalHHQR W R).1 * (trapezoidalHHQR W R).1ᵀ) * stackRows W R := by
        rw [hQunit, Matrix.one_mul]
    _ = (trapezoidalHHQR W R).1 * ((trapezoidalHHQR W R).1ᵀ * stackRows W R) := by
        rw [Matrix.mul_assoc]
    _ = (trapezoidalHHQR W R).1 *
          (stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ)).submatrix
            (finCongr (Nat.add_comm b n)) id := by
        rw [trapezoidalHHQR_eq W R]

/-- **Gram preservation of trapezoidal Householder QR**: `R'ᵀ * R' = Wᵀ * W + Rᵀ * R`. -/
theorem trapezoidalHHQR_gram {b n : ℕ}
    (W : Matrix (Fin b) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    (trapezoidalHHQR W R).2ᵀ * (trapezoidalHHQR W R).2 = Wᵀ * W + Rᵀ * R := by
  set M := (stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ)).submatrix
    (finCongr (Nat.add_comm b n)) id
  have hQunit : (trapezoidalHHQR W R).1ᵀ * (trapezoidalHHQR W R).1 = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp (trapezoidalHHQR_mem_orthogonalGroup W R)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmem
  have hMgram : Mᵀ * M = (trapezoidalHHQR W R).2ᵀ * (trapezoidalHHQR W R).2 := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    let f : Fin (n + b) → ℝ := fun r ↦
      stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ) r i *
        stackRows (trapezoidalHHQR W R).2 (0 : Matrix (Fin b) (Fin n) ℝ) r j
    change ∑ r : Fin (b + n), f (finCongr (Nat.add_comm b n) r) = _
    rw [(finCongr (Nat.add_comm b n)).sum_comp f]
    have htop := stackRows_transpose_mul_self (trapezoidalHHQR W R).2
      (0 : Matrix (Fin b) (Fin n) ℝ)
    rw [Matrix.transpose_zero, Matrix.zero_mul, add_zero] at htop
    simpa only [f, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun htop i) j
  calc (trapezoidalHHQR W R).2ᵀ * (trapezoidalHHQR W R).2
      = Mᵀ * M := hMgram.symm
    _ = Mᵀ * ((trapezoidalHHQR W R).1ᵀ * (trapezoidalHHQR W R).1) * M := by
        rw [hQunit, Matrix.mul_one]
    _ = ((trapezoidalHHQR W R).1 * M)ᵀ * ((trapezoidalHHQR W R).1 * M) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (stackRows W R)ᵀ * stackRows W R := by rw [← stackRows_eq_mul_trapezoidalHHQR W R]
    _ = Wᵀ * W + Rᵀ * R := stackRows_transpose_mul_self W R

end TrapezoidalHHQR

/-! ### 3. Streaming Shared-Memory Block TSQR Kernel -/

section StreamingBlockTSQR

/-- Vertically stacked `(p * b) × n` matrix formed by concatenating `p` blocks of size `b × n`
in row-major block order `(t, r) ↦ t * b + r`. -/
def blockMatrix {p b n : ℕ} (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    Matrix (Fin (p * b)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hb : 0 < b then
      chunks ⟨i.val / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, i.isLt])⟩
        ⟨i.val % b, Nat.mod_lt _ hb⟩ j
    else
      0

/-- Definitional expansion of `blockMatrix`. -/
theorem blockMatrix_def {p b n : ℕ} (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    blockMatrix chunks =
      Matrix.of fun i j ↦
        if hb : 0 < b then
          chunks ⟨i.val / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, i.isLt])⟩
            ⟨i.val % b, Nat.mod_lt _ hb⟩ j
        else
          0 := by rfl

/-- Entry evaluation of `blockMatrix chunks` at block `t : Fin p` and row `r : Fin b`. -/
@[simp, grind =] theorem blockMatrix_apply_block {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) (t : Fin p) (r : Fin b) (j : Fin n) :
    blockMatrix chunks ⟨t.val * b + r.val, by
      have h1 : t.val * b + r.val < (t.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ t.isLt)⟩ j = chunks t r j := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  simp only [blockMatrix, Matrix.of_apply, hb, ↓reduceDIte]
  have hdiv : (t.val * b + r.val) / b = t.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (t.val * b + r.val) % b = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1
  · ext; exact hdiv
  · ext; exact hmod

/-- Gram matrix of `blockMatrix chunks` equals the sum of chunk Gram matrices
`∑ t : Fin p, (chunks t)ᵀ * chunks t`. -/
theorem blockMatrix_gram {p b n : ℕ} (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    (blockMatrix chunks)ᵀ * blockMatrix chunks = ∑ t : Fin p, (chunks t)ᵀ * chunks t := by
  by_cases hb : 0 < b
  · let e : Fin p × Fin b ≃ Fin (p * b) :=
      { toFun := fun ⟨t, r⟩ ↦ ⟨t.val * b + r.val, by
          have h1 : t.val * b + r.val < (t.val + 1) * b := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ t.isLt)⟩
        invFun := fun k ↦
          (⟨k.val / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, k.isLt])⟩,
           ⟨k.val % b, Nat.mod_lt _ hb⟩)
        left_inv := fun ⟨t, r⟩ ↦ by
          ext
          · simp [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt]
          · simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        right_inv := fun k ↦ by
          ext
          dsimp
          rw [Nat.mul_comm]
          exact Nat.div_add_mod k.val b }
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp [e]
  · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    subst hb0
    ext i j
    simp [Matrix.mul_apply]

/-- Recursive upper-triangular accumulator `R_t` after processing the first `t` chunks
(`0 ≤ t ≤ p`) in the streaming block TSQR kernel. -/
noncomputable def streamingBlockTSQRAccum {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    (t : ℕ) → t ≤ p → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 0
  | t + 1, ht =>
    (trapezoidalHHQR (chunks ⟨t, Nat.lt_of_succ_le ht⟩)
      (streamingBlockTSQRAccum chunks t (Nat.le_of_succ_le ht))).2

/-- Final upper-triangular factor `R` produced by the streaming shared-memory block TSQR
kernel over all `p` row-blocks of size `b × n`. -/
noncomputable def streamingBlockTSQRR {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  streamingBlockTSQRAccum chunks p le_rfl

/-- Every intermediate streaming accumulator `streamingBlockTSQRAccum chunks t ht` is upper
triangular. -/
theorem streamingBlockTSQRAccum_isUpperTriangular {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    ∀ (t : ℕ) (ht : t ≤ p), (streamingBlockTSQRAccum chunks t ht).IsUpperTriangular
  | 0, _ => Matrix.blockTriangular_zero
  | t + 1, ht =>
    trapezoidalHHQR_isUpperTriangular (chunks ⟨t, Nat.lt_of_succ_le ht⟩)
      (streamingBlockTSQRAccum chunks t (Nat.le_of_succ_le ht))

/-- The final streaming block TSQR factor `streamingBlockTSQRR chunks` is upper triangular. -/
theorem streamingBlockTSQRR_isUpperTriangular {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    (streamingBlockTSQRR chunks).IsUpperTriangular :=
  streamingBlockTSQRAccum_isUpperTriangular chunks p le_rfl

/-- Every intermediate streaming accumulator has nonnegative diagonal entries. -/
theorem streamingBlockTSQRAccum_diag_nonneg {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    ∀ (t : ℕ) (ht : t ≤ p) (j : Fin n), 0 ≤ (streamingBlockTSQRAccum chunks t ht) j j
  | 0, _, _ => le_rfl
  | t + 1, ht, j =>
    trapezoidalHHQR_diag_nonneg (chunks ⟨t, Nat.lt_of_succ_le ht⟩)
      (streamingBlockTSQRAccum chunks t (Nat.le_of_succ_le ht)) j

/-- Every diagonal entry of `streamingBlockTSQRR chunks` is nonnegative. -/
theorem streamingBlockTSQRR_diag_nonneg {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) (j : Fin n) :
    0 ≤ (streamingBlockTSQRR chunks) j j :=
  streamingBlockTSQRAccum_diag_nonneg chunks p le_rfl j

private lemma streamingBlockTSQRAccum_gram {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    ∀ (t : ℕ) (ht : t ≤ p),
      (streamingBlockTSQRAccum chunks t ht)ᵀ * streamingBlockTSQRAccum chunks t ht =
        ∑ s : Fin t, (chunks (Fin.castLE ht s))ᵀ * chunks (Fin.castLE ht s)
  | 0, _ => by simp [streamingBlockTSQRAccum]
  | t + 1, ht => by
    simp only [streamingBlockTSQRAccum]
    rw [trapezoidalHHQR_gram, streamingBlockTSQRAccum_gram chunks t (Nat.le_of_succ_le ht),
      Fin.sum_univ_castSucc, add_comm]
    rfl

/-- **Exact Gram preservation of the streaming block TSQR kernel**:
`(streamingBlockTSQRR chunks)ᵀ * streamingBlockTSQRR chunks` equals
`∑ t : Fin p, (chunks t)ᵀ * chunks t`. -/
theorem streamingBlockTSQRR_gram {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) :
    (streamingBlockTSQRR chunks)ᵀ * streamingBlockTSQRR chunks =
      ∑ t : Fin p, (chunks t)ᵀ * chunks t := by
  rw [streamingBlockTSQRR, streamingBlockTSQRAccum_gram]
  rfl

private lemma isUnitaryCols_real_iff {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) :
    Q.IsUnitaryCols ↔ Qᵀ * Q = 1 := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]

private def liftUnitaryCols {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i

private lemma liftUnitaryCols_isUnitaryCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) : (liftUnitaryCols Q).IsUnitaryCols := by
  rw [isUnitaryCols_real_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [liftUnitaryCols]
    | succ j' => simp [liftUnitaryCols, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [liftUnitaryCols]
    | succ j' =>
      have hcol := congrFun (congrFun ((isUnitaryCols_real_iff Q).mp hQ) i') j'
      simpa [liftUnitaryCols, Matrix.mul_apply, Matrix.one_apply] using hcol

private lemma exists_unit_orth_col {m n : ℕ} (hnm : n < m) (Q : Matrix (Fin m) (Fin n) ℝ) :
    ∃ q : Fin m → ℝ, (∑ i : Fin m, q i * q i = 1) ∧ ∀ j : Fin n, ∑ i : Fin m, Q i j * q i = 0 := by
  let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Qᵀ.mulVecLin
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_ortho : ∀ j : Fin n, ∑ i : Fin m, Q i j * v i = 0 := fun j ↦ by
    have h0 := congrFun (LinearMap.mem_ker.mp hv_mem) j
    simpa [f, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using h0
  let s := ∑ i : Fin m, v i * v i
  have hs_pos : 0 < s := by
    have hne : ∃ i : Fin m, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hle : v i₀ * v i₀ ≤ s :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀) hle
  let c := Real.sqrt s
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hs_pos
  have hc_sq : c * c = s := Real.mul_self_sqrt hs_pos.le
  refine ⟨fun i ↦ v i / c, ?_, fun j ↦ ?_⟩
  · calc ∑ i : Fin m, (v i / c) * (v i / c)
        = (∑ i : Fin m, v i * v i) / (c * c) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = s / s := by rw [hc_sq]
      _ = 1 := div_self hs_pos.ne'
  · calc ∑ i : Fin m, Q i j * (v i / c)
        = (∑ i : Fin m, Q i j * v i) / c := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 / c := by rw [hv_ortho j]
      _ = 0 := zero_div c

private lemma exists_isUnitaryCols_of_upperTriangular_gram :
    ∀ {n m : ℕ}, n ≤ m →
      ∀ {A : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ},
        R.IsUpperTriangular → (∀ j : Fin n, 0 ≤ R j j) → Aᵀ * A = Rᵀ * R →
        ∃ Q : Matrix (Fin m) (Fin n) ℝ, Q.IsUnitaryCols ∧ A = Q * R
  | 0, m, _, A, R, _, _, _ => by
    refine ⟨0, ?_, ?_⟩
    · rw [isUnitaryCols_real_iff]; ext i; exact Fin.elim0 i
    · ext i j; exact Fin.elim0 j
  | n + 1, m, hnm, A, R, hRtri, hRdiag, hgram => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let col0 : Matrix (Fin (m' + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ A i 0
    obtain ⟨U₀, hU₀_unit, r₀, hr₀_trap, hr₀_diag, hcol0⟩ := Matrix.exists_qr_factorization col0
    have hU₀_left : (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)ᵀ *
        (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) = 1 := by
      have hmem := Matrix.mem_unitaryGroup_iff'.mp hU₀_unit
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hmem
    have hU₀_right : (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) *
        (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)ᵀ = 1 := by
      have hmem := Matrix.mem_unitaryGroup_iff.mp hU₀_unit
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hmem
    let M : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℝ :=
      (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)ᵀ * A
    have hMgram : Mᵀ * M = Rᵀ * R := by
      calc Mᵀ * M = Aᵀ * ((U₀ : Matrix _ _ ℝ) * (U₀ : Matrix _ _ ℝ)ᵀ) * A := by
            simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Rᵀ * R := by rw [hU₀_right, Matrix.mul_one, hgram]
    have hM_col0_eq : ∀ i : Fin (m' + 1), M i 0 = r₀ i 0 := fun i ↦ by
      have h1 : (U₀ : Matrix _ _ ℝ)ᵀ * col0 = r₀ := by
        rw [hcol0, ← Matrix.mul_assoc, hU₀_left, Matrix.one_mul]
      simpa [M, col0, Matrix.mul_apply] using congrFun (congrFun h1 i) 0
    have hM_succ0 : ∀ i : Fin m', M i.succ 0 = 0 := fun i ↦ by
      rw [hM_col0_eq]; exact Matrix.isUpperTrapezoidal_iff.mp hr₀_trap i.succ 0 (Nat.succ_pos _)
    have hM_00_nonneg : 0 ≤ M 0 0 := by rw [hM_col0_eq]; exact hr₀_diag 0 0 rfl
    have h00_sq : M 0 0 * M 0 0 = R 0 0 * R 0 0 := by
      have h00 := congrFun (congrFun hMgram 0) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ] at h00
      have hR_succ0 : ∀ i : Fin n, R i.succ 0 = 0 := fun i ↦ hRtri (Nat.succ_pos _)
      simpa [hM_succ0, hR_succ0] using h00
    have hM00 : M 0 0 = R 0 0 := by nlinarith [hRdiag 0]
    by_cases hR00 : R 0 0 = 0
    · have hM_col0_zero : ∀ i : Fin (m' + 1), M i 0 = 0 := fun i ↦ by
        cases i using Fin.cases with
        | zero => rw [hM00, hR00]
        | succ i' => exact hM_succ0 i'
      have hR_col0_zero : ∀ i : Fin (n + 1), R i 0 = 0 := fun i ↦ by
        cases i using Fin.cases with
        | zero => exact hR00
        | succ i' => exact hRtri (Nat.succ_pos _)
      let M_rest : Matrix (Fin (m' + 1)) (Fin n) ℝ := Matrix.of fun i j ↦ M i j.succ
      let R_rest : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun i j ↦ R i j.succ
      obtain ⟨V_R, hV_R_unit, R'_full, hR'_trap, hR'_diag, hR_rest_fac⟩ :=
        Matrix.exists_qr_factorization R_rest
      have hV_R_left : (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *
          (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
        have hmem := Matrix.mem_unitaryGroup_iff'.mp hV_R_unit
        simpa only [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
      have hV_R_right : (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
          (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ = 1 := by
        have hmem := Matrix.mem_unitaryGroup_iff.mp hV_R_unit
        simpa only [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
      let R'_top : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ R'_full i.castSucc j
      have hR'_bot : ∀ j : Fin n, R'_full (Fin.last n) j = 0 := fun j ↦
        Matrix.isUpperTrapezoidal_iff.mp hR'_trap (Fin.last n) j (by simp [j.isLt])
      have hR'_top_tri : R'_top.IsUpperTriangular := fun i j hji ↦
        Matrix.isUpperTrapezoidal_iff.mp hR'_trap i.castSucc j (by simpa using hji)
      have hR'_top_diag : ∀ j : Fin n, 0 ≤ R'_top j j := fun j ↦ hR'_diag j.castSucc j rfl
      have hrest_gram : M_restᵀ * M_rest = R'_topᵀ * R'_top := by
        ext j₁ j₂
        have hg := congrFun (congrFun hMgram j₁.succ) j₂.succ
        have hR_eq : (R_restᵀ * R_rest) j₁ j₂ = (R'_topᵀ * R'_top) j₁ j₂ := by
          have hRR : R_restᵀ * R_rest = R'_fullᵀ * R'_full := by
            calc R_restᵀ * R_rest = R'_fullᵀ * ((V_R : Matrix _ _ ℝ)ᵀ * (V_R : Matrix _ _ ℝ)) *
                  R'_full := by simp only [hR_rest_fac, Matrix.transpose_mul, Matrix.mul_assoc]
              _ = R'_fullᵀ * R'_full := by rw [hV_R_left, Matrix.mul_one]
          have h1 := congrFun (congrFun hRR j₁) j₂
          rw [h1, Matrix.mul_apply, Fin.sum_univ_castSucc, hR'_bot j₂, mul_zero, add_zero]
          rfl
        simpa [M_rest, R_rest, Matrix.mul_apply] using hg.trans hR_eq
      obtain ⟨Q_rest, hQ_rest_unit, hQ_rest_eq⟩ :=
        exists_isUnitaryCols_of_upperTriangular_gram (Nat.le_of_succ_le hnm)
          hR'_top_tri hR'_top_diag hrest_gram
      obtain ⟨q₀, hq₀_unit, hq₀_ortho⟩ := exists_unit_orth_col (Nat.lt_of_succ_le hnm) Q_rest
      let Q_aug : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i k ↦ Fin.lastCases (q₀ i) (fun j ↦ Q_rest i j) k
      have hQ_aug_unit : Q_aug.IsUnitaryCols := by
        rw [isUnitaryCols_real_iff]
        ext j₁ j₂
        rw [Matrix.mul_apply]
        cases j₁ using Fin.lastCases <;> cases j₂ using Fin.lastCases
        · simp [Q_aug, hq₀_unit]
        · rename_i j₂'
          have hne : Fin.last n ≠ j₂'.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j₂')
          have horth : ∑ x : Fin (m' + 1), q₀ x * Q_rest x j₂' = 0 := by
            simpa [mul_comm] using hq₀_ortho j₂'
          simpa [Q_aug, hne] using horth
        · rename_i j₁'
          have hne : j₁'.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j₁')
          simpa [Q_aug, hne] using hq₀_ortho j₁'
        · rename_i j₁' j₂'
          have hcol := congrFun (congrFun ((isUnitaryCols_real_iff Q_rest).mp hQ_rest_unit) j₁') j₂'
          simpa [Q_aug, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            Fin.castSucc_inj] using hcol
      let Q := (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) *
        (Q_aug * (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ)
      have hQ_unit : Q.IsUnitaryCols := by
        rw [isUnitaryCols_real_iff]
        calc Qᵀ * Q = (V_R : Matrix _ _ ℝ) *
              (Q_augᵀ * ((U₀ : Matrix _ _ ℝ)ᵀ * (U₀ : Matrix _ _ ℝ)) * Q_aug) *
              (V_R : Matrix _ _ ℝ)ᵀ := by
              simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = 1 := by
              rw [hU₀_left, Matrix.mul_one, (isUnitaryCols_real_iff Q_aug).mp hQ_aug_unit,
                Matrix.mul_one, hV_R_right]
      have hM_eq : M = Q_aug * ((V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * R) := by
        ext i j
        cases j using Fin.cases with
        | zero =>
          rw [hM_col0_zero i, Matrix.mul_apply]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h0 : ((V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * R) k 0 = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hR_col0_zero r]
          rw [h0, mul_zero]
        | succ j' =>
          have hVR_col : ∀ k : Fin (n + 1),
              ((V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * R) k j'.succ =
                R'_full k j' := fun k ↦ by
            have h1 : (V_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * R_rest = R'_full := by
              rw [hR_rest_fac, ← Matrix.mul_assoc, hV_R_left, Matrix.one_mul]
            simpa [R_rest, Matrix.mul_apply] using congrFun (congrFun h1 k) j'
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          simp only [hVR_col, hR'_bot j', mul_zero, add_zero, Q_aug, Matrix.of_apply,
            Fin.lastCases_castSucc]
          have hrow := congrFun (congrFun hQ_rest_eq i) j'
          simpa [M_rest, R'_top, Matrix.mul_apply] using hrow
      refine ⟨Q, hQ_unit, ?_⟩
      calc A = ((U₀ : Matrix _ _ ℝ) * (U₀ : Matrix _ _ ℝ)ᵀ) * A := by
            rw [hU₀_right, Matrix.one_mul]
        _ = (U₀ : Matrix _ _ ℝ) * M := by rw [Matrix.mul_assoc]
        _ = Q * R := by simp only [Q, hM_eq, Matrix.mul_assoc]
    · have hM_row0 : ∀ j : Fin n, M 0 j.succ = R 0 j.succ := fun j ↦ by
        have hg := congrFun (congrFun hMgram 0) j.succ
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ] at hg
        have hR_succ0 : ∀ i : Fin n, R i.succ 0 = 0 := fun i ↦ hRtri (Nat.succ_pos _)
        simp only [Matrix.transpose_apply, hM_succ0, hR_succ0, zero_mul, Finset.sum_const_zero,
          add_zero, hM00] at hg
        exact mul_left_cancel₀ hR00 hg
      let A' : Matrix (Fin m') (Fin n) ℝ := Matrix.of fun i j ↦ M i.succ j.succ
      let R' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ R i.succ j.succ
      have hR'_tri : R'.IsUpperTriangular := fun i j hji ↦
        hRtri (Nat.succ_lt_succ_iff.mpr hji)
      have hR'_diag : ∀ j : Fin n, 0 ≤ R' j j := fun j ↦ hRdiag j.succ
      have hgram' : A'ᵀ * A' = R'ᵀ * R' := by
        ext j₁ j₂
        have hg := congrFun (congrFun hMgram j₁.succ) j₂.succ
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ] at hg
        simp only [Matrix.transpose_apply, hM_row0] at hg
        have hsub := add_left_cancel hg
        simpa [A', R', Matrix.mul_apply] using hsub
      obtain ⟨Q', hQ'_unit, hQ'_eq⟩ :=
        exists_isUnitaryCols_of_upperTriangular_gram (Nat.succ_le_succ_iff.mp hnm)
          hR'_tri hR'_diag hgram'
      let Q := (U₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * liftUnitaryCols Q'
      have hQ_unit : Q.IsUnitaryCols := by
        rw [isUnitaryCols_real_iff]
        calc Qᵀ * Q = (liftUnitaryCols Q')ᵀ *
              ((U₀ : Matrix _ _ ℝ)ᵀ * (U₀ : Matrix _ _ ℝ)) * liftUnitaryCols Q' := by
              simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by
              rw [hU₀_left, Matrix.mul_one,
                (isUnitaryCols_real_iff (liftUnitaryCols Q')).mp
                  (liftUnitaryCols_isUnitaryCols hQ'_unit)]
      have hM_eq : M = liftUnitaryCols Q' * R := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp [liftUnitaryCols, hM00]
          | succ j' => simp [liftUnitaryCols, hM_row0 j']
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            have hR_succ0 : ∀ k : Fin n, R k.succ 0 = 0 := fun k ↦ hRtri (Nat.succ_pos _)
            simp [liftUnitaryCols, hM_succ0 i', hR_succ0]
          | succ j' =>
            have hrow := congrFun (congrFun hQ'_eq i') j'
            simpa [A', R', liftUnitaryCols, Matrix.mul_apply] using hrow
      refine ⟨Q, hQ_unit, ?_⟩
      calc A = ((U₀ : Matrix _ _ ℝ) * (U₀ : Matrix _ _ ℝ)ᵀ) * A := by
            rw [hU₀_right, Matrix.one_mul]
        _ = (U₀ : Matrix _ _ ℝ) * M := by rw [Matrix.mul_assoc]
        _ = Q * R := by simp only [Q, hM_eq, Matrix.mul_assoc]

/-- General isometric factor extension: if `n ≤ m` and `A : Matrix (Fin m) (Fin n) ℝ` and
`R : Matrix (Fin n) (Fin n) ℝ` have identical Gram matrices `Aᵀ * A = Rᵀ * R`, then there exists
`Q : Matrix (Fin m) (Fin n) ℝ` with orthonormal columns (`Q.IsUnitaryCols`) such that
`A = Q * R`. -/
theorem exists_isUnitaryCols_mul_eq_of_transpose_mul_self_eq {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hgram : Aᵀ * A = Rᵀ * R) :
    ∃ Q : Matrix (Fin m) (Fin n) ℝ, Q.IsUnitaryCols ∧ A = Q * R := by
  obtain ⟨U_R, hU_R_unit, R_tri, hR_tri_trap, hR_tri_diag, hR_fac⟩ :=
    Matrix.exists_qr_factorization R
  have hU_left : (U_R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U_R : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hU_R_unit
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmem
  have hU_right : (U_R : Matrix (Fin n) (Fin n) ℝ) * (U_R : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff.mp hU_R_unit
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmem
  have hgram' : Aᵀ * A = R_triᵀ * R_tri := by
    calc Aᵀ * A = Rᵀ * R := hgram
      _ = R_triᵀ * ((U_R : Matrix _ _ ℝ)ᵀ * (U_R : Matrix _ _ ℝ)) * R_tri := by
          simp only [hR_fac, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R_triᵀ * R_tri := by rw [hU_left, Matrix.mul_one]
  obtain ⟨Q', hQ'_unit, hQ'_eq⟩ :=
    exists_isUnitaryCols_of_upperTriangular_gram hnm
      (Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hR_tri_trap)
      (fun j ↦ hR_tri_diag j j rfl) hgram'
  refine ⟨Q' * (U_R : Matrix (Fin n) (Fin n) ℝ)ᵀ, ?_, ?_⟩
  · rw [isUnitaryCols_real_iff]
    calc (Q' * (U_R : Matrix _ _ ℝ)ᵀ)ᵀ * (Q' * (U_R : Matrix _ _ ℝ)ᵀ)
        = (U_R : Matrix _ _ ℝ) * (Q'ᵀ * Q') * (U_R : Matrix _ _ ℝ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [(isUnitaryCols_real_iff Q').mp hQ'_unit, Matrix.mul_one, hU_right]
  · calc A = Q' * R_tri := hQ'_eq
      _ = Q' * (((U_R : Matrix _ _ ℝ)ᵀ * (U_R : Matrix _ _ ℝ)) * R_tri) := by
          rw [hU_left, Matrix.one_mul]
      _ = (Q' * (U_R : Matrix _ _ ℝ)ᵀ) * R := by simp only [hR_fac, Matrix.mul_assoc]

/-- **Orthonormal-column factorization for the streaming block TSQR kernel**: whenever
`n ≤ p * b`, there exists `Q : Matrix (Fin (p * b)) (Fin n) ℝ` with orthonormal columns
(`Q.IsUnitaryCols`) such that `blockMatrix chunks = Q * streamingBlockTSQRR chunks`. -/
theorem streamingBlockTSQRR_exists_isUnitaryCols {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) (hnpb : n ≤ p * b) :
    ∃ Q : Matrix (Fin (p * b)) (Fin n) ℝ,
      Q.IsUnitaryCols ∧ blockMatrix chunks = Q * streamingBlockTSQRR chunks :=
  exists_isUnitaryCols_mul_eq_of_transpose_mul_self_eq hnpb
    ((blockMatrix_gram chunks).trans (streamingBlockTSQRR_gram chunks).symm)

private noncomputable def streamingBlockTSQRLoopLiteral {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) (hp : 1 ≤ p) :
    (i : ℕ) → i ≤ p → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin b) (Fin n) ℝ
  | 0, _ => (0, chunks ⟨0, hp⟩)
  | i + 1, hi =>
    let st := streamingBlockTSQRLoopLiteral chunks hp i (Nat.le_of_succ_le hi)
    let wTop := (trapezoidalHHQR st.2 st.1).2
    if hlt : i + 2 < p then
      (wTop, chunks ⟨i + 1, Nat.lt_of_succ_lt hlt⟩)
    else
      st

/-- Literal 1-based loop-bound variant of the streaming block TSQR kernel using the strict
guard `i + 1 < p` (`i = 1, ..., p`) before loading the next chunk. -/
noncomputable def streamingBlockTSQRR_literalOneBased {p b n : ℕ}
    (chunks : Fin p → Matrix (Fin b) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hp : 1 ≤ p then
    let st := streamingBlockTSQRLoopLiteral chunks hp p le_rfl
    (trapezoidalHHQR st.2 st.1).2
  else
    0

/-- **Counterexample for the strict 1-based loop bound in Algorithm 3**: for `p = 2, b = 2, n = 2`
with `chunks 0 = 0` and `chunks 1 = 1`, `streamingBlockTSQRR_literalOneBased chunks = 0`
(dropping the second chunk because `1 + 1 < 2` is false), whereas the corrected kernel yields
`streamingBlockTSQRR chunks = 1`. -/
theorem exists_counterexample_alg3_literalOneBased :
    ∃ chunks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      chunks 0 = 0 ∧ chunks 1 = 1 ∧
      streamingBlockTSQRR_literalOneBased chunks = 0 ∧
      streamingBlockTSQRR chunks = 1 := by
  let chunks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, 1]
  have hzero_step : (trapezoidalHHQR (0 : Matrix (Fin 2) (Fin 2) ℝ) 0).2 = 0 := by
    have hgram := trapezoidalHHQR_gram (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
    simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero] at hgram
    ext i j
    have hdiag : ((trapezoidalHHQR (0 : Matrix (Fin 2) (Fin 2) ℝ) 0).2ᵀ *
        (trapezoidalHHQR (0 : Matrix (Fin 2) (Fin 2) ℝ) 0).2) j j = 0 := by
      rw [hgram]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hdiag
    simp only [Matrix.transpose_apply] at hdiag
    have h0 := mul_self_nonneg ((trapezoidalHHQR (0 : Matrix (Fin 2) (Fin 2) ℝ) 0).2 0 j)
    have h1 := mul_self_nonneg ((trapezoidalHHQR (0 : Matrix (Fin 2) (Fin 2) ℝ) 0).2 1 j)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply] <;> nlinarith
  have hone_step : (trapezoidalHHQR (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).2 = 1 := by
    have hgram := trapezoidalHHQR_gram (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_zero, Matrix.zero_mul,
      add_zero] at hgram
    exact Matrix.IsUpperTriangular.eq_one_of_conjTranspose_mul_self_eq_one
      (trapezoidalHHQR_isUpperTriangular 1 0) (trapezoidalHHQR_diag_nonneg 1 0)
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hgram)
  refine ⟨chunks, rfl, rfl, ?_, ?_⟩
  · simp [streamingBlockTSQRR_literalOneBased, streamingBlockTSQRLoopLiteral, chunks, hzero_step]
  · simp [streamingBlockTSQRR, streamingBlockTSQRAccum, chunks, hzero_step, hone_step]

end StreamingBlockTSQR

/-! ### 4. Two-Stage Q-less Householder TSQR -/

section TwoStageTSQR

/-- Extracts the `idx`-th thread-block row slice `X_idx : Matrix (Fin (p * b)) (Fin n) ℝ`
from a tall matrix `X : Matrix (Fin (k * (p * b))) (Fin n) ℝ`. -/
def threadBlockSlice {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ)
    (idx : Fin k) : Matrix (Fin (p * b)) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    X ⟨idx.val * (p * b) + r.val, by
      have h1 : idx.val * (p * b) + r.val < (idx.val + 1) * (p * b) := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ idx.isLt)⟩ j

/-- Definitional expansion of `threadBlockSlice`. -/
theorem threadBlockSlice_def {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ)
    (idx : Fin k) :
    threadBlockSlice X idx =
      Matrix.of fun r j ↦
        X ⟨idx.val * (p * b) + r.val, by
          have h1 : idx.val * (p * b) + r.val < (idx.val + 1) * (p * b) := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ idx.isLt)⟩ j := by rfl

/-- Partitions the `idx`-th thread-block slice of `X` into `p` streaming chunks of size
`b × n`. -/
def chunkSlice {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ)
    (idx : Fin k) (t : Fin p) : Matrix (Fin b) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    threadBlockSlice X idx ⟨t.val * b + r.val, by
      have h1 : t.val * b + r.val < (t.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ t.isLt)⟩ j

/-- Definitional expansion of `chunkSlice`. -/
theorem chunkSlice_def {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ)
    (idx : Fin k) (t : Fin p) :
    chunkSlice X idx t =
      Matrix.of fun r j ↦
        threadBlockSlice X idx ⟨t.val * b + r.val, by
          have h1 : t.val * b + r.val < (t.val + 1) * b := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ t.isLt)⟩ j := by rfl

private lemma div_mul_add_mod_eq (x m : ℕ) : (x / m) * m + x % m = x := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x m

/-- Stacking the `p` chunks `chunkSlice X idx` recovers `threadBlockSlice X idx`. -/
theorem blockMatrix_chunkSlice {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ)
    (idx : Fin k) :
    blockMatrix (chunkSlice X idx) = threadBlockSlice X idx := by
  by_cases hb : 0 < b
  · ext r j
    let t : Fin p := ⟨r.val / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, r.isLt])⟩
    let s : Fin b := ⟨r.val % b, Nat.mod_lt _ hb⟩
    have hidx : (⟨t.val * b + s.val, by
        have h1 : t.val * b + s.val < (t.val + 1) * b := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left s.isLt _
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ t.isLt)⟩ : Fin (p * b)) = r := by
      ext; exact div_mul_add_mod_eq r.val b
    conv_lhs => rw [← hidx]
    rw [blockMatrix_apply_block]
    simp only [chunkSlice, Matrix.of_apply]
    congr 1
  · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    subst hb0
    ext r j
    exact Fin.elim0 (by simpa using r)

/-- Gram matrix of `X : Matrix (Fin (k * (p * b))) (Fin n) ℝ` decomposes across the `k`
thread-block slices as `∑ idx : Fin k, (threadBlockSlice X idx)ᵀ * threadBlockSlice X idx`. -/
theorem sum_threadBlockSlice_gram {k p b n : ℕ} (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) :
    ∑ idx : Fin k, (threadBlockSlice X idx)ᵀ * threadBlockSlice X idx = Xᵀ * X := by
  have hblock : blockMatrix (threadBlockSlice X) = X := by
    by_cases hpb : 0 < p * b
    · ext r j
      let idx : Fin k :=
        ⟨r.val / (p * b), Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, r.isLt])⟩
      let s : Fin (p * b) := ⟨r.val % (p * b), Nat.mod_lt _ hpb⟩
      have hidx : (⟨idx.val * (p * b) + s.val, by
          have h1 : idx.val * (p * b) + s.val < (idx.val + 1) * (p * b) := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left s.isLt _
          exact Nat.lt_of_lt_of_le h1
            (Nat.mul_le_mul_right _ idx.isLt)⟩ : Fin (k * (p * b))) = r := by
        ext; exact div_mul_add_mod_eq r.val (p * b)
      conv_lhs => rw [← hidx]
      rw [blockMatrix_apply_block]
      simp only [threadBlockSlice, Matrix.of_apply]
      congr 1
    · have hpb0 : p * b = 0 := Nat.eq_zero_of_not_pos hpb
      have hk0 : k * (p * b) = 0 := by rw [hpb0, Nat.mul_zero]
      ext r j
      exact Fin.elim0 (Fin.cast hk0 r)
  rw [← blockMatrix_gram, hblock]

/-- Stage 1 of Two-Stage Q-less Householder TSQR: each thread block `idx : Fin k` reduces its
`(p * b) × n` row slice to an `n × n` upper-triangular factor `Y_idx`. -/
noncomputable def twoStageTSQRStage1 {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) (idx : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  streamingBlockTSQRR (chunkSlice X idx)

/-- Stage 2 of Two-Stage Q-less Householder TSQR: reduces the `k` stacked `n × n` factors
`Y_0, ..., Y_{k-1}` into the final `n × n` upper-triangular factor `R`. -/
noncomputable def twoStageTSQRR {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  streamingBlockTSQRR (twoStageTSQRStage1 X)

/-- The final two-stage Householder TSQR factor `twoStageTSQRR X` is upper triangular. -/
theorem twoStageTSQRR_isUpperTriangular {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) :
    (twoStageTSQRR X).IsUpperTriangular :=
  streamingBlockTSQRR_isUpperTriangular (twoStageTSQRStage1 X)

/-- Every diagonal entry of `twoStageTSQRR X` is nonnegative. -/
theorem twoStageTSQRR_diag_nonneg {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) (j : Fin n) :
    0 ≤ (twoStageTSQRR X) j j :=
  streamingBlockTSQRR_diag_nonneg (twoStageTSQRStage1 X) j

/-- **Exact Gram preservation of Two-Stage Householder TSQR**:
`(twoStageTSQRR X)ᵀ * twoStageTSQRR X = Xᵀ * X`. -/
theorem twoStageTSQRR_gram {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) :
    (twoStageTSQRR X)ᵀ * twoStageTSQRR X = Xᵀ * X := by
  calc (twoStageTSQRR X)ᵀ * twoStageTSQRR X
      = ∑ idx : Fin k, (twoStageTSQRStage1 X idx)ᵀ * twoStageTSQRStage1 X idx :=
        streamingBlockTSQRR_gram (twoStageTSQRStage1 X)
    _ = ∑ idx : Fin k, ∑ t : Fin p, (chunkSlice X idx t)ᵀ * chunkSlice X idx t := by
        refine Finset.sum_congr rfl fun idx _ ↦ streamingBlockTSQRR_gram (chunkSlice X idx)
    _ = ∑ idx : Fin k, (threadBlockSlice X idx)ᵀ * threadBlockSlice X idx := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [← blockMatrix_gram, blockMatrix_chunkSlice]
    _ = Xᵀ * X := sum_threadBlockSlice_gram X

private def rowPairEquiv {k m : ℕ} (hm : 0 < m) : Fin k × Fin m ≃ Fin (k * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    have h1 : p.1.val * m + p.2.val < (p.1.val + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left p.2.isLt _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ p.1.isLt)⟩
  invFun i :=
    (⟨i.val / m, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, i.isLt])⟩,
     ⟨i.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    ext
    · simp [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.isLt]
    · simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by ext; exact div_mul_add_mod_eq i.val m

private def blockDiagRect {k r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (blocks : Fin k → Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin (k * r)) (Fin (k * c)) ℝ :=
  Matrix.of fun i j ↦
    let pi := (rowPairEquiv hr).symm i
    let pj := (rowPairEquiv hc).symm j
    if pi.1 = pj.1 then blocks pi.1 pi.2 pj.2 else 0

private lemma blockDiagRect_isUnitaryCols {k r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    {blocks : Fin k → Matrix (Fin r) (Fin c) ℝ} (hblocks : ∀ idx, (blocks idx).IsUnitaryCols) :
    (blockDiagRect hr hc blocks).IsUnitaryCols := by
  rw [isUnitaryCols_real_iff]
  ext i j
  let p₁ := (rowPairEquiv hc).symm i
  let p₂ := (rowPairEquiv hc).symm j
  rw [Matrix.mul_apply, ← (rowPairEquiv hr).sum_comp, Fintype.sum_prod_type]
  by_cases hidx : p₁.1 = p₂.1
  · have hij : (i = j) ↔ (p₁.2 = p₂.2) := by
      rw [← (rowPairEquiv hc).symm.injective.eq_iff]
      exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext hidx h⟩
    simp only [Matrix.one_apply, hij]
    rw [Finset.sum_eq_single p₁.1]
    · have hcol := congrFun (congrFun ((isUnitaryCols_real_iff _).mp (hblocks p₁.1)) p₁.2) p₂.2
      simpa [blockDiagRect, p₁, p₂, hidx, Matrix.mul_apply, Matrix.one_apply] using hcol
    · intro idx _ hne
      refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
      simp [blockDiagRect, p₁, hne]
    · intro hmem; exact absurd (Finset.mem_univ p₁.1) hmem
  · have hne_ij : i ≠ j := fun h ↦ hidx (congrArg (fun x ↦ ((rowPairEquiv hc).symm x).1) h)
    simp only [Matrix.one_apply_ne hne_ij]
    refine Finset.sum_eq_zero fun idx _ ↦ Finset.sum_eq_zero fun r₀ _ ↦ ?_
    by_cases h1 : idx = p₁.1
    · simp [blockDiagRect, p₁, p₂, h1, hidx]
    · simp [blockDiagRect, p₁, h1]

/-- **Explicit two-stage orthonormal-column factorization**: when `1 ≤ k` and `n ≤ p * b`,
constructing Stage-1 orthonormal-column factors `Q_{1,idx}` on each thread block and Stage-2
orthonormal-column factor `Q₂` produces `Q = diag(Q_{1,0}, ..., Q_{1,k-1}) * Q₂` with
`Q.IsUnitaryCols` and `X = Q * twoStageTSQRR X`. -/
theorem twoStageTSQRR_exists_isUnitaryCols {k p b n : ℕ}
    (X : Matrix (Fin (k * (p * b))) (Fin n) ℝ) (hk : 1 ≤ k) (hnpb : n ≤ p * b) :
    ∃ Q : Matrix (Fin (k * (p * b))) (Fin n) ℝ,
      Q.IsUnitaryCols ∧ X = Q * twoStageTSQRR X := by
  by_cases hn : 0 < n
  · have hpb : 0 < p * b := Nat.lt_of_lt_of_le hn hnpb
    have hstage1 : ∀ idx : Fin k, ∃ Q₁ : Matrix (Fin (p * b)) (Fin n) ℝ,
        Q₁.IsUnitaryCols ∧ threadBlockSlice X idx = Q₁ * twoStageTSQRStage1 X idx := fun idx ↦ by
      simpa only [blockMatrix_chunkSlice, twoStageTSQRStage1] using
        streamingBlockTSQRR_exists_isUnitaryCols (chunkSlice X idx) hnpb
    choose Q₁ hQ₁_unit hQ₁_eq using hstage1
    have hkn : n ≤ k * n := by simpa using Nat.mul_le_mul_right n hk
    obtain ⟨Q₂, hQ₂_unit, hQ₂_eq⟩ :=
      streamingBlockTSQRR_exists_isUnitaryCols (twoStageTSQRStage1 X) hkn
    let Qdiag := blockDiagRect hpb hn Q₁
    refine ⟨Qdiag * Q₂, (blockDiagRect_isUnitaryCols hpb hn hQ₁_unit).mul hQ₂_unit, ?_⟩
    have hX_stage1 : X = Qdiag * blockMatrix (twoStageTSQRStage1 X) := by
      ext i j
      let p₀ := (rowPairEquiv hpb).symm i
      rw [Matrix.mul_apply, ← (rowPairEquiv hn).sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single p₀.1]
      · have hrow := congrFun (congrFun (hQ₁_eq p₀.1) p₀.2) j
        have hi : X i j = threadBlockSlice X p₀.1 p₀.2 j := by
          have happ := ((rowPairEquiv hpb).apply_symm_apply i).symm
          conv_lhs => rw [happ]
          rfl
        rw [hi, hrow, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hblock_apply : blockMatrix (twoStageTSQRStage1 X) (rowPairEquiv hn (p₀.1, c)) j =
            twoStageTSQRStage1 X p₀.1 c j :=
          blockMatrix_apply_block (twoStageTSQRStage1 X) p₀.1 c j
        simp [Qdiag, blockDiagRect, p₀, hblock_apply]
      · intro idx' _ hne
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [Qdiag, blockDiagRect, p₀, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ p₀.1) hmem
    calc X = Qdiag * blockMatrix (twoStageTSQRStage1 X) := hX_stage1
      _ = Qdiag * (Q₂ * streamingBlockTSQRR (twoStageTSQRStage1 X)) := by rw [hQ₂_eq]
      _ = (Qdiag * Q₂) * twoStageTSQRR X := by rw [Matrix.mul_assoc]; rfl
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    refine ⟨0, ⟨?_, ?_⟩⟩
    · rw [Matrix.isUnitaryCols_iff]; ext i; exact Fin.elim0 i
    · ext i j; exact Fin.elim0 j

/-- **Exact algebraic agreement with Q-less Cholesky-QR2**: whenever `Xᵀ * X` is positive
definite, `twoStageTSQRR X` equals the canonical upper Cholesky factor `(Xᵀ * X).choleskyUpper`. -/
theorem twoStageTSQRR_eq_choleskyUpper {k p b n : ℕ}
    {X : Matrix (Fin (k * (p * b))) (Fin n) ℝ} (hpos : (Xᵀ * X : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    twoStageTSQRR X = hpos.choleskyUpper := by
  have hgram : (twoStageTSQRR X)ᵀ * twoStageTSQRR X = Xᵀ * X := twoStageTSQRR_gram X
  have hunit : IsUnit (twoStageTSQRR X) := hpos.isUnit_of_eq_transpose_mul_self hgram.symm
  have hdiag_pos : ∀ j : Fin n, 0 < (twoStageTSQRR X) j j := fun j ↦ by
    have hne : (twoStageTSQRR X) j j ≠ 0 := by
      have hdet : (twoStageTSQRR X).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      rw [Matrix.det_of_isUpperTriangular (twoStageTSQRR_isUpperTriangular X)] at hdet
      exact (Finset.prod_ne_zero_iff.mp hdet) j (Finset.mem_univ j)
    exact lt_of_le_of_ne (twoStageTSQRR_diag_nonneg X j) hne.symm
  exact hpos.eq_choleskyUpper_of_isUpperTriangular (twoStageTSQRR_isUpperTriangular X)
    hdiag_pos (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hgram)

end TwoStageTSQR

/-! ### 5. Non-Vacuity Witness on an `8 × 2` Tall-Skinny Matrix -/

section Witness

/-- Non-vacuity witness for Two-Stage Q-less Householder TSQR on `k = 2, p = 2, b = 2, n = 2`
(`8 × 2` tall-skinny matrix): `Xᵀ * X = !![25, 10; 10, 13]` is positive definite,
`twoStageTSQRR X = !![5, 2; 0, 3] = (Xᵀ * X).choleskyUpper`, and `X = Q * twoStageTSQRR X` for a
matrix `Q` with orthonormal columns. -/
theorem twoStageTSQRR_witness_fin_eight_two :
    let X : Matrix (Fin (2 * (2 * 2))) (Fin 2) ℝ :=
      !![3, 2; 0, 2; 0, 0; 0, 2; 4, 1; 0, 0; 0, 0; 0, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![5, 2; 0, 3]
    ∃ (hpos : (Xᵀ * X : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
      (Q : Matrix (Fin (2 * (2 * 2))) (Fin 2) ℝ),
      Q.IsUnitaryCols ∧ X = Q * twoStageTSQRR X ∧
      twoStageTSQRR X = R ∧ twoStageTSQRR X = hpos.choleskyUpper := by
  dsimp only
  let X : Matrix (Fin (2 * (2 * 2))) (Fin 2) ℝ :=
    !![3, 2; 0, 2; 0, 0; 0, 2; 4, 1; 0, 0; 0, 0; 0, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![5, 2; 0, 3]
  have hgram : Xᵀ * X = Rᵀ * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, R, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two] <;> norm_num
  have hRtri : R.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [R]
  have hRpos : ∀ j : Fin 2, 0 < R j j := fun j ↦ by
    fin_cases j <;> norm_num [R]
  have hpos : (Xᵀ * X : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [hgram]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      (hRtri.isUnit_of_diag_ne_zero fun j ↦ (hRpos j).ne')
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same hinj
  obtain ⟨Q, hQ, hXQ⟩ := twoStageTSQRR_exists_isUnitaryCols X (by decide) (by decide)
  have hchol : twoStageTSQRR X = hpos.choleskyUpper := twoStageTSQRR_eq_choleskyUpper hpos
  have hRchol : R = hpos.choleskyUpper :=
    hpos.eq_choleskyUpper_of_isUpperTriangular hRtri hRpos
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hgram.symm)
  exact ⟨hpos, Q, hQ, hXQ, hchol.trans hRchol.symm, hchol⟩

end Witness

end Papers.arxiv_2603_20889

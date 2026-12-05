module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2602_07175.Basic
public import Papers.arxiv_2602_07175.Transforms

/-!
# Matrix Groups of Weighted $7_{\lambda_w, \mu}$-Matrices and Group Actions on $\mathrm{WRM}(n)$

This module formalizes Section 2 of Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`):
the multiplicative structure and explicit inverses of lower-triangular weighted
$7_{\lambda_w, \mu}$-matrices $P_{\lambda_w, \mu}^{[0, v, w]}$ and their transposes, the matrix
groups $\mathsf{F}$ and $\mathsf{F}^t$, the left and right multiplication identities on weighted
recurrence matrices $P_{\alpha, \beta}^{[x, y, z]}$, and the resulting group actions on the family
$\mathrm{WRM}(n)$.

Ring-level multiplication identities are proved over an arbitrary commutative ring `R`, while
inverses, matrix groups, and group actions are developed over an arbitrary field `K` in
`namespace Papers.arxiv_2602_07175` so that all results specialize directly to `ℂ` with zero
extra typeclass assumptions.

## Main declarations

- **Products and inverses of weighted $7_{\lambda_w, \mu}$-matrices**:
  - `binomTransform_geomSeq`: action of `binomTransform` on a geometric sequence `geomSeq`.
  - `weightedRecMatrix_seven_geom_mul` and `weightedRecMatrix_seven_geom_transpose_mul`: product
    laws for $P_{\lambda_w, \mu}^{[0, v, w]}$ and $(P_{\lambda_w, \mu}^{[0, v, w]})^t$ over any
    commutative ring.
  - `weightedRecMatrix_seven_geom_mul_inv_param`, `weightedRecMatrix_seven_geom_inv_param_mul`,
    `weightedRecMatrix_seven_geom_inv`, and `isUnit_weightedRecMatrix_seven_geom`: explicit
    two-sided inverse
    $(P_{\lambda_w, \mu}^{[0, v, w]})^{-1} = P_{\lambda_{-w v^{-1}}, \mu}^{[0, v^{-1}, -w v^{-1}]}$
    and invertibility when $v \neq 0$ over a field.
- **Matrix groups $\mathsf{F}$ and $\mathsf{F}^t$**:
  - `sevenGroupSet` and `sevenTransposeGroupSet`: the matrix sets $\mathsf{F}$ and
    $\mathsf{F}^t$, together with membership, closure, and unit lemmas
    (`one_mem_sevenGroupSet`, `mul_mem_sevenGroupSet`, `inv_mem_sevenGroupSet`,
    `isUnit_of_mem_sevenGroupSet`, `mem_sevenTransposeGroupSet_iff`, and transpose counterparts).
  - `sevenSubmonoid`, `sevenTransposeSubmonoid`, `instGroupSevenGroupSet`,
    `instGroupSevenTransposeGroupSet`, `sevenGLSubgroup`, `sevenTransposeGLSubgroup`, and
    `sevenGroupTransposeMulEquiv`: submonoid, `Group`, general-linear `Subgroup`, and
    opposite-transpose `MulEquiv` structures for $\mathsf{F}$ and $\mathsf{F}^t$.
- **Left and right multiplication identities**:
  - `weightedRecMatrix_seven_geom_mul_weightedRecMatrix`:
    $P_{\lambda_w, \mu}^{[0, v, w]} \cdot P_{\alpha, \beta}^{[x, y, z]} =
    P_{\eta, \beta}^{[x, v y - w x, v z + w]}$ with $\eta = \mathrm{binomTransform}(v, w, \alpha)$.
  - `weightedRecMatrix_mul_seven_geom_transpose`:
    $P_{\alpha, \beta}^{[x, y, z]} \cdot (P_{\lambda_w, \mu}^{[0, v, w]})^t =
    P_{\alpha, \eta}^{[v x + w, v y - w z, z]}$ with $\eta = \mathrm{binomTransform}(v, w, \beta)$.
- **Group actions on $\mathrm{WRM}(n)$**:
  - `mul_mem_wrmSet_of_mem_sevenGroupSet` and `mul_mem_wrmSet_of_mem_sevenTransposeGroupSet`:
    closure of $\mathrm{WRM}(n)$ under left multiplication by $\mathsf{F}$ and right
    multiplication by $\mathsf{F}^t$.
  - `instMulActionSevenGroupSetWrmSet`: canonical left-multiplication `MulAction` of $\mathsf{F}$
    on $\mathrm{WRM}(n)$.
  - `weightedRecMatrix_seven_geom_inv_mul_weightedRecMatrix`, `sevenInvAct`, `sevenInvAct_one`,
    `sevenInvAct_mul`, and `instMulActionMulOppositeSevenGroupSetWrmSet`: explicit inverse-left
    right action $M^g = g^{-1} M$ of $\mathsf{F}$ on $\mathrm{WRM}(n)$.
  - `instMulActionMulOppositeSevenTransposeGroupSetWrmSet`, `sevenTransposeRightAct`,
    `sevenTransposeRightAct_one`, and `sevenTransposeRightAct_mul`: right-multiplication action
    $M^h = M h$ of $\mathsf{F}^t$ on $\mathrm{WRM}(n)$.

## Source correspondence

- Section 2 (`Factorizations_of_Matrices.tex`, lines 104–117):
  - `\label{lm1}` and `\label{eq-0}` (lines 104–117):
    `weightedRecMatrix_seven_geom_mul`, `weightedRecMatrix_seven_geom_transpose_mul`,
    `weightedRecMatrix_seven_geom_inv`, `sevenGroupSet`, `sevenTransposeGroupSet`,
    `instGroupSevenGroupSet`, `instGroupSevenTransposeGroupSet`, `sevenGLSubgroup`,
    `sevenTransposeGLSubgroup`, `sevenGroupTransposeMulEquiv`.
- Section 2 (`Factorizations_of_Matrices.tex`, lines 123–190):
  - `\label{pro1}` and `\label{eq1}` (lines 123–190):
    `weightedRecMatrix_seven_geom_mul_weightedRecMatrix`,
    `mul_mem_wrmSet_of_mem_sevenGroupSet`, `instMulActionSevenGroupSetWrmSet`,
    `weightedRecMatrix_seven_geom_inv_mul_weightedRecMatrix`, `sevenInvAct`, `sevenInvAct_one`,
    `sevenInvAct_mul`.
- Section 2 (`Factorizations_of_Matrices.tex`, lines 193–213):
  - `\label{pro2}` and `\label{eq7}` (lines 193–213):
    `weightedRecMatrix_mul_seven_geom_transpose`, `mul_mem_wrmSet_of_mem_sevenTransposeGroupSet`,
    `instMulActionMulOppositeSevenTransposeGroupSetWrmSet`, `sevenTransposeRightAct`,
    `sevenTransposeRightAct_one`, `sevenTransposeRightAct_mul`.

## Formalization Notes

- In the intermediate display on lines 172–173 of the proof of `\label{pro1}`, the boundary term
  resulting from separating $k = 0$ in $\sum_{k=0}^{n-1} w A_{i-1, k} B_{k, j}$ is printed as
  $A_{i-1, 0} A_{0, j}$ and $A_{i, 0} A_{0, j}$ instead of
  $w A_{i-1, 0} B_{0, j} = A_{i, 0} B_{0, j}$; the subsequent line
  $\sum_{k=0}^{n-1} A_{i, k} B_{k, j} = (AB)_{i, j}$ and the statement of `\label{eq1}` are
  unaffected.
-/

public section

namespace Papers.arxiv_2602_07175

open Matrix

/-! ### 1. Products and inverses of weighted $7_{\lambda_w, \mu}$-matrices -/

section InfiniteMulHelper

variable {R : Type*} [CommRing R]

private lemma seven_geom_mul_infinite_eq (v w x y z : R) {α β : ℕ → R} (hαβ : α 0 = β 0) :
    Matrix.of (fun i j ↦
      ∑ k ∈ Finset.range (i + 1),
        weightedRecInfinite 0 v w (geomSeq w) unitSeq i k *
          weightedRecInfinite x y z α β k j) =
      weightedRecInfinite x (v * y - w * x) (v * z + w) (binomTransform v w α) β := by
  let A := weightedRecInfinite 0 v w (geomSeq w) unitSeq
  let B := weightedRecInfinite x y z α β
  let F : ℕ → ℕ → R := fun i j ↦ ∑ k ∈ Finset.range (i + 1), A i k * B k j
  let G : ℕ → ℕ → R := fun i j ↦ ∑ k ∈ Finset.range (i + 1), A i k * B (k + 1) j
  have hA_gt (i : ℕ) : A i (i + 1) = 0 := by
    dsimp only [A]
    rw [weightedRecInfinite_seven_geom_apply, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hrow_all (j : ℕ) : F 0 j = β j := by
    dsimp only [F, A, B]
    rw [Finset.sum_range_one, weightedRecInfinite_zero_col, geomSeq_zero_apply, one_mul,
      weightedRecInfinite_zero_row hαβ]
  have hF_step (i m : ℕ) : F (i + 1) m = v * G i m + w * F i m := by
    dsimp only [F, G]
    rw [Finset.sum_range_succ']
    have hsum :
        ∑ k ∈ Finset.range (i + 1), A (i + 1) (k + 1) * B (k + 1) m =
          ∑ k ∈ Finset.range (i + 1),
            (v * (A i k * B (k + 1) m) + w * (A i (k + 1) * B (k + 1) m)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [A]
      rw [weightedRecInfinite_succ_succ]
      ring
    have h0 : A (i + 1) 0 * B 0 m = w * (A i 0 * B 0 m) := by
      dsimp only [A]
      rw [weightedRecInfinite_zero_col, weightedRecInfinite_zero_col, geomSeq_apply, geomSeq_apply]
      ring
    have hw :
        (∑ k ∈ Finset.range (i + 1), A i (k + 1) * B (k + 1) m) + A i 0 * B 0 m =
          ∑ k ∈ Finset.range (i + 1), A i k * B k m := by
      rw [← Finset.sum_range_succ' (fun k ↦ A i k * B k m) (i + 1),
        Finset.sum_range_succ, hA_gt i, zero_mul, add_zero]
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
      add_assoc, ← mul_add, hw]
  have hG_step (i j : ℕ) : G i (j + 1) = x * G i j + y * F i j + z * F i (j + 1) := by
    dsimp only [F, G]
    have hsum :
        ∑ k ∈ Finset.range (i + 1), A i k * B (k + 1) (j + 1) =
          ∑ k ∈ Finset.range (i + 1),
            ((x * (A i k * B (k + 1) j) + y * (A i k * B k j)) + z * (A i k * B k (j + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [B]
      rw [weightedRecInfinite_succ_succ]
      ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  refine eq_weightedRecInfinite_of_rec (fun i ↦ ?_) (fun j ↦ ?_) (fun i j ↦ ?_)
  · simp only [of_apply, weightedRecInfinite_seven_geom_apply,
      weightedRecInfinite_zero_col, binomTransform_apply]
  · simpa only [of_apply] using hrow_all (j + 1)
  · simp only [of_apply]
    change F (i + 1) (j + 1) =
      x * F (i + 1) j + (v * y - w * x) * F i j + (v * z + w) * F i (j + 1)
    rw [hF_step i (j + 1), hF_step i j, hG_step i j]
    ring

private lemma seven_geom_mul_matrix_eq (n : ℕ) (v w x y z : R) {α β : ℕ → R} (hαβ : α 0 = β 0) :
    weightedRecMatrix n 0 v w (geomSeq w) unitSeq * weightedRecMatrix n x y z α β =
      weightedRecMatrix n x (v * y - w * x) (v * z + w) (binomTransform v w α) β := by
  ext i j
  rw [Matrix.mul_apply, weightedRecMatrix_apply]
  simp only [weightedRecMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ weightedRecInfinite 0 v w (geomSeq w) unitSeq i.1 k *
      weightedRecInfinite x y z α β k j.1) n]
  have hsub :
      ∑ k ∈ Finset.range n,
          weightedRecInfinite 0 v w (geomSeq w) unitSeq i.1 k *
            weightedRecInfinite x y z α β k j.1 =
        ∑ k ∈ Finset.range (i.1 + 1),
          weightedRecInfinite 0 v w (geomSeq w) unitSeq i.1 k *
            weightedRecInfinite x y z α β k j.1 := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.2)) fun k _ hk ↦ ?_).symm
    have hik : i.1 < k := by
      rw [Finset.mem_range, not_lt] at hk
      omega
    rw [weightedRecInfinite_seven_geom_apply, Nat.choose_eq_zero_of_lt hik]
    simp
  rw [hsub]
  exact congr_fun₂ (seven_geom_mul_infinite_eq v w x y z hαβ) i.1 j.1

end InfiniteMulHelper

section SevenGeomMul

variable {R : Type*} [CommRing R]

/-- The forward binomial sequence transform with parameters `(v, w)` maps `geomSeq z` to
`geomSeq (v * z + w)`. -/
@[simp]
theorem binomTransform_geomSeq (v w z : R) :
    binomTransform v w (geomSeq z) = geomSeq (v * z + w) := by
  ext i
  rw [binomTransform_apply, geomSeq_apply, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [geomSeq_apply, mul_pow]
  ring

/-- Product formula for $n \times n$ weighted $7_{\lambda_w, \mu}$-matrices:
$P_{\lambda_w, \mu}^{[0, v, w]} \cdot P_{\lambda_z, \mu}^{[0, y, z]} =
P_{\lambda_{v z + w}, \mu}^{[0, v y, v z + w]}$. -/
theorem weightedRecMatrix_seven_geom_mul (n : ℕ) (v w y z : R) :
    weightedRecMatrix n 0 v w (geomSeq w) unitSeq *
      weightedRecMatrix n 0 y z (geomSeq z) unitSeq =
    weightedRecMatrix n 0 (v * y) (v * z + w) (geomSeq (v * z + w)) unitSeq := by
  have h := seven_geom_mul_matrix_eq n v w 0 y z (by simp : geomSeq z 0 = unitSeq 0)
  rwa [mul_zero, sub_zero, binomTransform_geomSeq] at h

/-- Product formula for transposed $n \times n$ weighted $7_{\lambda_w, \mu}$-matrices:
$(P_{\lambda_w, \mu}^{[0, v, w]})^t \cdot (P_{\lambda_z, \mu}^{[0, y, z]})^t =
(P_{\lambda_{y w + z}, \mu}^{[0, y v, y w + z]})^t$. -/
theorem weightedRecMatrix_seven_geom_transpose_mul (n : ℕ) (v w y z : R) :
    (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)ᵀ *
      (weightedRecMatrix n 0 y z (geomSeq z) unitSeq)ᵀ =
    (weightedRecMatrix n 0 (y * v) (y * w + z) (geomSeq (y * w + z)) unitSeq)ᵀ := by
  rw [← transpose_mul, weightedRecMatrix_seven_geom_mul]

end SevenGeomMul

section SevenGeomInv

variable {K : Type*} [Field K]

/-- Right-inverse identity $P_{\lambda_w, \mu}^{[0, v, w]} \cdot
P_{\lambda_{-w v^{-1}}, \mu}^{[0, v^{-1}, -w v^{-1}]} = I_n$ when `v ≠ 0`. -/
theorem weightedRecMatrix_seven_geom_mul_inv_param (n : ℕ) {v : K} (hv : v ≠ 0) (w : K) :
    weightedRecMatrix n 0 v w (geomSeq w) unitSeq *
      weightedRecMatrix n 0 v⁻¹ (-w * v⁻¹) (geomSeq (-w * v⁻¹)) unitSeq = 1 := by
  rw [weightedRecMatrix_seven_geom_mul]
  have h1 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  have h2 : v * (-w * v⁻¹) + w = 0 := by
    calc
      v * (-w * v⁻¹) + w = -(w * (v * v⁻¹)) + w := by ring
      _ = 0 := by rw [h1]; ring
  rw [h1, h2, weightedRecMatrix_seven_one_zero]

/-- Left-inverse identity $P_{\lambda_{-w v^{-1}}, \mu}^{[0, v^{-1}, -w v^{-1}]} \cdot
P_{\lambda_w, \mu}^{[0, v, w]} = I_n$ when `v ≠ 0`. -/
theorem weightedRecMatrix_seven_geom_inv_param_mul (n : ℕ) {v : K} (hv : v ≠ 0) (w : K) :
    weightedRecMatrix n 0 v⁻¹ (-w * v⁻¹) (geomSeq (-w * v⁻¹)) unitSeq *
      weightedRecMatrix n 0 v w (geomSeq w) unitSeq = 1 := by
  rw [weightedRecMatrix_seven_geom_mul]
  have h1 : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  have h2 : v⁻¹ * w + -w * v⁻¹ = 0 := by ring
  rw [h1, h2, weightedRecMatrix_seven_one_zero]

/-- Explicit matrix inverse $(P_{\lambda_w, \mu}^{[0, v, w]})^{-1} =
P_{\lambda_{-w v^{-1}}, \mu}^{[0, v^{-1}, -w v^{-1}]}$ when `v ≠ 0`. -/
theorem weightedRecMatrix_seven_geom_inv (n : ℕ) {v : K} (hv : v ≠ 0) (w : K) :
    (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)⁻¹ =
      weightedRecMatrix n 0 v⁻¹ (-w * v⁻¹) (geomSeq (-w * v⁻¹)) unitSeq :=
  inv_eq_right_inv (weightedRecMatrix_seven_geom_mul_inv_param n hv w)

/-- Every $n \times n$ weighted $7_{\lambda_w, \mu}$-matrix $P_{\lambda_w, \mu}^{[0, v, w]}$ with
`v ≠ 0` is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_weightedRecMatrix_seven_geom (n : ℕ) {v : K} (hv : v ≠ 0) (w : K) :
    IsUnit (weightedRecMatrix n 0 v w (geomSeq w) unitSeq) :=
  ⟨⟨weightedRecMatrix n 0 v w (geomSeq w) unitSeq,
    weightedRecMatrix n 0 v⁻¹ (-w * v⁻¹) (geomSeq (-w * v⁻¹)) unitSeq,
    weightedRecMatrix_seven_geom_mul_inv_param n hv w,
    weightedRecMatrix_seven_geom_inv_param_mul n hv w⟩, rfl⟩

end SevenGeomInv

/-! ### 2. Matrix groups $\mathsf{F}$ and $\mathsf{F}^t$ -/

section SevenGroups

variable {K : Type*} [Field K]

variable (K) in
/-- The set $\mathsf{F}$ of $n \times n$ weighted $7_{\lambda_w, \mu}$-matrices
$P_{\lambda_w, \mu}^{[0, v, w]}$ over a field `K` with `v ≠ 0`. -/
def sevenGroupSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) K) :=
  {A | ∃ v w : K, v ≠ 0 ∧ A = weightedRecMatrix n 0 v w (geomSeq w) unitSeq}

variable (K) in
/-- Definitional expansion of `sevenGroupSet`. -/
theorem sevenGroupSet_def (n : ℕ) :
    sevenGroupSet K n =
      {A | ∃ v w : K, v ≠ 0 ∧ A = weightedRecMatrix n 0 v w (geomSeq w) unitSeq} := by
  rfl

@[simp, grind =]
theorem mem_sevenGroupSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) K} :
    A ∈ sevenGroupSet K n ↔
      ∃ v w : K, v ≠ 0 ∧ A = weightedRecMatrix n 0 v w (geomSeq w) unitSeq := by
  rfl

/-- Every $P_{\lambda_w, \mu}^{[0, v, w]}$ with `v ≠ 0` belongs to `sevenGroupSet K n`. -/
theorem weightedRecMatrix_seven_geom_mem_sevenGroupSet {n : ℕ} {v : K} (hv : v ≠ 0) (w : K) :
    weightedRecMatrix n 0 v w (geomSeq w) unitSeq ∈ sevenGroupSet K n :=
  ⟨v, w, hv, rfl⟩

/-- The $n \times n$ identity matrix belongs to `sevenGroupSet K n`. -/
theorem one_mem_sevenGroupSet (n : ℕ) : (1 : Matrix (Fin n) (Fin n) K) ∈ sevenGroupSet K n :=
  ⟨1, 0, one_ne_zero, (weightedRecMatrix_seven_one_zero n).symm⟩

/-- `sevenGroupSet K n` is closed under matrix multiplication. -/
theorem mul_mem_sevenGroupSet {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) (hB : B ∈ sevenGroupSet K n) :
    A * B ∈ sevenGroupSet K n := by
  rcases hA with ⟨v, w, hv, rfl⟩
  rcases hB with ⟨y, z, hy, rfl⟩
  rw [weightedRecMatrix_seven_geom_mul]
  exact ⟨v * y, v * z + w, mul_ne_zero hv hy, rfl⟩

/-- `sevenGroupSet K n` is closed under matrix inversion. -/
theorem inv_mem_sevenGroupSet {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) :
    A⁻¹ ∈ sevenGroupSet K n := by
  rcases hA with ⟨v, w, hv, rfl⟩
  rw [weightedRecMatrix_seven_geom_inv n hv w]
  exact ⟨v⁻¹, -w * v⁻¹, inv_ne_zero hv, rfl⟩

/-- Every matrix in `sevenGroupSet K n` is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_of_mem_sevenGroupSet {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) :
    IsUnit A := by
  rcases hA with ⟨v, w, hv, rfl⟩
  exact isUnit_weightedRecMatrix_seven_geom n hv w

/-- Right-inverse cancellation for any matrix in `sevenGroupSet K n`. -/
theorem mul_inv_of_mem_sevenGroupSet {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) :
    A * A⁻¹ = 1 := by
  rcases hA with ⟨v, w, hv, rfl⟩
  rw [weightedRecMatrix_seven_geom_inv n hv w]
  exact weightedRecMatrix_seven_geom_mul_inv_param n hv w

/-- Left-inverse cancellation for any matrix in `sevenGroupSet K n`. -/
theorem inv_mul_of_mem_sevenGroupSet {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) :
    A⁻¹ * A = 1 := by
  rcases hA with ⟨v, w, hv, rfl⟩
  rw [weightedRecMatrix_seven_geom_inv n hv w]
  exact weightedRecMatrix_seven_geom_inv_param_mul n hv w

/-- Every matrix in `sevenGroupSet K n` belongs to `wrmSet K n`. -/
theorem subset_wrmSet_sevenGroupSet (n : ℕ) : sevenGroupSet K n ⊆ wrmSet K n := by
  rintro _ ⟨v, w, -, rfl⟩
  exact weightedRecMatrix_mem_wrmSet 0 v w (by simp)

variable (K) in
/-- The set $\mathsf{F}^t = \{A^t \mid A \in \mathsf{F}\}$ of transposed weighted
$7_{\lambda_w, \mu}$-matrices over a field `K`. -/
def sevenTransposeGroupSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) K) :=
  {B | ∃ A ∈ sevenGroupSet K n, B = Aᵀ}

variable (K) in
/-- Definitional expansion of `sevenTransposeGroupSet`. -/
theorem sevenTransposeGroupSet_def (n : ℕ) :
    sevenTransposeGroupSet K n = {B | ∃ A ∈ sevenGroupSet K n, B = Aᵀ} := by
  rfl

@[simp, grind =]
theorem mem_sevenTransposeGroupSet_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) K} :
    B ∈ sevenTransposeGroupSet K n ↔ Bᵀ ∈ sevenGroupSet K n := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    simpa using hA
  · intro hB
    exact ⟨Bᵀ, hB, (transpose_transpose B).symm⟩

/-- Parametric characterization of membership in `sevenTransposeGroupSet K n`. -/
theorem mem_sevenTransposeGroupSet_iff_exists {n : ℕ} {B : Matrix (Fin n) (Fin n) K} :
    B ∈ sevenTransposeGroupSet K n ↔
      ∃ v w : K, v ≠ 0 ∧ B = (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)ᵀ := by
  rw [mem_sevenTransposeGroupSet_iff, mem_sevenGroupSet_iff]
  constructor
  · rintro ⟨v, w, hv, hB⟩
    exact ⟨v, w, hv, by rw [← transpose_transpose B, hB]⟩
  · rintro ⟨v, w, hv, rfl⟩
    exact ⟨v, w, hv, transpose_transpose _⟩

/-- Transposing an element of `sevenGroupSet K n` yields an element of
`sevenTransposeGroupSet K n`. -/
theorem transpose_mem_sevenTransposeGroupSet {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) :
    Aᵀ ∈ sevenTransposeGroupSet K n :=
  ⟨A, hA, rfl⟩

/-- Transposing an element of `sevenTransposeGroupSet K n` yields an element of
`sevenGroupSet K n`. -/
theorem transpose_mem_sevenGroupSet {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ sevenTransposeGroupSet K n) :
    Bᵀ ∈ sevenGroupSet K n :=
  mem_sevenTransposeGroupSet_iff.mp hB

/-- Every transposed matrix $(P_{\lambda_w, \mu}^{[0, v, w]})^t$ with `v ≠ 0` belongs to
`sevenTransposeGroupSet K n`. -/
theorem weightedRecMatrix_seven_geom_transpose_mem_sevenTransposeGroupSet {n : ℕ} {v : K}
    (hv : v ≠ 0) (w : K) :
    (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)ᵀ ∈ sevenTransposeGroupSet K n :=
  transpose_mem_sevenTransposeGroupSet (weightedRecMatrix_seven_geom_mem_sevenGroupSet hv w)

/-- The $n \times n$ identity matrix belongs to `sevenTransposeGroupSet K n`. -/
theorem one_mem_sevenTransposeGroupSet (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ sevenTransposeGroupSet K n :=
  ⟨1, one_mem_sevenGroupSet n, transpose_one.symm⟩

/-- `sevenTransposeGroupSet K n` is closed under matrix multiplication. -/
theorem mul_mem_sevenTransposeGroupSet {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenTransposeGroupSet K n) (hB : B ∈ sevenTransposeGroupSet K n) :
    A * B ∈ sevenTransposeGroupSet K n := by
  rw [mem_sevenTransposeGroupSet_iff, transpose_mul]
  exact mul_mem_sevenGroupSet (transpose_mem_sevenGroupSet hB) (transpose_mem_sevenGroupSet hA)

/-- `sevenTransposeGroupSet K n` is closed under matrix inversion. -/
theorem inv_mem_sevenTransposeGroupSet {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ sevenTransposeGroupSet K n) :
    B⁻¹ ∈ sevenTransposeGroupSet K n := by
  rw [mem_sevenTransposeGroupSet_iff, transpose_nonsing_inv]
  exact inv_mem_sevenGroupSet (transpose_mem_sevenGroupSet hB)

/-- Right-inverse cancellation for any matrix in `sevenTransposeGroupSet K n`. -/
theorem mul_inv_of_mem_sevenTransposeGroupSet {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ sevenTransposeGroupSet K n) :
    B * B⁻¹ = 1 := by
  apply transpose_injective
  rw [transpose_mul, transpose_nonsing_inv, transpose_one]
  exact inv_mul_of_mem_sevenGroupSet (transpose_mem_sevenGroupSet hB)

/-- Left-inverse cancellation for any matrix in `sevenTransposeGroupSet K n`. -/
theorem inv_mul_of_mem_sevenTransposeGroupSet {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ sevenTransposeGroupSet K n) :
    B⁻¹ * B = 1 := by
  apply transpose_injective
  rw [transpose_mul, transpose_nonsing_inv, transpose_one]
  exact mul_inv_of_mem_sevenGroupSet (transpose_mem_sevenGroupSet hB)

/-- Every matrix in `sevenTransposeGroupSet K n` is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_of_mem_sevenTransposeGroupSet {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ sevenTransposeGroupSet K n) :
    IsUnit B :=
  ⟨⟨B, B⁻¹, mul_inv_of_mem_sevenTransposeGroupSet hB,
    inv_mul_of_mem_sevenTransposeGroupSet hB⟩, rfl⟩

/-- Every matrix in `sevenTransposeGroupSet K n` belongs to `wrmSet K n`. -/
theorem subset_wrmSet_sevenTransposeGroupSet (n : ℕ) :
    sevenTransposeGroupSet K n ⊆ wrmSet K n := by
  rintro _ ⟨A, hA, rfl⟩
  exact transpose_mem_wrmSet (subset_wrmSet_sevenGroupSet n hA)

variable (K) in
/-- Multiplicative submonoid of `Matrix (Fin n) (Fin n) K` with carrier
`sevenGroupSet K n`. -/
def sevenSubmonoid (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) K) where
  carrier := sevenGroupSet K n
  one_mem' := one_mem_sevenGroupSet n
  mul_mem' := mul_mem_sevenGroupSet

@[simp]
theorem coe_sevenSubmonoid (n : ℕ) :
    (sevenSubmonoid K n : Set (Matrix (Fin n) (Fin n) K)) = sevenGroupSet K n := by
  rfl

@[simp, grind =]
theorem mem_sevenSubmonoid_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) K} :
    A ∈ sevenSubmonoid K n ↔ A ∈ sevenGroupSet K n := by
  rfl

variable (K) in
/-- Multiplicative submonoid of `Matrix (Fin n) (Fin n) K` with carrier
`sevenTransposeGroupSet K n`. -/
def sevenTransposeSubmonoid (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) K) where
  carrier := sevenTransposeGroupSet K n
  one_mem' := one_mem_sevenTransposeGroupSet n
  mul_mem' := mul_mem_sevenTransposeGroupSet

@[simp]
theorem coe_sevenTransposeSubmonoid (n : ℕ) :
    (sevenTransposeSubmonoid K n : Set (Matrix (Fin n) (Fin n) K)) =
      sevenTransposeGroupSet K n := by
  rfl

@[simp, grind =]
theorem mem_sevenTransposeSubmonoid_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) K} :
    B ∈ sevenTransposeSubmonoid K n ↔ B ∈ sevenTransposeGroupSet K n := by
  rfl

variable (K) in
/-- Group structure on `↥(sevenGroupSet K n)` ($\mathsf{F}$) under matrix multiplication. -/
noncomputable instance instGroupSevenGroupSet (n : ℕ) : Group ↥(sevenGroupSet K n) where
  one := ⟨1, one_mem_sevenGroupSet n⟩
  mul g h := ⟨g.1 * h.1, mul_mem_sevenGroupSet g.2 h.2⟩
  inv g := ⟨(g.1)⁻¹, inv_mem_sevenGroupSet g.2⟩
  div g h := ⟨g.1 * (h.1)⁻¹, mul_mem_sevenGroupSet g.2 (inv_mem_sevenGroupSet h.2)⟩
  div_eq_mul_inv _ _ := rfl
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel g := Subtype.ext (inv_mul_of_mem_sevenGroupSet g.2)

namespace sevenGroupSet

@[simp, norm_cast]
theorem val_one {n : ℕ} : ((1 : ↥(sevenGroupSet K n)) : Matrix (Fin n) (Fin n) K) = 1 := by
  rfl

@[simp, norm_cast]
theorem val_mul {n : ℕ} (g h : ↥(sevenGroupSet K n)) :
    ((g * h : ↥(sevenGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 * h.1 := by
  rfl

@[simp, norm_cast]
theorem val_inv {n : ℕ} (g : ↥(sevenGroupSet K n)) :
    ((g⁻¹ : ↥(sevenGroupSet K n)) : Matrix (Fin n) (Fin n) K) = (g.1)⁻¹ := by
  rfl

@[simp, norm_cast]
theorem val_div {n : ℕ} (g h : ↥(sevenGroupSet K n)) :
    ((g / h : ↥(sevenGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 * (h.1)⁻¹ := by
  rfl

@[simp, norm_cast]
theorem val_pow {n : ℕ} (g : ↥(sevenGroupSet K n)) (m : ℕ) :
    ((g ^ m : ↥(sevenGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, val_mul, ih]

end sevenGroupSet

variable (K) in
/-- Group structure on `↥(sevenTransposeGroupSet K n)` ($\mathsf{F}^t$) under matrix
multiplication. -/
noncomputable instance instGroupSevenTransposeGroupSet (n : ℕ) :
    Group ↥(sevenTransposeGroupSet K n) where
  one := ⟨1, one_mem_sevenTransposeGroupSet n⟩
  mul g h := ⟨g.1 * h.1, mul_mem_sevenTransposeGroupSet g.2 h.2⟩
  inv g := ⟨(g.1)⁻¹, inv_mem_sevenTransposeGroupSet g.2⟩
  div g h :=
    ⟨g.1 * (h.1)⁻¹, mul_mem_sevenTransposeGroupSet g.2 (inv_mem_sevenTransposeGroupSet h.2)⟩
  div_eq_mul_inv _ _ := rfl
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel g := Subtype.ext (inv_mul_of_mem_sevenTransposeGroupSet g.2)

namespace sevenTransposeGroupSet

@[simp, norm_cast]
theorem val_one {n : ℕ} :
    ((1 : ↥(sevenTransposeGroupSet K n)) : Matrix (Fin n) (Fin n) K) = 1 := by
  rfl

@[simp, norm_cast]
theorem val_mul {n : ℕ} (g h : ↥(sevenTransposeGroupSet K n)) :
    ((g * h : ↥(sevenTransposeGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 * h.1 := by
  rfl

@[simp, norm_cast]
theorem val_inv {n : ℕ} (g : ↥(sevenTransposeGroupSet K n)) :
    ((g⁻¹ : ↥(sevenTransposeGroupSet K n)) : Matrix (Fin n) (Fin n) K) = (g.1)⁻¹ := by
  rfl

@[simp, norm_cast]
theorem val_div {n : ℕ} (g h : ↥(sevenTransposeGroupSet K n)) :
    ((g / h : ↥(sevenTransposeGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 * (h.1)⁻¹ := by
  rfl

@[simp, norm_cast]
theorem val_pow {n : ℕ} (g : ↥(sevenTransposeGroupSet K n)) (m : ℕ) :
    ((g ^ m : ↥(sevenTransposeGroupSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, val_mul, ih]

end sevenTransposeGroupSet

variable (K) in
/-- Subgroup of `Matrix.GeneralLinearGroup (Fin n) K` consisting of units whose underlying matrix
belongs to `sevenGroupSet K n`. -/
def sevenGLSubgroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) K) ∈ sevenGroupSet K n}
  one_mem' := by simpa using one_mem_sevenGroupSet n
  mul_mem' ha hb := by simpa using mul_mem_sevenGroupSet ha hb
  inv_mem' ha := by
    simp only [Set.mem_ofPred_eq, coe_units_inv]
    exact inv_mem_sevenGroupSet ha

@[simp, grind =]
theorem mem_sevenGLSubgroup_iff {n : ℕ} {u : Matrix.GeneralLinearGroup (Fin n) K} :
    u ∈ sevenGLSubgroup K n ↔ (u : Matrix (Fin n) (Fin n) K) ∈ sevenGroupSet K n := by
  rfl

variable (K) in
/-- Subgroup of `Matrix.GeneralLinearGroup (Fin n) K` consisting of units whose underlying matrix
belongs to `sevenTransposeGroupSet K n`. -/
def sevenTransposeGLSubgroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) K) ∈ sevenTransposeGroupSet K n}
  one_mem' := by simpa using one_mem_sevenTransposeGroupSet n
  mul_mem' ha hb := by simpa using mul_mem_sevenTransposeGroupSet ha hb
  inv_mem' ha := by
    simp only [Set.mem_ofPred_eq, coe_units_inv]
    exact inv_mem_sevenTransposeGroupSet ha

@[simp, grind =]
theorem mem_sevenTransposeGLSubgroup_iff {n : ℕ} {u : Matrix.GeneralLinearGroup (Fin n) K} :
    u ∈ sevenTransposeGLSubgroup K n ↔
      (u : Matrix (Fin n) (Fin n) K) ∈ sevenTransposeGroupSet K n := by
  rfl

variable (K) in
/-- Multiplicative equivalence `(↥(sevenGroupSet K n))ᵐᵒᵖ ≃* ↥(sevenTransposeGroupSet K n)`
induced by matrix transposition. -/
noncomputable def sevenGroupTransposeMulEquiv (n : ℕ) :
    (↥(sevenGroupSet K n))ᵐᵒᵖ ≃* ↥(sevenTransposeGroupSet K n) where
  toFun g :=
    ⟨((MulOpposite.unop g).1)ᵀ, transpose_mem_sevenTransposeGroupSet (MulOpposite.unop g).2⟩
  invFun h := MulOpposite.op ⟨(h.1)ᵀ, transpose_mem_sevenGroupSet h.2⟩
  left_inv g := by
    cases g using MulOpposite.rec'
    exact congr_arg MulOpposite.op (Subtype.ext (transpose_transpose _))
  right_inv h := Subtype.ext (transpose_transpose h.1)
  map_mul' g₁ g₂ := Subtype.ext (transpose_mul (MulOpposite.unop g₂).1 (MulOpposite.unop g₁).1)

@[simp, grind =]
theorem val_sevenGroupTransposeMulEquiv_apply {n : ℕ} (g : (↥(sevenGroupSet K n))ᵐᵒᵖ) :
    ((sevenGroupTransposeMulEquiv K n g : ↥(sevenTransposeGroupSet K n)) :
      Matrix (Fin n) (Fin n) K) = ((MulOpposite.unop g).1)ᵀ := by
  rfl

@[simp, grind =]
theorem val_unop_sevenGroupTransposeMulEquiv_symm_apply {n : ℕ}
    (h : ↥(sevenTransposeGroupSet K n)) :
    ((MulOpposite.unop ((sevenGroupTransposeMulEquiv K n).symm h) : ↥(sevenGroupSet K n)) :
      Matrix (Fin n) (Fin n) K) = (h.1)ᵀ := by
  rfl

end SevenGroups

/-! ### 3. Left and right multiplication identities -/

section MulIdentities

variable {R : Type*} [CommRing R]

/-- Left multiplication of an $n \times n$ weighted recurrence matrix
$P_{\alpha, \beta}^{[x, y, z]}$ (with `α 0 = β 0`) by $P_{\lambda_w, \mu}^{[0, v, w]}$ shifts the
recurrence weights to `(x, v * y - w * x, v * z + w)` and applies `binomTransform v w` to
`α`. -/
theorem weightedRecMatrix_seven_geom_mul_weightedRecMatrix (n : ℕ) (v w x y z : R)
    {α β : ℕ → R} (hαβ : α 0 = β 0) :
    weightedRecMatrix n 0 v w (geomSeq w) unitSeq * weightedRecMatrix n x y z α β =
      weightedRecMatrix n x (v * y - w * x) (v * z + w) (binomTransform v w α) β :=
  seven_geom_mul_matrix_eq n v w x y z hαβ

/-- Right multiplication of an $n \times n$ weighted recurrence matrix
$P_{\alpha, \beta}^{[x, y, z]}$ (with `α 0 = β 0`) by $(P_{\lambda_w, \mu}^{[0, v, w]})^t$ shifts
the recurrence weights to `(v * x + w, v * y - w * z, z)` and applies `binomTransform v w`
to `β`. -/
theorem weightedRecMatrix_mul_seven_geom_transpose (n : ℕ) (v w x y z : R)
    {α β : ℕ → R} (hαβ : α 0 = β 0) :
    weightedRecMatrix n x y z α β * (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)ᵀ =
      weightedRecMatrix n (v * x + w) (v * y - w * z) z α (binomTransform v w β) := by
  apply transpose_injective
  have hβα : α 0 = binomTransform v w β 0 := by
    rw [binomTransform_zero_idx]
    exact hαβ
  rw [transpose_mul, transpose_transpose, weightedRecMatrix_transpose hαβ,
    weightedRecMatrix_seven_geom_mul_weightedRecMatrix n v w z y x hαβ.symm,
    weightedRecMatrix_transpose hβα]

end MulIdentities

/-! ### 4. Group actions on $\mathrm{WRM}(n)$ -/

section GroupActions

variable {K : Type*} [Field K]

/-- Left multiplication by any matrix in `sevenGroupSet K n` preserves `wrmSet K n`. -/
theorem mul_mem_wrmSet_of_mem_sevenGroupSet {n : ℕ} {A M : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ sevenGroupSet K n) (hM : M ∈ wrmSet K n) :
    A * M ∈ wrmSet K n := by
  rcases hA with ⟨v, w, -, rfl⟩
  rcases mem_wrmSet_iff.mp hM with ⟨x, y, z, α, β, hαβ, rfl⟩
  rw [weightedRecMatrix_seven_geom_mul_weightedRecMatrix n v w x y z hαβ]
  exact weightedRecMatrix_mem_wrmSet x (v * y - w * x) (v * z + w) (by simpa using hαβ)

/-- Right multiplication by any matrix in `sevenTransposeGroupSet K n` preserves
`wrmSet K n`. -/
theorem mul_mem_wrmSet_of_mem_sevenTransposeGroupSet {n : ℕ} {M B : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ wrmSet K n) (hB : B ∈ sevenTransposeGroupSet K n) :
    M * B ∈ wrmSet K n := by
  rcases mem_sevenTransposeGroupSet_iff_exists.mp hB with ⟨v, w, -, rfl⟩
  rcases mem_wrmSet_iff.mp hM with ⟨x, y, z, α, β, hαβ, rfl⟩
  rw [weightedRecMatrix_mul_seven_geom_transpose n v w x y z hαβ]
  exact weightedRecMatrix_mem_wrmSet (v * x + w) (v * y - w * z) z (by simpa using hαβ)

variable (K) in
/-- Canonical left-multiplication action of `↥(sevenGroupSet K n)` ($\mathsf{F}$) on
`↥(wrmSet K n)` ($\mathrm{WRM}(n)$). -/
noncomputable instance instMulActionSevenGroupSetWrmSet (n : ℕ) :
    MulAction ↥(sevenGroupSet K n) ↥(wrmSet K n) where
  smul g M := ⟨g.1 * M.1, mul_mem_wrmSet_of_mem_sevenGroupSet g.2 M.2⟩
  one_smul M := Subtype.ext (Matrix.one_mul M.1)
  mul_smul g₁ g₂ M := Subtype.ext (Matrix.mul_assoc g₁.1 g₂.1 M.1)

@[simp, grind =]
theorem val_smul_sevenGroupSet_wrmSet {n : ℕ} (g : ↥(sevenGroupSet K n)) (M : ↥(wrmSet K n)) :
    ((g • M : ↥(wrmSet K n)) : Matrix (Fin n) (Fin n) K) = g.1 * M.1 := by
  rfl

/-- Explicit parameter formula for left multiplication of $P_{\alpha, \beta}^{[x, y, z]}$ (with
`α 0 = β 0`) by $(P_{\lambda_w, \mu}^{[0, v, w]})^{-1}$ when `v ≠ 0`. -/
theorem weightedRecMatrix_seven_geom_inv_mul_weightedRecMatrix (n : ℕ) {v : K} (hv : v ≠ 0)
    (w x y z : K) {α β : ℕ → K} (hαβ : α 0 = β 0) :
    (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)⁻¹ * weightedRecMatrix n x y z α β =
      weightedRecMatrix n x (v⁻¹ * y + w * v⁻¹ * x) (v⁻¹ * z - w * v⁻¹)
        (binomTransform v⁻¹ (-w * v⁻¹) α) β := by
  rw [weightedRecMatrix_seven_geom_inv n hv w,
    weightedRecMatrix_seven_geom_mul_weightedRecMatrix n v⁻¹ (-w * v⁻¹) x y z hαβ]
  congr 1
  · ring
  · ring

/-- Right action $M^g = g^{-1} M$ of `g : ↥(sevenGroupSet K n)` on `M : ↥(wrmSet K n)` via left
multiplication by the inverse matrix. -/
noncomputable def sevenInvAct {n : ℕ} (g : ↥(sevenGroupSet K n)) (M : ↥(wrmSet K n)) :
    ↥(wrmSet K n) :=
  g⁻¹ • M

/-- Definitional expansion of `sevenInvAct`. -/
theorem sevenInvAct_def {n : ℕ} (g : ↥(sevenGroupSet K n)) (M : ↥(wrmSet K n)) :
    sevenInvAct g M = g⁻¹ • M := by
  rfl

@[simp, grind =]
theorem val_sevenInvAct {n : ℕ} (g : ↥(sevenGroupSet K n)) (M : ↥(wrmSet K n)) :
    ((sevenInvAct g M : ↥(wrmSet K n)) : Matrix (Fin n) (Fin n) K) = (g.1)⁻¹ * M.1 := by
  rfl

/-- Acting by the identity element of `↥(sevenGroupSet K n)` via `sevenInvAct` fixes every weighted
recurrence matrix. -/
@[simp]
theorem sevenInvAct_one {n : ℕ} (M : ↥(wrmSet K n)) :
    sevenInvAct (1 : ↥(sevenGroupSet K n)) M = M := by
  rw [sevenInvAct_def, inv_one, one_smul]

/-- Right-action composition law $(M^{g_1 g_2}) = (M^{g_1})^{g_2}$ for `sevenInvAct`. -/
theorem sevenInvAct_mul {n : ℕ} (g₁ g₂ : ↥(sevenGroupSet K n)) (M : ↥(wrmSet K n)) :
    sevenInvAct (g₁ * g₂) M = sevenInvAct g₂ (sevenInvAct g₁ M) := by
  have hinv : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := (eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc, ← mul_assoc g₁⁻¹ g₁ g₂, inv_mul_cancel, one_mul, inv_mul_cancel])).symm
  rw [sevenInvAct_def, sevenInvAct_def, sevenInvAct_def, hinv, mul_smul]

variable (K) in
/-- Right-action `MulAction` of `(↥(sevenGroupSet K n))ᵐᵒᵖ` on `↥(wrmSet K n)` induced by
`sevenInvAct` ($M^g = g^{-1} M$). -/
noncomputable instance instMulActionMulOppositeSevenGroupSetWrmSet (n : ℕ) :
    MulAction (↥(sevenGroupSet K n))ᵐᵒᵖ ↥(wrmSet K n) where
  smul g M := sevenInvAct (MulOpposite.unop g) M
  one_smul M := sevenInvAct_one M
  mul_smul g₁ g₂ M := (sevenInvAct_mul (MulOpposite.unop g₂) (MulOpposite.unop g₁) M).trans rfl

@[simp, grind =]
theorem val_op_smul_sevenGroupSet_wrmSet {n : ℕ} (g : ↥(sevenGroupSet K n))
    (M : ↥(wrmSet K n)) :
    ((MulOpposite.op g • M : ↥(wrmSet K n)) : Matrix (Fin n) (Fin n) K) = (g.1)⁻¹ * M.1 := by
  rfl

variable (K) in
/-- Canonical right-multiplication `MulAction` of `(↥(sevenTransposeGroupSet K n))ᵐᵒᵖ` on
`↥(wrmSet K n)` defined by `MulOpposite.op h • M = M * h`. -/
noncomputable instance instMulActionMulOppositeSevenTransposeGroupSetWrmSet (n : ℕ) :
    MulAction (↥(sevenTransposeGroupSet K n))ᵐᵒᵖ ↥(wrmSet K n) where
  smul h M :=
    ⟨M.1 * (MulOpposite.unop h).1,
      mul_mem_wrmSet_of_mem_sevenTransposeGroupSet M.2 (MulOpposite.unop h).2⟩
  one_smul M := Subtype.ext (Matrix.mul_one M.1)
  mul_smul h₁ h₂ M :=
    Subtype.ext (Matrix.mul_assoc M.1 (MulOpposite.unop h₂).1 (MulOpposite.unop h₁).1).symm

@[simp, grind =]
theorem val_op_smul_sevenTransposeGroupSet_wrmSet {n : ℕ}
    (h : ↥(sevenTransposeGroupSet K n)) (M : ↥(wrmSet K n)) :
    ((MulOpposite.op h • M : ↥(wrmSet K n)) : Matrix (Fin n) (Fin n) K) = M.1 * h.1 := by
  rfl

/-- Right-multiplication action $M^h = M h$ of `h : ↥(sevenTransposeGroupSet K n)` on
`M : ↥(wrmSet K n)`. -/
noncomputable def sevenTransposeRightAct {n : ℕ} (h : ↥(sevenTransposeGroupSet K n))
    (M : ↥(wrmSet K n)) : ↥(wrmSet K n) :=
  MulOpposite.op h • M

/-- Definitional expansion of `sevenTransposeRightAct`. -/
theorem sevenTransposeRightAct_def {n : ℕ} (h : ↥(sevenTransposeGroupSet K n))
    (M : ↥(wrmSet K n)) :
    sevenTransposeRightAct h M = MulOpposite.op h • M := by
  rfl

@[simp, grind =]
theorem val_sevenTransposeRightAct {n : ℕ} (h : ↥(sevenTransposeGroupSet K n))
    (M : ↥(wrmSet K n)) :
    ((sevenTransposeRightAct h M : ↥(wrmSet K n)) : Matrix (Fin n) (Fin n) K) = M.1 * h.1 := by
  rfl

/-- Acting on the right by the identity element of `↥(sevenTransposeGroupSet K n)` fixes every
weighted recurrence matrix. -/
@[simp]
theorem sevenTransposeRightAct_one {n : ℕ} (M : ↥(wrmSet K n)) :
    sevenTransposeRightAct (1 : ↥(sevenTransposeGroupSet K n)) M = M :=
  one_smul (↥(sevenTransposeGroupSet K n))ᵐᵒᵖ M

/-- Right-action composition law $(M^{h_1 h_2}) = (M^{h_1})^{h_2}$ for
`sevenTransposeRightAct`. -/
theorem sevenTransposeRightAct_mul {n : ℕ} (h₁ h₂ : ↥(sevenTransposeGroupSet K n))
    (M : ↥(wrmSet K n)) :
    sevenTransposeRightAct (h₁ * h₂) M =
      sevenTransposeRightAct h₂ (sevenTransposeRightAct h₁ M) := by
  rw [sevenTransposeRightAct_def, sevenTransposeRightAct_def, sevenTransposeRightAct_def,
    MulOpposite.op_mul, mul_smul]

end GroupActions

end Papers.arxiv_2602_07175

end

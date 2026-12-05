module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29593.MatrixPrelims

/-!
# Deterministic Leave-One-Out Matrix Product Bound via Complex Analysis

This module formalizes the deterministic matrix-product leave-one-out inequality and its proof
via complex interpolation, Cauchy's derivative estimate, and non-commutative Loewner-order
telescoping sums from `arXiv:2606.29593v1` (Section 3.1 and Appendix A.2).

Given a sequence of real symmetric positive contractions `B k` (`0 ≤ B k ≤ 1` in the Loewner
partial order), let `W = prefixProd B m` denote the full descending product
`B (m - 1) * ⋯ * B 0`, let `O_k = leaveOneOutProd B m k` denote the product with factor `B k`
omitted, and let `A_k = firstOrderDiff B m k = O_k - W` denote the first-order difference term.
This module establishes:

1. **First-order difference decomposition**:
   `∑ k < m, (O_k X O_kᵀ - W X Wᵀ) = W X (∑ A_k)ᵀ + (∑ A_k) X Wᵀ + ∑ A_k X A_kᵀ`.
2. **First-order bound**: `‖∑ k < m, A_k‖ ≤ 1`, proved by interpolating `E_k(z) = B_k + z(1 - B_k)`
   over `z ∈ ℂ`, differentiating the matrix product `F(z) = E_{m-1}(z) ⋯ E_0(z)` at `z = 0`,
   testing against unit vectors `u, v ∈ ℂ^n`, and applying Cauchy's derivative estimate on the
   unit circle.
3. **Second-order and quadratic bounds**: `‖∑ k < m, A_k A_kᵀ‖ ≤ 1` via the stepwise Loewner
   inequality `A_k A_kᵀ ≤ L_{k+1} (1 - B_k)^2 L_{k+1}ᵀ ≤ L_{k+1} L_{k+1}ᵀ - L_k L_kᵀ`, and
   consequently `‖∑ k < m, A_k X A_kᵀ‖ ≤ ‖X‖` for every symmetric matrix `X`.
4. **Deterministic leave-one-out bound**:
   `‖∑ k < m, (O_k X O_kᵀ - W X Wᵀ)‖ ≤ 3 * ‖X‖` for every symmetric matrix `X`.

## Main declarations

* `Papers.arxiv_2606_29593.firstOrderDiff`: First-order difference `A_k = O_k - W`.
* `Papers.arxiv_2606_29593.leaveOneOut_conj_sub_prefixProd_conj` and
  `Papers.arxiv_2606_29593.sum_leaveOneOut_conj_sub_eq_decomposition`: Expansion of
  `O_k X O_kᵀ - W X Wᵀ` and its sum into linear and quadratic components in `A_k`.
* `Papers.arxiv_2606_29593.complexInterpFactor`,
  `Papers.arxiv_2606_29593.complexInterpProd`, and
  `Papers.arxiv_2606_29593.complexInterpScalar`: Complex interpolated factors `E_k(z)`, ordered
  product `F(z)`, and sesquilinear scalar test function `f_{u,v}(z) = ⟪u, F(z) v⟫_ℂ`.
* `Papers.arxiv_2606_29593.hasDerivAt_complexInterpProd_zero` and
  `Papers.arxiv_2606_29593.hasDerivAt_complexInterpScalar_zero`: Complex derivative identities
  `F'(0) = ∑ A_k` and `f'_{u,v}(0) = ⟪u, (∑ A_k) v⟫_ℂ`.
* `Papers.arxiv_2606_29593.norm_sum_firstOrderDiff_le_one`: First-order bound
  `‖∑ k < m, A_k‖ ≤ 1`.
* `Papers.arxiv_2606_29593.firstOrderDiff_mul_transpose_le_sub`,
  `Papers.arxiv_2606_29593.sum_firstOrderDiff_mul_transpose_le_one_sub`, and
  `Papers.arxiv_2606_29593.norm_sum_firstOrderDiff_mul_transpose_le_one`: Second-order Loewner
  telescoping inequalities and operator-norm bound `‖∑ k < m, A_k A_kᵀ‖ ≤ 1`.
* `Papers.arxiv_2606_29593.norm_sum_firstOrderDiff_quad_le`: Quadratic term bound
  `‖∑ k < m, A_k X A_kᵀ‖ ≤ ‖X‖` for symmetric `X`.
* `Papers.arxiv_2606_29593.norm_sum_leaveOneOut_conj_sub_le_three_mul` and
  `Papers.arxiv_2606_29593.deterministic_leaveOneOut_bound`: The deterministic leave-one-out
  bound `‖∑ (O_k X O_kᵀ - W X Wᵀ)‖ ≤ 3 * ‖X‖`.

## Source correspondence

* Section 3 (`ai-paper.tex`, lines 160–174): Lemma 3.3 (`\label{lem:pathwise}`, deterministic
  leave-one-out bound).
* Section 3.1 (`ai-paper.tex`, lines 205–329):
  - Equation (3) (`\label{eq:decomposition}`, lines 210–221): First-order and quadratic
    decomposition.
  - Lemma 3.4 (`\label{lem:first-coefficient}`, lines 224–230): First-order bound.
  - Lemma 3.5 (`\label{lem:second-order}`, lines 248–308): Second-order bound via non-commutative
    telescoping in the Loewner order.
  - Lines 309–329: Quadratic term bound and completion of the proof of Lemma 3.3.
* Appendix A.2 (`ai-paper.tex`, lines 491–568): Full matrix-valued complex-analytic proof of
  Lemma 3.4.
-/

@[expose] public section

open Filter Function Metric Matrix Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29593

variable {n : Type*}

/-! ### 1. First-order difference term `A_k = O_k - W` and Equation (3) decomposition -/

section FirstOrderDiff

variable [Fintype n] [DecidableEq n]

/-- The first-order difference matrix `A_k = O_k - W`, where `O_k = leaveOneOutProd B m k` omits
the `k`-th factor and `W = prefixProd B m` is the full descending product `B (m - 1) * ⋯ * B 0`. -/
def firstOrderDiff {R : Type*} [Ring R] (B : ℕ → Matrix n n R) (m k : ℕ) : Matrix n n R :=
  leaveOneOutProd B m k - prefixProd B m

theorem firstOrderDiff_def {R : Type*} [Ring R] (B : ℕ → Matrix n n R) (m k : ℕ) :
    firstOrderDiff B m k = leaveOneOutProd B m k - prefixProd B m :=
  rfl

/-- `O_k = W + A_k`, expressing the leave-one-out product as the full product plus the first-order
difference. -/
theorem leaveOneOutProd_eq_prefixProd_add_firstOrderDiff {R : Type*} [Ring R]
    (B : ℕ → Matrix n n R) (m k : ℕ) :
    leaveOneOutProd B m k = prefixProd B m + firstOrderDiff B m k := by
  simp [firstOrderDiff]

/-- For `k < m`, the first-order difference factors as
`A_k = suffixProd B m (k + 1) * (1 - B k) * prefixProd B k`. -/
theorem firstOrderDiff_eq_mul {R : Type*} [Ring R] (B : ℕ → Matrix n n R) {m k : ℕ}
    (hk : k < m) :
    firstOrderDiff B m k = suffixProd B m (k + 1) * (1 - B k) * prefixProd B k :=
  leaveOneOutProd_sub_prefixProd B hk

@[simp]
theorem complexifyMatrix_leaveOneOutProd (B : ℕ → Matrix n n ℝ) (m k : ℕ) :
    complexifyMatrix (leaveOneOutProd B m k) =
      leaveOneOutProd (fun j ↦ complexifyMatrix (B j)) m k := by
  simp [leaveOneOutProd_def]

@[simp]
theorem complexifyMatrix_firstOrderDiff (B : ℕ → Matrix n n ℝ) (m k : ℕ) :
    complexifyMatrix (firstOrderDiff B m k) =
      firstOrderDiff (fun j ↦ complexifyMatrix (B j)) m k := by
  simp [firstOrderDiff_def]

/-- Single-summand algebraic decomposition of the leave-one-out difference:
`O_k * X * O_kᵀ - W * X * Wᵀ = W * X * A_kᵀ + A_k * X * Wᵀ + A_k * X * A_kᵀ`,
where `W = prefixProd B m`, `O_k = leaveOneOutProd B m k`, and `A_k = firstOrderDiff B m k`. -/
theorem leaveOneOut_conj_sub_prefixProd_conj (B : ℕ → Matrix n n ℝ) (X : Matrix n n ℝ)
    (m k : ℕ) :
    leaveOneOutProd B m k * X * (leaveOneOutProd B m k)ᵀ -
      prefixProd B m * X * (prefixProd B m)ᵀ =
    prefixProd B m * X * (firstOrderDiff B m k)ᵀ +
      firstOrderDiff B m k * X * (prefixProd B m)ᵀ +
      firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ := by
  rw [leaveOneOutProd_eq_prefixProd_add_firstOrderDiff, transpose_add]
  noncomm_ring

/-- Decomposition of the leave-one-out sum into two first-order cross terms and a quadratic term:
`∑ k < m, (O_k X O_kᵀ - W X Wᵀ) = W X (∑ A_k)ᵀ + (∑ A_k) X Wᵀ + ∑ A_k X A_kᵀ`. -/
theorem sum_leaveOneOut_conj_sub_eq_decomposition (B : ℕ → Matrix n n ℝ) (X : Matrix n n ℝ)
    (m : ℕ) :
    ∑ k ∈ Finset.range m,
      (leaveOneOutProd B m k * X * (leaveOneOutProd B m k)ᵀ -
        prefixProd B m * X * (prefixProd B m)ᵀ) =
    prefixProd B m * X * (∑ k ∈ Finset.range m, firstOrderDiff B m k)ᵀ +
      (∑ k ∈ Finset.range m, firstOrderDiff B m k) * X * (prefixProd B m)ᵀ +
      ∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ := by
  simp_rw [leaveOneOut_conj_sub_prefixProd_conj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Matrix.transpose_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]

/-- Specialization of `sum_leaveOneOut_conj_sub_eq_decomposition` to horizon `T + 1`. -/
theorem sum_leaveOneOut_conj_sub_eq_decomposition_succ (B : ℕ → Matrix n n ℝ) (X : Matrix n n ℝ)
    (T : ℕ) :
    ∑ k ∈ Finset.range (T + 1),
      (leaveOneOutProd B (T + 1) k * X * (leaveOneOutProd B (T + 1) k)ᵀ -
        prefixProd B (T + 1) * X * (prefixProd B (T + 1))ᵀ) =
    prefixProd B (T + 1) * X * (∑ k ∈ Finset.range (T + 1), firstOrderDiff B (T + 1) k)ᵀ +
      (∑ k ∈ Finset.range (T + 1), firstOrderDiff B (T + 1) k) * X * (prefixProd B (T + 1))ᵀ +
      ∑ k ∈ Finset.range (T + 1),
        firstOrderDiff B (T + 1) k * X * (firstOrderDiff B (T + 1) k)ᵀ :=
  sum_leaveOneOut_conj_sub_eq_decomposition B X (T + 1)

end FirstOrderDiff

/-! ### 2. Appendix A.2 & First-Order Bound (`‖∑ A_k‖ ≤ 1`) -/

section FirstOrderBound

/-- The complex interpolated matrix factor `E_k(z) = B_k + z • (1 - B_k)` for `z : ℂ`, where
`B k : Matrix n n ℝ` is embedded into `Matrix n n ℂ` via `complexifyMatrix`. -/
def complexInterpFactor [DecidableEq n] (B : ℕ → Matrix n n ℝ) (k : ℕ) (z : ℂ) : Matrix n n ℂ :=
  complexifyMatrix (B k) + z • (1 - complexifyMatrix (B k))

theorem complexInterpFactor_def [DecidableEq n] (B : ℕ → Matrix n n ℝ) (k : ℕ) (z : ℂ) :
    complexInterpFactor B k z = complexifyMatrix (B k) + z • (1 - complexifyMatrix (B k)) :=
  rfl

@[simp, grind =]
theorem complexInterpFactor_apply [DecidableEq n] (B : ℕ → Matrix n n ℝ) (k : ℕ) (z : ℂ)
    (i j : n) :
    complexInterpFactor B k z i j =
      (B k i j : ℂ) + z * ((1 : Matrix n n ℂ) i j - (B k i j : ℂ)) :=
  rfl

@[simp]
theorem complexInterpFactor_zero [DecidableEq n] (B : ℕ → Matrix n n ℝ) (k : ℕ) :
    complexInterpFactor B k 0 = complexifyMatrix (B k) := by
  simp [complexInterpFactor]

@[simp]
theorem complexInterpFactor_one [DecidableEq n] (B : ℕ → Matrix n n ℝ) (k : ℕ) :
    complexInterpFactor B k 1 = 1 := by
  simp [complexInterpFactor]

variable [Fintype n] [DecidableEq n]

/-- The complex interpolated descending matrix product
`F(z) = E_{m-1}(z) * E_{m-2}(z) * ⋯ * E_0(z)`. -/
def complexInterpProd (B : ℕ → Matrix n n ℝ) (m : ℕ) (z : ℂ) : Matrix n n ℂ :=
  prefixProd (fun k ↦ complexInterpFactor B k z) m

theorem complexInterpProd_def (B : ℕ → Matrix n n ℝ) (m : ℕ) (z : ℂ) :
    complexInterpProd B m z = prefixProd (fun k ↦ complexInterpFactor B k z) m :=
  rfl

@[simp]
theorem complexInterpProd_zero_left (B : ℕ → Matrix n n ℝ) (z : ℂ) :
    complexInterpProd B 0 z = 1 :=
  rfl

@[simp]
theorem complexInterpProd_succ (B : ℕ → Matrix n n ℝ) (m : ℕ) (z : ℂ) :
    complexInterpProd B (m + 1) z = complexInterpFactor B m z * complexInterpProd B m z :=
  rfl

@[simp]
theorem complexInterpProd_zero_right (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    complexInterpProd B m 0 = complexifyMatrix (prefixProd B m) := by
  simp [complexInterpProd]

/-- The sesquilinear scalar test function `f_{u,v}(z) = ⟪u, F(z) v⟫_ℂ` associated with the complex
interpolated product `F(z) = complexInterpProd B m z` and vectors `u, v : EuclideanSpace ℂ n`. -/
noncomputable def complexInterpScalar (B : ℕ → Matrix n n ℝ) (m : ℕ)
    (u v : EuclideanSpace ℂ n) (z : ℂ) : ℂ :=
  matrixTestingLinearMap u v (complexInterpProd B m z)

theorem complexInterpScalar_def (B : ℕ → Matrix n n ℝ) (m : ℕ)
    (u v : EuclideanSpace ℂ n) (z : ℂ) :
    complexInterpScalar B m u v z = matrixTestingLinearMap u v (complexInterpProd B m z) :=
  rfl

@[simp, grind =]
theorem complexInterpScalar_apply (B : ℕ → Matrix n n ℝ) (m : ℕ)
    (u v : EuclideanSpace ℂ n) (z : ℂ) :
    complexInterpScalar B m u v z =
      inner ℂ u (toEuclideanCLM (𝕜 := ℂ) (complexInterpProd B m z) v) :=
  rfl

/-- Contraction bound for each interpolated factor `E_k(z)`: if `B k` is a positive contraction
and `‖z‖ ≤ 1`, then `‖complexInterpFactor B k z‖ ≤ 1`. -/
theorem norm_complexInterpFactor_le_one {B : ℕ → Matrix n n ℝ} {k : ℕ}
    (hB : IsPositiveContraction (B k)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexInterpFactor B k z‖ ≤ 1 :=
  norm_complex_interp_le_one hB hz

/-- Contraction bound for the interpolated matrix product `F(z)`: if `B k` is a positive
contraction for all `k < m` and `‖z‖ ≤ 1`, then `‖complexInterpProd B m z‖ ≤ 1`. -/
theorem norm_complexInterpProd_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexInterpProd B m z‖ ≤ 1 :=
  norm_prefixProd_le_one fun k hk ↦ norm_complexInterpFactor_le_one (hB k hk) hz

/-- Unit-disk bound for the scalar test function `f_{u,v}(z)`: if `B k` is a positive contraction
for all `k < m`, `u, v` are unit vectors in `EuclideanSpace ℂ n`, and `‖z‖ ≤ 1`, then
`‖complexInterpScalar B m u v z‖ ≤ 1`. -/
theorem norm_complexInterpScalar_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) {u v : EuclideanSpace ℂ n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexInterpScalar B m u v z‖ ≤ 1 := by
  calc
    ‖complexInterpScalar B m u v z‖
      ≤ ‖complexInterpProd B m z‖ * ‖u‖ * ‖v‖ :=
      norm_matrixTestingLinearMap_le u v (complexInterpProd B m z)
    _ ≤ 1 * 1 * 1 := by
      rw [hu, hv]
      gcongr
      exact norm_complexInterpProd_le_one hB hz
    _ = 1 := by ring

omit [Fintype n] in
/-- Complex derivative of the affine interpolated factor `E_k(z) = B_k + z • (1 - B_k)`:
`E_k'(z) = 1 - B_k`. -/
theorem hasDerivAt_complexInterpFactor [Finite n]
    (B : ℕ → Matrix n n ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (complexInterpFactor B k) (1 - complexifyMatrix (B k)) z := by
  have := Fintype.ofFinite n
  have h : HasDerivAt (fun w : ℂ ↦ w • (1 - complexifyMatrix (B k)))
      ((1 : ℂ) • (1 - complexifyMatrix (B k))) z :=
    (hasDerivAt_id z).smul_const (1 - complexifyMatrix (B k))
  rw [one_smul] at h
  exact h.const_add (complexifyMatrix (B k))

omit [Fintype n] in
/-- Each interpolated factor `z ↦ complexInterpFactor B k z` is entire on `ℂ`. -/
theorem differentiable_complexInterpFactor [Finite n]
    (B : ℕ → Matrix n n ℝ) (k : ℕ) :
    Differentiable ℂ (complexInterpFactor B k) := by
  have := Fintype.ofFinite n
  exact fun z ↦ (hasDerivAt_complexInterpFactor B k z).differentiableAt

/-- The interpolated matrix product `z ↦ complexInterpProd B m z` is entire on `ℂ`. -/
theorem differentiable_complexInterpProd (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    Differentiable ℂ (complexInterpProd B m) :=
  differentiable_prefixProd m fun k _ ↦ differentiable_complexInterpFactor B k

/-- The scalar test function `z ↦ complexInterpScalar B m u v z` is entire on `ℂ`. -/
theorem differentiable_complexInterpScalar (B : ℕ → Matrix n n ℝ) (m : ℕ)
    (u v : EuclideanSpace ℂ n) :
    Differentiable ℂ (complexInterpScalar B m u v) :=
  differentiable_linearMap_comp (matrixTestingLinearMap u v) (differentiable_complexInterpProd B m)

/-- Complex derivative of the interpolated product `F(z) = complexInterpProd B m z` at an
arbitrary point `z : ℂ`. -/
theorem hasDerivAt_complexInterpProd (B : ℕ → Matrix n n ℝ) (m : ℕ) (z : ℂ) :
    HasDerivAt (complexInterpProd B m)
      (∑ k ∈ Finset.range m,
        suffixProd (fun i ↦ complexInterpFactor B i z) m (k + 1) *
          (1 - complexifyMatrix (B k)) *
          prefixProd (fun i ↦ complexInterpFactor B i z) k) z :=
  hasDerivAt_prefixProd m fun k _ ↦ hasDerivAt_complexInterpFactor B k z

/-- Complex derivative of `F(z) = complexInterpProd B m z` at `z = 0`:
`F'(0) = ∑ k < m, A_k` (after complexification). -/
theorem hasDerivAt_complexInterpProd_zero (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    HasDerivAt (complexInterpProd B m)
      (complexifyMatrix (∑ k ∈ Finset.range m, firstOrderDiff B m k)) 0 := by
  have h := hasDerivAt_complexInterpProd B m 0
  convert h using 1
  rw [complexifyMatrix_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  rw [firstOrderDiff_eq_mul B hkm]
  simp

/-- Complex derivative of the scalar test function `f_{u,v}(z)` at `z = 0`:
`f'_{u,v}(0) = ⟪u, (∑ k < m, A_k) v⟫_ℂ`. -/
theorem hasDerivAt_complexInterpScalar_zero (B : ℕ → Matrix n n ℝ) (m : ℕ)
    (u v : EuclideanSpace ℂ n) :
    HasDerivAt (complexInterpScalar B m u v)
      (matrixTestingLinearMap u v
        (complexifyMatrix (∑ k ∈ Finset.range m, firstOrderDiff B m k))) 0 :=
  hasDerivAt_linearMap_comp (matrixTestingLinearMap u v)
    (hasDerivAt_complexInterpProd_zero B m)

/-- Cauchy's estimate applied to `f_{u,v}(z)` on the unit circle yields
`‖f'_{u,v}(0)‖ = ‖⟪u, (∑ k < m, A_k) v⟫_ℂ‖ ≤ 1` for all unit vectors `u, v`. -/
theorem norm_deriv_complexInterpScalar_zero_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) {u v : EuclideanSpace ℂ n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖matrixTestingLinearMap u v
      (complexifyMatrix (∑ k ∈ Finset.range m, firstOrderDiff B m k))‖ ≤ 1 := by
  rw [← (hasDerivAt_complexInterpScalar_zero B m u v).deriv]
  refine cauchy_estimate_deriv_unit_circle (differentiable_complexInterpScalar B m u v) ?_
  intro ζ hζ
  exact norm_complexInterpScalar_le_one hB hu hv hζ.le

/-- **First-order bound**: for any sequence of positive contractions `B k` (`k < m`), the sum of
first-order differences `A_k = O_k - W` has spectral operator norm at most `1`:
`‖∑ k ∈ Finset.range m, firstOrderDiff B m k‖ ≤ 1`. -/
theorem norm_sum_firstOrderDiff_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) :
    ‖∑ k ∈ Finset.range m, firstOrderDiff B m k‖ ≤ 1 := by
  rw [← norm_complexifyMatrix]
  refine l2_opNorm_le_of_forall_unit_inner_le zero_le_one fun u v hu hv ↦ ?_
  exact norm_deriv_complexInterpScalar_zero_le_one hB hu hv

/-- Expanded-product form of the first-order bound:
`‖∑ k < m, B (m - 1) ⋯ B (k + 1) (1 - B k) B (k - 1) ⋯ B 0‖ ≤ 1`. -/
theorem norm_sum_leaveOneOut_mul_one_sub_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) :
    ‖∑ k ∈ Finset.range m,
      suffixProd B m (k + 1) * (1 - B k) * prefixProd B k‖ ≤ 1 := by
  have hsum :
      ∑ k ∈ Finset.range m, suffixProd B m (k + 1) * (1 - B k) * prefixProd B k =
        ∑ k ∈ Finset.range m, firstOrderDiff B m k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (firstOrderDiff_eq_mul B (Finset.mem_range.mp hk)).symm
  rw [hsum]
  exact norm_sum_firstOrderDiff_le_one hB

/-- Specialization of `norm_sum_firstOrderDiff_le_one` to horizon `T + 1`. -/
theorem norm_sum_firstOrderDiff_succ_le_one (T : ℕ) {B : ℕ → Matrix n n ℝ}
    (hB : ∀ k < T + 1, IsPositiveContraction (B k)) :
    ‖∑ k ∈ Finset.range (T + 1), firstOrderDiff B (T + 1) k‖ ≤ 1 :=
  norm_sum_firstOrderDiff_le_one hB

end FirstOrderBound

/-! ### 3. Second-Order and Quadratic Term Bounds (`‖∑ A_k A_kᵀ‖ ≤ 1`) -/

section SecondOrderBound

variable [Fintype n] [DecidableEq n]

/-- Stepwise Loewner upper bound for `A_k * A_kᵀ`: because `R_k = prefixProd B k` is a product of
contractions (`R_k * R_kᵀ ≤ 1`),
`A_k * A_kᵀ ≤ L_{k+1} * (1 - B k) ^ 2 * L_{k+1}ᵀ` where `L_{k+1} = suffixProd B m (k + 1)`. -/
theorem firstOrderDiff_mul_transpose_le_sq {B : ℕ → Matrix n n ℝ} {m k : ℕ}
    (hB : ∀ j < m, IsPositiveContraction (B j)) (hk : k < m) :
    firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ ≤
      suffixProd B m (k + 1) * (1 - B k) ^ 2 * (suffixProd B m (k + 1))ᵀ := by
  let L := suffixProd B m (k + 1)
  let R := prefixProd B k
  have hR_norm : ‖R‖ ≤ 1 :=
    norm_prefixProd_le_one fun j hj ↦ (hB j (lt_trans hj hk)).norm_le_one
  have hR_le : R * Rᵀ ≤ 1 := norm_le_one_iff_mul_transpose_le_one.mp hR_norm
  have hconj := mul_le_mul_transpose_of_le hR_le (S := L * (1 - B k))
  have hBk_symm : (1 - B k)ᵀ = 1 - B k := (hB k hk).one_sub.isSymm.eq
  have hLHS :
      firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ =
        (L * (1 - B k)) * (R * Rᵀ) * (L * (1 - B k))ᵀ := by
    rw [firstOrderDiff_eq_mul B hk]
    simp only [L, R, transpose_mul, mul_assoc]
  have hRHS :
      (L * (1 - B k)) * 1 * (L * (1 - B k))ᵀ = L * (1 - B k) ^ 2 * Lᵀ := by
    rw [mul_one, transpose_mul, hBk_symm, sq]
    noncomm_ring
  rw [hLHS, ← hRHS]
  exact hconj

/-- Stepwise telescoping Loewner bound: using `(1 - B k) ^ 2 ≤ 1 - B k ^ 2` and
`L_{k+1} * B k = L_k`,
`A_k * A_kᵀ ≤ L_{k+1} * L_{k+1}ᵀ - L_k * L_kᵀ`. -/
theorem firstOrderDiff_mul_transpose_le_sub {B : ℕ → Matrix n n ℝ} {m k : ℕ}
    (hB : ∀ j < m, IsPositiveContraction (B j)) (hk : k < m) :
    firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ ≤
      suffixProd B m (k + 1) * (suffixProd B m (k + 1))ᵀ -
        suffixProd B m k * (suffixProd B m k)ᵀ := by
  let L := suffixProd B m (k + 1)
  have h1 := firstOrderDiff_mul_transpose_le_sq hB hk
  have h2 : L * (1 - B k) ^ 2 * Lᵀ ≤ L * (1 - B k ^ 2) * Lᵀ :=
    mul_le_mul_transpose_of_le (hB k hk).one_sub_sq_le_one_sub_sq
  have hBk_symm : (B k)ᵀ = B k := (hB k hk).isSymm.eq
  have hL_step : L * B k = suffixProd B m k := suffixProd_succ_mul B hk
  have h3 :
      L * (1 - B k ^ 2) * Lᵀ =
        L * Lᵀ - suffixProd B m k * (suffixProd B m k)ᵀ := by
    calc
      L * (1 - B k ^ 2) * Lᵀ
        = L * Lᵀ - (L * B k) * (B k * Lᵀ) := by
          rw [sq]
          noncomm_ring
      _ = L * Lᵀ - (L * B k) * (L * B k)ᵀ := by
          rw [transpose_mul, hBk_symm]
      _ = L * Lᵀ - suffixProd B m k * (suffixProd B m k)ᵀ := by
          rw [hL_step]
  exact h1.trans (h3 ▸ h2)

/-- Non-commutative telescoping Loewner bound for the sum of `A_k * A_kᵀ`:
`∑ k < m, A_k * A_kᵀ ≤ 1 - W * Wᵀ`. -/
theorem sum_firstOrderDiff_mul_transpose_le_one_sub {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) :
    ∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ ≤
      1 - prefixProd B m * (prefixProd B m)ᵀ := by
  rw [← sum_suffixProd_mul_transpose_sub B m]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact firstOrderDiff_mul_transpose_le_sub hB (Finset.mem_range.mp hk)

/-- The sum `∑ k < m, A_k * A_kᵀ` is positive semidefinite (`0 ≤ ∑ A_k * A_kᵀ`). -/
theorem sum_firstOrderDiff_mul_transpose_nonneg (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ :=
  Finset.sum_nonneg fun k _ ↦
    (posSemidef_self_mul_conjTranspose (firstOrderDiff B m k)).nonneg

/-- Loewner upper bound `∑ k < m, A_k * A_kᵀ ≤ 1` for positive contractions `B k`. -/
theorem sum_firstOrderDiff_mul_transpose_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) :
    ∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ ≤ 1 := by
  have hW : 0 ≤ prefixProd B m * (prefixProd B m)ᵀ :=
    (posSemidef_self_mul_conjTranspose (prefixProd B m)).nonneg
  exact (sum_firstOrderDiff_mul_transpose_le_one_sub hB).trans (sub_le_self 1 hW)

/-- **Second-order bound**: for any sequence of positive contractions `B k` (`k < m`),
`‖∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ‖ ≤ 1`. -/
theorem norm_sum_firstOrderDiff_mul_transpose_le_one {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) :
    ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ‖ ≤ 1 :=
  (norm_le_one_iff_le_one_of_nonneg (sum_firstOrderDiff_mul_transpose_nonneg B m)).mpr
    (sum_firstOrderDiff_mul_transpose_le_one hB)

/-- Specialization of `norm_sum_firstOrderDiff_mul_transpose_le_one` to horizon `T + 1`. -/
theorem norm_sum_firstOrderDiff_mul_transpose_succ_le_one (T : ℕ) {B : ℕ → Matrix n n ℝ}
    (hB : ∀ k < T + 1, IsPositiveContraction (B k)) :
    ‖∑ k ∈ Finset.range (T + 1),
      firstOrderDiff B (T + 1) k * (firstOrderDiff B (T + 1) k)ᵀ‖ ≤ 1 :=
  norm_sum_firstOrderDiff_mul_transpose_le_one hB

omit [DecidableEq n] in
private theorem isSymm_mul_symm_mul_transpose {X : Matrix n n ℝ} (hX : X.IsSymm)
    (A : Matrix n n ℝ) :
    (A * X * Aᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX.eq, mul_assoc]

omit [DecidableEq n] in
private theorem isSymm_sum_mul_symm_mul_transpose {ι : Type*} (s : Finset ι)
    (A : ι → Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (∑ i ∈ s, A i * X * (A i)ᵀ).IsSymm := by
  induction s using Finset.cons_induction with
  | empty => simp [isSymm_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (isSymm_mul_symm_mul_transpose hX (A a)).add ih

/-- For any symmetric matrix `X` and any sequence `B`, the quadratic sum `∑ k < m, A_k * X * A_kᵀ`
satisfies `‖∑ A_k X A_kᵀ‖ ≤ ‖X‖ * ‖∑ A_k A_kᵀ‖`. -/
theorem norm_sum_firstOrderDiff_quad_le_mul (B : ℕ → Matrix n n ℝ) (m : ℕ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ‖ ≤
      ‖X‖ * ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ‖ := by
  let Q := ∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ
  let S := ∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ
  have hQ_symm : Q.IsSymm :=
    isSymm_sum_mul_symm_mul_transpose (Finset.range m) (firstOrderDiff B m) hX
  have hS_symm : S.IsSymm := by
    simpa [S] using
      isSymm_sum_mul_symm_mul_transpose (Finset.range m) (firstOrderDiff B m) isSymm_one
  have hM_symm : (‖X‖ • S).IsSymm := hS_symm.smul ‖X‖
  have hlow : -(‖X‖ • S) ≤ Q := by
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact neg_norm_smul_mul_transpose_le hX (firstOrderDiff B m k)
  have hhigh : Q ≤ ‖X‖ • S := by
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_transpose_le_norm_smul hX (firstOrderDiff B m k)
  calc
    ‖Q‖ ≤ ‖‖X‖ • S‖ := norm_le_of_neg_le_of_le hQ_symm hM_symm hlow hhigh
    _ = ‖X‖ * ‖S‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg X)]

/-- **Quadratic term bound**: for any sequence of positive contractions `B k` (`k < m`) and any
real symmetric matrix `X`,
`‖∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ‖ ≤ ‖X‖`. -/
theorem norm_sum_firstOrderDiff_quad_le {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ‖ ≤ ‖X‖ := by
  calc
    ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ‖
      ≤ ‖X‖ * ‖∑ k ∈ Finset.range m, firstOrderDiff B m k * (firstOrderDiff B m k)ᵀ‖ :=
      norm_sum_firstOrderDiff_quad_le_mul B m hX
    _ ≤ ‖X‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_sum_firstOrderDiff_mul_transpose_le_one hB) (norm_nonneg X)
    _ = ‖X‖ := mul_one _

end SecondOrderBound

/-! ### 4. Deterministic Leave-One-Out Bound (`‖∑ (O_k X O_kᵀ - W X Wᵀ)‖ ≤ 3 ‖X‖`) -/

section DeterministicBound

variable [Fintype n] [DecidableEq n]

private theorem norm_transpose (A : Matrix n n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, norm_star]

/-- **Deterministic leave-one-out bound** for general product length `m`:
if `B k` is a positive contraction for every `k < m` and `X` is a real symmetric matrix, then
`‖∑ k ∈ Finset.range m, (O_k X O_kᵀ - W X Wᵀ)‖ ≤ 3 * ‖X‖`. -/
theorem norm_sum_leaveOneOut_conj_sub_le_three_mul {B : ℕ → Matrix n n ℝ} {m : ℕ}
    (hB : ∀ k < m, IsPositiveContraction (B k)) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖∑ k ∈ Finset.range m,
      (leaveOneOutProd B m k * X * (leaveOneOutProd B m k)ᵀ -
        prefixProd B m * X * (prefixProd B m)ᵀ)‖ ≤ 3 * ‖X‖ := by
  let W := prefixProd B m
  let S := ∑ k ∈ Finset.range m, firstOrderDiff B m k
  let Q := ∑ k ∈ Finset.range m, firstOrderDiff B m k * X * (firstOrderDiff B m k)ᵀ
  have hW : ‖W‖ ≤ 1 := norm_prefixProd_le_one fun k hk ↦ (hB k hk).norm_le_one
  have hS : ‖S‖ ≤ 1 := norm_sum_firstOrderDiff_le_one hB
  have hQ : ‖Q‖ ≤ ‖X‖ := norm_sum_firstOrderDiff_quad_le hB hX
  have hterm1 : ‖W * X * Sᵀ‖ ≤ ‖X‖ := by
    calc
      ‖W * X * Sᵀ‖ ≤ ‖W * X‖ * ‖Sᵀ‖ := norm_mul_le _ _
      _ ≤ ‖W‖ * ‖X‖ * ‖Sᵀ‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖W‖ * ‖X‖ * ‖S‖ := by rw [norm_transpose]
      _ ≤ 1 * ‖X‖ * 1 := by gcongr
      _ = ‖X‖ := by ring
  have hterm2 : ‖S * X * Wᵀ‖ ≤ ‖X‖ := by
    calc
      ‖S * X * Wᵀ‖ ≤ ‖S * X‖ * ‖Wᵀ‖ := norm_mul_le _ _
      _ ≤ ‖S‖ * ‖X‖ * ‖Wᵀ‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖S‖ * ‖X‖ * ‖W‖ := by rw [norm_transpose]
      _ ≤ 1 * ‖X‖ * 1 := by gcongr
      _ = ‖X‖ := by ring
  rw [sum_leaveOneOut_conj_sub_eq_decomposition]
  change ‖W * X * Sᵀ + S * X * Wᵀ + Q‖ ≤ 3 * ‖X‖
  calc
    ‖W * X * Sᵀ + S * X * Wᵀ + Q‖
      ≤ ‖W * X * Sᵀ + S * X * Wᵀ‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ ‖W * X * Sᵀ‖ + ‖S * X * Wᵀ‖ + ‖Q‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖X‖ + ‖X‖ + ‖X‖ := by gcongr
    _ = 3 * ‖X‖ := by ring

/-- **Deterministic leave-one-out bound** at horizon `T + 1`:
for any `T : ℕ`, any sequence of positive contractions `B 0, …, B T`, and any symmetric matrix
`X : Matrix n n ℝ`,
`‖∑ k ∈ Finset.range (T + 1), (O_k X O_kᵀ - W X Wᵀ)‖ ≤ 3 * ‖X‖`. -/
theorem deterministic_leaveOneOut_bound (T : ℕ) {B : ℕ → Matrix n n ℝ}
    (hB : ∀ k < T + 1, IsPositiveContraction (B k)) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖∑ k ∈ Finset.range (T + 1),
      (leaveOneOutProd B (T + 1) k * X * (leaveOneOutProd B (T + 1) k)ᵀ -
        prefixProd B (T + 1) * X * (prefixProd B (T + 1))ᵀ)‖ ≤ 3 * ‖X‖ :=
  norm_sum_leaveOneOut_conj_sub_le_three_mul hB hX

/-- `Fin (T + 1)`-indexed formulation of `deterministic_leaveOneOut_bound`. -/
theorem deterministic_leaveOneOut_bound_fin (T : ℕ) {B : ℕ → Matrix n n ℝ}
    (hB : ∀ k : Fin (T + 1), IsPositiveContraction (B k)) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖∑ k : Fin (T + 1),
      (leaveOneOutProd B (T + 1) k * X * (leaveOneOutProd B (T + 1) k)ᵀ -
        prefixProd B (T + 1) * X * (prefixProd B (T + 1))ᵀ)‖ ≤ 3 * ‖X‖ := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ leaveOneOutProd B (T + 1) k * X * (leaveOneOutProd B (T + 1) k)ᵀ -
      prefixProd B (T + 1) * X * (prefixProd B (T + 1))ᵀ)]
  exact deterministic_leaveOneOut_bound T (fun k hk ↦ hB ⟨k, hk⟩) hX

end DeterministicBound

end Papers.arxiv_2606_29593

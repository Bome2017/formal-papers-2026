module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Wu, Pengcheng Xie, "Low-Rank KKT
   Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free Optimization",
   arXiv:2607.22538 (v1), https://arxiv.org/abs/2607.22538. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Optimization.TrustRegion.QuadraticModel

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# Least Frobenius Norm Quadratic Interpolation Model and KKT System

Formalization of Section 2 ("Least Norm Model") of Donghan Wu and Pengcheng Xie,
*Low-Rank KKT Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free
Optimization* (`arXiv:2607.22538`).

## Main declarations

- **Quadratic interpolation models & Frobenius norm**:
  `Papers.arxiv_2607_22538.evalQuad`, `Papers.arxiv_2607_22538.symMatrixToCLM`,
  `Papers.arxiv_2607_22538.gradHessian_evalQuad`, `Papers.arxiv_2607_22538.gradient_evalQuad`,
  `Papers.arxiv_2607_22538.frobNormSq`, `Papers.arxiv_2607_22538.frobNormSq_eq_norm_sq`,
  `Papers.arxiv_2607_22538.frobNormSq_eq_trace`.
- **KKT matrix & system**:
  `Papers.arxiv_2607_22538.geomMatrix`, `Papers.arxiv_2607_22538.coordMatrix`,
  `Papers.arxiv_2607_22538.kktMatrix`, `Papers.arxiv_2607_22538.kktMatrix_isSymm`,
  `Papers.arxiv_2607_22538.kktHessian`, `Papers.arxiv_2607_22538.diffQuad`,
  `Papers.arxiv_2607_22538.kktRHS`, `Papers.arxiv_2607_22538.kkt_mulVec_eq_iff`,
  `Papers.arxiv_2607_22538.kkt_inv_mulVec_solves`.
- **Least Frobenius norm optimality & poisedness**:
  `Papers.arxiv_2607_22538.frob_orthogonality_of_kkt`,
  `Papers.arxiv_2607_22538.frobNormSq_pythagoras_of_kkt`,
  `Papers.arxiv_2607_22538.kkt_minimizes_frobNormSq`,
  `Papers.arxiv_2607_22538.kkt_minimizes_frobNormSq_singlePoint`,
  `Papers.arxiv_2607_22538.kkt_minimizes_leastFrob_update`,
  `Papers.arxiv_2607_22538.kkt_hessian_unique`,
  `Papers.arxiv_2607_22538.kkt_params_unique_of_isUnit`,
  `Papers.arxiv_2607_22538.isUnit_kktMatrix_coordMatrix_injective`,
  `Papers.arxiv_2607_22538.exists_coord_ne_zero_of_isUnit_kktMatrix`.
- **Poised intended-domain witnesses (`n = 2`, `m = 4` and `m = 5`)**:
  `Papers.arxiv_2607_22538.poisedPts4`, `Papers.arxiv_2607_22538.isUnit_kktMatrix_poisedPts4`,
  `Papers.arxiv_2607_22538.poisedPts5`, `Papers.arxiv_2607_22538.isUnit_kktMatrix_poisedPts5`.

## Source correspondence

- `main.tex` (`arXiv:2607.22538v1`, Section 2):
  - Eq. (1): `kkt_minimizes_leastFrob_update`.
  - Eq. (2): `kkt_minimizes_frobNormSq`,
    `kkt_minimizes_frobNormSq_singlePoint`, `frobNormSq_pythagoras_of_kkt`, `kkt_hessian_unique`.
  - Eq. (3): `geomMatrix`, `coordMatrix`, `kktMatrix`, `kktRHS`, `kktParamsVec`,
    `kkt_mulVec_eq_iff`, `kkt_inv_mulVec_solves`, `kkt_params_unique_of_isUnit`.
  - Notation convention: routine informal notation `(1, x₁, ..., xₘ)ᵀ` in the text is aligned to
    the `(n + 1) × m` block `X` matching the `(n + 1) × (n + 1)` zero block and index
    `k = m + 1 + t`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2607_22538

/-- Euclidean space `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Quadratic Functions, Analytic Hessians, and Frobenius Norm -/

section QuadModel

/-- Matrix-vector linear map on `EuclideanSpace ℝ (Fin n)` induced by
`B : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def symMatrixToCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Euc n →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (B.mulVec (WithLp.ofLp v))
      map_add' := fun u v ↦ by
        ext i; simp [Pi.add_apply, Matrix.mulVec_add]
      map_smul' := fun r u ↦ by
        ext i; simp [Pi.smul_apply, Matrix.mulVec_smul] }

/-- Definitional unfolding of `symMatrixToCLM`. -/
theorem symMatrixToCLM_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    symMatrixToCLM B v = WithLp.toLp 2 (B.mulVec (WithLp.ofLp v)) := by rfl

@[simp, grind =]
theorem symMatrixToCLM_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) (i : Fin n) :
    (symMatrixToCLM B v) i = B.mulVec (WithLp.ofLp v) i := by rfl

/-- When `B` is symmetric (`Bᵀ = B`), `symMatrixToCLM B` is a symmetric linear operator. -/
theorem isSymmetric_symMatrixToCLM {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (symMatrixToCLM B : Euc n →ₗ[ℝ] Euc n).IsSymmetric := by
  intro u v
  change ⟪symMatrixToCLM B u, v⟫_ℝ = ⟪u, symMatrixToCLM B v⟫_ℝ
  simp only [PiLp.inner_apply, symMatrixToCLM_apply, RCLike.inner_apply, conj_trivial]
  have h1 : ∑ i, v.ofLp i * (B.mulVec u.ofLp i) = v.ofLp ⬝ᵥ B.mulVec u.ofLp := rfl
  have h2 : ∑ i, (B.mulVec v.ofLp i) * u.ofLp i = B.mulVec v.ofLp ⬝ᵥ u.ofLp := rfl
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq,
    dotProduct_comm, Matrix.dotProduct_mulVec]

/-- Quadratic function `x ↦ c + ⟪g, x⟫ + (1 / 2) * xᵀ B x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalQuad {n : ℕ} (c : ℝ) (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) : ℝ :=
  c + ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * dotProduct x.ofLp (B.mulVec x.ofLp)

/-- Definitional unfolding of `evalQuad`. -/
theorem evalQuad_def {n : ℕ} (c : ℝ) (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ) (x : Euc n) :
    evalQuad c g B x = c + ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * dotProduct x.ofLp (B.mulVec x.ofLp) := by rfl

/-- `evalQuad c g B` coincides with `Optimization.quadraticModel c g (symMatrixToCLM B) 0`. -/
theorem evalQuad_eq_quadraticModel {n : ℕ} (c : ℝ) (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) :
    evalQuad c g B x = Optimization.quadraticModel c g (symMatrixToCLM B) 0 x := by
  rw [evalQuad_def, Optimization.quadraticModel_def, sub_zero]
  congr 1
  congr 1
  simp only [PiLp.inner_apply, symMatrixToCLM_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Hilbert-space gradient of `evalQuad c g B` at `x` when `B` is symmetric is
`g + symMatrixToCLM B x`. -/
theorem gradient_evalQuad {n : ℕ} (c : ℝ) (g : Euc n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (x : Euc n) :
    gradient (evalQuad c g B) x = g + symMatrixToCLM B x := by
  have heq : evalQuad c g B = Optimization.quadraticModel c g (symMatrixToCLM B) 0 :=
    funext (evalQuad_eq_quadraticModel c g B)
  rw [heq, Optimization.gradient_quadraticModel c g (isSymmetric_symMatrixToCLM hB) 0 x, sub_zero]

/-- The analytic Hessian `Optimization.gradHessian (evalQuad c g B) x` of `evalQuad c g B`
for symmetric `B` is `symMatrixToCLM B`. -/
theorem gradHessian_evalQuad {n : ℕ} (c : ℝ) (g : Euc n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (x : Euc n) :
    Optimization.gradHessian (evalQuad c g B) x = symMatrixToCLM B := by
  have heq : evalQuad c g B = Optimization.quadraticModel c g (symMatrixToCLM B) 0 :=
    funext (evalQuad_eq_quadraticModel c g B)
  rw [heq, Optimization.gradHessian_quadraticModel c g (isSymmetric_symMatrixToCLM hB) 0 x]

/-- Squared Frobenius norm `‖B‖_F^2 = ∑ i j, (B i j)^2` of an `n × n` real matrix. -/
def frobNormSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq B = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by rfl

@[simp, grind =]
theorem frobNormSq_zero {n : ℕ} : frobNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [frobNormSq_def]

theorem frobNormSq_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_eq_zero_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq B = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, (B i j') ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        |>.mp h i (Finset.mem_univ i)
    have hj : (B i j) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl; simp

/-- Frobenius squared norm agrees with Mathlib's `Matrix.Norms.Frobenius` norm squared. -/
theorem frobNormSq_eq_norm_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
    @norm (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toNorm B ^ 2 = frobNormSq B := by
  let inst := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  have hdef : @norm (Matrix (Fin n) (Fin n) ℝ) inst.toNorm B =
      (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    @Matrix.frobenius_norm_def (Fin n) (Fin n) ℝ _ _ _ B
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc (@norm (Matrix (Fin n) (Fin n) ℝ) inst.toNorm B) ^ 2
      = ((∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [hdef, Real.rpow_two]
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) * (2 : ℝ)) := by
          rw [← Real.rpow_mul hnn]
    _ = frobNormSq B := by
          norm_num [frobNormSq_def]

/-- Trace characterization `‖B‖_F^2 = trace (Bᵀ * B)`. -/
theorem frobNormSq_eq_trace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq B = (Bᵀ * B).trace := by
  simp only [frobNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end QuadModel

/-! ### KKT Matrix, Difference Model, and Interpolation Equivalence -/

section KKTSystem

/-- Geometry sub-matrix `A` with entries `A_{ij} = (1 / 2) * (x_iᵀ x_j)^2`. -/
noncomputable def geomMatrix {n m : ℕ} (pts : Fin m → Euc n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * ⟪pts i, pts j⟫_ℝ ^ 2

/-- Definitional unfolding of `geomMatrix`. -/
theorem geomMatrix_def {n m : ℕ} (pts : Fin m → Euc n) :
    geomMatrix pts = Matrix.of fun i j ↦ (1 / 2 : ℝ) * ⟪pts i, pts j⟫_ℝ ^ 2 := by rfl

@[simp, grind =]
theorem geomMatrix_apply {n m : ℕ} (pts : Fin m → Euc n) (i j : Fin m) :
    geomMatrix pts i j = (1 / 2 : ℝ) * ⟪pts i, pts j⟫_ℝ ^ 2 := by rfl

theorem geomMatrix_isSymm {n m : ℕ} (pts : Fin m → Euc n) : (geomMatrix pts).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, geomMatrix_apply]
  rw [real_inner_comm]

/-- Coordinate matrix `X ∈ ℝ^{(n + 1) × m}` whose `i`-th column has `0`-entry `1` and `t.succ`-entry
`pts i t`. -/
noncomputable def coordMatrix {n m : ℕ} (pts : Fin m → Euc n) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun r i ↦ Fin.cases 1 (fun t ↦ pts i t) r

/-- Definitional unfolding of `coordMatrix`. -/
theorem coordMatrix_def {n m : ℕ} (pts : Fin m → Euc n) :
    coordMatrix pts = Matrix.of fun r i ↦ Fin.cases 1 (fun t ↦ pts i t) r := by rfl

@[simp, grind =]
theorem coordMatrix_apply_zero {n m : ℕ} (pts : Fin m → Euc n) (i : Fin m) :
    coordMatrix pts 0 i = 1 := by
  simp [coordMatrix_def]

@[simp, grind =]
theorem coordMatrix_apply_succ {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) (i : Fin m) :
    coordMatrix pts t.succ i = pts i t := by
  simp [coordMatrix_def]

/-- Symmetric KKT block matrix `fromBlocks A Xᵀ X 0` indexed on `Fin m ⊕ Fin (n + 1)`. -/
noncomputable def kktBlockMatrix {n m : ℕ} (pts : Fin m → Euc n) :
    Matrix (Fin m ⊕ Fin (n + 1)) (Fin m ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (geomMatrix pts) (coordMatrix pts)ᵀ (coordMatrix pts) 0

/-- KKT matrix `W ∈ ℝ^{p × p}` (`p = m + (n + 1)`) indexed on `Fin (m + (n + 1))`, assembling
blocks `[[A, Xᵀ], [X, 0]]` with spatial coordinate rows beginning at index `m + 1 + t`. -/
noncomputable def kktMatrix {n m : ℕ} (pts : Fin m → Euc n) :
    Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ :=
  (kktBlockMatrix pts).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `kktMatrix`. -/
theorem kktMatrix_def {n m : ℕ} (pts : Fin m → Euc n) :
    kktMatrix pts = (kktBlockMatrix pts).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

@[simp, grind =]
theorem kktMatrix_apply_castAdd_castAdd {n m : ℕ} (pts : Fin m → Euc n) (i j : Fin m) :
    kktMatrix pts (Fin.castAdd (n + 1) i) (Fin.castAdd (n + 1) j) = geomMatrix pts i j := by
  simp [kktMatrix_def, kktBlockMatrix]

@[simp, grind =]
theorem kktMatrix_apply_castAdd_natAdd {n m : ℕ} (pts : Fin m → Euc n) (i : Fin m)
    (r : Fin (n + 1)) :
    kktMatrix pts (Fin.castAdd (n + 1) i) (Fin.natAdd m r) = coordMatrix pts r i := by
  simp [kktMatrix_def, kktBlockMatrix]

@[simp, grind =]
theorem kktMatrix_apply_natAdd_castAdd {n m : ℕ} (pts : Fin m → Euc n) (r : Fin (n + 1))
    (j : Fin m) :
    kktMatrix pts (Fin.natAdd m r) (Fin.castAdd (n + 1) j) = coordMatrix pts r j := by
  simp [kktMatrix_def, kktBlockMatrix]

@[simp, grind =]
theorem kktMatrix_apply_natAdd_natAdd {n m : ℕ} (pts : Fin m → Euc n) (r s : Fin (n + 1)) :
    kktMatrix pts (Fin.natAdd m r) (Fin.natAdd m s) = 0 := by
  simp [kktMatrix_def, kktBlockMatrix]

/-- `kktMatrix pts` is symmetric (`Wᵀ = W`). -/
theorem kktMatrix_isSymm {n m : ℕ} (pts : Fin m → Euc n) : (kktMatrix pts).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simp [real_inner_comm]
  · simp
  · simp
  · simp

/-- Hessian `B₀ = ∑ j, λ_j x_j x_jᵀ` determined by KKT multipliers `lam`. -/
noncomputable def kktHessian {n m : ℕ} (pts : Fin m → Euc n) (lam : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin m, lam j • Matrix.vecMulVec (pts j).ofLp (pts j).ofLp

/-- Definitional unfolding of `kktHessian`. -/
theorem kktHessian_def {n m : ℕ} (pts : Fin m → Euc n) (lam : Fin m → ℝ) :
    kktHessian pts lam = ∑ j : Fin m, lam j • Matrix.vecMulVec (pts j).ofLp (pts j).ofLp := by rfl

@[simp, grind =]
theorem kktHessian_apply {n m : ℕ} (pts : Fin m → Euc n) (lam : Fin m → ℝ) (a b : Fin n) :
    kktHessian pts lam a b = ∑ j : Fin m, lam j * (pts j a * pts j b) := by
  simp [kktHessian_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

theorem kktHessian_isSymm {n m : ℕ} (pts : Fin m → Euc n) (lam : Fin m → ℝ) :
    (kktHessian pts lam).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, kktHessian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- KKT quadratic difference model `D(x) = c + ⟪g, x⟫ + (1 / 2) * ∑ j, λ_j (xᵀ x_j)^2`. -/
noncomputable def diffQuad {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n)
    (pts : Fin m → Euc n) (x : Euc n) : ℝ :=
  c + ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ∑ j : Fin m, lam j * ⟪x, pts j⟫_ℝ ^ 2

/-- Definitional unfolding of `diffQuad`. -/
theorem diffQuad_def {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n)
    (pts : Fin m → Euc n) (x : Euc n) :
    diffQuad lam c g pts x =
      c + ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ∑ j : Fin m, lam j * ⟪x, pts j⟫_ℝ ^ 2 := by
  rfl

/-- `diffQuad lam c g pts x` equals `evalQuad c g (kktHessian pts lam) x`. -/
theorem diffQuad_eq_evalQuad {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n)
    (pts : Fin m → Euc n) (x : Euc n) :
    diffQuad lam c g pts x = evalQuad c g (kktHessian pts lam) x := by
  rw [diffQuad_def, evalQuad_def]
  congr 1
  congr 1
  have hsum : dotProduct x.ofLp ((kktHessian pts lam).mulVec x.ofLp) =
      ∑ j : Fin m, lam j * ⟪x, pts j⟫_ℝ ^ 2 := by
    have hmulVec : ∀ a : Fin n,
        (kktHessian pts lam).mulVec x.ofLp a =
          ∑ c' : Fin n, ∑ b : Fin m, lam b * (pts b a * pts b c') * x.ofLp c' := by
      intro a
      simp only [Matrix.mulVec, dotProduct, kktHessian_apply, Finset.sum_mul]
    have hswap : ∀ b : Fin m,
        ∑ a : Fin n, ∑ c' : Fin n, x.ofLp a * (lam b * (pts b a * pts b c') * x.ofLp c') =
          lam b * ⟪x, pts b⟫_ℝ ^ 2 := by
      intro b
      have hx : ⟪x, pts b⟫_ℝ = ∑ a : Fin n, x.ofLp a * pts b a := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hx, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ by ring
    calc dotProduct x.ofLp ((kktHessian pts lam).mulVec x.ofLp)
        = ∑ a : Fin n, x.ofLp a *
            ∑ c' : Fin n, ∑ b : Fin m, lam b * (pts b a * pts b c') * x.ofLp c' := by
          simp only [dotProduct, hmulVec]
      _ = ∑ a : Fin n, ∑ c' : Fin n, ∑ b : Fin m,
            x.ofLp a * (lam b * (pts b a * pts b c') * x.ofLp c') := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ a : Fin n, ∑ b : Fin m, ∑ c' : Fin n,
            x.ofLp a * (lam b * (pts b a * pts b c') * x.ofLp c') := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ b : Fin m, ∑ a : Fin n, ∑ c' : Fin n,
            x.ofLp a * (lam b * (pts b a * pts b c') * x.ofLp c') := Finset.sum_comm
      _ = ∑ b : Fin m, lam b * ⟪x, pts b⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun b _ ↦ hswap b
  rw [hsum]

/-- Parameter vector `(λᵀ, c, gᵀ)ᵀ ∈ ℝ^{m + (n + 1)}`. -/
noncomputable def kktParamsVec {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n) :
    Fin (m + (n + 1)) → ℝ :=
  Fin.addCases lam (Fin.cases c fun t ↦ g t)

/-- Definitional unfolding of `kktParamsVec`. -/
theorem kktParamsVec_def {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n) :
    kktParamsVec lam c g = Fin.addCases lam (Fin.cases c fun t ↦ g t) := by rfl

@[simp, grind =]
theorem kktParamsVec_castAdd {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n) (i : Fin m) :
    kktParamsVec lam c g (Fin.castAdd (n + 1) i) = lam i := by
  simp [kktParamsVec_def]

@[simp, grind =]
theorem kktParamsVec_natAdd_zero {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n) :
    kktParamsVec lam c g (Fin.natAdd m 0) = c := by
  simp [kktParamsVec_def]

@[simp, grind =]
theorem kktParamsVec_natAdd_succ {n m : ℕ} (lam : Fin m → ℝ) (c : ℝ) (g : Euc n) (t : Fin n) :
    kktParamsVec lam c g (Fin.natAdd m t.succ) = g t := by
  simp [kktParamsVec_def]

/-- Right-hand side vector `(rᵀ, 0, ..., 0)ᵀ ∈ ℝ^{m + (n + 1)}`. -/
def kktRHS {n m : ℕ} (r : Fin m → ℝ) : Fin (m + (n + 1)) → ℝ :=
  Fin.addCases r (fun _ ↦ 0)

/-- Definitional unfolding of `kktRHS`. -/
theorem kktRHS_def {n m : ℕ} (r : Fin m → ℝ) :
    kktRHS (n := n) r = Fin.addCases r (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem kktRHS_castAdd {n m : ℕ} (r : Fin m → ℝ) (i : Fin m) :
    kktRHS (n := n) r (Fin.castAdd (n + 1) i) = r i := by
  simp [kktRHS_def]

@[simp, grind =]
theorem kktRHS_natAdd {n m : ℕ} (r : Fin m → ℝ) (s : Fin (n + 1)) :
    kktRHS (n := n) r (Fin.natAdd m s) = 0 := by
  simp [kktRHS_def]

private lemma sum_fin_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
    (∑ k : Fin (a + b), f k) =
      (∑ i : Fin a, f (Fin.castAdd b i)) + ∑ j : Fin b, f (Fin.natAdd a j) :=
  Fin.sum_univ_add f

private lemma sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), f k) = f 0 + ∑ t : Fin n, f t.succ :=
  Fin.sum_univ_succ f

/-- Every vector `v : Fin (m + (n + 1)) → ℝ` is uniquely `kktParamsVec lam c g`. -/
theorem eq_kktParamsVec {n m : ℕ} (v : Fin (m + (n + 1)) → ℝ) :
    v = kktParamsVec (fun i ↦ v (Fin.castAdd (n + 1) i)) (v (Fin.natAdd m 0))
      (WithLp.toLp 2 fun t ↦ v (Fin.natAdd m t.succ)) := by
  ext k
  refine Fin.addCases (fun i ↦ by simp) (fun r ↦ ?_) k
  refine Fin.cases (by simp) (fun t ↦ by simp) r

/-- Exact characterization of the KKT linear system `W *ᵥ (λ, c, g) = (r, 0)`:
it holds if and only if `diffQuad lam c g pts (pts i) = r i` for all `i`,
`∑ i, λ_i = 0`, and `∑ i, λ_i • pts i = 0`. -/
theorem kkt_mulVec_eq_iff {n m : ℕ} (pts : Fin m → Euc n) (lam : Fin m → ℝ) (c : ℝ) (g : Euc n)
    (r : Fin m → ℝ) :
    (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r ↔
      (∀ i : Fin m, diffQuad lam c g pts (pts i) = r i) ∧
        (∑ i : Fin m, lam i = 0) ∧
        (∑ i : Fin m, lam i • pts i = 0) := by
  have hcast : ∀ i : Fin m,
      (kktMatrix pts).mulVec (kktParamsVec lam c g) (Fin.castAdd (n + 1) i) =
        diffQuad lam c g pts (pts i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add]
    simp only [kktMatrix_apply_castAdd_castAdd, kktParamsVec_castAdd,
      kktMatrix_apply_castAdd_natAdd]
    rw [sum_fin_succ]
    simp only [coordMatrix_apply_zero, kktParamsVec_natAdd_zero, coordMatrix_apply_succ,
      kktParamsVec_natAdd_succ, geomMatrix_apply, diffQuad_def]
    have hg : ⟪g, pts i⟫_ℝ = ∑ t : Fin n, pts i t * g t := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hg, Finset.mul_sum]
    have hquad :
        (∑ x : Fin m, 1 / 2 * ⟪pts i, pts x⟫_ℝ ^ 2 * lam x) =
          ∑ x : Fin m, 1 / 2 * (lam x * ⟪pts i, pts x⟫_ℝ ^ 2) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hquad]
    ring
  have hnat0 :
      (kktMatrix pts).mulVec (kktParamsVec lam c g) (Fin.natAdd m 0) = ∑ j : Fin m, lam j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add]
    simp [coordMatrix_apply_zero]
  have hnatt : ∀ t : Fin n,
      (kktMatrix pts).mulVec (kktParamsVec lam c g) (Fin.natAdd m t.succ) =
        ∑ j : Fin m, lam j * pts j t := by
    intro t
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add]
    simp [coordMatrix_apply_succ, mul_comm]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have hi := congr_fun h (Fin.castAdd (n + 1) i)
      simpa [hcast i] using hi
    · have h0 := congr_fun h (Fin.natAdd m 0)
      simpa [hnat0] using h0
    · ext t
      have ht := congr_fun h (Fin.natAdd m t.succ)
      rw [hnatt t, kktRHS_natAdd] at ht
      simpa using ht
  · rintro ⟨hinterp, hsum0, hsum1⟩
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) k
    · rw [hcast i, kktRHS_castAdd, hinterp i]
    · refine Fin.cases (by rw [hnat0, kktRHS_natAdd, hsum0]) (fun t ↦ ?_) s
      rw [hnatt t, kktRHS_natAdd]
      have ht := congr_arg (fun v : Euc n ↦ v t) hsum1
      simpa using ht

end KKTSystem

/-! ### Least Frobenius Norm Optimality, Uniqueness, and Poisedness Consequences -/

section Optimality

/-- Frobenius orthogonality: if `(lam, c, g)` solves the KKT system on `pts` with right-hand side
`r` and `B'` is any symmetric matrix with `evalQuad c' g' B' (pts i) = r i` for all `i`, then
`B' - kktHessian pts lam` is Frobenius-orthogonal to `kktHessian pts lam`. -/
theorem frob_orthogonality_of_kkt {n m : ℕ} {pts : Fin m → Euc n} {lam : Fin m → ℝ} {c : ℝ}
    {g : Euc n} {r : Fin m → ℝ}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r)
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hinterp' : ∀ i : Fin m, evalQuad c' g' B' (pts i) = r i) :
    ((B' - kktHessian pts lam)ᵀ * kktHessian pts lam).trace = 0 := by
  obtain ⟨hinterp0, hsum0, hsum1⟩ := (kkt_mulVec_eq_iff pts lam c g r).mp hkkt
  set B0 := kktHessian pts lam
  have hB0 : B0.IsSymm := kktHessian_isSymm pts lam
  have hquad : ∀ i : Fin m,
      dotProduct (pts i).ofLp ((B' - B0).mulVec (pts i).ofLp) =
        2 * ((c - c') + ⟪g - g', pts i⟫_ℝ) := by
    intro i
    have hi0 := hinterp0 i
    rw [diffQuad_eq_evalQuad, evalQuad_def] at hi0
    have hi' := hinterp' i
    rw [evalQuad_def] at hi'
    have hdiff : dotProduct (pts i).ofLp (B'.mulVec (pts i).ofLp) -
        dotProduct (pts i).ofLp (B0.mulVec (pts i).ofLp) =
        dotProduct (pts i).ofLp ((B' - B0).mulVec (pts i).ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hinner : ⟪g - g', pts i⟫_ℝ = ⟪g, pts i⟫_ℝ - ⟪g', pts i⟫_ℝ := inner_sub_left g g' (pts i)
    linarith
  have htrace_eq : ((B' - B0)ᵀ * B0).trace =
      ∑ j : Fin m, lam j * dotProduct (pts j).ofLp ((B' - B0).mulVec (pts j).ofLp) := by
    have hBt : (B' - B0)ᵀ = B' - B0 := by rw [Matrix.transpose_sub, hB'.eq, hB0.eq]
    rw [hBt]
    have hentry : ∀ i j : Fin n, (B' - B0) i j * B0 j i =
        ∑ k : Fin m, (B' - B0) i j * (lam k * (pts k j * pts k i)) := fun i j ↦ by
      change (B' - B0) i j * (kktHessian pts lam j i) = _
      rw [kktHessian_apply, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [hentry]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
            (B' - B0) i j * (lam k * (pts k j * pts k i))
        = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n,
            (B' - B0) i j * (lam k * (pts k j * pts k i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (B' - B0) i j * (lam k * (pts k j * pts k i)) := Finset.sum_comm
      _ = ∑ k : Fin m, lam k * dotProduct (pts k).ofLp ((B' - B0).mulVec (pts k).ofLp) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            have hsym_ab : (B' - B0) b a = (B' - B0) a b := by
              have h0 := congrFun₂ hBt a b
              simpa [Matrix.transpose_apply] using h0
            rw [hsym_ab]; ring
  rw [htrace_eq]
  simp_rw [hquad]
  have h1 : (∑ j : Fin m, lam j * (2 * (c - c' + ⟪g - g', pts j⟫_ℝ))) =
      2 * (c - c') * (∑ j : Fin m, lam j) + 2 * ⟪g - g', ∑ j : Fin m, lam j • pts j⟫_ℝ := by
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hsum0, hsum1, inner_zero_right]
  ring

/-- Pythagorean identity for the Frobenius norm: under KKT optimality,
`‖B'‖_F^2 = ‖B₀‖_F^2 + ‖B' - B₀‖_F^2`. -/
theorem frobNormSq_pythagoras_of_kkt {n m : ℕ} {pts : Fin m → Euc n} {lam : Fin m → ℝ} {c : ℝ}
    {g : Euc n} {r : Fin m → ℝ}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r)
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hinterp' : ∀ i : Fin m, evalQuad c' g' B' (pts i) = r i) :
    frobNormSq B' = frobNormSq (kktHessian pts lam) + frobNormSq (B' - kktHessian pts lam) := by
  set B0 := kktHessian pts lam
  have horth := frob_orthogonality_of_kkt hkkt hB' hinterp'
  have hcross : ∑ i : Fin n, ∑ j : Fin n, (B' - B0) i j * B0 i j = 0 := by
    have htr : ((B' - B0)ᵀ * B0).trace =
        ∑ i : Fin n, ∑ j : Fin n, (B' - B0) i j * B0 i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    linarith [htr]
  simp only [frobNormSq_def]
  have hsplit : ∀ i j : Fin n, (B' i j) ^ 2 =
      (B0 i j) ^ 2 + ((B' - B0) i j) ^ 2 + 2 * ((B' - B0) i j * B0 i j) := by
    intro i j; simp only [Matrix.sub_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hzero : (∑ i : Fin n, ∑ j : Fin n, 2 * ((B' - B0) i j * B0 i j)) = 0 := by
    simp_rw [← Finset.mul_sum]
    rw [hcross, mul_zero]
  linarith

/-- Global Frobenius norm optimality: any symmetric quadratic interpolant `B'` with
`evalQuad c' g' B' (pts i) = r i` satisfies `‖kktHessian pts lam‖_F^2 ≤ ‖B'‖_F^2`. -/
theorem kkt_minimizes_frobNormSq {n m : ℕ} {pts : Fin m → Euc n} {lam : Fin m → ℝ} {c : ℝ}
    {g : Euc n} {r : Fin m → ℝ}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r)
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hinterp' : ∀ i : Fin m, evalQuad c' g' B' (pts i) = r i) :
    frobNormSq (kktHessian pts lam) ≤ frobNormSq B' := by
  rw [frobNormSq_pythagoras_of_kkt hkkt hB' hinterp']
  linarith [frobNormSq_nonneg (B' - kktHessian pts lam)]

/-- Global least Frobenius norm updating optimality: if `Q_old` has symmetric Hessian `B_old`
and `(lam, c, g)` solves the KKT system for `r i = f (pts i) - Q_old (pts i)`, then
`Q_new = Q_old + D` (with Hessian `B_old + kktHessian pts lam`) interpolates `f` on `pts` and
minimizes `‖B' - B_old‖_F^2` among all symmetric quadratic interpolants `Q'` of `f` on `pts`. -/
theorem kkt_minimizes_leastFrob_update {n m : ℕ} (f : Euc n → ℝ) (pts : Fin m → Euc n)
    (cOld : ℝ) (gOld : Euc n) {BOld : Matrix (Fin n) (Fin n) ℝ} (hBOld : BOld.IsSymm)
    {lam : Fin m → ℝ} {c : ℝ} {g : Euc n}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam c g) =
      kktRHS (fun i ↦ f (pts i) - evalQuad cOld gOld BOld (pts i)))
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hinterp' : ∀ i : Fin m, evalQuad c' g' B' (pts i) = f (pts i)) :
    (∀ i : Fin m,
      evalQuad (cOld + c) (gOld + g) (BOld + kktHessian pts lam) (pts i) = f (pts i)) ∧
      frobNormSq ((BOld + kktHessian pts lam) - BOld) ≤ frobNormSq (B' - BOld) := by
  obtain ⟨hD, _, _⟩ := (kkt_mulVec_eq_iff pts lam c g _).mp hkkt
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hDi := hD i
    rw [diffQuad_eq_evalQuad] at hDi
    simp only [evalQuad_def, inner_add_left, Matrix.add_mulVec, dotProduct_add] at hDi ⊢
    linarith
  · rw [add_sub_cancel_left]
    refine kkt_minimizes_frobNormSq hkkt (c' := c' - cOld) (g' := g' - gOld)
      (hB'.sub hBOld) fun i ↦ ?_
    have hi' := hinterp' i
    simp only [evalQuad_def, inner_sub_left, Matrix.sub_mulVec, dotProduct_sub] at hi' ⊢
    linarith

/-- Uniqueness of the optimal Hessian: any symmetric quadratic interpolant achieving the same
Frobenius norm as `kktHessian pts lam` equals `kktHessian pts lam`. -/
theorem kkt_hessian_unique {n m : ℕ} {pts : Fin m → Euc n} {lam : Fin m → ℝ} {c : ℝ}
    {g : Euc n} {r : Fin m → ℝ}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r)
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hinterp' : ∀ i : Fin m, evalQuad c' g' B' (pts i) = r i)
    (hnorm : frobNormSq B' ≤ frobNormSq (kktHessian pts lam)) :
    B' = kktHessian pts lam := by
  have hpy := frobNormSq_pythagoras_of_kkt hkkt hB' hinterp'
  have hnn := frobNormSq_nonneg (B' - kktHessian pts lam)
  have hzero : frobNormSq (B' - kktHessian pts lam) = 0 := by linarith
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hzero)

/-- Uniqueness of KKT solution parameters `(lam, c, g)` when `kktMatrix pts` is invertible. -/
theorem kkt_params_unique_of_isUnit {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) {lam₁ lam₂ : Fin m → ℝ} {c₁ c₂ : ℝ} {g₁ g₂ : Euc n}
    {r : Fin m → ℝ}
    (h₁ : (kktMatrix pts).mulVec (kktParamsVec lam₁ c₁ g₁) = kktRHS r)
    (h₂ : (kktMatrix pts).mulVec (kktParamsVec lam₂ c₂ g₂) = kktRHS r) :
    lam₁ = lam₂ ∧ c₁ = c₂ ∧ g₁ = g₂ := by
  have hmul : kktParamsVec lam₁ c₁ g₁ = kktParamsVec lam₂ c₂ g₂ := by
    have hinj := Matrix.mulVec_injective_of_isUnit hunit
    exact hinj (h₁.trans h₂.symm)
  refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
  · simpa using congr_fun hmul (Fin.castAdd (n + 1) i)
  · simpa using congr_fun hmul (Fin.natAdd m 0)
  · ext t
    simpa using congr_fun hmul (Fin.natAdd m t.succ)

/-- Explicit KKT inverse solution: when `kktMatrix pts` is invertible, `H = (kktMatrix pts)⁻¹`
maps `kktRHS r` to the unique parameter vector `(λ, c, g)` solving
`diffQuad lam c g pts (pts i) = r i`, `∑ i, lam i = 0`, and `∑ i, lam i • pts i = 0`. -/
theorem kkt_inv_mulVec_solves {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) (r : Fin m → ℝ) :
    let H := (kktMatrix pts)⁻¹
    let v := H.mulVec (kktRHS r)
    let lam : Fin m → ℝ := fun i ↦ v (Fin.castAdd (n + 1) i)
    let c : ℝ := v (Fin.natAdd m 0)
    let g : Euc n := WithLp.toLp 2 fun t ↦ v (Fin.natAdd m t.succ)
    (kktMatrix pts).mulVec (kktParamsVec lam c g) = kktRHS r ∧
      (∀ i : Fin m, diffQuad lam c g pts (pts i) = r i) ∧
      (∑ i : Fin m, lam i = 0) ∧
      (∑ i : Fin m, lam i • pts i = 0) := by
  dsimp only
  set H := (kktMatrix pts)⁻¹
  set v := H.mulVec (kktRHS r)
  have hv : v = kktParamsVec (fun i ↦ v (Fin.castAdd (n + 1) i)) (v (Fin.natAdd m 0))
      (WithLp.toLp 2 fun t ↦ v (Fin.natAdd m t.succ)) := eq_kktParamsVec v
  have hmul : (kktMatrix pts).mulVec v = kktRHS r := by
    rw [show v = H.mulVec (kktRHS r) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (kktMatrix pts) ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  rw [hv] at hmul
  exact ⟨hmul, (kkt_mulVec_eq_iff pts _ _ _ r).mp hmul⟩

/-- Single-point replacement specialization: replacing `pts t` by `xNew` with residual
`r_t = f xNew - Q_old xNew` and `r_i = 0` (`i ≠ t`) solves `D(pts i) = 0` (`i ≠ t`),
`D xNew = f xNew - Q_old xNew`, and minimizes `‖B'‖_F^2` among all such symmetric quadratics. -/
theorem kkt_minimizes_frobNormSq_singlePoint {n m : ℕ} (f : Euc n → ℝ) (pts : Fin m → Euc n)
    (t : Fin m) (xNew : Euc n) (cOld : ℝ) (gOld : Euc n) (BOld : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin m → ℝ} {c : ℝ} {g : Euc n}
    (hkkt : (kktMatrix (Function.update pts t xNew)).mulVec (kktParamsVec lam c g) =
      kktRHS (Function.update (fun _ : Fin m ↦ 0) t (f xNew - evalQuad cOld gOld BOld xNew)))
    {c' : ℝ} {g' : Euc n} {B' : Matrix (Fin n) (Fin n) ℝ} (hB' : B'.IsSymm)
    (hother : ∀ i : Fin m, i ≠ t → evalQuad c' g' B' (pts i) = 0)
    (hnew : evalQuad c' g' B' xNew = f xNew - evalQuad cOld gOld BOld xNew) :
    (∀ i : Fin m, i ≠ t → diffQuad lam c g (Function.update pts t xNew) (pts i) = 0) ∧
      diffQuad lam c g (Function.update pts t xNew) xNew =
        f xNew - evalQuad cOld gOld BOld xNew ∧
      frobNormSq (kktHessian (Function.update pts t xNew) lam) ≤ frobNormSq B' := by
  have hD := (kkt_mulVec_eq_iff (Function.update pts t xNew) lam c g _).mp hkkt |>.1
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · simpa [hi] using hD i
  · simpa using hD t
  · refine kkt_minimizes_frobNormSq hkkt (c' := c') (g' := g') hB' fun i ↦ ?_
    by_cases hi : i = t
    · subst hi; simpa using hnew
    · simpa [hi] using hother i hi

/-- When `kktMatrix pts` is invertible, `(coordMatrix pts)ᵀ` is injective (i.e., `coordMatrix pts`
has full row rank `n + 1`). -/
theorem isUnit_kktMatrix_coordMatrix_injective {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) :
    Function.Injective (coordMatrix pts)ᵀ.mulVec := by
  intro v₁ v₂ hv
  have hinj := Matrix.mulVec_injective_of_isUnit hunit
  let w : Fin (m + (n + 1)) → ℝ := Fin.addCases (fun _ : Fin m ↦ (0 : ℝ)) (v₁ - v₂)
  have hdiff : (kktMatrix pts).mulVec w = 0 := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) k
    · rw [Matrix.mulVec, dotProduct, sum_fin_add]
      simp only [w, kktMatrix_apply_castAdd_castAdd, Fin.addCases_left, mul_zero,
        Finset.sum_const_zero, zero_add, kktMatrix_apply_castAdd_natAdd, Fin.addCases_right,
        Pi.sub_apply, Pi.zero_apply]
      have hsub := congr_fun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hsub
      calc ∑ x : Fin (n + 1), coordMatrix pts x i * (v₁ x - v₂ x)
          = (∑ x : Fin (n + 1), coordMatrix pts x i * v₁ x) -
              ∑ x : Fin (n + 1), coordMatrix pts x i * v₂ x := by
            simp only [mul_sub, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hsub
    · rw [Matrix.mulVec, dotProduct, sum_fin_add]
      simp [w, kktMatrix_apply_natAdd_castAdd, kktMatrix_apply_natAdd_natAdd]
  have h0 : w = 0 := by
    apply hinj
    rw [hdiff, Matrix.mulVec_zero]
  ext r
  have hr := congr_fun h0 (Fin.natAdd m r)
  simp only [w, Fin.addCases_right, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hr
  exact hr

/-- Consequence of poisedness (`IsUnit (kktMatrix pts)`): for every coordinate direction `t`,
at least one interpolation point has nonzero `t`-th coordinate. -/
theorem exists_coord_ne_zero_of_isUnit_kktMatrix {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) (t : Fin n) :
    ∃ i : Fin m, pts i t ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hinj := isUnit_kktMatrix_coordMatrix_injective hunit
  have hmul : (coordMatrix pts)ᵀ.mulVec (Pi.single t.succ 1) = (coordMatrix pts)ᵀ.mulVec 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
    rw [sum_fin_succ]
    simp [Pi.single_apply, hzero i]
  have h0 := congr_fun (hinj hmul) t.succ
  simp at h0

end Optimality

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses (`n = 2`, `m = 4` and `m = 5`) -/

section Witnesses

/-- Helper constructing a vector in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
def mkEuc2 (a b : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `mkEuc2`. -/
theorem mkEuc2_def (a b : ℝ) : mkEuc2 a b = WithLp.toLp 2 ![a, b] := by rfl

@[simp, grind =]
theorem mkEuc2_apply_zero (a b : ℝ) : mkEuc2 a b 0 = a := by rfl

@[simp, grind =]
theorem mkEuc2_apply_one (a b : ℝ) : mkEuc2 a b 1 = b := by rfl

/-- Poised 4-point set in `ℝ²` (`n + 2 = 4 ≤ 6`): `(0,0), (1,0), (0,1), (1,2)`. -/
noncomputable def poisedPts4 : Fin 4 → Euc 2
  | 0 => mkEuc2 0 0
  | 1 => mkEuc2 1 0
  | 2 => mkEuc2 0 1
  | 3 => mkEuc2 1 2

@[simp, grind =] theorem poisedPts4_zero : poisedPts4 0 = mkEuc2 0 0 := by rfl
@[simp, grind =] theorem poisedPts4_one : poisedPts4 1 = mkEuc2 1 0 := by rfl
@[simp, grind =] theorem poisedPts4_two : poisedPts4 2 = mkEuc2 0 1 := by rfl
@[simp, grind =] theorem poisedPts4_three : poisedPts4 3 = mkEuc2 1 2 := by rfl

private lemma poisedPts4_coord_1 (a : Fin 4) : coordMatrix poisedPts4 1 a = poisedPts4 a 0 :=
  coordMatrix_apply_succ poisedPts4 0 a
private lemma poisedPts4_coord_2 (a : Fin 4) : coordMatrix poisedPts4 2 a = poisedPts4 a 1 :=
  coordMatrix_apply_succ poisedPts4 1 a

private noncomputable def poisedMat4 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 1 / 2, 0, 1 / 2, 1, 1, 0],
    ![0, 0, 1 / 2, 2, 1, 0, 1],
    ![0, 1 / 2, 2, 25 / 2, 1, 1, 2],
    ![1, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 2, 0, 0, 0]
  ]

private noncomputable def poisedInv4 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![
    ![2 / 3, -1 / 3, -2 / 3, 1 / 3, 1, -1, -4 / 3],
    ![-1 / 3, 1 / 6, 1 / 3, -1 / 6, 0, 1, 1 / 6],
    ![-2 / 3, 1 / 3, 2 / 3, -1 / 3, 0, 0, 4 / 3],
    ![1 / 3, -1 / 6, -1 / 3, 1 / 6, 0, 0, -1 / 6],
    ![1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, -1 / 2, 0],
    ![-4 / 3, 1 / 6, 4 / 3, -1 / 6, 0, 0, -1 / 3]
  ]

private lemma kktMatrix_poisedPts4_eq :
    kktMatrix (n := 2) (m := 4) poisedPts4 = poisedMat4 := by
  ext i j
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
    (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
  · rw [kktMatrix_apply_castAdd_castAdd, geomMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [poisedMat4] <;> norm_num
  · rw [kktMatrix_apply_castAdd_natAdd]
    fin_cases a <;> fin_cases r <;> simp [poisedPts4_coord_1, poisedPts4_coord_2, poisedMat4]
  · rw [kktMatrix_apply_natAdd_castAdd]
    fin_cases r <;> fin_cases b <;> simp [poisedPts4_coord_1, poisedPts4_coord_2, poisedMat4]
  · rw [kktMatrix_apply_natAdd_natAdd]
    fin_cases r <;> fin_cases s <;> simp [poisedMat4]

/-- `kktMatrix poisedPts4` is invertible (a genuine `n = 2, m = 4` poised KKT system). -/
theorem isUnit_kktMatrix_poisedPts4 : IsUnit (kktMatrix (n := 2) (m := 4) poisedPts4) := by
  rw [kktMatrix_poisedPts4_eq]
  have hmul : poisedMat4 * poisedInv4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, poisedMat4, poisedInv4] <;> norm_num
  have hmul' : poisedInv4 * poisedMat4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, poisedMat4, poisedInv4] <;> norm_num
  exact ⟨⟨poisedMat4, poisedInv4, hmul, hmul'⟩, rfl⟩

/-- Poised 5-point set in `ℝ²` (`m = 2n + 1 = 5`): `(0,0), (1,0), (0,1), (1,1), (2,1)`. -/
noncomputable def poisedPts5 : Fin 5 → Euc 2
  | 0 => mkEuc2 0 0
  | 1 => mkEuc2 1 0
  | 2 => mkEuc2 0 1
  | 3 => mkEuc2 1 1
  | 4 => mkEuc2 2 1

@[simp, grind =] theorem poisedPts5_zero : poisedPts5 0 = mkEuc2 0 0 := by rfl
@[simp, grind =] theorem poisedPts5_one : poisedPts5 1 = mkEuc2 1 0 := by rfl
@[simp, grind =] theorem poisedPts5_two : poisedPts5 2 = mkEuc2 0 1 := by rfl
@[simp, grind =] theorem poisedPts5_three : poisedPts5 3 = mkEuc2 1 1 := by rfl
@[simp, grind =] theorem poisedPts5_four : poisedPts5 4 = mkEuc2 2 1 := by rfl

private lemma poisedPts5_coord_1 (a : Fin 5) : coordMatrix poisedPts5 1 a = poisedPts5 a 0 :=
  coordMatrix_apply_succ poisedPts5 0 a
private lemma poisedPts5_coord_2 (a : Fin 5) : coordMatrix poisedPts5 2 a = poisedPts5 a 1 :=
  coordMatrix_apply_succ poisedPts5 1 a

private noncomputable def poisedMat5 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1 / 2, 0, 1 / 2, 2, 1, 1, 0],
    ![0, 0, 1 / 2, 1 / 2, 1 / 2, 1, 0, 1],
    ![0, 1 / 2, 1 / 2, 2, 9 / 2, 1, 1, 1],
    ![0, 2, 1 / 2, 9 / 2, 25 / 2, 1, 2, 1],
    ![1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 2, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0]
  ]

private noncomputable def poisedInv5 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![
    ![1, -1, -1, 1, 0, 1, -1, -1],
    ![-1, 1, 1, -1, 0, 0, 1, 0],
    ![-1, 1, 3 / 2, -2, 1 / 2, 0, -1 / 2, 1],
    ![1, -1, -2, 3, -1, 0, 1, 0],
    ![0, 0, 1 / 2, -1, 1 / 2, 0, -1 / 2, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, -1 / 2, 1, -1 / 2, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, -1 / 2]
  ]

private lemma kktMatrix_poisedPts5_eq :
    kktMatrix (n := 2) (m := 5) poisedPts5 = poisedMat5 := by
  ext i j
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
    (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
  · rw [kktMatrix_apply_castAdd_castAdd, geomMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [poisedMat5] <;> norm_num
  · rw [kktMatrix_apply_castAdd_natAdd]
    fin_cases a <;> fin_cases r <;> simp [poisedPts5_coord_1, poisedPts5_coord_2, poisedMat5]
  · rw [kktMatrix_apply_natAdd_castAdd]
    fin_cases r <;> fin_cases b <;> simp [poisedPts5_coord_1, poisedPts5_coord_2, poisedMat5]
  · rw [kktMatrix_apply_natAdd_natAdd]
    fin_cases r <;> fin_cases s <;> simp [poisedMat5]

/-- `kktMatrix poisedPts5` is invertible (a genuine `n = 2, m = 2n + 1 = 5` poised KKT system). -/
theorem isUnit_kktMatrix_poisedPts5 : IsUnit (kktMatrix (n := 2) (m := 5) poisedPts5) := by
  rw [kktMatrix_poisedPts5_eq]
  have hmul : poisedMat5 * poisedInv5 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, poisedMat5, poisedInv5] <;> norm_num
  have hmul' : poisedInv5 * poisedMat5 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, poisedMat5, poisedInv5] <;> norm_num
  exact ⟨⟨poisedMat5, poisedInv5, hmul, hmul'⟩, rfl⟩

end Witnesses

end Papers.arxiv_2607_22538

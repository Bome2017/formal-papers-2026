module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GlobalArnoldi

/-!
# Core Definitions for Global and Randomized Global GMRES

Fundamental matrix-inner-product, global Krylov subspace, Kronecker/diamond block product,
sketched Frobenius inner-product, and matrix subspace embedding definitions for the Randomized
Global GMRES (RGl-GMRES) framework, built on canonical carriers from
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GlobalArnoldi` (`Matrix.IsFrobeniusOrthonormal`,
`Matrix.mulLeftLinearMap`, `Module.End.krylovSubspace`, and `Matrix.blockHorizontal`).

## Main definitions

- `Papers.arxiv_2602_14786.frobeniusInner`, `Papers.arxiv_2602_14786.frobeniusNorm`.
- `Papers.arxiv_2602_14786.globalKrylovSubspace`.
- `Papers.arxiv_2602_14786.diamondInner`, `Papers.arxiv_2602_14786.diamondMul`.
- `Papers.arxiv_2602_14786.sketchedFrobeniusInner`,
  `Papers.arxiv_2602_14786.sketchedFrobeniusNorm`,
  `Papers.arxiv_2602_14786.IsThetaOrthonormal`,
  `Papers.arxiv_2602_14786.IsSketchedOrthogonal`,
  `Papers.arxiv_2602_14786.IsMatrixSubspaceEmbedding`.

## Main results

- `Papers.arxiv_2602_14786.isFrobeniusOrthonormal_iff_orthonormal`: bridge between canonical
  `Matrix.IsFrobeniusOrthonormal` and `Orthonormal ℝ`.
- `Papers.arxiv_2602_14786.aeval_mulLeftLinearMap_apply`,
  `Papers.arxiv_2602_14786.mem_globalKrylovSubspace_iff_exists_poly`,
  `Papers.arxiv_2602_14786.pow_mul_mem_globalKrylovSubspace`,
  `Papers.arxiv_2602_14786.mul_mem_globalKrylovSubspace_succ`.
- `Papers.arxiv_2602_14786.diamondInner_self_eq_one_iff`,
  `Papers.arxiv_2602_14786.blockHorizontal_diamondMul`,
  `Papers.arxiv_2602_14786.diamondInner_diamondMul`.
- `Papers.arxiv_2602_14786.isMatrixSubspaceEmbedding_iff_inv_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`):
  - Section 2: Frobenius inner product/norm (`frobeniusInner`, `frobeniusNorm`)
    and $F$-orthonormality (`Matrix.IsFrobeniusOrthonormal`,
    `isFrobeniusOrthonormal_iff_orthonormal`).
  - Definition 2.1 and Remark 2.1: `globalKrylovSubspace` (via
    `Module.End.krylovSubspace` and `Matrix.mulLeftLinearMap`),
    `mem_globalKrylovSubspace_iff_exists_poly`.
  - Definition 2.2: `Matrix.blockHorizontal`, `diamondInner`, `diamondMul`,
    `blockHorizontal_diamondMul`, `diamondInner_diamondMul`.
  - Definition 3.2 (Eq. (3.3)):
    `IsMatrixSubspaceEmbedding`, `isMatrixSubspaceEmbedding_iff_inv_bounds`.
  - Definition 3.3: `sketchedFrobeniusInner`, `sketchedFrobeniusNorm`,
    `IsThetaOrthonormal`, `IsSketchedOrthogonal`.
-/

public section

namespace Papers.arxiv_2602_14786

open Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Kronecker

/-! ### Frobenius inner product, Frobenius norm, and F-orthonormality -/

section Frobenius

variable {n s : Type*} [Fintype n] [Fintype s]

/-- The Frobenius inner product $\langle X, Y \rangle_F = \mathrm{Trace}(X^T Y)$ on real
$n \times s$ matrices. -/
@[nolint defsWithUnderscore]
noncomputable def frobeniusInner (X Y : Matrix n s ℝ) : ℝ :=
  (Xᵀ * Y).trace

/-- `frobeniusInner` agrees with the canonical `Matrix.Norms.Frobenius` inner product. -/
@[simp, grind =]
theorem frobeniusInner_eq_inner (X Y : Matrix n s ℝ) :
    frobeniusInner X Y = ⟪X, Y⟫_ℝ :=
  (Matrix.frobenius_inner_eq_trace_conjTranspose_mul X Y).symm

/-- `frobeniusInner` expressed as the double entrywise sum $\sum_{i, j} X_{i,j} Y_{i,j}$. -/
theorem frobeniusInner_eq_sum (X Y : Matrix n s ℝ) :
    frobeniusInner X Y = ∑ i, ∑ j, X i j * Y i j := by
  rw [frobeniusInner_eq_inner, Matrix.frobenius_real_inner_eq_sum_mul]

/-- The Frobenius norm $\|X\|_F = \sqrt{\mathrm{Trace}(X^T X)}$ on real $n \times s$ matrices. -/
@[nolint defsWithUnderscore]
noncomputable def frobeniusNorm (X : Matrix n s ℝ) : ℝ :=
  Real.sqrt (frobeniusInner X X)

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def (X : Matrix n s ℝ) :
    frobeniusNorm X = Real.sqrt (frobeniusInner X X) := by rfl

/-- `frobeniusNorm` agrees with the canonical `Matrix.Norms.Frobenius` norm `‖X‖`. -/
@[simp, grind =]
theorem frobeniusNorm_eq_norm (X : Matrix n s ℝ) :
    frobeniusNorm X = ‖X‖ := by
  rw [frobeniusNorm_def, frobeniusInner_eq_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg X)]

/-- Squared Frobenius norm equals the self Frobenius inner product $\mathrm{Trace}(X^T X)$. -/
theorem frobeniusNorm_sq (X : Matrix n s ℝ) :
    frobeniusNorm X ^ 2 = frobeniusInner X X := by
  rw [frobeniusNorm_eq_norm, frobeniusInner_eq_inner, real_inner_self_eq_norm_sq]

/-- `Matrix.IsFrobeniusOrthonormal` is equivalent to `Orthonormal ℝ V` under
`Matrix.Norms.Frobenius`. -/
theorem isFrobeniusOrthonormal_iff_orthonormal {k : ℕ} (V : Fin k → Matrix n s ℝ) :
    Matrix.IsFrobeniusOrthonormal V ↔ Orthonormal ℝ V := by
  rw [Matrix.isFrobeniusOrthonormal_iff, orthonormal_iff_ite]

/-- Left scalar linearity of `frobeniusInner`. -/
theorem frobeniusInner_smul_left (r : ℝ) (X Y : Matrix n s ℝ) :
    frobeniusInner (r • X) Y = r * frobeniusInner X Y := by
  simp only [frobeniusInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right scalar linearity of `frobeniusInner`. -/
theorem frobeniusInner_smul_right (r : ℝ) (X Y : Matrix n s ℝ) :
    frobeniusInner X (r • Y) = r * frobeniusInner X Y := by
  simp only [frobeniusInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left sum linearity of `frobeniusInner`. -/
theorem frobeniusInner_sum_left {ι : Type*} (t : Finset ι) (f : ι → Matrix n s ℝ)
    (Y : Matrix n s ℝ) :
    frobeniusInner (∑ i ∈ t, f i) Y = ∑ i ∈ t, frobeniusInner (f i) Y := by
  simp only [frobeniusInner_eq_sum, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := t)]

/-- Right sum linearity of `frobeniusInner`. -/
theorem frobeniusInner_sum_right {ι : Type*} (t : Finset ι) (X : Matrix n s ℝ)
    (g : ι → Matrix n s ℝ) :
    frobeniusInner X (∑ j ∈ t, g j) = ∑ j ∈ t, frobeniusInner X (g j) := by
  simp only [frobeniusInner_eq_sum, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := t)]

end Frobenius

/-! ### Global Krylov subspace and polynomial representation -/

section GlobalKrylov

/-- The order-$k$ global Krylov subspace
$\mathcal{K}_k(A, V) = \mathrm{span}_{\mathbb{R}}\{V, AV, \dots, A^{k-1}V\}
\le \mathbb{R}^{n \times s}$ (Definition 2.1). -/
@[nolint defsWithUnderscore]
def globalKrylovSubspace {n s : Type*} [Fintype n] (A : Matrix n n ℝ) (V : Matrix n s ℝ)
    (k : ℕ) : Submodule ℝ (Matrix n s ℝ) :=
  Module.End.krylovSubspace (Matrix.mulLeftLinearMap ℝ s A) V k

/-- Definitional expansion of `globalKrylovSubspace`. -/
theorem globalKrylovSubspace_def {n s : Type*} [Fintype n] (A : Matrix n n ℝ) (V : Matrix n s ℝ)
    (k : ℕ) :
    globalKrylovSubspace A V k =
      Module.End.krylovSubspace (Matrix.mulLeftLinearMap ℝ s A) V k := by rfl

@[simp]
theorem globalKrylovSubspace_zero {n s : Type*} [Fintype n] (A : Matrix n n ℝ)
    (V : Matrix n s ℝ) :
    globalKrylovSubspace A V 0 = ⊥ :=
  Module.End.krylovSubspace_zero _ _

/-- Polynomial evaluation of `Matrix.mulLeftLinearMap ℝ s A` equals left multiplication by
`aeval A p`. -/
theorem aeval_mulLeftLinearMap_apply {n s : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : ℝ[X]) (V : Matrix n s ℝ) :
    (aeval (Matrix.mulLeftLinearMap ℝ s A) p) V = aeval A p * V := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [map_add, map_add, LinearMap.add_apply, ihp, ihq, Matrix.add_mul]
  | monomial k c =>
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
        Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

/-- Characterization of $\mathcal{K}_k(A, V)$ via polynomials of degree strictly less than $k$
(Remark 2.1). -/
theorem mem_globalKrylovSubspace_iff_exists_poly {n s : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (V Z : Matrix n s ℝ) (k : ℕ) :
    Z ∈ globalKrylovSubspace A V k ↔ ∃ p : ℝ[X], p.degree < k ∧ aeval A p * V = Z := by
  rw [globalKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  simp only [aeval_mulLeftLinearMap_apply, Polynomial.mem_degreeLT]

/-- Iterates $A^j V$ with $j < k$ belong to $\mathcal{K}_k(A, V)$. -/
theorem pow_mul_mem_globalKrylovSubspace {n s : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (V : Matrix n s ℝ) {j k : ℕ} (hj : j < k) :
    A ^ j * V ∈ globalKrylovSubspace A V k := by
  rw [← Matrix.mulLeftLinearMap_apply (A ^ j) V, ← Matrix.mulLeftLinearMap_pow]
  exact Module.End.pow_apply_mem_krylovSubspace (Matrix.mulLeftLinearMap ℝ s A) V hj

/-- Left-multiplying $\mathcal{K}_k(A, V)$ by $A$ maps into $\mathcal{K}_{k+1}(A, V)$. -/
theorem mul_mem_globalKrylovSubspace_succ {n s : Type*} [Fintype n]
    {A : Matrix n n ℝ} {V Z : Matrix n s ℝ} {k : ℕ}
    (hZ : Z ∈ globalKrylovSubspace A V k) :
    A * Z ∈ globalKrylovSubspace A V (k + 1) := by
  classical
  obtain ⟨p, hp, rfl⟩ := (mem_globalKrylovSubspace_iff_exists_poly A V Z k).mp hZ
  refine (mem_globalKrylovSubspace_iff_exists_poly A V (A * (aeval A p * V)) (k + 1)).mpr
    ⟨X * p, ?_, ?_⟩
  · calc
      (X * p).degree ≤ X.degree + p.degree := Polynomial.degree_mul_le X p
      _ = 1 + p.degree := by rw [Polynomial.degree_X]
      _ < 1 + (k : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hp
      _ = ((k + 1 : ℕ) : WithBot ℕ) := by norm_cast; ring
  · simp [map_mul, Matrix.mul_assoc]

end GlobalKrylov

/-! ### Block horizontal concatenation, Kronecker product, and diamond product -/

section Diamond

/-- Inner diamond product $Y^T \diamond \mathcal{Z} \in \mathbb{R}^{r \times m}$ whose $(i, j)$
entry is $\langle Y_i, \mathcal{Z}_j \rangle_F$ (Definition 2.2). -/
@[nolint defsWithUnderscore]
noncomputable def diamondInner {n s : Type*} [Fintype n] [Fintype s] {r m : ℕ}
    (Y : Fin r → Matrix n s ℝ) (Z : Fin m → Matrix n s ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ frobeniusInner (Y i) (Z j)

/-- Entrywise evaluation of `diamondInner`. -/
@[simp, grind =]
theorem diamondInner_apply {n s : Type*} [Fintype n] [Fintype s] {r m : ℕ}
    (Y : Fin r → Matrix n s ℝ) (Z : Fin m → Matrix n s ℝ) (i : Fin r) (j : Fin m) :
    diamondInner Y Z i j = frobeniusInner (Y i) (Z j) := by rfl

/-- `diamondInner V V = 1` iff `V` is Frobenius-orthonormal. -/
theorem diamondInner_self_eq_one_iff {n s : Type*} [Fintype n] [Fintype s] {k : ℕ}
    (V : Fin k → Matrix n s ℝ) :
    diamondInner V V = 1 ↔ Matrix.IsFrobeniusOrthonormal V := by
  rw [Matrix.isFrobeniusOrthonormal_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa only [diamondInner_apply, frobeniusInner_eq_inner, Matrix.one_apply] using
      congrFun (congrFun h i) j
  · ext i j
    simpa only [diamondInner_apply, frobeniusInner_eq_inner, Matrix.one_apply] using h i j

/-- Right block linear combination $\mathcal{V} \diamond H$ for
$V : \mathrm{Fin}\, r \to \mathbb{R}^{n \times s}$ and $H \in \mathbb{R}^{r \times m}$, defined by
$(\mathcal{V} \diamond H)_j = \sum_{i=1}^r H_{i,j} V_i$. -/
@[nolint defsWithUnderscore]
def diamondMul {n s : Type*} {r m : ℕ} (V : Fin r → Matrix n s ℝ) (H : Matrix (Fin r) (Fin m) ℝ) :
    Fin m → Matrix n s ℝ :=
  fun j ↦ ∑ i : Fin r, H i j • V i

/-- Evaluation of `diamondMul` at block index `j`. -/
theorem diamondMul_apply {n s : Type*} {r m : ℕ} (V : Fin r → Matrix n s ℝ)
    (H : Matrix (Fin r) (Fin m) ℝ) (j : Fin m) :
    diamondMul V H j = ∑ i : Fin r, H i j • V i := by rfl

/-- Horizontal concatenation realizes `diamondMul V H` via the Kronecker product
$H \otimes I_s$: `[V_1, ..., V_r] (H ⊗ I_s) = [∑_i H_{i,1} V_i, ..., ∑_i H_{i,m} V_i]`. -/
theorem blockHorizontal_diamondMul {n s : Type*} [Fintype s] [DecidableEq s] {r m : ℕ}
    (V : Fin r → Matrix n s ℝ) (H : Matrix (Fin r) (Fin m) ℝ) :
    Matrix.blockHorizontal (diamondMul V H) =
      Matrix.blockHorizontal V * (H ⊗ₖ (1 : Matrix s s ℝ)) :=
  (Matrix.blockHorizontal_mul_kronecker_one V H).symm

/-- Bilinearity of `diamondInner` with `diamondMul`:
$Y^T \diamond (\mathcal{Z} \diamond H) = (Y^T \diamond \mathcal{Z}) H$. -/
theorem diamondInner_diamondMul {n s : Type*} [Fintype n] [Fintype s] {p r m : ℕ}
    (Y : Fin p → Matrix n s ℝ) (Z : Fin r → Matrix n s ℝ) (H : Matrix (Fin r) (Fin m) ℝ) :
    diamondInner Y (diamondMul Z H) = diamondInner Y Z * H := by
  ext i j
  simp only [diamondInner_apply, diamondMul_apply, frobeniusInner_sum_right,
    frobeniusInner_smul_right, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end Diamond

/-! ### Sketched Frobenius inner product and matrix subspace embeddings -/

section Sketched

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]

/-- Sketched Frobenius inner product
$\langle X, Y \rangle_\Theta = \mathrm{Trace}(X^T \Theta^T \Theta Y)
= \langle \Theta X, \Theta Y \rangle_F$ (Definition 3.3). -/
@[nolint defsWithUnderscore]
noncomputable def sketchedFrobeniusInner (Θ : Matrix ℓ n ℝ) (X Y : Matrix n s ℝ) : ℝ :=
  ((Θ * X)ᵀ * (Θ * Y)).trace

/-- `sketchedFrobeniusInner Θ X Y` equals `frobeniusInner (Θ * X) (Θ * Y)`. -/
@[simp, grind =]
theorem sketchedFrobeniusInner_eq_frobeniusInner (Θ : Matrix ℓ n ℝ) (X Y : Matrix n s ℝ) :
    sketchedFrobeniusInner Θ X Y = frobeniusInner (Θ * X) (Θ * Y) := by rfl

/-- `sketchedFrobeniusInner Θ X Y` equals `(Xᵀ * Θᵀ * Θ * Y).trace`. -/
theorem sketchedFrobeniusInner_eq_trace_mul (Θ : Matrix ℓ n ℝ) (X Y : Matrix n s ℝ) :
    sketchedFrobeniusInner Θ X Y = (Xᵀ * Θᵀ * Θ * Y).trace := by
  rw [sketchedFrobeniusInner, Matrix.transpose_mul, ← Matrix.mul_assoc (Xᵀ * Θᵀ)]

/-- Sketched Frobenius seminorm $\|X\|_\Theta = \|\Theta X\|_F$. -/
@[nolint defsWithUnderscore]
noncomputable def sketchedFrobeniusNorm (Θ : Matrix ℓ n ℝ) (X : Matrix n s ℝ) : ℝ :=
  frobeniusNorm (Θ * X)

/-- `sketchedFrobeniusNorm Θ X` equals the Frobenius norm `‖Θ * X‖`. -/
@[simp, grind =]
theorem sketchedFrobeniusNorm_eq_norm (Θ : Matrix ℓ n ℝ) (X : Matrix n s ℝ) :
    sketchedFrobeniusNorm Θ X = ‖Θ * X‖ :=
  frobeniusNorm_eq_norm (Θ * X)

/-- A family $Q_1, \dots, Q_k \in \mathbb{R}^{n \times s}$ is $\Theta$-orthonormal if
$\langle Q_i, Q_j \rangle_\Theta = \delta_{ij}$ for all $i, j$. -/
@[expose, nolint defsWithUnderscore]
def IsThetaOrthonormal {k : ℕ} (Θ : Matrix ℓ n ℝ) (Q : Fin k → Matrix n s ℝ) : Prop :=
  Matrix.IsFrobeniusOrthonormal fun i ↦ Θ * Q i

/-- Characterization of `IsThetaOrthonormal` via `Matrix.IsFrobeniusOrthonormal`. -/
theorem isThetaOrthonormal_iff {k : ℕ} (Θ : Matrix ℓ n ℝ) (Q : Fin k → Matrix n s ℝ) :
    IsThetaOrthonormal Θ Q ↔ Matrix.IsFrobeniusOrthonormal fun i ↦ Θ * Q i := Iff.rfl

/-- Sketched orthogonality $U \perp_\Theta V$, meaning $\langle U, V \rangle_\Theta = 0$
(Definition 3.4). -/
@[expose, nolint defsWithUnderscore]
def IsSketchedOrthogonal (Θ : Matrix ℓ n ℝ) (U V : Matrix n s ℝ) : Prop :=
  sketchedFrobeniusInner Θ U V = 0

/-- Characterization of `IsSketchedOrthogonal` via `frobeniusInner`. -/
theorem isSketchedOrthogonal_iff (Θ : Matrix ℓ n ℝ) (U V : Matrix n s ℝ) :
    IsSketchedOrthogonal Θ U V ↔ frobeniusInner (Θ * U) (Θ * V) = 0 := Iff.rfl

/-- Matrix $\varepsilon$-subspace embedding for
$\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$: $0 \le \varepsilon < 1$ and
$(1 - \varepsilon)\|V X\|_F^2 \le \|\Theta V X\|_F^2 \le (1 + \varepsilon)\|V X\|_F^2$
for all $X \in \mathbb{R}^{d \times s}$ (Definition 3.2). -/
@[expose, nolint defsWithUnderscore]
def IsMatrixSubspaceEmbedding {d : Type*} [Fintype d] (Θ : Matrix ℓ n ℝ)
    (V : Matrix n d ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ ∀ X : Matrix d s ℝ,
    (1 - ε) * ‖V * X‖ ^ 2 ≤ ‖Θ * (V * X)‖ ^ 2 ∧ ‖Θ * (V * X)‖ ^ 2 ≤ (1 + ε) * ‖V * X‖ ^ 2

/-- Equivalence between direct distortion factors $1 \pm \varepsilon$ and inverse distortion
factors $(1 \pm \varepsilon)^{-1}$ for matrix subspace embeddings. -/
theorem isMatrixSubspaceEmbedding_iff_inv_bounds {d : Type*} [Fintype d] (Θ : Matrix ℓ n ℝ)
    (V : Matrix n d ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsMatrixSubspaceEmbedding (s := s) Θ V ε ↔
      ∀ X : Matrix d s ℝ,
        (1 + ε)⁻¹ * ‖Θ * (V * X)‖ ^ 2 ≤ ‖V * X‖ ^ 2 ∧
          ‖V * X‖ ^ 2 ≤ (1 - ε)⁻¹ * ‖Θ * (V * X)‖ ^ 2 := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  simp only [IsMatrixSubspaceEmbedding, hε0, hε1, true_and]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := h X
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ h1p]
      linarith
    · rw [le_inv_mul_iff₀ h1m]
      linarith
  · obtain ⟨hlo, hhi⟩ := h X
    rw [inv_mul_le_iff₀ h1p] at hlo
    rw [le_inv_mul_iff₀ h1m] at hhi
    exact ⟨by linarith, by linarith⟩

end Sketched

end Papers.arxiv_2602_14786

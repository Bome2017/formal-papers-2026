module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.FiniteSpectrum

/-!
# Permutation Matrices, Gram and Frame Operators, and Spectral Resolutions

Core operator-theoretic definitions and spectral decomposition lemmas for `arXiv:2602.02224v1`:
permutation matrices $P_\gamma$, the Gram matrix $M = W^\top W$, the activation-space frame
operator $F = W W^\top$, permutation covariance of $M$ and invariance of $F$, and the orthogonal
spectral resolution $A = \sum_{\mu \in \mathcal{E}} \mu E_\mu$ of real symmetric matrices via the
continuous functional calculus.

## Main declarations

* `Papers.arxiv_2602_02224.permMat`, `Papers.arxiv_2602_02224.permMat_mul_transpose`,
  `Papers.arxiv_2602_02224.transpose_mul_permMat`, `Papers.arxiv_2602_02224.inv_permMat`:
  permutation matrix $(P_\gamma)_{ij} = \delta_{i, \gamma(j)}$ and orthogonality
  $P_\gamma \in O(V)$.
* `Papers.arxiv_2602_02224.gramMatrix`, `Papers.arxiv_2602_02224.frameMatrix`,
  `Papers.arxiv_2602_02224.gramMatrix_mul_permMat`,
  `Papers.arxiv_2602_02224.frameMatrix_mul_permMat`: Gram and frame matrices, column-frame
  bridges, and permutation behavior.
* `Papers.arxiv_2602_02224.eigenvalueFinset`, `Papers.arxiv_2602_02224.posEigenvalueFinset`,
  `Papers.arxiv_2602_02224.spectralProj`: distinct real eigenvalues and orthogonal spectral
  projectors $E_\mu = \mathbf{1}_{\{\mu\}}(A)$.
* `Papers.arxiv_2602_02224.sum_spectralProj`,
  `Papers.arxiv_2602_02224.eq_sum_smul_spectralProj`,
  `Papers.arxiv_2602_02224.mem_range_spectralProj_iff`,
  `Papers.arxiv_2602_02224.toEuclideanLin_spectralProj_zero`: orthogonal spectral resolution and
  zero-eigenspace kernel projection.

## Source correspondence

From `arXiv:2602.02224v1`:
* Section 2.2 (`paper_components/2_warm_up.tex`, lines 80–88) and Appendix A.1 (Lemma A.1,
  `paper_components/7_appendix.tex`, lines 8–19): `permMat`, `permMat_mul_transpose`,
  `transpose_mul_permMat`, `permMat_mem_orthogonalGroup`, `inv_permMat`, `gramMatrix_mul_permMat`,
  `frameMatrix_mul_permMat`, `frameMatrix_eq_sum_vecMulVec`.
* Appendix B (Lemma B.1, `paper_components/7_appendix.tex`,
  lines 175–191): `posSemidef_gramMatrix`, `isSymm_spectralProj`, `spectralProj_mul_self`,
  `spectralProj_mul_of_ne`, `sum_spectralProj`, `mul_spectralProj`, `spectralProj_mul`,
  `eq_sum_smul_spectralProj`, `toEuclideanLin_spectralProj_zero`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2602_02224

open scoped InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

/-! ### Permutation Matrices, Gram Matrices, and Frame Operators -/

section BasicCarriers

variable {m n V : Type*}

/-- The permutation matrix $P_\gamma \in \mathbb{R}^{V \times V}$ with entries
$(P_\gamma)_{ij} = \delta_{i, \gamma(j)}$. -/
def permMat [DecidableEq V] (γ : Equiv.Perm V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = γ j then 1 else 0

lemma permMat_def [DecidableEq V] (γ : Equiv.Perm V) :
    permMat γ = Matrix.of fun i j ↦ if i = γ j then 1 else 0 := rfl

@[simp, grind =]
lemma permMat_apply [DecidableEq V] (γ : Equiv.Perm V) (i j : V) :
    permMat γ i j = if i = γ j then 1 else 0 := rfl

/-- Connection between `permMat γ` and Mathlib's `Equiv.Perm.permMatrix`. -/
lemma permMat_eq_permMatrix_inv [DecidableEq V] (γ : Equiv.Perm V) :
    permMat γ = (γ⁻¹).permMatrix ℝ := by
  ext i j
  simp only [permMat_apply, PEquiv.toMatrix_toPEquiv_apply, Equiv.Perm.inv_def, Pi.single_apply]
  have h : (i = γ j) ↔ (j = γ.symm i) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  by_cases hij : j = γ.symm i <;> simp [h, hij]

@[simp]
lemma permMat_one [DecidableEq V] : permMat (1 : Equiv.Perm V) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

lemma permMat_mul [Fintype V] [DecidableEq V] (γ τ : Equiv.Perm V) :
    permMat (γ * τ) = permMat γ * permMat τ := by
  ext i j
  simp only [permMat_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  have h : ∀ k : V, (if i = γ k then (1 : ℝ) else 0) * (if k = τ j then 1 else 0) =
      if k = τ j then (if i = γ (τ j) then 1 else 0) else 0 := fun k ↦ by
    by_cases hk : k = τ j <;> simp [hk]
  simp_rw [h]
  by_cases hij : i = γ (τ j) <;> simp [hij]

@[simp]
lemma permMat_inv [DecidableEq V] (γ : Equiv.Perm V) :
    permMat γ⁻¹ = (permMat γ)ᵀ := by
  ext i j
  simp only [permMat_apply, Matrix.transpose_apply, Equiv.Perm.inv_def]
  have h : (i = γ.symm j) ↔ (j = γ i) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  by_cases hij : j = γ i <;> simp [h, hij]

/-- Orthogonality $P_\gamma P_\gamma^\top = I$ of a permutation matrix. -/
@[simp]
theorem permMat_mul_transpose [Fintype V] [DecidableEq V] (γ : Equiv.Perm V) :
    permMat γ * (permMat γ)ᵀ = 1 := by
  rw [← permMat_inv, ← permMat_mul, mul_inv_cancel, permMat_one]

/-- Orthogonality $P_\gamma^\top P_\gamma = I$ of a permutation matrix. -/
@[simp]
theorem transpose_mul_permMat [Fintype V] [DecidableEq V] (γ : Equiv.Perm V) :
    (permMat γ)ᵀ * permMat γ = 1 := by
  rw [← permMat_inv, ← permMat_mul, inv_mul_cancel, permMat_one]

/-- Every permutation matrix $P_\gamma$ belongs to the real orthogonal group $O(V)$. -/
theorem permMat_mem_orthogonalGroup [Fintype V] [DecidableEq V] (γ : Equiv.Perm V) :
    permMat γ ∈ Matrix.orthogonalGroup V ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact permMat_mul_transpose γ

/-- Inverse identity $P_\gamma^{-1} = P_\gamma^\top$ for permutation matrices. -/
theorem inv_permMat [Fintype V] [DecidableEq V] (γ : Equiv.Perm V) :
    (permMat γ)⁻¹ = (permMat γ)ᵀ :=
  Matrix.inv_eq_right_inv (permMat_mul_transpose γ)

/-- Matrix-vector action $(P_\gamma x)_i = x_{\gamma^{-1}(i)}$. -/
@[simp]
lemma permMat_mulVec [Fintype V] [DecidableEq V] (γ : Equiv.Perm V) (x : V → ℝ) (i : V) :
    (permMat γ *ᵥ x) i = x (γ⁻¹ i) := by
  simp only [Matrix.mulVec, dotProduct, permMat_apply]
  have h : ∀ j : V, (if i = γ j then (1 : ℝ) else 0) * x j = if j = γ⁻¹ i then x j else 0 := by
    intro j
    have heq : (i = γ j) ↔ (j = γ⁻¹ i) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
    by_cases hj : j = γ⁻¹ i <;> simp [heq, hj]
  simp_rw [h]
  simp

/-- The Gram matrix $M = W^\top W \in \mathbb{R}^{n \times n}$ of a real weight matrix
$W \in \mathbb{R}^{m \times n}$. -/
def gramMatrix [Fintype m] (W : Matrix m n ℝ) : Matrix n n ℝ := Wᵀ * W

lemma gramMatrix_def [Fintype m] (W : Matrix m n ℝ) : gramMatrix W = Wᵀ * W := rfl

lemma gramMatrix_eq_gram_frameCol [Fintype m] (W : Matrix m n ℝ) :
    gramMatrix W = Matrix.gram ℝ (Matrix.frameCol W) := by
  simpa [gramMatrix] using (Matrix.gram_frameCol_eq_conjTranspose_mul W).symm

@[simp, grind =]
lemma gramMatrix_apply [Fintype m] (W : Matrix m n ℝ) (i j : n) :
    gramMatrix W i j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
  rw [gramMatrix_eq_gram_frameCol, Matrix.gram_apply]

lemma gramMatrix_diag_eq_norm_sq [Fintype m] (W : Matrix m n ℝ) (i : n) :
    gramMatrix W i i = ‖Matrix.frameCol W i‖ ^ 2 := by
  rw [gramMatrix_apply, real_inner_self_eq_norm_sq]

lemma isSymm_gramMatrix [Fintype m] (W : Matrix m n ℝ) : (gramMatrix W).IsSymm := by
  change (Wᵀ * W)ᵀ = Wᵀ * W; simp

lemma isHermitian_gramMatrix [Fintype m] (W : Matrix m n ℝ) : (gramMatrix W).IsHermitian :=
  isSymm_gramMatrix W

/-- The Gram matrix $M = W^\top W$ is symmetric positive semidefinite. -/
theorem posSemidef_gramMatrix [Fintype m] [Finite n] (W : Matrix m n ℝ) :
    (gramMatrix W).PosSemidef := by
  cases nonempty_fintype n
  exact Matrix.posSemidef_conjTranspose_mul_self W

/-- The activation-space frame operator matrix $F = W W^\top \in \mathbb{R}^{m \times m}$. -/
def frameMatrix [Fintype n] (W : Matrix m n ℝ) : Matrix m m ℝ := W * Wᵀ

lemma frameMatrix_def [Fintype n] (W : Matrix m n ℝ) : frameMatrix W = W * Wᵀ := rfl

lemma isSymm_frameMatrix [Fintype n] (W : Matrix m n ℝ) : (frameMatrix W).IsSymm := by
  change (W * Wᵀ)ᵀ = W * Wᵀ; simp

lemma isHermitian_frameMatrix [Fintype n] (W : Matrix m n ℝ) : (frameMatrix W).IsHermitian :=
  isSymm_frameMatrix W

/-- The frame matrix $F = W W^\top$ is symmetric positive semidefinite. -/
theorem posSemidef_frameMatrix [Finite m] [Fintype n] (W : Matrix m n ℝ) :
    (frameMatrix W).PosSemidef := by
  cases nonempty_fintype m
  exact Matrix.posSemidef_self_mul_conjTranspose W

/-- The Euclidean linear map of `frameMatrix W` agrees with `TauCeti.frameOperator` on the columns
`Matrix.frameCol W`. -/
theorem toEuclideanLin_frameMatrix [Fintype m] [DecidableEq m] [Fintype n] (W : Matrix m n ℝ) :
    (frameMatrix W).toEuclideanLin = TauCeti.frameOperator ℝ (Matrix.frameCol W) := by
  refine LinearMap.ext fun x ↦ PiLp.ext fun a ↦ ?_
  simp only [frameMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, TauCeti.frameOperator_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.frameCol_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Rank-one outer-product decomposition $F = \sum_{i} W_i W_i^\top$. -/
theorem frameMatrix_eq_sum_vecMulVec [Fintype n] (W : Matrix m n ℝ) :
    frameMatrix W = ∑ i : n, Matrix.vecMulVec (fun a ↦ W a i) (fun a ↦ W a i) := by
  ext a b; simp [frameMatrix, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Trace of the frame operator equals the sum of squared column norms. -/
theorem trace_frameMatrix [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    (frameMatrix W).trace = ∑ i : n, ‖Matrix.frameCol W i‖ ^ 2 := by
  have hcol : ∀ i : n, ‖Matrix.frameCol W i‖ ^ 2 = ∑ a : m, W a i * W a i := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq]
  simp_rw [hcol]
  exact Finset.sum_comm

/-- Relabeling feature columns via $W \mapsto W P_\gamma$ conjugates the Gram matrix as
$M \mapsto P_\gamma^\top M P_\gamma$. -/
theorem gramMatrix_mul_permMat [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (γ : Equiv.Perm n) :
    gramMatrix (W * permMat γ) = (permMat γ)ᵀ * gramMatrix W * permMat γ := by
  simp [gramMatrix, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Relabeling feature columns via $W \mapsto W P_\gamma$ leaves the frame operator
$F = W W^\top$ invariant. -/
@[simp]
theorem frameMatrix_mul_permMat [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (γ : Equiv.Perm n) :
    frameMatrix (W * permMat γ) = frameMatrix W := by
  calc (W * permMat γ) * (W * permMat γ)ᵀ
      = W * (permMat γ * (permMat γ)ᵀ) * Wᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = frameMatrix W := by rw [permMat_mul_transpose, Matrix.mul_one, frameMatrix]

end BasicCarriers

/-! ### Spectral Resolution of Real Symmetric Matrices -/

section SpectralResolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of distinct real eigenvalues (real spectrum) of a square real matrix `A`. -/
def eigenvalueFinset (A : Matrix ι ι ℝ) : Finset ℝ :=
  A.finite_real_spectrum.toFinset

lemma eigenvalueFinset_def (A : Matrix ι ι ℝ) :
    eigenvalueFinset A = A.finite_real_spectrum.toFinset := rfl

@[simp, grind =]
lemma mem_eigenvalueFinset_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ eigenvalueFinset A ↔ μ ∈ spectrum ℝ A :=
  Set.Finite.mem_toFinset _

/-- The finite set $\mathcal{E}_+$ of strictly positive distinct real eigenvalues of `A`. -/
def posEigenvalueFinset (A : Matrix ι ι ℝ) : Finset ℝ :=
  (eigenvalueFinset A).filter (0 < ·)

lemma posEigenvalueFinset_def (A : Matrix ι ι ℝ) :
    posEigenvalueFinset A = (eigenvalueFinset A).filter (0 < ·) := rfl

@[simp, grind =]
lemma mem_posEigenvalueFinset_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ posEigenvalueFinset A ↔ μ ∈ spectrum ℝ A ∧ 0 < μ := by
  simp [posEigenvalueFinset]

lemma eigenvalueFinset_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : μ ∈ eigenvalueFinset A) : 0 ≤ μ :=
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hA) (mem_eigenvalueFinset_iff.mp hμ)

/-- The spectral projector $E_\mu = \mathbf{1}_{\{\mu\}}(A)$ onto the $\mu$-eigenspace of a
real symmetric matrix `A`, defined via the continuous functional calculus. -/
def spectralProj (A : Matrix ι ι ℝ) (μ : ℝ) : Matrix ι ι ℝ :=
  cfc (({μ} : Set ℝ).indicator 1) A

lemma spectralProj_def (A : Matrix ι ι ℝ) (μ : ℝ) :
    spectralProj A μ = cfc (({μ} : Set ℝ).indicator 1) A := rfl

/-- Every spectral projector `spectralProj A μ` is symmetric. -/
theorem isHermitian_spectralProj (A : Matrix ι ι ℝ) (μ : ℝ) :
    (spectralProj A μ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

/-- Transpose symmetry $E_\mu^\top = E_\mu$ of `spectralProj A μ`. -/
theorem isSymm_spectralProj (A : Matrix ι ι ℝ) (μ : ℝ) :
    (spectralProj A μ).IsSymm :=
  isHermitian_spectralProj A μ

@[simp]
lemma transpose_spectralProj (A : Matrix ι ι ℝ) (μ : ℝ) :
    (spectralProj A μ)ᵀ = spectralProj A μ :=
  isSymm_spectralProj A μ

/-- Every spectral projector `spectralProj A μ` of a symmetric matrix is positive semidefinite. -/
theorem posSemidef_spectralProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    (spectralProj A μ).PosSemidef := by
  have : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  rw [spectralProj, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Idempotence $E_\mu^2 = E_\mu$ of the spectral projector. -/
@[simp]
theorem spectralProj_mul_self (A : Matrix ι ι ℝ) (μ : ℝ) :
    spectralProj A μ * spectralProj A μ = spectralProj A μ := by
  by_cases hA : IsSelfAdjoint A
  · rw [spectralProj, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x = μ <;> simp [hx]
  · simp [spectralProj, cfc_apply_of_not_predicate A hA]

/-- Mutual orthogonality $E_\mu E_\nu = 0$ for $\mu \neq \nu$. -/
theorem spectralProj_mul_of_ne (A : Matrix ι ι ℝ) {μ ν : ℝ} (h : μ ≠ ν) :
    spectralProj A μ * spectralProj A ν = 0 := by
  by_cases hA : IsSelfAdjoint A
  · rw [spectralProj, spectralProj, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    calc cfc (fun x ↦ (({μ} : Set ℝ).indicator 1 x) * (({ν} : Set ℝ).indicator 1 x)) A
        = cfc (0 : ℝ → ℝ) A := cfc_congr fun x _ ↦ by
            by_cases hx : x = μ
            · subst hx; simp [h]
            · simp [hx]
      _ = 0 := cfc_zero ℝ A
  · simp [spectralProj, cfc_apply_of_not_predicate A hA]

/-- Outside `eigenvalueFinset A`, `spectralProj A μ = 0`. -/
theorem spectralProj_eq_zero_of_notMem {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : μ ∉ eigenvalueFinset A) : spectralProj A μ = 0 := by
  have hμ' : μ ∉ spectrum ℝ A := by simpa using hμ
  by_cases hA : IsSelfAdjoint A
  · rw [spectralProj]
    calc cfc (({μ} : Set ℝ).indicator 1) A = cfc (0 : ℝ → ℝ) A :=
          cfc_congr fun x hx ↦
            Set.indicator_of_notMem (fun h : x ∈ ({μ} : Set ℝ) ↦ hμ' (h ▸ hx)) 1
      _ = 0 := cfc_zero ℝ A
  · simp [spectralProj, cfc_apply_of_not_predicate A hA]

/-- Lagrange basis representation of `spectralProj A μ` for
$\mu \in \mathrm{eigenvalueFinset}(A)$. -/
theorem spectralProj_eq_aeval_lagrangeBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {μ : ℝ} (hμ : μ ∈ eigenvalueFinset A) :
    spectralProj A μ = Polynomial.aeval A (Lagrange.basis (eigenvalueFinset A) id μ) := by
  classical
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hsub : spectrum ℝ A ⊆ (eigenvalueFinset A : Set ℝ) := fun _ hx ↦ by simpa using hx
  rw [spectralProj, TauCeti.cfc_eq_sum_smul_aeval_lagrangeBasis _ hsub hsa]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro ν _ hνμ; simp [Ne.symm hνμ]
  · intro h; exact absurd hμ h

private lemma sum_cfc_eq_cfc_sum {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : Finset ℝ)
    (g : ℝ → ℝ → ℝ) :
    ∑ μ ∈ s, cfc (g μ) A = cfc (fun x ↦ ∑ μ ∈ s, g μ x) A := by
  have : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hadd := cfc_add (a := A) (f := g a) (g := fun x ↦ ∑ μ ∈ t, g μ x)
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    rw [Finset.sum_cons, ih, ← hadd]
    exact cfc_congr fun x _ ↦ by classical simp [hat]

/-- Completeness $\sum_{\mu \in \mathcal{E}} E_\mu = I$ of the spectral projectors of a
symmetric matrix `A`. -/
theorem sum_spectralProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ μ ∈ eigenvalueFinset A, spectralProj A μ = 1 := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  simp only [spectralProj]
  rw [sum_cfc_eq_cfc_sum hA]
  calc cfc (fun x ↦ ∑ μ ∈ eigenvalueFinset A, ({μ} : Set ℝ).indicator (1 : ℝ → ℝ) x) A
      = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := cfc_congr fun x hx ↦ by
          rw [Finset.sum_eq_single x]
          · simp
          · intro μ _ hμx; simp [Ne.symm hμx]
          · intro hx'; exact absurd (mem_eigenvalueFinset_iff.mpr hx) hx'
    _ = 1 := cfc_const_one ℝ A hsa

/-- Eigenvalue action $A E_\mu = \mu E_\mu$. -/
theorem mul_spectralProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    A * spectralProj A μ = μ • spectralProj A μ := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  rw [spectralProj, hA.mul_cfc, ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ
  · subst hx; simp
  · simp [hx]

/-- Eigenvalue action $E_\mu A = \mu E_\mu$. -/
theorem spectralProj_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProj A μ * A = μ • spectralProj A μ := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  rw [spectralProj, hA.cfc_mul, ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ
  · subst hx; simp [mul_comm]
  · simp [hx]

/-- Orthogonal spectral decomposition $A = \sum_{\mu \in \mathcal{E}} \mu E_\mu$ of a symmetric
matrix `A`. -/
theorem eq_sum_smul_spectralProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = ∑ μ ∈ eigenvalueFinset A, μ • spectralProj A μ := by
  calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * ∑ μ ∈ eigenvalueFinset A, spectralProj A μ := by rw [sum_spectralProj hA]
    _ = ∑ μ ∈ eigenvalueFinset A, A * spectralProj A μ := Matrix.mul_sum _ _ _
    _ = ∑ μ ∈ eigenvalueFinset A, μ • spectralProj A μ :=
        Finset.sum_congr rfl fun μ _ ↦ mul_spectralProj hA μ

/-- Positive-spectrum decomposition $A = \sum_{\mu \in \mathcal{E}_+} \mu E_\mu$ of a symmetric
positive semidefinite matrix `A`. -/
theorem eq_sum_posEigenvalueFinset_smul_spectralProj {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A = ∑ μ ∈ posEigenvalueFinset A, μ • spectralProj A μ := by
  conv_lhs => rw [eq_sum_smul_spectralProj hA.isHermitian]
  rw [posEigenvalueFinset]
  symm
  refine Finset.sum_filter_of_ne fun μ hμ hne ↦ ?_
  have h0 : 0 ≤ μ := eigenvalueFinset_nonneg_of_posSemidef hA hμ
  exact lt_of_le_of_ne h0 fun h ↦ hne (by simp [← h])

/-- Spectral expansion of `cfc f A` over `eigenvalueFinset A`. -/
theorem cfc_eq_sum_eigenvalueFinset_smul_spectralProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f A = ∑ μ ∈ eigenvalueFinset A, f μ • spectralProj A μ := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hterm : ∀ μ : ℝ, f μ • spectralProj A μ =
      cfc (fun x ↦ f μ * ({μ} : Set ℝ).indicator 1 x) A := fun μ ↦ by
    rw [spectralProj, ← cfc_smul (f μ) _ A (A.finite_real_spectrum.continuousOn _)]
    rfl
  simp_rw [hterm]
  rw [sum_cfc_eq_cfc_sum hA]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx; simp [Ne.symm hμx]
  · intro hx'; exact absurd (mem_eigenvalueFinset_iff.mpr hx) hx'

/-- Positive-spectrum expansion of `cfc f A` when `f 0 = 0` and `A` is positive semidefinite. -/
theorem cfc_eq_sum_posEigenvalueFinset_smul_spectralProj {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f A = ∑ μ ∈ posEigenvalueFinset A, f μ • spectralProj A μ := by
  rw [cfc_eq_sum_eigenvalueFinset_smul_spectralProj hA.isHermitian f, posEigenvalueFinset]
  symm
  refine Finset.sum_filter_of_ne fun μ hμ hne ↦ ?_
  have h0 : 0 ≤ μ := eigenvalueFinset_nonneg_of_posSemidef hA hμ
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp [hf0] at hne
  · exact hpos

/-- Positive-spectrum power identity $A^r = \sum_{\mu \in \mathcal{E}_+} \mu^r E_\mu$ for
$r \ge 1$. -/
theorem pow_eq_sum_posEigenvalueFinset_smul_spectralProj {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {r : ℕ} (hr : 1 ≤ r) :
    A ^ r = ∑ μ ∈ posEigenvalueFinset A, μ ^ r • spectralProj A μ := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian
  have hpow : cfc (fun x : ℝ ↦ x ^ r) A = A ^ r := cfc_pow_id A r hsa
  rw [← hpow]
  exact cfc_eq_sum_posEigenvalueFinset_smul_spectralProj hA _
    (zero_pow (Nat.one_le_iff_ne_zero.mp hr))

/-- Spectral expansion $A^+ = \sum_{\mu \in \mathcal{E}_+} \mu^{-1} E_\mu$ of the Moore--Penrose
pseudoinverse of a symmetric positive semidefinite matrix `A`. -/
theorem hermitianPseudoInverse_eq_sum_posEigenvalueFinset {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.hermitianPseudoInverse = ∑ μ ∈ posEigenvalueFinset A, μ⁻¹ • spectralProj A μ := by
  rw [Matrix.hermitianPseudoInverse_def]
  exact cfc_eq_sum_posEigenvalueFinset_smul_spectralProj hA (fun x : ℝ ↦ x⁻¹) inv_zero

/-- Spectral expansion $P_{\mathrm{Im}(A)} = \sum_{\mu \in \mathcal{E}_+} E_\mu$ of the orthogonal
range projector of a symmetric positive semidefinite matrix `A`. -/
theorem hermitianRangeProj_eq_sum_posEigenvalueFinset {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.hermitianRangeProj = ∑ μ ∈ posEigenvalueFinset A, spectralProj A μ := by
  rw [Matrix.hermitianRangeProj_eq_cfc_indicator hA.isHermitian,
    cfc_eq_sum_posEigenvalueFinset_smul_spectralProj hA
      (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1) (by simp)]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hpos : μ ≠ 0 := (mem_posEigenvalueFinset_iff.mp hμ).2.ne'
  simp [hpos]

/-- Relationship $I - E_0 = \sum_{\mu \in \mathcal{E}_+} E_\mu$ for positive semidefinite `A`. -/
theorem one_sub_spectralProj_zero_eq_sum_posEigenvalueFinset {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    1 - spectralProj A 0 = ∑ μ ∈ posEigenvalueFinset A, spectralProj A μ := by
  rw [← sum_spectralProj hA.isHermitian]
  by_cases h0 : (0 : ℝ) ∈ eigenvalueFinset A
  · rw [posEigenvalueFinset]
    have hfilt : (eigenvalueFinset A).filter (0 < ·) = (eigenvalueFinset A).erase 0 := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨hm, hp⟩ ↦ ⟨hp.ne', hm⟩, fun ⟨hne, hm⟩ ↦ ⟨hm, ?_⟩⟩
      exact lt_of_le_of_ne (eigenvalueFinset_nonneg_of_posSemidef hA hm) (Ne.symm hne)
    rw [hfilt, ← Finset.add_sum_erase _ _ h0, add_sub_cancel_left]
  · rw [spectralProj_eq_zero_of_notMem h0, sub_zero, posEigenvalueFinset]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext μ
    simp only [Finset.mem_filter, iff_self_and]
    intro hm
    exact lt_of_le_of_ne (eigenvalueFinset_nonneg_of_posSemidef hA hm) (fun h ↦ h0 (h ▸ hm))

/-- A vector $v \in \mathbb{R}^\iota$ lies in $\mathrm{range}(E_\mu)$ iff $A v = \mu v$. -/
theorem mem_range_spectralProj_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ)
    (v : EuclideanSpace ℝ ι) :
    v ∈ LinearMap.range (spectralProj A μ).toEuclideanLin ↔ A.toEuclideanLin v = μ • v := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [← toEuclideanLin_mul_apply, mul_spectralProj hA μ, map_smul, LinearMap.smul_apply]
  · intro hv
    refine ⟨v, ?_⟩
    have hsum : v = ∑ ν ∈ eigenvalueFinset A, (spectralProj A ν).toEuclideanLin v := by
      have := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin v) (sum_spectralProj hA).symm
      simpa [map_sum] using this
    have kill : ∀ ν, ν ≠ μ → (spectralProj A ν).toEuclideanLin v = 0 := fun ν hνμ ↦ by
      have h1 : (spectralProj A ν * A).toEuclideanLin v =
          μ • (spectralProj A ν).toEuclideanLin v := by
        rw [toEuclideanLin_mul_apply, hv, map_smul]
      have h2 : (spectralProj A ν * A).toEuclideanLin v =
          ν • (spectralProj A ν).toEuclideanLin v := by
        rw [spectralProj_mul hA ν, map_smul, LinearMap.smul_apply]
      have hsub : (ν - μ) • (spectralProj A ν).toEuclideanLin v = 0 := by
        rw [sub_smul, ← h2, h1, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hνμ)
    by_cases hμ : μ ∈ eigenvalueFinset A
    · conv_rhs => rw [hsum]
      rw [Finset.sum_eq_single μ]
      · exact fun ν _ hνμ ↦ kill ν hνμ
      · intro h; exact absurd hμ h
    · have hv0 : v = 0 := by
        rw [hsum]
        exact Finset.sum_eq_zero fun ν hν ↦ kill ν (fun h ↦ hμ (h ▸ hν))
      simp [hv0]

/-- `spectralProj A μ` is nonzero if and only if $\mu \in \mathrm{eigenvalueFinset}(A)$. -/
theorem spectralProj_ne_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ℝ} :
    spectralProj A μ ≠ 0 ↔ μ ∈ eigenvalueFinset A := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (spectralProj_eq_zero_of_notMem hnot), fun hμ ↦ ?_⟩
  rw [mem_eigenvalueFinset_iff] at hμ
  have heig : Module.End.HasEigenvalue A.toEuclideanLin μ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    have hspec : spectrum ℝ A.toEuclideanLin = spectrum ℝ A :=
      AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℝ).toBasis) A
    rwa [hspec]
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  obtain ⟨u, hu⟩ := (mem_range_spectralProj_iff hA μ v).mpr hv_mem
  intro hzero
  rw [hzero, map_zero, LinearMap.zero_apply] at hu
  exact hv_ne hu.symm

/-- For any symmetric matrix `A`, `spectralProj A 0` is the orthogonal projection onto
$\ker(A)$. -/
theorem toEuclideanLin_spectralProj_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (spectralProj A 0).toEuclideanLin = (LinearMap.ker A.toEuclideanLin).starProjection := by
  have hp : (spectralProj A 0).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨LinearMap.ext fun x ↦ ?_,
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj A 0)⟩
    change (spectralProj A 0).toEuclideanLin ((spectralProj A 0).toEuclideanLin x) = _
    rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
  have hr : LinearMap.range (spectralProj A 0).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
    ext v; rw [mem_range_spectralProj_iff hA 0 v, zero_smul, LinearMap.mem_ker]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection _) (by simpa using hr)

/-- Quadratic form identity $x^\top E_\mu x = \|E_\mu x\|^2$ for orthogonal spectral projectors. -/
theorem inner_spectralProj_self (A : Matrix ι ι ℝ) (μ : ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (spectralProj A μ).toEuclideanLin x⟫_ℝ = ‖(spectralProj A μ).toEuclideanLin x‖ ^ 2 := by
  have hsym : (spectralProj A μ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj A μ)
  have hidem : (spectralProj A μ).toEuclideanLin ((spectralProj A μ).toEuclideanLin x) =
      (spectralProj A μ).toEuclideanLin x := by
    rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
  calc ⟪x, (spectralProj A μ).toEuclideanLin x⟫_ℝ
      = ⟪x, (spectralProj A μ).toEuclideanLin ((spectralProj A μ).toEuclideanLin x)⟫_ℝ := by
          rw [hidem]
    _ = ⟪(spectralProj A μ).toEuclideanLin x, (spectralProj A μ).toEuclideanLin x⟫_ℝ :=
          (hsym _ _).symm
    _ = ‖(spectralProj A μ).toEuclideanLin x‖ ^ 2 := real_inner_self_eq_norm_sq _

end SpectralResolution

end Papers.arxiv_2602_02224

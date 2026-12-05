module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengchang Chen, "A Spectral-Domain
   Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse Problems",
   arXiv:2607.26951, https://arxiv.org/abs/2607.26951. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Unitary Diagonalization and Analytical Singular Value Decomposition

This module formalizes Sections 2 and 3 of Shengchang Chen, *"A Spectral-Domain Pseudo-Inverse
Construction Method for Unitary Diagonalizable Linear Inverse Problems"* (`arXiv:2607.26951v1`), in
standard Lean axioms.

We develop the rectangular and square ordered singular value decompositions over $\mathbb{C}$,
orthonormal column bases of unitary matrices, uniqueness of ordered singular values and the matrix
rank identity, unitary diagonalizability $G = T^{\mathrm{H}} \Lambda T$ and its equivalence with
matrix normality, and the analytical singular value decomposition $G = U \Sigma V^{\mathrm{H}}$
with $U = T^{\mathrm{H}} P$, $\Sigma = \mathrm{diag}(|\lambda_k|)$, and $V = T^{\mathrm{H}}$,
together with its permutation-sorted ordered form and complex-phase necessity witness.

## Main declarations

- `Papers.arxiv_2607_26951.rectDiag`, `Papers.arxiv_2607_26951.diagonal_eq_rectDiag`: rectangular
  real diagonal matrix $\Sigma \in \mathbb{R}^{m \times n}$ indexed by `Fin (min m n)`.
- `Papers.arxiv_2607_26951.IsOrderedSVD`, `Papers.arxiv_2607_26951.exists_isOrderedSVD`: ordered
  singular value decomposition $A = U \Sigma V^{\mathrm{H}}$ for arbitrary
  $A \in \mathbb{C}^{m \times n}$.
- `Papers.arxiv_2607_26951.unitaryColsBasis`,
  `Papers.arxiv_2607_26951.orthonormal_cols_of_mem_unitaryGroup`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.orthonormal_cols_left`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.orthonormal_cols_right`: the columns of any unitary matrix
  form an orthonormal basis of Euclidean space.
- `Papers.arxiv_2607_26951.IsOrderedSVD.singularValues_eq`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.card_ne_zero_eq_rank`: every ordered SVD recovers the
  operator singular values and counts the matrix rank via its nonzero singular values.
- `Papers.arxiv_2607_26951.IsSquareOrderedSVD`,
  `Papers.arxiv_2607_26951.isSquareOrderedSVD_iff_isOrderedSVD`,
  `Papers.arxiv_2607_26951.IsSquareOrderedSVD.singularValues_eq`,
  `Papers.arxiv_2607_26951.IsSquareOrderedSVD.card_ne_zero_eq_rank`: square specialization of the
  ordered SVD.
- `Papers.arxiv_2607_26951.isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup`,
  `Papers.arxiv_2607_26951.mul_mem_unitaryGroup`,
  `Papers.arxiv_2607_26951.mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose`: inverse,
  product closure, and two-sided conjugate-transpose characterization of unitary matrices.
- `Papers.arxiv_2607_26951.IsDiagByUnitary`,
  `Papers.arxiv_2607_26951.IsUnitarilyDiagonalizable`,
  `Papers.arxiv_2607_26951.isUnitarilyDiagonalizable_iff_isStarNormal`: unitary diagonalization
  $G = T^{\mathrm{H}} \Lambda T$, algebraic closure under adjoints, products, and Gram operators,
  and equivalence with `IsStarNormal G`.
- `Papers.arxiv_2607_26951.spectralPhase`, `Papers.arxiv_2607_26951.spectralPhaseDiag`,
  `Papers.arxiv_2607_26951.spectralModDiag`,
  `Papers.arxiv_2607_26951.spectralPhaseDiag_mul_spectralModDiag`,
  `Papers.arxiv_2607_26951.analyticLeftUnitary`,
  `Papers.arxiv_2607_26951.analyticRightUnitary`: analytical phase factors $p_k$, diagonal
  matrices $P$ and $\Sigma$, and singular unitary factors $U = T^{\mathrm{H}} P$ and
  $V = T^{\mathrm{H}}$.
- `Papers.arxiv_2607_26951.IsUnorderedSVD`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.analytic_svd_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isUnorderedSVD_analytic`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.card_norm_ne_zero_eq_rank`: analytical singular value
  factorization and spectral rank identity for unitarily diagonalizable matrices.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.isSquareOrderedSVD_of_antitone`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.singularValues_eq_of_antitone`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_perm_isSquareOrderedSVD`: ordered analytical SVD
  under nonincreasing eigenvalue moduli and unitary permutation sorting for arbitrary complex
  spectra.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.eq_conjTranspose_mul_spectralModDiag_iff`,
  `Papers.arxiv_2607_26951.exists_isDiagByUnitary_ne_conjTranspose_mul_spectralModDiag`:
  characterization of when the phase matrix $P$ can be omitted ($G = T^{\mathrm{H}} |\Lambda| T$)
  and concrete $2 \times 2$ complex-spectrum counterexample with eigenvalues $i$ and $-1$.

## Source correspondence

- Section 2.1, Definition 2.1 (`arXiv:2607.26951v1`, lines 89–95):
  `Papers.arxiv_2607_26951.rectDiag`, `Papers.arxiv_2607_26951.IsOrderedSVD`,
  `Papers.arxiv_2607_26951.exists_isOrderedSVD`, `Papers.arxiv_2607_26951.IsSquareOrderedSVD`,
  `Papers.arxiv_2607_26951.isSquareOrderedSVD_iff_isOrderedSVD`.
- Section 2.1, SVD Properties 1–3 (`arXiv:2607.26951v1`, lines 97–105):
  `Papers.arxiv_2607_26951.unitaryColsBasis`,
  `Papers.arxiv_2607_26951.orthonormal_cols_of_mem_unitaryGroup`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.orthonormal_cols_left`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.orthonormal_cols_right`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.singularValues_eq`,
  `Papers.arxiv_2607_26951.IsOrderedSVD.card_ne_zero_eq_rank`.
- Section 2.1, Unitary inverse and product (`arXiv:2607.26951v1`, lines 107–109):
  `Papers.arxiv_2607_26951.isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup`,
  `Papers.arxiv_2607_26951.mul_mem_unitaryGroup`.
- Section 2.2, Definitions 2.2 and 2.3 (`arXiv:2607.26951v1`, lines 113–122):
  `Papers.arxiv_2607_26951.mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary`,
  `Papers.arxiv_2607_26951.IsUnitarilyDiagonalizable`,
  `Papers.arxiv_2607_26951.isUnitarilyDiagonalizable_iff_isStarNormal`.
- Section 3, Theorem 1 and Remarks 2–3 (`arXiv:2607.26951v1`, lines 125–155, 159–162):
  `Papers.arxiv_2607_26951.spectralPhase`, `Papers.arxiv_2607_26951.spectralPhaseDiag`,
  `Papers.arxiv_2607_26951.spectralModDiag`,
  `Papers.arxiv_2607_26951.spectralPhaseDiag_mul_spectralModDiag`,
  `Papers.arxiv_2607_26951.analyticLeftUnitary`,
  `Papers.arxiv_2607_26951.analyticRightUnitary`, `Papers.arxiv_2607_26951.IsUnorderedSVD`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.analytic_svd_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isUnorderedSVD_analytic`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.card_norm_ne_zero_eq_rank`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isSquareOrderedSVD_of_antitone`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.singularValues_eq_of_antitone`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_perm_isSquareOrderedSVD`.
- Section 3, Remark 1 (`arXiv:2607.26951v1`, line 157):
  `Papers.arxiv_2607_26951.spectralPhase_eq_one_iff`,
  `Papers.arxiv_2607_26951.spectralPhaseDiag_eq_one_iff`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.eq_conjTranspose_mul_spectralModDiag_iff`,
  `Papers.arxiv_2607_26951.exists_isDiagByUnitary_ne_conjTranspose_mul_spectralModDiag`.
-/

public section

namespace Papers.arxiv_2607_26951

open Matrix

/-- The unit-modulus spectral phase factor of a complex number, equal to $z / |z|$ for $z \neq 0$
and $1$ at $z = 0$. -/
noncomputable def spectralPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma spectralPhase_def (z : ℂ) : spectralPhase z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by rfl

@[simp, grind =]
theorem spectralPhase_zero : spectralPhase 0 = 1 := by simp [spectralPhase]

/-- For a nonzero complex number $z$, `spectralPhase z` equals $z / |z|$. -/
theorem spectralPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : spectralPhase z = z / (‖z‖ : ℂ) := by
  simp [spectralPhase, hz]

@[simp]
theorem norm_spectralPhase (z : ℂ) : ‖spectralPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [spectralPhase_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- Every spectral phase factor lies in the complex unit circle `unitary ℂ`. -/
theorem spectralPhase_mem_unitary (z : ℂ) : spectralPhase z ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have h1 : star (spectralPhase z) * spectralPhase z = 1 := by
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, norm_spectralPhase]
    simp
  exact ⟨h1, by rwa [mul_comm]⟩

@[simp]
theorem spectralPhase_mul_norm (z : ℂ) : spectralPhase z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [spectralPhase_of_ne_zero hz,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

@[simp]
theorem norm_mul_spectralPhase (z : ℂ) : (‖z‖ : ℂ) * spectralPhase z = z := by
  rw [mul_comm, spectralPhase_mul_norm]

/-- Multiplying the conjugate of `spectralPhase z` on the left by `spectralPhase z` gives $1$. -/
theorem star_spectralPhase_mul_self (z : ℂ) : star (spectralPhase z) * spectralPhase z = 1 :=
  (Unitary.mem_iff.mp (spectralPhase_mem_unitary z)).1

/-- Multiplying `spectralPhase z` on the right by its conjugate gives $1$. -/
theorem spectralPhase_mul_star_self (z : ℂ) : spectralPhase z * star (spectralPhase z) = 1 :=
  (Unitary.mem_iff.mp (spectralPhase_mem_unitary z)).2

/-- The spectral phase of $z \in \mathbb{C}$ equals $1$ if and only if $z = |z|$ as a complex
number (i.e., $z$ is real and nonnegative). -/
theorem spectralPhase_eq_one_iff (z : ℂ) : spectralPhase z = 1 ↔ z = (‖z‖ : ℂ) := by
  refine ⟨fun h ↦ by simpa [h] using (spectralPhase_mul_norm z).symm, fun hz ↦ ?_⟩
  by_cases h0 : z = 0
  · simp [h0]
  · rw [spectralPhase_of_ne_zero h0]
    nth_rw 1 [hz]
    exact div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))

/-! ### Rectangular Diagonal Matrices and Ordered Singular Value Decomposition -/

section RectSVD

/-- The $m \times n$ real rectangular diagonal matrix whose $k$-th main-diagonal entry is
$\sigma_k$ for $k < \min(m, n)$ and whose off-diagonal entries vanish. -/
def rectDiag {m n : ℕ} (σ : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : (i : ℕ) = (j : ℕ) then σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ else 0

lemma rectDiag_def {m n : ℕ} (σ : Fin (min m n) → ℝ) :
    rectDiag σ = Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if h : (i : ℕ) = (j : ℕ) then σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ else 0 := by rfl

@[simp, grind =]
theorem rectDiag_apply {m n : ℕ} (σ : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag σ i j =
      if h : (i : ℕ) = (j : ℕ) then σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ else 0 := by rfl

@[simp]
theorem rectDiag_zero {m n : ℕ} : rectDiag (0 : Fin (min m n) → ℝ) = 0 := by ext; simp

/-- On square $N \times N$ matrices, `Matrix.diagonal σ` coincides with `rectDiag` along the
canonical index cast `Fin (min N N) → Fin N`. -/
theorem diagonal_eq_rectDiag {N : ℕ} (σ : Fin N → ℝ) :
    diagonal σ = rectDiag (σ ∘ Fin.cast (min_self N)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [hij, hval]

/-- An ordered singular value decomposition $A = U \Sigma V^{\mathrm{H}}$ of an $m \times n$
complex matrix, with unitary $U \in U(m)$ and $V \in U(n)$ and nonincreasing nonnegative singular
values $\sigma_0 \ge \sigma_1 \ge \cdots \ge 0$ along the main diagonal of $\Sigma$. -/
def IsOrderedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U ∈ unitaryGroup (Fin m) ℂ ∧ V ∈ unitaryGroup (Fin n) ℂ ∧
    (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ A = U * (rectDiag σ).map Complex.ofReal * Vᴴ

lemma isOrderedSVD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℂ) :
    IsOrderedSVD A U σ V =
      (U ∈ unitaryGroup (Fin m) ℂ ∧ V ∈ unitaryGroup (Fin n) ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ A = U * (rectDiag σ).map Complex.ofReal * Vᴴ) := by rfl

@[grind =]
theorem isOrderedSVD_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℂ) :
    IsOrderedSVD A U σ V ↔
      U ∈ unitaryGroup (Fin m) ℂ ∧ V ∈ unitaryGroup (Fin n) ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ A = U * (rectDiag σ).map Complex.ofReal * Vᴴ := by rfl

/-- The left factor $U$ in an ordered SVD belongs to the unitary group. -/
theorem IsOrderedSVD.left_mem_unitaryGroup {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) : U ∈ unitaryGroup (Fin m) ℂ := h.1

/-- The right factor $V$ in an ordered SVD belongs to the unitary group. -/
theorem IsOrderedSVD.right_mem_unitaryGroup {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) : V ∈ unitaryGroup (Fin n) ℂ := h.2.1

/-- Every singular value in an ordered SVD is nonnegative. -/
theorem IsOrderedSVD.nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) (k : Fin (min m n)) : 0 ≤ σ k := h.2.2.1 k

/-- The singular values in an ordered SVD are arranged in nonincreasing order. -/
theorem IsOrderedSVD.antitone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) : Antitone σ := h.2.2.2.1

/-- The matrix factorization $A = U \Sigma V^{\mathrm{H}}$ of an ordered SVD. -/
theorem IsOrderedSVD.eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) : A = U * (rectDiag σ).map Complex.ofReal * Vᴴ := h.2.2.2.2

/-- Every $m \times n$ complex matrix admits an ordered singular value decomposition
$A = U \Sigma V^{\mathrm{H}}$. -/
theorem exists_isOrderedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℂ),
      IsOrderedSVD A U σ V := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let f := EuclideanSpace.basisFun (Fin m) ℂ
  obtain ⟨U₀, V₀, hA⟩ :=
    (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcE : (V₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := rfl
  have hcF : (U₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) =
      U₀.toLinearEquiv.toLinearMap := rfl
  rw [hcE, hcF] at hA
  let U : Matrix (Fin m) (Fin m) ℂ := U₀.toMatrix f.toBasis f.toBasis
  let W : Matrix (Fin n) (Fin n) ℂ := V₀.toMatrix e.toBasis e.toBasis
  have hU : U ∈ unitaryGroup (Fin m) ℂ := U₀.toMatrix_mem_unitaryGroup f f
  have hW : W ∈ unitaryGroup (Fin n) ℂ := V₀.toMatrix_mem_unitaryGroup e e
  let σ : Fin (min m n) → ℝ := fun k ↦ (toEuclideanLin A).singularValues k
  refine ⟨U, σ, Wᴴ, hU, Unitary.star_mem hW,
    fun k ↦ (toEuclideanLin A).singularValues_nonneg k,
    fun i j hij ↦ (toEuclideanLin A).singularValues_antitone hij, ?_⟩
  rw [conjTranspose_conjTranspose]
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  nth_rw 1 [toEuclideanLin_eq_toLin_orthonormal] at hmat
  rw [LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, ← Matrix.mul_assoc] at hmat
  rw [hmat]
  refine congrArg (· * W) (congrArg (U * ·) ?_)
  ext j i
  simp only [of_apply, map_apply, rectDiag_apply]
  split_ifs with hji
  · simp [σ, hji]
  · simp

end RectSVD

/-! ### Orthonormal Column Bases and Uniqueness of Singular Values -/

section UnitaryColumns

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The orthonormal basis of `EuclideanSpace ℂ n` formed by the columns of a unitary matrix
$U \in U(n)$. -/
noncomputable def unitaryColsBasis {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
  (EuclideanSpace.basisFun n ℂ).map (UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩)

lemma unitaryColsBasis_def {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    unitaryColsBasis hU =
      (EuclideanSpace.basisFun n ℂ).map (UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩) := by rfl

@[simp, grind =]
theorem unitaryColsBasis_apply {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (j : n) :
    unitaryColsBasis hU j = WithLp.toLp 2 (U.col j) := by
  rw [unitaryColsBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
    UnitaryGroup.toLinearIsometryEquiv_single]

/-- Coercing `unitaryColsBasis` to a function yields the Euclidean column vectors of $U$. -/
theorem coe_unitaryColsBasis {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ⇑(unitaryColsBasis hU) = fun j : n ↦ WithLp.toLp 2 (U.col j) :=
  funext (unitaryColsBasis_apply hU)

/-- The columns of any unitary matrix $U \in U(n)$ form an orthonormal family in
`EuclideanSpace ℂ n`. -/
theorem orthonormal_cols_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    Orthonormal ℂ (fun j : n ↦ WithLp.toLp 2 (U.col j)) := by
  simpa only [← coe_unitaryColsBasis hU] using (unitaryColsBasis hU).orthonormal

end UnitaryColumns

section OrderedSVDProperties

/-- The columns of the left unitary factor $U$ in an ordered SVD are orthonormal in
`EuclideanSpace ℂ (Fin m)` and form `unitaryColsBasis h.left_mem_unitaryGroup`. -/
theorem IsOrderedSVD.orthonormal_cols_left {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) :
    Orthonormal ℂ (fun j : Fin m ↦ WithLp.toLp 2 (U.col j)) :=
  orthonormal_cols_of_mem_unitaryGroup h.left_mem_unitaryGroup

/-- The columns of the right unitary factor $V$ in an ordered SVD are orthonormal in
`EuclideanSpace ℂ (Fin n)` and form `unitaryColsBasis h.right_mem_unitaryGroup`. -/
theorem IsOrderedSVD.orthonormal_cols_right {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) :
    Orthonormal ℂ (fun j : Fin n ↦ WithLp.toLp 2 (V.col j)) :=
  orthonormal_cols_of_mem_unitaryGroup h.right_mem_unitaryGroup

private lemma conjTranspose_mul_map_rectDiag {m n : ℕ} (σ : Fin (min m n) → ℝ) :
    ((rectDiag σ).map Complex.ofReal)ᴴ * (rectDiag σ).map Complex.ofReal =
      diagonal (fun i : Fin n ↦
        if hi : (i : ℕ) < min m n then ((σ ⟨i, hi⟩ ^ 2 : ℝ) : ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [reduceIte]
    by_cases hi : (i : ℕ) < m
    · simp only [lt_min hi i.isLt, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [conjTranspose_apply, ← Complex.ofReal_mul, sq]
      · exact fun l _ hl ↦ by simp [conjTranspose_apply, Fin.val_ne_of_ne hl]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · simp only [show ¬ (i : ℕ) < min m n from fun hlt ↦ hi (hlt.trans_le (min_le_left m n)),
        ↓reduceDIte]
      exact Finset.sum_eq_zero fun l _ ↦ by
        simp [conjTranspose_apply, show (l : ℕ) ≠ i from fun h ↦ hi (h ▸ l.isLt)]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : (l : ℕ) = (i : ℕ)
    · simp [conjTranspose_apply,
        show (l : ℕ) ≠ j from fun hval ↦ hij (Fin.ext (hli.symm.trans hval))]
    · simp [conjTranspose_apply, hli]

/-- In any ordered singular value decomposition $A = U \Sigma V^{\mathrm{H}}$, the diagonal entries
$\sigma_k$ are uniquely determined as the operator singular values of $A$. -/
theorem IsOrderedSVD.singularValues_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) (k : Fin (min m n)) :
    σ k = (toEuclideanLin A).singularValues k := by
  let R : Matrix (Fin m) (Fin n) ℂ := (rectDiag σ).map Complex.ofReal
  have hsv_eq : (toEuclideanLin A).singularValues = (toEuclideanLin R).singularValues := by
    rw [h.eq]
    have h1 := singularValues_toEuclideanLin_mul_unitary
      (U * R) ⟨Vᴴ, Unitary.star_mem h.right_mem_unitaryGroup⟩
    have h2 := singularValues_toEuclideanLin_unitary_mul R ⟨U, h.left_mem_unitaryGroup⟩
    exact h1.trans h2
  rw [hsv_eq]
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let μ : Fin n → ℝ := fun i ↦ if hi : (i : ℕ) < min m n then σ ⟨i, hi⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    simp only [μ]
    split_ifs with hj hi hi
    · exact pow_le_pow_left₀ (h.nonneg _) (h.antitone (Fin.mk_le_mk.mpr hij)) 2
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · exact sq_nonneg _
    · exact le_refl 0
  have hRR : Rᴴ * R = diagonal (fun j : Fin n ↦ (μ j : ℂ)) := by
    rw [conjTranspose_mul_map_rectDiag σ]; congr 1; ext j; dsimp only [μ]; split_ifs <;> simp
  have heig : ∀ i : Fin n,
      (LinearMap.adjoint (toEuclideanLin R) ∘ₗ toEuclideanLin R) (e i) = (μ i : ℂ) • e i := by
    intro i
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same, hRR]
    change toEuclideanLin (diagonal fun j : Fin n ↦ (μ j : ℂ)) (e i) = (μ i : ℂ) • e i
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun j ↦ (μ j : ℂ)) i
  let kn : Fin n := ⟨k, k.isLt.trans_le (min_le_right m n)⟩
  have hsq := (toEuclideanLin R).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    e hμ_anti heig kn
  have hμ_kn : μ kn = σ k ^ 2 := by
    dsimp only [μ, kn]
    split_ifs with hlt
    · rfl
    · exact absurd k.isLt hlt
  rw [hμ_kn] at hsq
  exact (sq_eq_sq₀ (h.nonneg k) ((toEuclideanLin R).singularValues_nonneg k)).mp hsq.symm

/-- In any ordered singular value decomposition $A = U \Sigma V^{\mathrm{H}}$, the number of
nonzero singular values equals the rank of $A$. -/
theorem IsOrderedSVD.card_ne_zero_eq_rank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {σ : Fin (min m n) → ℝ} {V : Matrix (Fin n) (Fin n) ℂ}
    (h : IsOrderedSVD A U σ V) :
    (Finset.univ.filter fun k : Fin (min m n) ↦ σ k ≠ 0).card = A.rank := by
  let T := toEuclideanLin A
  have hr_eq : A.rank = Module.finrank ℂ (LinearMap.range T) :=
    A.rank_eq_finrank_range_toEuclideanLin
  have hr_le_n : Module.finrank ℂ (LinearMap.range T) ≤ n := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using T.finrank_range_le
  have hr_le_m : Module.finrank ℂ (LinearMap.range T) ≤ m := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range T)
  have hr_le : A.rank ≤ min m n := hr_eq ▸ le_min hr_le_m hr_le_n
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  have hmap : (Finset.univ.filter fun k : Fin (min m n) ↦ σ k ≠ 0).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.range A.rank := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    refine ⟨?_, fun hj ↦ ⟨⟨j, hj.trans_le hr_le⟩, ?_, rfl⟩⟩
    · rintro ⟨k, hk, rfl⟩
      rwa [h.singularValues_eq k, ne_eq, T.singularValues_eq_zero_iff_le_finrank_range,
        ← hr_eq, not_le] at hk
    · rwa [h.singularValues_eq, ne_eq, T.singularValues_eq_zero_iff_le_finrank_range,
        ← hr_eq, not_le]
  rw [hmap, Finset.card_range]

end OrderedSVDProperties

/-! ### Square Ordered SVD and Unitary Group Properties -/

section SquareOrderedSVD

/-- Square ordered singular value decomposition $G = U \mathrm{diag}(\sigma) V^{\mathrm{H}}$ of an
$N \times N$ complex matrix, with unitary $U, V \in U(N)$ and nonincreasing nonnegative singular
values $\sigma : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def IsSquareOrderedSVD {N : ℕ} (G U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℝ)
    (V : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U ∈ unitaryGroup (Fin N) ℂ ∧ V ∈ unitaryGroup (Fin N) ℂ ∧
    (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ

lemma isSquareOrderedSVD_def {N : ℕ} (G U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℝ)
    (V : Matrix (Fin N) (Fin N) ℂ) :
    IsSquareOrderedSVD G U σ V =
      (U ∈ unitaryGroup (Fin N) ℂ ∧ V ∈ unitaryGroup (Fin N) ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ) := by rfl

@[grind =]
theorem isSquareOrderedSVD_iff {N : ℕ} (G U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℝ)
    (V : Matrix (Fin N) (Fin N) ℂ) :
    IsSquareOrderedSVD G U σ V ↔
      U ∈ unitaryGroup (Fin N) ℂ ∧ V ∈ unitaryGroup (Fin N) ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := by rfl

/-- The left factor $U$ in a square ordered SVD belongs to the unitary group. -/
theorem IsSquareOrderedSVD.left_mem_unitaryGroup {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V) :
    U ∈ unitaryGroup (Fin N) ℂ := h.1

/-- The right factor $V$ in a square ordered SVD belongs to the unitary group. -/
theorem IsSquareOrderedSVD.right_mem_unitaryGroup {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V) :
    V ∈ unitaryGroup (Fin N) ℂ := h.2.1

/-- Every singular value in a square ordered SVD is nonnegative. -/
theorem IsSquareOrderedSVD.nonneg {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V)
    (k : Fin N) : 0 ≤ σ k := h.2.2.1 k

/-- The singular values in a square ordered SVD are nonincreasing. -/
theorem IsSquareOrderedSVD.antitone {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V) :
    Antitone σ := h.2.2.2.1

/-- Factorization $G = U \mathrm{diag}(\sigma) V^{\mathrm{H}}$ of a square ordered SVD. -/
theorem IsSquareOrderedSVD.eq {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V) :
    G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := h.2.2.2.2

/-- Equivalence between `IsSquareOrderedSVD` and `IsOrderedSVD` for square
$N \times N$ matrices. -/
theorem isSquareOrderedSVD_iff_isOrderedSVD {N : ℕ} (G U : Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin N → ℝ) (V : Matrix (Fin N) (Fin N) ℂ) :
    IsSquareOrderedSVD G U σ V ↔ IsOrderedSVD G U (σ ∘ Fin.cast (min_self N)) V := by
  let e : Fin (min N N) ≃o Fin N := Fin.castOrderIso (min_self N)
  have hdiag : diagonal (fun k ↦ (σ k : ℂ)) =
      (rectDiag (σ ∘ Fin.cast (min_self N))).map Complex.ofReal := by
    rw [← diagonal_eq_rectDiag σ, diagonal_map Complex.ofReal_zero]
  have hnn : (∀ k : Fin N, 0 ≤ σ k) ↔ ∀ k : Fin (min N N), 0 ≤ (σ ∘ e) k :=
    ⟨fun h k ↦ h (e k), fun h k ↦ by simpa [e] using h (e.symm k)⟩
  have hanti : Antitone σ ↔ Antitone (σ ∘ e) :=
    ⟨fun h ↦ h.comp_monotone e.monotone, fun h i j hij ↦ by
      simpa using h (e.symm.monotone hij)⟩
  rw [isSquareOrderedSVD_iff, isOrderedSVD_iff, hnn, hanti, hdiag]
  rfl

/-- Every square ordered SVD determines the operator singular values of $G$. -/
theorem IsSquareOrderedSVD.singularValues_eq {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V)
    (k : Fin N) : σ k = (toEuclideanLin G).singularValues k := by
  simpa using ((isSquareOrderedSVD_iff_isOrderedSVD G U σ V).mp h).singularValues_eq
    (Fin.cast (min_self N).symm k)

/-- In any square ordered SVD of $G$, the number of nonzero singular values equals `G.rank`. -/
theorem IsSquareOrderedSVD.card_ne_zero_eq_rank {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin N → ℝ} {V : Matrix (Fin N) (Fin N) ℂ} (h : IsSquareOrderedSVD G U σ V) :
    (Finset.univ.filter fun k : Fin N ↦ σ k ≠ 0).card = G.rank := by
  rw [← ((isSquareOrderedSVD_iff_isOrderedSVD G U σ V).mp h).card_ne_zero_eq_rank]
  exact Finset.card_bij (fun k _ ↦ Fin.cast (min_self N).symm k)
    (fun k hk ↦ by simpa using hk) (fun _ _ _ _ hEq ↦ by simpa using hEq)
    (fun j hj ↦ ⟨Fin.cast (min_self N) j, by simpa using hj, by simp⟩)

end SquareOrderedSVD

section UnitaryGroupBasic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square complex matrix $T$ is unitary if and only if $T^{\mathrm{H}} T = I$ and
$T T^{\mathrm{H}} = I$. -/
theorem mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose (T : Matrix n n ℂ) :
    T ∈ unitaryGroup n ℂ ↔ Tᴴ * T = 1 ∧ T * Tᴴ = 1 := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]

/-- Every unitary matrix $T$ is invertible and its nonsingular inverse is its conjugate transpose
$T^{-1} = T^{\mathrm{H}}$. -/
theorem isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) : IsUnit T ∧ T⁻¹ = Tᴴ := by
  obtain ⟨hleft, hright⟩ := (mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hT
  exact ⟨⟨⟨T, Tᴴ, hright, hleft⟩, rfl⟩, inv_eq_left_inv hleft⟩

/-- The product of two unitary matrices is unitary. -/
theorem mul_mem_unitaryGroup {T₁ T₂ : Matrix n n ℂ}
    (h₁ : T₁ ∈ unitaryGroup n ℂ) (h₂ : T₂ ∈ unitaryGroup n ℂ) : T₁ * T₂ ∈ unitaryGroup n ℂ :=
  Submonoid.mul_mem _ h₁ h₂

end UnitaryGroupBasic

/-! ### Unitary Diagonalization and Normal Matrix Equivalence -/

section UnitaryDiagonalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square complex matrix $G$ is diagonalized by a unitary matrix $T$ with transform-domain
spectral values $\lambda : n \to \mathbb{C}$ when $T \in U(n)$ and
$G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$. -/
def IsDiagByUnitary (G T : Matrix n n ℂ) (lam : n → ℂ) : Prop :=
  T ∈ unitaryGroup n ℂ ∧ G = Tᴴ * diagonal lam * T

lemma isDiagByUnitary_def (G T : Matrix n n ℂ) (lam : n → ℂ) :
    IsDiagByUnitary G T lam = (T ∈ unitaryGroup n ℂ ∧ G = Tᴴ * diagonal lam * T) := by rfl

@[simp, grind =]
theorem isDiagByUnitary_iff (G T : Matrix n n ℂ) (lam : n → ℂ) :
    IsDiagByUnitary G T lam ↔ T ∈ unitaryGroup n ℂ ∧ G = Tᴴ * diagonal lam * T := by rfl

/-- The transform matrix $T$ in `IsDiagByUnitary G T lam` is unitary. -/
theorem IsDiagByUnitary.mem_unitaryGroup {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : T ∈ unitaryGroup n ℂ := h.1

/-- The spectral decomposition $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$. -/
theorem IsDiagByUnitary.eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : G = Tᴴ * diagonal lam * T := h.2

/-- Conjugating $G$ into the transform domain recovers the spectral diagonal matrix:
$T G T^{\mathrm{H}} = \mathrm{diag}(\lambda)$. -/
theorem IsDiagByUnitary.mul_conjTranspose_eq_diagonal {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : T * G * Tᴴ = diagonal lam := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp h.mem_unitaryGroup).2
  calc T * G * Tᴴ = (T * Tᴴ) * diagonal lam * (T * Tᴴ) := by
          rw [h.eq]; simp only [Matrix.mul_assoc]
    _ = diagonal lam := by rw [hTT, Matrix.one_mul, Matrix.mul_one]

/-- Intertwining relation $T G = \mathrm{diag}(\lambda) T$ in the transform domain. -/
theorem IsDiagByUnitary.mul_eq_diagonal_mul {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : T * G = diagonal lam * T := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp h.mem_unitaryGroup).2
  rw [h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT, Matrix.one_mul]

/-- If $G$ is diagonalized by $T$ with spectral values $\lambda$, then $G^{\mathrm{H}}$ is
diagonalized by the same unitary $T$ with conjugate spectral values $\overline{\lambda}$. -/
theorem IsDiagByUnitary.conjTranspose {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : IsDiagByUnitary Gᴴ T (star lam) := by
  refine ⟨h.mem_unitaryGroup, ?_⟩
  rw [h.eq, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Two matrices diagonalized by the same unitary $T$ have product diagonalized by $T$ with
pointwise multiplied spectral values. -/
theorem IsDiagByUnitary.mul_same {G₁ G₂ T : Matrix n n ℂ} {lam₁ lam₂ : n → ℂ}
    (h₁ : IsDiagByUnitary G₁ T lam₁) (h₂ : IsDiagByUnitary G₂ T lam₂) :
    IsDiagByUnitary (G₁ * G₂) T (lam₁ * lam₂) := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp h₁.mem_unitaryGroup).2
  refine ⟨h₁.mem_unitaryGroup, ?_⟩
  calc G₁ * G₂ = Tᴴ * diagonal lam₁ * (T * Tᴴ) * diagonal lam₂ * T := by
          rw [h₁.eq, h₂.eq]; simp only [Matrix.mul_assoc]
    _ = Tᴴ * (diagonal lam₁ * diagonal lam₂) * T := by
          rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Tᴴ * diagonal (lam₁ * lam₂) * T := by rw [diagonal_mul_diagonal]; rfl

/-- If $G$ is diagonalized by $T$ with spectral values $\lambda_k$, then $G^{\mathrm{H}} G$ is
diagonalized by $T$ with nonnegative real spectral values $|\lambda_k|^2$. -/
theorem IsDiagByUnitary.conjTranspose_mul_self {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) :
    IsDiagByUnitary (Gᴴ * G) T (fun k ↦ ((‖lam k‖ ^ 2 : ℝ) : ℂ)) := by
  convert h.conjTranspose.mul_same h using 1
  ext k
  rw [Pi.mul_apply, Pi.star_apply, mul_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
  rfl

/-- If $G$ is diagonalized by $T$ with spectral values $\lambda_k$, then $G G^{\mathrm{H}}$ is
diagonalized by $T$ with nonnegative real spectral values $|\lambda_k|^2$. -/
theorem IsDiagByUnitary.mul_conjTranspose_self {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) :
    IsDiagByUnitary (G * Gᴴ) T (fun k ↦ ((‖lam k‖ ^ 2 : ℝ) : ℂ)) := by
  convert h.mul_same h.conjTranspose using 1
  ext k
  rw [Pi.mul_apply, Pi.star_apply, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
  rfl

/-- Every matrix diagonalizable by a unitary matrix is normal (`IsStarNormal`). -/
theorem IsDiagByUnitary.isStarNormal {G T : Matrix n n ℂ} {lam : n → ℂ}
    (h : IsDiagByUnitary G T lam) : IsStarNormal G := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
    h.conjTranspose_mul_self.eq, h.mul_conjTranspose_self.eq]

/-- Existential predicate asserting that $G \in M_n(\mathbb{C})$ admits a unitary diagonalization
$G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$ for some $T \in U(n)$ and
$\lambda : n \to \mathbb{C}$. -/
def IsUnitarilyDiagonalizable (G : Matrix n n ℂ) : Prop := ∃ T lam, IsDiagByUnitary G T lam

lemma isUnitarilyDiagonalizable_def (G : Matrix n n ℂ) :
    IsUnitarilyDiagonalizable G = ∃ T lam, IsDiagByUnitary G T lam := by rfl

@[grind =]
theorem isUnitarilyDiagonalizable_iff (G : Matrix n n ℂ) :
    IsUnitarilyDiagonalizable G ↔ ∃ T lam, IsDiagByUnitary G T lam := by rfl

/-- A complex square matrix is unitarily diagonalizable if and only if it is normal. -/
theorem isUnitarilyDiagonalizable_iff_isStarNormal (G : Matrix n n ℂ) :
    IsUnitarilyDiagonalizable G ↔ IsStarNormal G := by
  constructor
  · rintro ⟨T, lam, h⟩
    exact h.isStarNormal
  · intro hG
    obtain ⟨U, hU, d, hd⟩ :=
      (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star G).mp hG
    refine ⟨Uᴴ, d, Unitary.star_mem hU, ?_⟩
    simpa [star_eq_conjTranspose] using hd

end UnitaryDiagonalization

/-! ### Analytical Singular Value Decomposition of Unitarily Diagonalizable Matrices -/

section SpectralPhaseAndModDiag

variable {n : Type*} [DecidableEq n]

/-- The diagonal phase matrix $P = \mathrm{diag}(p_0, \ldots, p_{N-1})$ associated with a complex
spectral vector $\lambda$, where $p_k = \lambda_k / |\lambda_k|$ for $\lambda_k \neq 0$ and
$p_k = 1$ for $\lambda_k = 0$. -/
noncomputable def spectralPhaseDiag (lam : n → ℂ) : Matrix n n ℂ :=
  diagonal (fun k ↦ spectralPhase (lam k))

lemma spectralPhaseDiag_def (lam : n → ℂ) :
    spectralPhaseDiag lam = diagonal (fun k ↦ spectralPhase (lam k)) := by rfl

@[simp, grind =]
theorem spectralPhaseDiag_apply (lam : n → ℂ) (i j : n) :
    spectralPhaseDiag lam i j = if i = j then spectralPhase (lam i) else 0 := by
  rw [spectralPhaseDiag, diagonal_apply]

/-- The phase matrix `spectralPhaseDiag lam` equals the identity matrix if and only if every
spectral value satisfies $\lambda_k = |\lambda_k|$. -/
theorem spectralPhaseDiag_eq_one_iff (lam : n → ℂ) :
    spectralPhaseDiag lam = 1 ↔ ∀ k : n, lam k = (‖lam k‖ : ℂ) := by
  rw [spectralPhaseDiag, ← diagonal_one]
  refine ⟨fun h k ↦ ?_, fun h ↦ congrArg diagonal (funext fun k ↦
    (spectralPhase_eq_one_iff (lam k)).mpr (h k))⟩
  simpa only [diagonal_apply_eq, Pi.one_apply, spectralPhase_eq_one_iff] using
    congrFun (congrFun h k) k

/-- The real nonnegative diagonal matrix
$\Sigma = \mathrm{diag}(|\lambda_0|, \ldots, |\lambda_{N-1}|)$ of spectral moduli. -/
noncomputable def spectralModDiag (lam : n → ℂ) : Matrix n n ℝ := diagonal (fun k ↦ ‖lam k‖)

lemma spectralModDiag_def (lam : n → ℂ) : spectralModDiag lam = diagonal (fun k ↦ ‖lam k‖) := by
  rfl

@[simp, grind =]
theorem spectralModDiag_apply (lam : n → ℂ) (i j : n) :
    spectralModDiag lam i j = if i = j then ‖lam i‖ else 0 := by
  rw [spectralModDiag, diagonal_apply]

/-- Casting `spectralModDiag lam` from $\mathbb{R}$ to $\mathbb{C}$ yields the complex diagonal
matrix with entries $(|\lambda_k| : \mathbb{C})$. -/
theorem map_ofReal_spectralModDiag (lam : n → ℂ) :
    (spectralModDiag lam).map Complex.ofReal = diagonal (fun k ↦ (‖lam k‖ : ℂ)) := by
  rw [spectralModDiag, diagonal_map Complex.ofReal_zero]

end SpectralPhaseAndModDiag

section AnalyticSVD

/-- Analytical right singular matrix $V = T^{\mathrm{H}}$ (satisfying $V^{\mathrm{H}} = T$) of a
matrix $G = T^{\mathrm{H}} \Lambda T$. -/
def analyticRightUnitary {n : Type*} (T : Matrix n n ℂ) : Matrix n n ℂ := Tᴴ

lemma analyticRightUnitary_def {n : Type*} (T : Matrix n n ℂ) : analyticRightUnitary T = Tᴴ := by
  rfl

@[simp]
theorem conjTranspose_analyticRightUnitary {n : Type*} (T : Matrix n n ℂ) :
    (analyticRightUnitary T)ᴴ = T := conjTranspose_conjTranspose T

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any spectral vector $\lambda$, the diagonal phase matrix `spectralPhaseDiag lam` is
unitary. -/
theorem spectralPhaseDiag_mem_unitaryGroup (lam : n → ℂ) :
    spectralPhaseDiag lam ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose, spectralPhaseDiag,
    diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact ⟨(congrArg diagonal (funext fun k ↦
      star_spectralPhase_mul_self (lam k))).trans diagonal_one,
    (congrArg diagonal (funext fun k ↦
      spectralPhase_mul_star_self (lam k))).trans diagonal_one⟩

/-- Polar factorization of the spectral diagonal matrix: $P \Sigma = \Lambda$. -/
@[simp]
theorem spectralPhaseDiag_mul_spectralModDiag (lam : n → ℂ) :
    spectralPhaseDiag lam * (spectralModDiag lam).map Complex.ofReal = diagonal lam := by
  rw [spectralPhaseDiag, map_ofReal_spectralModDiag, diagonal_mul_diagonal]; simp

/-- Analytical left singular matrix $U = T^{\mathrm{H}} P$ associated with a unitary transform $T$
and spectral vector $\lambda$. -/
noncomputable def analyticLeftUnitary (T : Matrix n n ℂ) (lam : n → ℂ) : Matrix n n ℂ :=
  Tᴴ * spectralPhaseDiag lam

lemma analyticLeftUnitary_def (T : Matrix n n ℂ) (lam : n → ℂ) :
    analyticLeftUnitary T lam = Tᴴ * spectralPhaseDiag lam := by rfl

/-- Whenever $T$ is unitary, the analytical left singular matrix $U = T^{\mathrm{H}} P$ is
unitary. -/
theorem analyticLeftUnitary_mem_unitaryGroup {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) :
    analyticLeftUnitary T lam ∈ unitaryGroup n ℂ :=
  mul_mem_unitaryGroup (Unitary.star_mem hT) (spectralPhaseDiag_mem_unitaryGroup lam)

/-- Whenever $T$ is unitary, the analytical right singular matrix $V = T^{\mathrm{H}}$ is
unitary. -/
theorem analyticRightUnitary_mem_unitaryGroup {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ) :
    analyticRightUnitary T ∈ unitaryGroup n ℂ := Unitary.star_mem hT

/-- Unordered singular value factorization $G = U \mathrm{diag}(\sigma) V^{\mathrm{H}}$ of a
square complex matrix with unitary factors $U, V \in U(n)$ and nonnegative real diagonal entries
$\sigma_k \ge 0$. -/
def IsUnorderedSVD (G U : Matrix n n ℂ) (σ : n → ℝ) (V : Matrix n n ℂ) : Prop :=
  U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧
    (∀ k, 0 ≤ σ k) ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ

lemma isUnorderedSVD_def (G U : Matrix n n ℂ) (σ : n → ℝ) (V : Matrix n n ℂ) :
    IsUnorderedSVD G U σ V =
      (U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ) := by rfl

@[grind =]
theorem isUnorderedSVD_iff (G U : Matrix n n ℂ) (σ : n → ℝ) (V : Matrix n n ℂ) :
    IsUnorderedSVD G U σ V ↔
      U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧
        (∀ k, 0 ≤ σ k) ∧ G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := by rfl

/-- The left factor $U$ in an unordered SVD belongs to the unitary group. -/
theorem IsUnorderedSVD.left_mem_unitaryGroup {G U : Matrix n n ℂ} {σ : n → ℝ}
    {V : Matrix n n ℂ} (h : IsUnorderedSVD G U σ V) : U ∈ unitaryGroup n ℂ := h.1

/-- The right factor $V$ in an unordered SVD belongs to the unitary group. -/
theorem IsUnorderedSVD.right_mem_unitaryGroup {G U : Matrix n n ℂ} {σ : n → ℝ}
    {V : Matrix n n ℂ} (h : IsUnorderedSVD G U σ V) : V ∈ unitaryGroup n ℂ := h.2.1

/-- Every diagonal entry in an unordered SVD is nonnegative. -/
theorem IsUnorderedSVD.nonneg {G U : Matrix n n ℂ} {σ : n → ℝ}
    {V : Matrix n n ℂ} (h : IsUnorderedSVD G U σ V) (k : n) : 0 ≤ σ k := h.2.2.1 k

/-- The matrix factorization $G = U \mathrm{diag}(\sigma) V^{\mathrm{H}}$ of an unordered SVD. -/
theorem IsUnorderedSVD.eq {G U : Matrix n n ℂ} {σ : n → ℝ}
    {V : Matrix n n ℂ} (h : IsUnorderedSVD G U σ V) :
    G = U * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := h.2.2.2

/-- In any unordered singular value factorization $G = U \mathrm{diag}(\sigma) V^{\mathrm{H}}$, the
number of nonzero diagonal entries $\sigma_k \neq 0$ equals the matrix rank of $G$. -/
theorem IsUnorderedSVD.card_ne_zero_eq_rank {G U : Matrix n n ℂ} {σ : n → ℝ}
    {V : Matrix n n ℂ} (h : IsUnorderedSVD G U σ V) :
    (Finset.univ.filter fun k : n ↦ σ k ≠ 0).card = G.rank := by
  obtain ⟨hU, hV, -, hG⟩ := h
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp
    (isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup hU).1
  have hVh_det : IsUnit Vᴴ.det := (isUnit_iff_isUnit_det Vᴴ).mp
    (isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup (Unitary.star_mem hV)).1
  rw [hG, rank_mul_eq_left_of_isUnit_det Vᴴ _ hVh_det,
    rank_mul_eq_right_of_isUnit_det U _ hU_det, rank_diagonal, Fintype.card_subtype]
  congr 1
  ext k
  simp

/-- Explicit analytical singular value identity $G = U \Sigma V^{\mathrm{H}}$ for any matrix
$G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$ diagonalized by a unitary matrix $T$, with
$U = T^{\mathrm{H}} P$, $\Sigma = \mathrm{diag}(|\lambda_k|)$, and $V = T^{\mathrm{H}}$. -/
theorem IsDiagByUnitary.analytic_svd_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    G = analyticLeftUnitary T lam * (spectralModDiag lam).map Complex.ofReal *
      (analyticRightUnitary T)ᴴ := by
  calc G = Tᴴ * diagonal lam * T := hG.eq
    _ = Tᴴ * (spectralPhaseDiag lam * (spectralModDiag lam).map Complex.ofReal) * T := by
          rw [spectralPhaseDiag_mul_spectralModDiag]
    _ = analyticLeftUnitary T lam * (spectralModDiag lam).map Complex.ofReal *
          (analyticRightUnitary T)ᴴ := by
          rw [analyticLeftUnitary_def, conjTranspose_analyticRightUnitary]
          simp only [Matrix.mul_assoc]

/-- Analytical unordered singular value decomposition of a matrix $G = T^{\mathrm{H}} \Lambda T$
diagonalized by a unitary matrix $T$. -/
theorem IsDiagByUnitary.isUnorderedSVD_analytic {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    IsUnorderedSVD G (analyticLeftUnitary T lam) (fun k ↦ ‖lam k‖) (analyticRightUnitary T) :=
  ⟨analyticLeftUnitary_mem_unitaryGroup hG.mem_unitaryGroup lam,
    analyticRightUnitary_mem_unitaryGroup hG.mem_unitaryGroup,
    fun k ↦ norm_nonneg (lam k),
    map_ofReal_spectralModDiag lam ▸ hG.analytic_svd_eq⟩

/-- For any matrix $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$ diagonalized by a unitary matrix,
the number of nonzero spectral moduli $|\lambda_k| \neq 0$ equals `G.rank`. -/
theorem IsDiagByUnitary.card_norm_ne_zero_eq_rank {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    (Finset.univ.filter fun k : n ↦ ‖lam k‖ ≠ 0).card = G.rank :=
  hG.isUnorderedSVD_analytic.card_ne_zero_eq_rank

/-- For $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$, omitting the phase matrix $P$ yields
$G = T^{\mathrm{H}} |\Lambda| T$ if and only if every spectral value satisfies
$\lambda_k = |\lambda_k|$ (i.e., all spectral values are real and nonnegative). -/
theorem IsDiagByUnitary.eq_conjTranspose_mul_spectralModDiag_iff
    {G T : Matrix n n ℂ} {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) :
    G = Tᴴ * (spectralModDiag lam).map Complex.ofReal * T ↔
      ∀ k : n, lam k = (‖lam k‖ : ℂ) := by
  constructor
  · intro hEq k
    have hTT : T * Tᴴ = 1 :=
      ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp
        hG.mem_unitaryGroup).2
    have hdiag : diagonal lam = diagonal (fun j ↦ (‖lam j‖ : ℂ)) := by
      calc diagonal lam = T * G * Tᴴ := hG.mul_conjTranspose_eq_diagonal.symm
        _ = (T * Tᴴ) * (spectralModDiag lam).map Complex.ofReal * (T * Tᴴ) := by
              rw [hEq]; simp only [Matrix.mul_assoc]
        _ = diagonal (fun j ↦ (‖lam j‖ : ℂ)) := by
              rw [hTT, Matrix.one_mul, Matrix.mul_one, map_ofReal_spectralModDiag]
    simpa using congrFun (congrFun hdiag k) k
  · intro hreal
    have hlam : diagonal lam = diagonal (fun k ↦ (‖lam k‖ : ℂ)) :=
      congrArg diagonal (funext hreal)
    rw [hG.eq, map_ofReal_spectralModDiag, hlam]

end AnalyticSVD

/-! ### Ordered Analytical SVD on `Fin N` and Phase-Matrix Counterexample -/

section OrderedAnalyticSVD

/-- When the spectral moduli $|\lambda_k|$ are already arranged in nonincreasing order on `Fin N`,
the analytical factorization $U = T^{\mathrm{H}} P$, $\sigma_k = |\lambda_k|$, $V = T^{\mathrm{H}}$
is directly a square ordered SVD of $G$. -/
theorem IsDiagByUnitary.isSquareOrderedSVD_of_antitone {N : ℕ}
    {G T : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ}
    (hG : IsDiagByUnitary G T lam) (h_anti : Antitone (fun k : Fin N ↦ ‖lam k‖)) :
    IsSquareOrderedSVD G (analyticLeftUnitary T lam) (fun k ↦ ‖lam k‖)
      (analyticRightUnitary T) := by
  obtain ⟨hU, hV, hnn, hEq⟩ := hG.isUnorderedSVD_analytic
  exact ⟨hU, hV, hnn, h_anti, hEq⟩

/-- When the spectral moduli $|\lambda_k|$ are arranged in nonincreasing order on `Fin N`, the
$k$-th operator singular value of $G$ equals $|\lambda_k|$. -/
theorem IsDiagByUnitary.singularValues_eq_of_antitone {N : ℕ}
    {G T : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ}
    (hG : IsDiagByUnitary G T lam) (h_anti : Antitone (fun k : Fin N ↦ ‖lam k‖))
    (k : Fin N) :
    (toEuclideanLin G).singularValues k = ‖lam k‖ :=
  ((hG.isSquareOrderedSVD_of_antitone h_anti).singularValues_eq k).symm

private lemma colPermMatrix_mem_unitaryGroup {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j : Fin N ↦ if π j = i then (1 : ℂ) else 0) ∈
      unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose]
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π i)]
    · simp [conjTranspose_apply, π.injective.eq_iff, eq_comm]
    · exact fun k _ hk ↦ by simp [conjTranspose_apply, hk.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π.symm i)]
    · simp [conjTranspose_apply, eq_comm]
    · exact fun k _ hk ↦ by
        simp [show π k ≠ i from fun hEq ↦ hk (π.injective (by simpa using hEq))]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma colPermMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} (π : Equiv.Perm (Fin N))
    (d : Fin N → ℂ) :
    let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if π j = i then 1 else 0
    P * diagonal (fun k ↦ d (π k)) * Pᴴ = diagonal d := by
  intro P; refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, diagonal_apply, Finset.sum_eq_single (π.symm i)]
  · simp [P, mul_diagonal, conjTranspose_apply, eq_comm]
  · exact fun k _ hk ↦ by
      simp [P, mul_diagonal, show π k ≠ i from fun hEq ↦ hk (π.injective (by simpa using hEq))]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- For any $N \times N$ complex matrix $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$ diagonalized
by a unitary matrix $T$ (with no ordering assumption on $\lambda$), there exists a permutation
$\pi \in S_N$ whose unitary permutation matrix $P_\pi$ reorders the analytical singular vectors and
sorts the moduli $|\lambda_{\pi(k)}|$ into a square ordered SVD, matching every operator singular
value of $G$. -/
theorem IsDiagByUnitary.exists_perm_isSquareOrderedSVD {N : ℕ}
    {G T : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    ∃ π : Equiv.Perm (Fin N),
      let P_π : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if π j = i then 1 else 0
      P_π ∈ unitaryGroup (Fin N) ℂ ∧
        IsSquareOrderedSVD G (analyticLeftUnitary T lam * P_π)
          (fun k ↦ ‖lam (π k)‖) (analyticRightUnitary T * P_π) ∧
        ∀ k : Fin N, (toEuclideanLin G).singularValues k = ‖lam (π k)‖ := by
  let π : Equiv.Perm (Fin N) := Tuple.sortDesc (fun k : Fin N ↦ ‖lam k‖)
  refine ⟨π, ?_⟩
  let P_π : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if π j = i then 1 else 0
  have hP : P_π ∈ unitaryGroup (Fin N) ℂ := colPermMatrix_mem_unitaryGroup π
  obtain ⟨hU, hV, -, hEq⟩ := hG.isUnorderedSVD_analytic
  have h_svd : IsSquareOrderedSVD G (analyticLeftUnitary T lam * P_π)
      (fun k ↦ ‖lam (π k)‖) (analyticRightUnitary T * P_π) := by
    refine ⟨mul_mem_unitaryGroup hU hP, mul_mem_unitaryGroup hV hP,
      fun k ↦ norm_nonneg (lam (π k)),
      Tuple.antitone_sortDesc (fun k : Fin N ↦ ‖lam k‖), ?_⟩
    calc G
        = analyticLeftUnitary T lam * diagonal (fun i ↦ (‖lam i‖ : ℂ)) *
            (analyticRightUnitary T)ᴴ := hEq
      _ = analyticLeftUnitary T lam *
            (P_π * diagonal (fun k ↦ (‖lam (π k)‖ : ℂ)) * P_πᴴ) *
            (analyticRightUnitary T)ᴴ := by
              rw [colPermMatrix_mul_diagonal_mul_conjTranspose π (fun i ↦ (‖lam i‖ : ℂ))]
      _ = (analyticLeftUnitary T lam * P_π) * diagonal (fun k ↦ (‖lam (π k)‖ : ℂ)) *
            (analyticRightUnitary T * P_π)ᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨hP, h_svd, fun k ↦ (h_svd.singularValues_eq k).symm⟩

/-- Concrete non-diagonal $2 \times 2$ witness with complex eigenvalues $\lambda = (i, -1)$ showing
that $G = T^{\mathrm{H}} \Lambda T$ need not equal $T^{\mathrm{H}} |\Lambda| T$, so the phase
matrix $P$ cannot be omitted for general complex spectra. -/
theorem exists_isDiagByUnitary_ne_conjTranspose_mul_spectralModDiag :
    ∃ G T : Matrix (Fin 2) (Fin 2) ℂ,
      IsDiagByUnitary G T ![Complex.I, -1] ∧
        G ≠ Tᴴ * (spectralModDiag ![Complex.I, -1]).map Complex.ofReal * T := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -c else c
  have hc_sq : c * c = (2⁻¹ : ℂ) := by
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ)
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hT_herm : Tᴴ = T := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [T, c, conjTranspose_apply]
  have hTT : T * T = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    (fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two, hc_sq]); norm_num
  have hT_unit : T ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose, hT_herm, hTT]
    exact ⟨rfl, rfl⟩
  let G : Matrix (Fin 2) (Fin 2) ℂ := Tᴴ * diagonal ![Complex.I, -1] * T
  have hG : IsDiagByUnitary G T ![Complex.I, -1] := ⟨hT_unit, rfl⟩
  refine ⟨G, T, hG, fun hEq ↦ ?_⟩
  have h0 := congrArg Complex.im (hG.eq_conjTranspose_mul_spectralModDiag_iff.mp hEq 0)
  simp at h0

end OrderedAnalyticSVD

end Papers.arxiv_2607_26951

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2607_04493.EmpiricalProjection
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Grassmannian Geodesic and Subspace Projector Distance

This module formalizes Appendix E (`\label{app:basis_distance}`) of Godara, Tay, and Mattar,
*"Beyond DSA: Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2607.04493».ambientGramMatrix`,
  `Papers.«arxiv-2607.04493».gramWhitening`: empirical Gram matrix $\hat G = \frac{1}{N} A^\top A$
  (`\label{eq:emp_gram}`), relation to `empiricalGramMatrix`, whitening $S = \hat G^{1/2}$, and
  Stiefel frame equivalence (`\label{eq:endpoint_frames}`).
* `Papers.«arxiv-2607.04493».subspaceProjectorDist`: normalized Frobenius projector distance
  $d_{\mathrm{basis}}(U_1, U_2) = \|U_1 U_1^\top - U_2 U_2^\top\|_F / \sqrt{2m}$
  (`\label{eq:basis_distance}`), metric properties, `[0, 1]` bounds, coincidence/orthogonality
  iff criteria, and principal-angle identity
  $d_{\mathrm{basis}}^2 = \frac{1}{m}\sum_i \sin^2\theta_i$ with existence via ordered thin SVD.
* `Papers.«arxiv-2607.04493».grassmannGeodesic`: principal Grassmannian geodesic
  $U(t) = U_F P \cos(t\Theta) + W \sin(t\Theta)$ (`\label{eq:geodesic}`), Stiefel invariance,
  endpoint projector agreement, exact distance formula, monotonicity on $[0, 1]$, and existence
  of the orthonormal completion $W$ whenever $2m \le p$.
* `Papers.«arxiv-2607.04493».not_geodesic_endpoints_eq_frames_finTwo`,
  `Papers.«arxiv-2607.04493».not_isUnit_sin_diag_of_shared_direction`: exact witnesses for the
  two Appendix E edge cases.

## Source correspondence

* Equation (`\label{eq:emp_gram}`) $\leftrightarrow$ `ambientGramMatrix`.
* Equation (`\label{eq:endpoint_frames}`) $\leftrightarrow$ `gramWhitening`,
  `transpose_mul_gram_mul_eq_one_iff_mem_stiefel`, `inv_mul_transpose_mul_gram_mul_eq_one`.
* Equation (`\label{eq:basis_distance}`) $\leftrightarrow$ `subspaceProjectorDist`,
  `frobenius_projector_sub_sq`, `subspaceProjectorDist_sq`,
  `subspaceProjectorDist_sq_eq_sum_sin_sq`.
* Equation (`\label{eq:geodesic}`) $\leftrightarrow$ `grassmannGeodesic`,
  `grassmannGeodesic_mem_stiefelMatrixSet`, `subspaceProjectorDist_grassmannGeodesic_sq`,
  `subspaceProjectorDist_grassmannGeodesic_mono`, `exists_geodesicCompletion`.

## Formalization notes

* Line 824 of `NIPS_v1.tex` states $U(0) = U_F$ and $U(1) = U_L$, whereas Eq. (28)
  (`\label{eq:geodesic}`) yields $U(0) = U_F P$ and $U(1) = U_L Q$; these match the endpoint
  subspaces/projectors (`U(0) U(0)ᵀ = U_F U_Fᵀ`, `U(1) U(1)ᵀ = U_L U_Lᵀ`) rather than the raw
  frames when $P \ne I_m$ or $Q \ne I_m$ (`not_geodesic_endpoints_eq_frames_finTwo`).
* Line 823 writes $W = (U_L Q - U_F P \cos\Theta)\sin^{-1}\Theta$, which is undefined whenever any
  principal angle vanishes ($\theta_i = 0$), e.g. when the Fourier and Legendre dictionaries share
  the constant function $1$ (`not_isUnit_sin_diag_of_shared_direction`).
-/

public section

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2607_04493

private lemma stiefel_transpose_mul_self {p m : ℕ} {U : Matrix (Fin p) (Fin m) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) : Uᵀ * U = 1 :=
  Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)

private lemma mem_stiefel_of_transpose_mul_self {p m : ℕ} {U : Matrix (Fin p) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m) :=
  Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hU)

private lemma dotProduct_col {p m n : ℕ} (U : Matrix (Fin p) (Fin m) ℝ)
    (V : Matrix (Fin p) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    dotProduct (U.col i) (V.col j) = (Uᵀ * V) i j := by
  simp [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply]

private lemma inner_toLp_col {p m n : ℕ} (U : Matrix (Fin p) (Fin m) ℝ)
    (V : Matrix (Fin p) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ⟪(WithLp.toLp 2 (U.col i) : EuclideanSpace ℝ (Fin p)),
      (WithLp.toLp 2 (V.col j) : EuclideanSpace ℝ (Fin p))⟫_ℝ = (Uᵀ * V) i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.col_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_of_stiefel {p m : ℕ} {U : Matrix (Fin p) (Fin m) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) (x : Fin m → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec x) = dotProduct x x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    stiefel_transpose_mul_self hU, Matrix.one_mulVec]

/-! ### 1. Empirical Gram Matrix and Whitening (`eq:emp_gram`, `eq:endpoint_frames`) -/

/-- The empirical ambient Gram matrix $\hat G = \frac{1}{N} A^\top A \in \mathbb{R}^{p\times p}$
of an evaluation matrix $A \in \mathbb{R}^{N\times p}$ (`\label{eq:emp_gram}`). -/
noncomputable def ambientGramMatrix {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (N : ℝ)) • (Aᵀ * A)

theorem ambientGramMatrix_def {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) :
    ambientGramMatrix A = (1 / (N : ℝ)) • (Aᵀ * A) := by
  rfl

@[simp, grind =]
theorem ambientGramMatrix_apply {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) (i k : Fin p) :
    ambientGramMatrix A i k = (1 / (N : ℝ)) * (Aᵀ * A) i k := by
  rfl

theorem ambientGramMatrix_apply_eq_sum {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ)
    (i k : Fin p) :
    ambientGramMatrix A i k = (1 / (N : ℝ)) * ∑ ℓ : Fin N, A ℓ i * A ℓ k := by
  simp only [ambientGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- When $A_{\ell i} = \Phi(x_\ell)_i$, `ambientGramMatrix A` agrees with
`empiricalGramMatrix Φ x`. -/
theorem ambientGramMatrix_eq_empiricalGramMatrix {X : Type*} {N p : ℕ}
    (Φ : X → Fin p → ℝ) (x : Fin N → X) {A : Matrix (Fin N) (Fin p) ℝ}
    (hA : ∀ ℓ i, A ℓ i = Φ (x ℓ) i) :
    ambientGramMatrix A = empiricalGramMatrix Φ x := by
  ext i k
  rw [ambientGramMatrix_apply_eq_sum, empiricalGramMatrix_apply]
  simp only [hA]

@[simp]
theorem ambientGramMatrix_transpose {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) :
    (ambientGramMatrix A)ᵀ = ambientGramMatrix A := by
  ext i k
  rw [Matrix.transpose_apply, ambientGramMatrix_apply_eq_sum, ambientGramMatrix_apply_eq_sum]
  simp only [mul_comm (A _ k)]

theorem ambientGramMatrix_isHermitian {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) :
    (ambientGramMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ambientGramMatrix_transpose A

/-- Empirical $L^2$ pairing associated with `ambientGramMatrix A`:
$u^\top \hat G v = \frac{1}{N} \langle A u, A v \rangle$. -/
theorem dotProduct_ambientGramMatrix_mulVec {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ)
    (u v : Fin p → ℝ) :
    dotProduct u ((ambientGramMatrix A).mulVec v) =
      (1 / (N : ℝ)) * dotProduct (A.mulVec u) (A.mulVec v) := by
  rw [ambientGramMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem ambientGramMatrix_posSemidef {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℝ) :
    (ambientGramMatrix A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ambientGramMatrix_isHermitian A)
    fun v ↦ ?_
  simp only [star_trivial, dotProduct_ambientGramMatrix_mulVec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg (A.mulVec v ℓ))

/-- The symmetric matrix square-root whitening operator $S = \hat G^{1/2}$
(`CFC.sqrt G`) used to transport $\hat G$-orthonormality to Euclidean orthonormality
(`\label{eq:endpoint_frames}`). -/
noncomputable def gramWhitening {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt G

theorem gramWhitening_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    gramWhitening G = CFC.sqrt G := by
  rfl

theorem gramWhitening_posSemidef {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (gramWhitening G).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)

@[simp]
theorem gramWhitening_transpose {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (gramWhitening G)ᵀ = gramWhitening G := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (gramWhitening_posSemidef G).isHermitian.eq

theorem gramWhitening_mul_self {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosSemidef) :
    gramWhitening G * gramWhitening G = G :=
  CFC.sqrt_mul_sqrt_self G hG.nonneg

theorem transpose_mul_gramWhitening_mul {p m n : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.PosSemidef) (C₁ : Matrix (Fin p) (Fin m) ℝ) (C₂ : Matrix (Fin p) (Fin n) ℝ) :
    (gramWhitening G * C₁)ᵀ * (gramWhitening G * C₂) = C₁ᵀ * G * C₂ := by
  rw [Matrix.transpose_mul, gramWhitening_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (gramWhitening G) (gramWhitening G) C₂, gramWhitening_mul_self hG,
    ← Matrix.mul_assoc]

/-- Whitening equivalence (`\label{eq:endpoint_frames}`): for positive-semidefinite $G$,
$C^\top G C = I_m$ iff $(S C)^\top (S C) = I_m$. -/
theorem transpose_mul_gram_mul_eq_one_iff_transpose_mul_self {p m : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosSemidef) (C : Matrix (Fin p) (Fin m) ℝ) :
    Cᵀ * G * C = 1 ↔ (gramWhitening G * C)ᵀ * (gramWhitening G * C) = 1 := by
  rw [transpose_mul_gramWhitening_mul hG C C]

/-- Whitening equivalence in Stiefel-set form: $C^\top G C = I_m$ iff
$S C \in \mathrm{St}(m, p)$. -/
theorem transpose_mul_gram_mul_eq_one_iff_mem_stiefel {p m : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosSemidef) (C : Matrix (Fin p) (Fin m) ℝ) :
    Cᵀ * G * C = 1 ↔ gramWhitening G * C ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
    transpose_mul_gram_mul_eq_one_iff_transpose_mul_self hG C]

theorem isUnit_det_gramWhitening {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef) :
    IsUnit (gramWhitening G).det := by
  have hdet_pos : 0 < G.det := hG.det_pos
  have hdet_sq : (gramWhitening G).det * (gramWhitening G).det = G.det := by
    rw [← Matrix.det_mul, gramWhitening_mul_self hG.posSemidef]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet_sq; linarith

theorem isUnit_gramWhitening {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef) :
    IsUnit (gramWhitening G) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_gramWhitening hG)

theorem gramWhitening_mul_inv {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef) :
    gramWhitening G * (gramWhitening G)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_gramWhitening hG)

theorem gramWhitening_inv_mul {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef) :
    (gramWhitening G)⁻¹ * gramWhitening G = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_gramWhitening hG)

theorem gramWhitening_mul_inv_mul {p m : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef)
    (U : Matrix (Fin p) (Fin m) ℝ) :
    gramWhitening G * ((gramWhitening G)⁻¹ * U) = U := by
  rw [← Matrix.mul_assoc, gramWhitening_mul_inv hG, Matrix.one_mul]

/-- Inverse whitening recovery $C = S^{-1} U$ from an orthonormal frame
$U \in \mathrm{St}(m, p)$ yields $C^\top G C = I_m$. -/
theorem inv_mul_transpose_mul_gram_mul_eq_one {p m : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.PosDef) {U : Matrix (Fin p) (Fin m) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    ((gramWhitening G)⁻¹ * U)ᵀ * G * ((gramWhitening G)⁻¹ * U) = 1 := by
  rw [transpose_mul_gram_mul_eq_one_iff_mem_stiefel hG.posSemidef,
    gramWhitening_mul_inv_mul hG U]
  exact hU

/-- On the grid evaluation matrix $A$, the recovered dictionary $\Phi^{(t)}(x) = A C(t)$ with
$C(t) = S^{-1} U(t)$ has orthonormal columns in the empirical $L^2$ inner product. -/
theorem ambient_mul_inv_mul_gram_eq_one {N p m : ℕ} (A : Matrix (Fin N) (Fin p) ℝ)
    (hG : (ambientGramMatrix A).PosDef) {U : Matrix (Fin p) (Fin m) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    (1 / (N : ℝ)) •
        ((A * ((gramWhitening (ambientGramMatrix A))⁻¹ * U))ᵀ *
          (A * ((gramWhitening (ambientGramMatrix A))⁻¹ * U))) =
      1 := by
  let C := (gramWhitening (ambientGramMatrix A))⁻¹ * U
  have h1 : (1 / (N : ℝ)) • ((A * C)ᵀ * (A * C)) = Cᵀ * ambientGramMatrix A * C := by
    rw [Matrix.transpose_mul, ambientGramMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact inv_mul_transpose_mul_gram_mul_eq_one hG hU

/-! ### 2. Normalized Frobenius Projector Distance (`eq:basis_distance`) -/

open scoped Matrix.Norms.Frobenius in
/-- Normalized Frobenius projector distance
$d_{\mathrm{basis}}(U_1, U_2) = \|U_1 U_1^\top - U_2 U_2^\top\|_F / \sqrt{2m}$
(`\label{eq:basis_distance}`). -/
noncomputable def subspaceProjectorDist {p m : ℕ} (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) : ℝ :=
  ‖U₁ * U₁ᵀ - U₂ * U₂ᵀ‖ / Real.sqrt (2 * (m : ℝ))

open scoped Matrix.Norms.Frobenius in
theorem subspaceProjectorDist_def {p m : ℕ} (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) :
    subspaceProjectorDist U₁ U₂ = ‖U₁ * U₁ᵀ - U₂ * U₂ᵀ‖ / Real.sqrt (2 * (m : ℝ)) := by
  rfl

theorem subspaceProjectorDist_nonneg {p m : ℕ} (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) :
    0 ≤ subspaceProjectorDist U₁ U₂ := by
  open scoped Matrix.Norms.Frobenius in
  rw [subspaceProjectorDist_def]
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem subspaceProjectorDist_self {p m : ℕ} (U : Matrix (Fin p) (Fin m) ℝ) :
    subspaceProjectorDist U U = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [subspaceProjectorDist_def]

theorem subspaceProjectorDist_comm {p m : ℕ} (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) :
    subspaceProjectorDist U₁ U₂ = subspaceProjectorDist U₂ U₁ := by
  open scoped Matrix.Norms.Frobenius in
  rw [subspaceProjectorDist_def, subspaceProjectorDist_def, norm_sub_rev]

theorem subspaceProjectorDist_triangle {p m : ℕ}
    (U₁ U₂ U₃ : Matrix (Fin p) (Fin m) ℝ) :
    subspaceProjectorDist U₁ U₃ ≤
      subspaceProjectorDist U₁ U₂ + subspaceProjectorDist U₂ U₃ := by
  open scoped Matrix.Norms.Frobenius in
  rw [subspaceProjectorDist_def, subspaceProjectorDist_def, subspaceProjectorDist_def, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)

theorem subspaceProjectorDist_mul_orthogonal_left {p m : ℕ}
    (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    subspaceProjectorDist (U₁ * Q) U₂ = subspaceProjectorDist U₁ U₂ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  have hproj : (U₁ * Q) * (U₁ * Q)ᵀ = U₁ * U₁ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
  rw [subspaceProjectorDist_def, subspaceProjectorDist_def, hproj]

theorem subspaceProjectorDist_mul_orthogonal_right {p m : ℕ}
    (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    subspaceProjectorDist U₁ (U₂ * Q) = subspaceProjectorDist U₁ U₂ := by
  rw [subspaceProjectorDist_comm, subspaceProjectorDist_mul_orthogonal_left U₂ U₁ hQ,
    subspaceProjectorDist_comm]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius projector identity on $\mathrm{St}(m, p)$:
$\|U_1 U_1^\top - U_2 U_2^\top\|_F^2 = 2m - 2\|U_1^\top U_2\|_F^2$. -/
theorem frobenius_projector_sub_sq {p m : ℕ} {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    ‖U₁ * U₁ᵀ - U₂ * U₂ᵀ‖ ^ 2 = 2 * (m : ℝ) - 2 * ‖U₁ᵀ * U₂‖ ^ 2 := by
  let P₁ := U₁ * U₁ᵀ
  let P₂ := U₂ * U₂ᵀ
  have hP₁T : P₁ᵀ = P₁ := by simp [P₁, Matrix.transpose_mul]
  have hP₂T : P₂ᵀ = P₂ := by simp [P₂, Matrix.transpose_mul]
  have hP₁sq : P₁ * P₁ = P₁ := by
    calc
      P₁ * P₁ = U₁ * (U₁ᵀ * U₁) * U₁ᵀ := by simp only [P₁, Matrix.mul_assoc]
      _ = U₁ * (1 : Matrix (Fin m) (Fin m) ℝ) * U₁ᵀ := by rw [stiefel_transpose_mul_self h₁]
      _ = P₁ := by simp [P₁]
  have hP₂sq : P₂ * P₂ = P₂ := by
    calc
      P₂ * P₂ = U₂ * (U₂ᵀ * U₂) * U₂ᵀ := by simp only [P₂, Matrix.mul_assoc]
      _ = U₂ * (1 : Matrix (Fin m) (Fin m) ℝ) * U₂ᵀ := by rw [stiefel_transpose_mul_self h₂]
      _ = P₂ := by simp [P₂]
  have htr₁ : P₁.trace = (m : ℝ) := by
    rw [show P₁ = U₁ * U₁ᵀ from rfl, Matrix.trace_mul_comm, stiefel_transpose_mul_self h₁]
    simp
  have htr₂ : P₂.trace = (m : ℝ) := by
    rw [show P₂ = U₂ * U₂ᵀ from rfl, Matrix.trace_mul_comm, stiefel_transpose_mul_self h₂]
    simp
  have htr₁₂ : (P₁ * P₂).trace = ‖U₁ᵀ * U₂‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    have hmul : (U₁ᵀ * U₂)ᵀ * (U₁ᵀ * U₂) = U₂ᵀ * (P₁ * U₂) := by
      simp only [P₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm U₂ᵀ (P₁ * U₂)]
    simp only [P₂, Matrix.mul_assoc]
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  change ((P₁ - P₂)ᵀ * (P₁ - P₂)).trace = 2 * (m : ℝ) - 2 * ‖U₁ᵀ * U₂‖ ^ 2
  have hexp : (P₁ - P₂)ᵀ * (P₁ - P₂) = P₁ - P₁ * P₂ - P₂ * P₁ + P₂ := by
    rw [Matrix.transpose_sub, hP₁T, hP₂T, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP₁sq, hP₂sq]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr₁, htr₂,
    Matrix.trace_mul_comm P₂ P₁, htr₁₂]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Squared normalized projector distance on $\mathrm{St}(m, p)$:
$d_{\mathrm{basis}}(U_1, U_2)^2 = 1 - \|U_1^\top U_2\|_F^2 / m$. -/
theorem subspaceProjectorDist_sq {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    subspaceProjectorDist U₁ U₂ ^ 2 = 1 - ‖U₁ᵀ * U₂‖ ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [subspaceProjectorDist_def, div_pow, Real.sq_sqrt (by positivity),
    frobenius_projector_sub_sq h₁ h₂]
  field_simp

theorem subspaceProjectorDist_le_one {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    subspaceProjectorDist U₁ U₂ ≤ 1 := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : subspaceProjectorDist U₁ U₂ ^ 2 ≤ 1 ^ 2 := by
    rw [subspaceProjectorDist_sq hm h₁ h₂, one_pow, sub_le_self_iff]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)
  exact (sq_le_sq₀ (subspaceProjectorDist_nonneg U₁ U₂) zero_le_one).mp hsq

theorem subspaceProjectorDist_mem_Icc {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    subspaceProjectorDist U₁ U₂ ∈ Set.Icc 0 1 :=
  ⟨subspaceProjectorDist_nonneg U₁ U₂, subspaceProjectorDist_le_one hm h₁ h₂⟩

theorem subspaceProjectorDist_eq_zero_iff_projector {p m : ℕ} (hm : 0 < m)
    (U₁ U₂ : Matrix (Fin p) (Fin m) ℝ) :
    subspaceProjectorDist U₁ U₂ = 0 ↔ U₁ * U₁ᵀ = U₂ * U₂ᵀ := by
  open scoped Matrix.Norms.Frobenius in
  have hden : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [subspaceProjectorDist_def, div_eq_zero_iff, or_iff_left hden, norm_eq_zero, sub_eq_zero]

theorem projector_eq_iff_exists_orthogonal {p m : ℕ}
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    U₁ * U₁ᵀ = U₂ * U₂ᵀ ↔ ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, U₂ = U₁ * Q := by
  constructor
  · intro hproj
    refine ⟨U₁ᵀ * U₂, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      calc
        (U₁ᵀ * U₂) * (U₁ᵀ * U₂)ᵀ = U₁ᵀ * (U₂ * U₂ᵀ) * U₁ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = U₁ᵀ * (U₁ * U₁ᵀ) * U₁ := by rw [← hproj]
        _ = (U₁ᵀ * U₁) * (U₁ᵀ * U₁) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [stiefel_transpose_mul_self h₁, Matrix.one_mul]
    · symm
      calc
        U₁ * (U₁ᵀ * U₂) = (U₁ * U₁ᵀ) * U₂ := by simp only [Matrix.mul_assoc]
        _ = (U₂ * U₂ᵀ) * U₂ := by rw [hproj]
        _ = U₂ * (U₂ᵀ * U₂) := by simp only [Matrix.mul_assoc]
        _ = U₂ := by rw [stiefel_transpose_mul_self h₂, Matrix.mul_one]
  · rintro ⟨Q, hQ, rfl⟩
    have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]

theorem subspaceProjectorDist_eq_zero_iff_exists_orthogonal {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    subspaceProjectorDist U₁ U₂ = 0 ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, U₂ = U₁ * Q :=
  (subspaceProjectorDist_eq_zero_iff_projector hm U₁ U₂).trans
    (projector_eq_iff_exists_orthogonal h₁ h₂)

theorem subspaceProjectorDist_eq_one_iff {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    subspaceProjectorDist U₁ U₂ = 1 ↔ U₁ᵀ * U₂ = 0 := by
  open scoped Matrix.Norms.Frobenius in
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← sq_eq_sq₀ (subspaceProjectorDist_nonneg U₁ U₂) zero_le_one,
    subspaceProjectorDist_sq hm h₁ h₂, one_pow, sub_eq_self, div_eq_zero_iff,
    or_iff_left hm_pos.ne', sq_eq_zero_iff, norm_eq_zero]

open scoped Matrix.Norms.Frobenius in
/-- Whitened projector distance identity: for $G$-orthonormal coefficient matrices
$C_1^\top G C_1 = C_2^\top G C_2 = I_m$, the Euclidean projector distance between
$S C_1$ and $S C_2$ equals $\sqrt{1 - \|C_1^\top G C_2\|_F^2 / m}$. -/
theorem subspaceProjectorDist_whitened_sq {p m : ℕ} (hm : 0 < m)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosSemidef)
    {C₁ C₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : C₁ᵀ * G * C₁ = 1) (h₂ : C₂ᵀ * G * C₂ = 1) :
    subspaceProjectorDist (gramWhitening G * C₁) (gramWhitening G * C₂) ^ 2 =
      1 - ‖C₁ᵀ * G * C₂‖ ^ 2 / (m : ℝ) := by
  have hS₁ := (transpose_mul_gram_mul_eq_one_iff_mem_stiefel hG C₁).mp h₁
  have hS₂ := (transpose_mul_gram_mul_eq_one_iff_mem_stiefel hG C₂).mp h₂
  rw [subspaceProjectorDist_sq hm hS₁ hS₂, transpose_mul_gramWhitening_mul hG C₁ C₂]

/-- Principal-angle identity (`\label{eq:basis_distance}`): given an SVD
$U_1^\top U_2 = P\,\mathrm{diag}(\cos\theta)\,Q^\top$,
$d_{\mathrm{basis}}(U_1, U_2)^2 = \frac{1}{m}\sum_{i=1}^m \sin^2\theta_i$. -/
theorem subspaceProjectorDist_sq_eq_sum_sin_sq {p m : ℕ} (hm : 0 < m)
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hSVD : U₁ᵀ * U₂ = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ) :
    subspaceProjectorDist U₁ U₂ ^ 2 = (∑ i : Fin m, Real.sin (θ i) ^ 2) / (m : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.cos (θ i))
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  have hnorm_sq : ‖U₁ᵀ * U₂‖ ^ 2 = ∑ i : Fin m, Real.cos (θ i) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hSVD]
    have hprod : (P * D * Qᵀ)ᵀ * (P * D * Qᵀ) = Q * (D * D) * Qᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDT]
      calc
        Q * (D * Pᵀ) * (P * D * Qᵀ) = Q * D * (Pᵀ * P) * D * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (D * D) * Qᵀ := by rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (Q * (D * D)) Qᵀ, ← Matrix.mul_assoc, hQtQ,
      Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (Real.cos (θ i))).symm
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [subspaceProjectorDist_sq hm h₁ h₂, hnorm_sq, one_sub_div hm_ne]
  congr 1
  have hcard : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by linarith [Real.sin_sq_add_cos_sq (θ i)]

/-- Existence of principal angles $\theta_i \in [0, \pi/2]$ and orthogonal factors $P, Q \in O(m)$
such that $U_1^\top U_2 = P\,\mathrm{diag}(\cos\theta)\,Q^\top$, obtained from
`Matrix.exists_orderedThinSVD`. -/
theorem exists_principalAngles_svd {p m : ℕ}
    {U₁ U₂ : Matrix (Fin p) (Fin m) ℝ}
    (h₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (h₂ : U₂ ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m)) :
    ∃ (P Q : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ),
      P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) ∧
      Monotone θ ∧
      U₁ᵀ * U₂ = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ := by
  obtain ⟨D₀, hD₀⟩ := Matrix.exists_orderedThinSVD (U₁ᵀ * U₂)
  let D : Matrix.CompactSVD m m m := D₀.castRank (min_self m)
  have hD : D.IsCompactSVD (U₁ᵀ * U₂) := hD₀.1.castRank (min_self m)
  have hP : D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.1)
  have hQ : D.V ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.2.1)
  have hs_le_one : ∀ k : Fin m, D.s k ≤ 1 := fun k ↦ by
    let v : Fin m → ℝ := fun j ↦ D.V j k
    let u : Fin m → ℝ := fun i ↦ D.U i k
    let z : Fin p → ℝ := U₂.mulVec v
    let w : Fin m → ℝ := U₁ᵀ.mulVec z
    have hv_norm : dotProduct v v = 1 := by simpa only [↓reduceIte] using hD.dotProduct_col_V k k
    have hu_norm : dotProduct u u = 1 := by simpa only [↓reduceIte] using hD.dotProduct_col_U k k
    have hz_norm : dotProduct z z = 1 := (dotProduct_mulVec_of_stiefel h₂ v).trans hv_norm
    have hw_eq : w = D.s k • u := by
      simpa only [w, z, Matrix.mulVec_mulVec] using hD.mulVec_col_V k
    have hw_norm : dotProduct w w = D.s k ^ 2 := by
      rw [hw_eq, dotProduct_smul, smul_dotProduct, hu_norm, smul_eq_mul, smul_eq_mul, mul_one,
        ← sq]
    have hproj_nonneg : 0 ≤ dotProduct (z - U₁.mulVec w) (z - U₁.mulVec w) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcross : dotProduct z (U₁.mulVec w) = dotProduct w w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hproj_eq :
        dotProduct (z - U₁.mulVec w) (z - U₁.mulVec w) = dotProduct z z - dotProduct w w := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, dotProduct_comm (U₁.mulVec w) z,
        hcross, dotProduct_mulVec_of_stiefel h₁ w]
      ring
    nlinarith [hD.2.2.1 k, hproj_nonneg, hproj_eq, hz_norm, hw_norm]
  let θ : Fin m → ℝ := fun i ↦ Real.arccos (D.s i)
  have hcos : ∀ i : Fin m, Real.cos (θ i) = D.s i := fun i ↦
    Real.cos_arccos (by linarith [hD.2.2.1 i]) (hs_le_one i)
  have hθ_Icc : ∀ i : Fin m, θ i ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦
    ⟨Real.arccos_nonneg _, Real.arccos_zero ▸ Real.arccos_le_arccos (hD.2.2.1 i)⟩
  have hθ_mono : Monotone θ := fun i j hij ↦
    Real.arccos_le_arccos (hD₀.2 (show Fin.cast (min_self m).symm i ≤
      Fin.cast (min_self m).symm j from hij))
  refine ⟨D.U, D.V, θ, hP, hQ, hθ_Icc, hθ_mono, ?_⟩
  rw [funext hcos]
  exact hD.2.2.2.trans (Matrix.CompactSVD.eval_def D)

/-! ### 3. Grassmannian Geodesic, Monotonicity, and Completion (`eq:geodesic`) -/

/-- Principal geodesic $U(t) = U_F P \cos(t\Theta) + W \sin(t\Theta)$ on $\mathrm{St}(m, p)$
(`\label{eq:geodesic}`). -/
noncomputable def grassmannGeodesic {p m : ℕ} (U_F : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (θ : Fin m → ℝ) (t : ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  U_F * P * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
    W * Matrix.diagonal (fun i ↦ Real.sin (t * θ i))

theorem grassmannGeodesic_def {p m : ℕ} (U_F : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin p) (Fin m) ℝ)
    (θ : Fin m → ℝ) (t : ℝ) :
    grassmannGeodesic U_F P W θ t =
      U_F * P * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
        W * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) := by
  rfl

/-- Every point $U(t)$ along the principal geodesic remains in $\mathrm{St}(m, p)$. -/
theorem grassmannGeodesic_mem_stiefelMatrixSet {p m : ℕ}
    {U_F W : Matrix (Fin p) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hU_F : U_F ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hUFW : U_Fᵀ * W = 0) (θ : Fin m → ℝ) (t : ℝ) :
    grassmannGeodesic U_F P W θ t ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m) := by
  refine mem_stiefel_of_transpose_mul_self ?_
  rw [grassmannGeodesic_def]
  set C : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.cos (t * θ i))
  set S : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.sin (t * θ i))
  set A : Matrix (Fin p) (Fin m) ℝ := U_F * P
  have hCT : Cᵀ = C := Matrix.diagonal_transpose _
  have hST : Sᵀ = S := Matrix.diagonal_transpose _
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP
  have hAA : Aᵀ * A = 1 := by
    calc
      (U_F * P)ᵀ * (U_F * P) = Pᵀ * (U_Fᵀ * U_F) * P := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [stiefel_transpose_mul_self hU_F, Matrix.mul_one, hPtP]
  have hAW : Aᵀ * W = 0 := by
    rw [show A = U_F * P from rfl, Matrix.transpose_mul, Matrix.mul_assoc, hUFW, Matrix.mul_zero]
  have hWA : Wᵀ * A = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hAW
  rw [Matrix.transpose_add, Matrix.transpose_mul A C, Matrix.transpose_mul W S, hCT, hST,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h1 : C * Aᵀ * (A * C) = C * C := by
    calc
      C * Aᵀ * (A * C) = C * (Aᵀ * A) * C := by simp only [Matrix.mul_assoc]
      _ = C * C := by rw [hAA, Matrix.mul_one]
  have h2 : C * Aᵀ * (W * S) = 0 := by
    calc
      C * Aᵀ * (W * S) = C * (Aᵀ * W) * S := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hAW, Matrix.mul_zero, Matrix.zero_mul]
  have h3 : S * Wᵀ * (A * C) = 0 := by
    calc
      S * Wᵀ * (A * C) = S * (Wᵀ * A) * C := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hWA, Matrix.mul_zero, Matrix.zero_mul]
  have h4 : S * Wᵀ * (W * S) = S * S := by
    calc
      S * Wᵀ * (W * S) = S * (Wᵀ * W) * S := by simp only [Matrix.mul_assoc]
      _ = S * S := by rw [stiefel_transpose_mul_self hW, Matrix.mul_one]
  rw [h1, h2, h3, h4, add_zero, zero_add]
  calc
    C * C + S * S =
        Matrix.diagonal (fun i ↦ Real.cos (t * θ i) * Real.cos (t * θ i) +
          Real.sin (t * θ i) * Real.sin (t * θ i)) := by
      ext i j; by_cases hij : i = j <;> simp [C, S, hij]
    _ = Matrix.diagonal (fun _ ↦ 1) := by
      congr 1; funext i; linarith [Real.cos_sq_add_sin_sq (t * θ i)]
    _ = 1 := Matrix.diagonal_one

@[simp]
theorem grassmannGeodesic_zero {p m : ℕ} (U_F : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin p) (Fin m) ℝ) (θ : Fin m → ℝ) :
    grassmannGeodesic U_F P W θ 0 = U_F * P := by
  simp [grassmannGeodesic_def, Matrix.diagonal_one, Matrix.diagonal_zero]

theorem grassmannGeodesic_one {p m : ℕ} {U_F U_L W : Matrix (Fin p) (Fin m) ℝ}
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hWsin :
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i))) :
    grassmannGeodesic U_F P W θ 1 = U_L * Q := by
  rw [grassmannGeodesic_def]
  simp only [one_mul, ← hWsin]
  abel

theorem grassmannGeodesic_zero_projector {p m : ℕ} (U_F : Matrix (Fin p) (Fin m) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (W : Matrix (Fin p) (Fin m) ℝ) (θ : Fin m → ℝ) :
    grassmannGeodesic U_F P W θ 0 * (grassmannGeodesic U_F P W θ 0)ᵀ = U_F * U_Fᵀ := by
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hP
  rw [grassmannGeodesic_zero, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᵀ, hPPt, Matrix.one_mul]

theorem grassmannGeodesic_one_projector {p m : ℕ} {U_F U_L W : Matrix (Fin p) (Fin m) ℝ}
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hWsin :
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i))) :
    grassmannGeodesic U_F P W θ 1 * (grassmannGeodesic U_F P W θ 1)ᵀ = U_L * U_Lᵀ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  rw [grassmannGeodesic_one hWsin, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]

theorem subspaceProjectorDist_grassmannGeodesic_zero {p m : ℕ}
    (U_F : Matrix (Fin p) (Fin m) ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (W : Matrix (Fin p) (Fin m) ℝ) (θ : Fin m → ℝ) :
    subspaceProjectorDist U_F (grassmannGeodesic U_F P W θ 0) = 0 := by
  rw [grassmannGeodesic_zero, subspaceProjectorDist_mul_orthogonal_right U_F U_F hP,
    subspaceProjectorDist_self]

theorem subspaceProjectorDist_grassmannGeodesic_one {p m : ℕ}
    (U_F : Matrix (Fin p) (Fin m) ℝ) {U_L W : Matrix (Fin p) (Fin m) ℝ}
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hWsin :
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i))) :
    subspaceProjectorDist U_F (grassmannGeodesic U_F P W θ 1) =
      subspaceProjectorDist U_F U_L := by
  rw [grassmannGeodesic_one hWsin, subspaceProjectorDist_mul_orthogonal_right U_F U_L hQ]

/-- Exact distance formula along the principal geodesic:
$d_{\mathrm{basis}}(U_F, U(t))^2 = \frac{1}{m}\sum_{i=1}^m \sin^2(t\theta_i)$. -/
theorem subspaceProjectorDist_grassmannGeodesic_sq {p m : ℕ} (hm : 0 < m)
    {U_F W : Matrix (Fin p) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hU_F : U_F ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hUFW : U_Fᵀ * W = 0) (θ : Fin m → ℝ) (t : ℝ) :
    subspaceProjectorDist U_F (grassmannGeodesic U_F P W θ t) ^ 2 =
      (∑ i : Fin m, Real.sin (t * θ i) ^ 2) / (m : ℝ) := by
  have hUt := grassmannGeodesic_mem_stiefelMatrixSet hU_F hP hW hUFW θ t
  have hSVD :
      U_Fᵀ * grassmannGeodesic U_F P W θ t =
        P * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    rw [grassmannGeodesic_def, Matrix.mul_add, ← Matrix.mul_assoc U_Fᵀ,
      ← Matrix.mul_assoc U_Fᵀ, stiefel_transpose_mul_self hU_F, Matrix.one_mul,
      ← Matrix.mul_assoc U_Fᵀ, hUFW, Matrix.zero_mul, add_zero, Matrix.transpose_one,
      Matrix.mul_one]
  exact subspaceProjectorDist_sq_eq_sum_sin_sq hm hU_F hUt hP (OneMemClass.one_mem _) hSVD

/-- Monotonicity of $t \mapsto d_{\mathrm{basis}}(U_F, U(t))$ on $[0, 1]$ when
$\theta_i \in [0, \pi / 2]$. -/
theorem subspaceProjectorDist_grassmannGeodesic_mono {p m : ℕ}
    {U_F W : Matrix (Fin p) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hU_F : U_F ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hUFW : U_Fᵀ * W = 0) {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    subspaceProjectorDist U_F (grassmannGeodesic U_F P W θ t₁) ≤
      subspaceProjectorDist U_F (grassmannGeodesic U_F P W θ t₂) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [subspaceProjectorDist_def]
  refine (sq_le_sq₀ (subspaceProjectorDist_nonneg _ _)
    (subspaceProjectorDist_nonneg _ _)).mp ?_
  rw [subspaceProjectorDist_grassmannGeodesic_sq hm hU_F hP hW hUFW θ t₁,
    subspaceProjectorDist_grassmannGeodesic_sq hm hU_F hP hW hUFW θ t₂]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg m)
  have ht₁θ : 0 ≤ t₁ * θ i := mul_nonneg ht₁ (hθ i).1
  have hle : t₁ * θ i ≤ t₂ * θ i := mul_le_mul_of_nonneg_right ht₁₂ (hθ i).1
  have ht₂θ : t₂ * θ i ≤ Real.pi / 2 :=
    (mul_le_mul ht₂ (hθ i).2 (hθ i).1 zero_le_one).trans_eq (one_mul _)
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ht₁θ (by linarith [Real.pi_pos]))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht₂θ hle) 2

/-- Existence of an orthonormal completion $W \in \mathrm{St}(m, p)$ with $U_F^\top W = 0$ and
$U_L Q - U_F P \cos\Theta = W \sin\Theta$ whenever $2m \le p$. -/
theorem exists_geodesicCompletion {p m : ℕ} (hp : 2 * m ≤ p)
    {U_F U_L : Matrix (Fin p) (Fin m) ℝ}
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hU_F : U_F ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hU_L : U_L ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hSVD : U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ) :
    ∃ W ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m),
      U_Fᵀ * W = 0 ∧
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
  classical
  set C : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.cos (θ i))
  set A : Matrix (Fin p) (Fin m) ℝ := U_F * P
  set B : Matrix (Fin p) (Fin m) ℝ := U_L * Q
  set R : Matrix (Fin p) (Fin m) ℝ := B - A * C
  have hCT : Cᵀ = C := Matrix.diagonal_transpose _
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hP
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  have hAA : Aᵀ * A = 1 := by
    calc
      (U_F * P)ᵀ * (U_F * P) = Pᵀ * (U_Fᵀ * U_F) * P := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [stiefel_transpose_mul_self hU_F, Matrix.mul_one, hPtP]
  have hBB : Bᵀ * B = 1 := by
    calc
      (U_L * Q)ᵀ * (U_L * Q) = Qᵀ * (U_Lᵀ * U_L) * Q := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [stiefel_transpose_mul_self hU_L, Matrix.mul_one, hQtQ]
  have hAB : Aᵀ * B = C := by
    calc
      (U_F * P)ᵀ * (U_L * Q) = Pᵀ * (U_Fᵀ * U_L) * Q := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Pᵀ * P) * C * (Qᵀ * Q) := by rw [hSVD]; simp only [Matrix.mul_assoc]
      _ = C := by rw [hPtP, hQtQ, Matrix.one_mul, Matrix.mul_one]
  have hBA : Bᵀ * A = C := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hCT] using
      congrArg Matrix.transpose hAB
  have hAR : Aᵀ * R = 0 := by
    change Aᵀ * (B - A * C) = 0
    rw [Matrix.mul_sub, hAB, ← Matrix.mul_assoc, hAA, Matrix.one_mul, sub_self]
  have hUFR : U_Fᵀ * R = 0 := by
    calc
      U_Fᵀ * R = (P * Pᵀ) * (U_Fᵀ * R) := by rw [hPPt, Matrix.one_mul]
      _ = P * (Aᵀ * R) := by
        have hAt : Aᵀ = Pᵀ * U_Fᵀ := Matrix.transpose_mul U_F P
        rw [hAt]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hAR, Matrix.mul_zero]
  have hRR : Rᵀ * R = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
    change (B - A * C)ᵀ * (B - A * C) = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2)
    calc
      (B - A * C)ᵀ * (B - A * C) =
          Bᵀ * B - (Bᵀ * A) * C - C * (Aᵀ * B) + C * (Aᵀ * A) * C := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul A C, hCT,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.mul_assoc]; abel
      _ = 1 - C * C := by rw [hBB, hBA, hAB, hAA, Matrix.mul_one]; abel
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [C]; linarith [Real.sin_sq_add_cos_sq (θ i)]
        · simp [C, hij]
  let I₀ := {i : Fin m // Real.sin (θ i) = 0}
  let I₁ := {i : Fin m // Real.sin (θ i) ≠ 0}
  let a : Fin m → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (U_F.col j)
  let w₀ : I₁ → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ (Real.sin (θ i.1))⁻¹ • WithLp.toLp 2 (R.col i.1)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    Submodule.span ℝ (Set.range (Sum.elim a w₀))
  have hK_le : Module.finrank ℝ K ≤ m + Fintype.card I₁ := by
    calc
      Module.finrank ℝ K ≤ (Set.range (Sum.elim a w₀)).toFinset.card :=
        finrank_span_le_card (Set.range (Sum.elim a w₀))
      _ = (Finset.univ.image (Sum.elim a w₀)).card := by rw [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset (Fin m ⊕ I₁)).card := Finset.card_image_le
      _ = m + Fintype.card I₁ := by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have hI_sum : Fintype.card I₀ + Fintype.card I₁ = m := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sumCompl (fun i : Fin m ↦ Real.sin (θ i) = 0))
  have horth_dim : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = p := by
    rw [Submodule.finrank_add_finrank_orthogonal K, finrank_euclideanSpace_fin]
  have hcard_le : Fintype.card I₀ ≤ Module.finrank ℝ Kᗮ := by omega
  let e : I₀ → Fin (Module.finrank ℝ Kᗮ) := fun i ↦ Fin.castLE hcard_le (Fintype.equivFin I₀ i)
  have he_inj : Function.Injective e :=
    (Fin.castLE_injective hcard_le).comp (Fintype.equivFin I₀).injective
  let b := stdOrthonormalBasis ℝ Kᗮ
  let w₁ : I₀ → EuclideanSpace ℝ (Fin p) := fun i ↦ (b (e i) : EuclideanSpace ℝ (Fin p))
  let w : Fin m → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ if h : Real.sin (θ i) = 0 then w₁ ⟨i, h⟩ else w₀ ⟨i, h⟩
  let W : Matrix (Fin p) (Fin m) ℝ := Matrix.of fun r i ↦ (w i).ofLp r
  have hW_col : ∀ i : Fin m, WithLp.toLp 2 (W.col i) = w i := fun _ ↦ by ext; rfl
  have ha_mem : ∀ j : Fin m, a j ∈ K := fun j ↦ Submodule.subset_span ⟨Sum.inl j, rfl⟩
  have hw₀_mem : ∀ i : I₁, w₀ i ∈ K := fun i ↦ Submodule.subset_span ⟨Sum.inr i, rfl⟩
  have hw₁_mem : ∀ i : I₀, w₁ i ∈ Kᗮ := fun i ↦ (b (e i)).2
  have hw_pos : ∀ (i : Fin m) (hi : Real.sin (θ i) = 0), w i = w₁ ⟨i, hi⟩ := fun i hi ↦ by
    simp [w, hi]
  have hw_neg : ∀ (i : Fin m) (hi : Real.sin (θ i) ≠ 0), w i = w₀ ⟨i, hi⟩ := fun i hi ↦ by
    simp [w, hi]
  refine ⟨W, mem_stiefel_of_transpose_mul_self ?_, ?_, ?_⟩
  · ext i j
    rw [← inner_toLp_col W W i j, hW_col i, hW_col j, Matrix.one_apply]
    by_cases hi : Real.sin (θ i) = 0 <;> by_cases hj : Real.sin (θ j) = 0
    · rw [hw_pos i hi, hw_pos j hj,
        (Submodule.coe_inner Kᗮ (b (e ⟨i, hi⟩)) (b (e ⟨j, hj⟩))).symm,
        (orthonormal_iff_ite.mp b.orthonormal) (e ⟨i, hi⟩) (e ⟨j, hj⟩)]
      have heq : e ⟨i, hi⟩ = e ⟨j, hj⟩ ↔ i = j := by rw [he_inj.eq_iff, Subtype.mk.injEq]
      simp [heq]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [hw_pos i hi, hw_neg j hj, ite_eq_right_iff.mpr fun h ↦ (hij h).elim, real_inner_comm]
      exact (Submodule.mem_orthogonal K _).mp (hw₁_mem ⟨i, hi⟩) _ (hw₀_mem ⟨j, hj⟩)
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [hw_neg i hi, hw_pos j hj, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      exact (Submodule.mem_orthogonal K _).mp (hw₁_mem ⟨j, hj⟩) _ (hw₀_mem ⟨i, hi⟩)
    · rw [hw_neg i hi, hw_neg j hj]
      simp only [w₀, real_inner_smul_left, real_inner_smul_right, inner_toLp_col, hRR]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]; field_simp
      · simp [hij]
  · ext j i
    rw [← inner_toLp_col U_F W j i, hW_col i, Matrix.zero_apply]
    change ⟪a j, w i⟫_ℝ = 0
    by_cases hi : Real.sin (θ i) = 0
    · rw [hw_pos i hi]
      exact (Submodule.mem_orthogonal K _).mp (hw₁_mem ⟨i, hi⟩) _ (ha_mem j)
    · rw [hw_neg i hi]
      simp only [w₀, real_inner_smul_right]
      have haR : ⟪a j, WithLp.toLp 2 (R.col i)⟫_ℝ = (U_Fᵀ * R) j i := inner_toLp_col U_F R j i
      rw [haR, show (U_Fᵀ * R) j i = 0 from congrFun (congrFun hUFR j) i, mul_zero]
  · ext r i
    change R r i = (W * Matrix.diagonal (fun k ↦ Real.sin (θ k))) r i
    rw [Matrix.mul_diagonal]
    change R r i = (w i).ofLp r * Real.sin (θ i)
    by_cases hi : Real.sin (θ i) = 0
    · have hRcol : dotProduct (R.col i) (R.col i) = 0 := by
        rw [dotProduct_col, hRR, Matrix.diagonal_apply_eq, hi]; norm_num
      have hsum0 : ∑ k : Fin p, R k i ^ 2 = 0 := by
        simpa [dotProduct, Matrix.col_apply, sq] using hRcol
      have hRr : R r i = 0 := sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 r (Finset.mem_univ r)
      rw [hRr, hi, mul_zero]
    · rw [hw_neg i hi]
      simp only [w₀, PiLp.smul_apply, smul_eq_mul, Matrix.col_apply]
      rw [mul_comm ((Real.sin (θ i))⁻¹) (R r i), mul_assoc, inv_mul_cancel₀ hi, mul_one]

/-! ### 4. Appendix E Formula Edge-Case Witnesses -/

/-- Counterexample witnessing that the raw geodesic endpoints $U(0) = U_F P$ and $U(1) = U_L Q$
need not equal the given frames $U_F$ and $U_L$ when $P \ne I_m$ or $Q \ne I_m$, even though
their orthogonal projectors match (`NIPS_v1.tex`, line 824). -/
theorem not_geodesic_endpoints_eq_frames_finTwo :
    let U_F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0
    U_F ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      U_L ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      P ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ ∧
      U_Fᵀ * W = 0 ∧
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i)) ∧
      (∀ t : ℝ, grassmannGeodesic U_F P W θ t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) ∧
      grassmannGeodesic U_F P W θ 0 = U_F * P ∧
      grassmannGeodesic U_F P W θ 1 = U_L * Q ∧
      grassmannGeodesic U_F P W θ 0 ≠ U_F ∧
      grassmannGeodesic U_F P W θ 1 ≠ U_L ∧
      grassmannGeodesic U_F P W θ 0 * (grassmannGeodesic U_F P W θ 0)ᵀ = U_F * U_Fᵀ ∧
      grassmannGeodesic U_F P W θ 1 * (grassmannGeodesic U_F P W θ 1)ᵀ = U_L * U_Lᵀ := by
  intro U_F U_L P Q θ W
  have hUF : U_F ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) :=
    mem_stiefel_of_transpose_mul_self (by simp [U_F])
  have hUL : U_L ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) :=
    mem_stiefel_of_transpose_mul_self
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [U_L, Matrix.mul_apply])
  have hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hSVD : U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_F, U_L, P, Q, θ, Matrix.mul_apply]
  have hWsin :
      U_L * Q - U_F * P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
        W * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_F, U_L, P, Q, θ, W, Matrix.mul_apply]
  have hmem :
      ∀ t : ℝ, grassmannGeodesic U_F P W θ t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
    intro t
    have hUt : grassmannGeodesic U_F P W θ t = P := by
      simp [grassmannGeodesic_def, U_F, θ, W, Matrix.diagonal_one]
    rw [hUt]
    exact mem_stiefel_of_transpose_mul_self ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hP)
  have hne0 : grassmannGeodesic U_F P W θ 0 ≠ U_F := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [grassmannGeodesic_zero, U_F, P] at h00
  have hne1 : grassmannGeodesic U_F P W θ 1 ≠ U_L := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [grassmannGeodesic_one hWsin, U_L, Q, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  exact ⟨hUF, hUL, hP, hQ, hSVD, by simp [W], hWsin, hmem,
    grassmannGeodesic_zero U_F P W θ, grassmannGeodesic_one hWsin, hne0, hne1,
    grassmannGeodesic_zero_projector U_F hP W θ,
    grassmannGeodesic_one_projector hQ hWsin⟩

/-- Singularity of $\mathrm{diag}(\sin\theta)$ (`NIPS_v1.tex`, line 823): whenever two orthonormal
frames $U_F, U_L \in \mathrm{St}(m, p)$ share a unit vector $U_F a = U_L b$ with $\|a\|_2 = 1$
(such as the constant observable $1$ in both the Fourier and Legendre dictionaries), some
principal angle has $\sin\theta_i = 0$, so $\mathrm{diag}(\sin\theta)$ has determinant $0$ and is
not invertible. -/
theorem not_isUnit_sin_diag_of_shared_direction {p m : ℕ}
    {U_F U_L : Matrix (Fin p) (Fin m) ℝ}
    {P Q : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hU_F : U_F ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hU_L : U_L ∈ Matrix.stiefelMatrixSet (Fin p) (Fin m))
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hSVD : U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ)
    (hshared : ∃ a b : Fin m → ℝ, dotProduct a a = 1 ∧ U_F.mulVec a = U_L.mulVec b) :
    (∃ i : Fin m, Real.sin (θ i) = 0) ∧
      (Matrix.diagonal (fun i ↦ Real.sin (θ i))).det = 0 ∧
      ¬ IsUnit (Matrix.diagonal (fun i ↦ Real.sin (θ i))) := by
  rcases hshared with ⟨a, b, ha, hab⟩
  have hb : dotProduct b b = 1 := by
    rw [← dotProduct_mulVec_of_stiefel hU_L b, ← hab, dotProduct_mulVec_of_stiefel hU_F a, ha]
  set x : Fin m → ℝ := Qᵀ.mulVec b
  set y : Fin m → ℝ := Pᵀ.mulVec a
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hP
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP
  have hQT_st : Qᵀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin m) :=
    mem_stiefel_of_transpose_mul_self (by simpa only [Matrix.transpose_transpose] using hQQt)
  have hPT_st : Pᵀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin m) :=
    mem_stiefel_of_transpose_mul_self (by simpa only [Matrix.transpose_transpose] using hPPt)
  have hx : dotProduct x x = 1 := (dotProduct_mulVec_of_stiefel hQT_st b).trans hb
  have hy : dotProduct y y = 1 := (dotProduct_mulVec_of_stiefel hPT_st a).trans ha
  have hmul : (U_Fᵀ * U_L).mulVec b = a := by
    rw [← Matrix.mulVec_mulVec, ← hab, Matrix.mulVec_mulVec, stiefel_transpose_mul_self hU_F,
      Matrix.one_mulVec]
  have hy_diag : y = (Matrix.diagonal (fun i ↦ Real.cos (θ i))).mulVec x := by
    calc
      y = Pᵀ.mulVec ((U_Fᵀ * U_L).mulVec b) := by rw [hmul]
      _ = (Pᵀ * (P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ)).mulVec b := by
        rw [hSVD, Matrix.mulVec_mulVec]
      _ = ((Pᵀ * P) * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ).mulVec b := by
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ Real.cos (θ i))).mulVec x := by
        rw [hPtP, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hsum_sin : ∑ i : Fin m, Real.sin (θ i) ^ 2 * x i ^ 2 = 0 := by
    have hx_sum : ∑ i : Fin m, x i ^ 2 = 1 := by simpa only [dotProduct, sq] using hx
    have hy_sum : ∑ i : Fin m, (Real.cos (θ i) * x i) ^ 2 = 1 := by
      have hys := hy; rw [hy_diag] at hys
      simpa only [dotProduct, Matrix.mulVec_diagonal, sq] using hys
    calc
      ∑ i : Fin m, Real.sin (θ i) ^ 2 * x i ^ 2 =
          ∑ i : Fin m, (x i ^ 2 - (Real.cos (θ i) * x i) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by nlinarith [Real.sin_sq_add_cos_sq (θ i)]
      _ = 1 - 1 := by rw [Finset.sum_sub_distrib, hx_sum, hy_sum]
      _ = 0 := sub_self 1
  have hterm : ∀ i : Fin m, Real.sin (θ i) ^ 2 * x i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      hsum_sin i (Finset.mem_univ i)
  have hx_ne : ∃ i : Fin m, x i ≠ 0 := by
    by_contra hnone
    have hzero : ∀ i : Fin m, x i = 0 := fun i ↦ by by_contra hxi; exact hnone ⟨i, hxi⟩
    have hx0 : dotProduct x x = 0 := by simp [dotProduct, hzero]
    linarith [hx, hx0]
  obtain ⟨i, hxi⟩ := hx_ne
  have hsin : Real.sin (θ i) = 0 :=
    (mul_eq_zero.mp (hterm i)).elim sq_eq_zero_iff.mp fun hx2 ↦ (hxi (sq_eq_zero_iff.mp hx2)).elim
  have hdet : (Matrix.diagonal (fun k ↦ Real.sin (θ k))).det = 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hsin
  exact ⟨⟨i, hsin⟩, hdet,
    fun hu ↦ not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu)⟩

/-- Concrete $2 \times 2$ witness for `not_isUnit_sin_diag_of_shared_direction` where
$U_F = I_2$ and $U_L = \mathrm{diag}(1, -1)$ share $e_0$. -/
theorem not_isUnit_sin_diag_finTwo_shared_e0 :
    let U_F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    U_F ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      U_L ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      P ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ ∧
      (Matrix.diagonal (fun i ↦ Real.sin (θ i))).det = 0 ∧
      ¬ IsUnit (Matrix.diagonal (fun i ↦ Real.sin (θ i))) := by
  intro U_F U_L P Q θ
  have hUF : U_F ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) :=
    mem_stiefel_of_transpose_mul_self (by simp [U_F])
  have hUL : U_L ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) :=
    mem_stiefel_of_transpose_mul_self
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [U_L, Matrix.mul_apply])
  have hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := OneMemClass.one_mem _
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hSVD : U_Fᵀ * U_L = P * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Qᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_F, U_L, P, Q, θ, Matrix.mul_apply]
  have hshared : ∃ a b : Fin 2 → ℝ, dotProduct a a = 1 ∧ U_F.mulVec a = U_L.mulVec b :=
    ⟨![1, 0], ![1, 0], by simp [dotProduct],
      by ext i; fin_cases i <;> simp [U_F, U_L, Matrix.mulVec, dotProduct]⟩
  obtain ⟨_, hdet, hnot⟩ :=
    not_isUnit_sin_diag_of_shared_direction hUF hUL hP hQ hSVD hshared
  exact ⟨hUF, hUL, hP, hQ, hSVD, hdet, hnot⟩

end Papers.arxiv_2607_04493

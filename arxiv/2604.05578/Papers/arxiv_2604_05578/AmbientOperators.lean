/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ambient Euclidean Carriers, Thin Domains, and Bellman–Isaacs Operators

Provides the Euclidean carriers (`SpatialVec`, `ThinVec`, `thinSplitEquiv`), matrix–operator
trace bridges, thin-domain geometry (`thinDomain`, `topBoundary`, `bottomBoundary`,
`lateralBoundary`), and Bellman–Isaacs operators (`bellmanIsaacs`, `bellmanIsaacsOp`) together with
uniform boundedness, ellipticity, and joint continuity for `arXiv:2604.05578`.

## Main declarations

* `Papers.«arxiv-2604.05578».SpatialVec`, `Papers.«arxiv-2604.05578».ThinVec`,
  `Papers.«arxiv-2604.05578».thinSplitEquiv`, `Papers.«arxiv-2604.05578».rowVecToThin`,
  `Papers.«arxiv-2604.05578».thinProd`, `Papers.«arxiv-2604.05578».spatialMatrixToCLM`,
  `Papers.«arxiv-2604.05578».spatialOpToMatrix`, `Papers.«arxiv-2604.05578».thinMatrixToCLM`,
  `Papers.«arxiv-2604.05578».thinOpToMatrix`, `Papers.«arxiv-2604.05578».matrixTraceThinOp`,
  `Papers.«arxiv-2604.05578».matrixTraceSpatialOp`,
  `Papers.«arxiv-2604.05578».matrixTraceThinOp_transpose_mul`,
  `Papers.«arxiv-2604.05578».matrixTraceSpatialOp_transpose_mul`: ambient Euclidean carriers and
  matrix–operator bridges.
* `Papers.«arxiv-2604.05578».thinDomain`, `Papers.«arxiv-2604.05578».topBoundary`,
  `Papers.«arxiv-2604.05578».bottomBoundary`, `Papers.«arxiv-2604.05578».lateralBoundary`,
  `Papers.«arxiv-2604.05578».closure_thinDomain_eq`,
  `Papers.«arxiv-2604.05578».frontier_thinDomain_eq`,
  `Papers.«arxiv-2604.05578».closure_thinDomain_subset_prod`,
  `Papers.«arxiv-2604.05578».isCompact_closure_thinDomain`: thin domain and boundary strata.
* `Papers.«arxiv-2604.05578».bellmanIsaacsTerm`, `Papers.«arxiv-2604.05578».bellmanIsaacs`,
  `Papers.«arxiv-2604.05578».bellmanIsaacsOpTerm`, `Papers.«arxiv-2604.05578».bellmanIsaacsOp`,
  `Papers.«arxiv-2604.05578».bellmanIsaacsOp_eq`,
  `Papers.«arxiv-2604.05578».isDegenerateElliptic_bellmanIsaacsOp`,
  `Papers.«arxiv-2604.05578».abs_bellmanIsaacsOp_sub_le`,
  `Papers.«arxiv-2604.05578».continuousOn_bellmanIsaacsOp`,
  `Papers.«arxiv-2604.05578».IsUniformModulus`,
  `Papers.«arxiv-2604.05578».IsBellmanIsaacsRegular`: Bellman–Isaacs operators and regularity.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 1 (`\label{dirichlet}`, `\label{eq5.5+}`): thin domain, boundaries, and operator.
* Section 2 (`\label{h.1}`, `\label{h.2}`): Bellman–Isaacs operator and regularity.
* Section 5 (`\label{k.1}`): domain inclusion
  `\overline{\Omega_\varepsilon} \subset \overline{\Omega} \times [-1, 1]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Ambient Euclidean Carriers and Matrix–Operator Bridges -/

section CarriersAndMatrices

/-- The `N`-dimensional spatial Euclidean carrier `ℝ^N`. -/
abbrev SpatialVec (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The `(N + 1)`-dimensional thin-domain Euclidean carrier `ℝ^N × ℝ` with `ℓ²` norm. -/
abbrev ThinVec (N : ℕ) := WithLp 2 (SpatialVec N × ℝ)

/-- Pair constructor `(r, s) ↦ WithLp.toLp 2 (r, s)` into `ThinVec N`. -/
def rowVecToThin {N : ℕ} (r : SpatialVec N) (s : ℝ) : ThinVec N := WithLp.toLp 2 (r, s)

/-- Unfolding equality for `rowVecToThin`. -/
theorem rowVecToThin_def {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    rowVecToThin r s = WithLp.toLp 2 (r, s) := by rw [rowVecToThin]

@[simp, grind =]
theorem rowVecToThin_apply {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    rowVecToThin r s = WithLp.toLp 2 (r, s) := by rw [rowVecToThin]

@[fun_prop]
theorem continuous_rowVecToThin {N : ℕ} :
    Continuous (fun p : SpatialVec N × ℝ ↦ rowVecToThin p.1 p.2) :=
  WithLp.prod_continuous_toLp 2 (SpatialVec N) ℝ

theorem inner_rowVecToThin {N : ℕ} (r₁ r₂ : SpatialVec N) (s₁ s₂ : ℝ) :
    ⟪rowVecToThin r₁ s₁, rowVecToThin r₂ s₂⟫_ℝ = ⟪r₁, r₂⟫_ℝ + s₁ * s₂ := by
  simp [rowVecToThin_apply, mul_comm]

theorem norm_sq_rowVecToThin {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    ‖rowVecToThin r s‖ ^ 2 = ‖r‖ ^ 2 + s ^ 2 := by
  simp [rowVecToThin_apply, WithLp.prod_norm_sq_eq_of_L2]

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] ThinVec N`. -/
def thinSplitEquiv (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] ThinVec N where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init z.ofLp), z.ofLp (Fin.last N))
  invFun p := WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2)
  left_inv z := by apply WithLp.ofLp_injective 2; simp [Fin.snoc_init_self]
  right_inv p := by
    apply WithLp.ofLp_injective 2; ext1
    · apply WithLp.ofLp_injective 2; ext i; simp [Fin.init]
    · simp
  map_add' z₁ z₂ := by
    apply WithLp.ofLp_injective 2; ext1
    · apply WithLp.ofLp_injective 2; ext i; simp [Fin.init]
    · simp
  map_smul' c z := by
    apply WithLp.ofLp_injective 2; ext1
    · apply WithLp.ofLp_injective 2; ext i; simp [Fin.init]
    · simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Fin.init]

/-- Unfolding equality for `thinSplitEquiv`. -/
theorem thinSplitEquiv_def (N : ℕ) :
    ⇑(thinSplitEquiv N) = fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init z.ofLp), z.ofLp (Fin.last N)) := by
  ext z; rw [thinSplitEquiv]; rfl

@[simp, grind =]
theorem thinSplitEquiv_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    thinSplitEquiv N z =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init z.ofLp), z.ofLp (Fin.last N)) := by
  rw [thinSplitEquiv]; rfl

@[simp, grind =]
theorem thinSplitEquiv_symm_apply (N : ℕ) (p : ThinVec N) :
    (thinSplitEquiv N).symm p = WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2) := by
  rw [thinSplitEquiv]; rfl

theorem thinSplitEquiv_inner {N : ℕ} (z w : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪thinSplitEquiv N z, thinSplitEquiv N w⟫_ℝ = ⟪z, w⟫_ℝ :=
  (thinSplitEquiv N).inner_map_map z w

theorem thinSplitEquiv_symm_inner {N : ℕ} (p q : ThinVec N) :
    ⟪(thinSplitEquiv N).symm p, (thinSplitEquiv N).symm q⟫_ℝ = ⟪p, q⟫_ℝ :=
  (thinSplitEquiv N).symm.inner_map_map p q

theorem thinSplitEquiv_rowVecToThin_symm {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (thinSplitEquiv N).symm (rowVecToThin r s) = WithLp.toLp 2 (Fin.snoc r.ofLp s) := by
  rw [rowVecToThin_apply, thinSplitEquiv_symm_apply]

/-- Product cylinder `A × B` embedded in `ThinVec N`. -/
def thinProd {N : ℕ} (A : Set (SpatialVec N)) (B : Set ℝ) : Set (ThinVec N) :=
  WithLp.ofLp ⁻¹' (A ×ˢ B)

/-- Unfolding equality for `thinProd`. -/
theorem thinProd_def {N : ℕ} (A : Set (SpatialVec N)) (B : Set ℝ) :
    thinProd A B = WithLp.ofLp ⁻¹' (A ×ˢ B) := by rw [thinProd]

@[simp, grind =]
theorem mem_thinProd_iff {N : ℕ} {A : Set (SpatialVec N)} {B : Set ℝ} {z : ThinVec N} :
    z ∈ thinProd A B ↔ z.fst ∈ A ∧ z.snd ∈ B := by rw [thinProd]; rfl

theorem isClosed_thinProd {N : ℕ} {A : Set (SpatialVec N)} {B : Set ℝ}
    (hA : IsClosed A) (hB : IsClosed B) : IsClosed (thinProd A B) :=
  (hA.prod hB).preimage (WithLp.prod_continuous_ofLp 2 (SpatialVec N) ℝ)

theorem isCompact_thinProd {N : ℕ} {A : Set (SpatialVec N)} {B : Set ℝ}
    (hA : IsCompact A) (hB : IsCompact B) : IsCompact (thinProd A B) := by
  have heq : thinProd A B =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm '' (A ×ˢ B) := by
    ext z; exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw⟩
  rw [heq]
  exact (hA.prod hB).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.continuous

/-- Continuous linear endomorphism on `SpatialVec N` associated to an `N × N` matrix. -/
def spatialMatrixToCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    SpatialVec N →L[ℝ] SpatialVec N :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A

/-- Unfolding equality for `spatialMatrixToCLM`. -/
theorem spatialMatrixToCLM_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    spatialMatrixToCLM A = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A := by
  rw [spatialMatrixToCLM]

theorem spatialMatrixToCLM_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : SpatialVec N) :
    spatialMatrixToCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  rw [spatialMatrixToCLM]; rfl

/-- The `N × N` matrix of a continuous linear endomorphism on `SpatialVec N`. -/
def spatialOpToMatrix {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) : Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm X

/-- Unfolding equality for `spatialOpToMatrix`. -/
theorem spatialOpToMatrix_def {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) :
    spatialOpToMatrix X = (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm X := by
  rw [spatialOpToMatrix]

@[simp, grind =]
theorem spatialOpToMatrix_spatialMatrixToCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    spatialOpToMatrix (spatialMatrixToCLM A) = A := by
  rw [spatialOpToMatrix_def, spatialMatrixToCLM_def, StarAlgEquiv.symm_apply_apply]

@[simp, grind =]
theorem spatialMatrixToCLM_spatialOpToMatrix {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) :
    spatialMatrixToCLM (spatialOpToMatrix X) = X := by
  rw [spatialMatrixToCLM_def, spatialOpToMatrix_def, StarAlgEquiv.apply_symm_apply]

@[simp]
theorem spatialMatrixToCLM_zero {N : ℕ} :
    spatialMatrixToCLM (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  rw [spatialMatrixToCLM_def, map_zero]

@[simp]
theorem spatialMatrixToCLM_one {N : ℕ} :
    spatialMatrixToCLM (1 : Matrix (Fin N) (Fin N) ℝ) =
      ContinuousLinearMap.id ℝ (SpatialVec N) := by
  rw [spatialMatrixToCLM_def, map_one]; rfl

theorem spatialMatrixToCLM_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    spatialMatrixToCLM (A + B) = spatialMatrixToCLM A + spatialMatrixToCLM B := by
  rw [spatialMatrixToCLM_def, spatialMatrixToCLM_def, spatialMatrixToCLM_def, map_add]

theorem spatialMatrixToCLM_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    spatialMatrixToCLM (c • A) = c • spatialMatrixToCLM A := by
  rw [spatialMatrixToCLM_def, spatialMatrixToCLM_def, map_smul]

theorem spatialMatrixToCLM_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    spatialMatrixToCLM (A * B) = (spatialMatrixToCLM A).comp (spatialMatrixToCLM B) := by
  rw [spatialMatrixToCLM_def, spatialMatrixToCLM_def, spatialMatrixToCLM_def, map_mul]; rfl

theorem spatialOpToMatrix_apply {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) (i j : Fin N) :
    spatialOpToMatrix X i j = ⟪X (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
  conv_rhs => rw [← spatialMatrixToCLM_spatialOpToMatrix X, spatialMatrixToCLM_apply]
  rw [EuclideanSpace.inner_single_right]
  simp only [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

theorem isSymmetric_spatialMatrixToCLM_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (spatialMatrixToCLM A).IsSymmetric ↔ A.IsSymm := by
  rw [spatialMatrixToCLM_def, LinearMap.IsSymmetric]
  change (∀ x y, ⟪Matrix.toEuclideanLin A x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ↔ _
  rw [← LinearMap.IsSymmetric, Matrix.isSymmetric_toEuclideanLin_iff, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm]

theorem isSymm_spatialOpToMatrix_iff {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) :
    (spatialOpToMatrix X).IsSymm ↔ X.IsSymmetric := by
  rw [← isSymmetric_spatialMatrixToCLM_iff, spatialMatrixToCLM_spatialOpToMatrix]

/-- Continuous linear endomorphism on `ThinVec N` associated to an `(N + 1) × (N + 1)` matrix. -/
def thinMatrixToCLM {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ThinVec N →L[ℝ] ThinVec N :=
  (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A).comp
      (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Unfolding equality for `thinMatrixToCLM`. -/
theorem thinMatrixToCLM_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    thinMatrixToCLM A =
      (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A).comp
          (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [thinMatrixToCLM]

theorem thinMatrixToCLM_apply {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (v : ThinVec N) :
    thinMatrixToCLM A v = thinSplitEquiv N
      (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A ((thinSplitEquiv N).symm v)) := by
  rw [thinMatrixToCLM]; rfl

/-- The `(N + 1) × (N + 1)` matrix of a continuous linear endomorphism on `ThinVec N`. -/
def thinOpToMatrix {N : ℕ} (X : ThinVec N →L[ℝ] ThinVec N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ)).symm
    ((thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (X.comp (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap))

/-- Unfolding equality for `thinOpToMatrix`. -/
theorem thinOpToMatrix_def {N : ℕ} (X : ThinVec N →L[ℝ] ThinVec N) :
    thinOpToMatrix X = (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ)).symm
      ((thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (X.comp (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap)) := by
  rw [thinOpToMatrix]

@[simp, grind =]
theorem thinOpToMatrix_thinMatrixToCLM {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    thinOpToMatrix (thinMatrixToCLM A) = A := by
  rw [thinOpToMatrix_def, thinMatrixToCLM_def]
  have hcomp :
      (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A).comp
              (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
            (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap) =
        Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A := by ext v; simp
  rw [hcomp, StarAlgEquiv.symm_apply_apply]

@[simp, grind =]
theorem thinMatrixToCLM_thinOpToMatrix {N : ℕ} (X : ThinVec N →L[ℝ] ThinVec N) :
    thinMatrixToCLM (thinOpToMatrix X) = X := by
  rw [thinMatrixToCLM_def, thinOpToMatrix_def, StarAlgEquiv.apply_symm_apply]
  ext1 v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (thinSplitEquiv N).apply_symm_apply (X ((thinSplitEquiv N) ((thinSplitEquiv N).symm v)))
    |>.trans (congrArg X ((thinSplitEquiv N).apply_symm_apply v))

@[simp]
theorem thinMatrixToCLM_zero {N : ℕ} :
    thinMatrixToCLM (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 0 := by
  ext1 v; rw [thinMatrixToCLM_apply, map_zero, zero_apply, map_zero]; rfl

@[simp]
theorem thinMatrixToCLM_one {N : ℕ} :
    thinMatrixToCLM (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
      ContinuousLinearMap.id ℝ (ThinVec N) := by
  ext1 v; rw [thinMatrixToCLM_apply, map_one]; exact (thinSplitEquiv N).apply_symm_apply v

theorem thinMatrixToCLM_add {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    thinMatrixToCLM (A + B) = thinMatrixToCLM A + thinMatrixToCLM B := by
  ext1 v; rw [thinMatrixToCLM_apply, map_add, add_apply, map_add]; rfl

theorem thinMatrixToCLM_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    thinMatrixToCLM (c • A) = c • thinMatrixToCLM A := by
  ext1 v; rw [thinMatrixToCLM_apply, map_smul, smul_apply, map_smul]; rfl

theorem thinMatrixToCLM_mul {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    thinMatrixToCLM (A * B) = (thinMatrixToCLM A).comp (thinMatrixToCLM B) := by
  ext1 v
  rw [thinMatrixToCLM_apply, map_mul]
  change thinSplitEquiv N ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A)
      ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) B) ((thinSplitEquiv N).symm v))) =
    thinMatrixToCLM A (thinMatrixToCLM B v)
  rw [thinMatrixToCLM_apply, thinMatrixToCLM_apply, LinearIsometryEquiv.symm_apply_apply]

theorem thinOpToMatrix_apply {N : ℕ} (X : ThinVec N →L[ℝ] ThinVec N) (i j : Fin (N + 1)) :
    thinOpToMatrix X i j =
      ⟪X (thinSplitEquiv N (EuclideanSpace.single j 1)),
        thinSplitEquiv N (EuclideanSpace.single i 1)⟫_ℝ := by
  conv_rhs => rw [← thinMatrixToCLM_thinOpToMatrix X, thinMatrixToCLM_apply,
    LinearIsometryEquiv.symm_apply_apply, thinSplitEquiv_inner]
  rw [EuclideanSpace.inner_single_right]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

theorem isSymmetric_thinMatrixToCLM_iff {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (thinMatrixToCLM A).IsSymmetric ↔ A.IsSymm := by
  rw [← isSymmetric_spatialMatrixToCLM_iff A]
  constructor
  · intro h v w
    have hv := h (thinSplitEquiv N v) (thinSplitEquiv N w)
    change ⟪thinMatrixToCLM A (thinSplitEquiv N v), thinSplitEquiv N w⟫_ℝ =
      ⟪thinSplitEquiv N v, thinMatrixToCLM A (thinSplitEquiv N w)⟫_ℝ at hv
    rwa [thinMatrixToCLM_apply, thinMatrixToCLM_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, thinSplitEquiv_inner, thinSplitEquiv_inner] at hv
  · intro h v w
    have hv := h ((thinSplitEquiv N).symm v) ((thinSplitEquiv N).symm w)
    change ⟪thinMatrixToCLM A v, w⟫_ℝ = ⟪v, thinMatrixToCLM A w⟫_ℝ
    rw [thinMatrixToCLM_apply, thinMatrixToCLM_apply]
    change ⟪thinSplitEquiv N (Matrix.toEuclideanLin A ((thinSplitEquiv N).symm v)), w⟫_ℝ =
      ⟪v, thinSplitEquiv N (Matrix.toEuclideanLin A ((thinSplitEquiv N).symm w))⟫_ℝ
    rw [← (thinSplitEquiv N).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    symm
    rw [← (thinSplitEquiv N).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    exact hv.symm

theorem isSymm_thinOpToMatrix_iff {N : ℕ} (X : ThinVec N →L[ℝ] ThinVec N) :
    (thinOpToMatrix X).IsSymm ↔ X.IsSymmetric := by
  rw [← isSymmetric_thinMatrixToCLM_iff, thinMatrixToCLM_thinOpToMatrix]

theorem continuous_thinMatrixToCLM {N : ℕ} : Continuous (thinMatrixToCLM (N := N)) := by
  have h : thinMatrixToCLM (N := N) =
      fun A ↦ (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) A).comp
          (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext A v; rw [thinMatrixToCLM_def]
  rw [h]
  exact ((ContinuousLinearMap.compL ℝ (ThinVec N) (EuclideanSpace ℝ (Fin (N + 1))) (ThinVec N)
    (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap).continuous).comp
    (((ContinuousLinearMap.compL ℝ (ThinVec N) (EuclideanSpace ℝ (Fin (N + 1)))
      (EuclideanSpace ℝ (Fin (N + 1)))).flip
      (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
      Matrix.continuous_toEuclideanCLM)

theorem continuous_thinOpToMatrix {N : ℕ} : Continuous (thinOpToMatrix (N := N)) := by
  have h : thinOpToMatrix (N := N) = fun X ↦
      (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ)).symm
        ((thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (X.comp (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap)) := by
    ext X i j; rw [thinOpToMatrix_def]
  rw [h]
  exact Matrix.continuous_toEuclideanCLM_symm.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ThinVec N)
      (EuclideanSpace ℝ (Fin (N + 1)))
      (thinSplitEquiv N).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ThinVec N)
        (ThinVec N)).flip
        (thinSplitEquiv N).toContinuousLinearEquiv.toContinuousLinearMap).continuous)

/-- Matrix trace pairing `tr(A · thinOpToMatrix X)` for `X : ThinVec N →L[ℝ] ThinVec N`. -/
def matrixTraceThinOp {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (X : ThinVec N →L[ℝ] ThinVec N) : ℝ :=
  (A * thinOpToMatrix X).trace

/-- Unfolding equality for `matrixTraceThinOp`. -/
theorem matrixTraceThinOp_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (X : ThinVec N →L[ℝ] ThinVec N) :
    matrixTraceThinOp A X = (A * thinOpToMatrix X).trace := by rw [matrixTraceThinOp]

@[simp, grind =]
theorem matrixTraceThinOp_thinMatrixToCLM {N : ℕ} (A M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    matrixTraceThinOp A (thinMatrixToCLM M) = (A * M).trace := by
  rw [matrixTraceThinOp_def, thinOpToMatrix_thinMatrixToCLM]

/-- Matrix trace pairing `tr(A · spatialOpToMatrix X)` for `X : SpatialVec N →L[ℝ] SpatialVec N`. -/
def matrixTraceSpatialOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  (A * spatialOpToMatrix X).trace

/-- Unfolding equality for `matrixTraceSpatialOp`. -/
theorem matrixTraceSpatialOp_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (X : SpatialVec N →L[ℝ] SpatialVec N) :
    matrixTraceSpatialOp A X = (A * spatialOpToMatrix X).trace := by rw [matrixTraceSpatialOp]

@[simp, grind =]
theorem matrixTraceSpatialOp_spatialMatrixToCLM {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℝ) :
    matrixTraceSpatialOp A (spatialMatrixToCLM M) = (A * M).trace := by
  rw [matrixTraceSpatialOp_def, spatialOpToMatrix_spatialMatrixToCLM]

private lemma trace_transpose_mul_sum {k n : ℕ} (σ : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((σᵀ * σ) * M).trace = ∑ i : Fin k, ∑ a : Fin n, ∑ b : Fin n, σ i a * (σ i b * M b a) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin k, σ i a * σ i b) * M b a =
      ∑ a : Fin n, ∑ i : Fin k, ∑ b : Fin n, σ i a * (σ i b * M b a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1, Finset.sum_comm]

private lemma toLp_row_eq_sum_single {n : ℕ} (r : Fin n → ℝ) :
    (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n)) =
      ∑ a : Fin n, r a • EuclideanSpace.single a 1 := by
  apply WithLp.ofLp_injective 2; ext a
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Key quadratic-form identity `tr(σᵀ σ X) = ∑ i, ⟪X (row_i), row_i⟫_ℝ` on `ThinVec N`. -/
theorem matrixTraceThinOp_transpose_mul {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ)
    (X : ThinVec N →L[ℝ] ThinVec N) :
    matrixTraceThinOp (σᵀ * σ) X =
      ∑ i : Fin k, ⟪X (thinSplitEquiv N (WithLp.toLp 2 (σ i))),
        thinSplitEquiv N (WithLp.toLp 2 (σ i))⟫_ℝ := by
  rw [matrixTraceThinOp_def, trace_transpose_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : thinSplitEquiv N (WithLp.toLp 2 (σ i)) =
      ∑ a : Fin (N + 1), σ i a • thinSplitEquiv N (EuclideanSpace.single a 1) := by
    rw [toLp_row_eq_sum_single (σ i), map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  conv_rhs => rw [hrow, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_right, thinOpToMatrix_apply]

/-- Key quadratic-form identity `tr(σᵀ σ X) = ∑ i, ⟪X (row_i), row_i⟫_ℝ` on `SpatialVec N`. -/
theorem matrixTraceSpatialOp_transpose_mul {N k : ℕ} (σ : Matrix (Fin k) (Fin N) ℝ)
    (X : SpatialVec N →L[ℝ] SpatialVec N) :
    matrixTraceSpatialOp (σᵀ * σ) X =
      ∑ i : Fin k, ⟪X (WithLp.toLp 2 (σ i)), WithLp.toLp 2 (σ i)⟫_ℝ := by
  rw [matrixTraceSpatialOp_def, trace_transpose_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [toLp_row_eq_sum_single (σ i), map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_right, spatialOpToMatrix_apply]

theorem matrixTraceThinOp_transpose_mul_mono {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ)
    {X Y : ThinVec N →L[ℝ] ThinVec N} (hXY : ∀ v : ThinVec N, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    matrixTraceThinOp (σᵀ * σ) X ≤ matrixTraceThinOp (σᵀ * σ) Y := by
  rw [matrixTraceThinOp_transpose_mul, matrixTraceThinOp_transpose_mul]
  exact Finset.sum_le_sum fun i _ ↦ hXY _

theorem matrixTraceSpatialOp_transpose_mul_mono {N k : ℕ} (σ : Matrix (Fin k) (Fin N) ℝ)
    {X Y : SpatialVec N →L[ℝ] SpatialVec N} (hXY : ∀ v : SpatialVec N, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    matrixTraceSpatialOp (σᵀ * σ) X ≤ matrixTraceSpatialOp (σᵀ * σ) Y := by
  rw [matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul]
  exact Finset.sum_le_sum fun i _ ↦ hXY _

theorem sum_norm_sq_row_eq_frobenius {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) :
    ∑ i : Fin k, ‖thinSplitEquiv N (WithLp.toLp 2 (σ i))‖ ^ 2 = ‖σ‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin (N + 1), ‖σ i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

private lemma sum_mul_le_sqrt_prod {k : ℕ} (a b : Fin k → ℝ) :
    ∑ i : Fin k, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)

theorem abs_matrixTraceThinOp_transpose_mul_sub_le {N k : ℕ}
    (σ₁ σ₂ : Matrix (Fin k) (Fin (N + 1)) ℝ) (X₁ X₂ : ThinVec N →L[ℝ] ThinVec N) :
    |matrixTraceThinOp (σ₁ᵀ * σ₁) X₁ - matrixTraceThinOp (σ₂ᵀ * σ₂) X₂| ≤
      ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * ‖σ₁ - σ₂‖ * (‖σ₁‖ + ‖σ₂‖) := by
  rw [matrixTraceThinOp_transpose_mul, matrixTraceThinOp_transpose_mul, ← Finset.sum_sub_distrib]
  let r₁ : Fin k → ThinVec N := fun i ↦ thinSplitEquiv N (WithLp.toLp 2 (σ₁ i))
  let r₂ : Fin k → ThinVec N := fun i ↦ thinSplitEquiv N (WithLp.toLp 2 (σ₂ i))
  have hterm : ∀ i : Fin k, |⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ| ≤
      ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 + ‖X₂‖ * ‖r₁ i - r₂ i‖ * (‖r₁ i‖ + ‖r₂ i‖) := fun i ↦ by
    have hid : ⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ =
        ⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ + ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ +
          ⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ := by
      simp only [sub_apply, inner_sub_left, map_sub, inner_sub_right]; ring
    have h1 : |⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ| ≤ ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 := by
      calc |⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ|
          ≤ ‖(X₁ - X₂) (r₁ i)‖ * ‖r₁ i‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖X₁ - X₂‖ * ‖r₁ i‖) * ‖r₁ i‖ :=
            mul_le_mul_of_nonneg_right ((X₁ - X₂).le_opNorm _) (norm_nonneg _)
        _ = ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 := by ring
    have h2 : |⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ| ≤ ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₁ i‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (X₂.le_opNorm _) (norm_nonneg _))
    have h3 : |⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ| ≤ ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₂ i‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖X₂ (r₂ i)‖ * ‖r₁ i - r₂ i‖ ≤ (‖X₂‖ * ‖r₂ i‖) * ‖r₁ i - r₂ i‖ :=
              mul_le_mul_of_nonneg_right (X₂.le_opNorm _) (norm_nonneg _)
          _ = ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₂ i‖ := by ring)
    have ha1 := abs_add_le (⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ + ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ)
      ⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ
    have ha2 := abs_add_le ⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ
    rw [hid]; linarith
  have hsum_diff : ∑ i : Fin k, ‖r₁ i - r₂ i‖ ^ 2 = ‖σ₁ - σ₂‖ ^ 2 := by
    have heq : ∀ i : Fin k, r₁ i - r₂ i = thinSplitEquiv N (WithLp.toLp 2 ((σ₁ - σ₂) i)) :=
      fun i ↦ by simp only [r₁, r₂, ← map_sub]; rfl
    simp_rw [heq]; exact sum_norm_sq_row_eq_frobenius (σ₁ - σ₂)
  have hcs1 : ∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₁ i‖ ≤ ‖σ₁ - σ₂‖ * ‖σ₁‖ := by
    refine (sum_mul_le_sqrt_prod _ _).trans_eq ?_
    rw [hsum_diff, sum_norm_sq_row_eq_frobenius σ₁, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hcs2 : ∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₂ i‖ ≤ ‖σ₁ - σ₂‖ * ‖σ₂‖ := by
    refine (sum_mul_le_sqrt_prod _ _).trans_eq ?_
    rw [hsum_diff, sum_norm_sq_row_eq_frobenius σ₂, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  calc |∑ i : Fin k, (⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ)|
      ≤ ∑ i : Fin k, |⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, (‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 + ‖X₂‖ * ‖r₁ i - r₂ i‖ * (‖r₁ i‖ + ‖r₂ i‖)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖X₁ - X₂‖ * (∑ i : Fin k, ‖r₁ i‖ ^ 2) +
          ‖X₂‖ * ((∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₁ i‖) +
            (∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₂ i‖)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum]
    _ ≤ ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * (‖σ₁ - σ₂‖ * ‖σ₁‖ + ‖σ₁ - σ₂‖ * ‖σ₂‖) := by
        rw [sum_norm_sq_row_eq_frobenius σ₁]; gcongr
    _ = ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * ‖σ₁ - σ₂‖ * (‖σ₁‖ + ‖σ₂‖) := by ring

end CarriersAndMatrices

/-! ### Section 2: Thin Domain and Boundary Strata -/

section ThinDomainSection

/-- The thin domain `Ω_ε = {(x, y) ∈ Ω × ℝ | ε g⁻(x) < y < ε g⁺(x)}`. -/
def thinDomain {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ Ω ∧ ε * gMinus z.fst < z.snd ∧ z.snd < ε * gPlus z.fst}

/-- The top boundary `∂_T Ω_ε = {(x, y) | x ∈ closure Ω, y = ε g⁺(x)}`. -/
def topBoundary {N : ℕ} (Ω : Set (SpatialVec N)) (gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = ε * gPlus z.fst}

/-- The bottom boundary `∂_B Ω_ε = {(x, y) | x ∈ closure Ω, y = ε g⁻(x)}`. -/
def bottomBoundary {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus : SpatialVec N → ℝ) (ε : ℝ) :
    Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = ε * gMinus z.fst}

/-- The lateral boundary `∂_L Ω_ε = {(x, y) | x ∈ frontier Ω, ε g⁻(x) ≤ y ≤ ε g⁺(x)}`. -/
def lateralBoundary {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ frontier Ω ∧ ε * gMinus z.fst ≤ z.snd ∧ z.snd ≤ ε * gPlus z.fst}

/-- Unfolding equality for `thinDomain`. -/
theorem thinDomain_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    thinDomain Ω gMinus gPlus ε =
      {z : ThinVec N | z.fst ∈ Ω ∧ ε * gMinus z.fst < z.snd ∧ z.snd < ε * gPlus z.fst} := by
  rw [thinDomain]

/-- Unfolding equality for `topBoundary`. -/
theorem topBoundary_def {N : ℕ} (Ω : Set (SpatialVec N)) (gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    topBoundary Ω gPlus ε = {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = ε * gPlus z.fst} := by
  rw [topBoundary]

/-- Unfolding equality for `bottomBoundary`. -/
theorem bottomBoundary_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus : SpatialVec N → ℝ) (ε : ℝ) :
    bottomBoundary Ω gMinus ε =
      {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = ε * gMinus z.fst} := by
  rw [bottomBoundary]

/-- Unfolding equality for `lateralBoundary`. -/
theorem lateralBoundary_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (ε : ℝ) :
    lateralBoundary Ω gMinus gPlus ε = {z : ThinVec N |
      z.fst ∈ frontier Ω ∧ ε * gMinus z.fst ≤ z.snd ∧ z.snd ≤ ε * gPlus z.fst} := by
  rw [lateralBoundary]

@[simp, grind =]
theorem mem_thinDomain_iff {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} {z : ThinVec N} :
    z ∈ thinDomain Ω gMinus gPlus ε ↔
      z.fst ∈ Ω ∧ ε * gMinus z.fst < z.snd ∧ z.snd < ε * gPlus z.fst := by
  rw [thinDomain_def]; rfl

@[simp, grind =]
theorem mem_topBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)} {gPlus : SpatialVec N → ℝ}
    {ε : ℝ} {z : ThinVec N} :
    z ∈ topBoundary Ω gPlus ε ↔ z.fst ∈ closure Ω ∧ z.snd = ε * gPlus z.fst := by
  rw [topBoundary_def]; rfl

@[simp, grind =]
theorem mem_bottomBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus : SpatialVec N → ℝ}
    {ε : ℝ} {z : ThinVec N} :
    z ∈ bottomBoundary Ω gMinus ε ↔ z.fst ∈ closure Ω ∧ z.snd = ε * gMinus z.fst := by
  rw [bottomBoundary_def]; rfl

@[simp, grind =]
theorem mem_lateralBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} {z : ThinVec N} :
    z ∈ lateralBoundary Ω gMinus gPlus ε ↔
      z.fst ∈ frontier Ω ∧ ε * gMinus z.fst ≤ z.snd ∧ z.snd ≤ ε * gPlus z.fst := by
  rw [lateralBoundary_def]; rfl

private lemma isClosed_preimage_snd_sub_mul {N : ℕ} {B : Set (SpatialVec N)}
    (hB : IsClosed B) {g : SpatialVec N → ℝ} (hg : ContinuousOn g B) (ε : ℝ)
    {T : Set ℝ} (hT : IsClosed T) :
    IsClosed {z : ThinVec N | z.fst ∈ B ∧ (z.snd - ε * g z.fst) ∈ T} := by
  let S : Set (ThinVec N) := (WithLp.fstL 2 ℝ (SpatialVec N) ℝ) ⁻¹' B
  have hS : IsClosed S := hB.preimage (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous
  have hcont : ContinuousOn (fun z : ThinVec N ↦ z.snd - ε * g z.fst) S :=
    (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.continuousOn.sub
      (continuousOn_const.mul (hg.comp
        (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.continuousOn fun _ hz ↦ hz))
  exact hcont.preimage_isClosed_of_isClosed hS hT

theorem isOpen_thinDomain {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} (hΩ : IsOpen Ω) (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) : IsOpen (thinDomain Ω gMinus gPlus ε) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rw [mem_thinDomain_iff] at hz
  have hcl : closure Ω ∈ 𝓝 z.fst := Filter.mem_of_superset (hΩ.mem_nhds hz.1) subset_closure
  have hcM : ContinuousAt gMinus z.fst := (hgM z.fst (subset_closure hz.1)).continuousAt hcl
  have hcP : ContinuousAt gPlus z.fst := (hgP z.fst (subset_closure hz.1)).continuousAt hcl
  have h1 : ∀ᶠ w in 𝓝 z, w.fst ∈ Ω :=
    (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.continuousAt (hΩ.mem_nhds hz.1)
  have h2 : ∀ᶠ w in 𝓝 z, ε * gMinus w.fst < w.snd := by
    have hc : ContinuousAt (fun w : ThinVec N ↦ w.snd - ε * gMinus w.fst) z :=
      (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.continuousAt.sub
        (continuousAt_const.mul (hcM.comp
          (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.continuousAt))
    exact (hc.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.1))).mono fun _ hw ↦ sub_pos.mp hw
  have h3 : ∀ᶠ w in 𝓝 z, w.snd < ε * gPlus w.fst := by
    have hc : ContinuousAt (fun w : ThinVec N ↦ ε * gPlus w.fst - w.snd) z :=
      (continuousAt_const.mul (hcP.comp
        (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.continuousAt)).sub
        (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.continuousAt
    exact (hc.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.2))).mono fun _ hw ↦ sub_pos.mp hw
  exact (h1.and (h2.and h3)).mono fun _ hw ↦ mem_thinDomain_iff.mpr hw

theorem isClosed_topBoundary {N : ℕ} {Ω : Set (SpatialVec N)} {gPlus : SpatialVec N → ℝ}
    {ε : ℝ} (hgP : ContinuousOn gPlus (closure Ω)) : IsClosed (topBoundary Ω gPlus ε) := by
  convert isClosed_preimage_snd_sub_mul isClosed_closure hgP ε
    (isClosed_singleton (x := (0 : ℝ))) using 1
  ext z; simp [sub_eq_zero]

theorem isClosed_bottomBoundary {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus : SpatialVec N → ℝ}
    {ε : ℝ} (hgM : ContinuousOn gMinus (closure Ω)) : IsClosed (bottomBoundary Ω gMinus ε) := by
  convert isClosed_preimage_snd_sub_mul isClosed_closure hgM ε
    (isClosed_singleton (x := (0 : ℝ))) using 1
  ext z; simp [sub_eq_zero]

theorem isClosed_lateralBoundary {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω)) :
    IsClosed (lateralBoundary Ω gMinus gPlus ε) := by
  have h1 := isClosed_preimage_snd_sub_mul isClosed_frontier
    (hgM.mono frontier_subset_closure) ε (isClosed_Ici (a := (0 : ℝ)))
  have h2 := isClosed_preimage_snd_sub_mul isClosed_frontier
    (hgP.mono frontier_subset_closure) ε (isClosed_Iic (a := (0 : ℝ)))
  convert h1.inter h2 using 1
  ext z; simp only [mem_lateralBoundary_iff, mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Iic,
    sub_nonneg, sub_nonpos]; tauto

/-- Exact characterization of the closure `closure (thinDomain Ω gMinus gPlus ε)`. -/
theorem closure_thinDomain_eq {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hε : 0 < ε) :
    closure (thinDomain Ω gMinus gPlus ε) =
      {z : ThinVec N | z.fst ∈ closure Ω ∧ ε * gMinus z.fst ≤ z.snd ∧ z.snd ≤ ε * gPlus z.fst} := by
  let K : Set (ThinVec N) :=
    {z : ThinVec N | z.fst ∈ closure Ω ∧ ε * gMinus z.fst ≤ z.snd ∧ z.snd ≤ ε * gPlus z.fst}
  have hK_closed : IsClosed K := by
    have h1 := isClosed_preimage_snd_sub_mul isClosed_closure hgM ε (isClosed_Ici (a := (0 : ℝ)))
    have h2 := isClosed_preimage_snd_sub_mul isClosed_closure hgP ε (isClosed_Iic (a := (0 : ℝ)))
    convert h1.inter h2 using 1
    ext z; simp only [K, mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Iic, sub_nonneg, sub_nonpos]
    tauto
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ?_) hK_closed) ?_
  · rw [mem_thinDomain_iff] at hz; exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  · rintro z ⟨hxcl, hlow, hhigh⟩
    rw [Metric.mem_closure_iff]; intro δ hδ
    let yMid : ℝ := ε * (gMinus z.fst + gPlus z.fst) / 2
    have hgap : ε * gMinus z.fst < yMid ∧ yMid < ε * gPlus z.fst := by
      have := hlt z.fst hxcl; constructor <;> dsimp [yMid] <;> nlinarith
    let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * (|yMid - z.snd| + 1)))
    have ht : 0 < t ∧ t < 1 := ⟨lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    let y' : ℝ := (1 - t) * z.snd + t * yMid
    have hy'_dist : |y' - z.snd| < δ / 2 := by
      have hid : y' - z.snd = t * (yMid - z.snd) := by dsimp [y']; ring
      have hp : |yMid - z.snd| + 1 ≠ 0 := by positivity
      rw [hid, abs_mul, abs_of_pos ht.1]
      calc t * |yMid - z.snd| ≤ (δ / (2 * (|yMid - z.snd| + 1))) * |yMid - z.snd| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < (δ / (2 * (|yMid - z.snd| + 1))) * (|yMid - z.snd| + 1) := by gcongr; linarith
        _ = (δ * (|yMid - z.snd| + 1)) / (2 * (|yMid - z.snd| + 1)) := by ring
        _ = δ / 2 := by
            calc (δ * (|yMid - z.snd| + 1)) / (2 * (|yMid - z.snd| + 1))
                = (δ * (|yMid - z.snd| + 1)) / ((|yMid - z.snd| + 1) * 2) := by ring_nf
              _ = δ / 2 := by rw [← div_div, mul_div_cancel_right₀ _ hp]
    have hy'_bounds : ε * gMinus z.fst < y' ∧ y' < ε * gPlus z.fst := by
      constructor <;> dsimp [y'] <;> nlinarith [ht.1, ht.2, hgap.1, hgap.2]
    have hnhds : ∀ᶠ x' in 𝓝[closure Ω] z.fst, ε * gMinus x' < y' ∧ y' < ε * gPlus x' :=
      (((continuousOn_const.mul hgM) z.fst hxcl).eventually (Iio_mem_nhds hy'_bounds.1)).and
        (((continuousOn_const.mul hgP) z.fst hxcl).eventually (Ioi_mem_nhds hy'_bounds.2))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnhds)
    obtain ⟨x', hx'Ω, hx'dist⟩ := Metric.mem_closure_iff.mp hxcl (min r (δ / 2))
      (lt_min hr_pos (half_pos hδ))
    have hx'bounds := hr_sub (by rw [dist_comm]; exact hx'dist.trans_le (min_le_left _ _))
      (subset_closure hx'Ω)
    refine ⟨rowVecToThin x' y', mem_thinDomain_iff.mpr ⟨hx'Ω, hx'bounds.1, hx'bounds.2⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - rowVecToThin x' y'‖ ^ 2 = ‖z.fst - x'‖ ^ 2 + (z.snd - y') ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [rowVecToThin_apply, Real.norm_eq_abs]
    have hdx : ‖z.fst - x'‖ < δ / 2 :=
      dist_eq_norm z.fst x' ▸ hx'dist.trans_le (min_le_right _ _)
    have hdy : |z.snd - y'| < δ / 2 := by rwa [abs_sub_comm]
    have h1 : ‖z.fst - x'‖ ^ 2 < (δ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (z.fst - x')]) hdx
    have h2 : (z.snd - y') ^ 2 < (δ / 2) ^ 2 := by
      rw [← sq_abs (z.snd - y')]; exact sq_lt_sq' (by linarith [abs_nonneg (z.snd - y')]) hdy
    nlinarith [norm_nonneg (z - rowVecToThin x' y'), sq_nonneg δ]

/-- Exact frontier decomposition `∂Ω_ε = ∂_T Ω_ε ∪ ∂_B Ω_ε ∪ ∂_L Ω_ε`. -/
theorem frontier_thinDomain_eq {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {ε : ℝ} (hΩ : IsOpen Ω) (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hε : 0 < ε) :
    frontier (thinDomain Ω gMinus gPlus ε) =
      topBoundary Ω gPlus ε ∪ bottomBoundary Ω gMinus ε ∪ lateralBoundary Ω gMinus gPlus ε := by
  rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq, closure_thinDomain_eq hgM hgP hlt hε]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_thinDomain_iff, mem_union, mem_topBoundary_iff,
    mem_bottomBoundary_iff, mem_lateralBoundary_iff, hΩ.frontier_eq]
  constructor
  · rintro ⟨⟨hxcl, hlow, hhigh⟩, hnot⟩
    by_cases hxΩ : z.fst ∈ Ω
    · have hne : ¬ (ε * gMinus z.fst < z.snd ∧ z.snd < ε * gPlus z.fst) := fun h ↦ hnot ⟨hxΩ, h⟩
      rcases eq_or_lt_of_le hlow with hbot | hgt
      · left; right; exact ⟨hxcl, hbot.symm⟩
      · left; left; exact ⟨hxcl, le_antisymm hhigh (not_lt.mp fun h ↦ hne ⟨hgt, h⟩)⟩
    · right; exact ⟨⟨hxcl, hxΩ⟩, hlow, hhigh⟩
  · rintro ((⟨hxcl, hzT⟩ | ⟨hxcl, hzB⟩) | ⟨⟨hxcl, hxΩ⟩, hlow, hhigh⟩)
    · refine ⟨⟨hxcl, ?_, hzT.le⟩, fun h ↦ lt_irrefl _ (hzT ▸ h.2.2)⟩
      rw [hzT]; exact mul_le_mul_of_nonneg_left (hlt z.fst hxcl).le hε.le
    · refine ⟨⟨hxcl, hzB.ge, ?_⟩, fun h ↦ lt_irrefl _ (hzB ▸ h.2.1)⟩
      rw [hzB]; exact mul_le_mul_of_nonneg_left (hlt z.fst hxcl).le hε.le
    · exact ⟨⟨hxcl, hlow, hhigh⟩, fun h ↦ hxΩ h.1⟩

theorem closure_thinDomain_subset_prod {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ} (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hε : 0 < ε) (hbound : ∀ x ∈ closure Ω, -1 ≤ ε * gMinus x ∧ ε * gPlus x ≤ 1) :
    closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
  rw [closure_thinDomain_eq hgM hgP hlt hε]
  rintro z ⟨hxcl, hlow, hhigh⟩
  exact mem_thinProd_iff.mpr ⟨hxcl, (hbound z.fst hxcl).1.trans hlow,
    hhigh.trans (hbound z.fst hxcl).2⟩

private lemma exists_abs_bound_pair {N : ℕ} {Ω : Set (SpatialVec N)}
    {g₁ g₂ : SpatialVec N → ℝ} (hbdd : Bornology.IsBounded Ω)
    (hg₁ : ContinuousOn g₁ (closure Ω)) (hg₂ : ContinuousOn g₂ (closure Ω)) :
    ∃ M ≥ (1 : ℝ), ∀ x ∈ closure Ω, |g₁ x| ≤ M ∧ |g₂ x| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg₁
  obtain ⟨M₂, hM₂⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg₂
  exact ⟨max (max M₁ M₂) 1, le_max_right _ _, fun x hx ↦
    ⟨(Real.norm_eq_abs _ ▸ hM₁ x hx).trans ((le_max_left M₁ M₂).trans (le_max_left _ 1)),
     (Real.norm_eq_abs _ ▸ hM₂ x hx).trans ((le_max_right M₁ M₂).trans (le_max_left _ 1))⟩⟩

theorem exists_pos_closure_thinDomain_subset_prod {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} (hbdd : Bornology.IsBounded Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
  obtain ⟨M, hM, hMb⟩ := exists_abs_bound_pair hbdd hgM hgP
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨M⁻¹, inv_pos.mpr hMp, fun ε ⟨hε0, hεM⟩ ↦
    closure_thinDomain_subset_prod hgM hgP hlt hε0 fun x hx ↦ ?_⟩
  have hεle : ε * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hεM.le hMp.le).trans_eq (inv_mul_cancel₀ hMp.ne')
  have hm1 : |ε * gMinus x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε0]
    exact (mul_le_mul_of_nonneg_left (hMb x hx).1 hε0.le).trans hεle
  have hm2 : |ε * gPlus x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε0]
    exact (mul_le_mul_of_nonneg_left (hMb x hx).2 hε0.le).trans hεle
  exact ⟨neg_le_of_abs_le hm1, (le_abs_self _).trans hm2⟩

theorem isCompact_closure_thinDomain {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ} (hbdd : Bornology.IsBounded Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hε : 0 < ε) :
    IsCompact (closure (thinDomain Ω gMinus gPlus ε)) := by
  obtain ⟨M, _, hMb⟩ := exists_abs_bound_pair hbdd hgM hgP
  have hsub : closure (thinDomain Ω gMinus gPlus ε) ⊆
      thinProd (closure Ω) (Icc (-(ε * M)) (ε * M)) := by
    rw [closure_thinDomain_eq hgM hgP hlt hε]
    rintro z ⟨hxcl, hlow, hhigh⟩
    exact mem_thinProd_iff.mpr ⟨hxcl,
      by nlinarith [(abs_le.mp (hMb z.fst hxcl).1).1, hε],
      by nlinarith [(abs_le.mp (hMb z.fst hxcl).2).2, hε]⟩
  exact (isCompact_thinProd hbdd.isCompact_closure isCompact_Icc).of_isClosed_subset
    isClosed_closure hsub

theorem disjoint_topBoundary_bottomBoundary {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ} (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hε : 0 < ε) : Disjoint (topBoundary Ω gPlus ε) (bottomBoundary Ω gMinus ε) := by
  rw [Set.disjoint_left]; rintro z ⟨hx, hzT⟩ ⟨_, hzB⟩
  linarith [mul_lt_mul_of_pos_left (hlt z.fst hx) hε]

end ThinDomainSection

/-! ### Section 3: Bellman–Isaacs Operator and Standing Hypotheses -/

section BellmanIsaacsAndStanding

/-- Single Bellman–Isaacs affine term `F_{λμ}(X, p, r, z)` on `(N + 1) × (N + 1)` matrices. -/
def bellmanIsaacsTerm {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) : ℝ :=
  -((σᵀ * σ) * X).trace - ⟪b, p⟫_ℝ + c * r - f

/-- Unfolding equality for `bellmanIsaacsTerm`. -/
theorem bellmanIsaacsTerm_def {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) :
    bellmanIsaacsTerm σ b c f X p r = -((σᵀ * σ) * X).trace - ⟪b, p⟫_ℝ + c * r - f := by
  rw [bellmanIsaacsTerm]

@[simp, grind =]
theorem bellmanIsaacsTerm_apply {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) :
    bellmanIsaacsTerm σ b c f X p r = -((σᵀ * σ) * X).trace - ⟪b, p⟫_ℝ + c * r - f := by
  rw [bellmanIsaacsTerm]

/-- Bellman–Isaacs matrix operator `F(X, p, r, z) = inf_{λ ∈ L} sup_{μ ∈ M} F_{λμ}(X, p, r, z)`. -/
def bellmanIsaacs {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) (z : ThinVec N) : ℝ :=
  sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
    bellmanIsaacsTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) X p r))

/-- Unfolding equality for `bellmanIsaacs`. -/
theorem bellmanIsaacs_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) (z : ThinVec N) :
    bellmanIsaacs σ b c f X p r z = sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
      bellmanIsaacsTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) X p r)) := by
  rw [bellmanIsaacs]

/-- Single Bellman–Isaacs affine term on `X : ThinVec N →L[ℝ] ThinVec N` with `(r, p, X)` slots. -/
def bellmanIsaacsOpTerm {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) : ℝ :=
  -matrixTraceThinOp (σᵀ * σ) X - ⟪b, p⟫_ℝ + c * r - f

/-- Unfolding equality for `bellmanIsaacsOpTerm`. -/
theorem bellmanIsaacsOpTerm_def {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    bellmanIsaacsOpTerm σ b c f r p X = -matrixTraceThinOp (σᵀ * σ) X - ⟪b, p⟫_ℝ + c * r - f := by
  rw [bellmanIsaacsOpTerm]

@[simp, grind =]
theorem bellmanIsaacsOpTerm_eq_term {N k : ℕ} (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) (b : ThinVec N)
    (c f : ℝ) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    bellmanIsaacsOpTerm σ b c f r p X = bellmanIsaacsTerm σ b c f (thinOpToMatrix X) p r := by
  rw [bellmanIsaacsOpTerm_def, bellmanIsaacsTerm_def, matrixTraceThinOp_def]

/-- Bellman–Isaacs operator on `ThinVec N →L[ℝ] ThinVec N` with `(z, r, p, X)` slot order. -/
def bellmanIsaacsOp {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (z : ThinVec N) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) : ℝ :=
  sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
    bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p X))

/-- Unfolding equality for `bellmanIsaacsOp`. -/
theorem bellmanIsaacsOp_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (z : ThinVec N) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    bellmanIsaacsOp σ b c f z r p X = sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
      bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p X)) := by
  rw [bellmanIsaacsOp]

/-- Exact bridge between `bellmanIsaacsOp` and `bellmanIsaacs`. -/
@[simp, grind =]
theorem bellmanIsaacsOp_eq {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (z : ThinVec N) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    bellmanIsaacsOp σ b c f z r p X = bellmanIsaacs σ b c f (thinOpToMatrix X) p r z := by
  rw [bellmanIsaacsOp_def, bellmanIsaacs_def]; simp_rw [bellmanIsaacsOpTerm_eq_term]

/-- Evaluating `bellmanIsaacsOp` on `thinMatrixToCLM A` recovers `bellmanIsaacs` on `A`. -/
theorem bellmanIsaacs_thinMatrixToCLM {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : ThinVec N) (r : ℝ) (z : ThinVec N) :
    bellmanIsaacsOp σ b c f z r p (thinMatrixToCLM A) = bellmanIsaacs σ b c f A p r z := by
  rw [bellmanIsaacsOp_eq, thinOpToMatrix_thinMatrixToCLM]

theorem abs_bellmanIsaacsOpTerm_le {N k : ℕ} {σ : Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : ThinVec N} {c f C_F : ℝ} (hσ : ‖σ‖ ≤ C_F) (hb : ‖b‖ ≤ C_F)
    (hc : |c| ≤ C_F) (hf : |f| ≤ C_F) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    |bellmanIsaacsOpTerm σ b c f r p X| ≤ C_F ^ 2 * ‖X‖ + C_F * ‖p‖ + C_F * |r| + C_F := by
  rw [bellmanIsaacsOpTerm_def]
  have htr : |matrixTraceThinOp (σᵀ * σ) X| ≤ C_F ^ 2 * ‖X‖ := by
    let zMat : Matrix (Fin k) (Fin (N + 1)) ℝ := 0
    have h0 := abs_matrixTraceThinOp_transpose_mul_sub_le σ zMat X 0
    have htr0 : matrixTraceThinOp (zMatᵀ * zMat) 0 = 0 := by simp [zMat, matrixTraceThinOp_def]
    rw [htr0, sub_zero] at h0
    simp only [zMat, sub_zero, norm_zero, zero_mul, add_zero] at h0
    calc |matrixTraceThinOp (σᵀ * σ) X| ≤ ‖X‖ * ‖σ‖ ^ 2 := h0
      _ ≤ ‖X‖ * C_F ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg σ) hσ 2) (norm_nonneg X)
      _ = C_F ^ 2 * ‖X‖ := mul_comm _ _
  have hbp : |⟪b, p⟫_ℝ| ≤ C_F * ‖p‖ :=
    (abs_real_inner_le_norm b p).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
  have hcr : |c * r| ≤ C_F * |r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg r)
  have ha1 := abs_add_le (-matrixTraceThinOp (σᵀ * σ) X - ⟪b, p⟫_ℝ + c * r) (-f)
  have ha2 := abs_add_le (-matrixTraceThinOp (σᵀ * σ) X - ⟪b, p⟫_ℝ) (c * r)
  have ha3 := abs_add_le (-matrixTraceThinOp (σᵀ * σ) X) (-⟪b, p⟫_ℝ)
  simp only [abs_neg, ← sub_eq_add_neg] at ha1 ha2 ha3
  linarith

section BellmanBounds

variable {N k : ℕ} {L M : Type*}
  {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
  {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}

theorem bddAbove_bellmanIsaacsOpTerm_range {z : ThinVec N} {C_F : ℝ}
    (hbound : ∀ (lam : L) (mu : M), ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧
      |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (lam : L) (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    BddAbove (Set.range fun mu : M ↦
      bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p X) := by
  refine ⟨C_F ^ 2 * ‖X‖ + C_F * ‖p‖ + C_F * |r| + C_F, ?_⟩
  rintro _ ⟨mu, rfl⟩
  obtain ⟨hσ, hb, hc, hf⟩ := hbound lam mu
  exact (le_abs_self _).trans (abs_bellmanIsaacsOpTerm_le hσ hb hc hf r p X)

theorem bddBelow_bellmanIsaacsOp_outer_range [Nonempty M] {z : ThinVec N} {C_F : ℝ}
    (hbound : ∀ (lam : L) (mu : M), ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧
      |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (r : ℝ) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
      bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p X)) := by
  obtain ⟨mu₀⟩ := ‹Nonempty M›
  refine ⟨-(C_F ^ 2 * ‖X‖ + C_F * ‖p‖ + C_F * |r| + C_F), ?_⟩
  rintro _ ⟨lam, rfl⟩
  obtain ⟨hσ, hb, hc, hf⟩ := hbound lam mu₀
  exact (neg_le_of_abs_le (abs_bellmanIsaacsOpTerm_le hσ hb hc hf r p X)).trans
    (le_csSup (bddAbove_bellmanIsaacsOpTerm_range hbound lam r p X) ⟨mu₀, rfl⟩)

private lemma sInf_sSup_le_add [Nonempty L] [Nonempty M] (u v : L → M → ℝ) (B : ℝ)
    (hbu : BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ u lam mu)))
    (hbv : ∀ lam : L, BddAbove (Set.range fun mu : M ↦ v lam mu))
    (hle : ∀ lam mu, u lam mu ≤ v lam mu + B) :
    sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ u lam mu)) ≤
      sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ v lam mu)) + B := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨lam, rfl⟩
  have h1 := csInf_le hbu ⟨lam, rfl⟩
  have h2 : sSup (Set.range fun mu : M ↦ u lam mu) ≤ sSup (Set.range fun mu : M ↦ v lam mu) + B :=
    csSup_le (Set.range_nonempty _) fun _ ⟨mu, hm⟩ ↦
      hm ▸ (hle lam mu).trans (add_le_add_left (le_csSup (hbv lam) ⟨mu, rfl⟩) B)
  dsimp only at h1; linarith

/-- Degenerate ellipticity of `bellmanIsaacsOp` whenever the coefficients are pointwise bounded. -/
theorem bellmanIsaacsOp_antitone_op [Nonempty L] [Nonempty M] {z : ThinVec N} {C_F : ℝ}
    (hbound : ∀ (lam : L) (mu : M), ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧
      |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (r : ℝ) (p : ThinVec N) {X Y : ThinVec N →L[ℝ] ThinVec N}
    (hXY : ∀ v : ThinVec N, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    bellmanIsaacsOp σ b c f z r p Y ≤ bellmanIsaacsOp σ b c f z r p X := by
  rw [bellmanIsaacsOp_def, bellmanIsaacsOp_def]
  have hle := sInf_sSup_le_add
    (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p Y)
    (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r p X) 0
    (bddBelow_bellmanIsaacsOp_outer_range hbound r p Y)
    (fun lam ↦ bddAbove_bellmanIsaacsOpTerm_range hbound lam r p X) fun lam mu ↦ by
      rw [bellmanIsaacsOpTerm_def, bellmanIsaacsOpTerm_def, add_zero]
      linarith [matrixTraceThinOp_transpose_mul_mono (σ lam mu z) hXY]
  linarith

/-- Global `TauCeti.PDE.IsDegenerateElliptic` for `bellmanIsaacsOp` under uniform boundedness. -/
theorem isDegenerateElliptic_bellmanIsaacsOp [Nonempty L] [Nonempty M] {C_F : ℝ}
    (hbound : ∀ (z : ThinVec N) (lam : L) (mu : M),
      ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F) :
    TauCeti.PDE.IsDegenerateElliptic (bellmanIsaacsOp σ b c f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  exact fun z r p _ _ _ _ hXY ↦ bellmanIsaacsOp_antitone_op (hbound z) r p hXY

/-- Monotonicity of `bellmanIsaacsOp` in the scalar slot `r` when `c_{λμ}(z) ≥ 0`. -/
theorem bellmanIsaacsOp_mono_r [Nonempty L] [Nonempty M] {z : ThinVec N} {C_F : ℝ}
    (hbound : ∀ (lam : L) (mu : M), ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧
      |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (hc_nonneg : ∀ (lam : L) (mu : M), 0 ≤ c lam mu z)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (p : ThinVec N) (X : ThinVec N →L[ℝ] ThinVec N) :
    bellmanIsaacsOp σ b c f z r₁ p X ≤ bellmanIsaacsOp σ b c f z r₂ p X := by
  rw [bellmanIsaacsOp_def, bellmanIsaacsOp_def]
  have hle := sInf_sSup_le_add
    (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r₁ p X)
    (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z) r₂ p X) 0
    (bddBelow_bellmanIsaacsOp_outer_range hbound r₁ p X)
    (fun lam ↦ bddAbove_bellmanIsaacsOpTerm_range hbound lam r₂ p X) fun lam mu ↦ by
      rw [bellmanIsaacsOpTerm_def, bellmanIsaacsOpTerm_def, add_zero]
      linarith [mul_le_mul_of_nonneg_left hr (hc_nonneg lam mu)]
  linarith

end BellmanBounds

/-- A uniform modulus of continuity `ω : ℝ → ℝ`: nonnegative, nondecreasing on `[0, ∞)`,
vanishing at `0`, and right-continuous at `0`. -/
def IsUniformModulus (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0)

/-- Unfolding equality for `IsUniformModulus`. -/
theorem isUniformModulus_def (ω : ℝ → ℝ) :
    IsUniformModulus ω =
      (ω 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0)) := by
  rw [IsUniformModulus]

@[simp, grind =]
theorem isUniformModulus_iff {ω : ℝ → ℝ} :
    IsUniformModulus ω ↔
      ω 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
  rw [IsUniformModulus]

/-- Standing regularity and boundedness condition `\eqref{h.2}` on `(σ, b, c, f)`. -/
def IsBellmanIsaacsRegular {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (C_F : ℝ) (ω_F : ℝ → ℝ) : Prop :=
  0 < C_F ∧ IsUniformModulus ω_F ∧
    (∀ (lam : L) (mu : M),
      ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn (b lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn (c lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn (f lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1))) ∧
    (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
      ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F) ∧
    (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      ∀ z' ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
        ‖σ lam mu z - σ lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
        ‖b lam mu z - b lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
        |c lam mu z - c lam mu z'| ≤ ω_F ‖z - z'‖ ∧
        |f lam mu z - f lam mu z'| ≤ ω_F ‖z - z'‖)

/-- Unfolding equality for `IsBellmanIsaacsRegular`. -/
theorem isBellmanIsaacsRegular_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (C_F : ℝ) (ω_F : ℝ → ℝ) :
    IsBellmanIsaacsRegular Ω σ b c f C_F ω_F =
      (0 < C_F ∧ IsUniformModulus ω_F ∧
        (∀ (lam : L) (mu : M),
          ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (b lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (c lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (f lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1))) ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
          ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F) ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
          ∀ z' ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
            ‖σ lam mu z - σ lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
            ‖b lam mu z - b lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
            |c lam mu z - c lam mu z'| ≤ ω_F ‖z - z'‖ ∧
            |f lam mu z - f lam mu z'| ≤ ω_F ‖z - z'‖)) := by
  rw [IsBellmanIsaacsRegular]

@[simp, grind =]
theorem isBellmanIsaacsRegular_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} :
    IsBellmanIsaacsRegular Ω σ b c f C_F ω_F ↔
      0 < C_F ∧ IsUniformModulus ω_F ∧
        (∀ (lam : L) (mu : M),
          ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (b lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (c lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
          ContinuousOn (f lam mu) (thinProd (closure Ω) (Icc (-1 : ℝ) 1))) ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
          ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F) ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
          ∀ z' ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
            ‖σ lam mu z - σ lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
            ‖b lam mu z - b lam mu z'‖ ≤ C_F * ‖z - z'‖ ∧
            |c lam mu z - c lam mu z'| ≤ ω_F ‖z - z'‖ ∧
            |f lam mu z - f lam mu z'| ≤ ω_F ‖z - z'‖) := by
  rw [IsBellmanIsaacsRegular]

/-- Quantitative difference bound for `bellmanIsaacsOp` on `closure Ω × [-1, 1]`. -/
theorem abs_bellmanIsaacsOp_sub_le {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {z₁ z₂ : ThinVec N} (hz₁ : z₁ ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (hz₂ : z₂ ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (r₁ r₂ : ℝ) (p₁ p₂ : ThinVec N) (X₁ X₂ : ThinVec N →L[ℝ] ThinVec N) :
    |bellmanIsaacsOp σ b c f z₁ r₁ p₁ X₁ - bellmanIsaacsOp σ b c f z₂ r₂ p₂ X₂| ≤
      C_F ^ 2 * ‖X₁ - X₂‖ + 2 * C_F ^ 2 * ‖X₂‖ * ‖z₁ - z₂‖ +
        C_F * ‖p₁ - p₂‖ + C_F * ‖p₂‖ * ‖z₁ - z₂‖ +
        C_F * |r₁ - r₂| + (|r₂| + 1) * ω_F ‖z₁ - z₂‖ := by
  rcases hreg with ⟨_, _, _, hbdd, hlip⟩
  let B : ℝ := C_F ^ 2 * ‖X₁ - X₂‖ + 2 * C_F ^ 2 * ‖X₂‖ * ‖z₁ - z₂‖ +
    C_F * ‖p₁ - p₂‖ + C_F * ‖p₂‖ * ‖z₁ - z₂‖ + C_F * |r₁ - r₂| + (|r₂| + 1) * ω_F ‖z₁ - z₂‖
  have hterm : ∀ (lam : L) (mu : M),
      |bellmanIsaacsOpTerm (σ lam mu z₁) (b lam mu z₁) (c lam mu z₁) (f lam mu z₁) r₁ p₁ X₁ -
        bellmanIsaacsOpTerm (σ lam mu z₂) (b lam mu z₂) (c lam mu z₂) (f lam mu z₂) r₂ p₂ X₂| ≤
          B := fun lam mu ↦ by
    obtain ⟨hσ1, hb1, hc1, _⟩ := hbdd z₁ hz₁ lam mu
    obtain ⟨hσ2, _, _, _⟩ := hbdd z₂ hz₂ lam mu
    obtain ⟨hlσ, hlb, hlc, hlf⟩ := hlip z₁ hz₁ z₂ hz₂ lam mu
    have htr := abs_matrixTraceThinOp_transpose_mul_sub_le (σ lam mu z₁) (σ lam mu z₂) X₁ X₂
    have htr1 : ‖X₁ - X₂‖ * ‖σ lam mu z₁‖ ^ 2 ≤ C_F ^ 2 * ‖X₁ - X₂‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hσ1 2) (norm_nonneg _)
    have htr2 : ‖X₂‖ * ‖σ lam mu z₁ - σ lam mu z₂‖ * (‖σ lam mu z₁‖ + ‖σ lam mu z₂‖) ≤
        2 * C_F ^ 2 * ‖X₂‖ * ‖z₁ - z₂‖ := by
      calc ‖X₂‖ * ‖σ lam mu z₁ - σ lam mu z₂‖ * (‖σ lam mu z₁‖ + ‖σ lam mu z₂‖)
          ≤ ‖X₂‖ * (C_F * ‖z₁ - z₂‖) * (2 * C_F) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlσ (norm_nonneg _)) (by linarith)
              (by positivity) (by positivity)
        _ = 2 * C_F ^ 2 * ‖X₂‖ * ‖z₁ - z₂‖ := by ring
    have hbp : |⟪b lam mu z₁, p₁⟫_ℝ - ⟪b lam mu z₂, p₂⟫_ℝ| ≤
        C_F * ‖p₁ - p₂‖ + C_F * ‖p₂‖ * ‖z₁ - z₂‖ := by
      have hid : ⟪b lam mu z₁, p₁⟫_ℝ - ⟪b lam mu z₂, p₂⟫_ℝ =
          ⟪b lam mu z₁, p₁ - p₂⟫_ℝ + ⟪b lam mu z₁ - b lam mu z₂, p₂⟫_ℝ := by
        rw [inner_sub_right, inner_sub_left]; ring
      have h1 : |⟪b lam mu z₁, p₁ - p₂⟫_ℝ| ≤ C_F * ‖p₁ - p₂‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
      have h2 : |⟪b lam mu z₁ - b lam mu z₂, p₂⟫_ℝ| ≤ C_F * ‖p₂‖ * ‖z₁ - z₂‖ := by
        calc |⟪b lam mu z₁ - b lam mu z₂, p₂⟫_ℝ|
            ≤ ‖b lam mu z₁ - b lam mu z₂‖ * ‖p₂‖ := abs_real_inner_le_norm _ _
          _ ≤ (C_F * ‖z₁ - z₂‖) * ‖p₂‖ := mul_le_mul_of_nonneg_right hlb (norm_nonneg _)
          _ = C_F * ‖p₂‖ * ‖z₁ - z₂‖ := by ring
      rw [hid]; linarith [abs_add_le ⟪b lam mu z₁, p₁ - p₂⟫_ℝ ⟪b lam mu z₁ - b lam mu z₂, p₂⟫_ℝ]
    have hcr : |c lam mu z₁ * r₁ - c lam mu z₂ * r₂| ≤ C_F * |r₁ - r₂| + |r₂| * ω_F ‖z₁ - z₂‖ := by
      have hid : c lam mu z₁ * r₁ - c lam mu z₂ * r₂ =
          c lam mu z₁ * (r₁ - r₂) + (c lam mu z₁ - c lam mu z₂) * r₂ := by ring
      have h1 : |c lam mu z₁ * (r₁ - r₂)| ≤ C_F * |r₁ - r₂| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      have h2 : |(c lam mu z₁ - c lam mu z₂) * r₂| ≤ |r₂| * ω_F ‖z₁ - z₂‖ := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hlc (abs_nonneg _)
      rw [hid]; linarith [abs_add_le (c lam mu z₁ * (r₁ - r₂)) ((c lam mu z₁ - c lam mu z₂) * r₂)]
    rw [bellmanIsaacsOpTerm_def, bellmanIsaacsOpTerm_def]
    set t₁ := matrixTraceThinOp ((σ lam mu z₁)ᵀ * σ lam mu z₁) X₁ -
      matrixTraceThinOp ((σ lam mu z₂)ᵀ * σ lam mu z₂) X₂
    set t₂ := ⟪b lam mu z₁, p₁⟫_ℝ - ⟪b lam mu z₂, p₂⟫_ℝ
    set t₃ := c lam mu z₁ * r₁ - c lam mu z₂ * r₂
    set t₄ := f lam mu z₁ - f lam mu z₂
    have hsplit : (-matrixTraceThinOp ((σ lam mu z₁)ᵀ * σ lam mu z₁) X₁ - ⟪b lam mu z₁, p₁⟫_ℝ +
        c lam mu z₁ * r₁ - f lam mu z₁) - (-matrixTraceThinOp ((σ lam mu z₂)ᵀ * σ lam mu z₂) X₂ -
        ⟪b lam mu z₂, p₂⟫_ℝ + c lam mu z₂ * r₂ - f lam mu z₂) = (-t₁) + (-t₂) + t₃ + (-t₄) := by
      dsimp [t₁, t₂, t₃, t₄]; ring
    have ha1 := abs_add_le ((-t₁) + (-t₂) + t₃) (-t₄)
    have ha2 := abs_add_le ((-t₁) + (-t₂)) t₃
    have ha3 := abs_add_le (-t₁) (-t₂)
    simp only [abs_neg] at ha1 ha2 ha3
    rw [hsplit]; dsimp [B]; linarith
  rw [bellmanIsaacsOp_def, bellmanIsaacsOp_def, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := sInf_sSup_le_add
      (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z₁) (b lam mu z₁) (c lam mu z₁) (f lam mu z₁)
        r₁ p₁ X₁)
      (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z₂) (b lam mu z₂) (c lam mu z₂) (f lam mu z₂)
        r₂ p₂ X₂) B
      (bddBelow_bellmanIsaacsOp_outer_range (hbdd z₁ hz₁) r₁ p₁ X₁)
      (fun lam ↦ bddAbove_bellmanIsaacsOpTerm_range (hbdd z₂ hz₂) lam r₂ p₂ X₂)
      fun lam mu ↦ by linarith [(abs_sub_le_iff.mp (hterm lam mu)).1]
    dsimp [B] at h ⊢; linarith
  · have h := sInf_sSup_le_add
      (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z₂) (b lam mu z₂) (c lam mu z₂) (f lam mu z₂)
        r₂ p₂ X₂)
      (fun lam mu ↦ bellmanIsaacsOpTerm (σ lam mu z₁) (b lam mu z₁) (c lam mu z₁) (f lam mu z₁)
        r₁ p₁ X₁) B
      (bddBelow_bellmanIsaacsOp_outer_range (hbdd z₂ hz₂) r₂ p₂ X₂)
      (fun lam ↦ bddAbove_bellmanIsaacsOpTerm_range (hbdd z₁ hz₁) lam r₁ p₁ X₁)
      fun lam mu ↦ by linarith [(abs_sub_le_iff.mp (hterm lam mu)).2]
    dsimp [B] at h ⊢; linarith

/-- Joint continuity of `bellmanIsaacsOp` on `(closure Ω × [-1, 1]) × ℝ × ThinVec N ×
L(ThinVec N)`. -/
theorem continuousOn_bellmanIsaacsOp {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F) :
    ContinuousOn
      (fun q : ThinVec N × ℝ × ThinVec N × (ThinVec N →L[ℝ] ThinVec N) ↦
        bellmanIsaacsOp σ b c f q.1 q.2.1 q.2.2.1 q.2.2.2)
      (thinProd (closure Ω) (Icc (-1 : ℝ) 1) ×ˢ univ) := by
  intro q₀ hq₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hCF := hreg.1; have hmod := hreg.2.1
  let Kω : ℝ := |q₀.2.1| + 1
  have hKω : 0 < Kω := by positivity
  obtain ⟨δ_ω, hδω_pos, hδω⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hmod.2.2.2.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / (6 * Kω) by positivity))))
  let D : ℝ := max 1 (max (C_F ^ 2) (max (2 * C_F ^ 2 * ‖q₀.2.2.2‖ + 1)
    (max C_F (C_F * ‖q₀.2.2.1‖ + 1))))
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min (δ_ω / 2) (ε / (6 * D)), lt_min (half_pos hδω_pos) (by positivity), fun q hq hd ↦ ?_⟩
  have hd_le : dist q q₀ < ε / (6 * D) := lt_of_lt_of_le hd (min_le_right _ _)
  have hdz : ‖q.1 - q₀.1‖ ≤ dist q q₀ := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist q.2 q₀.2 ≤ dist q q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdr : |q.2.1 - q₀.2.1| ≤ dist q q₀ := by
    rw [← Real.dist_eq]; exact ((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist q.2.1 q₀.2.1 ≤
      dist q.2 q₀.2)).trans hd2
  have hd22 : dist q.2.2 q₀.2.2 ≤ dist q q₀ :=
    ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q.2.2 q₀.2.2 ≤ dist q.2 q₀.2)).trans hd2
  have hdp : ‖q.2.2.1 - q₀.2.2.1‖ ≤ dist q q₀ := by
    rw [← dist_eq_norm]; exact ((by rw [Prod.dist_eq]; exact le_max_left _ _ :
      dist q.2.2.1 q₀.2.2.1 ≤ dist q.2.2 q₀.2.2)).trans hd22
  have hdX : ‖q.2.2.2 - q₀.2.2.2‖ ≤ dist q q₀ := by
    rw [← dist_eq_norm]; exact ((by rw [Prod.dist_eq]; exact le_max_right _ _ :
      dist q.2.2.2 q₀.2.2.2 ≤ dist q.2.2 q₀.2.2)).trans hd22
  have hω_small : ω_F ‖q.1 - q₀.1‖ < ε / (6 * Kω) := by
    have hm := hδω (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (q.1 - q₀.1))]
      exact hdz.trans_lt ((lt_of_lt_of_le hd (min_le_left _ _)).trans (half_lt_self hδω_pos)))
      (mem_Ici.mpr (norm_nonneg (q.1 - q₀.1)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hmod.2.1 _ (norm_nonneg (q.1 - q₀.1)))] at hm
  have hmain := abs_bellmanIsaacsOp_sub_le hreg hq.1 hq₀.1 q.2.1 q₀.2.1 q.2.2.1 q₀.2.2.1
    q.2.2.2 q₀.2.2.2
  have hD1 : C_F ^ 2 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD2 : 2 * C_F ^ 2 * ‖q₀.2.2.2‖ ≤ D := by
    have : 2 * C_F ^ 2 * ‖q₀.2.2.2‖ + 1 ≤ D :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hD3 : C_F ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD4 : C_F * ‖q₀.2.2.1‖ ≤ D := by
    have : C_F * ‖q₀.2.2.1‖ + 1 ≤ D := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have h6 : ∀ a b : ℝ, 0 ≤ b → a ≤ D → b < ε / (6 * D) → a * b < ε / 6 := fun a b hb ha hbl ↦ by
    calc a * b ≤ D * b := mul_le_mul_of_nonneg_right ha hb
      _ < D * (ε / (6 * D)) := mul_lt_mul_of_pos_left hbl hD
      _ = ε / 6 := by field_simp [hD.ne']
  have hb1 := h6 (C_F ^ 2) ‖q.2.2.2 - q₀.2.2.2‖ (norm_nonneg _) hD1 (hdX.trans_lt hd_le)
  have hb2 := h6 (2 * C_F ^ 2 * ‖q₀.2.2.2‖) ‖q.1 - q₀.1‖ (norm_nonneg _) hD2 (hdz.trans_lt hd_le)
  have hb3 := h6 C_F ‖q.2.2.1 - q₀.2.2.1‖ (norm_nonneg _) hD3 (hdp.trans_lt hd_le)
  have hb4 := h6 (C_F * ‖q₀.2.2.1‖) ‖q.1 - q₀.1‖ (norm_nonneg _) hD4 (hdz.trans_lt hd_le)
  have hb5 := h6 C_F |q.2.1 - q₀.2.1| (abs_nonneg _) hD3 (hdr.trans_lt hd_le)
  have hb6 : (|q₀.2.1| + 1) * ω_F ‖q.1 - q₀.1‖ < ε / 6 := by
    calc Kω * ω_F ‖q.1 - q₀.1‖ < Kω * (ε / (6 * Kω)) := mul_lt_mul_of_pos_left hω_small hKω
      _ = ε / 6 := by field_simp [hKω.ne']
  rw [Real.dist_eq]; linarith


end BellmanIsaacsAndStanding

end Papers.arxiv_2604_05578

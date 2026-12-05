module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Lowest-Order Raviart–Thomas ($RT_0$) Smoothness Regularization and Cholesky Factorization

Formalization of Section 3.2 (Regularization) and the regularization Cholesky factorization in
Section 3.3 of R.-U. Börner, S. Güttel, and Th. Günther, *Scalable Parallel 3-D TEM Inversion via
Rational Approximation of the Matrix Exponential* (`arXiv:2605.19951v1`,
`main.tex`, lines 477–508 and 547–553):

1. **3-D Geometric Tetrahedra and $RT_0$ Basis**: `Tetrahedron3D`, `tetEdgeMatrix`,
   `refTetrahedron3D` (`signedVol = 1 / 6`, `absVol = 1 / 6`), polynomial `rt0FacePoly` in
   `FiniteElement.localRTSpace 3 0` with `FiniteElement.polyDiv` equal to `MvPolynomial.C (s / vol)`
   (yielding topological flux `vol * (s / vol) = s`), and real-space `rt0FaceField` with analytical
   divergence `s / T.absVol`, constant outward flux on face `f`, and vanishing normal trace on
   all opposite faces `j ≠ f`.
2. **Smoothness Matrix and $H(\mathrm{div})$ Energy**: `rt0RegMatrix D M_div = D * M_div⁻¹ * Dᵀ`,
   `smoothnessReg L m m_ref = (1 / 2) * (m - m_ref)ᵀ L (m - m_ref)`, symmetry, positive
   semidefiniteness, mixed-FEM energy identity (and `Matrix.gramMass` $L^2$-norm identity),
   positive-definiteness criterion `(rt0RegMatrix D M_div).PosDef ↔ Function.Injective Dᵀ.mulVec`,
   and lumped diagonal mass matrix `lumpedMassMatrix`.
3. **Gradient, Hessian, and Cholesky Factorization**: exact Fréchet derivative, `HasGradientAt`
   formula `∇_m R(m) = L (m - m_ref)`, Hessian `L.toEuclideanCLM` on `EuclideanSpace ℝ (Fin P)`,
   and upper-triangular Cholesky factorization `L = Rᵀ * R` (`IsUnit R` when `L.PosDef`), plus
   canonical `Matrix.PosSemidef.choleskyLower` norm equivalence.
4. **2-Tetrahedron Mesh Witness**: non-degenerate mirror-image tetrahedra (`refTetrahedron3D` and
   `tetCell1`) with continuous shared-face normal trace, SPD boundary-constrained operator
   `twoTetDivIncidenceBdry` with exact rational Cholesky factor `twoTetCholeskyUpper`, and singular
   interior-only reduction `twoTetDivIncidenceInt`.

## Main declarations

- `TEMInversion.tetEdgeMatrix`, `TEMInversion.Tetrahedron3D`, `TEMInversion.refTetrahedron3D`,
  `TEMInversion.rt0FacePoly`, `TEMInversion.rt0FacePoly_mem_localRTSpace`,
  `TEMInversion.polyDiv_rt0FacePoly`, `TEMInversion.vol_mul_eval_polyDiv_rt0FacePoly`,
  `TEMInversion.rt0FaceField`, `TEMInversion.tetFaceNormal`,
  `TEMInversion.Tetrahedron3D.outwardAreaNormal`, `TEMInversion.div_rt0FaceField`,
  `TEMInversion.rt0FaceField_dot_faceNormal_eq_zero`,
  `TEMInversion.rt0FaceField_dot_outwardAreaNormal_of_ne`,
  `TEMInversion.rt0FaceField_dot_outwardAreaNormal_self`.
- `TEMInversion.rt0RegMatrix`, `TEMInversion.smoothnessReg`, `TEMInversion.isSymm_rt0RegMatrix`,
  `TEMInversion.posSemidef_rt0RegMatrix`, `TEMInversion.smoothnessReg_eq_mixed_energy`,
  `TEMInversion.smoothnessReg_gramMass_eq_norm_sq`, `TEMInversion.posDef_rt0RegMatrix_iff`,
  `TEMInversion.lumpedMassMatrix`, `TEMInversion.posDef_lumpedMassMatrix`,
  `TEMInversion.lumpedMassMatrix_inv`, `TEMInversion.rt0RegMatrix_lumpedMassMatrix_apply`.
- `TEMInversion.hasFDerivAt_smoothnessReg`, `TEMInversion.hasGradientAt_smoothnessReg`,
  `TEMInversion.gradient_smoothnessReg`, `TEMInversion.hasFDerivAt_gradient_smoothnessReg`,
  `TEMInversion.exists_upperTriangular_cholesky`,
  `TEMInversion.exists_upperTriangular_cholesky_rt0RegMatrix`,
  `TEMInversion.two_mul_smoothnessReg_eq_norm_choleskyLower_sq`.
- `TEMInversion.tetCell1`, `TEMInversion.twoTetSharedFace_normalTrace_eq`,
  `TEMInversion.twoTetDivIncidenceBdry`, `TEMInversion.twoTetDivIncidenceInt`,
  `TEMInversion.twoTetMassWeights`, `TEMInversion.twoTetMassMatrix`,
  `TEMInversion.posDef_twoTetRegMatrixBdry`, `TEMInversion.not_posDef_twoTetRegMatrixInt`,
  `TEMInversion.twoTetCholeskyUpper`, `TEMInversion.twoTetCholeskyUpper_transpose_mul_self`.

## Source correspondence

- `main.tex` (Sections 3.2–3.3, lines 477–508 and 547–553):
  - Lines 486, 499: `rt0FacePoly_mem_localRTSpace`, `polyDiv_rt0FacePoly`,
    `vol_mul_eval_polyDiv_rt0FacePoly`, `div_rt0FaceField`, `rt0FaceField_dot_faceNormal_eq_zero`.
  - Lines 488–496: `rt0RegMatrix`, `smoothnessReg`, `isSymm_rt0RegMatrix`,
    `posSemidef_rt0RegMatrix`, `smoothnessReg_eq_mixed_energy`, `smoothnessReg_gramMass_eq_norm_sq`,
    `posDef_rt0RegMatrix_iff`.
  - Lines 501–505: `hasFDerivAt_smoothnessReg`, `hasGradientAt_smoothnessReg`,
    `gradient_smoothnessReg`, `hasFDerivAt_gradient_smoothnessReg`.
  - Lines 507, 547–552: `lumpedMassMatrix`, `posDef_lumpedMassMatrix`, `lumpedMassMatrix_inv`,
    `rt0RegMatrix_lumpedMassMatrix_apply`, `exists_upperTriangular_cholesky_rt0RegMatrix`,
    `two_mul_smoothnessReg_eq_norm_choleskyLower_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace TEMInversion

open scoped Matrix RealInnerProductSpace

/-! ### 1. 3-D Geometric Tetrahedron and Lowest-Order Raviart–Thomas ($RT_0$) Basis -/

section TetrahedronGeometry

/-- Edge matrix `[v₁ - v₀ | v₂ - v₀ | v₃ - v₀]` of a 4-tuple of vertices in `ℝ³`. -/
def tetEdgeMatrix (v : Fin 4 → (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ v j.succ i - v 0 i
theorem tetEdgeMatrix_def (v : Fin 4 → (Fin 3 → ℝ)) :
    tetEdgeMatrix v = Matrix.of fun i j ↦ v j.succ i - v 0 i := rfl
@[simp, grind =] theorem tetEdgeMatrix_apply (v : Fin 4 → (Fin 3 → ℝ)) (i j : Fin 3) :
    tetEdgeMatrix v i j = v j.succ i - v 0 i := rfl

/-- A non-degenerate geometric 3-simplex (tetrahedron) in `ℝ³`, specified by four vertices
whose `3 × 3` edge matrix has nonzero determinant. -/
@[ext]
structure Tetrahedron3D where
  /-- The four vertices `v₀, v₁, v₂, v₃ ∈ ℝ³`. -/
  vertices : Fin 4 → (Fin 3 → ℝ)
  /-- Non-degeneracy: the edge matrix `[v₁ - v₀ | v₂ - v₀ | v₃ - v₀]` is nonsingular. -/
  edgeMatrix_det_ne_zero : (tetEdgeMatrix vertices).det ≠ 0

namespace Tetrahedron3D

/-- The `3 × 3` edge matrix `[v₁ - v₀ | v₂ - v₀ | v₃ - v₀]` of a `Tetrahedron3D`. -/
def edgeMatrix (T : Tetrahedron3D) : Matrix (Fin 3) (Fin 3) ℝ := tetEdgeMatrix T.vertices
theorem edgeMatrix_def (T : Tetrahedron3D) : T.edgeMatrix = tetEdgeMatrix T.vertices := rfl
/-- Signed volume `det(edgeMatrix) / 6` of a `Tetrahedron3D`. -/
noncomputable def signedVol (T : Tetrahedron3D) : ℝ := T.edgeMatrix.det / 6
theorem signedVol_def (T : Tetrahedron3D) : T.signedVol = T.edgeMatrix.det / 6 := rfl
/-- Positive geometric volume `|signedVol|` of a `Tetrahedron3D`. -/
noncomputable def absVol (T : Tetrahedron3D) : ℝ := |T.signedVol|
theorem absVol_def (T : Tetrahedron3D) : T.absVol = |T.signedVol| := rfl
/-- A `Tetrahedron3D` has nonzero signed volume. -/
theorem signedVol_ne_zero (T : Tetrahedron3D) : T.signedVol ≠ 0 := by
  rw [signedVol_def, edgeMatrix_def]
  exact div_ne_zero T.edgeMatrix_det_ne_zero (by norm_num)
/-- A `Tetrahedron3D` has strictly positive volume `absVol > 0`. -/
theorem absVol_pos (T : Tetrahedron3D) : 0 < T.absVol := abs_pos.mpr T.signedVol_ne_zero
/-- A `Tetrahedron3D` has nonzero volume `absVol ≠ 0`. -/
theorem absVol_ne_zero (T : Tetrahedron3D) : T.absVol ≠ 0 := T.absVol_pos.ne'

end Tetrahedron3D

private lemma tetEdgeMatrix_refVertices :
    tetEdgeMatrix ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tetEdgeMatrix_apply]

/-- The standard unit reference tetrahedron with vertices `0, e₀, e₁, e₂` in `ℝ³`. -/
def refTetrahedron3D : Tetrahedron3D where
  vertices := ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
  edgeMatrix_det_ne_zero := by rw [tetEdgeMatrix_refVertices, Matrix.det_one]; exact one_ne_zero
theorem refTetrahedron3D_vertices_def :
    refTetrahedron3D.vertices = ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := rfl
@[simp] theorem refTetrahedron3D_edgeMatrix : refTetrahedron3D.edgeMatrix = 1 :=
  tetEdgeMatrix_refVertices
@[simp] theorem refTetrahedron3D_signedVol : refTetrahedron3D.signedVol = 1 / 6 := by
  rw [Tetrahedron3D.signedVol_def, refTetrahedron3D_edgeMatrix, Matrix.det_one]
@[simp] theorem refTetrahedron3D_absVol : refTetrahedron3D.absVol = 1 / 6 := by
  rw [Tetrahedron3D.absVol_def, refTetrahedron3D_signedVol, abs_of_pos (by norm_num)]

end TetrahedronGeometry

section RT0Basis

/-- Canonical lowest-order Raviart–Thomas ($RT_0$) face basis polynomial vector
`ψ_f(x) = (s / (3 * vol)) (x - v_f)` in `Fin 3 → MvPolynomial (Fin 3) ℝ`. -/
noncomputable def rt0FacePoly (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s vol : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun k ↦ MvPolynomial.C (s / (3 * vol)) * (MvPolynomial.X k - MvPolynomial.C (v f k))
theorem rt0FacePoly_def (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s vol : ℝ) :
    rt0FacePoly v f s vol =
      fun k ↦ MvPolynomial.C (s / (3 * vol)) * (MvPolynomial.X k - MvPolynomial.C (v f k)) := rfl
@[simp, grind =]
theorem rt0FacePoly_apply (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s vol : ℝ) (k : Fin 3) :
    rt0FacePoly v f s vol k =
      MvPolynomial.C (s / (3 * vol)) * (MvPolynomial.X k - MvPolynomial.C (v f k)) := rfl

private lemma rt0FacePoly_eq_const_add_polyMulX (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4)
    (s vol : ℝ) :
    rt0FacePoly v f s vol =
      (fun k ↦ MvPolynomial.C (-(s / (3 * vol) * v f k))) +
        FiniteElement.polyMulX (MvPolynomial.C (s / (3 * vol))) := by
  funext k
  rw [rt0FacePoly_apply, Pi.add_apply, FiniteElement.polyMulX_apply]
  calc MvPolynomial.C (s / (3 * vol)) * (MvPolynomial.X k - MvPolynomial.C (v f k))
    _ = MvPolynomial.C (s / (3 * vol)) * MvPolynomial.X k -
        MvPolynomial.C (s / (3 * vol)) * MvPolynomial.C (v f k) := mul_sub _ _ _
    _ = MvPolynomial.C (s / (3 * vol)) * MvPolynomial.X k -
        MvPolynomial.C (s / (3 * vol) * v f k) := by rw [← map_mul]
    _ = MvPolynomial.C (-(s / (3 * vol) * v f k)) +
        MvPolynomial.C (s / (3 * vol)) * MvPolynomial.X k := by rw [map_neg, sub_eq_neg_add]

/-- Every $RT_0$ face basis polynomial `rt0FacePoly v f s vol` belongs to
`FiniteElement.localRTSpace 3 0`. -/
theorem rt0FacePoly_mem_localRTSpace (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s vol : ℝ) :
    rt0FacePoly v f s vol ∈ FiniteElement.localRTSpace 3 0 := by
  rw [rt0FacePoly_eq_const_add_polyMulX, FiniteElement.mem_localRTSpace_iff]
  refine ⟨fun k ↦ MvPolynomial.C (-(s / (3 * vol) * v f k)), ?_,
    MvPolynomial.C (s / (3 * vol)), MvPolynomial.isHomogeneous_C _ _, rfl⟩
  rw [FiniteElement.mem_localBDMSpace_iff]
  intro k
  rw [MvPolynomial.totalDegree_C]

/-- Exact polynomial divergence of `rt0FacePoly v f s vol`: for `vol ≠ 0`,
`FiniteElement.polyDiv (rt0FacePoly v f s vol) = MvPolynomial.C (s / vol)`. -/
theorem polyDiv_rt0FacePoly (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s : ℝ)
    {vol : ℝ} (hvol : vol ≠ 0) :
    FiniteElement.polyDiv (rt0FacePoly v f s vol) = MvPolynomial.C (s / vol) := by
  rw [rt0FacePoly_eq_const_add_polyMulX, map_add]
  have hconst :
      FiniteElement.polyDiv (fun k : Fin 3 ↦ MvPolynomial.C (-(s / (3 * vol) * v f k))) = 0 := by
    rw [FiniteElement.polyDiv_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ MvPolynomial.pderiv_C
  have heuler := FiniteElement.polyDiv_polyMulX_of_isHomogeneous
    (d := 3) (k := 0) (MvPolynomial.isHomogeneous_C (Fin 3) (s / (3 * vol)))
  rw [hconst, zero_add, heuler, Algebra.smul_def]
  have h3 : (algebraMap ℝ (MvPolynomial (Fin 3) ℝ)) ↑(0 + 3 : ℕ) = MvPolynomial.C 3 := by
    simp [← MvPolynomial.algebraMap_eq]
  rw [h3, ← MvPolynomial.C_mul]
  congr 1
  field_simp [hvol]

/-- Exact topological incidence invariant: multiplying `MvPolynomial.eval x (polyDiv ...)` by
the cell volume `vol ≠ 0` recovers the orientation sign `s` independently of geometry. -/
theorem vol_mul_eval_polyDiv_rt0FacePoly (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) (s : ℝ)
    {vol : ℝ} (hvol : vol ≠ 0) (x : Fin 3 → ℝ) :
    vol * MvPolynomial.eval x (FiniteElement.polyDiv (rt0FacePoly v f s vol)) = s := by
  rw [polyDiv_rt0FacePoly v f s hvol, MvPolynomial.eval_C]
  field_simp [hvol]

/-- Real-space $RT_0$ face basis vector field
`ψ_f(x) = (s / (3 * T.absVol)) • (x - T.vertices f)` on a tetrahedron `T`. -/
noncomputable def rt0FaceField (T : Tetrahedron3D) (f : Fin 4) (s : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  (s / (3 * T.absVol)) • (x - T.vertices f)
theorem rt0FaceField_def (T : Tetrahedron3D) (f : Fin 4) (s : ℝ) (x : Fin 3 → ℝ) :
    rt0FaceField T f s x = (s / (3 * T.absVol)) • (x - T.vertices f) := rfl
@[simp, grind =]
theorem rt0FaceField_apply (T : Tetrahedron3D) (f : Fin 4) (s : ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    rt0FaceField T f s x k = (s / (3 * T.absVol)) * (x k - T.vertices f k) := rfl

/-- Evaluating `rt0FacePoly T.vertices f s T.absVol` at `x` reproduces `rt0FaceField T f s x`. -/
theorem eval_rt0FacePoly_eq_rt0FaceField (T : Tetrahedron3D) (f : Fin 4) (s : ℝ) (x : Fin 3 → ℝ) :
    (fun k ↦ MvPolynomial.eval x (rt0FacePoly T.vertices f s T.absVol k)) =
      rt0FaceField T f s x := by
  ext k; simp [rt0FacePoly_apply, rt0FaceField_apply]

/-- Exact analytical divergence of `rt0FaceField T f s`: the sum of coordinate partial derivatives
via `fderiv ℝ` equals `s / T.absVol` everywhere. -/
theorem div_rt0FaceField (T : Tetrahedron3D) (f : Fin 4) (s : ℝ) (x : Fin 3 → ℝ) :
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ rt0FaceField T f s y k) x (Pi.single k 1) = s / T.absVol := by
  have hderiv : ∀ k : Fin 3,
      fderiv ℝ (fun y ↦ rt0FaceField T f s y k) x (Pi.single k 1) = s / (3 * T.absVol) := by
    intro k
    let c : ℝ := s / (3 * T.absVol)
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
    have hfun : (fun y : Fin 3 → ℝ ↦ rt0FaceField T f s y k) =
        fun y ↦ L y - c * T.vertices f k := by
      ext y
      simp only [rt0FaceField_apply, L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, c]
      ring
    have hf : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rt0FaceField T f s y k) L x := by
      rw [hfun]; exact L.hasFDerivAt.sub_const _
    rw [hf.fderiv]; simp [L, c]
  simp_rw [hderiv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvol : T.absVol ≠ 0 := T.absVol_ne_zero
  field_simp [hvol]
  ring

/-- Unnormalized face area normal vector
`(v_{j.succAbove 1} - v_{j.succAbove 0}) × (v_{j.succAbove 2} - v_{j.succAbove 0})`
of the face opposite vertex `j`. -/
def tetFaceNormal (v : Fin 4 → (Fin 3 → ℝ)) (j : Fin 4) : Fin 3 → ℝ :=
  (v (j.succAbove 1) - v (j.succAbove 0)) ⨯₃ (v (j.succAbove 2) - v (j.succAbove 0))
theorem tetFaceNormal_def (v : Fin 4 → (Fin 3 → ℝ)) (j : Fin 4) :
    tetFaceNormal v j =
      (v (j.succAbove 1) - v (j.succAbove 0)) ⨯₃ (v (j.succAbove 2) - v (j.succAbove 0)) := rfl

/-- Outward area normal vector of face `j` on `T : Tetrahedron3D` (Euclidean norm equals twice
the face area, oriented strictly outward from `T`). -/
noncomputable def Tetrahedron3D.outwardAreaNormal (T : Tetrahedron3D) (j : Fin 4) : Fin 3 → ℝ :=
  (if 0 < T.signedVol then (-1 : ℝ) ^ (j : ℕ) else -((-1 : ℝ) ^ (j : ℕ))) •
    tetFaceNormal T.vertices j
theorem Tetrahedron3D.outwardAreaNormal_def (T : Tetrahedron3D) (j : Fin 4) :
    T.outwardAreaNormal j =
      (if 0 < T.signedVol then (-1 : ℝ) ^ (j : ℕ) else -((-1 : ℝ) ^ (j : ℕ))) •
        tetFaceNormal T.vertices j := rfl

private lemma mem_three_vertices_of_ne {j f k l m : Fin 4} (hjf : j ≠ f)
    (hk : k ≠ j) (hl : l ≠ j) (hm : m ≠ j) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    f = k ∨ f = l ∨ f = m := by
  fin_cases j <;> fin_cases f <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> simp_all

/-- Vanishing normal trace on opposite faces (vertex membership version): for any point `x` on
the affine plane of `(k, l, m)` containing `T.vertices f`, the normal trace of `rt0FaceField`
against `(v_l - v_k) × (v_m - v_k)` vanishes identically. -/
theorem rt0FaceField_dot_cross_eq_zero_of_mem (T : Tetrahedron3D) {f k l m : Fin 4}
    (hmem : f = k ∨ f = l ∨ f = m) (s a b : ℝ) :
    let x := (1 - a - b) • T.vertices k + a • T.vertices l + b • T.vertices m
    rt0FaceField T f s x ⬝ᵥ
      ((T.vertices l - T.vertices k) ⨯₃ (T.vertices m - T.vertices k)) = 0 := by
  intro x
  set e₁ := T.vertices l - T.vertices k
  set e₂ := T.vertices m - T.vertices k
  have hx : x - T.vertices f =
      if f = k then a • e₁ + b • e₂
      else if f = l then (a - 1) • e₁ + b • e₂
      else a • e₁ + (b - 1) • e₂ := by
    rcases hmem with rfl | rfl | rfl
    · simp only [↓reduceIte, x, e₁, e₂]; ext i; simp; ring
    · simp only [x, e₁, e₂]
      split_ifs with hlk <;> [rw [hlk]; skip] <;> ext i <;> simp <;> ring
    · simp only [x, e₁, e₂]
      split_ifs with hmk hml <;> [rw [hmk]; rw [hml]; skip] <;> ext i <;> simp <;> ring
  rw [rt0FaceField_def, smul_dotProduct, hx]
  have hdot1 : e₁ ⬝ᵥ (e₁ ⨯₃ e₂) = 0 := dot_self_cross e₁ e₂
  have hdot2 : e₂ ⬝ᵥ (e₁ ⨯₃ e₂) = 0 := dot_cross_self e₁ e₂
  split_ifs <;> simp only [add_dotProduct, smul_dotProduct, hdot1, hdot2, smul_zero, add_zero]

/-- Vanishing normal trace of `rt0FaceField T f s` on all three opposite faces `j ≠ f` of `T`,
for any distinct vertices `k, l, m ≠ j` spanning face `j`. -/
theorem rt0FaceField_dot_faceNormal_eq_zero (T : Tetrahedron3D) {f j k l m : Fin 4}
    (hjf : j ≠ f) (hk : k ≠ j) (hl : l ≠ j) (hm : m ≠ j)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (s a b : ℝ) :
    let x := (1 - a - b) • T.vertices k + a • T.vertices l + b • T.vertices m
    rt0FaceField T f s x ⬝ᵥ ((T.vertices l - T.vertices k) ⨯₃ (T.vertices m - T.vertices k)) = 0 :=
  rt0FaceField_dot_cross_eq_zero_of_mem T
    (mem_three_vertices_of_ne hjf hk hl hm hkl hkm hlm) s a b

/-- Vanishing outward normal trace of `rt0FaceField T f s` on every opposite face `j ≠ f` in
canonical `Fin.succAbove` barycentric parameterization. -/
theorem rt0FaceField_dot_outwardAreaNormal_of_ne (T : Tetrahedron3D) {f j : Fin 4}
    (hjf : j ≠ f) (s a b : ℝ) :
    let x := (1 - a - b) • T.vertices (j.succAbove 0) +
      a • T.vertices (j.succAbove 1) + b • T.vertices (j.succAbove 2)
    rt0FaceField T f s x ⬝ᵥ T.outwardAreaNormal j = 0 := by
  intro x
  have hmem : f = j.succAbove 0 ∨ f = j.succAbove 1 ∨ f = j.succAbove 2 :=
    mem_three_vertices_of_ne hjf (Fin.succAbove_ne j 0) (Fin.succAbove_ne j 1)
      (Fin.succAbove_ne j 2) (Fin.succAbove_right_injective.ne (by decide))
      (Fin.succAbove_right_injective.ne (by decide))
      (Fin.succAbove_right_injective.ne (by decide))
  have hcross := rt0FaceField_dot_cross_eq_zero_of_mem T hmem s a b
  rw [Tetrahedron3D.outwardAreaNormal_def, dotProduct_smul, tetFaceNormal_def, hcross, smul_zero]

private lemma vertex_sub_dot_tetFaceNormal (v : Fin 4 → (Fin 3 → ℝ)) (f : Fin 4) :
    (v (f.succAbove 0) - v f) ⬝ᵥ tetFaceNormal v f =
      (-1 : ℝ) ^ (f : ℕ) * (tetEdgeMatrix v).det := by
  rw [tetFaceNormal_def, Matrix.vec3_dotProduct, cross_apply, Matrix.det_fin_three]
  simp only [tetEdgeMatrix_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  fin_cases f <;>
    · dsimp only
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      norm_num
      ring

/-- Constant outward flux on face `f`: at every point `x` on face `f`,
`rt0FaceField T f s x ⬝ᵥ T.outwardAreaNormal f = 2 * s`. -/
theorem rt0FaceField_dot_outwardAreaNormal_self (T : Tetrahedron3D) (f : Fin 4) (s a b : ℝ) :
    let x := (1 - a - b) • T.vertices (f.succAbove 0) +
      a • T.vertices (f.succAbove 1) + b • T.vertices (f.succAbove 2)
    rt0FaceField T f s x ⬝ᵥ T.outwardAreaNormal f = 2 * s := by
  intro x
  set v := T.vertices
  set e₁ := v (f.succAbove 1) - v (f.succAbove 0)
  set e₂ := v (f.succAbove 2) - v (f.succAbove 0)
  have hx : x - v f = (v (f.succAbove 0) - v f) + (a • e₁ + b • e₂) := by
    ext i; simp only [x, e₁, e₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcross : (a • e₁ + b • e₂) ⬝ᵥ tetFaceNormal v f = 0 := by
    rw [tetFaceNormal_def, add_dotProduct, smul_dotProduct, smul_dotProduct]
    dsimp only [e₁, e₂]
    rw [dot_self_cross, dot_cross_self, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
  have hdet_eq : (tetEdgeMatrix v).det = 6 * T.signedVol := by
    rw [Tetrahedron3D.signedVol_def, Tetrahedron3D.edgeMatrix_def]; ring
  have hpow : ((-1 : ℝ) ^ (f : ℕ)) * ((-1 : ℝ) ^ (f : ℕ)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsign : (if 0 < T.signedVol then (-1 : ℝ) ^ (f : ℕ) else -((-1 : ℝ) ^ (f : ℕ))) *
      ((-1 : ℝ) ^ (f : ℕ) * (6 * T.signedVol)) = 6 * T.absVol := by
    rw [Tetrahedron3D.absVol_def]
    split_ifs with hpos
    · rw [abs_of_pos hpos]; linear_combination (6 * T.signedVol) * hpow
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) T.signedVol_ne_zero)]
      linear_combination -(6 * T.signedVol) * hpow
  rw [rt0FaceField_def, smul_dotProduct, Tetrahedron3D.outwardAreaNormal_def, dotProduct_smul,
    hx, add_dotProduct, hcross, add_zero, vertex_sub_dot_tetFaceNormal, hdet_eq,
    smul_eq_mul, smul_eq_mul, hsign]
  have hvol : T.absVol ≠ 0 := T.absVol_ne_zero
  field_simp [hvol]
  ring

end RT0Basis

/-! ### 2. Discrete Divergence, $H(\mathrm{div})$ Mass Matrix, and Smoothness Matrix $\mathbf{L}$ -/

section SmoothnessMatrix

/-- The $RT_0$ smoothness regularization matrix `L = D * M_div⁻¹ * Dᵀ`. -/
noncomputable def rt0RegMatrix {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    (M_div : Matrix (Fin F) (Fin F) ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  D * M_div⁻¹ * Dᵀ
theorem rt0RegMatrix_def {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    (M_div : Matrix (Fin F) (Fin F) ℝ) : rt0RegMatrix D M_div = D * M_div⁻¹ * Dᵀ := rfl

/-- The discrete smoothness regularization functional
`R(m) = (1 / 2) * (m - m_ref)ᵀ L (m - m_ref)`. -/
noncomputable def smoothnessReg {P : ℕ} (L : Matrix (Fin P) (Fin P) ℝ) (m m_ref : Fin P → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref)))
theorem smoothnessReg_def {P : ℕ} (L : Matrix (Fin P) (Fin P) ℝ) (m m_ref : Fin P → ℝ) :
    smoothnessReg L m m_ref = (1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref))) := rfl

/-- Symmetry of `rt0RegMatrix D M_div` whenever `M_div.IsSymm`. -/
theorem isSymm_rt0RegMatrix_of_isSymm {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.IsSymm) :
    (rt0RegMatrix D M_div).IsSymm := by
  rw [Matrix.IsSymm, rt0RegMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq, Matrix.mul_assoc]

/-- Symmetry of `rt0RegMatrix D M_div` whenever `M_div.PosDef`. -/
theorem isSymm_rt0RegMatrix {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef) :
    (rt0RegMatrix D M_div).IsSymm :=
  isSymm_rt0RegMatrix_of_isSymm D (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)

/-- Positive semidefiniteness of `rt0RegMatrix D M_div` whenever `M_div.PosDef`. -/
theorem posSemidef_rt0RegMatrix {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef) :
    (rt0RegMatrix D M_div).PosSemidef := by
  simpa only [rt0RegMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.inv.posSemidef.mul_mul_conjTranspose_same D

/-- **Mixed-FEM Energy Identity**: if `M_div.PosDef` and `p` solves
`M_div *ᵥ p = -(Dᵀ *ᵥ (m - m_ref))`, then
`smoothnessReg (rt0RegMatrix D M_div) m m_ref = (1 / 2) * (p ⬝ᵥ (M_div *ᵥ p))`. -/
theorem smoothnessReg_eq_mixed_energy {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef)
    {m m_ref : Fin P → ℝ} {p : Fin F → ℝ} (hp : M_div *ᵥ p = -(Dᵀ *ᵥ (m - m_ref))) :
    smoothnessReg (rt0RegMatrix D M_div) m m_ref = (1 / 2 : ℝ) * (p ⬝ᵥ (M_div *ᵥ p)) := by
  have hdet : IsUnit M_div.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMinv : M_div⁻¹ *ᵥ (Dᵀ *ᵥ (m - m_ref)) = -p := by
    calc M_div⁻¹ *ᵥ (Dᵀ *ᵥ (m - m_ref))
      _ = M_div⁻¹ *ᵥ (-(M_div *ᵥ p)) := by rw [hp, neg_neg]
      _ = -(M_div⁻¹ *ᵥ (M_div *ᵥ p)) := Matrix.mulVec_neg _ _
      _ = -((M_div⁻¹ * M_div) *ᵥ p) := by rw [Matrix.mulVec_mulVec]
      _ = -p := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  calc smoothnessReg (rt0RegMatrix D M_div) m m_ref
    _ = (1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (D *ᵥ (M_div⁻¹ *ᵥ (Dᵀ *ᵥ (m - m_ref))))) := by
        rw [smoothnessReg_def, rt0RegMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
    _ = (1 / 2 : ℝ) * (((m - m_ref) ᵥ* D) ⬝ᵥ (-p)) := by
        rw [Matrix.dotProduct_mulVec, hMinv]
    _ = (1 / 2 : ℝ) * ((Dᵀ *ᵥ (m - m_ref)) ⬝ᵥ (-p)) := by rw [← Matrix.mulVec_transpose]
    _ = (1 / 2 : ℝ) * ((-(Dᵀ *ᵥ (m - m_ref))) ⬝ᵥ p) := by rw [dotProduct_neg, neg_dotProduct]
    _ = (1 / 2 : ℝ) * (p ⬝ᵥ (M_div *ᵥ p)) := by rw [← hp, dotProduct_comm]

/-- Mixed-FEM energy identity specialized to an $H(\mathrm{div})$ Gram mass matrix
`Matrix.gramMass ι ψ`: `smoothnessReg (rt0RegMatrix D (gramMass ι ψ)) m m_ref =
(1 / 2) * ‖ι (∑ f, p f • ψ f)‖ ^ 2`. -/
theorem smoothnessReg_gramMass_eq_norm_sq {P F : ℕ} {V H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Matrix (Fin P) (Fin F) ℝ) (ι : V →ₗ[ℝ] H) (ψ : Fin F → V)
    (hM : (Matrix.gramMass ι ψ).PosDef) {m m_ref : Fin P → ℝ} {p : Fin F → ℝ}
    (hp : Matrix.gramMass ι ψ *ᵥ p = -(Dᵀ *ᵥ (m - m_ref))) :
    smoothnessReg (rt0RegMatrix D (Matrix.gramMass ι ψ)) m m_ref =
      (1 / 2 : ℝ) * ‖ι (∑ f : Fin F, p f • ψ f)‖ ^ 2 := by
  rw [smoothnessReg_eq_mixed_energy D hM hp, Matrix.dotProduct_mulVec_gramMass_self]

/-- **Positive Definiteness Criterion**: for `M_div.PosDef`,
`(rt0RegMatrix D M_div).PosDef ↔ Function.Injective Dᵀ.mulVec`. -/
theorem posDef_rt0RegMatrix_iff {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef) :
    (rt0RegMatrix D M_div).PosDef ↔ Function.Injective Dᵀ.mulVec := by
  constructor
  · intro hL x y hxy
    have hsub : Dᵀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    have hpos := hL.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, rt0RegMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      at hpos
    exact lt_irrefl 0 hpos
  · intro hinj
    simpa only [rt0RegMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] using hM.inv.conjTranspose_mul_mul_same (B := Dᵀ) hinj

/-- Gram-mass positive definiteness criterion for `rt0RegMatrix D (Matrix.gramMass ι ψ)`. -/
theorem posDef_rt0RegMatrix_gramMass_iff {P F : ℕ} {V H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Matrix (Fin P) (Fin F) ℝ) (ι : V →ₗ[ℝ] H) (ψ : Fin F → V)
    (hli : LinearIndependent ℝ ψ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range ψ)))) :
    (rt0RegMatrix D (Matrix.gramMass ι ψ)).PosDef ↔ Function.Injective Dᵀ.mulVec :=
  posDef_rt0RegMatrix_iff D (Matrix.posDef_gramMass hli hinj)

/-- Lumped diagonal $H(\mathrm{div})$ mass matrix `Matrix.diagonal w` with face weights `w`. -/
def lumpedMassMatrix {F : ℕ} (w : Fin F → ℝ) : Matrix (Fin F) (Fin F) ℝ := Matrix.diagonal w
theorem lumpedMassMatrix_def {F : ℕ} (w : Fin F → ℝ) :
    lumpedMassMatrix w = Matrix.diagonal w := rfl
@[simp, grind =]
theorem lumpedMassMatrix_apply {F : ℕ} (w : Fin F → ℝ) (i j : Fin F) :
    lumpedMassMatrix w i j = if i = j then w i else 0 := by
  simp [lumpedMassMatrix_def, Matrix.diagonal_apply]

/-- For `0 ≤ w f`, `lumpedMassMatrix w` equals `Matrix.gramMass` of the weighted orthonormal
basis `f ↦ EuclideanSpace.single f (Real.sqrt (w f))`. -/
theorem lumpedMassMatrix_eq_gramMass {F : ℕ} {w : Fin F → ℝ} (hw : ∀ f, 0 ≤ w f) :
    lumpedMassMatrix w =
      Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin F) →ₗ[ℝ] EuclideanSpace ℝ (Fin F))
        (fun f ↦ EuclideanSpace.single f (Real.sqrt (w f))) := by
  ext i j
  simp only [lumpedMassMatrix_apply, Matrix.gramMass_apply, LinearMap.id_apply,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp [PiLp.single_eq_same, Real.mul_self_sqrt (hw i)]
  · simp [hij]

/-- The lumped mass matrix `lumpedMassMatrix w` is positive definite whenever `∀ f, 0 < w f`. -/
theorem posDef_lumpedMassMatrix {F : ℕ} {w : Fin F → ℝ} (hw : ∀ f, 0 < w f) :
    (lumpedMassMatrix w).PosDef :=
  Matrix.PosDef.diagonal hw

/-- Exact inverse `(lumpedMassMatrix w)⁻¹ = Matrix.diagonal (fun f ↦ (w f)⁻¹)` for nonzero
weights. -/
theorem lumpedMassMatrix_inv {F : ℕ} {w : Fin F → ℝ} (hw : ∀ f, w f ≠ 0) :
    (lumpedMassMatrix w)⁻¹ = Matrix.diagonal (fun f ↦ (w f)⁻¹) := by
  rw [lumpedMassMatrix_def]
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hw i)]
    · simp [hij]

/-- Entrywise lumped-mass smoothness matrix:
`rt0RegMatrix D (lumpedMassMatrix w) i j = ∑ f, D i f * (w f)⁻¹ * D j f`. -/
theorem rt0RegMatrix_lumpedMassMatrix_apply {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {w : Fin F → ℝ} (hw : ∀ f, w f ≠ 0) (i j : Fin P) :
    rt0RegMatrix D (lumpedMassMatrix w) i j = ∑ f : Fin F, D i f * (w f)⁻¹ * D j f := by
  rw [rt0RegMatrix_def, lumpedMassMatrix_inv hw, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

end SmoothnessMatrix

/-! ### 3. Gradient, Hessian, and Cholesky Factorization -/

section GradientHessianAndCholesky

private lemma smoothnessReg_eq_half_inner {P : ℕ} (L : Matrix (Fin P) (Fin P) ℝ)
    (m m_ref : EuclideanSpace ℝ (Fin P)) :
    smoothnessReg L m.ofLp m_ref.ofLp =
      (1 / 2 : ℝ) * ⟪m - m_ref, Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref)⟫ := by
  rw [smoothnessReg_def, Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub]
  rw [dotProduct_comm]

/-- Exact Fréchet derivative of `smoothnessReg` on `EuclideanSpace ℝ (Fin P)`: when `L.IsSymm`,
`HasFDerivAt` equals `InnerProductSpace.toDual ℝ _ (L.toEuclideanCLM (m - m_ref))`. -/
theorem hasFDerivAt_smoothnessReg {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.IsSymm)
    (m m_ref : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref))) m := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x - m_ref, Matrix.toEuclideanCLM (𝕜 := ℝ) L (x - m_ref)⟫ :=
    funext fun x ↦ smoothnessReg_eq_half_inner L x m_ref
  rw [hfun]
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ x - m_ref)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) m :=
    (hasFDerivAt_id m).sub_const m_ref
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) L (x - m_ref))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L) m := by
    simpa only [map_sub] using (Matrix.toEuclideanCLM (𝕜 := ℝ) L).hasFDerivAt.sub_const
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L m_ref)
  have hinner := (h1.inner ℝ h2).const_smul (1 / 2 : ℝ)
  convert hinner using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_apply, smul_eq_mul]
  have hsym : ⟪m - m_ref, Matrix.toEuclideanCLM (𝕜 := ℝ) L h⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref), h⟫ := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      Matrix.inner_toEuclideanLin_comm_of_isSymm hL, real_inner_comm]
  rw [hsym, real_inner_comm h (Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref))]
  ring

/-- Exact gradient of the smoothness regularization functional (`lines 501–505`): when `L.IsSymm`,
`∇_m R(m) = L (m - m_ref)` on `EuclideanSpace ℝ (Fin P)`. -/
theorem hasGradientAt_smoothnessReg {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.IsSymm)
    (m m_ref : EuclideanSpace ℝ (Fin P)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref)) m := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hasFDerivAt_smoothnessReg hL m m_ref).hasGradientAt

/-- Closed-form value of `gradient` for the smoothness regularization functional. -/
theorem gradient_smoothnessReg {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.IsSymm)
    (m m_ref : EuclideanSpace ℝ (Fin P)) :
    gradient (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp) m =
      Matrix.toEuclideanCLM (𝕜 := ℝ) L (m - m_ref) :=
  (hasGradientAt_smoothnessReg hL m m_ref).gradient

/-- Exact Hessian of the smoothness regularization functional (`line 504`):
the Fréchet derivative of `m ↦ ∇_m R(m)` equals `L.toEuclideanCLM`. -/
theorem hasFDerivAt_gradient_smoothnessReg {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ}
    (hL : L.IsSymm) (m m_ref : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt
      (gradient (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L) m := by
  have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin P) ↦ smoothnessReg L x.ofLp m_ref.ofLp) =
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L x -
        Matrix.toEuclideanCLM (𝕜 := ℝ) L m_ref := by
    ext1 x; rw [gradient_smoothnessReg hL x m_ref, map_sub]
  rw [hgrad]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) L).hasFDerivAt.sub_const _

private lemma dotProduct_mulVec_eq_sq_norm_of_transpose_mul_self {P : ℕ}
    {L R : Matrix (Fin P) (Fin P) ℝ} (hLR : L = Rᵀ * R) (x : Fin P → ℝ) :
    ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2 = x ⬝ᵥ (L *ᵥ x) := by
  calc ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2
    _ = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    _ = ((R *ᵥ x) ᵥ* R) ⬝ᵥ x := Matrix.dotProduct_mulVec (R *ᵥ x) R x
    _ = (Rᵀ *ᵥ (R *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
    _ = x ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ x)) := dotProduct_comm _ _
    _ = x ⬝ᵥ (L *ᵥ x) := by rw [Matrix.mulVec_mulVec, ← hLR]

private lemma isUnit_of_posDef_of_eq_transpose_mul_self {P : ℕ}
    {L R : Matrix (Fin P) (Fin P) ℝ} (hL : L.PosDef) (hLR : L = Rᵀ * R) : IsUnit R := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : R *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  have hpos := hL.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial, hLR, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Upper-Triangular Cholesky Factorization & Norm Equivalence**: every `L.PosSemidef` factors
as `L = Rᵀ * R` for upper-triangular `R` with `∀ i, 0 ≤ R i i` (`IsUnit R` when `L.PosDef`),
`‖R *ᵥ x‖₂² = x ⬝ᵥ (L *ᵥ x)`, and `2 * smoothnessReg L m m_ref = ∑ i, (R *ᵥ (m - m_ref)) i ^ 2`. -/
theorem exists_upperTriangular_cholesky {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ}
    (hL : L.PosSemidef) :
    ∃ R : Matrix (Fin P) (Fin P) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ (L.PosDef → IsUnit R) ∧ L = Rᵀ * R ∧
      (∀ x : Fin P → ℝ, ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2 = x ⬝ᵥ (L *ᵥ x)) ∧
      (∀ m m_ref : Fin P → ℝ,
        2 * smoothnessReg L m m_ref = ∑ i : Fin P, (R *ᵥ (m - m_ref)) i ^ 2) := by
  obtain ⟨R, hupper, hdiag, hLR⟩ := hL.exists_isUpperTriangular_transpose_mul_self
  refine ⟨R, hupper, hdiag, fun hpd ↦ isUnit_of_posDef_of_eq_transpose_mul_self hpd hLR,
    hLR, fun x ↦ dotProduct_mulVec_eq_sq_norm_of_transpose_mul_self hLR x, fun m m_ref ↦ ?_⟩
  rw [smoothnessReg_def, ← dotProduct_mulVec_eq_sq_norm_of_transpose_mul_self hLR (m - m_ref),
    EuclideanSpace.real_norm_sq_eq]
  ring

/-- **Cholesky Factorization & Norm Equivalence for `rt0RegMatrix D M_div`** (`lines 547–552`):
whenever `M_div.PosDef`, `rt0RegMatrix D M_div` admits an upper-triangular Cholesky factor `R`
satisfying `L = Rᵀ * R` (`IsUnit R` when `Function.Injective Dᵀ.mulVec`),
`‖R *ᵥ x‖₂² = x ⬝ᵥ (L *ᵥ x)`, and `2 * smoothnessReg L m m_ref = ∑ i, (R *ᵥ (m - m_ref)) i ^ 2`. -/
theorem exists_upperTriangular_cholesky_rt0RegMatrix {P F : ℕ}
    (D : Matrix (Fin P) (Fin F) ℝ) {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef) :
    ∃ R : Matrix (Fin P) (Fin P) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ (Function.Injective Dᵀ.mulVec → IsUnit R) ∧
      rt0RegMatrix D M_div = Rᵀ * R ∧
      (∀ x : Fin P → ℝ, ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2 = x ⬝ᵥ (rt0RegMatrix D M_div *ᵥ x)) ∧
      (∀ m m_ref : Fin P → ℝ,
        2 * smoothnessReg (rt0RegMatrix D M_div) m m_ref =
          ∑ i : Fin P, (R *ᵥ (m - m_ref)) i ^ 2) := by
  obtain ⟨R, hupper, hdiag, hunit, hLR, hnorm, hreg⟩ :=
    exists_upperTriangular_cholesky (posSemidef_rt0RegMatrix D hM)
  exact ⟨R, hupper, hdiag, fun hinj ↦ hunit ((posDef_rt0RegMatrix_iff D hM).mpr hinj),
    hLR, hnorm, hreg⟩

/-- Canonical Cholesky norm equivalence using `Matrix.PosSemidef.choleskyLower`:
`2 * smoothnessReg L m.ofLp m_ref.ofLp = ‖hL.choleskyLower.toEuclideanLin (m - m_ref)‖ ^ 2`. -/
theorem two_mul_smoothnessReg_eq_norm_choleskyLower_sq {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ}
    (hL : L.PosSemidef) (m m_ref : EuclideanSpace ℝ (Fin P)) :
    2 * smoothnessReg L m.ofLp m_ref.ofLp =
      ‖hL.choleskyLower.toEuclideanLin (m - m_ref)‖ ^ 2 := by
  have hsq : ((‖hL.choleskyLower.toEuclideanLin (m - m_ref)‖ : ℝ) : ℝ) ^ 2 =
      ⟪m - m_ref, L.toEuclideanLin (m - m_ref)⟫ :=
    hL.norm_choleskyLower_toEuclideanLin_sq (m - m_ref)
  rw [smoothnessReg_eq_half_inner, Matrix.toEuclideanCLM_apply, ← hsq]
  ring

/-- When `M_div.PosDef` and `Function.Injective Dᵀ.mulVec`, the canonical Cholesky factor
`(posSemidef_rt0RegMatrix D hM).choleskyLower` is invertible (`IsUnit`). -/
theorem isUnit_choleskyLower_rt0RegMatrix {P F : ℕ} (D : Matrix (Fin P) (Fin F) ℝ)
    {M_div : Matrix (Fin F) (Fin F) ℝ} (hM : M_div.PosDef)
    (hinj : Function.Injective Dᵀ.mulVec) :
    IsUnit (posSemidef_rt0RegMatrix D hM).choleskyLower :=
  isUnit_of_posDef_of_eq_transpose_mul_self ((posDef_rt0RegMatrix_iff D hM).mpr hinj)
    (posSemidef_rt0RegMatrix D hM).eq_transpose_choleskyLower_mul_self

end GradientHessianAndCholesky

/-! ### 4. Concrete Non-Degenerate 2-Tetrahedron Mesh Witness -/

section TwoTetWitness

private lemma tetEdgeMatrix_tetCell1Vertices :
    tetEdgeMatrix ![0, Pi.single 0 1, Pi.single 1 1, -(Pi.single 2 1)] =
      Matrix.diagonal ![1, 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tetEdgeMatrix_apply]

/-- Second non-degenerate tetrahedron `tetCell1` (`v₃' = -e₂`) sharing face `3` (`z = 0`) with
`refTetrahedron3D`. -/
def tetCell1 : Tetrahedron3D where
  vertices := ![0, Pi.single 0 1, Pi.single 1 1, -(Pi.single 2 1)]
  edgeMatrix_det_ne_zero := by
    rw [tetEdgeMatrix_tetCell1Vertices, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num

@[simp] theorem tetCell1_signedVol : tetCell1.signedVol = -(1 / 6) := by
  rw [Tetrahedron3D.signedVol_def, Tetrahedron3D.edgeMatrix_def]
  change (tetEdgeMatrix ![0, Pi.single 0 1, Pi.single 1 1, -(Pi.single 2 1)]).det / 6 = -(1 / 6)
  rw [tetEdgeMatrix_tetCell1Vertices, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

@[simp] theorem tetCell1_absVol : tetCell1.absVol = 1 / 6 := by
  rw [Tetrahedron3D.absVol_def, tetCell1_signedVol, abs_of_neg (by norm_num)]
  norm_num

/-- Across the shared interior face `3` (`z = 0`) of `refTetrahedron3D` and `tetCell1`,
the two $RT_0$ face fields (`s = 1` on `refTetrahedron3D` and `s = -1` on `tetCell1`) have
matching continuous normal flux across the shared interface. -/
theorem twoTetSharedFace_normalTrace_eq (a b : ℝ) :
    let x := (1 - a - b) • refTetrahedron3D.vertices (Fin.succAbove 3 0) +
      a • refTetrahedron3D.vertices (Fin.succAbove 3 1) +
      b • refTetrahedron3D.vertices (Fin.succAbove 3 2)
    rt0FaceField refTetrahedron3D 3 1 x ⬝ᵥ refTetrahedron3D.outwardAreaNormal 3 =
      rt0FaceField tetCell1 3 (-1) x ⬝ᵥ (-tetCell1.outwardAreaNormal 3) := by
  intro x
  have hv0 : refTetrahedron3D.vertices (Fin.succAbove 3 0) =
      tetCell1.vertices (Fin.succAbove 3 0) := rfl
  have hv1 : refTetrahedron3D.vertices (Fin.succAbove 3 1) =
      tetCell1.vertices (Fin.succAbove 3 1) := rfl
  have hv2 : refTetrahedron3D.vertices (Fin.succAbove 3 2) =
      tetCell1.vertices (Fin.succAbove 3 2) := rfl
  have h0 := rt0FaceField_dot_outwardAreaNormal_self refTetrahedron3D 3 1 a b
  have h1 := rt0FaceField_dot_outwardAreaNormal_self tetCell1 3 (-1) a b
  have hx' : x = (1 - a - b) • tetCell1.vertices (Fin.succAbove 3 0) +
      a • tetCell1.vertices (Fin.succAbove 3 1) +
      b • tetCell1.vertices (Fin.succAbove 3 2) := by rw [← hv0, ← hv1, ← hv2]
  dsimp only at h0 h1
  rw [h0, hx', dotProduct_neg, h1]
  ring

/-- Discrete divergence incidence matrix `D_bdry : Matrix (Fin 2) (Fin 7) ℝ` with 1 shared
interior face (`0`, signs `+1, -1`) and 6 boundary faces (`1, 2, 3` on cell `0`; `4, 5, 6` on
cell `1`). -/
def twoTetDivIncidenceBdry : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of ![![1, 1, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 1, 1, 1]]
theorem twoTetDivIncidenceBdry_def :
    twoTetDivIncidenceBdry =
      Matrix.of ![![1, 1, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 1, 1, 1]] := rfl

/-- Interior-only divergence incidence matrix `D_int : Matrix (Fin 2) (Fin 1) ℝ` omitting all
boundary faces. -/
def twoTetDivIncidenceInt : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
theorem twoTetDivIncidenceInt_def :
    twoTetDivIncidenceInt = Matrix.of ![![1], ![-1]] := rfl

/-- Face mass weights `![1/7, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6]` for the 2-tetrahedron mesh. -/
noncomputable def twoTetMassWeights : Fin 7 → ℝ :=
  ![1 / 7, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]
theorem twoTetMassWeights_def :
    twoTetMassWeights = ![1 / 7, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6] := rfl

/-- Lumped $H(\mathrm{div})$ mass matrix `M_div` on the 7-face 2-tetrahedron mesh. -/
noncomputable def twoTetMassMatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  lumpedMassMatrix twoTetMassWeights
theorem twoTetMassMatrix_def : twoTetMassMatrix = lumpedMassMatrix twoTetMassWeights := rfl

/-- Lumped interior-face mass matrix on the 1-face interior-only reduction. -/
noncomputable def twoTetIntMassMatrix : Matrix (Fin 1) (Fin 1) ℝ :=
  lumpedMassMatrix (fun _ : Fin 1 ↦ (1 / 7 : ℝ))

/-- Every face weight in `twoTetMassWeights` is strictly positive. -/
theorem twoTetMassWeights_pos (f : Fin 7) : 0 < twoTetMassWeights f := by
  fin_cases f <;> simp [twoTetMassWeights_def]

/-- The 7-face lumped mass matrix `twoTetMassMatrix` is symmetric positive definite. -/
theorem posDef_twoTetMassMatrix : twoTetMassMatrix.PosDef :=
  posDef_lumpedMassMatrix twoTetMassWeights_pos

/-- The 1-face interior mass matrix `twoTetIntMassMatrix` is symmetric positive definite. -/
theorem posDef_twoTetIntMassMatrix : twoTetIntMassMatrix.PosDef :=
  posDef_lumpedMassMatrix fun _ ↦ by norm_num

/-- `twoTetMassMatrix` equals the Gram mass matrix `Matrix.gramMass` of weighted face modes. -/
theorem twoTetMassMatrix_eq_gramMass :
    twoTetMassMatrix =
      Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
        (fun f ↦ EuclideanSpace.single f (Real.sqrt (twoTetMassWeights f))) :=
  lumpedMassMatrix_eq_gramMass fun f ↦ (twoTetMassWeights_pos f).le

/-- Injectivity of `twoTetDivIncidenceBdryᵀ.mulVec` due to the boundary faces. -/
theorem injective_twoTetDivIncidenceBdry_transpose_mulVec :
    Function.Injective twoTetDivIncidenceBdryᵀ.mulVec := by
  intro x y hxy
  have h1 := congr_fun hxy 1
  have h4 := congr_fun hxy 4
  simp only [Matrix.mulVec, Matrix.transpose_apply, twoTetDivIncidenceBdry_def, Matrix.of_apply,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h1 h4
  ext i; fin_cases i <;> [simpa using h1; simpa using h4]

/-- With boundary faces included (`D_bdry`), `rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix`
is symmetric positive definite. -/
theorem posDef_twoTetRegMatrixBdry :
    (rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix).PosDef :=
  (posDef_rt0RegMatrix_iff twoTetDivIncidenceBdry posDef_twoTetMassMatrix).mpr
    injective_twoTetDivIncidenceBdry_transpose_mulVec

/-- Without boundary faces (`D_int`), constant vector `![1, 1] ≠ 0` lies in `ker D_intᵀ`. -/
theorem twoTetDivIncidenceInt_transpose_mulVec_ones :
    twoTetDivIncidenceIntᵀ *ᵥ ![1, 1] = 0 := by
  ext f; fin_cases f
  simp [Matrix.mulVec, dotProduct, twoTetDivIncidenceInt_def, Fin.sum_univ_two]

/-- Consequently, the interior-only smoothness matrix fails positive definiteness. -/
theorem not_posDef_twoTetRegMatrixInt :
    ¬ (rt0RegMatrix twoTetDivIncidenceInt twoTetIntMassMatrix).PosDef := by
  rw [posDef_rt0RegMatrix_iff twoTetDivIncidenceInt posDef_twoTetIntMassMatrix]
  intro hinj
  have h01 : (![(1 : ℝ), 1] : Fin 2 → ℝ) = 0 :=
    hinj (twoTetDivIncidenceInt_transpose_mulVec_ones.trans (Matrix.mulVec_zero _).symm)
  have h0 : (1 : ℝ) = 0 := congr_fun h01 0
  norm_num at h0

/-- Exact entry evaluation:
`rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix = Matrix.of ![![25, -7], ![-7, 25]]`. -/
theorem twoTetRegMatrixBdry_eq :
    rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix = Matrix.of ![![25, -7], ![-7, 25]] := by
  have hw : ∀ f : Fin 7, twoTetMassWeights f ≠ 0 := fun f ↦ (twoTetMassWeights_pos f).ne'
  ext i j
  rw [twoTetMassMatrix_def, rt0RegMatrix_lumpedMassMatrix_apply twoTetDivIncidenceBdry hw]
  fin_cases i <;> fin_cases j <;>
    simp [twoTetDivIncidenceBdry_def, twoTetMassWeights_def, Fin.sum_univ_seven] <;>
    norm_num

/-- Exact rational upper-triangular Cholesky factor `R = ![![5, -7/5], ![0, 24/5]]` of the
2-cell SPD smoothness matrix `![![25, -7], ![-7, 25]]`. -/
noncomputable def twoTetCholeskyUpper : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5, -7 / 5], ![0, 24 / 5]]
theorem twoTetCholeskyUpper_def :
    twoTetCholeskyUpper = Matrix.of ![![5, -7 / 5], ![0, 24 / 5]] := rfl

/-- `twoTetCholeskyUpper` is upper triangular. -/
theorem twoTetCholeskyUpper_isUpperTriangular : twoTetCholeskyUpper.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  fin_cases i <;> fin_cases j <;> simp_all [twoTetCholeskyUpper_def]

/-- Positive diagonal entries of `twoTetCholeskyUpper`. -/
theorem twoTetCholeskyUpper_diag_pos (i : Fin 2) : 0 < twoTetCholeskyUpper i i := by
  fin_cases i <;> norm_num [twoTetCholeskyUpper_def]

/-- Exact Cholesky factorization
`twoTetCholeskyUpperᵀ * twoTetCholeskyUpper = rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix`.
-/
theorem twoTetCholeskyUpper_transpose_mul_self :
    twoTetCholeskyUpperᵀ * twoTetCholeskyUpper =
      rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix := by
  rw [twoTetRegMatrixBdry_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, twoTetCholeskyUpper_def, Fin.sum_univ_two] <;>
    norm_num

/-- Invertibility (`IsUnit`) of `twoTetCholeskyUpper`. -/
theorem isUnit_twoTetCholeskyUpper : IsUnit twoTetCholeskyUpper :=
  isUnit_of_posDef_of_eq_transpose_mul_self posDef_twoTetRegMatrixBdry
    twoTetCholeskyUpper_transpose_mul_self.symm

/-- Exact norm equivalence on the 2-tetrahedron mesh witness:
`2 * R(m) = ∑ i, (twoTetCholeskyUpper *ᵥ (m - m_ref)) i ^ 2`. -/
theorem two_mul_smoothnessReg_twoTetBdry_eq (m m_ref : Fin 2 → ℝ) :
    2 * smoothnessReg (rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix) m m_ref =
      ∑ i : Fin 2, (twoTetCholeskyUpper *ᵥ (m - m_ref)) i ^ 2 := by
  rw [smoothnessReg_def,
    ← dotProduct_mulVec_eq_sq_norm_of_transpose_mul_self
      twoTetCholeskyUpper_transpose_mul_self.symm (m - m_ref),
    EuclideanSpace.real_norm_sq_eq]
  ring

end TwoTetWitness

end TEMInversion

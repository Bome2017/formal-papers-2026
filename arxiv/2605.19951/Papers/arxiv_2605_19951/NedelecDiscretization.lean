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

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.WhitneyForm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2605_19951.MaxwellPDE

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Curl-Conforming Nédélec Spatial Discretization and Matrix-Exponential ODE Solution

Formalization of Section 2.2 (*Spatial discretization*, `main.tex`
lines 162–191) and the piecewise log-conductivity parameterization `m = log σ` (`lines 260–264`) of
Ralph-Uwe Börner, Stefan Güttel, and Thomas Günther, *Scalable parallel 3-D TEM inversion via
rational approximation of the matrix exponential* (`arXiv:2605.19951v1`).

## Main declarations

- **Geometric tetrahedra and Whitney 1-forms**: `nedelecTetEdgeMatrix`, `tetDet`,
  `NedelecTetrahedron`, `NedelecTetrahedron.absVol`, `NedelecTetrahedron.baryGrad`,
  `NedelecTetrahedron.baryCoord`, `NedelecTetrahedron.sum_baryCoord`,
  `NedelecTetrahedron.sum_baryGrad`, `NedelecTetrahedron.baryCoord_vertex`,
  `NedelecTetrahedron.hasFDerivAt_baryCoord`, `NedelecTetrahedron.grad3D_baryCoord`,
  `NedelecTetrahedron.curl3D_whitneyEdgeField_eq_whitneyEdgeCurl`, and
  `NedelecTetrahedron.edgeCirculation_whitneyEdgeField`.
- **Quadrature, elemental assembly, and mesh**: `tetQuadPoint`, `nedelecTetCurlStiffness`,
  `nedelecTetUnitMass`, `posSemidef_nedelecTetCurlStiffness`, `posSemidef_nedelecTetUnitMass`,
  `posDef_nedelecTetUnitMass_local`, `NedelecMeshAssembly`, `NedelecMeshAssembly.globalStiffness`,
  `NedelecMeshAssembly.globalMass`, `NedelecMeshAssembly.isSymm_globalStiffness`,
  `NedelecMeshAssembly.posSemidef_globalStiffness`, `NedelecMeshAssembly.isSymm_globalMass`,
  `NedelecMeshAssembly.posDef_globalMass`, and `NedelecMeshAssembly.isUnit_globalMass`.
- **Semi-discrete ODE and energy decay**: `semiDiscreteSol`, `hasDerivAt_semiDiscreteSol`,
  `semiDiscreteSol_eq_ode`, `eq_semiDiscreteSol_of_ode`, `hasDerivAt_half_energy`,
  `energy_dissipation_le`, and `energy_dissipation_semiDiscreteSol`.
- **2-tetrahedron witness**: `refNedelecTet`, `adjNedelecTet`, `twoTetAssembly`, and
  `twoTet_semiDiscrete_witness`.

## Source correspondence

- `main.tex`: Section 2.2 (`lines 162–176`),
  Section 2.2 (`lines 177–185`), and Section 3 (`lines 260–264`, `m = log σ`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace

namespace TEMInversion

/-! ### 1. Three-dimensional geometric tetrahedra and Whitney 1-forms -/

section GeometricTetrahedron

/-- Edge-difference matrix `[v₁ - v₀ | v₂ - v₀ | v₃ - v₀]` of a 3-D vertex tuple. -/
def nedelecTetEdgeMatrix (v : Fin 4 → (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦ v j.succ k - v 0 k

theorem nedelecTetEdgeMatrix_def (v : Fin 4 → (Fin 3 → ℝ)) :
    nedelecTetEdgeMatrix v = Matrix.of fun k j ↦ v j.succ k - v 0 k := rfl

@[simp, grind =] theorem nedelecTetEdgeMatrix_apply (v : Fin 4 → (Fin 3 → ℝ)) (k j : Fin 3) :
    nedelecTetEdgeMatrix v k j = v j.succ k - v 0 k := rfl

/-- Signed Jacobian determinant `det [v₁ - v₀ | v₂ - v₀ | v₃ - v₀]` of four vertices in `ℝ³`. -/
def tetDet (v : Fin 4 → (Fin 3 → ℝ)) : ℝ := (nedelecTetEdgeMatrix v).det
theorem tetDet_def (v : Fin 4 → (Fin 3 → ℝ)) : tetDet v = (nedelecTetEdgeMatrix v).det := rfl

/-- Non-degenerate geometric tetrahedron in `ℝ³` with nonzero signed Jacobian determinant. -/
@[ext]
structure NedelecTetrahedron where
  /-- Ordered four vertices of the tetrahedron in `ℝ³`. -/
  vertices : Fin 4 → (Fin 3 → ℝ)
  /-- Non-degeneracy: the vertex-difference Jacobian determinant is nonzero. -/
  det_ne_zero : tetDet vertices ≠ 0

namespace NedelecTetrahedron

/-- Geometric Euclidean volume `|det [v₁ - v₀ | v₂ - v₀ | v₃ - v₀]| / 6` of a tetrahedron. -/
noncomputable def absVol (K : NedelecTetrahedron) : ℝ := |tetDet K.vertices| / 6
theorem absVol_def (K : NedelecTetrahedron) : K.absVol = |tetDet K.vertices| / 6 := rfl

/-- Every non-degenerate tetrahedron has strictly positive volume. -/
theorem absVol_pos (K : NedelecTetrahedron) : 0 < K.absVol :=
  div_pos (abs_pos.mpr K.det_ne_zero) (by norm_num)

/-- Invertibility of `nedelecTetEdgeMatrix K.vertices`. -/
theorem isUnit_nedelecTetEdgeMatrix (K : NedelecTetrahedron) :
    IsUnit (nedelecTetEdgeMatrix K.vertices) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr K.det_ne_zero)

/-- Constant barycentric gradient `∇λ_i ∈ ℝ³` via `(nedelecTetEdgeMatrix K.vertices)⁻¹`. -/
noncomputable def baryGrad (K : NedelecTetrahedron) (i : Fin 4) : Fin 3 → ℝ :=
  Fin.cases (-∑ j : Fin 3, (nedelecTetEdgeMatrix K.vertices)⁻¹ j)
    (fun j ↦ (nedelecTetEdgeMatrix K.vertices)⁻¹ j) i
theorem baryGrad_def (K : NedelecTetrahedron) (i : Fin 4) :
    K.baryGrad i = Fin.cases (-∑ j : Fin 3, (nedelecTetEdgeMatrix K.vertices)⁻¹ j)
      (fun j ↦ (nedelecTetEdgeMatrix K.vertices)⁻¹ j) i := rfl
@[simp, grind =] theorem baryGrad_zero (K : NedelecTetrahedron) :
    K.baryGrad 0 = -∑ j : Fin 3, (nedelecTetEdgeMatrix K.vertices)⁻¹ j := rfl
@[simp, grind =] theorem baryGrad_succ (K : NedelecTetrahedron) (j : Fin 3) :
    K.baryGrad j.succ = (nedelecTetEdgeMatrix K.vertices)⁻¹ j := rfl

/-- Affine barycentric coordinate `λ_i(x)` on a non-degenerate tetrahedron `K`. -/
noncomputable def baryCoord (K : NedelecTetrahedron) (i : Fin 4) (x : Fin 3 → ℝ) : ℝ :=
  Fin.cases (1 - ∑ j : Fin 3, ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j)
    (fun j ↦ ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j) i
theorem baryCoord_def (K : NedelecTetrahedron) (i : Fin 4) (x : Fin 3 → ℝ) :
    K.baryCoord i x =
      Fin.cases (1 - ∑ j : Fin 3, ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j)
        (fun j ↦ ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j) i := rfl
@[simp, grind =] theorem baryCoord_zero (K : NedelecTetrahedron) (x : Fin 3 → ℝ) :
    K.baryCoord 0 x =
      1 - ∑ j : Fin 3, ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j := rfl
@[simp, grind =] theorem baryCoord_succ (K : NedelecTetrahedron) (j : Fin 3) (x : Fin 3 → ℝ) :
    K.baryCoord j.succ x = ((nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (x - K.vertices 0)) j := rfl

/-- Partition of unity: the four barycentric coordinates sum to `1` everywhere. -/
theorem sum_baryCoord (K : NedelecTetrahedron) (x : Fin 3 → ℝ) :
    ∑ i : Fin 4, K.baryCoord i x = 1 := by rw [Fin.sum_univ_succ]; simp

/-- The four constant barycentric gradients sum to `0`. -/
theorem sum_baryGrad (K : NedelecTetrahedron) : ∑ i : Fin 4, K.baryGrad i = 0 := by
  rw [Fin.sum_univ_succ]; simp

/-- Explicit affine formula `λ_i(x) = δ_{i,0} + ∇λ_i · (x - v₀)`. -/
theorem baryCoord_eq_add_dotProduct (K : NedelecTetrahedron) (i : Fin 4) (x : Fin 3 → ℝ) :
    K.baryCoord i x = (if i = 0 then (1 : ℝ) else 0) + K.baryGrad i ⬝ᵥ (x - K.vertices 0) := by
  refine Fin.cases ?_ ?_ i
  · have hsum : ∀ k : Fin 3, (∑ j : Fin 3, (nedelecTetEdgeMatrix K.vertices)⁻¹ j) k =
        ∑ j : Fin 3, (nedelecTetEdgeMatrix K.vertices)⁻¹ j k := fun k ↦
      Finset.sum_apply k Finset.univ (fun j ↦ (nedelecTetEdgeMatrix K.vertices)⁻¹ j)
    simp only [baryCoord_zero, ↓reduceIte, baryGrad_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.sub_apply, Pi.neg_apply, hsum]; ring
  · intro j; simp [Matrix.mulVec]

/-- Nodal Kronecker-delta property: `λ_i(v_j) = δ_{ij}` on the four vertices. -/
@[simp] theorem baryCoord_vertex (K : NedelecTetrahedron) (i j : Fin 4) :
    K.baryCoord i (K.vertices j) = if i = j then 1 else 0 := by
  refine Fin.cases ?_ ?_ j
  · refine Fin.cases ?_ ?_ i <;> simp
  · intro m
    have hcol : K.vertices m.succ - K.vertices 0 =
        nedelecTetEdgeMatrix K.vertices *ᵥ Pi.single m 1 := by
      ext k; simp [Matrix.mulVec_single]
    have hmul : (nedelecTetEdgeMatrix K.vertices)⁻¹ *ᵥ (K.vertices m.succ - K.vertices 0) =
        Pi.single m 1 := by
      rw [hcol, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr K.det_ne_zero), Matrix.one_mulVec]
    refine Fin.cases ?_ ?_ i
    · simp [hmul, (Fin.succ_ne_zero m).symm]
    · intro n; simp only [baryCoord_succ, hmul, Pi.single_apply, Fin.succ_inj, eq_comm]

/-- Affine combination property: `λ_i(∑ j, w_j v_j) = w_i` whenever `∑ j, w_j = 1`. -/
theorem baryCoord_affine_comb (K : NedelecTetrahedron) {w : Fin 4 → ℝ}
    (hw : ∑ j : Fin 4, w j = 1) (i : Fin 4) :
    K.baryCoord i (∑ j : Fin 4, w j • K.vertices j) = w i := by
  have hsub : (∑ j : Fin 4, w j • K.vertices j) - K.vertices 0 =
      ∑ j : Fin 4, w j • (K.vertices j - K.vertices 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  have hterm (j : Fin 4) : K.baryGrad i ⬝ᵥ (K.vertices j - K.vertices 0) =
      K.baryCoord i (K.vertices j) - K.baryCoord i (K.vertices 0) := by
    rw [baryCoord_eq_add_dotProduct, baryCoord_eq_add_dotProduct, sub_self, dotProduct_zero]; ring
  rw [baryCoord_eq_add_dotProduct, hsub, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, hterm, baryCoord_vertex]
  have hsum : ∑ j : Fin 4, w j * ((if i = j then (1 : ℝ) else 0) - if i = 0 then 1 else 0) =
      w i - (if i = 0 then 1 else 0) * ∑ j : Fin 4, w j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp [mul_comm]
  rw [hsum, hw, mul_one]; ring

/-- Edge-vector duality of barycentric gradients: `∇λ_i · (v_s - v_r) = λ_i(v_s) - λ_i(v_r)`. -/
theorem dotProduct_baryGrad_sub_vertices (K : NedelecTetrahedron) (i r s : Fin 4) :
    K.baryGrad i ⬝ᵥ (K.vertices s - K.vertices r) =
      K.baryCoord i (K.vertices s) - K.baryCoord i (K.vertices r) := by
  rw [show K.vertices s - K.vertices r = (K.vertices s - K.vertices 0) -
    (K.vertices r - K.vertices 0) by abel, dotProduct_sub, baryCoord_eq_add_dotProduct,
    baryCoord_eq_add_dotProduct]; ring

/-- Linear functional `v ↦ g ⬝ᵥ v` as a continuous linear map on `Fin 3 → ℝ`. -/
def dotCLM (g : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin 3, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

@[simp, grind =] theorem dotCLM_apply (g v : Fin 3 → ℝ) : dotCLM g v = g ⬝ᵥ v := by
  simp [dotCLM, dotProduct, Fin.sum_univ_three]

/-- Exact Fréchet derivative of the affine barycentric coordinate `K.baryCoord i`. -/
theorem hasFDerivAt_baryCoord (K : NedelecTetrahedron) (i : Fin 4) (x : Fin 3 → ℝ) :
    HasFDerivAt (K.baryCoord i) (dotCLM (K.baryGrad i)) x := by
  have hfn : K.baryCoord i = fun y ↦
      ((if i = 0 then (1 : ℝ) else 0) - dotCLM (K.baryGrad i) (K.vertices 0)) +
        dotCLM (K.baryGrad i) y := by
    funext y; rw [baryCoord_eq_add_dotProduct, ← dotCLM_apply (K.baryGrad i), map_sub]; ring
  rw [hfn]; exact (dotCLM (K.baryGrad i)).hasFDerivAt.const_add _

/-- The 3-D Euclidean gradient of `K.baryCoord i` equals `K.baryGrad i` everywhere. -/
theorem grad3D_baryCoord (K : NedelecTetrahedron) (i : Fin 4) (x : Fin 3 → ℝ) :
    grad3D (K.baryCoord i) x = K.baryGrad i := by
  rw [grad3D_def]; ext k; rw [(K.hasFDerivAt_baryCoord i x).fderiv, dotCLM_apply]; simp

/-- Exact Fréchet derivative of `FiniteElement.whitneyEdgeField` on `K`. -/
theorem hasFDerivAt_whitneyEdgeField (K : NedelecTetrahedron) (p q : Fin 4) (x : Fin 3 → ℝ) :
    HasFDerivAt (FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i) p q)
      ((dotCLM (K.baryGrad p)).smulRight (K.baryGrad q) -
        (dotCLM (K.baryGrad q)).smulRight (K.baryGrad p)) x := by
  have hfn : FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i) p q =
      fun y ↦ K.baryCoord p y • K.baryGrad q - K.baryCoord q y • K.baryGrad p :=
    funext fun y ↦ FiniteElement.whitneyEdgeField_def _ _ p q y
  rw [hfn]
  exact ((K.hasFDerivAt_baryCoord p x).smul_const (K.baryGrad q)).sub
    ((K.hasFDerivAt_baryCoord q x).smul_const (K.baryGrad p))

/-- **Analytic curl identity** for Whitney 1-forms: `TEMInversion.curl3D` applied to
`FiniteElement.whitneyEdgeField` equals `FiniteElement.whitneyEdgeCurl` `2 (∇λ_p ×₃ ∇λ_q)`. -/
theorem curl3D_whitneyEdgeField_eq_whitneyEdgeCurl (K : NedelecTetrahedron)
    (p q : Fin 4) (r : Fin 3 → ℝ) :
    TEMInversion.curl3D
        (FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i) p q) r =
      FiniteElement.whitneyEdgeCurl (fun i _ ↦ K.baryGrad i) p q r := by
  rw [curl3D_of_hasFDerivAt (K.hasFDerivAt_whitneyEdgeField p q r),
    FiniteElement.whitneyEdgeCurl_def]
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Pointwise tangential component of `W_{p,q}` along `(1 - t) • v_r + t • v_s` equals `+1` on
`(p, q)`, `-1` on `(q, p)`, and `0` on every other vertex pair `(r, s)`. -/
theorem edgeTangentDot_whitneyEdgeField (K : NedelecTetrahedron) (p q : Fin 4)
    {r s : Fin 4} (hrs : r ≠ s) (t : ℝ) :
    (K.vertices s - K.vertices r) ⬝ᵥ
        FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i) p q
          ((1 - t) • K.vertices r + t • K.vertices s) =
      if r = p ∧ s = q then 1 else if r = q ∧ s = p then -1 else 0 := by
  have haff (i : Fin 4) : K.baryCoord i ((1 - t) • K.vertices r + t • K.vertices s) =
      (1 - t) * K.baryCoord i (K.vertices r) + t * K.baryCoord i (K.vertices s) := by
    have hpt : ((1 - t) • K.vertices r + t • K.vertices s) - K.vertices 0 =
        (1 - t) • (K.vertices r - K.vertices 0) + t • (K.vertices s - K.vertices 0) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [baryCoord_eq_add_dotProduct, hpt, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, baryCoord_eq_add_dotProduct, baryCoord_eq_add_dotProduct]; ring
  rw [FiniteElement.whitneyEdgeField_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm, dotProduct_baryGrad_sub_vertices,
    dotProduct_comm _ (K.baryGrad p), dotProduct_baryGrad_sub_vertices, haff p, haff q]
  simp only [baryCoord_vertex]
  by_cases hpr : p = r <;> by_cases hps : p = s <;> by_cases hqr : q = r <;>
    by_cases hqs : q = s <;> simp [hpr, hps, hqr, hqs, Ne.symm, hrs, hrs.symm] <;> ring

/-- **Tangential edge-integral duality** for Whitney 1-forms: the circulation of `W_{p,q}` along
`(r, s)` is `1` on `(p, q)`, `-1` on `(q, p)`, and `0` on all other edges (including opposite
edges). -/
theorem edgeCirculation_whitneyEdgeField (K : NedelecTetrahedron) (p q : Fin 4)
    {r s : Fin 4} (hrs : r ≠ s) :
    (∫ t in (0 : ℝ)..1, (K.vertices s - K.vertices r) ⬝ᵥ
      FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i) p q
        ((1 - t) • K.vertices r + t • K.vertices s)) =
      if r = p ∧ s = q then 1 else if r = q ∧ s = p then -1 else 0 := by
  simp_rw [K.edgeTangentDot_whitneyEdgeField p q hrs]; simp

end NedelecTetrahedron

end GeometricTetrahedron

/-! ### 2. Tetrahedral Quadrature, Elemental Builders, and Mesh Assembly -/

section QuadratureAndAssembly

/-- Off-diagonal barycentric weight `(5 - √5) / 20` of 4-point symmetric Gauss quadrature. -/
noncomputable def tetQuadAlpha : ℝ := (5 - Real.sqrt 5) / 20
/-- Diagonal barycentric weight `(5 + 3 √5) / 20` of 4-point symmetric Gauss quadrature. -/
noncomputable def tetQuadBeta : ℝ := (5 + 3 * Real.sqrt 5) / 20
/-- Barycentric coordinate `i` of quadrature node `k : Fin 4`. -/
noncomputable def tetQuadBary (k i : Fin 4) : ℝ := if i = k then tetQuadBeta else tetQuadAlpha
theorem tetQuadBary_def (k i : Fin 4) :
    tetQuadBary k i = if i = k then tetQuadBeta else tetQuadAlpha := rfl

private lemma tetQuadBeta_add_three_alpha : tetQuadBeta + 3 * tetQuadAlpha = 1 := by
  rw [tetQuadAlpha, tetQuadBeta]; ring

/-- Partition of unity for the 4-point symmetric Gauss quadrature barycentric weights. -/
theorem sum_tetQuadBary (k : Fin 4) : ∑ i : Fin 4, tetQuadBary k i = 1 := by
  have hterm (i : Fin 4) :
      tetQuadBary k i = tetQuadAlpha + (if i = k then tetQuadBeta - tetQuadAlpha else 0) := by
    rw [tetQuadBary_def]; split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num; linarith [tetQuadBeta_add_three_alpha]

/-- Physical 3-D quadrature node `q_k` on tetrahedron `K`. -/
noncomputable def tetQuadPoint (K : NedelecTetrahedron) (k : Fin 4) : Fin 3 → ℝ :=
  ∑ i : Fin 4, tetQuadBary k i • K.vertices i
theorem tetQuadPoint_def (K : NedelecTetrahedron) (k : Fin 4) :
    tetQuadPoint K k = ∑ i : Fin 4, tetQuadBary k i • K.vertices i := rfl
@[simp, grind =] theorem baryCoord_tetQuadPoint (K : NedelecTetrahedron) (i k : Fin 4) :
    K.baryCoord i (tetQuadPoint K k) = tetQuadBary k i :=
  K.baryCoord_affine_comb (sum_tetQuadBary k) i

private lemma eq_zero_of_sum_tetQuadBary_eq_zero {a : Fin 4 → ℝ}
    (h : ∀ k : Fin 4, ∑ i : Fin 4, a i * tetQuadBary k i = 0) : ∀ i : Fin 4, a i = 0 := by
  have hk_eq (k : Fin 4) :
      (tetQuadBeta - tetQuadAlpha) * a k + tetQuadAlpha * ∑ i : Fin 4, a i = 0 := by
    have hsplit (i : Fin 4) : a i * tetQuadBary k i =
        tetQuadAlpha * a i + (if i = k then (tetQuadBeta - tetQuadAlpha) * a i else 0) := by
      rw [tetQuadBary_def]; split_ifs <;> ring
    have hk := h k
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hk
    linarith
  have hsum_all : (tetQuadBeta + 3 * tetQuadAlpha) * ∑ i : Fin 4, a i = 0 := by
    have h0 : ∑ k : Fin 4, ((tetQuadBeta - tetQuadAlpha) * a k +
        tetQuadAlpha * ∑ i : Fin 4, a i) = 0 := Finset.sum_eq_zero fun k _ ↦ hk_eq k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h0
    norm_num at h0; linarith
  rw [tetQuadBeta_add_three_alpha, one_mul] at hsum_all
  have hne : tetQuadBeta - tetQuadAlpha ≠ 0 := by
    rw [tetQuadAlpha, tetQuadBeta]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  intro k; have hk := hk_eq k; rw [hsum_all, mul_zero, add_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_left hne

/-- Ordered edge vertex pairs `(p, q)` of a tetrahedron, matching `FiniteElement.refTetD0`. -/
def tetEdgePair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem tetEdgePair_def :
    tetEdgePair = ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := rfl

/-- Weighted 4-point quadrature evaluation map into `EuclideanSpace ℝ (Fin 4 × Fin 3)` for
`Matrix.gramMass`. -/
noncomputable def tetQuadGramEmbed (K : NedelecTetrahedron) :
    ((Fin 3 → ℝ) → (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4 × Fin 3) where
  toFun f := WithLp.toLp 2 fun kc : Fin 4 × Fin 3 ↦
    Real.sqrt (K.absVol / 4) * f (tetQuadPoint K kc.1) kc.2
  map_add' _ _ := by ext ⟨k, c⟩; simp [mul_add]
  map_smul' _ _ := by ext ⟨k, c⟩; simp [mul_left_comm]

theorem tetQuadGramEmbed_def (K : NedelecTetrahedron) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    tetQuadGramEmbed K f = WithLp.toLp 2 fun kc : Fin 4 × Fin 3 ↦
      Real.sqrt (K.absVol / 4) * f (tetQuadPoint K kc.1) kc.2 := rfl

@[simp, grind =]
theorem inner_tetQuadGramEmbed (K : NedelecTetrahedron) (f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    ⟪tetQuadGramEmbed K f, tetQuadGramEmbed K g⟫_ℝ =
      (K.absVol / 4) * ∑ k : Fin 4, f (tetQuadPoint K k) ⬝ᵥ g (tetQuadPoint K k) := by
  have hnonneg : 0 ≤ K.absVol / 4 := div_nonneg K.absVol_pos.le (by norm_num)
  simp only [tetQuadGramEmbed_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  calc Real.sqrt (K.absVol / 4) * g (tetQuadPoint K k) c *
        (Real.sqrt (K.absVol / 4) * f (tetQuadPoint K k) c)
      = (Real.sqrt (K.absVol / 4) * Real.sqrt (K.absVol / 4)) *
          (f (tetQuadPoint K k) c * g (tetQuadPoint K k) c) := by ring
    _ = K.absVol / 4 * (f (tetQuadPoint K k) c * g (tetQuadPoint K k) c) := by
        rw [Real.mul_self_sqrt hnonneg]

/-- Symmetric bilinear curl-curl form `a_K(u, v) = μ⁻¹ |K| / 4 ∑_k u(q_k) · v(q_k)`. -/
noncomputable def tetCurlBilin (K : NedelecTetrahedron) (μInv : ℝ) :
    ((Fin 3 → ℝ) → (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 3 → ℝ) → (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (K.absVol / 4 * μInv) * ∑ k : Fin 4, u (tetQuadPoint K k) ⬝ᵥ v (tetQuadPoint K k))
    (fun _ _ _ ↦ by simp [add_dotProduct, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ ↦ by simp [smul_dotProduct, smul_eq_mul, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by simp [dotProduct_add, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ ↦ by simp [dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]; ring)

theorem tetCurlBilin_def (K : NedelecTetrahedron) (μInv : ℝ)
    (u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    tetCurlBilin K μInv u v =
      (K.absVol / 4 * μInv) * ∑ k : Fin 4, u (tetQuadPoint K k) ⬝ᵥ v (tetQuadPoint K k) := rfl

/-- Local-to-global Whitney 1-form basis fields on tetrahedron `K`. -/
noncomputable def nedelecLocalEdgeFields (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (g : Fin N) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  ∑ e : Fin 6, if dof e = some g then
    sgn e • FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i)
      (tetEdgePair e).1 (tetEdgePair e).2 else 0
theorem nedelecLocalEdgeFields_def (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (g : Fin N) :
    nedelecLocalEdgeFields K dof sgn g = ∑ e : Fin 6, if dof e = some g then
      sgn e • FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i)
        (tetEdgePair e).1 (tetEdgePair e).2 else 0 := rfl

/-- Local-to-global Whitney edge curls on tetrahedron `K`. -/
noncomputable def nedelecLocalCurlFields (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (g : Fin N) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  ∑ e : Fin 6, if dof e = some g then
    sgn e • FiniteElement.whitneyEdgeCurl (fun i _ ↦ K.baryGrad i)
      (tetEdgePair e).1 (tetEdgePair e).2 else 0
theorem nedelecLocalCurlFields_def (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (g : Fin N) :
    nedelecLocalCurlFields K dof sgn g = ∑ e : Fin 6, if dof e = some g then
      sgn e • FiniteElement.whitneyEdgeCurl (fun i _ ↦ K.baryGrad i)
        (tetEdgePair e).1 (tetEdgePair e).2 else 0 := rfl

/-- Elemental Nédélec curl-curl stiffness matrix built via `Matrix.galerkinStiffness`. -/
noncomputable def nedelecTetCurlStiffness (K : NedelecTetrahedron) (μInv : ℝ) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness (tetCurlBilin K μInv) (nedelecLocalCurlFields K dof sgn)
theorem nedelecTetCurlStiffness_def (K : NedelecTetrahedron) (μInv : ℝ) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) :
    nedelecTetCurlStiffness K μInv dof sgn =
      Matrix.galerkinStiffness (tetCurlBilin K μInv) (nedelecLocalCurlFields K dof sgn) := rfl

/-- Elemental Nédélec unit-conductivity mass matrix built via `Matrix.gramMass`. -/
noncomputable def nedelecTetUnitMass (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass (tetQuadGramEmbed K) (nedelecLocalEdgeFields K dof sgn)
theorem nedelecTetUnitMass_def (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) :
    nedelecTetUnitMass K dof sgn =
      Matrix.gramMass (tetQuadGramEmbed K) (nedelecLocalEdgeFields K dof sgn) := rfl

/-- Every elemental Nédélec curl-curl stiffness matrix with `0 ≤ μInv` is `PosSemidef`. -/
theorem posSemidef_nedelecTetCurlStiffness (K : NedelecTetrahedron) {μInv : ℝ}
    (hμ : 0 ≤ μInv) {N : ℕ} (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) :
    (nedelecTetCurlStiffness K μInv dof sgn).PosSemidef := by
  rw [nedelecTetCurlStiffness_def]
  have hsymm := Matrix.isSymm_galerkinStiffness (a := tetCurlBilin K μInv)
    (nedelecLocalCurlFields K dof sgn) fun u v ↦ by
      simp only [tetCurlBilin_def]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ dotProduct_comm _ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun c ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec_galerkinStiffness, tetCurlBilin_def]
  exact mul_nonneg (mul_nonneg (div_nonneg K.absVol_pos.le (by norm_num)) hμ)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Every elemental Nédélec unit-conductivity mass matrix is positive semidefinite. -/
theorem posSemidef_nedelecTetUnitMass (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) :
    (nedelecTetUnitMass K dof sgn).PosSemidef := by
  rw [nedelecTetUnitMass_def]; exact Matrix.posSemidef_gramMass _ _

private lemma sum_nedelecLocalEdgeFields_eq (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (u : Fin N → ℝ) :
    ∑ g : Fin N, u g • nedelecLocalEdgeFields K dof sgn g =
      ∑ e : Fin 6, (match dof e with | some g => sgn e * u g | none => 0) •
        FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i)
          (tetEdgePair e).1 (tetEdgePair e).2 := by
  simp only [nedelecLocalEdgeFields_def, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases hde : dof e with
  | none => simp
  | some g =>
      rw [Finset.sum_eq_single g]
      · simp [smul_smul, mul_comm]
      · intro g' _ hne; simp [hne.symm]
      · intro hmem; exact (hmem (Finset.mem_univ g)).elim

private lemma whitneyEdgeField_vanish_quad_eq_zero (K : NedelecTetrahedron) {c : Fin 6 → ℝ}
    (hquad : ∀ k : Fin 4,
      (∑ e : Fin 6, c e • FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i)
        (tetEdgePair e).1 (tetEdgePair e).2) (tetQuadPoint K k) = 0) : c = 0 := by
  have hm (m : Fin 3) (k : Fin 4) : ∑ e : Fin 6, c e *
      (tetQuadBary k (tetEdgePair e).1 * ((if (tetEdgePair e).2 = m.succ then (1 : ℝ) else 0) -
          if (tetEdgePair e).2 = 0 then 1 else 0) -
       tetQuadBary k (tetEdgePair e).2 * ((if (tetEdgePair e).1 = m.succ then (1 : ℝ) else 0) -
          if (tetEdgePair e).1 = 0 then 1 else 0)) = 0 := by
    have hp := congrArg ((K.vertices m.succ - K.vertices 0) ⬝ᵥ ·) (hquad k)
    rw [dotProduct_zero] at hp
    simpa [Finset.sum_apply, Pi.smul_apply, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      FiniteElement.whitneyEdgeField_def, dotProduct_sub, dotProduct_comm _ (K.baryGrad _),
      K.dotProduct_baryGrad_sub_vertices, baryCoord_tetQuadPoint, K.baryCoord_vertex] using hp
  have ha1 := eq_zero_of_sum_tetQuadBary_eq_zero (a := ![c 0, c 0, c 1 - c 3, c 2 - c 4]) fun k ↦ by
    have hk := hm 0 k; simp only [Fin.sum_univ_six, tetEdgePair_def] at hk
    norm_num at hk; rw [Fin.sum_univ_four]; simp; linarith
  have ha2 := eq_zero_of_sum_tetQuadBary_eq_zero (a := ![c 1, c 0 + c 3, c 1, c 2 - c 5]) fun k ↦ by
    have hk := hm 1 k; simp only [Fin.sum_univ_six, tetEdgePair_def] at hk
    norm_num at hk; rw [Fin.sum_univ_four]; simp; linarith
  have ha3 := eq_zero_of_sum_tetQuadBary_eq_zero (a := ![c 2, c 0 + c 4, c 1 + c 5, c 2]) fun k ↦ by
    have hk := hm 2 k; simp only [Fin.sum_univ_six, tetEdgePair_def] at hk
    norm_num at hk; rw [Fin.sum_univ_four]; simp; linarith
  have hc0 : c 0 = 0 := ha1 0; have hc1 : c 1 = 0 := ha2 0; have hc2 : c 2 = 0 := ha3 0
  have hc3 : c 3 = 0 := by have h := ha1 2; dsimp at h; linarith
  have hc4 : c 4 = 0 := by have h := ha1 3; dsimp at h; linarith
  have hc5 : c 5 = 0 := by have h := ha2 3; dsimp at h; linarith
  ext e; fin_cases e <;> simp [hc0, hc1, hc2, hc3, hc4, hc5]

/-- Strict positivity of the elemental mass quadratic form whenever `u` is nonzero on the six
local edges of `K`. -/
theorem dotProduct_mulVec_nedelecTetUnitMass_pos (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) {u : Fin N → ℝ}
    (hu : (fun e : Fin 6 ↦ match dof e with | some g => sgn e * u g | none => 0) ≠ 0) :
    0 < u ⬝ᵥ (nedelecTetUnitMass K dof sgn *ᵥ u) := by
  rw [nedelecTetUnitMass_def, Matrix.dotProduct_mulVec_gramMass_self]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hzero ↦ hu ?_)
  have hinner : ⟪tetQuadGramEmbed K (∑ g : Fin N, u g • nedelecLocalEdgeFields K dof sgn g),
      tetQuadGramEmbed K (∑ g : Fin N, u g • nedelecLocalEdgeFields K dof sgn g)⟫_ℝ = 0 := by
    rw [hzero, inner_zero_left]
  rw [inner_tetQuadGramEmbed, sum_nedelecLocalEdgeFields_eq] at hinner
  have hsum0 := (mul_eq_zero.mp hinner).resolve_left (div_pos K.absVol_pos (by norm_num)).ne'
  refine whitneyEdgeField_vanish_quad_eq_zero K fun k ↦ dotProduct_self_eq_zero.mp ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hsum0 k (Finset.mem_univ k)

/-- On any single non-degenerate tetrahedron `K`, the `6 × 6` Nédélec unit-conductivity mass
matrix is strictly positive definite. -/
theorem posDef_nedelecTetUnitMass_local (K : NedelecTetrahedron) :
    (nedelecTetUnitMass K some (fun _ ↦ 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_nedelecTetUnitMass K some (fun _ ↦ 1)).isHermitian fun u hu ↦ ?_
  rw [star_trivial]
  exact dotProduct_mulVec_nedelecTetUnitMass_pos K some (fun _ ↦ 1) (by simpa using hu)

/-- Conductivity-weighted finite-element Nédélec mesh assembly (`P` elements, `N` DOFs). -/
@[ext]
structure NedelecMeshAssembly (P N : ℕ) where
  /-- Elemental curl-curl stiffness matrices `K_p` with positive inverse permeability. -/
  elemCurlStiffness : Fin P → Matrix (Fin N) (Fin N) ℝ
  /-- Each elemental curl-curl stiffness matrix is symmetric positive semidefinite. -/
  elemCurlStiffness_posSemidef : ∀ p : Fin P, (elemCurlStiffness p).PosSemidef
  /-- Elemental unit-conductivity mass matrices `M_p^{(1)}`. -/
  elemUnitMass : Fin P → Matrix (Fin N) (Fin N) ℝ
  /-- Each elemental unit-conductivity mass matrix is symmetric positive semidefinite. -/
  elemUnitMass_posSemidef : ∀ p : Fin P, (elemUnitMass p).PosSemidef
  /-- Joint element coverage: every nonzero DOF vector sees positive mass on some element. -/
  joint_mass_posDef : ∀ u : Fin N → ℝ, u ≠ 0 → ∃ p : Fin P, 0 < u ⬝ᵥ (elemUnitMass p *ᵥ u)

namespace NedelecMeshAssembly

/-- Assembled global curl-curl stiffness matrix `K = ∑ p, K_p`. -/
def globalStiffness {P N : ℕ} (A : NedelecMeshAssembly P N) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ p : Fin P, A.elemCurlStiffness p
theorem globalStiffness_def {P N : ℕ} (A : NedelecMeshAssembly P N) :
    A.globalStiffness = ∑ p : Fin P, A.elemCurlStiffness p := rfl
@[simp, grind =]
theorem globalStiffness_apply {P N : ℕ} (A : NedelecMeshAssembly P N) (i j : Fin N) :
    A.globalStiffness i j = ∑ p : Fin P, A.elemCurlStiffness p i j := by
  simp [globalStiffness_def, Matrix.sum_apply]

/-- Assembled global conductivity-weighted mass matrix `M(m) = ∑ p, exp(m_p) M_p^{(1)}` for
log-conductivity `m = log σ`. -/
noncomputable def globalMass {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ p : Fin P, Real.exp (m p) • A.elemUnitMass p
theorem globalMass_def {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    A.globalMass m = ∑ p : Fin P, Real.exp (m p) • A.elemUnitMass p := rfl
@[simp, grind =]
theorem globalMass_apply {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) (i j : Fin N) :
    A.globalMass m i j = ∑ p : Fin P, Real.exp (m p) * A.elemUnitMass p i j := by
  simp [globalMass_def, Matrix.sum_apply]

/-- The assembled global stiffness matrix `K` is positive semidefinite. -/
theorem posSemidef_globalStiffness {P N : ℕ} (A : NedelecMeshAssembly P N) :
    A.globalStiffness.PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun p _ ↦ A.elemCurlStiffness_posSemidef p

/-- The assembled global stiffness matrix `K` is symmetric. -/
theorem isSymm_globalStiffness {P N : ℕ} (A : NedelecMeshAssembly P N) :
    A.globalStiffness.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp A.posSemidef_globalStiffness.isHermitian

/-- The assembled global mass matrix `M(m)` is positive semidefinite for all `m`. -/
theorem posSemidef_globalMass {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    (A.globalMass m).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun p _ ↦
    (A.elemUnitMass_posSemidef p).smul (Real.exp_pos (m p)).le

/-- The assembled global mass matrix `M(m)` is symmetric for all `m`. -/
theorem isSymm_globalMass {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    (A.globalMass m).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (A.posSemidef_globalMass m).isHermitian

/-- For any log-conductivity vector `m : Fin P → ℝ`, `M(m)` is strictly positive definite. -/
theorem posDef_globalMass {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    (A.globalMass m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (A.isSymm_globalMass m)) fun u hu ↦ ?_
  rw [star_trivial]
  obtain ⟨p₀, hp₀⟩ := A.joint_mass_posDef u hu
  have hsum : u ⬝ᵥ (A.globalMass m *ᵥ u) =
      ∑ p : Fin P, Real.exp (m p) * (u ⬝ᵥ (A.elemUnitMass p *ᵥ u)) := by
    simp only [globalMass_def, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, mul_pos (Real.exp_pos (m p₀)) hp₀⟩
  have hnonneg : 0 ≤ u ⬝ᵥ (A.elemUnitMass p *ᵥ u) := by
    simpa only [star_trivial] using (A.elemUnitMass_posSemidef p).dotProduct_mulVec_nonneg u
  exact mul_nonneg (Real.exp_pos (m p)).le hnonneg

/-- For any log-conductivity vector `m : Fin P → ℝ`, `M(m)` is invertible (`IsUnit`). -/
theorem isUnit_globalMass {P N : ℕ} (A : NedelecMeshAssembly P N) (m : Fin P → ℝ) :
    IsUnit (A.globalMass m) := (A.posDef_globalMass m).isUnit

end NedelecMeshAssembly

end QuadratureAndAssembly

/-! ### 3. Semi-discrete ODE, matrix exponential solution, uniqueness, and energy decay -/

section SemiDiscreteODE

/-- Formal matrix-exponential solution `\label{eq:expm}`: `u(t) = exp(-t M⁻¹ K) (M⁻¹ f)`. -/
noncomputable def semiDiscreteSol {N : ℕ} (K M : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  NormedSpace.exp ((-t) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f)
theorem semiDiscreteSol_def {N : ℕ} (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (t : ℝ) :
    semiDiscreteSol K M f t = NormedSpace.exp ((-t) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) := rfl
@[simp, grind =]
theorem semiDiscreteSol_zero {N : ℕ} (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) :
    semiDiscreteSol K M f 0 = M⁻¹ *ᵥ f := by simp [semiDiscreteSol_def]

private lemma hasDerivAt_exp_smul_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ b)
      ((A * NormedSpace.exp (t • A)) *ᵥ b) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
    { toFun := fun X ↦ X *ᵥ b
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y b
      map_smul' := fun c X ↦ Matrix.smul_mulVec c X b
      cont := by fun_prop }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private lemma hasDerivAt_exp_smul_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (s t : ℝ) (i j : Fin N) :
    HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp ((τ - s) • A)) i j)
      ((NormedSpace.exp ((t - s) • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  let e : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := by fun_prop }
  have hexp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - s)).scomp t
    ((hasDerivAt_id' t).sub_const s)
  rw [one_smul] at hexp
  exact (e.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv rfl

/-- Time derivative of `semiDiscreteSol`: `∂_t u(t) = -(M⁻¹ K) u(t)`. -/
theorem hasDerivAt_semiDiscreteSol {N : ℕ} (K M : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (semiDiscreteSol K M f) (-(M⁻¹ * K) *ᵥ semiDiscreteSol K M f t) t := by
  have hcomp := (hasDerivAt_exp_smul_mulVec (M⁻¹ * K) (M⁻¹ *ᵥ f) (-t)).scomp t
    (hasDerivAt_id' t).neg
  refine hcomp.congr_deriv ?_
  change (-1 : ℝ) • ((M⁻¹ * K * NormedSpace.exp ((-t) • (M⁻¹ * K))) *ᵥ (M⁻¹ *ᵥ f)) =
    -(M⁻¹ * K) *ᵥ semiDiscreteSol K M f t
  rw [neg_one_smul, semiDiscreteSol_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

/-- Verification of the semi-discrete ODE: when `IsUnit M`,
`M ∂_t u(t) + K u(t) = 0` for all `t` and `M u(0) = f`. -/
theorem semiDiscreteSol_eq_ode {N : ℕ} {K M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    (f : Fin N → ℝ) :
    (∀ t : ℝ, M *ᵥ deriv (semiDiscreteSol K M f) t + K *ᵥ semiDiscreteSol K M f t = 0) ∧
      M *ᵥ semiDiscreteSol K M f 0 = f := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [(hasDerivAt_semiDiscreteSol K M f t).deriv, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hMdet, neg_add_cancel]
  · rw [semiDiscreteSol_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMdet,
      Matrix.one_mulVec]

/-- Uniqueness of solutions to `\label{eq:ode}`: any differentiable curve `u : ℝ → Fin N → ℝ`
satisfying `M ∂_t u(t) + K u(t) = 0` and `M u(0) = f` equals `semiDiscreteSol K M f`. -/
theorem eq_semiDiscreteSol_of_ode {N : ℕ} {K M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    {f : Fin N → ℝ} {u : ℝ → Fin N → ℝ} (hu : Differentiable ℝ u)
    (hode : ∀ τ : ℝ, M *ᵥ deriv u τ + K *ᵥ u τ = 0) (h0 : M *ᵥ u 0 = f) (t : ℝ) :
    u t = semiDiscreteSol K M f t := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let A : Matrix (Fin N) (Fin N) ℝ := M⁻¹ * K
  let g : ℝ → Fin N → ℝ := fun τ ↦ NormedSpace.exp ((τ - t) • A) *ᵥ u τ
  have hg_deriv (τ : ℝ) : HasDerivAt g 0 τ := by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have hterm (j : Fin N) : HasDerivAt (fun s ↦ (NormedSpace.exp ((s - t) • A)) i j * u s j)
        (((NormedSpace.exp ((τ - t) • A) * A) i j) * u τ j +
          (NormedSpace.exp ((τ - t) • A)) i j * deriv u τ j) τ :=
      (hasDerivAt_exp_smul_entry A t τ i j).fun_mul (hasDerivAt_pi.1 (hu τ).hasDerivAt j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hderiv_u : deriv u τ = -(A *ᵥ u τ) := by
      have hodeτ := congrArg (fun v ↦ M⁻¹ *ᵥ v) (hode τ)
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet,
        Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_zero, add_eq_zero_iff_eq_neg]
        at hodeτ
      exact hodeτ
    have h1 : ∑ j : Fin N, (NormedSpace.exp ((τ - t) • A) * A) i j * u τ j =
        (NormedSpace.exp ((τ - t) • A) *ᵥ (A *ᵥ u τ)) i := by
      change ((NormedSpace.exp ((τ - t) • A) * A) *ᵥ u τ) i = _; rw [Matrix.mulVec_mulVec]
    have h2 : ∑ j : Fin N, (NormedSpace.exp ((τ - t) • A)) i j * deriv u τ j =
        -(NormedSpace.exp ((τ - t) • A) *ᵥ (A *ᵥ u τ)) i := by
      change (NormedSpace.exp ((τ - t) • A) *ᵥ deriv u τ) i = _
      rw [hderiv_u, Matrix.mulVec_neg, Pi.neg_apply]
    have hsum0 : ∑ j : Fin N, ((NormedSpace.exp ((τ - t) • A) * A) i j * u τ j +
        (NormedSpace.exp ((τ - t) • A)) i j * deriv u τ j) = 0 := by
      rw [Finset.sum_add_distrib, h1, h2, add_neg_cancel]
    simpa [g, Matrix.mulVec, dotProduct, hsum0] using hsum
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
    (fun τ ↦ (hg_deriv τ).deriv) t 0
  have hu0 : u 0 = M⁻¹ *ᵥ f := by
    rw [← h0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
  have hg0 : g 0 = semiDiscreteSol K M f t := by simp [g, A, semiDiscreteSol_def, hu0]
  have hgt : g t = u t := by simp [g]
  rw [← hgt, hconst, hg0]

/-- Exact time derivative of the quadratic `M`-energy `(1 / 2) * (u t ⬝ᵥ (M *ᵥ u t))` along an
ODE trajectory: `(d/dt) ((1 / 2) u(t)ᵀ M u(t)) = -u(t)ᵀ K u(t)`. -/
theorem hasDerivAt_half_energy {N : ℕ} {K M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    {u : ℝ → Fin N → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hode : M *ᵥ deriv u t + K *ᵥ u t = 0) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (u τ ⬝ᵥ (M *ᵥ u τ))) (-(u t ⬝ᵥ (K *ᵥ u t))) t := by
  have hterm (i j : Fin N) : HasDerivAt (fun τ ↦ u τ i * (M i j * u τ j))
      (deriv u t i * (M i j * u t j) + u t i * (M i j * deriv u t j)) t :=
    (hasDerivAt_pi.1 hu.hasDerivAt i).fun_mul
      ((hasDerivAt_pi.1 hu.hasDerivAt j).const_mul (M i j))
  have hdouble := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  have hsum_dot (a b : Fin N → ℝ) :
      ∑ i : Fin N, ∑ j : Fin N, a i * (M i j * b j) = a ⬝ᵥ (M *ᵥ b) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hfn : (fun τ ↦ ∑ i : Fin N, ∑ j : Fin N, u τ i * (M i j * u τ j)) =
      fun τ ↦ u τ ⬝ᵥ (M *ᵥ u τ) := funext fun τ ↦ hsum_dot (u τ) (u τ)
  have hsym : deriv u t ⬝ᵥ (M *ᵥ u t) = u t ⬝ᵥ (M *ᵥ deriv u t) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have hval : ∑ i : Fin N, ∑ j : Fin N,
      (deriv u t i * (M i j * u t j) + u t i * (M i j * deriv u t j)) =
      2 * (u t ⬝ᵥ (M *ᵥ deriv u t)) := by
    simp_rw [Finset.sum_add_distrib]; rw [hsum_dot, hsum_dot, hsym]; ring
  rw [hfn, hval] at hdouble
  refine (hdouble.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [eq_neg_of_add_eq_zero_left hode, dotProduct_neg]; ring

/-- `M`-energy dissipation for any differentiable solution of `\label{eq:ode}` when
`K.PosSemidef` and `M.PosDef`: `u(t)ᵀ M u(t) ≤ u(0)ᵀ M u(0)` for all `t ≥ 0`. -/
theorem energy_dissipation_le {N : ℕ} {K M : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    (hM : M.PosDef) {u : ℝ → Fin N → ℝ} (hu : Differentiable ℝ u)
    (hode : ∀ τ : ℝ, M *ᵥ deriv u τ + K *ᵥ u τ = 0) {t : ℝ} (ht : 0 ≤ t) :
    u t ⬝ᵥ (M *ᵥ u t) ≤ u 0 ⬝ᵥ (M *ᵥ u 0) := by
  let E : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (u τ ⬝ᵥ (M *ᵥ u τ))
  have hderiv (τ : ℝ) : HasDerivAt E (-(u τ ⬝ᵥ (K *ᵥ u τ))) τ :=
    hasDerivAt_half_energy hM.isHermitian.isSymm (hu τ) (hode τ)
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun τ ↦ (hderiv τ).differentiableAt)
    fun τ ↦ by
      rw [(hderiv τ).deriv]
      have hnonneg : 0 ≤ u τ ⬝ᵥ (K *ᵥ u τ) := by
        simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (u τ)
      linarith
  have hle : E t ≤ E 0 := hanti ht; dsimp only [E] at hle; linarith

/-- `M`-energy dissipation specialized directly to `semiDiscreteSol K M f`. -/
theorem energy_dissipation_semiDiscreteSol {N : ℕ} {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (f : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    semiDiscreteSol K M f t ⬝ᵥ (M *ᵥ semiDiscreteSol K M f t) ≤
      semiDiscreteSol K M f 0 ⬝ᵥ (M *ᵥ semiDiscreteSol K M f 0) :=
  energy_dissipation_le hK hM (fun τ ↦ (hasDerivAt_semiDiscreteSol K M f τ).differentiableAt)
    (semiDiscreteSol_eq_ode hM.isUnit f).1 ht

end SemiDiscreteODE

/-! ### 4. Concrete non-degenerate 2-tetrahedron mesh witness -/

section TwoTetrahedronWitness

/-- Standard reference tetrahedron `Δ³` with vertices `(0,0,0), (1,0,0), (0,1,0), (0,0,1)`. -/
def refNedelecTet : NedelecTetrahedron where
  vertices := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  det_ne_zero := by
    have hmat : nedelecTetEdgeMatrix ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 1 := by
      ext k j; fin_cases k <;> fin_cases j <;> simp [nedelecTetEdgeMatrix_apply]
    rw [tetDet_def, hmat, Matrix.det_one]; norm_num

/-- Adjacent tetrahedron sharing `(v₀, v₁, v₂)` with `refNedelecTet` and apex `(0, 0, -1)`. -/
def adjNedelecTet : NedelecTetrahedron where
  vertices := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  det_ne_zero := by
    have hmat : nedelecTetEdgeMatrix ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, -1]] =
        Matrix.diagonal ![1, 1, -1] := by
      ext k j; fin_cases k <;> fin_cases j <;> simp [nedelecTetEdgeMatrix_apply]
    rw [tetDet_def, hmat, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

private lemma refNedelecTet_geom_props :
    refNedelecTet.baryGrad 0 = ![-1, -1, -1] ∧ refNedelecTet.baryGrad 1 = ![1, 0, 0] ∧
      refNedelecTet.baryGrad 2 = ![0, 1, 0] ∧ refNedelecTet.absVol = 1 / 6 := by
  have hmat : nedelecTetEdgeMatrix refNedelecTet.vertices = 1 := by
    ext k j; fin_cases k <;> fin_cases j <;> simp [refNedelecTet, nedelecTetEdgeMatrix_apply]
  have hinv : (nedelecTetEdgeMatrix refNedelecTet.vertices)⁻¹ = 1 := by rw [hmat, inv_one]
  have hsum : ∀ k : Fin 3, (∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) j) k = 1 := fun k ↦ by
    rw [Finset.sum_apply k Finset.univ (fun j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) j)]
    fin_cases k <;> simp [Matrix.one_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp [NedelecTetrahedron.baryGrad_zero, hinv, hsum]
  · rw [show (1 : Fin 4) = Fin.succ 0 from rfl, NedelecTetrahedron.baryGrad_succ, hinv]
    ext k; fin_cases k <;> simp [Matrix.one_apply]
  · rw [show (2 : Fin 4) = Fin.succ 1 from rfl, NedelecTetrahedron.baryGrad_succ, hinv]
    ext k; fin_cases k <;> simp [Matrix.one_apply]
  · rw [NedelecTetrahedron.absVol_def, tetDet_def, hmat, Matrix.det_one]; norm_num

/-- Exactness check on `refNedelecTet`: 4-point symmetric Gauss quadrature matches the exact
`L²(Δ³)` inner product `1 / 24` (`l2InnerRefTet_whitneyEdge_01_02`) of `W_{01}` and `W_{02}`. -/
theorem nedelecTetUnitMass_ref_01_eq_l2InnerRefTet :
    nedelecTetUnitMass refNedelecTet some (fun _ ↦ 1) 0 1 =
      FiniteElement.l2InnerRefTet
        (FiniteElement.whitneyEdgeField FiniteElement.refTetBaryCoord
          FiniteElement.refTetBaryGrad 0 1)
        (FiniteElement.whitneyEdgeField FiniteElement.refTetBaryCoord
          FiniteElement.refTetBaryGrad 0 2) := by
  obtain ⟨hgrad0, hgrad1, hgrad2, hvol⟩ := refNedelecTet_geom_props
  have hf0 : nedelecLocalEdgeFields refNedelecTet some (fun _ ↦ 1) 0 =
      FiniteElement.whitneyEdgeField refNedelecTet.baryCoord
        (fun i _ ↦ refNedelecTet.baryGrad i) 0 1 :=
    funext fun x ↦ by simp [nedelecLocalEdgeFields_def, Fin.sum_univ_six, tetEdgePair_def]
  have hf1 : nedelecLocalEdgeFields refNedelecTet some (fun _ ↦ 1) 1 =
      FiniteElement.whitneyEdgeField refNedelecTet.baryCoord
        (fun i _ ↦ refNedelecTet.baryGrad i) 0 2 :=
    funext fun x ↦ by simp [nedelecLocalEdgeFields_def, Fin.sum_univ_six, tetEdgePair_def]
  rw [nedelecTetUnitMass_def, Matrix.gramMass_apply, inner_tetQuadGramEmbed, hf0, hf1, hvol,
    FiniteElement.l2InnerRefTet_whitneyEdge_01_02]
  simp only [FiniteElement.whitneyEdgeField_def, baryCoord_tetQuadPoint, hgrad0, hgrad1, hgrad2,
    Fin.sum_univ_four, tetQuadBary_def, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Matrix.vec3_dotProduct]
  norm_num [tetQuadAlpha, tetQuadBeta]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Two-tetrahedron geometry selector: `0 ↦ refNedelecTet`, `1 ↦ adjNedelecTet`. -/
def twoTetGeom (p : Fin 2) : NedelecTetrahedron := Fin.cases refNedelecTet (fun _ ↦ adjNedelecTet) p

/-- Global edge-DOF map for the 2-tetrahedron mesh with 9 edges (`0, 1, 2` shared on the common
triangle, `3, 4, 5` in `refNedelecTet`, and `6, 7, 8` in `adjNedelecTet`). -/
def twoTetDofMap (p : Fin 2) : Fin 6 → Option (Fin 9) :=
  Fin.cases ![some 0, some 1, some 2, some 3, some 4, some 5]
    (fun _ ↦ ![some 0, some 1, some 2, some 6, some 7, some 8]) p

/-- Concrete non-degenerate `NedelecMeshAssembly 2 9` built directly from `refNedelecTet` and
`adjNedelecTet` via `nedelecTetCurlStiffness`, `nedelecTetUnitMass`, and 4-point symmetric Gauss
quadrature. -/
noncomputable def twoTetAssembly (μInv : Fin 2 → ℝ) (hμ : ∀ p : Fin 2, 0 ≤ μInv p) :
    NedelecMeshAssembly 2 9 where
  elemCurlStiffness p :=
    nedelecTetCurlStiffness (twoTetGeom p) (μInv p) (twoTetDofMap p) (fun _ ↦ 1)
  elemCurlStiffness_posSemidef p := posSemidef_nedelecTetCurlStiffness (twoTetGeom p) (hμ p) _ _
  elemUnitMass p := nedelecTetUnitMass (twoTetGeom p) (twoTetDofMap p) (fun _ ↦ 1)
  elemUnitMass_posSemidef p := posSemidef_nedelecTetUnitMass (twoTetGeom p) _ _
  joint_mass_posDef u hu := by
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hu
    have hcov : ∃ (p : Fin 2) (e : Fin 6), twoTetDofMap p e = some g := by
      fin_cases g <;> first
        | exact ⟨0, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨0, 2, rfl⟩ | exact ⟨0, 3, rfl⟩
        | exact ⟨0, 4, rfl⟩ | exact ⟨0, 5, rfl⟩ | exact ⟨1, 3, rfl⟩ | exact ⟨1, 4, rfl⟩
        | exact ⟨1, 5, rfl⟩
    obtain ⟨p, e, hpe⟩ := hcov
    refine ⟨p, dotProduct_mulVec_nedelecTetUnitMass_pos (twoTetGeom p) (twoTetDofMap p)
      (fun _ ↦ 1) ?_⟩
    intro hzero; have he := congrFun hzero e; simp only [hpe, one_mul, Pi.zero_apply] at he
    exact hg he

/-- End-to-end witness on `twoTetAssembly`: for arbitrary piecewise log-conductivities
`m : Fin 2 → ℝ` and concrete source `f = Pi.single 3 1 ≠ 0`, `K` is nonzero and positive
semidefinite, `M(m)` is positive definite, `semiDiscreteSol K M f` solves `\label{eq:ode}`, and
its `M`-energy starts strictly positive and decays monotonically for `t ≥ 0`. -/
theorem twoTet_semiDiscrete_witness (m : Fin 2 → ℝ) :
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let K := A.globalStiffness; let M := A.globalMass m; let f : Fin 9 → ℝ := Pi.single 3 1
    f ≠ 0 ∧ K ≠ 0 ∧ K.PosSemidef ∧ M.PosDef ∧
      (∀ t : ℝ, M *ᵥ deriv (semiDiscreteSol K M f) t + K *ᵥ semiDiscreteSol K M f t = 0) ∧
      M *ᵥ semiDiscreteSol K M f 0 = f ∧
      0 < semiDiscreteSol K M f 0 ⬝ᵥ (M *ᵥ semiDiscreteSol K M f 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        semiDiscreteSol K M f t ⬝ᵥ (M *ᵥ semiDiscreteSol K M f t) ≤
          semiDiscreteSol K M f 0 ⬝ᵥ (M *ᵥ semiDiscreteSol K M f 0) := by
  intro A K M f
  have hf : f ≠ 0 := fun h0 ↦ by have h3 := congrFun h0 3; simp [f] at h3
  have hK : K.PosSemidef := A.posSemidef_globalStiffness
  have hK_ne : K ≠ 0 := by
    obtain ⟨hg0, hg1, -, hvol⟩ := refNedelecTet_geom_props
    have hK00 : 0 < K 0 0 := by
      have h0 : 0 < A.elemCurlStiffness 0 0 0 := by
        simp only [A, twoTetAssembly, twoTetGeom, twoTetDofMap, Fin.cases_zero,
          nedelecTetCurlStiffness_def, Matrix.galerkinStiffness_apply, tetCurlBilin_def]
        have hf0 : nedelecLocalCurlFields refNedelecTet
            (![some 0, some 1, some 2, some 3, some 4, some 5] : Fin 6 → Option (Fin 9))
            (fun _ ↦ 1) 0 =
            FiniteElement.whitneyEdgeCurl (fun i _ ↦ refNedelecTet.baryGrad i) 0 1 := by
          funext x; simp [nedelecLocalCurlFields_def, Fin.sum_univ_six, tetEdgePair_def]
        rw [hf0]
        simp only [FiniteElement.whitneyEdgeCurl_def, hg0, hg1, cross_apply, smul_eq_mul,
          Pi.smul_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hvol]
        norm_num
      have h1 : 0 ≤ A.elemCurlStiffness 1 0 0 := (A.elemCurlStiffness_posSemidef 1).diag_nonneg
      dsimp only [K]; rw [NedelecMeshAssembly.globalStiffness_apply, Fin.sum_univ_two]; linarith
    intro h0; rw [h0, Matrix.zero_apply] at hK00; exact lt_irrefl 0 hK00
  have hM : M.PosDef := A.posDef_globalMass m
  have hode := semiDiscreteSol_eq_ode (K := K) hM.isUnit f
  have hinit_ne : semiDiscreteSol K M f 0 ≠ 0 := fun h0 ↦ by
    have hM0 := hode.2; rw [h0, Matrix.mulVec_zero] at hM0; exact hf hM0.symm
  have hpos : 0 < semiDiscreteSol K M f 0 ⬝ᵥ (M *ᵥ semiDiscreteSol K M f 0) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hinit_ne
  exact ⟨hf, hK_ne, hK, hM, hode.1, hode.2, hpos,
    fun t ht ↦ energy_dissipation_semiDiscreteSol hK hM f ht⟩

end TwoTetrahedronWitness

end TEMInversion

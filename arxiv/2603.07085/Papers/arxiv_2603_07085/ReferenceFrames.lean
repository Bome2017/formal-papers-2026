module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.FrameRotation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Reference Frames: SCI, Barycentric Inertial, Synodic, and RSW Transformations

This module formalizes the reference frames and orthogonal coordinate transformations from
Section 2.1 of Pozzi, Pontani, Beolchi, Susanto, and Fantino, *Low-Energy and Low-Thrust
Exploration Tour of Saturnian Moons with Full Lunar Surface Coverage* (`arXiv:2603.07085`):

1. **Right-handed orthonormal reference triads and the SCI frame**
   (`Papers.arxiv_2603_07085.ReferenceTriad`, `Papers.arxiv_2603_07085.sciTriad`): three-axis
   right-handed orthonormal unit triads in $\mathbb{R}^3$, induced orthogonal direction-cosine
   matrices in $\mathrm{SO}(3)$ with round-trip equivalence, and the canonical Saturn-Centered
   Inertial (SCI) triad $\mathcal{N}_S$ with $\mathbf{c}_1^S$ along the J2000 Enceladus ascending
   node on Saturn's equator, $\mathbf{c}_3^S$ along Saturn's spin axis, and
   $\mathbf{c}_2^S = \mathbf{c}_3^S \times \mathbf{c}_1^S$.
2. **Barycentric inertial and synodic frames** (`Papers.arxiv_2603_07085.barycenterPos`,
   `Papers.arxiv_2603_07085.synodicTriad`, `Papers.arxiv_2603_07085.barycentricToSynodic`,
   `Papers.arxiv_2603_07085.synodicToBarycentric`): two-body center-of-mass position $O_B$
   between Saturn and a target moon, mass-balance and Saturn-offset norm identities, the rotating
   synodic triad $\mathcal{R}_{\mathrm{SYN}}$ via $\mathbf{R}_3(\omega(t - t_0))$, epoch
   coincidence, polar-axis invariance, group composition, Euclidean isometry properties, and
   continuous-time velocity and acceleration transport on `EuclideanSpace ℝ (Fin 3)`.
3. **Spacecraft-centered RSW frame** (`Papers.arxiv_2603_07085.rswTriad`,
   `Papers.arxiv_2603_07085.sciToRSW`, `Papers.arxiv_2603_07085.rswToSCI`): the
   $3\text{-}1\text{-}3$ Euler transformation
   $\mathbf{R}_3(\theta_t)\mathbf{R}_1(i)\mathbf{R}_3(\Omega)$ from SCI to the
   Radial–Transverse–Normal frame $\{\mathbf{u}_r, \mathbf{u}_\theta, \mathbf{u}_h\}$, row-triad
   identification, Euclidean basis mapping, and orbital position and angular-momentum alignment.
4. **Saturn–Enceladus reference-frame witness**
   (`Papers.arxiv_2603_07085.saturnEnceladusBarycenter`,
   `Papers.arxiv_2603_07085.saturnEnceladus_reference_frame_witness`): physical instantiation
   using Table 1 parameters for Saturn and Enceladus verifying $0 < \|r_{O_B}\| < 1\,\mathrm{km}$
   (well inside Saturn's equatorial radius $60268\,\mathrm{km}$), epoch coincidence, and inclined
   RSW geometry.

## Main declarations

- Right-handed orthonormal triads and SCI frame:
  `Papers.arxiv_2603_07085.ReferenceTriad`,
  `Papers.arxiv_2603_07085.ReferenceTriad.ortho₂₃`,
  `Papers.arxiv_2603_07085.ReferenceTriad.c₂_cross_c₃`,
  `Papers.arxiv_2603_07085.ReferenceTriad.c₃_cross_c₁`,
  `Papers.arxiv_2603_07085.ReferenceTriad.toMatrix`,
  `Papers.arxiv_2603_07085.ReferenceTriad.det_toMatrix_eq_tripleProduct`,
  `Papers.arxiv_2603_07085.ReferenceTriad.toMatrix_mem_SO3`,
  `Papers.arxiv_2603_07085.ReferenceTriad.ofSO3`,
  `Papers.arxiv_2603_07085.ReferenceTriad.toMatrix_ofSO3`,
  `Papers.arxiv_2603_07085.ReferenceTriad.ofSO3_toMatrix`,
  `Papers.arxiv_2603_07085.sciTriad`, `Papers.arxiv_2603_07085.sciTriad_toMatrix`,
  `Papers.arxiv_2603_07085.sciTriad_c₃_cross_c₁`
- Barycentric inertial and synodic frames:
  `Papers.arxiv_2603_07085.barycenterPos`,
  `Papers.arxiv_2603_07085.barycenterPos_mass_balance`,
  `Papers.arxiv_2603_07085.barycenterPos_zero_left`,
  `Papers.arxiv_2603_07085.saturnOffset_from_barycenter`,
  `Papers.arxiv_2603_07085.norm_saturnOffset_from_barycenter`,
  `Papers.arxiv_2603_07085.synodicTriad`,
  `Papers.arxiv_2603_07085.toMatrix_synodicTriad`,
  `Papers.arxiv_2603_07085.synodicTriad_at_epoch`,
  `Papers.arxiv_2603_07085.synodicTriad_c₃`, `Papers.arxiv_2603_07085.synodicRot_comp`,
  `Papers.arxiv_2603_07085.barycentricToSynodic`,
  `Papers.arxiv_2603_07085.synodicToBarycentric`,
  `Papers.arxiv_2603_07085.synodicLinearIsometryEquiv`,
  `Papers.arxiv_2603_07085.barycentricToSynodic_synodicToBarycentric`,
  `Papers.arxiv_2603_07085.synodicToBarycentric_barycentricToSynodic`,
  `Papers.arxiv_2603_07085.norm_barycentricToSynodic`,
  `Papers.arxiv_2603_07085.norm_synodicToBarycentric`,
  `Papers.arxiv_2603_07085.inner_barycentricToSynodic`,
  `Papers.arxiv_2603_07085.inner_synodicToBarycentric`,
  `Papers.arxiv_2603_07085.barycentricToSynodic_at_epoch`,
  `Papers.arxiv_2603_07085.hasDerivAt_synodicToBarycentric`,
  `Papers.arxiv_2603_07085.hasDerivAt_deriv_synodicToBarycentric`
- Spacecraft-centered RSW frame:
  `Papers.arxiv_2603_07085.rswTriad`, `Papers.arxiv_2603_07085.toMatrix_rswTriad`,
  `Papers.arxiv_2603_07085.rswTriad_zero`, `Papers.arxiv_2603_07085.sciToRSW`,
  `Papers.arxiv_2603_07085.rswToSCI`, `Papers.arxiv_2603_07085.rswLinearIsometryEquiv`,
  `Papers.arxiv_2603_07085.sciToRSW_rswToSCI`,
  `Papers.arxiv_2603_07085.rswToSCI_sciToRSW`,
  `Papers.arxiv_2603_07085.norm_sciToRSW`, `Papers.arxiv_2603_07085.norm_rswToSCI`,
  `Papers.arxiv_2603_07085.inner_sciToRSW`, `Papers.arxiv_2603_07085.inner_rswToSCI`,
  `Papers.arxiv_2603_07085.rswToSCI_single_zero`,
  `Papers.arxiv_2603_07085.rswToSCI_single_one`,
  `Papers.arxiv_2603_07085.rswToSCI_single_two`,
  `Papers.arxiv_2603_07085.rswRadial_eq_inv_norm_smul`,
  `Papers.arxiv_2603_07085.rsw_cross_pos_vel`,
  `Papers.arxiv_2603_07085.rswNormal_eq_inv_smul_cross`
- Saturn–Enceladus witness:
  `Papers.arxiv_2603_07085.saturnMassKg`, `Papers.arxiv_2603_07085.saturnRadiusKm`,
  `Papers.arxiv_2603_07085.enceladusMassKg`,
  `Papers.arxiv_2603_07085.enceladusOrbitalRadiusKm`,
  `Papers.arxiv_2603_07085.enceladusInclination`,
  `Papers.arxiv_2603_07085.enceladusPosSCI`,
  `Papers.arxiv_2603_07085.saturnEnceladusBarycenter`,
  `Papers.arxiv_2603_07085.saturnEnceladus_barycenter_norm_bounds`,
  `Papers.arxiv_2603_07085.saturnEnceladus_reference_frame_witness`

## Source correspondence

- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 2.1, lines 182–184:
  `ReferenceTriad`, `ReferenceTriad.ortho₂₃`, `ReferenceTriad.toMatrix`,
  `ReferenceTriad.toMatrix_mem_SO3`, `ReferenceTriad.ofSO3`, `ReferenceTriad.toMatrix_ofSO3`,
  `sciTriad`, `sciTriad_toMatrix`, `sciTriad_c₃_cross_c₁`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 2.1, Equation (1),
  lines 208–214: `barycenterPos`, `barycenterPos_mass_balance`, `barycenterPos_zero_left`,
  `saturnOffset_from_barycenter`, `norm_saturnOffset_from_barycenter`, `synodicTriad`,
  `synodicTriad_at_epoch`, `synodicTriad_c₃`, `synodicRot_comp`, `barycentricToSynodic`,
  `synodicToBarycentric`, `barycentricToSynodic_synodicToBarycentric`,
  `synodicToBarycentric_barycentricToSynodic`, `norm_barycentricToSynodic`,
  `norm_synodicToBarycentric`, `inner_barycentricToSynodic`, `inner_synodicToBarycentric`,
  `barycentricToSynodic_at_epoch`, `hasDerivAt_synodicToBarycentric`,
  `hasDerivAt_deriv_synodicToBarycentric`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 2.1, Equation (2),
  lines 215–221: `rswTriad`, `toMatrix_rswTriad`, `sciToRSW`, `rswToSCI`, `sciToRSW_rswToSCI`,
  `rswToSCI_sciToRSW`, `norm_sciToRSW`, `norm_rswToSCI`, `inner_sciToRSW`, `inner_rswToSCI`,
  `rswToSCI_single_zero`, `rswToSCI_single_one`, `rswToSCI_single_two`,
  `rswRadial_eq_inv_norm_smul`, `rsw_cross_pos_vel`, `rswNormal_eq_inv_smul_cross`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Table 1 (`\label{tab:saturn_moons}`, lines 236–238):
  `saturnMassKg`, `saturnRadiusKm`, `enceladusMassKg`, `enceladusOrbitalRadiusKm`,
  `enceladusInclination`, `enceladusPosSCI`, `saturnEnceladusBarycenter`,
  `saturnEnceladus_barycenter_norm_bounds`, `saturnEnceladus_reference_frame_witness`.
-/

public section

namespace Papers.arxiv_2603_07085

open PaperLib
open scoped Matrix

/-! ### 1. Right-handed orthonormal reference triads and the SCI frame -/

section ReferenceTriad

private lemma transpose_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Mᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hM ⊢
  exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hM.1, by simp [hM.2]⟩

private lemma mul_transpose_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    M * Mᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1

private lemma dotProduct_row_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    dotProduct (M i) (M j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hmul := congrFun (congrFun (mul_transpose_of_mem_SO3 hM) i) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hmul

private lemma transpose_mulVec_single (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    Mᵀ *ᵥ Pi.single i 1 = M i := by
  ext j
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A right-handed sequence $\{\mathbf{c}_1, \mathbf{c}_2, \mathbf{c}_3\}$ of three mutually
orthogonal unit vectors in $\mathbb{R}^3$. -/
@[ext]
structure ReferenceTriad where
  /-- First unit basis axis $\mathbf{c}_1$. -/
  c₁ : Fin 3 → ℝ
  /-- Second unit basis axis $\mathbf{c}_2$. -/
  c₂ : Fin 3 → ℝ
  /-- Third unit basis axis $\mathbf{c}_3$. -/
  c₃ : Fin 3 → ℝ
  /-- Unit Euclidean squared norm of $\mathbf{c}_1$. -/
  unit_c₁ : dotProduct c₁ c₁ = 1
  /-- Unit Euclidean squared norm of $\mathbf{c}_2$. -/
  unit_c₂ : dotProduct c₂ c₂ = 1
  /-- Unit Euclidean squared norm of $\mathbf{c}_3$. -/
  unit_c₃ : dotProduct c₃ c₃ = 1
  /-- Orthogonality of $\mathbf{c}_1$ and $\mathbf{c}_2$. -/
  ortho₁₂ : dotProduct c₁ c₂ = 0
  /-- Orthogonality of $\mathbf{c}_1$ and $\mathbf{c}_3$. -/
  ortho₁₃ : dotProduct c₁ c₃ = 0
  /-- Right-handed cross-product orientation $\mathbf{c}_1 \times \mathbf{c}_2 = \mathbf{c}_3$. -/
  right_handed : c₁ ⨯₃ c₂ = c₃

namespace ReferenceTriad

attribute [local simp, local grind =] unit_c₁ unit_c₂ unit_c₃ ortho₁₂ ortho₁₃

/-- Symmetric orthogonality $\mathbf{c}_2 \cdot \mathbf{c}_1 = 0$. -/
@[simp, grind =]
theorem ortho₂₁ (t : ReferenceTriad) : dotProduct t.c₂ t.c₁ = 0 := by
  rw [dotProduct_comm, t.ortho₁₂]

/-- Symmetric orthogonality $\mathbf{c}_3 \cdot \mathbf{c}_1 = 0$. -/
@[simp, grind =]
theorem ortho₃₁ (t : ReferenceTriad) : dotProduct t.c₃ t.c₁ = 0 := by
  rw [dotProduct_comm, t.ortho₁₃]

/-- Mutual orthogonality $\mathbf{c}_2 \cdot \mathbf{c}_3 = 0$, derived from right-handedness
$\mathbf{c}_3 = \mathbf{c}_1 \times \mathbf{c}_2$. -/
@[simp, grind =]
theorem ortho₂₃ (t : ReferenceTriad) : dotProduct t.c₂ t.c₃ = 0 := by
  rw [← t.right_handed]
  exact dot_cross_self t.c₁ t.c₂

/-- Symmetric orthogonality $\mathbf{c}_3 \cdot \mathbf{c}_2 = 0$. -/
@[simp, grind =]
theorem ortho₃₂ (t : ReferenceTriad) : dotProduct t.c₃ t.c₂ = 0 := by
  rw [dotProduct_comm, t.ortho₂₃]

/-- Cyclic cross-product identity $\mathbf{c}_2 \times \mathbf{c}_3 = \mathbf{c}_1$. -/
theorem c₂_cross_c₃ (t : ReferenceTriad) : t.c₂ ⨯₃ t.c₃ = t.c₁ := by
  rw [← t.right_handed, cross_cross_eq_smul_sub_smul', t.ortho₁₂, zero_smul, sub_zero,
    t.unit_c₂, one_smul]

/-- Cyclic cross-product identity $\mathbf{c}_3 \times \mathbf{c}_1 = \mathbf{c}_2$. -/
theorem c₃_cross_c₁ (t : ReferenceTriad) : t.c₃ ⨯₃ t.c₁ = t.c₂ := by
  rw [← t.right_handed, cross_cross_eq_smul_sub_smul, t.unit_c₁, one_smul, t.ortho₂₁,
    zero_smul, sub_zero]

/-- Scalar triple product $\mathbf{c}_1 \cdot (\mathbf{c}_2 \times \mathbf{c}_3) = 1$. -/
theorem triple_product (t : ReferenceTriad) : dotProduct t.c₁ (t.c₂ ⨯₃ t.c₃) = 1 := by
  rw [t.c₂_cross_c₃, t.unit_c₁]

/-- Direction-cosine matrix whose rows are the triad axes $\mathbf{c}_1, \mathbf{c}_2,
\mathbf{c}_3$. -/
@[expose]
def toMatrix (t : ReferenceTriad) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![t.c₁, t.c₂, t.c₃]

/-- Definitional characterization of `ReferenceTriad.toMatrix`. -/
theorem toMatrix_def (t : ReferenceTriad) :
    t.toMatrix = Matrix.of ![t.c₁, t.c₂, t.c₃] := rfl

@[simp, grind =]
theorem toMatrix_row_zero (t : ReferenceTriad) : t.toMatrix 0 = t.c₁ := rfl

@[simp, grind =]
theorem toMatrix_row_one (t : ReferenceTriad) : t.toMatrix 1 = t.c₂ := rfl

@[simp, grind =]
theorem toMatrix_row_two (t : ReferenceTriad) : t.toMatrix 2 = t.c₃ := rfl

/-- `ReferenceTriad.toMatrix` determines the triad uniquely. -/
theorem toMatrix_injective : Function.Injective toMatrix := by
  intro t₁ t₂ h
  have h0 : t₁.toMatrix 0 = t₂.toMatrix 0 := congrArg (fun M ↦ M 0) h
  have h1 : t₁.toMatrix 1 = t₂.toMatrix 1 := congrArg (fun M ↦ M 1) h
  have h2 : t₁.toMatrix 2 = t₂.toMatrix 2 := congrArg (fun M ↦ M 2) h
  ext i
  · exact congrFun h0 i
  · exact congrFun h1 i
  · exact congrFun h2 i

/-- Row-orthonormality identity $M M^\top = I_3$ for `t.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_mul_transpose (t : ReferenceTriad) : t.toMatrix * t.toMatrixᵀ = 1 := by
  ext i j
  have hdot : (t.toMatrix * t.toMatrixᵀ) i j = dotProduct (t.toMatrix i) (t.toMatrix j) := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hdot]
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `t.toMatrix` equals the scalar triple product
$\mathbf{c}_1 \cdot (\mathbf{c}_2 \times \mathbf{c}_3)$. -/
theorem det_toMatrix_eq_tripleProduct (t : ReferenceTriad) :
    t.toMatrix.det = dotProduct t.c₁ (t.c₂ ⨯₃ t.c₃) := by
  rw [Matrix.det_fin_three, Matrix.vec3_dotProduct, cross_apply]
  simp only [Fin.isValue, toMatrix_row_zero, toMatrix_row_one, toMatrix_row_two, Matrix.cons_val]
  ring

/-- Every right-handed orthonormal triad has unit determinant. -/
@[simp, grind =]
theorem det_toMatrix (t : ReferenceTriad) : t.toMatrix.det = 1 := by
  rw [t.det_toMatrix_eq_tripleProduct, t.triple_product]

/-- The direction-cosine matrix of any `ReferenceTriad` belongs to $\mathrm{SO}(3)$. -/
theorem toMatrix_mem_SO3 (t : ReferenceTriad) :
    t.toMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨t.toMatrix_mul_transpose, t.det_toMatrix⟩

/-- Column-orthonormality identity $M^\top M = I_3$ for `t.toMatrix`. -/
@[simp, grind =]
theorem transpose_mul_toMatrix (t : ReferenceTriad) : t.toMatrixᵀ * t.toMatrix = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp t.toMatrix_mem_SO3).1

/-- Construct a `ReferenceTriad` from the rows of any matrix $M \in \mathrm{SO}(3)$. -/
@[expose]
def ofSO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ReferenceTriad where
  c₁ := M 0
  c₂ := M 1
  c₃ := M 2
  unit_c₁ := by simpa using dotProduct_row_of_mem_SO3 hM 0 0
  unit_c₂ := by simpa using dotProduct_row_of_mem_SO3 hM 1 1
  unit_c₃ := by simpa using dotProduct_row_of_mem_SO3 hM 2 2
  ortho₁₂ := by simpa using dotProduct_row_of_mem_SO3 hM 0 1
  ortho₁₃ := by simpa using dotProduct_row_of_mem_SO3 hM 0 2
  right_handed := by
    rw [← transpose_mulVec_single M 0, ← transpose_mulVec_single M 1,
      ← transpose_mulVec_single M 2,
      ← Dynamics.mulVec_cross_of_mem_SO3 (transpose_mem_SO3 hM)]
    congr 1
    ext j
    fin_cases j <;> simp [cross_apply]

@[simp, grind =]
theorem ofSO3_c₁ {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (ofSO3 hM).c₁ = M 0 := rfl

@[simp, grind =]
theorem ofSO3_c₂ {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (ofSO3 hM).c₂ = M 1 := rfl

@[simp, grind =]
theorem ofSO3_c₃ {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (ofSO3 hM).c₃ = M 2 := rfl

/-- Converting an $\mathrm{SO}(3)$ matrix to a `ReferenceTriad` and back recovers $M$. -/
@[simp, grind =]
theorem toMatrix_ofSO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (ofSO3 hM).toMatrix = M := by
  ext i j
  fin_cases i <;> rfl

/-- Converting a `ReferenceTriad` to $\mathrm{SO}(3)$ and back recovers the triad. -/
@[simp, grind =]
theorem ofSO3_toMatrix (t : ReferenceTriad) :
    ofSO3 t.toMatrix_mem_SO3 = t := by
  apply toMatrix_injective
  rw [toMatrix_ofSO3]

end ReferenceTriad

/-- Canonical Saturn-Centered Inertial (SCI) reference triad $\mathcal{N}_S$ with $\mathbf{c}_1^S$
along the J2000 Enceladus ascending node on Saturn's equatorial plane, $\mathbf{c}_3^S$ along
Saturn's rotation axis, and $\mathbf{c}_2^S = \mathbf{c}_3^S \times \mathbf{c}_1^S$. -/
@[expose]
def sciTriad : ReferenceTriad where
  c₁ := Pi.single 0 1
  c₂ := Pi.single 1 1
  c₃ := Pi.single 2 1
  unit_c₁ := by simp [dotProduct, Fin.sum_univ_three]
  unit_c₂ := by simp [dotProduct, Fin.sum_univ_three]
  unit_c₃ := by simp [dotProduct, Fin.sum_univ_three]
  ortho₁₂ := by simp [dotProduct, Fin.sum_univ_three]
  ortho₁₃ := by simp [dotProduct, Fin.sum_univ_three]
  right_handed := by
    ext i
    fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem sciTriad_c₁ : sciTriad.c₁ = Pi.single 0 1 := rfl

@[simp, grind =]
theorem sciTriad_c₂ : sciTriad.c₂ = Pi.single 1 1 := rfl

@[simp, grind =]
theorem sciTriad_c₃ : sciTriad.c₃ = Pi.single 2 1 := rfl

/-- The SCI direction-cosine matrix in SCI coordinates is the $3 \times 3$ identity matrix. -/
@[simp, grind =]
theorem sciTriad_toMatrix : sciTriad.toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In the SCI triad $\mathcal{N}_S$, $\mathbf{c}_2^S = \mathbf{c}_3^S \times \mathbf{c}_1^S$
completes the right-handed basis from Saturn's spin axis and the J2000 node line. -/
theorem sciTriad_c₃_cross_c₁ : sciTriad.c₃ ⨯₃ sciTriad.c₁ = sciTriad.c₂ :=
  sciTriad.c₃_cross_c₁

end ReferenceTriad

/-! ### 2. Barycentric inertial ($\mathcal{N}_B$) and synodic ($\mathcal{R}_{\mathrm{SYN}}$) -/

section BarycentricAndSynodic

private lemma norm_toLp_mulVec_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Dynamics.sum_sq_mulVec_of_mem_SO3 hM v.ofLp

private lemma inner_toLp_mulVec_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (WithLp.toLp 2 (M *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 (M *ᵥ v.ofLp)) = inner ℝ u v := by
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [star_trivial] using Dynamics.dotProduct_mulVec_of_mem_SO3 hM v.ofLp u.ofLp

/-- Position of the Saturn–moon barycenter $O_B$ given primary mass `m₁` at `r_S` and moon mass
`m₂` at `r_M`. -/
@[expose]
noncomputable def barycenterPos (m₁ m₂ : ℝ) (r_S r_M : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (m₁ / (m₁ + m₂)) • r_S + (m₂ / (m₁ + m₂)) • r_M

/-- Definitional characterization of `Papers.arxiv_2603_07085.barycenterPos`. -/
theorem barycenterPos_def (m₁ m₂ : ℝ) (r_S r_M : EuclideanSpace ℝ (Fin 3)) :
    barycenterPos m₁ m₂ r_S r_M = (m₁ / (m₁ + m₂)) • r_S + (m₂ / (m₁ + m₂)) • r_M := rfl

/-- Weighted center-of-mass balance around $O_B$:
$m_1(\mathbf{r}_S - \mathbf{r}_{O_B}) + m_2(\mathbf{r}_M - \mathbf{r}_{O_B}) = \mathbf{0}$
whenever $m_1 + m_2 > 0$. -/
theorem barycenterPos_mass_balance {m₁ m₂ : ℝ} (hm : 0 < m₁ + m₂)
    (r_S r_M : EuclideanSpace ℝ (Fin 3)) :
    m₁ • (r_S - barycenterPos m₁ m₂ r_S r_M) + m₂ • (r_M - barycenterPos m₁ m₂ r_S r_M) = 0 := by
  have hne : m₁ + m₂ ≠ 0 := hm.ne'
  ext i
  simp only [barycenterPos_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  field_simp
  ring

/-- In Saturn-centered coordinates ($O_S = \mathbf{0}$), the barycenter $O_B$ lies at
$\mu\,\mathbf{r}_M$ with mass ratio $\mu = m_2 / (m_1 + m_2)$. -/
@[simp, grind =]
theorem barycenterPos_zero_left (m₁ m₂ : ℝ) (r_M : EuclideanSpace ℝ (Fin 3)) :
    barycenterPos m₁ m₂ 0 r_M = (m₂ / (m₁ + m₂)) • r_M := by
  rw [barycenterPos_def, smul_zero, zero_add]

/-- Displacement vector from the barycenter $O_B$ to Saturn ($O_S = \mathbf{0}$):
$\mathbf{0} - \mathbf{r}_{O_B} = -(m_2 / (m_1 + m_2))\,\mathbf{r}_M$. -/
theorem saturnOffset_from_barycenter (m₁ m₂ : ℝ) (r_M : EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)) - barycenterPos m₁ m₂ 0 r_M = -(m₂ / (m₁ + m₂)) • r_M := by
  rw [zero_sub, barycenterPos_zero_left, neg_smul]

/-- Euclidean distance between $O_B$ and Saturn ($O_S = \mathbf{0}$) for nonnegative masses:
$\|\mathbf{r}_{O_B}\| = \mu\,\|\mathbf{r}_M\|$. -/
theorem norm_barycenterPos_zero_left {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (r_M : EuclideanSpace ℝ (Fin 3)) :
    ‖barycenterPos m₁ m₂ 0 r_M‖ = (m₂ / (m₁ + m₂)) * ‖r_M‖ := by
  have hμ : 0 ≤ m₂ / (m₁ + m₂) := div_nonneg hm₂ (add_nonneg hm₁ hm₂)
  rw [barycenterPos_zero_left, norm_smul, Real.norm_of_nonneg hμ]

/-- Norm of the separation vector from $O_B$ to Saturn ($O_S = \mathbf{0}$) for nonnegative masses:
$\|\mathbf{0} - \mathbf{r}_{O_B}\| = \mu\,\|\mathbf{r}_M\|$. -/
theorem norm_saturnOffset_from_barycenter {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (r_M : EuclideanSpace ℝ (Fin 3)) :
    ‖(0 : EuclideanSpace ℝ (Fin 3)) - barycenterPos m₁ m₂ 0 r_M‖ =
      (m₂ / (m₁ + m₂)) * ‖r_M‖ := by
  rw [zero_sub, norm_neg, norm_barycenterPos_zero_left hm₁ hm₂]

/-- Rotating synodic triad $\{\mathbf{i}(t), \mathbf{j}(t), \mathbf{k}(t)\}$ of
$\mathcal{R}_{\mathrm{SYN}}$ expressed in barycentric inertial coordinates $\mathcal{N}_B$,
induced by $\mathbf{R}_{\mathcal{R}_{\mathrm{SYN}} \leftarrow \mathcal{N}_B}(t) =
\mathbf{R}_3(\omega(t - t_0))$. -/
@[expose]
noncomputable def synodicTriad (ω t₀ t : ℝ) : ReferenceTriad :=
  ReferenceTriad.ofSO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t)

/-- Definitional characterization of `Papers.arxiv_2603_07085.synodicTriad`. -/
theorem synodicTriad_def (ω t₀ t : ℝ) :
    synodicTriad ω t₀ t = ReferenceTriad.ofSO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t) := rfl

/-- The direction-cosine matrix of `synodicTriad ω t₀ t` is `Dynamics.synodicRot ω t₀ t`. -/
@[simp, grind =]
theorem toMatrix_synodicTriad (ω t₀ t : ℝ) :
    (synodicTriad ω t₀ t).toMatrix = Dynamics.synodicRot ω t₀ t :=
  ReferenceTriad.toMatrix_ofSO3 _

/-- At the reference epoch $t_0$, the synodic triad coincides with the inertial canonical triad. -/
@[simp, grind =]
theorem synodicTriad_at_epoch (ω t₀ : ℝ) : synodicTriad ω t₀ t₀ = sciTriad := by
  apply ReferenceTriad.toMatrix_injective
  rw [toMatrix_synodicTriad, Dynamics.synodicRot_at_epoch, sciTriad_toMatrix]

/-- Explicit inertial expression for the first synodic unit vector $\mathbf{i}(t)$. -/
theorem synodicTriad_c₁ (ω t₀ t : ℝ) :
    (synodicTriad ω t₀ t).c₁ = ![Real.cos (ω * (t - t₀)), Real.sin (ω * (t - t₀)), 0] := by
  rw [synodicTriad_def, ReferenceTriad.ofSO3_c₁]
  ext j
  fin_cases j <;> simp

/-- Explicit inertial expression for the second synodic unit vector $\mathbf{j}(t)$. -/
theorem synodicTriad_c₂ (ω t₀ t : ℝ) :
    (synodicTriad ω t₀ t).c₂ = ![-Real.sin (ω * (t - t₀)), Real.cos (ω * (t - t₀)), 0] := by
  rw [synodicTriad_def, ReferenceTriad.ofSO3_c₂]
  ext j
  fin_cases j <;> simp

/-- The third synodic unit vector $\mathbf{k}(t)$ is invariant and aligned with the orbital
angular-momentum axis $\mathbf{c}_3^B$ for all $t$. -/
@[simp, grind =]
theorem synodicTriad_c₃ (ω t₀ t : ℝ) : (synodicTriad ω t₀ t).c₃ = Pi.single 2 1 := by
  rw [synodicTriad_def, ReferenceTriad.ofSO3_c₃]
  ext j
  fin_cases j <;> simp

/-- Transition composition law for the synodic rotation matrix across intermediate epoch $t_1$:
$\mathbf{R}_{\mathrm{syn}}(t) = \mathbf{R}_3(\omega(t - t_1))\,\mathbf{R}_{\mathrm{syn}}(t_1)$. -/
theorem synodicRot_comp (ω t₀ t₁ t : ℝ) :
    Dynamics.synodicRot ω t₀ t = Dynamics.rotZ (ω * (t - t₁)) * Dynamics.synodicRot ω t₀ t₁ := by
  rw [Dynamics.synodicRot_def, Dynamics.synodicRot_def, ← Dynamics.rotZ_add]
  congr 1
  ring

/-- Coordinate transformation from the barycentric inertial frame $\mathcal{N}_B$ to the rotating
synodic frame $\mathcal{R}_{\mathrm{SYN}}$ on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def barycentricToSynodic (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Dynamics.synodicRot ω t₀ t *ᵥ r.ofLp)

/-- Definitional characterization of `Papers.arxiv_2603_07085.barycentricToSynodic`. -/
theorem barycentricToSynodic_def (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    barycentricToSynodic ω t₀ t r = WithLp.toLp 2 (Dynamics.synodicRot ω t₀ t *ᵥ r.ofLp) := rfl

/-- Coordinate transformation from the rotating synodic frame $\mathcal{R}_{\mathrm{SYN}}$ back to
the barycentric inertial frame $\mathcal{N}_B$ on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def synodicToBarycentric (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((Dynamics.synodicRot ω t₀ t)ᵀ *ᵥ r.ofLp)

/-- Definitional characterization of `Papers.arxiv_2603_07085.synodicToBarycentric`. -/
theorem synodicToBarycentric_def (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    synodicToBarycentric ω t₀ t r = WithLp.toLp 2 ((Dynamics.synodicRot ω t₀ t)ᵀ *ᵥ r.ofLp) := rfl

/-- Transforming from $\mathcal{R}_{\mathrm{SYN}}$ to $\mathcal{N}_B$ and back to
$\mathcal{R}_{\mathrm{SYN}}$ recovers the original vector. -/
@[simp, grind =]
theorem barycentricToSynodic_synodicToBarycentric (ω t₀ t : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    barycentricToSynodic ω t₀ t (synodicToBarycentric ω t₀ t r) = r := by
  rw [barycentricToSynodic_def, synodicToBarycentric_def, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Dynamics.synodicRot_mul_transpose_self, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

/-- Transforming from $\mathcal{N}_B$ to $\mathcal{R}_{\mathrm{SYN}}$ and back to
$\mathcal{N}_B$ recovers the original vector. -/
@[simp, grind =]
theorem synodicToBarycentric_barycentricToSynodic (ω t₀ t : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    synodicToBarycentric ω t₀ t (barycentricToSynodic ω t₀ t r) = r := by
  rw [synodicToBarycentric_def, barycentricToSynodic_def, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Dynamics.synodicRot_transpose_mul_self, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

/-- `barycentricToSynodic` preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_barycentricToSynodic (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    ‖barycentricToSynodic ω t₀ t r‖ = ‖r‖ :=
  norm_toLp_mulVec_of_mem_SO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t) r

/-- `synodicToBarycentric` preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_synodicToBarycentric (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    ‖synodicToBarycentric ω t₀ t r‖ = ‖r‖ :=
  norm_toLp_mulVec_of_mem_SO3 (transpose_mem_SO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t)) r

/-- Bundled linear isometric equivalence from $\mathcal{N}_B$ to $\mathcal{R}_{\mathrm{SYN}}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def synodicLinearIsometryEquiv (ω t₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := barycentricToSynodic ω t₀ t
  map_add' x y := by
    ext i
    simp [barycentricToSynodic_def, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [barycentricToSynodic_def, Matrix.mulVec_smul]
  invFun := synodicToBarycentric ω t₀ t
  left_inv := synodicToBarycentric_barycentricToSynodic ω t₀ t
  right_inv := barycentricToSynodic_synodicToBarycentric ω t₀ t
  norm_map' := norm_barycentricToSynodic ω t₀ t

@[simp, grind =]
theorem synodicLinearIsometryEquiv_apply (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    synodicLinearIsometryEquiv ω t₀ t r = barycentricToSynodic ω t₀ t r := rfl

@[simp, grind =]
theorem synodicLinearIsometryEquiv_symm_apply (ω t₀ t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (synodicLinearIsometryEquiv ω t₀ t).symm r = synodicToBarycentric ω t₀ t r := rfl

/-- `barycentricToSynodic` preserves the Euclidean inner product. -/
@[simp, grind =]
theorem inner_barycentricToSynodic (ω t₀ t : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (barycentricToSynodic ω t₀ t u) (barycentricToSynodic ω t₀ t v) = inner ℝ u v :=
  inner_toLp_mulVec_of_mem_SO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t) u v

/-- `synodicToBarycentric` preserves the Euclidean inner product. -/
@[simp, grind =]
theorem inner_synodicToBarycentric (ω t₀ t : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (synodicToBarycentric ω t₀ t u) (synodicToBarycentric ω t₀ t v) = inner ℝ u v :=
  inner_toLp_mulVec_of_mem_SO3 (transpose_mem_SO3 (Dynamics.synodicRot_mem_SO3 ω t₀ t)) u v

/-- At the reference epoch $t_0$, `barycentricToSynodic` acts as the identity. -/
@[simp, grind =]
theorem barycentricToSynodic_at_epoch (ω t₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    barycentricToSynodic ω t₀ t₀ r = r := by
  rw [barycentricToSynodic_def, Dynamics.synodicRot_at_epoch, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- At the reference epoch $t_0$, `synodicToBarycentric` acts as the identity. -/
@[simp, grind =]
theorem synodicToBarycentric_at_epoch (ω t₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    synodicToBarycentric ω t₀ t₀ r = r := by
  rw [synodicToBarycentric_def, Dynamics.synodicRot_at_epoch, Matrix.transpose_one,
    Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Continuous-time velocity transport from $\mathcal{R}_{\mathrm{SYN}}$ to $\mathcal{N}_B$ on
`EuclideanSpace ℝ (Fin 3)`: if `r_syn` has derivative `v_syn` at time `t`, then
`s ↦ synodicToBarycentric ω t₀ s (r_syn s)` has derivative `synodicToBarycentric ω t₀ t` applied
to `WithLp.toLp 2 (Dynamics.coriolisVelocity ω (r_syn t).ofLp v_syn.ofLp)`. -/
theorem hasDerivAt_synodicToBarycentric (ω t₀ : ℝ)
    {r_syn : ℝ → EuclideanSpace ℝ (Fin 3)} {v_syn : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r_syn v_syn t) :
    HasDerivAt (fun s ↦ synodicToBarycentric ω t₀ s (r_syn s))
      (synodicToBarycentric ω t₀ t
        (WithLp.toLp 2 (Dynamics.coriolisVelocity ω (r_syn t).ofLp v_syn.ofLp))) t := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hr_ofLp : HasDerivAt (fun s ↦ (r_syn s).ofLp) v_syn.ofLp t :=
    HasFDerivAt.comp_hasDerivAt t e.toContinuousLinearMap.hasFDerivAt hr
  have hinert := Dynamics.hasDerivAt_inertialPos_of_synodic ω t₀ hr_ofLp
  exact HasFDerivAt.comp_hasDerivAt t e.symm.toContinuousLinearMap.hasFDerivAt hinert

/-- Continuous-time Coriolis–centrifugal acceleration transport from $\mathcal{R}_{\mathrm{SYN}}$
to $\mathcal{N}_B$ on `EuclideanSpace ℝ (Fin 3)` directly on the second derivative of inertial
position. -/
theorem hasDerivAt_deriv_synodicToBarycentric (ω t₀ : ℝ)
    {r_syn v_syn : ℝ → EuclideanSpace ℝ (Fin 3)} {a_syn : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ s : ℝ, HasDerivAt r_syn (v_syn s) s) (hv : HasDerivAt v_syn a_syn t) :
    HasDerivAt (deriv fun s ↦ synodicToBarycentric ω t₀ s (r_syn s))
      (synodicToBarycentric ω t₀ t
        (WithLp.toLp 2 (Dynamics.coriolisAccel ω (r_syn t).ofLp (v_syn t).ofLp a_syn.ofLp))) t := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hr_ofLp : ∀ s : ℝ, HasDerivAt (fun τ ↦ (r_syn τ).ofLp) (v_syn s).ofLp s :=
    fun s ↦ HasFDerivAt.comp_hasDerivAt s e.toContinuousLinearMap.hasFDerivAt (hr s)
  have hv_ofLp : HasDerivAt (fun s ↦ (v_syn s).ofLp) a_syn.ofLp t :=
    HasFDerivAt.comp_hasDerivAt t e.toContinuousLinearMap.hasFDerivAt hv
  have hacc_raw := Dynamics.hasDerivAt_deriv_inertialPos_of_synodic ω t₀ hr_ofLp hv_ofLp
  have hderiv_eq :
      (deriv fun s ↦ synodicToBarycentric ω t₀ s (r_syn s)) =
        fun s ↦ e.symm (deriv (fun τ ↦ (Dynamics.synodicRot ω t₀ τ)ᵀ *ᵥ (r_syn τ).ofLp) s) := by
    ext s i
    rw [(hasDerivAt_synodicToBarycentric ω t₀ (hr s)).deriv,
      (Dynamics.hasDerivAt_inertialPos_of_synodic ω t₀ (hr_ofLp s)).deriv]
    rfl
  rw [hderiv_eq]
  exact HasFDerivAt.comp_hasDerivAt t e.symm.toContinuousLinearMap.hasFDerivAt hacc_raw

end BarycentricAndSynodic

/-! ### 3. Spacecraft-centered Radial–Transverse–Normal ($\mathcal{R}_{\mathrm{RSW}}$) frame -/

section RSWFrame

/-- Right-handed orthonormal triad $\{\mathbf{u}_r, \mathbf{u}_\theta, \mathbf{u}_h\}$ of the
spacecraft-centered Radial–Transverse–Normal ($\mathcal{R}_{\mathrm{RSW}}$) frame expressed in SCI
coordinates, parameterized by longitude of the ascending node $\Omega$, inclination $i$, and
argument of latitude $\theta_t$. -/
@[expose]
noncomputable def rswTriad (Ω inc θt : ℝ) : ReferenceTriad where
  c₁ := Dynamics.rswRadial Ω inc θt
  c₂ := Dynamics.rswTransverse Ω inc θt
  c₃ := Dynamics.rswNormal Ω inc θt
  unit_c₁ := Dynamics.dotProduct_rswRadial_self Ω inc θt
  unit_c₂ := Dynamics.dotProduct_rswTransverse_self Ω inc θt
  unit_c₃ := Dynamics.dotProduct_rswNormal_self Ω inc θt
  ortho₁₂ := Dynamics.dotProduct_rswRadial_rswTransverse Ω inc θt
  ortho₁₃ := Dynamics.dotProduct_rswRadial_rswNormal Ω inc θt
  right_handed := Dynamics.rswRadial_cross_rswTransverse Ω inc θt

@[simp, grind =]
theorem rswTriad_c₁ (Ω inc θt : ℝ) : (rswTriad Ω inc θt).c₁ = Dynamics.rswRadial Ω inc θt := rfl

@[simp, grind =]
theorem rswTriad_c₂ (Ω inc θt : ℝ) :
    (rswTriad Ω inc θt).c₂ = Dynamics.rswTransverse Ω inc θt := rfl

@[simp, grind =]
theorem rswTriad_c₃ (Ω inc θt : ℝ) : (rswTriad Ω inc θt).c₃ = Dynamics.rswNormal Ω inc θt := rfl

/-- The $3\text{-}1\text{-}3$ Euler matrix
$\mathbf{R}_3(\theta_t)\mathbf{R}_1(i)\mathbf{R}_3(\Omega)$ has rows equal to the RSW unit vectors
$\{\mathbf{u}_r, \mathbf{u}_\theta, \mathbf{u}_h\}$. -/
@[simp, grind =]
theorem toMatrix_rswTriad (Ω inc θt : ℝ) :
    (rswTriad Ω inc θt).toMatrix = Dynamics.rswRot Ω inc θt := by
  ext i j
  fin_cases i <;>
    simp [Dynamics.rswRadial_def, Dynamics.rswTransverse_def, Dynamics.rswNormal_def]

/-- For zero Euler angles ($\Omega = 0$, $i = 0$, $\theta_t = 0$), the RSW triad coincides with
the SCI triad $\mathcal{N}_S$. -/
@[simp, grind =]
theorem rswTriad_zero : rswTriad 0 0 0 = sciTriad := by
  apply ReferenceTriad.toMatrix_injective
  rw [toMatrix_rswTriad, Dynamics.rswRot_def, Dynamics.rotZ_zero, Dynamics.rotX_zero,
    mul_one, mul_one, sciTriad_toMatrix]

/-- Coordinate transformation from the SCI frame $\mathcal{N}_S$ to the spacecraft-centered RSW
frame $\mathcal{R}_{\mathrm{RSW}}$ via
$\mathbf{R}_3(\theta_t)\mathbf{R}_1(i)\mathbf{R}_3(\Omega)$. -/
@[expose]
noncomputable def sciToRSW (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Dynamics.rswRot Ω inc θt *ᵥ v.ofLp)

/-- Definitional characterization of `Papers.arxiv_2603_07085.sciToRSW`. -/
theorem sciToRSW_def (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sciToRSW Ω inc θt v = WithLp.toLp 2 (Dynamics.rswRot Ω inc θt *ᵥ v.ofLp) := rfl

/-- Coordinate transformation from the spacecraft-centered RSW frame $\mathcal{R}_{\mathrm{RSW}}$
to the SCI frame $\mathcal{N}_S$. -/
@[expose]
noncomputable def rswToSCI (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((Dynamics.rswRot Ω inc θt)ᵀ *ᵥ v.ofLp)

/-- Definitional characterization of `Papers.arxiv_2603_07085.rswToSCI`. -/
theorem rswToSCI_def (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rswToSCI Ω inc θt v = WithLp.toLp 2 ((Dynamics.rswRot Ω inc θt)ᵀ *ᵥ v.ofLp) := rfl

/-- Transforming from $\mathcal{R}_{\mathrm{RSW}}$ to $\mathcal{N}_S$ and back to
$\mathcal{R}_{\mathrm{RSW}}$ recovers the original vector. -/
@[simp, grind =]
theorem sciToRSW_rswToSCI (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sciToRSW Ω inc θt (rswToSCI Ω inc θt v) = v := by
  rw [sciToRSW_def, rswToSCI_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Dynamics.rswRot_mul_transpose_self, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Transforming from $\mathcal{N}_S$ to $\mathcal{R}_{\mathrm{RSW}}$ and back to
$\mathcal{N}_S$ recovers the original vector. -/
@[simp, grind =]
theorem rswToSCI_sciToRSW (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rswToSCI Ω inc θt (sciToRSW Ω inc θt v) = v := by
  rw [rswToSCI_def, sciToRSW_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Dynamics.rswRot_transpose_mul_self, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- `sciToRSW` preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_sciToRSW (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖sciToRSW Ω inc θt v‖ = ‖v‖ :=
  norm_toLp_mulVec_of_mem_SO3 (Dynamics.rswRot_mem_SO3 Ω inc θt) v

/-- `rswToSCI` preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_rswToSCI (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rswToSCI Ω inc θt v‖ = ‖v‖ :=
  norm_toLp_mulVec_of_mem_SO3 (transpose_mem_SO3 (Dynamics.rswRot_mem_SO3 Ω inc θt)) v

/-- Bundled linear isometric equivalence from $\mathcal{N}_S$ to $\mathcal{R}_{\mathrm{RSW}}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def rswLinearIsometryEquiv (Ω inc θt : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := sciToRSW Ω inc θt
  map_add' x y := by
    ext i
    simp [sciToRSW_def, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [sciToRSW_def, Matrix.mulVec_smul]
  invFun := rswToSCI Ω inc θt
  left_inv := rswToSCI_sciToRSW Ω inc θt
  right_inv := sciToRSW_rswToSCI Ω inc θt
  norm_map' := norm_sciToRSW Ω inc θt

@[simp, grind =]
theorem rswLinearIsometryEquiv_apply (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rswLinearIsometryEquiv Ω inc θt v = sciToRSW Ω inc θt v := rfl

@[simp, grind =]
theorem rswLinearIsometryEquiv_symm_apply (Ω inc θt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (rswLinearIsometryEquiv Ω inc θt).symm v = rswToSCI Ω inc θt v := rfl

/-- `sciToRSW` preserves the Euclidean inner product. -/
@[simp, grind =]
theorem inner_sciToRSW (Ω inc θt : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (sciToRSW Ω inc θt u) (sciToRSW Ω inc θt v) = inner ℝ u v :=
  inner_toLp_mulVec_of_mem_SO3 (Dynamics.rswRot_mem_SO3 Ω inc θt) u v

/-- `rswToSCI` preserves the Euclidean inner product. -/
@[simp, grind =]
theorem inner_rswToSCI (Ω inc θt : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (rswToSCI Ω inc θt u) (rswToSCI Ω inc θt v) = inner ℝ u v :=
  inner_toLp_mulVec_of_mem_SO3 (transpose_mem_SO3 (Dynamics.rswRot_mem_SO3 Ω inc θt)) u v

/-- `rswToSCI` maps the first RSW coordinate basis vector to the radial unit vector
$\mathbf{u}_r$. -/
@[simp, grind =]
theorem rswToSCI_single_zero (Ω inc θt : ℝ) :
    rswToSCI Ω inc θt (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt) := by
  rw [rswToSCI_def, Dynamics.rswRadial_def, PiLp.ofLp_single]

/-- `rswToSCI` maps the second RSW coordinate basis vector to the transverse unit vector
$\mathbf{u}_\theta$. -/
@[simp, grind =]
theorem rswToSCI_single_one (Ω inc θt : ℝ) :
    rswToSCI Ω inc θt (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 (Dynamics.rswTransverse Ω inc θt) := by
  rw [rswToSCI_def, Dynamics.rswTransverse_def, PiLp.ofLp_single]

/-- `rswToSCI` maps the third RSW coordinate basis vector to the orbit-normal unit vector
$\mathbf{u}_h$. -/
@[simp, grind =]
theorem rswToSCI_single_two (Ω inc θt : ℝ) :
    rswToSCI Ω inc θt (EuclideanSpace.single 2 1) =
      WithLp.toLp 2 (Dynamics.rswNormal Ω inc θt) := by
  rw [rswToSCI_def, Dynamics.rswNormal_def, PiLp.ofLp_single]

@[simp, grind =]
theorem sciToRSW_rswRadial (Ω inc θt : ℝ) :
    sciToRSW Ω inc θt (WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt)) =
      EuclideanSpace.single 0 1 := by
  rw [← rswToSCI_single_zero, sciToRSW_rswToSCI]

@[simp, grind =]
theorem sciToRSW_rswTransverse (Ω inc θt : ℝ) :
    sciToRSW Ω inc θt (WithLp.toLp 2 (Dynamics.rswTransverse Ω inc θt)) =
      EuclideanSpace.single 1 1 := by
  rw [← rswToSCI_single_one, sciToRSW_rswToSCI]

@[simp, grind =]
theorem sciToRSW_rswNormal (Ω inc θt : ℝ) :
    sciToRSW Ω inc θt (WithLp.toLp 2 (Dynamics.rswNormal Ω inc θt)) =
      EuclideanSpace.single 2 1 := by
  rw [← rswToSCI_single_two, sciToRSW_rswToSCI]

@[simp, grind =]
theorem norm_toLp_rswRadial (Ω inc θt : ℝ) :
    ‖(WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← rswToSCI_single_zero, norm_rswToSCI]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0

@[simp, grind =]
theorem norm_toLp_rswTransverse (Ω inc θt : ℝ) :
    ‖(WithLp.toLp 2 (Dynamics.rswTransverse Ω inc θt) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← rswToSCI_single_one, norm_rswToSCI]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 1

@[simp, grind =]
theorem norm_toLp_rswNormal (Ω inc θt : ℝ) :
    ‖(WithLp.toLp 2 (Dynamics.rswNormal Ω inc θt) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← rswToSCI_single_two, norm_rswToSCI]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 2

/-- Radial alignment in the RSW frame: for a spacecraft at position
$\mathbf{r} = r_{\mathrm{mag}}\,\mathbf{u}_r$ with $r_{\mathrm{mag}} > 0$, normalizing $\mathbf{r}$
recovers $\mathbf{u}_r$. -/
theorem rswRadial_eq_inv_norm_smul {Ω inc θt r_mag : ℝ} (hr : 0 < r_mag) :
    let u_r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt)
    let r : EuclideanSpace ℝ (Fin 3) := r_mag • u_r
    (1 / ‖r‖) • r = u_r := by
  intro u_r r
  have hnorm : ‖r‖ = r_mag := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_toLp_rswRadial, mul_one]
  rw [hnorm, smul_smul, one_div_mul_cancel hr.ne', one_smul]

/-- Specific orbital angular momentum identity in the RSW frame: for position
$\mathbf{r} = r_{\mathrm{mag}}\,\mathbf{u}_r$ and planar orbital velocity
$\mathbf{v} = v_r\,\mathbf{u}_r + v_\theta\,\mathbf{u}_\theta$, the cross product satisfies
$\mathbf{r} \times \mathbf{v} = (r_{\mathrm{mag}}\,v_\theta)\,\mathbf{u}_h$. -/
theorem rsw_cross_pos_vel (Ω inc θt r_mag v_r v_θ : ℝ) :
    let u_r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt)
    let u_θ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswTransverse Ω inc θt)
    let u_h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswNormal Ω inc θt)
    let r : EuclideanSpace ℝ (Fin 3) := r_mag • u_r
    let v : EuclideanSpace ℝ (Fin 3) := v_r • u_r + v_θ • u_θ
    (WithLp.toLp 2 (r.ofLp ⨯₃ v.ofLp) : EuclideanSpace ℝ (Fin 3)) = (r_mag * v_θ) • u_h := by
  intro u_r u_θ u_h r v
  have hcross : r.ofLp ⨯₃ v.ofLp = (r_mag * v_θ) • Dynamics.rswNormal Ω inc θt := by
    change (r_mag • Dynamics.rswRadial Ω inc θt) ⨯₃
        (v_r • Dynamics.rswRadial Ω inc θt + v_θ • Dynamics.rswTransverse Ω inc θt) = _
    rw [map_add, LinearMap.map_smul, LinearMap.map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, cross_self, smul_zero, smul_zero, zero_add,
      Dynamics.rswRadial_cross_rswTransverse, smul_smul, mul_comm v_θ r_mag]
  ext i
  exact congrFun hcross i

/-- Orbit-normal alignment in the RSW frame: for $\mathbf{r} = r_{\mathrm{mag}}\,\mathbf{u}_r$
($r_{\mathrm{mag}} > 0$) and $\mathbf{v} = v_r\,\mathbf{u}_r + v_\theta\,\mathbf{u}_\theta$
($v_\theta > 0$), normalizing $\mathbf{r} \times \mathbf{v}$ by $r_{\mathrm{mag}}\,v_\theta$
(which equals $\|\mathbf{r} \times \mathbf{v}\|$) recovers $\mathbf{u}_h$. -/
theorem rswNormal_eq_inv_smul_cross {Ω inc θt r_mag v_r v_θ : ℝ}
    (hr : 0 < r_mag) (hv : 0 < v_θ) :
    let u_r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswRadial Ω inc θt)
    let u_θ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswTransverse Ω inc θt)
    let u_h : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Dynamics.rswNormal Ω inc θt)
    let r : EuclideanSpace ℝ (Fin 3) := r_mag • u_r
    let v : EuclideanSpace ℝ (Fin 3) := v_r • u_r + v_θ • u_θ
    let h_vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (r.ofLp ⨯₃ v.ofLp)
    ‖h_vec‖ = r_mag * v_θ ∧ (1 / (r_mag * v_θ)) • h_vec = u_h := by
  intro u_r u_θ u_h r v h_vec
  have hprod : 0 < r_mag * v_θ := mul_pos hr hv
  have hh : h_vec = (r_mag * v_θ) • u_h := rsw_cross_pos_vel Ω inc θt r_mag v_r v_θ
  refine ⟨?_, ?_⟩
  · rw [hh, norm_smul, Real.norm_of_nonneg hprod.le, norm_toLp_rswNormal, mul_one]
  · rw [hh, smul_smul, one_div_mul_cancel hprod.ne', one_smul]

end RSWFrame

/-! ### 4. Concrete Saturn–Enceladus reference-frame witness (Table 1) -/

section SaturnEnceladusWitness

/-- Mass of Saturn $m_1 = 568.32 \times 10^{24}\,\mathrm{kg}$ from Table 1. -/
@[expose]
def saturnMassKg : ℝ := 568.32 * 10 ^ 24

/-- Definitional characterization of `Papers.arxiv_2603_07085.saturnMassKg`. -/
theorem saturnMassKg_def : saturnMassKg = 568.32 * 10 ^ 24 := rfl

/-- Equatorial radius of Saturn $R_S = 60268\,\mathrm{km}$ from Table 1. -/
@[expose]
def saturnRadiusKm : ℝ := 60268

/-- Definitional characterization of `Papers.arxiv_2603_07085.saturnRadiusKm`. -/
theorem saturnRadiusKm_def : saturnRadiusKm = 60268 := rfl

/-- Mass of Enceladus $m_2 = 1.0805 \times 10^{20}\,\mathrm{kg}$ from Table 1. -/
@[expose]
def enceladusMassKg : ℝ := 1.0805 * 10 ^ 20

/-- Definitional characterization of `Papers.arxiv_2603_07085.enceladusMassKg`. -/
theorem enceladusMassKg_def : enceladusMassKg = 1.0805 * 10 ^ 20 := rfl

/-- Mean orbital radius of Enceladus $d = 238.02 \times 10^3\,\mathrm{km}$ from Table 1. -/
@[expose]
def enceladusOrbitalRadiusKm : ℝ := 238.02 * 10 ^ 3

/-- Definitional characterization of `Papers.arxiv_2603_07085.enceladusOrbitalRadiusKm`. -/
theorem enceladusOrbitalRadiusKm_def : enceladusOrbitalRadiusKm = 238.02 * 10 ^ 3 := rfl

/-- Orbital inclination of Enceladus $i = 0.01^\circ$ in radians from Table 1. -/
@[expose]
noncomputable def enceladusInclination : ℝ := 0.01 * (Real.pi / 180)

/-- Definitional characterization of `Papers.arxiv_2603_07085.enceladusInclination`. -/
theorem enceladusInclination_def : enceladusInclination = 0.01 * (Real.pi / 180) := rfl

/-- Instantaneous SCI position vector of Enceladus (in $\mathrm{km}$) at argument of latitude
$\theta_t$ along its J2000 ascending-node plane ($\Omega = 0$, $i = 0.01^\circ$). -/
@[expose]
noncomputable def enceladusPosSCI (θt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  enceladusOrbitalRadiusKm • WithLp.toLp 2 (Dynamics.rswRadial 0 enceladusInclination θt)

/-- Definitional characterization of `Papers.arxiv_2603_07085.enceladusPosSCI`. -/
theorem enceladusPosSCI_def (θt : ℝ) :
    enceladusPosSCI θt =
      enceladusOrbitalRadiusKm • WithLp.toLp 2 (Dynamics.rswRadial 0 enceladusInclination θt) :=
  rfl

/-- Position of the Saturn–Enceladus barycenter $O_B$ in SCI coordinates (in $\mathrm{km}$, with
Saturn at $O_S = \mathbf{0}$) as a function of Enceladus's argument of latitude $\theta_t$. -/
@[expose]
noncomputable def saturnEnceladusBarycenter (θt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  barycenterPos saturnMassKg enceladusMassKg 0 (enceladusPosSCI θt)

/-- Definitional characterization of `Papers.arxiv_2603_07085.saturnEnceladusBarycenter`. -/
theorem saturnEnceladusBarycenter_def (θt : ℝ) :
    saturnEnceladusBarycenter θt =
      barycenterPos saturnMassKg enceladusMassKg 0 (enceladusPosSCI θt) := rfl

/-- The Saturn–Enceladus barycenter offset from Saturn's center $O_S$ is strictly positive yet
strictly less than $1\,\mathrm{km}$ (approximately $45.25\,\mathrm{m}$, well inside Saturn's
equatorial radius $60268\,\mathrm{km}$) for every orbital phase $\theta_t$. -/
theorem saturnEnceladus_barycenter_norm_bounds (θt : ℝ) :
    0 < ‖saturnEnceladusBarycenter θt‖ ∧
      ‖saturnEnceladusBarycenter θt‖ < 1 ∧
      ‖saturnEnceladusBarycenter θt‖ < saturnRadiusKm := by
  have hm₁ : 0 ≤ saturnMassKg := by rw [saturnMassKg_def]; norm_num
  have hm₂ : 0 ≤ enceladusMassKg := by rw [enceladusMassKg_def]; norm_num
  have hd : 0 ≤ enceladusOrbitalRadiusKm := by rw [enceladusOrbitalRadiusKm_def]; norm_num
  have hnorm_en : ‖enceladusPosSCI θt‖ = enceladusOrbitalRadiusKm := by
    rw [enceladusPosSCI_def, norm_smul, Real.norm_of_nonneg hd, norm_toLp_rswRadial, mul_one]
  have hnorm_bar :
      ‖saturnEnceladusBarycenter θt‖ =
        (enceladusMassKg / (saturnMassKg + enceladusMassKg)) * enceladusOrbitalRadiusKm := by
    rw [saturnEnceladusBarycenter_def, norm_barycenterPos_zero_left hm₁ hm₂, hnorm_en]
  rw [hnorm_bar, saturnMassKg_def, enceladusMassKg_def, enceladusOrbitalRadiusKm_def,
    saturnRadiusKm_def]
  norm_num

/-- Non-vacuous Saturn–Enceladus witness combining (1) strict sub-kilometer barycenter offset
$0 < \|\mathbf{r}_{O_B}\| < 1\,\mathrm{km}$ and exact center-of-mass balance, (2) exact epoch
coincidence of the synodic and inertial frames, and (3) non-equatorial tilt and positive polar
elevation of Enceladus's inclined RSW triad ($i = 0.01^\circ$). -/
theorem saturnEnceladus_reference_frame_witness (ω t₀ θt : ℝ) :
    0 < ‖saturnEnceladusBarycenter θt‖ ∧
      ‖saturnEnceladusBarycenter θt‖ < 1 ∧
      saturnMassKg • (0 - saturnEnceladusBarycenter θt) +
          enceladusMassKg • (enceladusPosSCI θt - saturnEnceladusBarycenter θt) = 0 ∧
      synodicTriad ω t₀ t₀ = sciTriad ∧
      (∀ r : EuclideanSpace ℝ (Fin 3), barycentricToSynodic ω t₀ t₀ r = r) ∧
      0 < (rswTriad 0 enceladusInclination (Real.pi / 2)).c₁ 2 ∧
      (rswTriad 0 enceladusInclination θt).c₃ ≠ sciTriad.c₃ := by
  have hbounds := saturnEnceladus_barycenter_norm_bounds θt
  have hmass : 0 < saturnMassKg + enceladusMassKg := by
    rw [saturnMassKg_def, enceladusMassKg_def]
    norm_num
  have hinc_pos : 0 < enceladusInclination := by
    rw [enceladusInclination_def]
    linarith [Real.pi_pos]
  have hinc_lt : enceladusInclination < Real.pi := by
    rw [enceladusInclination_def]
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin enceladusInclination :=
    Real.sin_pos_of_pos_of_lt_pi hinc_pos hinc_lt
  refine ⟨hbounds.1, hbounds.2.1,
    barycenterPos_mass_balance hmass 0 (enceladusPosSCI θt),
    synodicTriad_at_epoch ω t₀,
    barycentricToSynodic_at_epoch ω t₀, ?_, ?_⟩
  · rw [rswTriad_c₁, Dynamics.rswRadial_eq]
    simpa [Real.sin_pi_div_two] using hsin_pos
  · intro h_eq
    have h1 := congrFun h_eq 1
    rw [rswTriad_c₃, Dynamics.rswNormal_eq, sciTriad_c₃] at h1
    simp [Real.cos_zero] at h1
    linarith

end SaturnEnceladusWitness

end Papers.arxiv_2603_07085

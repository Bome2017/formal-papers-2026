module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25286.MicroscaleFEM
public import Papers.arxiv_2605_25286.MolecularStatics
public import Papers.arxiv_2605_25286.TangentModuli

/-!
# Coupled FEM--MS Constitutive Cycle, Newton--Raphson Iteration, and Homogeneous Witness

Formalization of the continuum-to-atomistic constitutive cycle (Section 5, Algorithm 1), coupled
Newton--Raphson finite element iteration with quadrature assembly and frame-indifferent Miehe
tangent symmetrization (Algorithm 2), and homogeneous 8-Gauss-point `Q₁` hexahedral consistency
with an end-to-end 3D EAM witness (Subsection 6.1) from A. Neelakandan, K. Albe, and B. Eidel,
*Atomistic-Continuum Coupling by Homogenization* (`arXiv:2605.25286v1`), under standard Lean
axioms.

## Main declarations

- **Section 5 & Algorithm 1**: `msQueryCell`, `msQueryAffinePredictor`, `msQueryRelaxedReduced`,
  `msQueryFEMCauchy`, `msQueryPK2`, `msEamCauchyStress`, `msEamPK2`,
  `msEamPK2_mul_of_mem_specialOrthogonalGroup`, `msQueryCell_firstOrderOptimality_all_atoms`,
  `reducedEamEnergy_mul_eq_msQueryCell`, `hasFDerivAt_coupledEamEnergyDensity_eq_msEamPK2`,
  `sum_eamPairForceVec_eq_zero_of_fderiv_eq_zero`,
  `hasFDerivAt_msQueryCell_relaxedEnergyDensity_eq_msEamPK2`.
- **Algorithm 2**: `quadInternalNodalForce`, `quadElementTangentBlock`, `algTangentModuli`,
  `coupledNewtonUpdate`, `quadVirtualWork_eq_sum_quadInternalNodalForce`,
  `quadLinearizedForm_eq_sum_quadElementTangentBlock`, `coupledGlobalStiffness_isSymm`,
  `coupledNewtonStep_linear_solve_eq`,
  `algTangentModuli_msEamPK2_mul_of_mem_specialOrthogonalGroup`.
- **Subsection 6.1**: `hexGaussPoint`, `hexGaussPoint_mem_Ioo`, `sum_hexGaussWeight`, `hexQ1Grad`,
  `fderiv_hexQ1Shape_single`, `homogeneous_hexQ1_deformationGrad`,
  `homogeneous_hexQ1_msEam_uniform`, `exists_coupled_hexQ1_eam_witness`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`): Section 5
  (`\label{sec:TheInterface}`, Remark 3) & Subsection 6.1.
- `appendix_Data.tex` (`arXiv:2605.25286v1`): Appendix C,
  Algorithm 1 and Algorithm 2.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_25286
open scoped Matrix Matrix.Norms.Elementwise Topology

private lemma isUnit_of_det_pos_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.ne')
private lemma transpose_mul_self_of_mem_orthogonalGroup_three {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

/-! ### Part 1: Section 5 Input--Output Cycle and Algorithm 1 (`alg:ms_query`) -/
section MSConstitutiveQuery
/-- Updated periodic nanoscale cell matrix $\bm{H} := \bm{R}_{\mathrm{qr}}(\bm{F})\,\bm{H}_0$. -/
def msQueryCell (F H₀ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  deformedCellMatrix (qrStretch F) H₀
theorem msQueryCell_def (F H₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    msQueryCell F H₀ = deformedCellMatrix (qrStretch F) H₀ := by rfl
@[simp, grind =] theorem msQueryCell_apply (F H₀ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    msQueryCell F H₀ i j = ∑ k : Fin 3, qrStretch F i k * H₀ k j := by
  simp [msQueryCell_def, deformedCellMatrix_apply]
/-- Volume positivity of `msQueryCell F H₀` when `0 < F.det` and `0 < H₀.det`. -/
theorem det_msQueryCell_pos {F H₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) (hH₀ : 0 < H₀.det) :
    0 < (msQueryCell F H₀).det := det_deformedCellMatrix_qrStretch_pos hF hH₀
/-- Invertibility of `msQueryCell F H₀` when `F` and `H₀` are invertible. -/
theorem isUnit_msQueryCell {F H₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) (hH₀ : IsUnit H₀) :
    IsUnit (msQueryCell F H₀) := by
  rw [msQueryCell_def, deformedCellMatrix_def]; exact (isUnit_qrStretch hF).mul hH₀
/-- Left-`O(3)` invariance of `msQueryCell (Q₀ * F) H₀`. -/
theorem msQueryCell_mul_of_mem_orthogonalGroup {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hF : IsUnit F) (H₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    msQueryCell (Q₀ * F) H₀ = msQueryCell F H₀ := by
  rw [msQueryCell_def, msQueryCell_def, qrStretch_mul_of_mem_orthogonalGroup hQ₀ hF]
section PredictorDefs
variable {N : ℕ} (F H₀ : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin N → Fin 3 → ℝ)
/-- Affine predictor $\bm{x}_i^{(0)} := \bm{H}\,\bm{s}_i$ inside `msQueryCell F H₀`. -/
def msQueryAffinePredictor : Fin N → Fin 3 → ℝ :=
  fun i ↦ cartesianFromReduced (msQueryCell F H₀) (s i)
theorem msQueryAffinePredictor_def : msQueryAffinePredictor F H₀ s =
    fun i ↦ cartesianFromReduced (msQueryCell F H₀) (s i) := by rfl
@[simp, grind =] theorem msQueryAffinePredictor_apply (i : Fin N) :
    msQueryAffinePredictor F H₀ s i = cartesianFromReduced (msQueryCell F H₀) (s i) := by rfl
/-- Equivalence of the affine predictor with `qrStretch F` on reference positions. -/
theorem msQueryAffinePredictor_eq_qrStretch_mulVec (i : Fin N) :
    msQueryAffinePredictor F H₀ s i = (qrStretch F).mulVec (cartesianFromReduced H₀ (s i)) := by
  rw [msQueryAffinePredictor_apply, cartesianFromReduced_def, msQueryCell_def,
    deformedCellMatrix_mulVec, cartesianFromReduced_def]
end PredictorDefs
/-- Relaxed reduced coordinates $\bm{s}_i^\star := \bm{H}^{-1}\bm{x}_i^\star$. -/
def msQueryRelaxedReduced {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ) (xStar : Fin N → Fin 3 → ℝ) :
    Fin N → Fin 3 → ℝ := fun i ↦ reducedFromCartesian H (xStar i)
theorem msQueryRelaxedReduced_def {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ)
    (xStar : Fin N → Fin 3 → ℝ) :
    msQueryRelaxedReduced H xStar = fun i ↦ reducedFromCartesian H (xStar i) := by rfl
@[simp, grind =] theorem msQueryRelaxedReduced_apply {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ)
    (xStar : Fin N → Fin 3 → ℝ) (i : Fin N) :
    msQueryRelaxedReduced H xStar i = reducedFromCartesian H (xStar i) := by rfl
/-- Exact round-trip recovery of reduced coordinates from the affine predictor. -/
theorem msQueryRelaxedReduced_msQueryAffinePredictor {N : ℕ} {F H₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hH₀ : IsUnit H₀) (s : Fin N → Fin 3 → ℝ) :
    msQueryRelaxedReduced (msQueryCell F H₀) (msQueryAffinePredictor F H₀ s) = s :=
  funext fun i ↦ reducedFromCartesian_cartesianFromReduced (isUnit_msQueryCell hF hH₀) (s i)
/-- Exact round-trip recovery of relaxed reduced coordinates `sStar` from Cartesian positions. -/
theorem msQueryRelaxedReduced_eq_of_cartesian {N : ℕ} {F H₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) (hH₀ : 0 < H₀.det) {sStar xStar : Fin N → Fin 3 → ℝ}
    (hx : ∀ i, xStar i = cartesianFromReduced (msQueryCell F H₀) (sStar i)) :
    msQueryRelaxedReduced (msQueryCell F H₀) xStar = sStar := funext fun i ↦ by
  rw [msQueryRelaxedReduced_apply, hx i]
  exact reducedFromCartesian_cartesianFromReduced
    (isUnit_of_det_pos_three (det_msQueryCell_pos hF hH₀)) (sStar i)

section StressQueryDefs
variable (F σMS : Matrix (Fin 3) (Fin 3) ℝ)
/-- Spatial Cauchy stress $\bm{\sigma}_{\mathrm{FEM}} := \bm{Q}\,\bm{\sigma}_{\mathrm{MS}}\,
\bm{Q}^{\mathrm{T}}$. -/
def msQueryFEMCauchy : Matrix (Fin 3) (Fin 3) ℝ := spatialCauchyPushforward (qrRot F) σMS
theorem msQueryFEMCauchy_def :
    msQueryFEMCauchy F σMS = spatialCauchyPushforward (qrRot F) σMS := by rfl
@[simp, grind =] theorem msQueryFEMCauchy_apply (i j : Fin 3) :
    msQueryFEMCauchy F σMS i j = spatialCauchyPushforward (qrRot F) σMS i j := by rfl
/-- Second Piola--Kirchhoff stress $\bm{S} := (\det\bm{F})\,\bm{R}_{\mathrm{qr}}^{-1}\,
\bm{\sigma}_{\mathrm{MS}}\,\bm{R}_{\mathrm{qr}}^{-\mathrm{T}}$ returned by Algorithm 1. -/
def msQueryPK2 : Matrix (Fin 3) (Fin 3) ℝ := F.det • ((qrStretch F)⁻¹ * σMS * (qrStretch F)⁻¹ᵀ)
theorem msQueryPK2_def :
    msQueryPK2 F σMS = F.det • ((qrStretch F)⁻¹ * σMS * (qrStretch F)⁻¹ᵀ) := by rfl
@[simp, grind =] theorem msQueryPK2_apply (i j : Fin 3) :
    msQueryPK2 F σMS i j = F.det * ((qrStretch F)⁻¹ * σMS * (qrStretch F)⁻¹ᵀ) i j := by rfl
end StressQueryDefs
/-- Symmetry preservation of `msQueryFEMCauchy`. -/
theorem isSymm_msQueryFEMCauchy (F : Matrix (Fin 3) (Fin 3) ℝ) {σMS : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σMS.IsSymm) : (msQueryFEMCauchy F σMS).IsSymm :=
  isSymm_spatialCauchyPushforward (qrRot F) hσ
/-- Symmetry preservation of `msQueryPK2`. -/
theorem isSymm_msQueryPK2 (F : Matrix (Fin 3) (Fin 3) ℝ) {σMS : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σMS.IsSymm) : (msQueryPK2 F σMS).IsSymm := by
  rw [Matrix.IsSymm, msQueryPK2_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hσ.eq, Matrix.mul_assoc]
/-- Equivalence between `msQueryPK2` and pulling `msQueryFEMCauchy` back along `F`. -/
theorem msQueryPK2_eq_pk2FromCauchy_msQueryFEMCauchy {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F)
    (σMS : Matrix (Fin 3) (Fin 3) ℝ) :
    msQueryPK2 F σMS = pk2FromCauchy F (msQueryFEMCauchy F σMS) :=
  (pk2FromCauchy_qr_spatialCauchyPushforward hF σMS).symm
/-- For orientation-preserving `F`, `msQueryPK2 F σMS = pk2FromCauchy (qrStretch F) σMS`. -/
theorem msQueryPK2_eq_pk2FromCauchy_qrStretch {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det)
    (σMS : Matrix (Fin 3) (Fin 3) ℝ) : msQueryPK2 F σMS = pk2FromCauchy (qrStretch F) σMS := by
  rw [msQueryPK2_eq_pk2FromCauchy_msQueryFEMCauchy (isUnit_of_det_pos_three hF),
    msQueryFEMCauchy_def, pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch hF]
/-- Left-`SO(3)` invariance of `msQueryPK2 F σMS` in `F`. -/
theorem msQueryPK2_mul_of_mem_specialOrthogonalGroup {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hF : IsUnit F)
    (σMS : Matrix (Fin 3) (Fin 3) ℝ) : msQueryPK2 (Q₀ * F) σMS = msQueryPK2 F σMS := by
  obtain ⟨hQ₀_orth, hQ₀_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ₀
  rw [msQueryPK2_def, msQueryPK2_def, Matrix.det_mul, hQ₀_det, one_mul,
    qrStretch_mul_of_mem_orthogonalGroup hQ₀_orth hF]

section EamStressDefs
variable {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
  (F H₀ : Matrix (Fin 3) (Fin 3) ℝ) (sStar : Fin N → Fin 3 → ℝ)
/-- Volume-averaged EAM virial Cauchy stress in the QR-updated cell `msQueryCell F H₀`. -/
def msEamCauchyStress : Matrix (Fin 3) (Fin 3) ℝ :=
  eamVirialCauchyStress Femb' φ' ψ' ψ (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar)
theorem msEamCauchyStress_def : msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar =
    eamVirialCauchyStress Femb' φ' ψ' ψ (msQueryCell F H₀) nImg
      (msQueryAffinePredictor F H₀ sStar) := by rfl
@[simp, grind =] theorem msEamCauchyStress_apply (a b : Fin 3) :
    msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar a b = eamVirialCauchyStress Femb' φ' ψ' ψ
      (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) a b := by rfl
/-- Second Piola--Kirchhoff stress produced by Algorithm 1 for an EAM nanoscale potential. -/
def msEamPK2 : Matrix (Fin 3) (Fin 3) ℝ :=
  msQueryPK2 F (msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar)
theorem msEamPK2_def : msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar =
    msQueryPK2 F (msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar) := by rfl
@[simp, grind =] theorem msEamPK2_apply (a b : Fin 3) :
    msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar a b =
      msQueryPK2 F (msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar) a b := by rfl
/-- Unconditional symmetry of `msEamCauchyStress`. -/
theorem isSymm_msEamCauchyStress : (msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar).IsSymm :=
  isSymm_eamVirialCauchyStress _ _ _ _ _ _ _
/-- Unconditional symmetry of `msEamPK2`. -/
theorem isSymm_msEamPK2 : (msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar).IsSymm :=
  isSymm_msQueryPK2 F (isSymm_msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar)
end EamStressDefs
/-- Left-`O(3)` invariance of the unrotated nanoscale Cauchy stress `msEamCauchyStress`. -/
theorem msEamCauchyStress_mul_of_mem_orthogonalGroup {N : ℕ} {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hF : IsUnit F) (Femb' φ' ψ' ψ : ℝ → ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (H₀ : Matrix (Fin 3) (Fin 3) ℝ) (sStar : Fin N → Fin 3 → ℝ) :
    msEamCauchyStress Femb' φ' ψ' ψ nImg (Q₀ * F) H₀ sStar =
      msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar := by
  simp only [msEamCauchyStress_def, msQueryAffinePredictor_def,
    msQueryCell_mul_of_mem_orthogonalGroup hQ₀ hF H₀]
/-- Spatial `O(3)` objectivity of `msQueryFEMCauchy` applied to `msEamCauchyStress`. -/
theorem msQueryFEMCauchy_msEamCauchyStress_mul_of_mem_orthogonalGroup {N : ℕ}
    {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hF : IsUnit F)
    (Femb' φ' ψ' ψ : ℝ → ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ) (H₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (sStar : Fin N → Fin 3 → ℝ) :
    msQueryFEMCauchy (Q₀ * F) (msEamCauchyStress Femb' φ' ψ' ψ nImg (Q₀ * F) H₀ sStar) =
      spatialCauchyPushforward Q₀
        (msQueryFEMCauchy F (msEamCauchyStress Femb' φ' ψ' ψ nImg F H₀ sStar)) := by
  rw [msQueryFEMCauchy_def, msQueryFEMCauchy_def,
    msEamCauchyStress_mul_of_mem_orthogonalGroup hQ₀ hF,
    qrRot_mul_of_mem_orthogonalGroup hQ₀ hF, spatialCauchyPushforward_mul]
/-- Exact `SO(3)` material frame indifference of the coupled EAM PK2 stress `msEamPK2`. -/
theorem msEamPK2_mul_of_mem_specialOrthogonalGroup {N : ℕ} {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hF : IsUnit F) (Femb' φ' ψ' ψ : ℝ → ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (H₀ : Matrix (Fin 3) (Fin 3) ℝ) (sStar : Fin N → Fin 3 → ℝ) :
    msEamPK2 Femb' φ' ψ' ψ nImg (Q₀ * F) H₀ sStar = msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar := by
  rw [msEamPK2_def, msEamPK2_def, msEamCauchyStress_mul_of_mem_orthogonalGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ₀).1 hF,
    msQueryPK2_mul_of_mem_specialOrthogonalGroup hQ₀ hF]

/-- Full `N`-atom force equilibrium inside `msQueryCell F H₀` at any gauge-pinned interior local
minimizer of a translation-invariant potential, including the pinned atom `k`. -/
theorem msQueryCell_firstOrderOptimality_all_atoms {N : ℕ}
    {U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ} {F H₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {k : Fin N} {sRef : Fin 3 → ℝ} {sStar : Fin N → Fin 3 → ℝ} (hF : 0 < F.det) (hH₀ : 0 < H₀.det)
    (hsMem : sStar ∈ gaugePinnedReducedSet N k sRef)
    (hmin : IsLocalMinOn (reducedPotential U (msQueryCell F H₀))
      (gaugePinnedReducedSet N k sRef) sStar)
    (hint : ∀ i ≠ k, sStar i ∈ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)
    (htrans : ∀ c : Fin 3 → ℝ, U (fun j ↦ msQueryAffinePredictor F H₀ sStar j + c)
      (msQueryCell F H₀) = U (msQueryAffinePredictor F H₀ sStar) (msQueryCell F H₀))
    (hdiff : DifferentiableAt ℝ (fun x ↦ U x (msQueryCell F H₀))
      (msQueryAffinePredictor F H₀ sStar)) :
    ∀ i : Fin N, fderiv ℝ (fun y : Fin 3 → ℝ ↦
      U (Function.update (msQueryAffinePredictor F H₀ sStar) i y) (msQueryCell F H₀))
      (msQueryAffinePredictor F H₀ sStar i) = 0 :=
  firstOrderOptimality_all_atoms (isUnit_of_det_pos_three (det_msQueryCell_pos hF hH₀))
    hsMem hmin hint htrans hdiff

/-- QR rotation invariance of the reduced EAM energy on deformed cells `F * H₀`. -/
theorem reducedEamEnergy_mul_eq_msQueryCell {N : ℕ} (Femb φ ψ : ℝ → ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (sStar : Fin N → Fin 3 → ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (H₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedEamEnergy Femb φ ψ nImg sStar (F * H₀) =
      reducedEamEnergy Femb φ ψ nImg sStar (msQueryCell F H₀) := by
  have hmul : F * H₀ = qrRot F * msQueryCell F H₀ := by
    rw [msQueryCell_def, deformedCellMatrix_def, ← Matrix.mul_assoc, qrRot_mul_qrStretch hF]
  rw [hmul, reducedEamEnergy_mul_of_mem_orthogonalGroup (qrRot_mem_orthogonalGroup hF)]

private def rightMulMatrixCLM (H₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G ↦ G * H₀, map_add' := fun G₁ G₂ ↦ Matrix.add_mul G₁ G₂ H₀
      map_smul' := fun _ _ ↦ by simp }

/-- **Coupled EAM energy-density work-conjugacy chain** (Section 5, Remark 3): at fixed `sStar`
with `0 < F.det` and `0 < H₀.det`, the Fréchet derivative of
`G ↦ V(H₀)⁻¹ * reducedEamEnergy ... sStar (G * H₀)` at `F` along `ΔF` equals both
`(F * msEamPK2 ...) : ΔF` and `msEamPK2 ... : greenLagrangeVar F ΔF`. -/
theorem hasFDerivAt_coupledEamEnergyDensity_eq_msEamPK2 {N : ℕ} {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ}
    {F H₀ : Matrix (Fin 3) (Fin 3) ℝ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    {sStar : Fin N → Fin 3 → ℝ} (hF : 0 < F.det) (hH₀ : 0 < H₀.det) (hn : IsAntisymmImageTable nImg)
    (hdist : ∀ i : Fin N, ∀ j ≠ i,
      selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i j ≠ 0)
    (hFemb : ∀ i : Fin N, HasDerivAt Femb
      (Femb' (eamHostDensity ψ (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i))
      (eamHostDensity ψ (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i))
    (hφ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt φ
      (φ' (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i j))
      (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i j))
    (hψ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt ψ
      (ψ' (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i j))
      (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ sStar) i j)) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun G ↦ (periodicCellVolume H₀)⁻¹ *
        reducedEamEnergy Femb φ ψ nImg sStar (G * H₀)) L F ∧
      (∀ ΔF, L ΔF = tensorColon (F * msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar) ΔF) ∧
      (∀ ΔF, L ΔF = tensorColon (msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar)
        (greenLagrangeVar F ΔF)) := by
  have hFu := isUnit_of_det_pos_three hF; have hH₀u := isUnit_of_det_pos_three hH₀
  have hQ_orth := qrRot_mem_orthogonalGroup hFu
  have hmul : F * H₀ = qrRot F * msQueryCell F H₀ := by
    rw [msQueryCell_def, deformedCellMatrix_def, ← Matrix.mul_assoc, qrRot_mul_qrStretch hFu]
  have hcart : (fun m ↦ cartesianFromReduced (F * H₀) (sStar m)) =
      fun m ↦ (qrRot F).mulVec (msQueryAffinePredictor F H₀ sStar m) := funext fun m ↦ by
    rw [hmul, msQueryAffinePredictor_apply, cartesianFromReduced_def, cartesianFromReduced_def,
      Matrix.mulVec_mulVec]
  have hdist_eq : ∀ i j, selectedDist (F * H₀) nImg (fun m ↦ cartesianFromReduced (F * H₀)
      (sStar m)) i j = selectedDist (msQueryCell F H₀) nImg
        (msQueryAffinePredictor F H₀ sStar) i j := fun _ _ ↦ by
    rw [hcart, hmul, selectedDist_mul_of_mem_orthogonalGroup hQ_orth]
  have hrho_eq : ∀ i, eamHostDensity ψ (F * H₀) nImg (fun m ↦ cartesianFromReduced (F * H₀)
      (sStar m)) i = eamHostDensity ψ (msQueryCell F H₀) nImg
        (msQueryAffinePredictor F H₀ sStar) i := fun _ ↦ by
    rw [hcart, hmul, eamHostDensity_mul_of_mem_orthogonalGroup hQ_orth]
  obtain ⟨Lcell, hLcell, _, hLcell_pk1⟩ := hasFDerivAt_reducedEamEnergy_eq_virial (hFu.mul hH₀u)
    hn (fun i j hji ↦ hdist_eq i j ▸ hdist i j hji) (fun i ↦ hrho_eq i ▸ hFemb i)
    (fun i j hji ↦ hdist_eq i j ▸ hφ i j hji) (fun i j hji ↦ hdist_eq i j ▸ hψ i j hji)
  have hH₀_du := (Matrix.isUnit_iff_isUnit_det H₀).mp hH₀u
  have hF_du := (Matrix.isUnit_iff_isUnit_det F).mp hFu
  have hFH₀_inv : (F * H₀)⁻¹ = H₀⁻¹ * F⁻¹ := Matrix.inv_eq_left_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F⁻¹, Matrix.nonsing_inv_mul F hF_du, Matrix.one_mul,
      Matrix.nonsing_inv_mul H₀ hH₀_du]
  have hL_pk1 : ∀ ΔF, ((periodicCellVolume H₀)⁻¹ • (Lcell.comp (rightMulMatrixCLM H₀))) ΔF =
      tensorColon (F * msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar) ΔF := fun ΔF ↦ by
    change (periodicCellVolume H₀)⁻¹ * Lcell (ΔF * H₀) = _
    rw [hLcell_pk1 (ΔF * H₀), tensorColon_mul_right, ← tensorColon_smul_left, hcart, hmul,
      eamVirialCauchyStress_mul_of_mem_specialOrthogonalGroup (qrRot_mem_specialOrthogonalGroup hF),
      ← msEamCauchyStress_def, ← msQueryFEMCauchy_def, ← hmul, pk1FromCauchy_def, Matrix.det_mul,
      hFH₀_inv, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv H₀ hH₀_du, Matrix.transpose_one,
      Matrix.mul_one, smul_smul, periodicCellVolume_def,
      show H₀.det⁻¹ * (F.det * H₀.det) = F.det by field_simp [hH₀.ne'], msEamPK2_def,
      msQueryPK2_eq_pk2FromCauchy_msQueryFEMCauchy hFu, pk2FromCauchy_eq_inv_mul_pk1FromCauchy,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv F hF_du, Matrix.one_mul, pk1FromCauchy_def]
  exact ⟨_, (hLcell.comp F (rightMulMatrixCLM H₀).hasFDerivAt).const_mul (periodicCellVolume H₀)⁻¹,
    hL_pk1, fun ΔF ↦ (hL_pk1 ΔF).trans (tensorColon_mul_symm_eq_greenLagrangeVar
      (isSymm_msEamPK2 Femb' φ' ψ' ψ nImg F H₀ sStar) F ΔF)⟩

/-- Equivalence between vanishing Cartesian coordinate derivative of `eamPotentialEnergy` at atom
`k` and vanishing of the pair-force sum `∑ j ≠ k, f_{kj}`. -/
theorem sum_eamPairForceVec_eq_zero_of_fderiv_eq_zero {N : ℕ} {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {nImg : Fin N → Fin N → Fin 3 → ℤ} {x : Fin N → Fin 3 → ℝ}
    (hn : IsAntisymmImageTable nImg)
    (hdist : ∀ i : Fin N, ∀ j ≠ i, selectedDist H nImg x i j ≠ 0)
    (hFemb : ∀ i : Fin N,
      HasDerivAt Femb (Femb' (eamHostDensity ψ H nImg x i)) (eamHostDensity ψ H nImg x i))
    (hφ : ∀ i : Fin N, ∀ j ≠ i,
      HasDerivAt φ (φ' (selectedDist H nImg x i j)) (selectedDist H nImg x i j))
    (hψ : ∀ i : Fin N, ∀ j ≠ i,
      HasDerivAt ψ (ψ' (selectedDist H nImg x i j)) (selectedDist H nImg x i j)) (k : Fin N)
    (hzero : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      eamPotentialEnergy Femb φ ψ H nImg (Function.update x k y)) (x k) = 0) :
    ∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j = 0 := by
  have hfd := (hasFDerivAt_eamPotentialEnergy_coord hn hdist hFemb hφ hψ k).1
  ext a
  have ha := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single a 1))
    (hfd.fderiv.symm.trans hzero)
  simpa [Pi.single_apply] using ha

/-- **Relaxed-branch EAM envelope work-conjugacy chain** (Section 5): for any differentiable branch
`G ↦ s G` of relaxed reduced coordinates in force equilibrium inside `msQueryCell F H₀`, the
reference-cell potential energy density
`G ↦ V(H₀)⁻¹ * reducedEamEnergy Femb φ ψ nImg (s G) (msQueryCell G H₀)` has Fréchet derivative
`(F * msEamPK2 ...) : ΔF = msEamPK2 ... : greenLagrangeVar F ΔF` at `F`. -/
theorem hasFDerivAt_msQueryCell_relaxedEnergyDensity_eq_msEamPK2 {N : ℕ}
    {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ} {F H₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {nImg : Fin N → Fin N → Fin 3 → ℤ} {s : Matrix (Fin 3) (Fin 3) ℝ → Fin N → Fin 3 → ℝ}
    {Ls : Fin N → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ)} (hF : 0 < F.det)
    (hH₀ : 0 < H₀.det) (hn : IsAntisymmImageTable nImg)
    (hs : ∀ i : Fin N, HasFDerivAt (fun G ↦ s G i) (Ls i) F)
    (heq : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, eamPairForceVec Femb' φ' ψ' ψ
      (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j = 0)
    (hdist : ∀ i : Fin N, ∀ j ≠ i,
      selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j ≠ 0)
    (hFemb : ∀ i : Fin N, HasDerivAt Femb
      (Femb' (eamHostDensity ψ (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i))
      (eamHostDensity ψ (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i))
    (hφ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt φ
      (φ' (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j))
      (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j))
    (hψ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt ψ
      (ψ' (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j))
      (selectedDist (msQueryCell F H₀) nImg (msQueryAffinePredictor F H₀ (s F)) i j)) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun G ↦ (periodicCellVolume H₀)⁻¹ *
        reducedEamEnergy Femb φ ψ nImg (s G) (msQueryCell G H₀)) L F ∧
      (∀ ΔF, L ΔF = tensorColon (F * msEamPK2 Femb' φ' ψ' ψ nImg F H₀ (s F)) ΔF) ∧
      (∀ ΔF, L ΔF = tensorColon (msEamPK2 Femb' φ' ψ' ψ nImg F H₀ (s F))
        (greenLagrangeVar F ΔF)) := by
  have hFu := isUnit_of_det_pos_three hF; have hQ_orth := qrRot_mem_orthogonalGroup hFu
  have hmul : F * H₀ = qrRot F * msQueryCell F H₀ := by
    rw [msQueryCell_def, deformedCellMatrix_def, ← Matrix.mul_assoc, qrRot_mul_qrStretch hFu]
  have hcart : (fun m ↦ cartesianFromReduced (F * H₀) (s F m)) =
      fun m ↦ (qrRot F).mulVec (msQueryAffinePredictor F H₀ (s F) m) := funext fun m ↦ by
    rw [hmul, msQueryAffinePredictor_apply, cartesianFromReduced_def, cartesianFromReduced_def,
      Matrix.mulVec_mulVec]
  have hdist_eq : ∀ i j, selectedDist (F * H₀) nImg (fun m ↦ cartesianFromReduced (F * H₀)
      (s F m)) i j = selectedDist (msQueryCell F H₀) nImg
        (msQueryAffinePredictor F H₀ (s F)) i j := fun _ _ ↦ by
    rw [hcart, hmul, selectedDist_mul_of_mem_orthogonalGroup hQ_orth]
  have hrho_eq : ∀ i, eamHostDensity ψ (F * H₀) nImg (fun m ↦ cartesianFromReduced (F * H₀)
      (s F m)) i = eamHostDensity ψ (msQueryCell F H₀) nImg
        (msQueryAffinePredictor F H₀ (s F)) i := fun _ ↦ by
    rw [hcart, hmul, eamHostDensity_mul_of_mem_orthogonalGroup hQ_orth]
  let mulVecFixedCLM : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) := fun v ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun G ↦ (G * H₀).mulVec v
        map_add' := fun G₁ G₂ ↦ by simp [Matrix.add_mul, Matrix.add_mulVec]
        map_smul' := fun c G ↦ by simp [Matrix.smul_mulVec] }
  let HmulCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (F * H₀))
  let d : Fin N → Fin N → Fin 3 → ℝ := fun i j ↦ s F j - s F i + fun a ↦ (nImg i j a : ℝ)
  let Lcell : Fin N → Fin N → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
    fun i j ↦ mulVecFixedCLM (d i j)
  let Latom : Fin N → Fin N → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
    fun i j ↦ HmulCLM.comp (Ls j - Ls i)
  let Lsep : Fin N → Fin N → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
    fun i j ↦ Lcell i j + Latom i j
  have hanti : ∀ i j b, (nImg j i b : ℝ) = -(nImg i j b : ℝ) := fun i j b ↦ by
    have hnij := congrFun (isAntisymmImageTable_iff.mp hn i j) b
    simp only [Pi.neg_apply] at hnij; exact_mod_cast hnij
  have hd_anti : ∀ i j, d j i = -d i j := fun i j ↦ by
    ext b; simp only [d, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hanti i j b]; ring
  have hLanti : ∀ i j, Lsep j i = -Lsep i j := fun i j ↦ by
    ext ΔF a
    change (ΔF * H₀).mulVec (d j i) a + (F * H₀).mulVec (Ls i ΔF - Ls j ΔF) a =
      -((ΔF * H₀).mulVec (d i j) a + (F * H₀).mulVec (Ls j ΔF - Ls i ΔF) a)
    rw [hd_anti i j, Matrix.mulVec_neg, show Ls i ΔF - Ls j ΔF = -(Ls j ΔF - Ls i ΔF) by abel,
      Matrix.mulVec_neg]; simp; ring
  have hsep : ∀ i, ∀ j ≠ i, HasFDerivAt (fun G ↦ selectedSepVec (G * H₀) nImg
      (fun m ↦ cartesianFromReduced (G * H₀) (s G m)) i j) (Lsep i j) F := fun i j _ ↦ by
    have hcoord_fd : ∀ a : Fin 3, HasFDerivAt (fun G ↦ selectedSepVec (G * H₀) nImg
        (fun m ↦ cartesianFromReduced (G * H₀) (s G m)) i j a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp (Lsep i j)) F :=
      fun a ↦ by
        have hcoord : (fun G ↦ selectedSepVec (G * H₀) nImg
            (fun m ↦ cartesianFromReduced (G * H₀) (s G m)) i j a) = fun G ↦ ∑ b : Fin 3,
            (G * H₀) a b * (s G j b - s G i b + (nImg i j b : ℝ)) := funext fun G ↦ by
          rw [selectedSepVec_def, periodicSepVec_cartesianFromReduced, Matrix.mulVec, dotProduct]
          simp [Pi.sub_apply, Pi.add_apply]
        let eCLM : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := fun b ↦
          LinearMap.toContinuousLinearMap
            { toFun := fun G ↦ (G * H₀) a b
              map_add' := fun G₁ G₂ ↦ by simp [Matrix.add_mul]
              map_smul' := fun c G ↦ by simp }
        rw [hcoord]
        refine (HasFDerivAt.fun_sum fun b _ ↦ ((eCLM b).hasFDerivAt.mul
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).hasFDerivAt.comp F
            ((hs j).sub (hs i))).add_const (nImg i j b : ℝ)))).congr_fderiv
          (ContinuousLinearMap.ext fun ΔF ↦ ?_)
        simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.sub_apply, smul_eq_mul]
        change (∑ b : Fin 3, ((F * H₀) a b * (Ls j ΔF b - Ls i ΔF b) +
            (s F j b - s F i b + (nImg i j b : ℝ)) * (ΔF * H₀) a b)) =
          (ΔF * H₀).mulVec (d i j) a + (F * H₀).mulVec (Ls j ΔF - Ls i ΔF) a
        simp only [d, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    exact (hasFDerivAt_pi.mpr hcoord_fd).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hfd_raw := hasFDerivAt_eamPotentialEnergy_of_sep (H := fun G ↦ G * H₀)
    (x := fun G m ↦ cartesianFromReduced (G * H₀) (s G m)) (Lsep := Lsep) hn hLanti
    (fun i j hji ↦ hdist_eq i j ▸ hdist i j hji) hsep (fun i ↦ hrho_eq i ▸ hFemb i)
    (fun i j hji ↦ hdist_eq i j ▸ hφ i j hji) (fun i j hji ↦ hdist_eq i j ▸ hψ i j hji)
  obtain ⟨Lfixed, hLfixed_fd, hLfixed_pk1, _⟩ := hasFDerivAt_coupledEamEnergyDensity_eq_msEamPK2
    hF hH₀ hn hdist hFemb hφ hψ
  let fForce : Fin N → Fin N → Fin 3 → ℝ :=
    eamPairForceVec Femb' φ' ψ' ψ (F * H₀) nImg (fun m ↦ cartesianFromReduced (F * H₀) (s F m))
  have hfForce_eq : ∀ i j, fForce i j = (qrRot F).mulVec
      (eamPairForceVec Femb' φ' ψ' ψ (msQueryCell F H₀) nImg
        (msQueryAffinePredictor F H₀ (s F)) i j) := fun i j ↦ by
    change eamPairForceVec Femb' φ' ψ' ψ (F * H₀) nImg
        (fun m ↦ cartesianFromReduced (F * H₀) (s F m)) i j = _
    rw [hcart, hmul]
    exact eamPairForceVec_mul_of_mem_orthogonalGroup hQ_orth Femb' φ' ψ' ψ _ nImg _ i j
  have hfForce_sum : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, fForce i j = 0 := fun i ↦ by
    simp_rw [hfForce_eq, ← Matrix.mulVec_sum, heq i, Matrix.mulVec_zero]
  have hL_eq : ∀ ΔF, (periodicCellVolume H₀)⁻¹ *
      ((-(1 / 2 : ℝ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, (fForce i j a) •
        ((ContinuousLinearMap.proj (R := ℝ) a).comp (Lsep i j))) ΔF = Lfixed ΔF := fun ΔF ↦ by
    have hLcell_eq : (periodicCellVolume H₀)⁻¹ *
        ((-(1 / 2 : ℝ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, (fForce i j a) •
          ((ContinuousLinearMap.proj (R := ℝ) a).comp (Lcell i j))) ΔF = Lfixed ΔF := by
      have hsep_c : ∀ i, ∀ j ≠ i, HasFDerivAt (fun G ↦ selectedSepVec (G * H₀) nImg
          (fun m ↦ cartesianFromReduced (G * H₀) (s F m)) i j) (Lcell i j) F := fun i j _ ↦ by
        have hfn : (fun G ↦ selectedSepVec (G * H₀) nImg
            (fun m ↦ cartesianFromReduced (G * H₀) (s F m)) i j) = Lcell i j := funext fun G ↦ by
          rw [selectedSepVec_def, periodicSepVec_cartesianFromReduced]; rfl
        rw [hfn]; exact (Lcell i j).hasFDerivAt
      have hLanti_c : ∀ i j, Lcell j i = -Lcell i j := fun i j ↦ by
        ext ΔF' a; change (ΔF' * H₀).mulVec (d j i) a = -(ΔF' * H₀).mulVec (d i j) a
        rw [hd_anti i j, Matrix.mulVec_neg]; rfl
      have hfd_c := (hasFDerivAt_eamPotentialEnergy_of_sep (H := fun G ↦ G * H₀)
        (x := fun G m ↦ cartesianFromReduced (G * H₀) (s F m)) (Lsep := Lcell) hn hLanti_c
        (fun i j hji ↦ hdist_eq i j ▸ hdist i j hji) hsep_c (fun i ↦ hrho_eq i ▸ hFemb i)
        (fun i j hji ↦ hdist_eq i j ▸ hφ i j hji)
        (fun i j hji ↦ hdist_eq i j ▸ hψ i j hji)).const_mul (periodicCellVolume H₀)⁻¹
      have hfd_c_eq : (fun G ↦ (periodicCellVolume H₀)⁻¹ *
          reducedEamEnergy Femb φ ψ nImg (s F) (G * H₀)) =
          fun G ↦ (periodicCellVolume H₀)⁻¹ * eamPotentialEnergy Femb φ ψ (G * H₀) nImg
            (fun m ↦ cartesianFromReduced (G * H₀) (s F m)) := funext fun G ↦ by
        rw [reducedEamEnergy_def]
      exact congrArg (fun L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ ↦ L ΔF)
        ((hfd_c_eq ▸ hfd_c).unique hLfixed_fd)
    have hLatom_zero : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        fForce i j a * Latom i j ΔF a) = 0 := by
      have hsplit : ∀ i j : Fin N, (∑ a : Fin 3, fForce i j a * Latom i j ΔF a) =
          dotProduct (fForce i j) (HmulCLM (Ls j ΔF)) -
            dotProduct (fForce i j) (HmulCLM (Ls i ΔF)) := fun i j ↦ by
        simp only [Latom, ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply, map_sub]
        simp only [Pi.sub_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          dotProduct (fForce i j) (HmulCLM (Ls i ΔF)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        simp only [dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [← Finset.sum_mul, ← Finset.sum_apply, hfForce_sum i, Pi.zero_apply, zero_mul]
      have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          dotProduct (fForce i j) (HmulCLM (Ls j ΔF)) = 0 := by
        have hswap : ∀ g : Fin N → Fin N → ℝ,
            (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j) =
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g j i := fun g ↦ by
          have hite : ∀ f : Fin N → Fin N → ℝ,
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
                ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else f i j := fun f ↦
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
              exact Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ ↦ rfl
          rw [hite g, Finset.sum_comm, hite fun i j ↦ g j i]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            by_cases h : i = j <;> simp [h, eq_comm]
        rw [hswap]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hf_col : ∑ c ∈ Finset.univ.erase j, fForce c j = 0 := by
          simp_rw [show ∀ c, fForce c j = -fForce j c from fun c ↦
            eamPairForceVec_swap hn Femb' φ' ψ' ψ (F * H₀) _ j c]
          rw [Finset.sum_neg_distrib, hfForce_sum j, neg_zero]
        simp only [dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [← Finset.sum_mul, ← Finset.sum_apply, hf_col, Pi.zero_apply, zero_mul]
      rw [h1, h2, sub_zero]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Lsep, add_apply,
      Pi.add_apply, mul_add, Finset.sum_add_distrib] at hLcell_eq ⊢
    rw [hLatom_zero]; simp only [mul_zero, add_zero]; exact hLcell_eq
  have hev : (fun G ↦ (periodicCellVolume H₀)⁻¹ *
      reducedEamEnergy Femb φ ψ nImg (s G) (msQueryCell G H₀)) =ᶠ[𝓝 F]
      fun G ↦ (periodicCellVolume H₀)⁻¹ * eamPotentialEnergy Femb φ ψ (G * H₀) nImg
        (fun m ↦ cartesianFromReduced (G * H₀) (s G m)) := by
    have hopen : IsOpen {G : Matrix (Fin 3) (Fin 3) ℝ | 0 < G.det} :=
      (continuous_id : Continuous fun G : Matrix (Fin 3) (Fin 3) ℝ ↦ G).matrix_det.isOpen_preimage
        (Set.Ioi 0) isOpen_Ioi
    filter_upwards [hopen.mem_nhds hF] with G hG
    rw [← reducedEamEnergy_mul_eq_msQueryCell Femb φ ψ nImg (s G) (isUnit_of_det_pos_three hG) H₀,
      reducedEamEnergy_def]
  have hfd_G : HasFDerivAt (fun G ↦ (periodicCellVolume H₀)⁻¹ *
      reducedEamEnergy Femb φ ψ nImg (s G) (msQueryCell G H₀)) Lfixed F := by
    have hfd_mul := (hfd_raw.const_mul (periodicCellVolume H₀)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext hL_eq)
    exact hfd_mul.congr_of_eventuallyEq hev
  exact ⟨Lfixed, hfd_G, hLfixed_pk1, fun ΔF ↦ (hLfixed_pk1 ΔF).trans
    (tensorColon_mul_symm_eq_greenLagrangeVar (isSymm_msEamPK2 Femb' φ' ψ' ψ nImg F H₀ (s F)) F
      ΔF)⟩

end MSConstitutiveQuery

/-! ### Part 2: Algorithm 2 (`alg:newton_fem_ms`) Quadrature Assembly and Frame Indifference -/

section CoupledNewtonIteration
section QuadDefs
variable {QP : Type*} [Fintype QP] (ω : QP → ℝ)
/-- Quadrature-integrated element internal nodal force
$\sum_q \omega_q \bm{B}_{I,q}^{\mathrm{T}}\bm{S}_q$. -/
def quadInternalNodalForce (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (gradNI : QP → Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ∑ q : QP, ω q • (lagrangianStrainDispMat (F q) (gradNI q))ᵀ.mulVec (Elasticity.voigtVec (S q))
theorem quadInternalNodalForce_def (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (gradNI : QP → Fin 3 → ℝ) :
    quadInternalNodalForce ω F S gradNI = ∑ q : QP, ω q •
      (lagrangianStrainDispMat (F q) (gradNI q))ᵀ.mulVec (Elasticity.voigtVec (S q)) := by rfl
@[simp, grind =] theorem quadInternalNodalForce_apply (F S : QP → Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI : QP → Fin 3 → ℝ) (c : Fin 3) : quadInternalNodalForce ω F S gradNI c = ∑ q : QP,
      ω q * ((lagrangianStrainDispMat (F q) (gradNI q))ᵀ.mulVec (Elasticity.voigtVec (S q)) c) := by
  simp [quadInternalNodalForce_def, Finset.sum_apply]
/-- Quadrature-integrated element tangent stiffness block
$\sum_q \omega_q\,(\bm{B}_{I,q}^{\mathrm{T}}\mathbb{C}_{T,q}\bm{B}_{K,q} + \hat{\bm{G}}_{IK,q})$. -/
def quadElementTangentBlock (CT : QP → Elasticity.FourthOrderTensor (Fin 3))
    (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : QP → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ q : QP, ω q • feTangentIntegrandBlock (CT q) (F q) (S q) (gradNI q) (gradNK q)
theorem quadElementTangentBlock_def (CT : QP → Elasticity.FourthOrderTensor (Fin 3))
    (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : QP → Fin 3 → ℝ) :
    quadElementTangentBlock ω CT F S gradNI gradNK =
      ∑ q : QP, ω q • feTangentIntegrandBlock (CT q) (F q) (S q) (gradNI q) (gradNK q) := by rfl
@[simp, grind =] theorem quadElementTangentBlock_apply
    (CT : QP → Elasticity.FourthOrderTensor (Fin 3)) (F S : QP → Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK : QP → Fin 3 → ℝ) (c e : Fin 3) :
    quadElementTangentBlock ω CT F S gradNI gradNK c e =
      ∑ q : QP, ω q * feTangentIntegrandBlock (CT q) (F q) (S q) (gradNI q) (gradNK q) c e := by
  simp [quadElementTangentBlock_def, Matrix.sum_apply]
end QuadDefs
section AlgTangentDefs
variable (S_map : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
  (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ)
/-- Symmetrized Miehe forward-difference algorithmic tangent moduli (Algorithm 2, steps 8--13). -/
def algTangentModuli : Elasticity.FourthOrderTensor (Fin 3) :=
  symmetrizeHookeTensor (fdTangentModuli S_map F δ)
theorem algTangentModuli_def :
    algTangentModuli S_map F δ = symmetrizeHookeTensor (fdTangentModuli S_map F δ) := by rfl
@[simp, grind =] theorem algTangentModuli_apply (i j k l : Fin 3) :
    algTangentModuli S_map F δ i j k l =
      symmetrizeHookeTensor (fdTangentModuli S_map F δ) i j k l := by rfl
/-- `algTangentModuli S_map F δ` unconditionally satisfies full Hooke symmetries. -/
theorem isHookeTensor_algTangentModuli :
    Elasticity.IsHookeTensor (algTangentModuli S_map F δ) := isHookeTensor_symmetrizeHookeTensor _
/-- The `6 × 6` Voigt matrix of `algTangentModuli S_map F δ` is unconditionally symmetric. -/
theorem voigtMatrix_algTangentModuli_isSymm :
    (Elasticity.voigtMatrixOfTensor (algTangentModuli S_map F δ)).IsSymm :=
  Elasticity.voigtMatrixOfTensor_isSymm
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_algTangentModuli S_map F δ)).2
end AlgTangentDefs
section NewtonUpdateDefs
variable {n : Type*} [Fintype n] [DecidableEq n] (D R : n → ℝ) (KT : Matrix n n ℝ)
/-- Coupled Newton--Raphson nodal displacement update $\bm{D}^h - (\bm{K}_T^h)^{-1}\bm{R}^h$. -/
def coupledNewtonUpdate : n → ℝ := D - KT⁻¹.mulVec R
theorem coupledNewtonUpdate_def : coupledNewtonUpdate D R KT = D - KT⁻¹.mulVec R := by rfl
@[simp, grind =] theorem coupledNewtonUpdate_apply (p : n) :
    coupledNewtonUpdate D R KT p = D p - KT⁻¹.mulVec R p := by rfl
end NewtonUpdateDefs

/-- Exact discrete quadrature internal virtual work identity. -/
theorem quadVirtualWork_eq_sum_quadInternalNodalForce {QP I : Type*} [Fintype QP] [Fintype I]
    (ω : QP → ℝ) (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (hS : ∀ q, (S q).IsSymm)
    (gradN : QP → I → Fin 3 → ℝ) (δd : I → Fin 3 → ℝ) :
    ∑ q : QP, ω q * tensorColon (S q)
        (greenLagrangeVar (F q) (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN q idx))) =
      ∑ idx : I, dotProduct (δd idx) (quadInternalNodalForce ω F S (fun q ↦ gradN q idx)) := by
  simp_rw [fun q ↦ tensorColon_greenLagrangeVar_vecMulVec_sum (hS q) (F q) (gradN q) δd,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [dotProduct, quadInternalNodalForce_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- Exact discrete quadrature linearization identity matching Algorithm 2 step 14. -/
theorem quadLinearizedForm_eq_sum_quadElementTangentBlock {QP I : Type*} [Fintype QP] [Fintype I]
    (ω : QP → ℝ) (CT : QP → Elasticity.FourthOrderTensor (Fin 3))
    (hCT : ∀ q, Elasticity.HasMinorSymm (CT q)) (F S : QP → Matrix (Fin 3) (Fin 3) ℝ)
    (hS : ∀ q, (S q).IsSymm) (gradN : QP → I → Fin 3 → ℝ) (δd Δd : I → Fin 3 → ℝ) :
    ∑ q : QP, ω q * (tensorColon (greenLagrangeVar (F q) (∑ idxI : I,
          Matrix.vecMulVec (δd idxI) (gradN q idxI))) (Elasticity.applyMatrix (CT q)
          (greenLagrangeVar (F q) (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN q idxK)))) +
        tensorColon (S q) (greenLagrangeSecondVar (∑ idxK : I,
          Matrix.vecMulVec (Δd idxK) (gradN q idxK)) (∑ idxI : I,
          Matrix.vecMulVec (δd idxI) (gradN q idxI)))) =
      ∑ idxI : I, ∑ idxK : I, dotProduct (δd idxI) ((quadElementTangentBlock ω CT F S
        (fun q ↦ gradN q idxI) (fun q ↦ gradN q idxK)).mulVec (Δd idxK)) := by
  simp_rw [fun q ↦ consistentLinearization_vecMulVec_sum (hCT q) (hS q) (F q) (gradN q) δd Δd,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idxI _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idxK _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, quadElementTangentBlock_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- Block transpose symmetry of `quadElementTangentBlock` for Hooke quadrature tangents. -/
theorem quadElementTangentBlock_transpose {QP : Type*} [Fintype QP] (ω : QP → ℝ)
    (CT : QP → Elasticity.FourthOrderTensor (Fin 3)) (hCT : ∀ q, Elasticity.IsHookeTensor (CT q))
    (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : QP → Fin 3 → ℝ) :
    (quadElementTangentBlock ω CT F S gradNK gradNI)ᵀ =
      quadElementTangentBlock ω CT F S gradNI gradNK := by
  simp only [quadElementTangentBlock_def, Matrix.transpose_sum, Matrix.transpose_smul]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [feTangentIntegrandBlock_transpose (hCT q) (S q) (F q) (gradNI q) (gradNK q)]
/-- Unconditional block transpose symmetry of `quadElementTangentBlock` with `algTangentModuli`. -/
theorem quadElementTangentBlock_transpose_algTangentModuli {QP : Type*} [Fintype QP] (ω : QP → ℝ)
    (S_map : QP → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F S : QP → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (gradNI gradNK : QP → Fin 3 → ℝ) :
    (quadElementTangentBlock ω (fun q ↦ algTangentModuli (S_map q) (F q) δ) F S gradNK gradNI)ᵀ =
      quadElementTangentBlock ω (fun q ↦ algTangentModuli (S_map q) (F q) δ) F S gradNI gradNK :=
  quadElementTangentBlock_transpose ω _ (fun q ↦ isHookeTensor_algTangentModuli (S_map q) (F q) δ)
    F S gradNI gradNK
/-- **Global tangent stiffness symmetry** (Algorithm 2). -/
theorem coupledGlobalStiffness_isSymm {Elem LocalNode GlobalNode QP : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode] [Fintype QP]
    (conn : Elem → LocalNode → GlobalNode) (ω : Elem → QP → ℝ)
    (S_map : Elem → QP → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F S : Elem → QP → Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ)
    (gradN : Elem → QP → LocalNode → Fin 3 → ℝ) :
    (assembleGlobalStiffness conn fun e idxI idxK ↦ quadElementTangentBlock (ω e)
      (fun q ↦ algTangentModuli (S_map e q) (F e q) δ) (F e) (S e) (fun q ↦ gradN e q idxI)
      (fun q ↦ gradN e q idxK)).IsSymm :=
  assembleGlobalStiffness_transpose conn _ fun e idxI idxK ↦
    quadElementTangentBlock_transpose_algTangentModuli (ω e) (S_map e) (F e) (S e) δ
      (fun q ↦ gradN e q idxI) (fun q ↦ gradN e q idxK)

/-- **Global Newton--Raphson step equivalence**: when `KT` is invertible, `ΔD` solves the
assembled linearized virtual work equation iff `D + ΔD = coupledNewtonUpdate D R KT`. -/
theorem coupledNewtonStep_linear_solve_eq {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [Fintype GlobalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (fIntElem fExtElem : Elem → LocalNode → Fin 3 → ℝ)
    (hKT : IsUnit (assembleGlobalStiffness conn kElem)) (D ΔD : GlobalNode × Fin 3 → ℝ) :
    (∀ δD, assembledLinearizedForm conn kElem (fun e idx ↦ fIntElem e idx - fExtElem e idx)
        δD ΔD = 0) ↔
      D + ΔD = coupledNewtonUpdate D (assembleGlobalResidual conn fIntElem fExtElem)
        (assembleGlobalStiffness conn kElem) := by
  rw [assembledLinearizedForm_eq_zero_iff_mulVec, newton_increment_solve_of_isUnit hKT,
    coupledNewtonUpdate_def, sub_eq_add_neg]
  exact ⟨fun h ↦ by rw [h], fun h ↦ add_left_cancel h⟩

section TangentFrameIndiff
variable {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
  (hF : IsUnit F) (δ : ℝ)
include hQ₀ hF
/-- Left-`O(3)` equivariance of Miehe's deformation-gradient perturbation increment. -/
theorem perturbationDeltaF_mul_of_mem_orthogonalGroup (k l : Fin 3) :
    perturbationDeltaF (Q₀ * F) δ k l = Q₀ * perturbationDeltaF F δ k l := by
  have hinv : (Q₀ * F)⁻¹ = F⁻¹ * Q₀ᵀ := Matrix.inv_eq_left_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ᵀ, transpose_mul_self_of_mem_orthogonalGroup_three
      hQ₀, Matrix.one_mul, Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).mp hF)]
  rw [perturbationDeltaF_def, perturbationDeltaF_def, hinv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_assoc]
/-- Left-`O(3)` equivariance of Miehe's perturbed deformation gradient. -/
theorem perturbedDeformationGrad_mul_of_mem_orthogonalGroup (k l : Fin 3) :
    perturbedDeformationGrad (Q₀ * F) δ k l = Q₀ * perturbedDeformationGrad F δ k l := by
  rw [perturbedDeformationGrad_def, perturbedDeformationGrad_def,
    perturbationDeltaF_mul_of_mem_orthogonalGroup hQ₀ hF, Matrix.mul_add]
/-- Material frame indifference of `fdTangentModuli` for any left-`Q₀`-invariant PK2 stress map. -/
theorem fdTangentModuli_mul_of_mem_orthogonalGroup
    {S_map : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : ∀ G, IsUnit G → S_map (Q₀ * G) = S_map G)
    (hpert : ∀ k l : Fin 3, IsUnit (perturbedDeformationGrad F δ k l)) :
    fdTangentModuli S_map (Q₀ * F) δ = fdTangentModuli S_map F δ := funext fun i ↦ funext fun j ↦
  funext fun k ↦ funext fun l ↦ by
    rw [fdTangentModuli_apply, fdTangentModuli_apply,
      perturbedDeformationGrad_mul_of_mem_orthogonalGroup hQ₀ hF, hinv _ (hpert k l), hinv F hF]
/-- Material frame indifference of `algTangentModuli` for any left-`Q₀`-invariant PK2 map. -/
theorem algTangentModuli_mul_of_mem_orthogonalGroup
    {S_map : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : ∀ G, IsUnit G → S_map (Q₀ * G) = S_map G)
    (hpert : ∀ k l : Fin 3, IsUnit (perturbedDeformationGrad F δ k l)) :
    algTangentModuli S_map (Q₀ * F) δ = algTangentModuli S_map F δ := by
  rw [algTangentModuli_def, algTangentModuli_def,
    fdTangentModuli_mul_of_mem_orthogonalGroup hQ₀ hF δ hinv hpert]
end TangentFrameIndiff
/-- **Exact `SO(3)` material frame indifference of the coupled EAM algorithmic tangent moduli**. -/
theorem algTangentModuli_msEamPK2_mul_of_mem_specialOrthogonalGroup {N : ℕ}
    {Q₀ F : Matrix (Fin 3) (Fin 3) ℝ} (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : IsUnit F) (Femb' φ' ψ' ψ : ℝ → ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (H₀ : Matrix (Fin 3) (Fin 3) ℝ) (sStar : Fin N → Fin 3 → ℝ) (δ : ℝ)
    (hpert : ∀ k l : Fin 3, IsUnit (perturbedDeformationGrad F δ k l)) :
    algTangentModuli (fun G ↦ msEamPK2 Femb' φ' ψ' ψ nImg G H₀ sStar) (Q₀ * F) δ =
      algTangentModuli (fun G ↦ msEamPK2 Femb' φ' ψ' ψ nImg G H₀ sStar) F δ :=
  algTangentModuli_mul_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp hQ₀).1 hF δ
    (fun _ hG ↦ msEamPK2_mul_of_mem_specialOrthogonalGroup hQ₀ hG Femb' φ' ψ' ψ nImg H₀ sStar)
    hpert

end CoupledNewtonIteration

/-! ### Part 3: Homogeneous 8-Gauss-Point `Q₁` Consistency and End-to-End 3D EAM Witness -/

section HomogeneousWitness
/-- The 8 two-point Gauss--Legendre quadrature nodes on the reference unit cube `[0, 1]³`. -/
def hexGaussPoint (w : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun j ↦ (1 + (if w j then (1 : ℝ) else -1) / Real.sqrt 3) / 2
theorem hexGaussPoint_def (w : Fin 3 → Bool) :
    hexGaussPoint w = fun j ↦ (1 + (if w j then (1 : ℝ) else -1) / Real.sqrt 3) / 2 := by rfl
@[simp, grind =] theorem hexGaussPoint_apply (w : Fin 3 → Bool) (j : Fin 3) :
    hexGaussPoint w j = (1 + (if w j then (1 : ℝ) else -1) / Real.sqrt 3) / 2 := by rfl
/-- Every Gauss--Legendre node lies strictly inside the open reference cube `(0, 1)³`. -/
theorem hexGaussPoint_mem_Ioo (w : Fin 3 → Bool) (j : Fin 3) :
    0 < hexGaussPoint w j ∧ hexGaussPoint w j < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv := inv_lt_one_of_one_lt₀ h1; have hpos := inv_pos.mpr (lt_trans zero_lt_one h1)
  rw [hexGaussPoint_apply]; cases w j <;> simp [div_eq_mul_inv] <;> constructor <;> linarith
/-- The 8 uniform Gauss--Legendre weights on `[0, 1]³` sum to unit volume `1`. -/
theorem sum_hexGaussWeight : ∑ _w : Fin 3 → Bool, (1 / 8 : ℝ) = 1 := by simp

/-- Explicit gradient $\nabla N_v(\xi)$ of the `v`-th trilinear `Q₁` hexahedral shape function. -/
def hexQ1Grad (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ (if v a then (1 : ℝ) else -1) * ∏ j ∈ Finset.univ.erase a, if v j then ξ j else 1 - ξ j
theorem hexQ1Grad_def (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) : hexQ1Grad v ξ = fun a ↦
    (if v a then (1 : ℝ) else -1) * ∏ j ∈ Finset.univ.erase a, if v j then ξ j else 1 - ξ j := by
  rfl
@[simp, grind =] theorem hexQ1Grad_apply (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) (a : Fin 3) :
    hexQ1Grad v ξ a = (if v a then (1 : ℝ) else -1) *
      ∏ j ∈ Finset.univ.erase a, if v j then ξ j else 1 - ξ j := by rfl
/-- Exact partial Fréchet derivative of `hexQ1Shape v` at `ξ` in coordinate direction `a`. -/
theorem fderiv_hexQ1Shape_single (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) (a : Fin 3) :
    fderiv ℝ (hexQ1Shape v) ξ (Pi.single a 1) = hexQ1Grad v ξ a := by
  let Lg : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j ↦
    (if v j then (1 : ℝ) else -1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x ↦ (if v j then (0 : ℝ) else 1) + Lg j x
  have hg_eq : ∀ j x, g j x = if v j then x j else 1 - x j := fun j x ↦ by
    cases hv : v j <;> simp [g, Lg, hv, sub_eq_add_neg]
  have hg : ∀ j : Fin 3, HasFDerivAt (g j) (Lg j) ξ := fun j ↦
    (Lg j).hasFDerivAt.const_add (if v j then (0 : ℝ) else 1)
  have hprod : hexQ1Shape v = fun x ↦ g 0 x * (g 1 x * g 2 x) := funext fun x ↦ by
    rw [hexQ1Shape_apply, Fin.prod_univ_three, mul_assoc, hg_eq, hg_eq, hg_eq]
  rw [hprod, ((hg 0).fun_mul ((hg 1).fun_mul (hg 2))).fderiv]
  simp only [add_apply, smul_apply, Lg, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, hg_eq, hexQ1Grad_apply]
  have he : Finset.univ.erase (0 : Fin 3) = {1, 2} ∧ Finset.univ.erase (1 : Fin 3) = {0, 2} ∧
      Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases a <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
    simp [he.1, he.2.1, he.2.2, hv0, hv1, hv2] <;> ring

/-- **Homogeneous 8-Gauss-point deformation gradient consistency** (Subsection 6.1). -/
theorem homogeneous_hexQ1_deformationGrad (u₀ : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ)
    (w : Fin 3 → Bool) :
    1 + jacobianMat (feInterpolate hexQ1Shape (fun v ↦ u₀.mulVec (hexVertex v) + c₀))
      (hexGaussPoint w) = 1 + u₀ := by rw [jacobianMat_feInterpolate_hexQ1Shape]
/-- **Cauchy--Born homogeneous 8-Gauss-point constitutive uniformity** across all 8 Gauss points. -/
theorem homogeneous_hexQ1_msEam_uniform {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (H₀ u₀ : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ)
    (sStar : Fin N → Fin 3 → ℝ) (δ : ℝ) (w : Fin 3 → Bool) :
    let Fq := 1 + jacobianMat (feInterpolate hexQ1Shape (fun v ↦ u₀.mulVec (hexVertex v) + c₀))
      (hexGaussPoint w)
    msEamCauchyStress Femb' φ' ψ' ψ nImg Fq H₀ sStar =
        msEamCauchyStress Femb' φ' ψ' ψ nImg (1 + u₀) H₀ sStar ∧
      msEamPK2 Femb' φ' ψ' ψ nImg Fq H₀ sStar =
        msEamPK2 Femb' φ' ψ' ψ nImg (1 + u₀) H₀ sStar ∧
      algTangentModuli (fun G ↦ msEamPK2 Femb' φ' ψ' ψ nImg G H₀ sStar) Fq δ =
        algTangentModuli (fun G ↦ msEamPK2 Femb' φ' ψ' ψ nImg G H₀ sStar) (1 + u₀) δ := by
  simp only [homogeneous_hexQ1_deformationGrad, and_self]

private lemma sum_fin3_erase {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j =
      (f 0 1 + f 0 2) + (f 1 0 + f 1 2) + (f 2 0 + f 2 1) := by
  have he : Finset.univ.erase (0 : Fin 3) = {1, 2} ∧ Finset.univ.erase (1 : Fin 3) = {0, 2} ∧
      Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  simp [Fin.sum_univ_three, he.1, he.2.1, he.2.2]

/-- **End-to-end 3D hexahedral--EAM coupled non-vacuity witness** (Section 5, Subsection 6.1,
Algorithms 1--2): on an 8-node `Q₁` hexahedral element with 8 Gauss--Legendre points under
uniaxial stretch `F = diag(2, 1, 1)` and a 3-atom periodic ring in `H₀ = 3 I` with harmonic pair
potential `φ(r) = (r - 1)² / 2`, `sStar` globally minimizes the gauge-pinned reduced EAM
potential, satisfies zero Cartesian force on all 3 atoms, yields nonzero tensile stresses
`σ_MS = (1 / 9) e₀ ⊗ e₀` and `S = (1 / 18) e₀ ⊗ e₀`, has Hooke algorithmic tangent
`ℂ_T 0 0 0 0 = 1 / 81` at `δ = 1 / 2`, symmetric `K_T^h`, and nonzero nodal reaction `1 / 36`. -/
theorem exists_coupled_hexQ1_eam_witness :
    let Fq : (Fin 3 → Bool) → Matrix (Fin 3) (Fin 3) ℝ := fun w ↦ 1 + jacobianMat
      (feInterpolate hexQ1Shape (fun v ↦ (Matrix.single 0 0 (1 : ℝ)).mulVec (hexVertex v)))
      (hexGaussPoint w)
    let H₀ : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • 1
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
    let H : Matrix (Fin 3) (Fin 3) ℝ := msQueryCell F H₀
    let nImg : Fin 3 → Fin 3 → Fin 3 → ℤ := fun i j ↦
      if i = 2 ∧ j = 0 then ![1, 0, 0] else if i = 0 ∧ j = 2 then ![-1, 0, 0] else 0
    let sStar : Fin 3 → Fin 3 → ℝ :=
      ![![(1 / 6 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1 / 2], ![5 / 6, 1 / 2, 1 / 2]]
    let φ : ℝ → ℝ := fun r ↦ (r - 1) ^ 2 / 2
    let φ' : ℝ → ℝ := fun r ↦ r - 1
    let xStar := msQueryAffinePredictor F H₀ sStar
    let S_map : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun G ↦ msEamPK2 0 φ' 0 0 nImg G H₀ sStar
    let KT := assembleGlobalStiffness (fun (_ : Unit) (v : Fin 3 → Bool) ↦ v) fun _ idxI idxK ↦
      quadElementTangentBlock (fun _ ↦ (1 / 8 : ℝ)) (fun q ↦ algTangentModuli S_map (Fq q) (1 / 2))
        Fq (fun q ↦ S_map (Fq q)) (fun q ↦ hexQ1Grad idxI (hexGaussPoint q))
        (fun q ↦ hexQ1Grad idxK (hexGaussPoint q))
    let Fint := assembleGlobalVector (fun (_ : Unit) (v : Fin 3 → Bool) ↦ v) fun _ idxI ↦
      quadInternalNodalForce (fun _ ↦ (1 / 8 : ℝ)) Fq (fun q ↦ S_map (Fq q))
        (fun q ↦ hexQ1Grad idxI (hexGaussPoint q))
    (∀ w, Fq w = F) ∧ 0 < F.det ∧ 0 < H.det ∧ IsAntisymmImageTable nImg ∧
      sStar ∈ gaugePinnedReducedSet 3 0 (sStar 0) ∧
      IsMinOn (reducedPotential (fun x H' ↦ eamPotentialEnergy 0 φ 0 H' nImg x) H)
        (gaugePinnedReducedSet 3 0 (sStar 0)) sStar ∧
      (∀ i : Fin 3, fderiv ℝ (fun y : Fin 3 → ℝ ↦
        eamPotentialEnergy 0 φ 0 H nImg (Function.update xStar i y)) (xStar i) = 0) ∧
      msEamCauchyStress 0 φ' 0 0 nImg F H₀ sStar = (1 / 9 : ℝ) • Matrix.single 0 0 1 ∧
      S_map F = (1 / 18 : ℝ) • Matrix.single 0 0 1 ∧
      Elasticity.IsHookeTensor (algTangentModuli S_map F (1 / 2)) ∧
      algTangentModuli S_map F (1 / 2) 0 0 0 0 = 1 / 81 ∧
      KT.IsSymm ∧ Fint (fun _ ↦ true, 0) = 1 / 36 := by
  intro Fq H₀ F H nImg sStar φ φ' xStar S_map KT Fint
  have hn : IsAntisymmImageTable nImg := isAntisymmImageTable_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext a <;> fin_cases a <;> simp [nImg]
  have hdiag : ∀ {α : ℝ}, 0 < α → let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![α, 1, 1]
      msQueryCell G H₀ = Matrix.diagonal ![3 * α, 3, 3] ∧ (∀ i j : Fin 3, j ≠ i →
        selectedDist (msQueryCell G H₀) nImg (msQueryAffinePredictor G H₀ sStar) i j = α) ∧
      msEamCauchyStress 0 φ' 0 0 nImg G H₀ sStar = ((α - 1) / 9) • Matrix.single 0 0 1 ∧
      S_map G = ((α - 1) / (9 * α)) • Matrix.single 0 0 1 := by
    intro α hα; dsimp only; set G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![α, 1, 1]
    have hGtri : IsUpperTriangularPosDiag G := isUpperTriangularPosDiag_iff.mpr
      ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [G],
        fun i ↦ by fin_cases i <;> simp [G, hα]⟩
    obtain ⟨_, hR⟩ := eq_qrRot_and_eq_qrStretch_of_mul_eq (Submonoid.one_mem _) hGtri
      (Matrix.one_mul G)
    have hcell : msQueryCell G H₀ = Matrix.diagonal ![3 * α, 3, 3] := by
      rw [msQueryCell_def, ← hR, deformedCellMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [G, H₀, Matrix.mul_apply, Fin.sum_univ_three]; ring
    set Hg := msQueryCell G H₀; set xg := msQueryAffinePredictor G H₀ sStar
    have hs_pos : selectedSepVec Hg nImg xg 0 1 = ![α, 0, 0] ∧
        selectedSepVec Hg nImg xg 1 2 = ![α, 0, 0] ∧
        selectedSepVec Hg nImg xg 2 0 = ![α, 0, 0] := by
      refine ⟨?_, ?_, ?_⟩ <;> (ext a; fin_cases a <;>
        simp [selectedSepVec_apply, xg, Hg, hcell, sStar, nImg, Fin.sum_univ_three]; ring)
    have hd_pos : ∀ i j, selectedSepVec Hg nImg xg i j = ![α, 0, 0] →
        selectedDist Hg nImg xg i j = α := fun i j hsep ↦ by
      rw [selectedDist_def, periodicDist_eq_sqrt, Fin.sum_univ_three]
      have ha : ∀ a, periodicSepVec Hg (xg i) (xg j) (nImg i j) a = ![α, 0, 0] a :=
        fun a ↦ by rw [← selectedSepVec_def]; exact congrFun hsep a
      simp_rw [ha]; simp [Real.sqrt_sq hα.le]
    have hdist_all : ∀ i j : Fin 3, j ≠ i → selectedDist Hg nImg xg i j = α := fun i j hji ↦ by
      fin_cases i <;> fin_cases j <;> (first
        | exact absurd rfl hji
        | exact hd_pos 0 1 hs_pos.1 | exact hd_pos 1 2 hs_pos.2.1 | exact hd_pos 2 0 hs_pos.2.2
        | (rw [selectedDist_swap hn]; exact hd_pos 2 0 hs_pos.2.2)
        | (rw [selectedDist_swap hn]; exact hd_pos 0 1 hs_pos.1)
        | (rw [selectedDist_swap hn]; exact hd_pos 1 2 hs_pos.2.1))
    have hforce : ∀ i j : Fin 3, j ≠ i → eamPairForceVec 0 φ' 0 0 Hg nImg xg i j =
        (-(α - 1) / α) • selectedSepVec Hg nImg xg i j := fun i j hji ↦ by
      rw [eamPairForceVec_def, eamPairForceScalar_def, hdist_all i j hji]; simp [φ']
    have hvir : eamVirialTensor 0 φ' 0 0 Hg nImg xg = (-3 * α * (α - 1)) • Matrix.single 0 0 1 := by
      ext a b; rw [eamVirialTensor_def, pairVirialTensor_apply, sum_fin3_erase,
        hforce 0 1 (by decide), hforce 0 2 (by decide), hforce 1 0 (by decide),
        hforce 1 2 (by decide), hforce 2 0 (by decide), hforce 2 1 (by decide),
        selectedSepVec_swap hn Hg xg 2 0, selectedSepVec_swap hn Hg xg 0 1,
        selectedSepVec_swap hn Hg xg 1 2, hs_pos.1, hs_pos.2.1, hs_pos.2.2]
      fin_cases a <;> fin_cases b <;> simp [smul_eq_mul]; field_simp [hα.ne']; ring
    have hσ : msEamCauchyStress 0 φ' 0 0 nImg G H₀ sStar = ((α - 1) / 9) • Matrix.single 0 0 1 := by
      rw [msEamCauchyStress_def, eamVirialCauchyStress_def, virialCauchyStress_def, hvir,
        periodicCellVolume_def, show msQueryCell G H₀ = Matrix.diagonal ![3 * α, 3, 3] from hcell,
        Matrix.det_diagonal, Fin.prod_univ_three, smul_smul]
      congr 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hα.ne']; ring
    have hGinv : G⁻¹ = Matrix.diagonal ![α⁻¹, 1, 1] := Matrix.inv_eq_left_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ hα.ne']
    have hS : S_map G = ((α - 1) / (9 * α)) • Matrix.single 0 0 1 := by
      rw [show S_map G = msEamPK2 0 φ' 0 0 nImg G H₀ sStar from rfl, msEamPK2_def, hσ,
        msQueryPK2_def, ← hR, hGinv, Matrix.det_diagonal, Fin.prod_univ_three]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]; field_simp [hα.ne']
    exact ⟨hcell, hdist_all, hσ, hS⟩
  have hFq : ∀ w, Fq w = F := fun w ↦ by
    have h1u : 1 + Matrix.single 0 0 (1 : ℝ) = F := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.single_apply]
    simpa [Fq, h1u] using homogeneous_hexQ1_deformationGrad (Matrix.single 0 0 1) 0 w
  have hFdet : 0 < F.det := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hH₀det : 0 < H₀.det := by rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  obtain ⟨hcell2, hdist2, hσ2, hS2⟩ := hdiag (by norm_num : (0 : ℝ) < 2)
  have hH6 : H = Matrix.diagonal ![6, 3, 3] := by
    simpa [H, F, show (3 : ℝ) * 2 = 6 by norm_num] using hcell2
  have hσ2' : msEamCauchyStress 0 φ' 0 0 nImg F H₀ sStar = (1 / 9 : ℝ) • Matrix.single 0 0 1 := by
    simpa [F, show ((2 : ℝ) - 1) / 9 = 1 / 9 by norm_num] using hσ2
  have hS2' : S_map F = (1 / 18 : ℝ) • Matrix.single 0 0 1 := by
    simpa [F, show ((2 : ℝ) - 1) / (9 * 2) = 1 / 18 by norm_num] using hS2
  have hmem : sStar ∈ gaugePinnedReducedSet 3 0 (sStar 0) := mem_gaugePinnedReducedSet_iff.mpr
    ⟨fun i ↦ mem_unitReducedCell_iff.mpr fun a ↦ by
      fin_cases i <;> fin_cases a <;> norm_num [sStar], rfl⟩
  have hmin : IsMinOn (reducedPotential (fun x H' ↦ eamPotentialEnergy 0 φ 0 H' nImg x) H)
      (gaugePinnedReducedSet 3 0 (sStar 0)) sStar := fun s' _ ↦ by
    have heval : ∀ s : Fin 3 → Fin 3 → ℝ, let x := fun i ↦ cartesianFromReduced H (s i)
        reducedPotential (fun x H' ↦ eamPotentialEnergy 0 φ 0 H' nImg x) H s =
          φ (selectedDist H nImg x 0 1) + φ (selectedDist H nImg x 1 2) +
            φ (selectedDist H nImg x 2 0) := fun s ↦ by
      dsimp only; rw [reducedPotential_def, eamPotentialEnergy_def, sum_fin3_erase]
      simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
      rw [selectedDist_swap hn H _ 0 2, selectedDist_swap hn H _ 0 1,
        selectedDist_swap hn H _ 1 2]; ring
    let x' := fun i ↦ cartesianFromReduced H (s' i)
    have hcomp_le : ∀ i j : Fin 3, selectedSepVec H nImg x' i j 0 ≤ selectedDist H nImg x' i j :=
      fun i j ↦ by
        rw [selectedDist_def, periodicDist_eq_sqrt, ← selectedSepVec_def]
        exact (le_abs_self _).trans (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 3))))
    set a := selectedDist H nImg x' 0 1; set b := selectedDist H nImg x' 1 2
    set c := selectedDist H nImg x' 2 0
    have hsum : 6 ≤ a + b + c := by
      have h20 : x' 0 0 - x' 2 0 + 6 ≤ c := (show x' 0 0 - x' 2 0 + 6 =
        selectedSepVec H nImg x' 2 0 0 by
          simp [selectedSepVec_apply, nImg, hH6, Fin.sum_univ_three]).le.trans (hcomp_le 2 0)
      linarith [show x' 1 0 - x' 0 0 ≤ a by simpa [selectedSepVec_apply, nImg] using hcomp_le 0 1,
        show x' 2 0 - x' 1 0 ≤ b by simpa [selectedSepVec_apply, nImg] using hcomp_le 1 2]
    change reducedPotential _ H sStar ≤ reducedPotential _ H s'; rw [heval sStar, heval s']
    change φ (selectedDist H nImg xStar 0 1) + φ (selectedDist H nImg xStar 1 2) +
      φ (selectedDist H nImg xStar 2 0) ≤ φ a + φ b + φ c
    rw [hdist2 0 1 (by decide), hdist2 1 2 (by decide), hdist2 2 0 (by decide)]; simp only [φ]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a + b + c - 6)]
  have hgrad_zero : ∀ i : Fin 3, fderiv ℝ (fun y : Fin 3 → ℝ ↦
      eamPotentialEnergy 0 φ 0 H nImg (Function.update xStar i y)) (xStar i) = 0 := by
    let Lsep : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun i j ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i
    exact msQueryCell_firstOrderOptimality_all_atoms hFdet hH₀det hmem hmin.isLocalMinOn
      (fun i _ a _ ↦ by fin_cases i <;> fin_cases a <;> norm_num [sStar])
      (fun c ↦ eamPotentialEnergy_translate 0 φ 0 H nImg xStar c)
      (hasFDerivAt_eamPotentialEnergy_of_sep (Femb := (0 : ℝ → ℝ)) (Femb' := 0) (φ := φ) (φ' := φ')
        (ψ := (0 : ℝ → ℝ)) (ψ' := 0) (H := fun _ ↦ H) (x := fun t ↦ t) (Lsep := Lsep) hn
        (fun i j ↦ by simp [Lsep]) (fun i j hji ↦ by rw [hdist2 i j hji]; norm_num)
        (fun i j _ ↦ by
          rw [show (fun x : Fin 3 → Fin 3 → ℝ ↦ selectedSepVec H nImg x i j) =
            fun x ↦ Lsep i j x + H.mulVec (fun a ↦ (nImg i j a : ℝ)) from funext fun _ ↦ by
              rw [selectedSepVec_def, periodicSepVec_def]; rfl]
          exact (Lsep i j).hasFDerivAt.add_const _) (fun _ ↦ hasDerivAt_const _ (0 : ℝ))
        (fun i j _ ↦ ((((hasDerivAt_id _).sub_const (1 : ℝ)).pow 2).div_const 2).congr_deriv
          (by simp [φ'])) (fun _ _ _ ↦ hasDerivAt_const _ (0 : ℝ))).differentiableAt
  have hCT0000 : algTangentModuli S_map F (1 / 2) 0 0 0 0 = 1 / 81 := by
    have hFinv : F⁻¹ = Matrix.diagonal ![1 / 2, 1, 1] := Matrix.inv_eq_left_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_three]
    have hpert00 : perturbedDeformationGrad F (1 / 2) 0 0 = Matrix.diagonal ![9 / 4, 1, 1] := by
      rw [perturbedDeformationGrad_def, perturbationDeltaF_def, hFinv]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, basisOuterSymm_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, Fin.sum_univ_three]
    obtain ⟨_, _, _, hS94⟩ := hdiag (by norm_num : (0 : ℝ) < 9 / 4)
    simp only [algTangentModuli_apply, symmetrizeHookeTensor_apply, symmetrizeMinorTensor_apply,
      fdTangentModuli_apply, hpert00, hS94, hS2', Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]; norm_num
  have hFint_val : Fint (fun _ ↦ true, 0) = 1 / 36 := by
    simp only [Fint, assembleGlobalVector_apply, Fintype.sum_unique, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, quadInternalNodalForce_apply]
    have hgrad_true : ∀ q : Fin 3 → Bool, hexQ1Grad (fun _ ↦ true) (hexGaussPoint q) 0 =
        hexGaussPoint q 1 * hexGaussPoint q 2 := fun q ↦ by
      rw [hexQ1Grad_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]; simp; ring
    have hterm : ∀ q : Fin 3 → Bool, (1 / 8 : ℝ) * ((lagrangianStrainDispMat (Fq q)
        (hexQ1Grad (fun _ ↦ true) (hexGaussPoint q)))ᵀ.mulVec (Elasticity.voigtVec (S_map (Fq q)))
        0) = (1 / 72 : ℝ) * (hexGaussPoint q 1 * hexGaussPoint q 2) := fun q ↦ by
      rw [hFq q, hS2']
      simp [-hexQ1Grad_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_six,
        lagrangianStrainDispMat_apply, Elasticity.voigtVec_apply, Matrix.single_apply, F,
        hgrad_true q]; ring
    let g : Fin 3 → Bool → ℝ := fun j b ↦
      if j = 0 then 1 else (1 + (if b then (1 : ℝ) else -1) / Real.sqrt 3) / 2
    have hsum_q : ∑ q : Fin 3 → Bool, hexGaussPoint q 1 * hexGaussPoint q 2 = 2 := by
      simp_rw [show ∀ q : Fin 3 → Bool, hexGaussPoint q 1 * hexGaussPoint q 2 =
        ∏ j : Fin 3, g j (q j) from fun q ↦ by
          rw [Fin.prod_univ_three]; simp [g, hexGaussPoint_apply]]
      rw [← Fintype.prod_sum g, Fin.prod_univ_three]; simp [g]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_q]; norm_num
  exact ⟨hFq, hFdet, det_msQueryCell_pos hFdet hH₀det, hn, hmem, hmin, hgrad_zero, hσ2', hS2',
    isHookeTensor_algTangentModuli S_map F (1 / 2), hCT0000,
    coupledGlobalStiffness_isSymm _ _ _ _ _ _ _, hFint_val⟩
end HomogeneousWitness
end Papers.arxiv_2605_25286
end

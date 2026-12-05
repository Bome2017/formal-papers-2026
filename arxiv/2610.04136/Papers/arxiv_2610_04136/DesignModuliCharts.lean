module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.RotatedDesignModuli
public import PaperLib.Geometry.Euclidean.CayleyTransform
public import PaperLib.Geometry.Euclidean.RigidMotion
public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Matrix Correspondence and Explicit Cayley Charts on `SO(V)`

Explicit matrix identifications, Lie algebra dimension formulas,
and local Euclidean Cayley charts on `TauCeti.specialOrthogonalGroup V` and `SO(V)^{s-1}` (since
Mathlib does not supply `Unitary.instIsManifold`) for Theorem 1.6(iii) of `arXiv:2610.04136v1`
(*Continuous Families of
Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.unitaryHomeomorphMatrix`,
  `Papers.arxiv_2610_04136.compactSpace_unitary_clm`,
  `Papers.arxiv_2610_04136.soHomeomorphMatrix`,
  `Papers.arxiv_2610_04136.compactSpace_specialOrthogonalGroup`.
* `Papers.arxiv_2610_04136.skewSymmetricLinearEquivMatrix`,
  `Papers.arxiv_2610_04136.finrank_skewSymmetricLinearSubmodule_eq`,
  `Papers.arxiv_2610_04136.finrank_pi_skewSymmetricLinearSubmodule_eq`.
* `Papers.arxiv_2610_04136.orthCayleyDomain`,
  `Papers.arxiv_2610_04136.orthCayleyHomeomorph`,
  `Papers.arxiv_2610_04136.soCayleyDomain`,
  `Papers.arxiv_2610_04136.soCayleyChart`,
  `Papers.arxiv_2610_04136.relCayleyDomain`,
  `Papers.arxiv_2610_04136.relCayleyChart`,
  `Papers.arxiv_2610_04136.exists_compact_cayleyBox_nhds`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  Theorem 1.6(iii).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open TauCeti
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Matrix Topology

/-! ### 1. Matrix correspondence and Lie algebra link -/

section UnitaryMatrixBridge

section WithSpace

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private def clmLinearEquivMatrix (b : OrthonormalBasis (Fin d) ℝ V) :
    (V →L[ℝ] V) ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (LinearMap.toContinuousLinearMap (E := V) (F' := V)).symm.trans
    (LinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearEquiv

private lemma clmLinearEquivMatrix_apply (b : OrthonormalBasis (Fin d) ℝ V)
    (T : V →L[ℝ] V) :
    clmLinearEquivMatrix b T = LinearMap.toMatrixOrthonormal b T.toLinearMap := rfl

private lemma clmLinearEquivMatrix_one (b : OrthonormalBasis (Fin d) ℝ V) :
    clmLinearEquivMatrix b 1 = 1 :=
  (LinearMap.toMatrixOrthonormal b).map_one

private lemma clmLinearEquivMatrix_mul (b : OrthonormalBasis (Fin d) ℝ V)
    (T₁ T₂ : V →L[ℝ] V) :
    clmLinearEquivMatrix b (T₁ * T₂) =
      clmLinearEquivMatrix b T₁ * clmLinearEquivMatrix b T₂ :=
  (LinearMap.toMatrixOrthonormal b).map_mul T₁.toLinearMap T₂.toLinearMap

private lemma clmLinearEquivMatrix_star (b : OrthonormalBasis (Fin d) ℝ V)
    (T : V →L[ℝ] V) :
    clmLinearEquivMatrix b (star T) = (clmLinearEquivMatrix b T)ᴴ := by
  ext i j
  rw [clmLinearEquivMatrix_apply, LinearMap.toMatrixOrthonormal_apply_apply,
    Matrix.conjTranspose_apply, clmLinearEquivMatrix_apply,
    LinearMap.toMatrixOrthonormal_apply_apply]
  change ⟪b i, (ContinuousLinearMap.adjoint T) (b j)⟫ = star ⟪b j, T (b i)⟫
  rw [star_trivial ⟪b j, T (b i)⟫, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma continuous_clmLinearEquivMatrix (b : OrthonormalBasis (Fin d) ℝ V) :
    Continuous (clmLinearEquivMatrix b) :=
  (clmLinearEquivMatrix b).toLinearMap.continuous_of_finiteDimensional

private lemma continuous_clmLinearEquivMatrix_symm (b : OrthonormalBasis (Fin d) ℝ V) :
    Continuous (clmLinearEquivMatrix b).symm :=
  (clmLinearEquivMatrix b).symm.toLinearMap.continuous_of_finiteDimensional

private lemma mem_unitary_clm_iff_mem_unitaryGroup (b : OrthonormalBasis (Fin d) ℝ V)
    (T : V →L[ℝ] V) :
    T ∈ unitary (V →L[ℝ] V) ↔ clmLinearEquivMatrix b T ∈ Matrix.unitaryGroup (Fin d) ℝ := by
  let e := clmLinearEquivMatrix b
  rw [Unitary.mem_iff, Unitary.mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := congrArg e h1
      rwa [clmLinearEquivMatrix_mul, clmLinearEquivMatrix_star,
        clmLinearEquivMatrix_one] at h1'
    · have h2' := congrArg e h2
      rwa [clmLinearEquivMatrix_mul, clmLinearEquivMatrix_star,
        clmLinearEquivMatrix_one] at h2'
  · rintro ⟨h1, h2⟩
    refine ⟨e.injective ?_, e.injective ?_⟩
    · rw [clmLinearEquivMatrix_mul, clmLinearEquivMatrix_star, clmLinearEquivMatrix_one]
      exact h1
    · rw [clmLinearEquivMatrix_mul, clmLinearEquivMatrix_star, clmLinearEquivMatrix_one]
      exact h2

private lemma det_clmLinearEquivMatrix (b : OrthonormalBasis (Fin d) ℝ V) (T : V →L[ℝ] V) :
    (clmLinearEquivMatrix b T).det = T.det := by
  change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).det = LinearMap.det T.toLinearMap
  exact LinearMap.det_toMatrix b.toBasis T.toLinearMap

/-- Homeomorphism identifying `unitary (V →L[ℝ] V)` with `Matrix.unitaryGroup (Fin d) ℝ` via
an orthonormal basis `b : OrthonormalBasis (Fin d) ℝ V`. -/
def unitaryHomeomorphMatrix (b : OrthonormalBasis (Fin d) ℝ V) :
    unitary (V →L[ℝ] V) ≃ₜ Matrix.unitaryGroup (Fin d) ℝ where
  toFun u := ⟨clmLinearEquivMatrix b u.1,
    (mem_unitary_clm_iff_mem_unitaryGroup b u.1).mp u.2⟩
  invFun M := ⟨(clmLinearEquivMatrix b).symm M.1,
    (mem_unitary_clm_iff_mem_unitaryGroup b _).mpr (by simp)⟩
  left_inv u := Subtype.ext ((clmLinearEquivMatrix b).left_inv u.1)
  right_inv M := Subtype.ext ((clmLinearEquivMatrix b).right_inv M.1)
  continuous_toFun :=
    ((continuous_clmLinearEquivMatrix b).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_clmLinearEquivMatrix_symm b).comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_unitaryHomeomorphMatrix_apply (b : OrthonormalBasis (Fin d) ℝ V)
    (u : unitary (V →L[ℝ] V)) :
    ((unitaryHomeomorphMatrix b u : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      LinearMap.toMatrixOrthonormal b (u : V →L[ℝ] V).toLinearMap := by
  dsimp only [unitaryHomeomorphMatrix, clmLinearEquivMatrix]
  rfl

private lemma so_mem_specialOrthogonalGroup (b : OrthonormalBasis (Fin d) ℝ V)
    (Q : TauCeti.specialOrthogonalGroup V) :
    clmLinearEquivMatrix b Q.1.1 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · have hu := Matrix.mem_unitaryGroup_iff'.mp
      ((mem_unitary_clm_iff_mem_unitaryGroup b Q.1.1).mp Q.1.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    exact hu
  · rw [det_clmLinearEquivMatrix]
    exact TauCeti.mem_specialOrthogonalGroup_iff.mp Q.2

private lemma matrix_symm_mem_unitary_clm (b : OrthonormalBasis (Fin d) ℝ V)
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (clmLinearEquivMatrix b).symm M.1 ∈ unitary (V →L[ℝ] V) := by
  rw [mem_unitary_clm_iff_mem_unitaryGroup, LinearEquiv.apply_symm_apply,
    Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mem_orthogonalGroup_iff']
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp M.2).1

private lemma matrix_symm_mem_specialOrthogonalGroup (b : OrthonormalBasis (Fin d) ℝ V)
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (⟨(clmLinearEquivMatrix b).symm M.1, matrix_symm_mem_unitary_clm b M⟩ :
      unitary (V →L[ℝ] V)) ∈ TauCeti.specialOrthogonalGroup V := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, ← det_clmLinearEquivMatrix b,
    LinearEquiv.apply_symm_apply]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp M.2).2

/-- Homeomorphism identifying `TauCeti.specialOrthogonalGroup V` with
`Matrix.specialOrthogonalGroup (Fin d) ℝ` via `b : OrthonormalBasis (Fin d) ℝ V`. -/
def soHomeomorphMatrix (b : OrthonormalBasis (Fin d) ℝ V) :
    TauCeti.specialOrthogonalGroup V ≃ₜ Matrix.specialOrthogonalGroup (Fin d) ℝ where
  toFun Q := ⟨clmLinearEquivMatrix b Q.1.1, so_mem_specialOrthogonalGroup b Q⟩
  invFun M := ⟨⟨(clmLinearEquivMatrix b).symm M.1, matrix_symm_mem_unitary_clm b M⟩,
    matrix_symm_mem_specialOrthogonalGroup b M⟩
  left_inv Q := Subtype.ext (Subtype.ext ((clmLinearEquivMatrix b).left_inv Q.1.1))
  right_inv M := Subtype.ext ((clmLinearEquivMatrix b).right_inv M.1)
  continuous_toFun := ((continuous_clmLinearEquivMatrix b).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((continuous_clmLinearEquivMatrix_symm b).comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp, grind =]
theorem coe_soHomeomorphMatrix_apply (b : OrthonormalBasis (Fin d) ℝ V)
    (Q : TauCeti.specialOrthogonalGroup V) :
    ((soHomeomorphMatrix b Q : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) =
      LinearMap.toMatrixOrthonormal b (Q : V →L[ℝ] V).toLinearMap := by
  dsimp only [soHomeomorphMatrix, clmLinearEquivMatrix]
  rfl

theorem coe_soHomeomorphMatrix_one (b : OrthonormalBasis (Fin d) ℝ V) :
    ((soHomeomorphMatrix b 1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) = 1 :=
  clmLinearEquivMatrix_one b

theorem soHomeomorphMatrix_mul (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V) :
    soHomeomorphMatrix b (Q₁ * Q₂) = soHomeomorphMatrix b Q₁ * soHomeomorphMatrix b Q₂ := by
  ext i j
  change clmLinearEquivMatrix b (Q₁.1.1 * Q₂.1.1) i j =
    (clmLinearEquivMatrix b Q₁.1.1 * clmLinearEquivMatrix b Q₂.1.1) i j
  rw [clmLinearEquivMatrix_mul]

/-- Linear isomorphism identifying `EuclideanGeometry.skewSymmetricLinearSubmodule V` with
`skewAdjoint (Matrix (Fin d) (Fin d) ℝ)` via `b : OrthonormalBasis (Fin d) ℝ V`. -/
def skewSymmetricLinearEquivMatrix (b : OrthonormalBasis (Fin d) ℝ V) :
    EuclideanGeometry.skewSymmetricLinearSubmodule V ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  let eV : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
  let eSub : EuclideanGeometry.skewSymmetricLinearSubmodule V ≃ₗ[ℝ]
      EuclideanGeometry.skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun A ↦ ⟨(eV.toLinearEquiv.toLinearMap.comp A.1).comp
          eV.symm.toLinearEquiv.toLinearMap, fun x y ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv]
        rw [← eV.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
          ← eV.symm.inner_map_map]
        simpa [LinearIsometryEquiv.symm_apply_apply] using A.2 (eV.symm x) (eV.symm y)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext x; simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext x; simp)
      invFun := fun B ↦ ⟨(eV.symm.toLinearEquiv.toLinearMap.comp B.1).comp
          eV.toLinearEquiv.toLinearMap, fun x y ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv]
        rw [← eV.inner_map_map, LinearIsometryEquiv.apply_symm_apply, ← eV.inner_map_map]
        simpa [LinearIsometryEquiv.apply_symm_apply] using B.2 (eV x) (eV y)⟩
      left_inv := fun _ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext x; simp) }
  eSub.trans (EuclideanGeometry.skewSymmetricLinearEquivSkewAdjointMatrix d)

end WithSpace

/-- Compactness of the orthogonal group `unitary (V →L[ℝ] V)` for finite-dimensional `V`. -/
theorem compactSpace_unitary_clm (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    CompactSpace (unitary (V →L[ℝ] V)) :=
  (unitaryHomeomorphMatrix (stdOrthonormalBasis ℝ V)).symm.compactSpace

/-- Compactness of `TauCeti.specialOrthogonalGroup V` for finite-dimensional `V`. -/
theorem compactSpace_specialOrthogonalGroup (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    CompactSpace (TauCeti.specialOrthogonalGroup V) :=
  (soHomeomorphMatrix (stdOrthonormalBasis ℝ V)).symm.compactSpace

/-- Dimension of the Lie algebra `EuclideanGeometry.skewSymmetricLinearSubmodule V` equals
$d(d - 1)/2$. -/
theorem finrank_skewSymmetricLinearSubmodule_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (EuclideanGeometry.skewSymmetricLinearSubmodule V) =
      Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2 := by
  rw [(skewSymmetricLinearEquivMatrix (stdOrthonormalBasis ℝ V)).finrank_eq,
    Matrix.finrank_skewAdjoint_matrix_fin]

/-- Dimension of `(Fin (s - 1) → EuclideanGeometry.skewSymmetricLinearSubmodule V)` equals
$(s - 1) \frac{d(d - 1)}{2}$. -/
theorem finrank_pi_skewSymmetricLinearSubmodule_eq (s : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (Fin (s - 1) → EuclideanGeometry.skewSymmetricLinearSubmodule V) =
      (s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_skewSymmetricLinearSubmodule_eq]

end UnitaryMatrixBridge

/-! ### 2. Explicit local Cayley charts and compact Euclidean boxes on `SO(V)^{s-1}` -/

section CayleyCharts

private def strictUpperFinEquiv (d : ℕ) :
    {p : Fin d × Fin d // p.1 < p.2} ≃ Fin (d * (d - 1) / 2) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_two_right])

private def skewAdjointLinearEquivEuclidean (d : ℕ) :
    skewAdjoint (Matrix (Fin d) (Fin d) ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d * (d - 1) / 2)) :=
  ((Matrix.skewStrictUpperLinearEquiv (Fin d)).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (strictUpperFinEquiv d).symm)).trans
    (EuclideanSpace.equiv (Fin (d * (d - 1) / 2)) ℝ).symm.toLinearEquiv

private def skewAdjointHomeomorphEuclidean (d : ℕ) :
    skewAdjoint (Matrix (Fin d) (Fin d) ℝ) ≃ₜ EuclideanSpace ℝ (Fin (d * (d - 1) / 2)) :=
  let eIdx := strictUpperFinEquiv d
  let L := skewAdjointLinearEquivEuclidean d
  let ι : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toEquiv := L.toEquiv
    continuous_toFun := by
      have h : (L : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) →
          EuclideanSpace ℝ (Fin (d * (d - 1) / 2))) =
          fun (A : skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) ↦
            WithLp.toLp 2 fun q ↦ (A : Matrix (Fin d) (Fin d) ℝ)
              (eIdx.symm q).1.1 (eIdx.symm q).1.2 := by
        ext A q
        dsimp only [L, eIdx, skewAdjointLinearEquivEuclidean]
        simp [Matrix.skewStrictUpperLinearEquiv_apply]
      change Continuous (L : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) → _)
      rw [h]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
        (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))
    continuous_invFun := Continuous.subtype_mk
      ((ι.comp L.symm.toLinearMap).continuous_of_finiteDimensional) _ }

private lemma skewAdjointHomeomorphEuclidean_zero (d : ℕ) :
    skewAdjointHomeomorphEuclidean d 0 = 0 :=
  (skewAdjointLinearEquivEuclidean d).map_zero

/-- Open Cayley domain $\{Q \in SO(d) \mid 1 + Q \text{ is invertible}\}$ in
`Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
def orthCayleyDomain (d : ℕ) : Set (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  {Q : Matrix.specialOrthogonalGroup (Fin d) ℝ | IsUnit (1 + (Q : Matrix (Fin d) (Fin d) ℝ))}

theorem orthCayleyDomain_def (d : ℕ) :
    orthCayleyDomain d =
      {Q : Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsUnit (1 + (Q : Matrix (Fin d) (Fin d) ℝ))} := by
  unfold orthCayleyDomain; rfl

@[simp, grind =]
theorem mem_orthCayleyDomain_iff {d : ℕ} {Q : Matrix.specialOrthogonalGroup (Fin d) ℝ} :
    Q ∈ orthCayleyDomain d ↔ IsUnit (1 + (Q : Matrix (Fin d) (Fin d) ℝ)) := Iff.rfl

theorem isOpen_orthCayleyDomain (d : ℕ) : IsOpen (orthCayleyDomain d) := by
  have heq : orthCayleyDomain d =
      (fun Q : Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
        (1 + (Q : Matrix (Fin d) (Fin d) ℝ)).det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext Q
    simp only [mem_orthCayleyDomain_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage
    ((continuous_const.add continuous_subtype_val).matrix_det)

theorem one_mem_orthCayleyDomain (d : ℕ) :
    (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) ∈ orthCayleyDomain d := by
  simpa using Matrix.isUnit_one_add_orthCayley (A := (0 : Matrix (Fin d) (Fin d) ℝ))
    (by simp [isUnit_one])

private lemma continuous_one_add_inv_on_det_ne_zero {α : Type*} [TopologicalSpace α]
    {d : ℕ} {f : α → Matrix (Fin d) (Fin d) ℝ} (hf : Continuous f)
    (hdet : ∀ x, (1 + f x).det ≠ 0) :
    Continuous (fun x ↦ (1 + f x)⁻¹) := by
  have hrew : (fun x ↦ (1 + f x)⁻¹) =
      fun x ↦ ((1 + f x).det)⁻¹ • (1 + f x).adjugate := by
    ext x i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hrew]
  have h1 : Continuous (fun x ↦ 1 + f x) := continuous_const.add hf
  exact (h1.matrix_det.inv₀ hdet).smul h1.matrix_adjugate

/-- Explicit homeomorphism from skew-symmetric matrices $\mathfrak{so}(d)$ onto the open Cayley
domain `orthCayleyDomain d` inside `Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
def orthCayleyHomeomorph (d : ℕ) :
    skewAdjoint (Matrix (Fin d) (Fin d) ℝ) ≃ₜ orthCayleyDomain d where
  toEquiv := Matrix.orthCayleyEquiv (Fin d)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hA : Continuous (fun A : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) ↦ A.1) :=
      continuous_subtype_val
    have hinv := continuous_one_add_inv_on_det_ne_zero hA
      (fun A ↦ Matrix.det_one_add_ne_zero_of_mem_skewAdjoint A.2)
    change Continuous (fun A : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) ↦
      (1 - A.1) * (1 + A.1)⁻¹)
    exact (continuous_const.sub hA).mul hinv
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hQ : Continuous (fun Q : orthCayleyDomain d ↦ (Q.1 : Matrix (Fin d) (Fin d) ℝ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hdet : ∀ Q : orthCayleyDomain d,
        (1 + (Q.1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := fun Q ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.2).ne_zero
    have hinv := continuous_one_add_inv_on_det_ne_zero hQ hdet
    change Continuous (fun Q : orthCayleyDomain d ↦
      (1 - (Q.1 : Matrix (Fin d) (Fin d) ℝ)) * (1 + (Q.1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)
    exact (continuous_const.sub hQ).mul hinv

@[simp, grind =]
theorem orthCayleyHomeomorph_zero (d : ℕ) :
    (orthCayleyHomeomorph d 0 : orthCayleyDomain d) =
      ⟨1, one_mem_orthCayleyDomain d⟩ := by
  ext i j
  change Matrix.orthCayley (0 : Matrix (Fin d) (Fin d) ℝ) i j = _
  simp [Matrix.orthCayley_zero]

/-- Open Cayley neighborhood around $Q_0 \in SO(V)$ via an orthonormal basis `b`. -/
def soCayleyDomain {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₀ : TauCeti.specialOrthogonalGroup V) : Set (TauCeti.specialOrthogonalGroup V) :=
  {Q | soHomeomorphMatrix b (Q₀⁻¹ * Q) ∈ orthCayleyDomain d}

theorem isOpen_soCayleyDomain {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₀ : TauCeti.specialOrthogonalGroup V) : IsOpen (soCayleyDomain b Q₀) :=
  (isOpen_orthCayleyDomain d).preimage
    ((soHomeomorphMatrix b).continuous.comp (continuous_const.mul continuous_id))

theorem mem_soCayleyDomain_self {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₀ : TauCeti.specialOrthogonalGroup V) : Q₀ ∈ soCayleyDomain b Q₀ := by
  change soHomeomorphMatrix b (Q₀⁻¹ * Q₀) ∈ orthCayleyDomain d
  rw [inv_mul_cancel, mem_orthCayleyDomain_iff, coe_soHomeomorphMatrix_one]
  exact one_mem_orthCayleyDomain d

/-- Explicit Euclidean Cayley chart around $Q_0 \in SO(V)$ sending $0 \mapsto Q_0$. -/
def soCayleyChart {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₀ : TauCeti.specialOrthogonalGroup V) :
    EuclideanSpace ℝ (Fin (d * (d - 1) / 2)) ≃ₜ soCayleyDomain b Q₀ where
  toFun x :=
    ⟨Q₀ * (soHomeomorphMatrix b).symm
      (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).1, by
      change soHomeomorphMatrix b (Q₀⁻¹ * (Q₀ * _)) ∈ orthCayleyDomain d
      rw [← mul_assoc, inv_mul_cancel, one_mul, Homeomorph.apply_symm_apply]
      exact (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).2⟩
  invFun Q := skewAdjointHomeomorphEuclidean d
    ((orthCayleyHomeomorph d).symm ⟨soHomeomorphMatrix b (Q₀⁻¹ * Q.1), Q.2⟩)
  left_inv x := by
    simp only
    have hmul : Q₀⁻¹ * (Q₀ * (soHomeomorphMatrix b).symm
        (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).1) =
        (soHomeomorphMatrix b).symm
          (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).1 := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hsub :
        (⟨soHomeomorphMatrix b (Q₀⁻¹ * (Q₀ * (soHomeomorphMatrix b).symm
            (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).1)),
          by
            rw [hmul, Homeomorph.apply_symm_apply]
            exact (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x)).2⟩ :
          orthCayleyDomain d) =
          orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm x) := by
      apply Subtype.ext
      dsimp only
      rw [hmul, Homeomorph.apply_symm_apply]
    simp_rw [hsub]
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  right_inv Q := by
    ext : 1
    dsimp only
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply,
      Homeomorph.symm_apply_apply, ← mul_assoc, mul_inv_cancel, one_mul]
  continuous_toFun :=
    (continuous_const.mul ((soHomeomorphMatrix b).symm.continuous.comp
      (continuous_subtype_val.comp ((orthCayleyHomeomorph d).continuous.comp
        (skewAdjointHomeomorphEuclidean d).symm.continuous)))).subtype_mk _
  continuous_invFun :=
    (skewAdjointHomeomorphEuclidean d).continuous.comp
      ((orthCayleyHomeomorph d).symm.continuous.comp
        (((soHomeomorphMatrix b).continuous.comp
          (continuous_const.mul continuous_subtype_val)).subtype_mk _))

@[simp]
theorem soCayleyChart_zero {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₀ : TauCeti.specialOrthogonalGroup V) :
    (soCayleyChart b Q₀ 0 : TauCeti.specialOrthogonalGroup V) = Q₀ := by
  change Q₀ * (soHomeomorphMatrix b).symm
    (orthCayleyHomeomorph d ((skewAdjointHomeomorphEuclidean d).symm 0)).1 = Q₀
  have h0 : (skewAdjointHomeomorphEuclidean d).symm 0 = 0 := by
    rw [← skewAdjointHomeomorphEuclidean_zero d, Homeomorph.symm_apply_apply]
  rw [h0, orthCayleyHomeomorph_zero]
  have h1 : (soHomeomorphMatrix b).symm 1 = 1 := by
    apply (soHomeomorphMatrix b).injective
    rw [Homeomorph.apply_symm_apply]
    ext i j
    exact (coe_soHomeomorphMatrix_one b) ▸ rfl
  rw [h1, mul_one]

private def piEuclideanSpaceHomeomorph (s k : ℕ) :
    EuclideanSpace ℝ (Fin ((s - 1) * k)) ≃ₜ (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) :=
  let L₁ : EuclideanSpace ℝ (Fin ((s - 1) * k)) ≃ₗ[ℝ] (Fin ((s - 1) * k) → ℝ) :=
    (EuclideanSpace.equiv (Fin ((s - 1) * k)) ℝ).toLinearEquiv
  let L₂ : (Fin ((s - 1) * k) → ℝ) ≃ₗ[ℝ] (Fin (s - 1) → (Fin k → ℝ)) :=
    (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv).trans
      (LinearEquiv.curry ℝ ℝ (Fin (s - 1)) (Fin k))
  let L₃ : (Fin (s - 1) → (Fin k → ℝ)) ≃ₗ[ℝ] (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) :=
    LinearEquiv.piCongrRight fun _ ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  let L := (L₁.trans L₂).trans L₃
  { toEquiv := L.toEquiv
    continuous_toFun := L.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma piEuclideanSpaceHomeomorph_zero (s k : ℕ) :
    piEuclideanSpaceHomeomorph s k 0 = (0 : Fin (s - 1) → EuclideanSpace ℝ (Fin k)) := by
  ext i j
  rfl

/-- Open Cayley product neighborhood around $G_0 \in SO(V)^{s-1}$. -/
def relCayleyDomain {s d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
  {G | ∀ i : Fin (s - 1), G i ∈ soCayleyDomain b (G₀ i)}

theorem isOpen_relCayleyDomain {s d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    IsOpen (relCayleyDomain b G₀) := by
  have heq : relCayleyDomain b G₀ =
      ⋂ i : Fin (s - 1), (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦ G i) ⁻¹'
        soCayleyDomain b (G₀ i) := by
    ext G; simp [relCayleyDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_soCayleyDomain b (G₀ i)).preimage
    (continuous_apply i)

theorem mem_relCayleyDomain_self {s d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    G₀ ∈ relCayleyDomain b G₀ :=
  fun i ↦ mem_soCayleyDomain_self b (G₀ i)

/-- Explicit Euclidean Cayley chart around $G_0 \in SO(V)^{s-1}$ sending $0 \mapsto G_0$. -/
def relCayleyChart {s d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    EuclideanSpace ℝ (Fin ((s - 1) * (d * (d - 1) / 2))) ≃ₜ relCayleyDomain b G₀ :=
  let eProd : (Fin (s - 1) → EuclideanSpace ℝ (Fin (d * (d - 1) / 2))) ≃ₜ
      (∀ i : Fin (s - 1), soCayleyDomain b (G₀ i)) :=
    Homeomorph.piCongrRight fun i ↦ soCayleyChart b (G₀ i)
  let eSet : (∀ i : Fin (s - 1), soCayleyDomain b (G₀ i)) ≃ₜ relCayleyDomain b G₀ :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      invFun := fun G i ↦ ⟨G.1 i, G.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun :=
        continuous_pi fun i ↦ (continuous_apply i |>.comp continuous_subtype_val).subtype_mk _ }
  (piEuclideanSpaceHomeomorph s (d * (d - 1) / 2)).trans (eProd.trans eSet)

@[simp]
theorem relCayleyChart_zero {s d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    (G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    (relCayleyChart b G₀ 0 : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) = G₀ := by
  ext i x
  refine congrArg (fun u : TauCeti.specialOrthogonalGroup V ↦ u.1.1 x) ?_
  have hpi : piEuclideanSpaceHomeomorph s (d * (d - 1) / 2) 0 i = 0 := by
    rw [piEuclideanSpaceHomeomorph_zero]; rfl
  change (soCayleyChart b (G₀ i) (piEuclideanSpaceHomeomorph s (d * (d - 1) / 2) 0 i) :
    TauCeti.specialOrthogonalGroup V) = G₀ i
  rw [hpi]
  exact soCayleyChart_zero b (G₀ i)

private def euclideanBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

private def euclideanOpenBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

private lemma isCompact_euclideanBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsCompact (euclideanBox a b) := by
  have heq : euclideanBox a b = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      (Set.univ.pi fun i : Fin n ↦ Set.Icc (a i) (b i)) := by
    ext x
    change (∀ i, x i ∈ Set.Icc (a i) (b i)) ↔ _
    simp only [Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

private lemma isOpen_euclideanOpenBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsOpen (euclideanOpenBox a b) :=
  (show euclideanOpenBox a b = ⋂ i, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (a i) (b i) by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl) ▸
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma euclideanOpenBox_subset_euclideanBox {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    euclideanOpenBox a b ⊆ euclideanBox a b :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

private def unitCube_homeomorph_euclideanBox {m : ℕ} {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ≃ₜ
      euclideanBox (WithLp.toLp 2 fun _ : Fin m ↦ -r) (WithLp.toLp 2 fun _ : Fin m ↦ r) where
  toFun x := ⟨WithLp.toLp 2 fun i ↦ 2 * r * x.1 i - r, fun i ↦ by
    have hx := x.2 i
    change 2 * r * x.1 i - r ∈ Set.Icc (-r) r
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩
  invFun y := ⟨WithLp.toLp 2 fun i ↦ (y.1 i + r) / (2 * r), fun i ↦ by
    have hy := y.2 i
    change -r ≤ y.1 i ∧ y.1 i ≤ r at hy
    rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith, by linarith⟩⟩
  left_inv x := Subtype.ext (PiLp.ext fun i ↦ by
    change (2 * r * x.1 i - r + r) / (2 * r) = x.1 i
    field_simp [hr.ne']
    ring)
  right_inv y := Subtype.ext (PiLp.ext fun i ↦ by
    change 2 * r * ((y.1 i + r) / (2 * r)) - r = y.1 i
    field_simp [hr.ne']
    ring)
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp
      continuous_subtype_val)).sub continuous_const)).subtype_mk _
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).add
      continuous_const).div_const _)).subtype_mk _

/-- Every open neighborhood $U$ of $G_0 \in SO(V)^{s-1}$ contains a compact Cayley box $B$ with
$G_0 \in \mathrm{interior}\, B$ and covering dimension $(s - 1) \frac{d(d - 1)}{2}$. -/
theorem exists_compact_cayleyBox_nhds {s d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin d) ℝ V)
    {G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
    {U : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V)}
    (hU_open : IsOpen U) (hG₀U : G₀ ∈ U) :
    ∃ B : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V),
      IsCompact B ∧ IsClosed B ∧ B ⊆ U ∧ G₀ ∈ interior B ∧
      HasCoveringDimLE B ((s - 1) * (d * (d - 1) / 2)) ∧
      ¬ HasCoveringDimLT B ((s - 1) * (d * (d - 1) / 2)) ∧
      coveringDim B = (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  let m := (s - 1) * (d * (d - 1) / 2)
  let φ := relCayleyChart b G₀
  let incl : relCayleyDomain b G₀ → (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    Subtype.val
  let f : EuclideanSpace ℝ (Fin m) → (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    incl ∘ φ
  have hf_cont : Continuous f := continuous_subtype_val.comp φ.continuous
  have hf0 : f 0 = G₀ := relCayleyChart_zero b G₀
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hf_cont) 0
    (by rw [Set.mem_preimage, hf0]; exact hG₀U)
  let r : ℝ := ε / ((m : ℝ) + 2)
  have hr_pos : 0 < r := div_pos hε_pos (by positivity)
  let a : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ -r
  let b_box : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ r
  let B_eucl := euclideanBox a b_box
  let B_open := euclideanOpenBox a b_box
  let B : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := f '' B_eucl
  have hB_eucl_sub : B_eucl ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hε_pos.le]
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin m, ‖x i‖ ^ 2 ≤ (m : ℝ) * r ^ 2 := by
      have hterm : ∀ i : Fin m, ‖x i‖ ^ 2 ≤ r ^ 2 := fun i ↦ by
        have hxi := hx i
        change x i ∈ Set.Icc (-r) r at hxi
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hxi.1, hxi.2]
      calc ∑ i : Fin m, ‖x i‖ ^ 2 ≤ ∑ _i : Fin m, r ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * r ^ 2 := by simp
    have hr_lt : ((m : ℝ) + 1) * r < ε := by
      dsimp only [r]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hε_pos]
    have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hbound : (m : ℝ) * r ^ 2 < ε ^ 2 := by
      calc (m : ℝ) * r ^ 2 ≤ (((m : ℝ) + 1) ^ 2) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hm_le (sq_nonneg r)
        _ = (((m : ℝ) + 1) * r) ^ 2 := by ring
        _ < ε ^ 2 := by
          have hr1_nonneg : 0 ≤ ((m : ℝ) + 1) * r := by positivity
          exact sq_lt_sq' (by linarith) hr_lt
    exact hsum.trans_lt hbound
  have hB_comp : IsCompact B := (isCompact_euclideanBox a b_box).image hf_cont
  have hB_closed : IsClosed B := hB_comp.isClosed
  have hB_sub : B ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hε_ball (hB_eucl_sub hx)
  have hB_open_isOpen : IsOpen (f '' B_open) := by
    let U_dom : Set (relCayleyDomain b G₀) := φ '' B_open
    have hU_dom_open : IsOpen U_dom :=
      φ.isOpenMap B_open (isOpen_euclideanOpenBox a b_box)
    have himg : f '' B_open = incl '' U_dom := Set.image_comp incl φ B_open
    rw [himg]
    exact (isOpen_relCayleyDomain b G₀).isOpenMap_subtype_val U_dom hU_dom_open
  have h0_open : (0 : EuclideanSpace ℝ (Fin m)) ∈ B_open := fun i ↦ by
    change -r < (0 : ℝ) ∧ (0 : ℝ) < r
    exact ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have hG₀_int : G₀ ∈ interior B := interior_maximal
    (Set.image_mono (euclideanOpenBox_subset_euclideanBox a b_box))
    hB_open_isOpen ⟨0, h0_open, hf0⟩
  have he : {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ≃ₜ B :=
    ((unitCube_homeomorph_euclideanBox hr_pos).trans (φ.image B_eucl)).trans
      ((Set.subtypeImageHomeomorph (φ '' B_eucl)).trans
        (Homeomorph.setCongr (Set.image_comp incl φ B_eucl).symm))
  refine ⟨B, hB_comp, hB_closed, hB_sub, hG₀_int,
    (he.hasCoveringDimLE m).mp (hasCoveringDimLE_unitCube m),
    fun hlt ↦ not_hasCoveringDimLT_unitCube m ((he.hasCoveringDimLT m).mpr hlt),
    he.coveringDim_congr.symm.trans (coveringDim_unitCube m)⟩

end CayleyCharts

end Papers.arxiv_2610_04136

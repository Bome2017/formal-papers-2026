module

public import Papers.arxiv_2603_00419.StationaryConvergence

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenstructure of the Even IBS Preconditioned Matrices

This module formalizes the eigenpair and spectral analysis of the even-indexed inexact
block-splitting preconditioned matrices `ibs2PrecondMatrix` (`M₂⁻¹ A`) and `ibs4PrecondMatrix`
(`M₄⁻¹ A`) for indefinite least squares problems:

1. **Reduced matrix `ibsReducedMatrix` and real diagonalizability**:
   `ibsReducedMatrix A₁ A₂ Phat := Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)`, similarity via
   `Matrix.PosDef.invSqrt` to `hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt`, real
   diagonalizability `(⨆ μ : ℝ, eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) = ⊤`,
   non-unit eigenspace dimension formula, and Rayleigh-quotient enclosure in `Set.Ioo 0 2`.
2. **Eigenstructure of `ibs2PrecondMatrix A₁ A₂ Phat`**:
   unit eigenspace `vec3 x y z ∈ eigenspace ... 1 ↔ y = 0` of dimension
   `Fintype.card ι₁ + Fintype.card ι₃`, basis lifting via `(xᵢ; 0; 0)` and `(0; 0; zⱼ)`, non-unit
   eigenspace equivalence with `ibsReducedMatrix` via `((μ - 1)⁻¹ A₁ y; y; (μ - 1)⁻¹ A₂ y)`, total
   real eigenvector count `Fintype.card ι₁ + Fintype.card ι₃ + h`, and spectrum in `Set.Ioo 0 2`.
3. **Eigenstructure of `ibs4PrecondMatrix A₁ A₂ Phat`**:
   unit eigenspace `(Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0` of dimension
   `Fintype.card ι₁ + Fintype.card ι₃ + dim(ker(Phat - A₁ᵀ A₁) ⊓ ker(A₂))`, basis lifting via
   `(xᵢ; 0; 0)`, `(0; yⱼ; 0)`, and `(0; 0; zₖ)`, non-unit eigenspace equivalence with
   `ibsReducedMatrix` via `(-A₁ y; y; (μ - 1)⁻¹ A₂ y)`, total real eigenvector count, and spectrum
   in `Set.Ioo 0 2`.

## Main declarations

- **Reduced matrix and real diagonalizability**:
  `ibsReducedMatrix`, `ibsReducedMatrix_def`, `ibsReducedMatrix_mulVec`,
  `ibsReducedMatrix_mulVec_eq_smul_iff`, `ibsReducedMatrix_eq_invSqrt_mul_mul_sqrt`,
  `sqrt_mul_ibsReducedMatrix_mul_invSqrt`, `posDef_invSqrt_mul_ibsNormal_mul_invSqrt`,
  `exists_posDef_similar_ibsReducedMatrix`, `iSup_eigenspace_ibsReducedMatrix`,
  `iSup_pos_eigenspace_ibsReducedMatrix`,
  `finrank_biSup_ne_one_add_finrank_eigenspace_one_ibsReducedMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibsReducedMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibsReducedMatrix_le`,
  `rayleigh_eq_of_ibsReducedMatrix_map_ofReal_mulVec_eq_smul`,
  `exists_rayleigh_eq_of_mem_spectrum_ibsReducedMatrix`,
  `eigenvalue_ibsReducedMatrix_pos`, `hasEigenvalue_ibsReducedMatrix_pos`,
  `eigenvalue_ibsReducedMatrix_mem_Ioo`, `hasEigenvalue_ibsReducedMatrix_mem_Ioo`.
- **Eigenstructure of `ibs2PrecondMatrix`**:
  `mem_eigenspace_ibs2PrecondMatrix_one_iff`,
  `mem_eigenspace_ibs2PrecondMatrix_one_iff_of_posDef`, `ibs2UnitEigenspaceEquiv`,
  `ibs2UnitBasis`, `linearIndependent_ibs2UnitBasisLift`,
  `span_ibs2UnitBasisLift`, `finrank_eigenspace_ibs2PrecondMatrix_one`,
  `finrank_eigenspace_ibs2PrecondMatrix_one_of_posDef`,
  `mem_eigenspace_ibs2PrecondMatrix_ne_one_iff`, `ibs2NonUnitEigenspaceEquiv`,
  `finrank_eigenspace_ibs2PrecondMatrix_ne_one`, `linearIndependent_ibs2NonUnitLift`,
  `hasEigenvector_ibs2NonUnitLift`, `span_ibs2NonUnitBasisLift`,
  `ibs2NonUnitBiSupEquiv`,
  `finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_eq_ibsReducedMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_le`,
  `finrank_eigenspace_ibs2PrecondMatrix_ne_one_le`,
  `finrank_iSup_eigenspace_ibs2PrecondMatrix`,
  `eigenvalue_ibs2PrecondMatrix_mem_Ioo`, `hasEigenvalue_ibs2PrecondMatrix_mem_Ioo`,
  `ibs2PrecondMatrix_eigenstructure`.
- **Eigenstructure of `ibs4PrecondMatrix`**:
  `mem_eigenspace_ibs4PrecondMatrix_one_iff`,
  `mem_eigenspace_ibs4PrecondMatrix_one_iff_of_posDef`, `ibs4UnitEigenspaceEquiv`,
  `ibs4UnitBasis`, `linearIndependent_ibs4UnitBasisLift`,
  `span_ibs4UnitBasisLift`, `finrank_eigenspace_ibs4PrecondMatrix_one`,
  `finrank_eigenspace_ibs4PrecondMatrix_one_of_posDef`,
  `mem_eigenspace_ibs4PrecondMatrix_ne_one_iff`, `ibs4NonUnitEigenspaceEquiv`,
  `finrank_eigenspace_ibs4PrecondMatrix_ne_one`, `linearIndependent_ibs4NonUnitLift`,
  `hasEigenvector_ibs4NonUnitLift`, `span_ibs4NonUnitBasisLift`,
  `ibs4NonUnitBiSupEquiv`,
  `finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_eq_ibsReducedMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix`,
  `finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_le`,
  `finrank_eigenspace_ibs4PrecondMatrix_ne_one_le`,
  `finrank_iSup_eigenspace_ibs4PrecondMatrix`,
  `eigenvalue_ibs4PrecondMatrix_mem_Ioo`, `hasEigenvalue_ibs4PrecondMatrix_mem_Ioo`,
  `ibs4PrecondMatrix_eigenstructure`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`, `Kaveh-Salkuyeh-Rev2.tex`):
- Section 3 (`\label{sec.3}`), Theorem 3.2 (`\label{Theorprec2}`, lines 505–526):
  `ibsReducedMatrix`–`hasEigenvalue_ibsReducedMatrix_mem_Ioo`,
  `mem_eigenspace_ibs2PrecondMatrix_one_iff`–`ibs2PrecondMatrix_eigenstructure`.
- Section 3 (`\label{sec.3}`), Theorem 3.4 (`\label{Theorprec4}`, lines 537–547):
  `mem_eigenspace_ibs4PrecondMatrix_one_iff`–`ibs4PrecondMatrix_eigenstructure`.
-/

public section

namespace Papers.arxiv_2603_00419

open Matrix
open scoped MatrixOrder

section PrivateHelpers

private lemma eigenspace_one_sup_biSup_ne_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) :
    Module.End.eigenspace f 1 ⊔ (⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ) =
      ⨆ μ : ℝ, Module.End.eigenspace f μ := by
  refine le_antisymm
    (sup_le (le_iSup (Module.End.eigenspace f) 1)
      (iSup₂_le fun μ _ ↦ le_iSup (Module.End.eigenspace f) μ))
    (iSup_le fun μ ↦ ?_)
  by_cases hμ : μ = 1
  · subst hμ; exact le_sup_left
  · exact le_sup_of_le_right
      (le_iSup₂ (f := fun ν (_ : ν ≠ 1) ↦ Module.End.eigenspace f ν) μ hμ)

private lemma disjoint_eigenspace_one_biSup_ne_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) :
    Disjoint (Module.End.eigenspace f 1)
      (⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ) := by
  have hnotMem : (1 : ℝ) ∉ ({μ : ℝ | μ ≠ 1} : Set ℝ) := by simp
  have hdisj := (Module.End.eigenspaces_iSupIndep f).disjoint_biSup hnotMem
  simp_rw [Set.mem_ofPred_eq] at hdisj
  exact hdisj

private lemma finrank_iSup_eigenspace_eq_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : Module.End ℝ V) :
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace f μ) =
      Module.finrank ℝ ↥(Module.End.eigenspace f 1) +
        Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ) := by
  rw [← eigenspace_one_sup_biSup_ne_one f,
    ← Submodule.finrank_sup_add_finrank_inf_eq (Module.End.eigenspace f 1)
      (⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ),
    (disjoint_eigenspace_one_biSup_ne_one f).eq_bot, finrank_bot, add_zero]

private noncomputable def biSupNeOneEquivOfProj {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : Module.End ℝ V) (f : Module.End ℝ W) (π : V →ₗ[ℝ] W)
    (hmap : ∀ {μ : ℝ}, μ ≠ 1 → (Module.End.eigenspace g μ).map π = Module.End.eigenspace f μ)
    (hinj : ∀ {μ : ℝ}, μ ≠ 1 → ∀ v ∈ Module.End.eigenspace g μ, π v = 0 → v = 0) :
    ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace g μ) ≃ₗ[ℝ]
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ) := by
  let Ug : Submodule ℝ V := ⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace g μ
  let Uf : Submodule ℝ W := ⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace f μ
  have hmap_sup : Ug.map π = Uf := by
    dsimp only [Ug, Uf]; rw [Submodule.map_iSup]
    refine iSup_congr fun μ ↦ ?_
    rw [Submodule.map_iSup]; exact iSup_congr fun hμ ↦ hmap hμ
  have hker : ∀ v ∈ Ug, π v = 0 → v = 0 := by
    intro v hv hπv
    have hv' : v ∈ ⨆ i : {μ : ℝ // μ ≠ 1}, Module.End.eigenspace g i.1 := by
      rw [iSup_subtype]; exact hv
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).mp hv'
    have hind : iSupIndep (fun i : {μ : ℝ // μ ≠ 1} ↦ Module.End.eigenspace f i.1) :=
      (Module.End.eigenspaces_iSupIndep f).comp Subtype.coe_injective
    have hπw_mem : ∀ i ∈ w.support, π (w i) ∈ Module.End.eigenspace f i.1 := fun i _ ↦ by
      rw [← hmap i.2]; exact Submodule.mem_map_of_mem (hw i)
    have hsum0 : ∑ i ∈ w.support, π (w i) = 0 := by simpa [Finsupp.sum, map_sum] using hπv
    have hπw0 : ∀ i ∈ w.support, π (w i) = 0 :=
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind w.support (fun i ↦ π (w i))
        hπw_mem hsum0
    exact Finset.sum_eq_zero fun i hi ↦ hinj i.2 (w i) (hw i) (hπw0 i hi)
  refine LinearEquiv.ofBijective
    (π.restrict (p := Ug) (q := Uf) fun v hv ↦ hmap_sup ▸ Submodule.mem_map_of_mem hv) ⟨?_, ?_⟩
  · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hsub : π (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val heq
    exact Subtype.ext (sub_eq_zero.mp (hker (v₁ - v₂) (Ug.sub_mem hv₁ hv₂) hsub))
  · rintro ⟨y, hy⟩
    rw [← hmap_sup] at hy
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨v, hv⟩, rfl⟩

private def vec3Proj2 (ι₁ ι₂ ι₃ : Type*) : ((ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) →ₗ[ℝ] (ι₂ → ℝ) where
  toFun v j := v (Sum.inl (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma vec3Proj2_vec3 {ι₁ ι₂ ι₃ : Type*} (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3Proj2 ι₁ ι₂ ι₃ (vec3 x y z) = y := by
  ext j; exact vec3_inl_inr x y z j

private def vec3Proj13 (ι₁ ι₂ ι₃ : Type*) :
    ((ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) →ₗ[ℝ] (ι₁ → ℝ) × (ι₃ → ℝ) where
  toFun v := (fun i ↦ v (Sum.inl (Sum.inl i)), fun k ↦ v (Sum.inr k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def vec3Unpack (ι₁ ι₂ ι₃ : Type*) :
    ((ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) →ₗ[ℝ] ((ι₁ → ℝ) × (ι₂ → ℝ)) × (ι₃ → ℝ) where
  toFun v :=
    ((fun i ↦ v (Sum.inl (Sum.inl i)), fun j ↦ v (Sum.inl (Sum.inr j))),
      fun k ↦ v (Sum.inr k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma linearIndependent_subtype_comp_basis {κ V : Type*}
    [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} (b : Module.Basis κ ℝ ↥S) :
    LinearIndependent ℝ (fun i ↦ (b i : V)) :=
  b.linearIndependent.map' S.subtype S.ker_subtype

private lemma span_subtype_comp_basis {κ V : Type*}
    [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} (b : Module.Basis κ ℝ ↥S) :
    Submodule.span ℝ (Set.range fun i ↦ (b i : V)) = S := by
  calc Submodule.span ℝ (Set.range fun i ↦ (b i : V))
      = (Submodule.span ℝ (Set.range b)).map S.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
    _ = (⊤ : Submodule ℝ ↥S).map S.subtype := by rw [b.span_eq]
    _ = S := by simp

private lemma complexQuadForm_sub_real {I : Type*} [Fintype I] (M₁ M₂ : Matrix I I ℝ)
    (x : I → ℂ) :
    complexQuadForm (M₁ - M₂) x = complexQuadForm M₁ x - complexQuadForm M₂ x := by
  have hmap : (M₁ - M₂).map Complex.ofReal = M₁.map Complex.ofReal - M₂.map Complex.ofReal := by
    ext i j; simp
  rw [complexQuadForm_def, complexQuadForm_def, complexQuadForm_def, hmap, sub_mulVec,
    dotProduct_sub, Complex.sub_re]

private lemma complexQuadForm_two_smul_real {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (x : I → ℂ) :
    complexQuadForm ((2 : ℝ) • M) x = 2 * complexQuadForm M x := by
  have hmap : ((2 : ℝ) • M).map Complex.ofReal =
      M.map Complex.ofReal + M.map Complex.ofReal := by
    ext i j; simp [two_smul]
  rw [complexQuadForm_def, complexQuadForm_def, hmap, add_mulVec, dotProduct_add, Complex.add_re,
    two_mul]

private lemma ofReal_mem_spectrum_map_ofReal_of_hasEigenvalue {I : Type*} [Fintype I]
    [DecidableEq I] {M : Matrix I I ℝ} {μ : ℝ} (hμ : Module.End.HasEigenvalue M.mulVecLin μ) :
    (μ : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv_mem
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨Complex.ofReal ∘ v, ?_, ?_⟩
  · intro hc; apply hv_ne; ext i; exact Complex.ofReal_eq_zero.mp (congrFun hc i)
  · ext i
    have hmul : ((M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v)) i =
        Complex.ofReal ((M *ᵥ v) i) :=
      (Complex.ofRealHom.map_mulVec M v i).symm
    rw [hmul, hv_mem]; simp

private lemma isSymm_ibsNormal {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).IsSymm := by
  rw [IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_mul,
    transpose_transpose]

private lemma inv_mul_mulVec_eq_smul_iff {I : Type*} [Fintype I] [DecidableEq I]
    {P B : Matrix I I ℝ} (hP : IsUnit P) (μ : ℝ) (y : I → ℝ) :
    (P⁻¹ * B) *ᵥ y = μ • y ↔ B *ᵥ y = μ • (P *ᵥ y) := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (P *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congrArg (P⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul P hdet, one_mulVec] at hmul

private lemma inv_mul_map_ofReal_mulVec_eq_smul_iff_real {I : Type*} [Fintype I] [DecidableEq I]
    {P B : Matrix I I ℝ} (hP : IsUnit P) (μ : ℂ) (y : I → ℂ) :
    (P⁻¹ * B).map Complex.ofReal *ᵥ y = μ • y ↔
      B.map Complex.ofReal *ᵥ y = μ • (P.map Complex.ofReal *ᵥ y) := by
  have hdet : IsUnit (P.map Complex.ofReal).det :=
    (P.map Complex.ofReal).isUnit_iff_isUnit_det.mp (isUnit_map_ofReal_iff.mpr hP)
  have hprod : (P⁻¹ * B).map Complex.ofReal = (P.map Complex.ofReal)⁻¹ * B.map Complex.ofReal := by
    rw [inv_map_ofReal hP]; exact Complex.ofRealHom.mapMatrix.map_mul P⁻¹ B
  rw [hprod]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (P.map Complex.ofReal *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congrArg ((P.map Complex.ofReal)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

private lemma invSqrt_eigenvectorBasis_decomp {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {Phat H : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hH : H.IsHermitian) (v : ι₂ → ℝ) :
    let z : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (CFC.sqrt Phat *ᵥ v)
    v = ∑ j : ι₂, hH.eigenvectorBasis.repr z j •
      (hPhat.invSqrt *ᵥ (hH.eigenvectorBasis j).ofLp) := by
  intro z
  have hz : ∑ j : ι₂, hH.eigenvectorBasis.repr z j • (hH.eigenvectorBasis j).ofLp =
      CFC.sqrt Phat *ᵥ v := by
    simpa [z] using congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr z)
  calc v = (hPhat.invSqrt * CFC.sqrt Phat) *ᵥ v := by rw [hPhat.invSqrt_mul_sqrt, one_mulVec]
    _ = hPhat.invSqrt.mulVecLin (CFC.sqrt Phat *ᵥ v) := by rw [← mulVec_mulVec, mulVecLin_apply]
    _ = hPhat.invSqrt.mulVecLin
          (∑ j : ι₂, hH.eigenvectorBasis.repr z j • (hH.eigenvectorBasis j).ofLp) := by rw [hz]
    _ = ∑ j : ι₂, hH.eigenvectorBasis.repr z j •
          (hPhat.invSqrt *ᵥ (hH.eigenvectorBasis j).ofLp) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, mulVecLin_apply]

end PrivateHelpers

/-! ### 1. Reduced Matrix `ibsReducedMatrix` and Real Diagonalizability -/

section ReducedMatrix

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₂]

/-- The reduced `ι₂ × ι₂` matrix `Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)` governing the non-unit eigenpairs
of `ibs2PrecondMatrix` and `ibs4PrecondMatrix`. -/
noncomputable def ibsReducedMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ι₂ ι₂ ℝ :=
  Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)

/-- Definitional unfolding of `ibsReducedMatrix`. -/
theorem ibsReducedMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    ibsReducedMatrix A₁ A₂ Phat = Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by rfl

/-- Action of `ibsReducedMatrix` on a vector `y : ι₂ → ℝ`. -/
theorem ibsReducedMatrix_mulVec (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (y : ι₂ → ℝ) :
    ibsReducedMatrix A₁ A₂ Phat *ᵥ y = Phat⁻¹ *ᵥ ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y) := by
  rw [ibsReducedMatrix_def, mulVec_mulVec]

/-- When `Phat` is invertible, `ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y` is equivalent to
`(A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y = μ • (Phat *ᵥ y)`. -/
theorem ibsReducedMatrix_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℝ) (y : ι₂ → ℝ) :
    ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y ↔
      (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y = μ • (Phat *ᵥ y) := by
  rw [ibsReducedMatrix_def]; exact inv_mul_mulVec_eq_smul_iff hP μ y

/-- Complexified generalized-eigenvalue equivalence for `ibsReducedMatrix`. -/
theorem ibsReducedMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℂ) (y : ι₂ → ℂ) :
    (ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ y = μ • y ↔
      (A₁ᵀ * A₁ - A₂ᵀ * A₂).map Complex.ofReal *ᵥ y = μ • (Phat.map Complex.ofReal *ᵥ y) := by
  rw [ibsReducedMatrix_def]; exact inv_mul_map_ofReal_mulVec_eq_smul_iff_real hP μ y

/-- Similarity factorization `ibsReducedMatrix A₁ A₂ Phat = Phat^{-1/2} H Phat^{1/2}` with the
symmetric matrix `H = hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt`. -/
theorem ibsReducedMatrix_eq_invSqrt_mul_mul_sqrt (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    ibsReducedMatrix A₁ A₂ Phat =
      hPhat.invSqrt * (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *
        CFC.sqrt Phat := by
  calc ibsReducedMatrix A₁ A₂ Phat
      = (hPhat.invSqrt * hPhat.invSqrt) * (A₁ᵀ * A₁ - A₂ᵀ * A₂) *
          (hPhat.invSqrt * CFC.sqrt Phat) := by
        rw [ibsReducedMatrix_def, hPhat.invSqrt_mul_invSqrt, hPhat.invSqrt_mul_sqrt,
          Matrix.mul_one]
    _ = hPhat.invSqrt * (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *
          CFC.sqrt Phat := by simp only [Matrix.mul_assoc]

/-- Inverse similarity identity conjugating `ibsReducedMatrix A₁ A₂ Phat` by `CFC.sqrt Phat` and
`hPhat.invSqrt` into `hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt`. -/
theorem sqrt_mul_ibsReducedMatrix_mul_invSqrt (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    CFC.sqrt Phat * ibsReducedMatrix A₁ A₂ Phat * hPhat.invSqrt =
      hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt := by
  rw [ibsReducedMatrix_eq_invSqrt_mul_mul_sqrt A₁ A₂ hPhat]
  calc CFC.sqrt Phat *
          (hPhat.invSqrt * (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *
            CFC.sqrt Phat) * hPhat.invSqrt
      = (CFC.sqrt Phat * hPhat.invSqrt) *
          (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *
          (CFC.sqrt Phat * hPhat.invSqrt) := by simp only [Matrix.mul_assoc]
    _ = hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt := by
        rw [hPhat.sqrt_mul_invSqrt, Matrix.one_mul, Matrix.mul_one]

/-- Intertwining identity `ibsReducedMatrix A₁ A₂ Phat *ᵥ (hPhat.invSqrt *ᵥ w) =
hPhat.invSqrt *ᵥ ((hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *ᵥ w)`. -/
theorem ibsReducedMatrix_mulVec_invSqrt (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (w : ι₂ → ℝ) :
    ibsReducedMatrix A₁ A₂ Phat *ᵥ (hPhat.invSqrt *ᵥ w) =
      hPhat.invSqrt *ᵥ ((hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *ᵥ w) := by
  calc ibsReducedMatrix A₁ A₂ Phat *ᵥ (hPhat.invSqrt *ᵥ w)
      = (Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *ᵥ w := by
        rw [ibsReducedMatrix_def, mulVec_mulVec]
    _ = (hPhat.invSqrt * (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt)) *ᵥ w := by
        rw [← hPhat.invSqrt_mul_invSqrt]; simp only [Matrix.mul_assoc]
    _ = hPhat.invSqrt *ᵥ ((hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt) *ᵥ w) := by
        rw [← mulVec_mulVec]

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the symmetrized matrix
`hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt` is symmetric positive definite. -/
theorem posDef_invSqrt_mul_ibsNormal_mul_invSqrt
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt).PosDef :=
  hPhat.posDef_invSqrt_mul_mul_invSqrt hspd

/-- Similarity of `ibsReducedMatrix A₁ A₂ Phat` with the symmetric positive definite matrix
`H = hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt` via `hPhat.invSqrt` and
`CFC.sqrt Phat`. -/
theorem exists_posDef_similar_ibsReducedMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    let H := hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt
    H.PosDef ∧ ibsReducedMatrix A₁ A₂ Phat = hPhat.invSqrt * H * CFC.sqrt Phat ∧
      hPhat.invSqrt * CFC.sqrt Phat = 1 ∧ CFC.sqrt Phat * hPhat.invSqrt = 1 :=
  ⟨hPhat.posDef_invSqrt_mul_mul_invSqrt hspd,
    ibsReducedMatrix_eq_invSqrt_mul_mul_sqrt A₁ A₂ hPhat,
    hPhat.invSqrt_mul_sqrt, hPhat.sqrt_mul_invSqrt⟩

/-- **Real diagonalizability of `ibsReducedMatrix`**: whenever `Phat` is symmetric positive
definite, the real eigenspaces of `(ibsReducedMatrix A₁ A₂ Phat).mulVecLin` span `ι₂ → ℝ`. -/
theorem iSup_eigenspace_ibsReducedMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (⨆ μ : ℝ, Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) = ⊤ := by
  let H : Matrix ι₂ ι₂ ℝ := hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt
  have hH : H.IsHermitian :=
    isHermitian_iff_isSymm.mpr (hPhat.isSymm_invSqrt_mul_mul_invSqrt (isSymm_ibsNormal A₁ A₂))
  rw [Submodule.eq_top_iff']
  intro v; rw [invSqrt_eigenvectorBasis_decomp hPhat hH v]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (hH.eigenvalues j) ?_
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, ibsReducedMatrix_mulVec_invSqrt A₁ A₂ hPhat]
  change hPhat.invSqrt *ᵥ (H *ᵥ ⇑(hH.eigenvectorBasis j)) =
    hH.eigenvalues j • (hPhat.invSqrt *ᵥ ⇑(hH.eigenvectorBasis j))
  rw [hH.mulVec_eigenvectorBasis j, mulVec_smul]

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the strictly positive real eigenspaces
of `(ibsReducedMatrix A₁ A₂ Phat).mulVecLin` span `ι₂ → ℝ`. -/
theorem iSup_pos_eigenspace_ibsReducedMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (⨆ (μ : ℝ) (_ : 0 < μ),
      Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) = ⊤ := by
  let H : Matrix ι₂ ι₂ ℝ := hPhat.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hPhat.invSqrt
  have hH_pd : H.PosDef := hPhat.posDef_invSqrt_mul_mul_invSqrt hspd
  let hH : H.IsHermitian := hH_pd.isHermitian
  rw [Submodule.eq_top_iff']
  intro v; rw [invSqrt_eigenvectorBasis_decomp hPhat hH v]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (hH.eigenvalues j) ?_
  refine Submodule.mem_iSup_of_mem (hH_pd.eigenvalues_pos j) ?_
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, ibsReducedMatrix_mulVec_invSqrt A₁ A₂ hPhat]
  change hPhat.invSqrt *ᵥ (H *ᵥ ⇑(hH.eigenvectorBasis j)) =
    hH.eigenvalues j • (hPhat.invSqrt *ᵥ ⇑(hH.eigenvectorBasis j))
  rw [hH.mulVec_eigenvectorBasis j, mulVec_smul]

/-- Exact additive dimension decomposition of `ι₂ → ℝ` into the unit and non-unit real eigenspaces
of `ibsReducedMatrix A₁ A₂ Phat` under `Phat.PosDef`. -/
theorem finrank_biSup_ne_one_add_finrank_eigenspace_one_ibsReducedMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) +
      Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₂ := by
  have hsum := finrank_iSup_eigenspace_eq_add (ibsReducedMatrix A₁ A₂ Phat).mulVecLin
  rw [iSup_eigenspace_ibsReducedMatrix A₁ A₂ hPhat, finrank_top, Module.finrank_pi ℝ, add_comm]
    at hsum
  exact hsum.symm

/-- Dimension of the span of all non-unit real eigenspaces of `ibsReducedMatrix A₁ A₂ Phat` under
`Phat.PosDef`. -/
theorem finrank_biSup_ne_one_eigenspace_ibsReducedMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₂ -
        Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) :=
  Nat.eq_sub_of_add_eq
    (finrank_biSup_ne_one_add_finrank_eigenspace_one_ibsReducedMatrix A₁ A₂ hPhat)

/-- The dimension of the span of all non-unit real eigenspaces of `ibsReducedMatrix A₁ A₂ Phat` is
at most `Fintype.card ι₂`. -/
theorem finrank_biSup_ne_one_eigenspace_ibsReducedMatrix_le
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) ≤
      Fintype.card ι₂ :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)

/-- Complex Rayleigh-quotient formula for any eigenpair `(μ, y)` of
`(ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal` under `Phat.PosDef`. -/
theorem rayleigh_eq_of_ibsReducedMatrix_map_ofReal_mulVec_eq_smul
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ} {y : ι₂ → ℂ} (hy : y ≠ 0)
    (heig : (ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ y = μ • y) :
    μ = ((complexQuadForm (A₁ᵀ * A₁ - A₂ᵀ * A₂) y / complexQuadForm Phat y : ℝ) : ℂ) := by
  have hgen := (ibsReducedMatrix_map_ofReal_mulVec_eq_smul_iff A₁ A₂ hPhat.isUnit μ y).mp heig
  have hdot := congrArg (star y ⬝ᵥ ·) hgen
  rw [dotProduct_smul, smul_eq_mul,
    (isSymm_ibsNormal A₁ A₂).star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hPhat.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
  have hqP_ne : (complexQuadForm Phat y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hPhat.complexQuadForm_pos hy).ne'
  push_cast; exact eq_div_of_mul_eq hqP_ne hdot.symm

/-- Every complex eigenvalue `μ` of `ibsReducedMatrix A₁ A₂ Phat` under `Phat.PosDef` equals
`complexQuadForm (A₁ᵀ * A₁ - A₂ᵀ * A₂) y / complexQuadForm Phat y` for some nonzero `y : ι₂ → ℂ`. -/
theorem exists_rayleigh_eq_of_mem_spectrum_ibsReducedMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    ∃ y : ι₂ → ℂ, y ≠ 0 ∧
      μ = ((complexQuadForm (A₁ᵀ * A₁ - A₂ᵀ * A₂) y / complexQuadForm Phat y : ℝ) : ℂ) := by
  obtain ⟨y, hy, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact ⟨y, hy, rayleigh_eq_of_ibsReducedMatrix_map_ofReal_mulVec_eq_smul hPhat hy heig⟩

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, every complex eigenvalue `μ` of
`ibsReducedMatrix A₁ A₂ Phat` satisfies `μ.im = 0 ∧ 0 < μ.re`. -/
theorem eigenvalue_ibsReducedMatrix_pos
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ 0 < μ.re := by
  obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_mem_spectrum_ibsReducedMatrix hPhat hμ
  rw [hray, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos (hspd.complexQuadForm_pos hy) (hPhat.complexQuadForm_pos hy)⟩

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, every real eigenvalue of
`ibsReducedMatrix A₁ A₂ Phat` is strictly positive. -/
theorem hasEigenvalue_ibsReducedMatrix_pos
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :
    0 < μ := by
  simpa using (eigenvalue_ibsReducedMatrix_pos hPhat hspd
    (ofReal_mem_spectrum_map_ofReal_of_hasEigenvalue hμ)).2

/-- Under `Phat.PosDef`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and
`((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every complex eigenvalue `μ` of
`ibsReducedMatrix A₁ A₂ Phat` satisfies `μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2`. -/
theorem eigenvalue_ibsReducedMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 := by
  obtain ⟨y, hy, hray⟩ := exists_rayleigh_eq_of_mem_spectrum_ibsReducedMatrix hPhat hμ
  have hqP : 0 < complexQuadForm Phat y := hPhat.complexQuadForm_pos hy
  have hqN : 0 < complexQuadForm (A₁ᵀ * A₁ - A₂ᵀ * A₂) y := hspd.complexQuadForm_pos hy
  have hdiff : (2 : ℝ) • Phat - (A₁ᵀ * A₁ - A₂ᵀ * A₂) =
      (2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂ := by abel
  have hupper : complexQuadForm (A₁ᵀ * A₁ - A₂ᵀ * A₂) y < 2 * complexQuadForm Phat y := by
    have hpos := h.complexQuadForm_pos hy
    rw [← hdiff, complexQuadForm_sub_real, complexQuadForm_two_smul_real] at hpos; linarith
  rw [hray, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos hqN hqP, (div_lt_iff₀ hqP).mpr hupper⟩

/-- Under `Phat.PosDef`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and
`((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every real eigenvalue of
`ibsReducedMatrix A₁ A₂ Phat` lies in `Set.Ioo 0 2`. -/
theorem hasEigenvalue_ibsReducedMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :
    μ ∈ Set.Ioo 0 2 := by
  simpa using (eigenvalue_ibsReducedMatrix_mem_Ioo hPhat hspd h
    (ofReal_mem_spectrum_map_ofReal_of_hasEigenvalue hμ)).2

private lemma mem_spectrum_ibsReducedMatrix_of_even_blocks
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (B₁₂ : Matrix ι₁ ι₂ ℝ) {μ : ℂ} (hμ1 : μ ≠ 1) {x : ι₁ → ℂ} {y : ι₂ → ℂ} {z : ι₃ → ℂ}
    (hv : vec3 x y z ≠ 0)
    (htop : x + B₁₂.map Complex.ofReal *ᵥ y = μ • x)
    (hmid : (ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ y = μ • y)
    (hbot : A₂.map Complex.ofReal *ᵥ y + z = μ • z) :
    μ ∈ spectrum ℂ ((ibsReducedMatrix A₁ A₂ Phat).map Complex.ofReal) := by
  have hμ_sub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hy : y ≠ 0 := fun hy0 ↦ hv <| by
    rw [hy0, mulVec_zero, add_zero] at htop
    rw [hy0, mulVec_zero, zero_add] at hbot
    have hx0 : (μ - 1) • x = 0 := by rw [sub_smul, one_smul, ← htop, sub_self]
    have hz0 : (μ - 1) • z = 0 := by rw [sub_smul, one_smul, ← hbot, sub_self]
    exact vec3_eq_zero_iff.mpr
      ⟨(smul_eq_zero.mp hx0).resolve_left hμ_sub, hy0,
        (smul_eq_zero.mp hz0).resolve_left hμ_sub⟩
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨y, hy, hmid⟩

end ReducedMatrix

/-! ### 2. Eigenstructure of `ibs2PrecondMatrix` -/

section IBS2LiftingLinearIndependent

/-- Given bases `bx` of `ι₁ → ℝ` and `bz` of `ι₃ → ℝ`, the family
`Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 0 (bz j))` is linearly independent over `ℝ`. -/
theorem linearIndependent_ibs2UnitBasisLift {ι₁ ι₂ ι₃ κ₁ κ₃ : Type*}
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ)) (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
        (fun j ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz j))) := by
  have hcomp :
      (vec3Proj13 ι₁ ι₂ ι₃ ∘
          Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
            (fun j ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz j))) =
        ⇑(bx.prod bz) := by
    funext s; rcases s with i | j <;> ext <;> simp [vec3Proj13, vec3_inl_inl, vec3_inr]
  exact LinearIndependent.of_comp (vec3Proj13 ι₁ ι₂ ι₃)
    (hcomp.symm ▸ (bx.prod bz).linearIndependent)

/-- Lifting any linearly independent family `y_fam : κ → (ι₂ → ℝ)` via
`i ↦ vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))` preserves linear
independence over `ℝ`. -/
theorem linearIndependent_ibs2NonUnitLift {ι₁ ι₂ ι₃ κ : Type*} [Fintype ι₂]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (μ : ℝ)
    {y_fam : κ → (ι₂ → ℝ)} (hli : LinearIndependent ℝ y_fam) :
    LinearIndependent ℝ (fun i ↦
      vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) := by
  have hcomp :
      (vec3Proj2 ι₁ ι₂ ι₃ ∘ fun i ↦
        vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) =
      y_fam := funext fun _ ↦ vec3Proj2_vec3 _ _ _
  exact LinearIndependent.of_comp (vec3Proj2 ι₁ ι₂ ι₃) (hcomp.symm ▸ hli)

end IBS2LiftingLinearIndependent

section IBS2Eigenstructure

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- **Unit eigenspace characterization for `ibs2PrecondMatrix`**: when `Phat` is invertible,
`vec3 x y z` lies in the `1`-eigenspace of `(ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin` if and only
if `y = 0`. -/
theorem mem_eigenspace_ibs2PrecondMatrix_one_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔ y = 0 := by
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, one_smul,
    ibs2PrecondMatrix_mulVec_vec3 A₁ A₂ hP, vec3_ext_iff]
  refine ⟨fun ⟨htop, hmid, hbot⟩ ↦ ?_, fun hy ↦ by subst hy; simp⟩
  have hA₁y : A₁ *ᵥ y = 0 := by simpa using htop
  have hA₂y : A₂ *ᵥ y = 0 := by simpa using hbot
  have hdiff : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec y A₁ᵀ A₁, ← mulVec_mulVec y A₂ᵀ A₂, hA₁y, hA₂y,
      mulVec_zero, mulVec_zero, sub_self]
  rw [← mulVec_mulVec, hdiff, mulVec_zero] at hmid
  exact hmid.symm

/-- Positive-definite specialization of `mem_eigenspace_ibs2PrecondMatrix_one_iff`. -/
theorem mem_eigenspace_ibs2PrecondMatrix_one_iff_of_posDef
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔ y = 0 :=
  mem_eigenspace_ibs2PrecondMatrix_one_iff A₁ A₂ hPhat.isUnit x y z

/-- Linear equivalence `((ι₁ → ℝ) × (ι₃ → ℝ)) ≃ₗ[ℝ] eigenspace (ibs2PrecondMatrix A₁ A₂ Phat) 1`
sending `(x, z)` to `vec3 x 0 z` under `IsUnit Phat`. -/
noncomputable def ibs2UnitEigenspaceEquiv (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ((ι₁ → ℝ) × (ι₃ → ℝ)) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) where
  toFun xz :=
    ⟨vec3 xz.1 0 xz.2, (mem_eigenspace_ibs2PrecondMatrix_one_iff A₁ A₂ hP xz.1 0 xz.2).mpr rfl⟩
  map_add' xz₁ xz₂ := Subtype.ext <| by
    change vec3 (xz₁.1 + xz₂.1) 0 (xz₁.2 + xz₂.2) = vec3 xz₁.1 0 xz₁.2 + vec3 xz₂.1 0 xz₂.2
    rw [vec3_add_vec3, add_zero]
  map_smul' c xz := Subtype.ext <| by
    change vec3 (c • xz.1) 0 (c • xz.2) = c • vec3 xz.1 0 xz.2
    rw [vec3_smul, smul_zero]
  invFun v :=
    (fun i ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inl i)),
      fun k ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inr k))
  left_inv xz := by ext <;> simp [vec3_inl_inl, vec3_inr]
  right_inv v := Subtype.ext <| by
    have hv := v.2
    rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv ⊢
    have hy := (mem_eigenspace_ibs2PrecondMatrix_one_iff A₁ A₂ hP _ _ _).mp hv
    change vec3 _ 0 _ = _; rw [hy]

@[simp, grind =]
theorem coe_ibs2UnitEigenspaceEquiv_apply (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (xz : (ι₁ → ℝ) × (ι₃ → ℝ)) :
    (ibs2UnitEigenspaceEquiv A₁ A₂ hP xz : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) = vec3 xz.1 0 xz.2 := by rfl

@[simp, grind =]
theorem ibs2UnitEigenspaceEquiv_symm_apply (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (v : ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    (ibs2UnitEigenspaceEquiv A₁ A₂ hP).symm v =
      (fun i ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inl i)),
        fun k ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inr k)) := by rfl

/-- Canonical basis of the `1`-eigenspace of `ibs2PrecondMatrix A₁ A₂ Phat` induced by bases `bx` of
`ι₁ → ℝ` and `bz` of `ι₃ → ℝ`. -/
noncomputable def ibs2UnitBasis {κ₁ κ₃ : Type*} (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ)) (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    Module.Basis (κ₁ ⊕ κ₃) ℝ
      ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) :=
  (bx.prod bz).map (ibs2UnitEigenspaceEquiv A₁ A₂ hP)

@[simp, grind =]
theorem coe_ibs2UnitBasis_apply {κ₁ κ₃ : Type*} (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ)) (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) (s : κ₁ ⊕ κ₃) :
    (ibs2UnitBasis A₁ A₂ hP bx bz s : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 0 (bz j)) s := by
  cases s <;> simp [ibs2UnitBasis]

/-- Given bases `bx` of `ι₁ → ℝ` and `bz` of `ι₃ → ℝ`, the family
`Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 0 (bz j))` spans the `1`-eigenspace of
`(ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin` under `IsUnit Phat`. -/
theorem span_ibs2UnitBasisLift {κ₁ κ₃ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ)) (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    Submodule.span ℝ
        (Set.range (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
          (fun j ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz j)))) =
      Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
  have hfun : (fun s ↦ (ibs2UnitBasis A₁ A₂ hP bx bz s : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)) =
      Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 0 (bz j)) :=
    funext (coe_ibs2UnitBasis_apply A₁ A₂ hP bx bz)
  rw [← hfun]; exact span_subtype_comp_basis (ibs2UnitBasis A₁ A₂ hP bx bz)

/-- **Geometric multiplicity of eigenvalue `1` for `ibs2PrecondMatrix`**: under `IsUnit Phat`, the
`1`-eigenspace of `(ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin` has dimension
`Fintype.card ι₁ + Fintype.card ι₃`. -/
theorem finrank_eigenspace_ibs2PrecondMatrix_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ := by
  rw [← (ibs2UnitEigenspaceEquiv A₁ A₂ hP).finrank_eq, Module.finrank_prod,
    Module.finrank_pi ℝ, Module.finrank_pi ℝ]

/-- Positive-definite specialization of `finrank_eigenspace_ibs2PrecondMatrix_one`. -/
theorem finrank_eigenspace_ibs2PrecondMatrix_one_of_posDef
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ :=
  finrank_eigenspace_ibs2PrecondMatrix_one A₁ A₂ hPhat.isUnit

/-- **Non-unit eigenspace characterization for `ibs2PrecondMatrix`**: for `IsUnit Phat` and `μ ≠ 1`,
`vec3 x y z` belongs to the `μ`-eigenspace of `(ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin` if and only
if `x = (μ - 1)⁻¹ • (A₁ *ᵥ y)`, `z = (μ - 1)⁻¹ • (A₂ *ᵥ y)`, and
`ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y`. -/
theorem mem_eigenspace_ibs2PrecondMatrix_ne_one_iff
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
      x = (μ - 1)⁻¹ • (A₁ *ᵥ y) ∧ z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
        ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y := by
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs2PrecondMatrix_mulVec_vec3 A₁ A₂ hP, ← ibsReducedMatrix_def, vec3_smul, vec3_ext_iff]
  refine ⟨fun ⟨htop, hmid, hbot⟩ ↦ ?_, fun ⟨hx, hz, hmid⟩ ↦ ?_⟩
  · have hx_sub : (μ - 1) • x = A₁ *ᵥ y := by rw [sub_smul, one_smul, sub_eq_iff_eq_add', htop]
    have hz_sub : (μ - 1) • z = A₂ *ᵥ y := by rw [sub_smul, one_smul, sub_eq_iff_eq_add, hbot]
    exact ⟨by rw [← hx_sub, inv_smul_smul₀ hμ1], by rw [← hz_sub, inv_smul_smul₀ hμ1], hmid⟩
  · refine ⟨?_, hmid, ?_⟩
    · rw [hx, smul_smul]
      calc (μ - 1)⁻¹ • (A₁ *ᵥ y) + A₁ *ᵥ y
          = ((μ - 1)⁻¹ + 1) • (A₁ *ᵥ y) := by rw [add_smul, one_smul]
        _ = (μ * (μ - 1)⁻¹) • (A₁ *ᵥ y) := by congr 1; field_simp [hμ1]; ring
    · rw [hz, smul_smul]
      calc A₂ *ᵥ y + (μ - 1)⁻¹ • (A₂ *ᵥ y)
          = (1 + (μ - 1)⁻¹) • (A₂ *ᵥ y) := by rw [add_smul, one_smul]
        _ = (μ * (μ - 1)⁻¹) • (A₂ *ᵥ y) := by congr 1; field_simp [hμ1]; ring

/-- Linear equivalence between the `μ`-eigenspace of `ibsReducedMatrix A₁ A₂ Phat` and the
`μ`-eigenspace of `ibs2PrecondMatrix A₁ A₂ Phat` for `IsUnit Phat` and `μ ≠ 1`. -/
noncomputable def ibs2NonUnitEigenspaceEquiv
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) :
    ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) where
  toFun y :=
    ⟨vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)),
      (mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr
        ⟨rfl, rfl, Module.End.mem_eigenspace_iff.mp y.2⟩⟩
  map_add' y₁ y₂ := Subtype.ext <| by
    change vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ (y₁.1 + y₂.1))) (y₁.1 + y₂.1)
        ((μ - 1)⁻¹ • (A₂ *ᵥ (y₁.1 + y₂.1))) = _
    rw [mulVec_add, mulVec_add, smul_add, smul_add, ← vec3_add_vec3]; rfl
  map_smul' c y := Subtype.ext <| by
    change vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ (c • y.1))) (c • y.1)
        ((μ - 1)⁻¹ • (A₂ *ᵥ (c • y.1))) = _
    rw [mulVec_smul, mulVec_smul, smul_comm (μ - 1)⁻¹ c, smul_comm (μ - 1)⁻¹ c, ← vec3_smul]; rfl
  invFun v :=
    ⟨fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)), by
      have hv := v.2
      rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv
      exact Module.End.mem_eigenspace_iff.mpr
        ((mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv).2.2⟩
  left_inv y := by ext j; simp [vec3_inl_inr]
  right_inv v := Subtype.ext <| by
    have hv := v.2
    rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv ⊢
    obtain ⟨hx, hz, -⟩ := (mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv
    change vec3 _ _ _ = _; rw [← hx, ← hz]

@[simp, grind =]
theorem coe_ibs2NonUnitEigenspaceEquiv_apply
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (y : ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ)) :
    (ibs2NonUnitEigenspaceEquiv A₁ A₂ hP hμ y : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)) := by rfl

@[simp, grind =]
theorem coe_ibs2NonUnitEigenspaceEquiv_symm_apply
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (v : ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ)) :
    ((ibs2NonUnitEigenspaceEquiv A₁ A₂ hP hμ).symm v : ι₂ → ℝ) =
      fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)) := by rfl

/-- For `IsUnit Phat` and `μ ≠ 1`, the geometric multiplicity of `μ` for `ibs2PrecondMatrix`
equals its geometric multiplicity for `ibsReducedMatrix`. -/
theorem finrank_eigenspace_ibs2PrecondMatrix_ne_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :=
  (ibs2NonUnitEigenspaceEquiv A₁ A₂ hP hμ).symm.finrank_eq

/-- Under `IsUnit Phat` and `μ ≠ 1`, any linearly independent family `y_fam` of `μ`-eigenvectors
of `ibsReducedMatrix A₁ A₂ Phat` lifts to a linearly independent family of `μ`-eigenvectors of
`ibs2PrecondMatrix A₁ A₂ Phat`. -/
theorem hasEigenvector_ibs2NonUnitLift {κ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) {y_fam : κ → (ι₂ → ℝ)} (hli : LinearIndependent ℝ y_fam)
    (heig : ∀ i : κ, ibsReducedMatrix A₁ A₂ Phat *ᵥ y_fam i = μ • y_fam i) :
    LinearIndependent ℝ (fun i ↦
        vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) ∧
      ∀ i : κ, Module.End.HasEigenvector (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ
        (vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) := by
  refine ⟨linearIndependent_ibs2NonUnitLift A₁ A₂ μ hli, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr ⟨rfl, rfl, heig i⟩
  · intro h0; exact hli.ne_zero i (vec3_eq_zero_iff.mp h0).2.1

/-- Lifting a basis of the `μ`-eigenspace of `ibsReducedMatrix A₁ A₂ Phat` (`μ ≠ 1`) spans the
`μ`-eigenspace of `ibs2PrecondMatrix A₁ A₂ Phat`. -/
theorem span_ibs2NonUnitBasisLift {κ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (by_ : Module.Basis κ ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ)) :
    Submodule.span ℝ (Set.range fun i : κ ↦
        vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1))) =
      Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ :=
  span_subtype_comp_basis (by_.map (ibs2NonUnitEigenspaceEquiv A₁ A₂ hP hμ))

/-- Canonical linear equivalence via middle-block projection between the sum of all non-unit real
eigenspaces of `ibs2PrecondMatrix A₁ A₂ Phat` and that of `ibsReducedMatrix A₁ A₂ Phat` under
`IsUnit Phat`. -/
noncomputable def ibs2NonUnitBiSupEquiv
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≃ₗ[ℝ]
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) := by
  refine biSupNeOneEquivOfProj
    (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin (ibsReducedMatrix A₁ A₂ Phat).mulVecLin
    (vec3Proj2 ι₁ ι₂ ι₃) (fun {μ} hμ ↦ le_antisymm ?_ ?_) (fun {μ} hμ v hv hπv ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    rw [← vec3_surjective v] at hv ⊢
    rw [vec3Proj2_vec3, Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact ((mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv).2.2
  · intro y hy; rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hy
    exact ⟨vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y)) y ((μ - 1)⁻¹ • (A₂ *ᵥ y)),
      (mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr ⟨rfl, rfl, hy⟩,
      vec3Proj2_vec3 _ y _⟩
  · rw [← vec3_surjective v] at hv hπv ⊢; rw [vec3Proj2_vec3] at hπv
    obtain ⟨hx, hz, -⟩ := (mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv
    rw [hπv, mulVec_zero, smul_zero] at hx hz
    exact vec3_eq_zero_iff.mpr ⟨hx, hπv, hz⟩

/-- Under `IsUnit Phat`, the total number of linearly independent real eigenvectors of
`ibs2PrecondMatrix A₁ A₂ Phat` associated with non-unit eigenvalues equals that of
`ibsReducedMatrix A₁ A₂ Phat`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_eq_ibsReducedMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :=
  (ibs2NonUnitBiSupEquiv A₁ A₂ hP).finrank_eq

/-- Under `Phat.PosDef`, the dimension `h` of the span of all non-unit real eigenspaces of
`ibs2PrecondMatrix A₁ A₂ Phat` equals
`Fintype.card ι₂ - Module.finrank ℝ ↥(eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1)`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₂ -
        Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) := by
  rw [finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_eq_ibsReducedMatrix A₁ A₂ hPhat.isUnit,
    finrank_biSup_ne_one_eigenspace_ibsReducedMatrix A₁ A₂ hPhat]

/-- Under `IsUnit Phat`, the dimension of the span of all non-unit real eigenspaces of
`ibs2PrecondMatrix A₁ A₂ Phat` is at most `Fintype.card ι₂`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_le
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
      Fintype.card ι₂ := by
  rw [finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_eq_ibsReducedMatrix A₁ A₂ hP]
  exact finrank_biSup_ne_one_eigenspace_ibsReducedMatrix_le A₁ A₂ Phat

/-- Under `IsUnit Phat`, every non-unit eigenvalue `μ ≠ 1` of `ibs2PrecondMatrix A₁ A₂ Phat` has
geometric multiplicity at most `h`, where `h ≤ Fintype.card ι₂` is the dimension of the span of all
non-unit real eigenspaces. -/
theorem finrank_eigenspace_ibs2PrecondMatrix_ne_one_le
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    let h := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    ∀ μ : ℝ, μ ≠ 1 →
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤ h ∧
        h ≤ Fintype.card ι₂ := fun μ hμ ↦
  ⟨Submodule.finrank_mono
    (le_iSup₂ (f := fun ν (_ : ν ≠ 1) ↦
      Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin ν) μ hμ),
    finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_le A₁ A₂ hP⟩

/-- Under `IsUnit Phat`, the total number of linearly independent real eigenvectors of
`ibs2PrecondMatrix A₁ A₂ Phat` equals `Fintype.card ι₁ + Fintype.card ι₃ + h`. -/
theorem finrank_iSup_eigenspace_ibs2PrecondMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    let h := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₁ + Fintype.card ι₃ + h := by
  intro h
  rw [finrank_iSup_eigenspace_eq_add (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin,
    finrank_eigenspace_ibs2PrecondMatrix_one A₁ A₂ hP]

/-- **Positive real interval `(0, 2)` enclosure for `ibs2PrecondMatrix`**: under `Phat.PosDef`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every complex
eigenvalue `μ` of `ibs2PrecondMatrix A₁ A₂ Phat` satisfies `μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2`. -/
theorem eigenvalue_ibs2PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 := by
  by_cases hμ1 : μ = 1
  · subst hμ1; simp
  · obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    rw [← vec3_surjective v] at hv heig
    rw [ibs2PrecondMatrix_map_ofReal_mulVec_vec3 A₁ A₂ hPhat.isUnit,
      ← ibsReducedMatrix_def, vec3_smul, vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    exact eigenvalue_ibsReducedMatrix_mem_Ioo hPhat hspd h
      (mem_spectrum_ibsReducedMatrix_of_even_blocks A₁ hμ1 hv htop hmid hbot)

/-- Real eigenvalue version of `eigenvalue_ibs2PrecondMatrix_mem_Ioo`. -/
theorem hasEigenvalue_ibs2PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) :
    μ ∈ Set.Ioo 0 2 := by
  simpa using (eigenvalue_ibs2PrecondMatrix_mem_Ioo hPhat hspd h
    (ofReal_mem_spectrum_map_ofReal_of_hasEigenvalue hμ)).2

/-- **Complete eigenstructure of `ibs2PrecondMatrix`**: under `Phat.PosDef`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, the
preconditioned matrix `M₂⁻¹ A` has `Fintype.card ι₁ + Fintype.card ι₃ + h` linearly independent
real eigenvectors (`h ≤ Fintype.card ι₂`), eigenvalue `1` has geometric multiplicity
`Fintype.card ι₁ + Fintype.card ι₃` with eigenspace `{vec3 x 0 z}`, non-unit eigenpairs lift from
`ibsReducedMatrix A₁ A₂ Phat` via `((μ - 1)⁻¹ • A₁ y; y; (μ - 1)⁻¹ • A₂ y)`, and all eigenvalues
lie in `Set.Ioo 0 2`. -/
theorem ibs2PrecondMatrix_eigenstructure
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) :
    let h_nonunit := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₁ + Fintype.card ι₃ + h_nonunit ∧
    h_nonunit = Fintype.card ι₂ -
      Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) ∧
    h_nonunit ≤ Fintype.card ι₂ ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ ∧
    (∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ),
      vec3 x y z ∈ Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔ y = 0) ∧
    (∀ μ : ℝ, μ ≠ 1 →
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
        h_nonunit ∧
      ∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ),
        vec3 x y z ∈ Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
          x = (μ - 1)⁻¹ • (A₁ *ᵥ y) ∧ z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
            ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y) ∧
    (∀ μ : ℂ, μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) →
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) :=
  ⟨finrank_iSup_eigenspace_ibs2PrecondMatrix A₁ A₂ hPhat.isUnit,
    finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix A₁ A₂ hPhat,
    finrank_biSup_ne_one_eigenspace_ibs2PrecondMatrix_le A₁ A₂ hPhat.isUnit,
    finrank_eigenspace_ibs2PrecondMatrix_one_of_posDef A₁ A₂ hPhat,
    mem_eigenspace_ibs2PrecondMatrix_one_iff_of_posDef A₁ A₂ hPhat,
    fun μ hμ ↦ ⟨(finrank_eigenspace_ibs2PrecondMatrix_ne_one_le A₁ A₂ hPhat.isUnit μ hμ).1,
      mem_eigenspace_ibs2PrecondMatrix_ne_one_iff A₁ A₂ hPhat.isUnit hμ⟩,
    fun _ hμ ↦ eigenvalue_ibs2PrecondMatrix_mem_Ioo hPhat hspd h hμ⟩

end IBS2Eigenstructure

/-! ### 3. Eigenstructure of `ibs4PrecondMatrix` -/

section IBS4LiftingLinearIndependent

/-- Lifting bases `bx` of `ι₁ → ℝ`, `by_` of any submodule `S ≤ (ι₂ → ℝ)`, and `bz` of `ι₃ → ℝ`
via `(bx i; 0; 0)`, `(0; by_ j; 0)`, and `(0; 0; bz k)` yields a linearly independent family over
`ℝ`. -/
theorem linearIndependent_ibs4UnitBasisLift {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    {S : Submodule ℝ (ι₂ → ℝ)} (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (by_ : Module.Basis κ₂ ℝ ↥S) (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    LinearIndependent ℝ
      (Sum.elim
        (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
          (fun j ↦ vec3 (0 : ι₁ → ℝ) (by_ j).1 (0 : ι₃ → ℝ)))
        (fun k ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz k))) := by
  have hxy := linearIndependent_inl_union_inr' bx.linearIndependent
    (linearIndependent_subtype_comp_basis by_)
  have hxyz := linearIndependent_inl_union_inr' hxy bz.linearIndependent
  have hcomp :
      (vec3Unpack ι₁ ι₂ ι₃ ∘
        Sum.elim
          (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
            (fun j ↦ vec3 (0 : ι₁ → ℝ) (by_ j).1 (0 : ι₃ → ℝ)))
          (fun k ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz k))) =
      Sum.elim
        (LinearMap.inl ℝ ((ι₁ → ℝ) × (ι₂ → ℝ)) (ι₃ → ℝ) ∘
          Sum.elim (LinearMap.inl ℝ (ι₁ → ℝ) (ι₂ → ℝ) ∘ ⇑bx)
            (LinearMap.inr ℝ (ι₁ → ℝ) (ι₂ → ℝ) ∘ fun j ↦ (by_ j : ι₂ → ℝ)))
        (LinearMap.inr ℝ ((ι₁ → ℝ) × (ι₂ → ℝ)) (ι₃ → ℝ) ∘ ⇑bz) := by
    funext s
    rcases s with (i | j) | k <;> ext <;> simp [vec3Unpack, vec3_inl_inl, vec3_inl_inr, vec3_inr]
  exact LinearIndependent.of_comp (vec3Unpack ι₁ ι₂ ι₃) (hcomp.symm ▸ hxyz)

/-- Lifting any linearly independent family `y_fam : κ → (ι₂ → ℝ)` via
`i ↦ vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))` preserves linear independence
over `ℝ`. -/
theorem linearIndependent_ibs4NonUnitLift {ι₁ ι₂ ι₃ κ : Type*} [Fintype ι₂]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (μ : ℝ)
    {y_fam : κ → (ι₂ → ℝ)} (hli : LinearIndependent ℝ y_fam) :
    LinearIndependent ℝ (fun i ↦
      vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) := by
  have hcomp :
      (vec3Proj2 ι₁ ι₂ ι₃ ∘ fun i ↦
        vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) =
      y_fam := funext fun _ ↦ vec3Proj2_vec3 _ _ _
  exact LinearIndependent.of_comp (vec3Proj2 ι₁ ι₂ ι₃) (hcomp.symm ▸ hli)

end IBS4LiftingLinearIndependent

section IBS4Eigenstructure

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- **Unit eigenspace characterization for `ibs4PrecondMatrix`**: when `Phat` is invertible,
`vec3 x y z` lies in the `1`-eigenspace of `(ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin` if and only
if `(Phat - A₁ᵀ * A₁) *ᵥ y = 0` and `A₂ *ᵥ y = 0`. -/
theorem mem_eigenspace_ibs4PrecondMatrix_one_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
      (Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 := by
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, one_smul,
    ibs4PrecondMatrix_mulVec_vec3 A₁ A₂ hP, ← ibsReducedMatrix_def, vec3_ext_iff]
  refine ⟨fun ⟨_, hmid, hbot⟩ ↦ ?_, fun ⟨hdiff, hA₂y⟩ ↦ ?_⟩
  · have hA₂y : A₂ *ᵥ y = 0 := by simpa using hbot
    have hgen : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y = Phat *ᵥ y := by
      simpa using (ibsReducedMatrix_mulVec_eq_smul_iff A₁ A₂ hP 1 y).mp (by simpa using hmid)
    rw [sub_mulVec, ← mulVec_mulVec y A₂ᵀ A₂, hA₂y, mulVec_zero, sub_zero] at hgen
    exact ⟨by rw [sub_mulVec, hgen, sub_self], hA₂y⟩
  · have hA₁y : (A₁ᵀ * A₁) *ᵥ y = Phat *ᵥ y :=
      (sub_eq_zero.mp (by rwa [sub_mulVec] at hdiff)).symm
    have hgen : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ y = (1 : ℝ) • (Phat *ᵥ y) := by
      rw [sub_mulVec, hA₁y, ← mulVec_mulVec y A₂ᵀ A₂, hA₂y, mulVec_zero, sub_zero, one_smul]
    have hmid : ibsReducedMatrix A₁ A₂ Phat *ᵥ y = y := by
      simpa using (ibsReducedMatrix_mulVec_eq_smul_iff A₁ A₂ hP 1 y).mpr hgen
    refine ⟨?_, hmid, by rw [hA₂y, zero_add]⟩
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hmid, sub_self, mulVec_zero, add_zero]

/-- Positive-definite specialization of `mem_eigenspace_ibs4PrecondMatrix_one_iff`. -/
theorem mem_eigenspace_ibs4PrecondMatrix_one_iff_of_posDef
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
      (Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 :=
  mem_eigenspace_ibs4PrecondMatrix_one_iff A₁ A₂ hPhat.isUnit x y z

/-- Linear equivalence between
`(ι₁ → ℝ) × ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) × (ι₃ → ℝ)`
and the `1`-eigenspace of `(ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin` under `IsUnit Phat`. -/
noncomputable def ibs4UnitEigenspaceEquiv (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ((ι₁ → ℝ) × ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) ×
        (ι₃ → ℝ)) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) where
  toFun xyz :=
    ⟨vec3 xyz.1 xyz.2.1.1 xyz.2.2, by
      obtain ⟨hdiff, hA₂⟩ := Submodule.mem_inf.mp xyz.2.1.2
      rw [LinearMap.mem_ker, mulVecLin_apply] at hdiff hA₂
      exact (mem_eigenspace_ibs4PrecondMatrix_one_iff A₁ A₂ hP _ _ _).mpr ⟨hdiff, hA₂⟩⟩
  map_add' a b := Subtype.ext (vec3_add_vec3 a.1 b.1 a.2.1.1 b.2.1.1 a.2.2 b.2.2).symm
  map_smul' c a := Subtype.ext (vec3_smul c a.1 a.2.1.1 a.2.2).symm
  invFun v :=
    (fun i ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inl i)),
      (⟨fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)), by
          have hv := v.2
          rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv
          obtain ⟨hdiff, hA₂⟩ :=
            (mem_eigenspace_ibs4PrecondMatrix_one_iff A₁ A₂ hP _ _ _).mp hv
          exact Submodule.mem_inf.mpr ⟨hdiff, hA₂⟩⟩,
        fun k ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inr k)))
  left_inv xyz := by
    ext : 1
    · ext i; exact vec3_inl_inl _ _ _ i
    · ext : 1
      · apply Subtype.ext; ext j; exact vec3_inl_inr _ _ _ j
      · ext k; exact vec3_inr _ _ _ k
  right_inv v := Subtype.ext (vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ))

@[simp, grind =]
theorem coe_ibs4UnitEigenspaceEquiv_apply (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (xyz : (ι₁ → ℝ) ×
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) × (ι₃ → ℝ)) :
    (ibs4UnitEigenspaceEquiv A₁ A₂ hP xyz : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 xyz.1 xyz.2.1.1 xyz.2.2 := by rfl

@[simp, grind =]
theorem ibs4UnitEigenspaceEquiv_symm_fst (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (v : ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    ((ibs4UnitEigenspaceEquiv A₁ A₂ hP).symm v).1 =
      fun i ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inl i)) := by rfl

@[simp, grind =]
theorem coe_ibs4UnitEigenspaceEquiv_symm_snd_fst (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (v : ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    (((ibs4UnitEigenspaceEquiv A₁ A₂ hP).symm v).2.1 : ι₂ → ℝ) =
      fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)) := by rfl

@[simp, grind =]
theorem ibs4UnitEigenspaceEquiv_symm_snd_snd (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (v : ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    ((ibs4UnitEigenspaceEquiv A₁ A₂ hP).symm v).2.2 =
      fun k ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inr k) := by rfl

/-- Canonical basis of the `1`-eigenspace of `ibs4PrecondMatrix A₁ A₂ Phat` induced by bases of
`ι₁ → ℝ`, `LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin`, and
`ι₃ → ℝ`. -/
noncomputable def ibs4UnitBasis {κ₁ κ₂ κ₃ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (by_ : Module.Basis κ₂ ℝ
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin))
    (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    Module.Basis ((κ₁ ⊕ κ₂) ⊕ κ₃) ℝ
      ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) :=
  ((bx.prod (by_.prod bz)).reindex (Equiv.sumAssoc κ₁ κ₂ κ₃).symm).map
    (ibs4UnitEigenspaceEquiv A₁ A₂ hP)

@[simp, grind =]
theorem coe_ibs4UnitBasis_apply {κ₁ κ₂ κ₃ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (by_ : Module.Basis κ₂ ℝ
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin))
    (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) (s : (κ₁ ⊕ κ₂) ⊕ κ₃) :
    (ibs4UnitBasis A₁ A₂ hP bx by_ bz s : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      Sum.elim (Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 (by_ j).1 0))
        (fun k ↦ vec3 0 0 (bz k)) s := by
  rcases s with (i | j) | k <;> simp [ibs4UnitBasis]

/-- Lifting bases `bx` of `ι₁ → ℝ`, `by_` of `ker(Phat - A₁ᵀ A₁) ⊓ ker(A₂)`, and `bz` of `ι₃ → ℝ`
via `(bx i; 0; 0)`, `(0; by_ j; 0)`, and `(0; 0; bz k)` spans the `1`-eigenspace of
`(ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin` under `IsUnit Phat`. -/
theorem span_ibs4UnitBasisLift {κ₁ κ₂ κ₃ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (by_ : Module.Basis κ₂ ℝ
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin))
    (bz : Module.Basis κ₃ ℝ (ι₃ → ℝ)) :
    Submodule.span ℝ
        (Set.range (Sum.elim
          (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) (0 : ι₃ → ℝ))
            (fun j ↦ vec3 (0 : ι₁ → ℝ) (by_ j).1 (0 : ι₃ → ℝ)))
          (fun k ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz k)))) =
      Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
  have hfun : (fun s ↦ (ibs4UnitBasis A₁ A₂ hP bx by_ bz s : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)) =
      Sum.elim (Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 (by_ j).1 0))
        (fun k ↦ vec3 0 0 (bz k)) :=
    funext (coe_ibs4UnitBasis_apply A₁ A₂ hP bx by_ bz)
  rw [← hfun]; exact span_subtype_comp_basis (ibs4UnitBasis A₁ A₂ hP bx by_ bz)

/-- **Geometric multiplicity of eigenvalue `1` for `ibs4PrecondMatrix`**: under `IsUnit Phat`, the
`1`-eigenspace of `(ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin` has dimension
`Fintype.card ι₁ + Fintype.card ι₃ +
  Module.finrank ℝ ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin)`. -/
theorem finrank_eigenspace_ibs4PrecondMatrix_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ +
        Module.finrank ℝ
          ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) := by
  rw [← (ibs4UnitEigenspaceEquiv A₁ A₂ hP).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi ℝ, Module.finrank_pi ℝ]; omega

/-- Positive-definite specialization of `finrank_eigenspace_ibs4PrecondMatrix_one`. -/
theorem finrank_eigenspace_ibs4PrecondMatrix_one_of_posDef
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ +
        Module.finrank ℝ
          ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) :=
  finrank_eigenspace_ibs4PrecondMatrix_one A₁ A₂ hPhat.isUnit

/-- **Non-unit eigenspace characterization for `ibs4PrecondMatrix`**: for `IsUnit Phat` and `μ ≠ 1`,
`vec3 x y z` belongs to the `μ`-eigenspace of `(ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin` if and only
if `x = -(A₁ *ᵥ y)`, `z = (μ - 1)⁻¹ • (A₂ *ᵥ y)`, and
`ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y`. -/
theorem mem_eigenspace_ibs4PrecondMatrix_ne_one_iff
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    vec3 x y z ∈ Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
      x = -(A₁ *ᵥ y) ∧ z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
        ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y := by
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs4PrecondMatrix_mulVec_vec3 A₁ A₂ hP, ← ibsReducedMatrix_def, vec3_smul, vec3_ext_iff]
  refine ⟨fun ⟨htop, hmid, hbot⟩ ↦ ?_, fun ⟨hx, hz, hmid⟩ ↦ ?_⟩
  · have htop_eval : (A₁ * (1 - ibsReducedMatrix A₁ A₂ Phat)) *ᵥ y = (1 - μ) • (A₁ *ᵥ y) := by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hmid, sub_smul, one_smul, mulVec_sub,
        mulVec_smul]
    rw [htop_eval] at htop
    have hx_sub : (μ - 1) • x = (μ - 1) • (-(A₁ *ᵥ y)) := by
      calc (μ - 1) • x = μ • x - x := by rw [sub_smul, one_smul]
        _ = (1 - μ) • (A₁ *ᵥ y) := by rw [← htop, add_sub_cancel_left]
        _ = (μ - 1) • (-(A₁ *ᵥ y)) := by rw [smul_neg, ← neg_smul, neg_sub]
    have hx : x = -(A₁ *ᵥ y) := by
      simpa [inv_smul_smul₀ hμ1] using congrArg ((μ - 1)⁻¹ • ·) hx_sub
    have hz_sub : (μ - 1) • z = A₂ *ᵥ y := by rw [sub_smul, one_smul, sub_eq_iff_eq_add, hbot]
    exact ⟨hx, by rw [← hz_sub, inv_smul_smul₀ hμ1], hmid⟩
  · refine ⟨?_, hmid, ?_⟩
    · rw [hx, ← mulVec_mulVec, sub_mulVec, one_mulVec, hmid, mulVec_sub, mulVec_smul, smul_neg]
      abel
    · rw [hz, smul_smul]
      calc A₂ *ᵥ y + (μ - 1)⁻¹ • (A₂ *ᵥ y)
          = (1 + (μ - 1)⁻¹) • (A₂ *ᵥ y) := by rw [add_smul, one_smul]
        _ = (μ * (μ - 1)⁻¹) • (A₂ *ᵥ y) := by congr 1; field_simp [hμ1]; ring

/-- Linear equivalence between the `μ`-eigenspace of `ibsReducedMatrix A₁ A₂ Phat` and the
`μ`-eigenspace of `ibs4PrecondMatrix A₁ A₂ Phat` for `IsUnit Phat` and `μ ≠ 1`. -/
noncomputable def ibs4NonUnitEigenspaceEquiv
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) :
    ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) where
  toFun y :=
    ⟨vec3 (-(A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)),
      (mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr
        ⟨rfl, rfl, Module.End.mem_eigenspace_iff.mp y.2⟩⟩
  map_add' y₁ y₂ := Subtype.ext <| by
    change vec3 (-(A₁ *ᵥ (y₁.1 + y₂.1))) (y₁.1 + y₂.1)
        ((μ - 1)⁻¹ • (A₂ *ᵥ (y₁.1 + y₂.1))) = _
    rw [mulVec_add, neg_add, mulVec_add, smul_add, ← vec3_add_vec3]; rfl
  map_smul' c y := Subtype.ext <| by
    change vec3 (-(A₁ *ᵥ (c • y.1))) (c • y.1)
        ((μ - 1)⁻¹ • (A₂ *ᵥ (c • y.1))) = _
    rw [mulVec_smul, ← smul_neg, mulVec_smul, smul_comm (μ - 1)⁻¹ c, ← vec3_smul]; rfl
  invFun v :=
    ⟨fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)), by
      have hv := v.2
      rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv
      exact Module.End.mem_eigenspace_iff.mpr
        ((mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv).2.2⟩
  left_inv y := by ext j; simp [vec3_inl_inr]
  right_inv v := Subtype.ext <| by
    have hv := v.2
    rw [← vec3_surjective (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ)] at hv ⊢
    obtain ⟨hx, hz, -⟩ := (mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv
    change vec3 _ _ _ = _; rw [← hx, ← hz]

@[simp, grind =]
theorem coe_ibs4NonUnitEigenspaceEquiv_apply
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (y : ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ)) :
    (ibs4NonUnitEigenspaceEquiv A₁ A₂ hP hμ y : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 (-(A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)) := by rfl

@[simp, grind =]
theorem coe_ibs4NonUnitEigenspaceEquiv_symm_apply
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (v : ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ)) :
    ((ibs4NonUnitEigenspaceEquiv A₁ A₂ hP hμ).symm v : ι₂ → ℝ) =
      fun j ↦ (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (Sum.inl (Sum.inr j)) := by rfl

/-- For `IsUnit Phat` and `μ ≠ 1`, the geometric multiplicity of `μ` for `ibs4PrecondMatrix`
equals its geometric multiplicity for `ibsReducedMatrix`. -/
theorem finrank_eigenspace_ibs4PrecondMatrix_ne_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :=
  (ibs4NonUnitEigenspaceEquiv A₁ A₂ hP hμ).symm.finrank_eq

/-- Under `IsUnit Phat` and `μ ≠ 1`, any linearly independent family `y_fam` of `μ`-eigenvectors
of `ibsReducedMatrix A₁ A₂ Phat` lifts via `(-A₁ yᵢ; yᵢ; (μ - 1)⁻¹ • A₂ yᵢ)` to a linearly
independent family of `μ`-eigenvectors of `ibs4PrecondMatrix A₁ A₂ Phat`. -/
theorem hasEigenvector_ibs4NonUnitLift {κ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1) {y_fam : κ → (ι₂ → ℝ)} (hli : LinearIndependent ℝ y_fam)
    (heig : ∀ i : κ, ibsReducedMatrix A₁ A₂ Phat *ᵥ y_fam i = μ • y_fam i) :
    LinearIndependent ℝ (fun i ↦
        vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) ∧
      ∀ i : κ, Module.End.HasEigenvector (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ
        (vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) := by
  refine ⟨linearIndependent_ibs4NonUnitLift A₁ A₂ μ hli, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr ⟨rfl, rfl, heig i⟩
  · intro h0; exact hli.ne_zero i (vec3_eq_zero_iff.mp h0).2.1

/-- Lifting a basis of the `μ`-eigenspace of `ibsReducedMatrix A₁ A₂ Phat` (`μ ≠ 1`) spans the
`μ`-eigenspace of `ibs4PrecondMatrix A₁ A₂ Phat`. -/
theorem span_ibs4NonUnitBasisLift {κ : Type*}
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    {μ : ℝ} (hμ : μ ≠ 1)
    (by_ : Module.Basis κ ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ)) :
    Submodule.span ℝ (Set.range fun i : κ ↦
        vec3 (-(A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1))) =
      Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ :=
  span_subtype_comp_basis (by_.map (ibs4NonUnitEigenspaceEquiv A₁ A₂ hP hμ))

/-- Canonical linear equivalence via middle-block projection between the sum of all non-unit real
eigenspaces of `ibs4PrecondMatrix A₁ A₂ Phat` and that of `ibsReducedMatrix A₁ A₂ Phat` under
`IsUnit Phat`. -/
noncomputable def ibs4NonUnitBiSupEquiv
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≃ₗ[ℝ]
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) := by
  refine biSupNeOneEquivOfProj
    (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin (ibsReducedMatrix A₁ A₂ Phat).mulVecLin
    (vec3Proj2 ι₁ ι₂ ι₃) (fun {μ} hμ ↦ le_antisymm ?_ ?_) (fun {μ} hμ v hv hπv ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    rw [← vec3_surjective v] at hv ⊢
    rw [vec3Proj2_vec3, Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact ((mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv).2.2
  · intro y hy; rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hy
    exact ⟨vec3 (-(A₁ *ᵥ y)) y ((μ - 1)⁻¹ • (A₂ *ᵥ y)),
      (mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mpr ⟨rfl, rfl, hy⟩,
      vec3Proj2_vec3 _ y _⟩
  · rw [← vec3_surjective v] at hv hπv ⊢; rw [vec3Proj2_vec3] at hπv
    obtain ⟨hx, hz, -⟩ := (mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hP hμ _ _ _).mp hv
    rw [hπv, mulVec_zero, neg_zero] at hx; rw [hπv, mulVec_zero, smul_zero] at hz
    exact vec3_eq_zero_iff.mpr ⟨hx, hπv, hz⟩

/-- Under `IsUnit Phat`, the total number of linearly independent real eigenvectors of
`ibs4PrecondMatrix A₁ A₂ Phat` associated with non-unit eigenvalues equals that of
`ibsReducedMatrix A₁ A₂ Phat`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_eq_ibsReducedMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin μ) :=
  (ibs4NonUnitBiSupEquiv A₁ A₂ hP).finrank_eq

/-- Under `Phat.PosDef`, the dimension `h` of the span of all non-unit real eigenspaces of
`ibs4PrecondMatrix A₁ A₂ Phat` equals
`Fintype.card ι₂ - Module.finrank ℝ ↥(eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1)`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₂ -
        Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) := by
  rw [finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_eq_ibsReducedMatrix A₁ A₂ hPhat.isUnit,
    finrank_biSup_ne_one_eigenspace_ibsReducedMatrix A₁ A₂ hPhat]

/-- Under `IsUnit Phat`, the dimension of the span of all non-unit real eigenspaces of
`ibs4PrecondMatrix A₁ A₂ Phat` is at most `Fintype.card ι₂`. -/
theorem finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_le
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ
        ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
          Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
      Fintype.card ι₂ := by
  rw [finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_eq_ibsReducedMatrix A₁ A₂ hP]
  exact finrank_biSup_ne_one_eigenspace_ibsReducedMatrix_le A₁ A₂ Phat

/-- Under `IsUnit Phat`, every non-unit eigenvalue `μ ≠ 1` of `ibs4PrecondMatrix A₁ A₂ Phat` has
geometric multiplicity at most `h`, where `h ≤ Fintype.card ι₂` is the dimension of the span of all
non-unit real eigenspaces. -/
theorem finrank_eigenspace_ibs4PrecondMatrix_ne_one_le
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    let h := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    ∀ μ : ℝ, μ ≠ 1 →
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤ h ∧
        h ≤ Fintype.card ι₂ := fun μ hμ ↦
  ⟨Submodule.finrank_mono
    (le_iSup₂ (f := fun ν (_ : ν ≠ 1) ↦
      Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin ν) μ hμ),
    finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_le A₁ A₂ hP⟩

/-- Under `IsUnit Phat`, the total number of linearly independent real eigenvectors of
`ibs4PrecondMatrix A₁ A₂ Phat` equals
`Fintype.card ι₁ + Fintype.card ι₃ + dim(ker(Phat - A₁ᵀ A₁) ⊓ ker(A₂)) + h`. -/
theorem finrank_iSup_eigenspace_ibs4PrecondMatrix
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    let h := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₁ + Fintype.card ι₃ +
        Module.finrank ℝ
          ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) + h := by
  intro h
  rw [finrank_iSup_eigenspace_eq_add (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin,
    finrank_eigenspace_ibs4PrecondMatrix_one A₁ A₂ hP]

/-- **Positive real interval `(0, 2)` enclosure for `ibs4PrecondMatrix`**: under `Phat.PosDef`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, every complex
eigenvalue `μ` of `ibs4PrecondMatrix A₁ A₂ Phat` satisfies `μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2`. -/
theorem eigenvalue_ibs4PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 := by
  by_cases hμ1 : μ = 1
  · subst hμ1; simp
  · obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    rw [← vec3_surjective v] at hv heig
    rw [ibs4PrecondMatrix_map_ofReal_mulVec_vec3 A₁ A₂ hPhat.isUnit,
      ← ibsReducedMatrix_def, vec3_smul, vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    exact eigenvalue_ibsReducedMatrix_mem_Ioo hPhat hspd h
      (mem_spectrum_ibsReducedMatrix_of_even_blocks
        (A₁ * (1 - ibsReducedMatrix A₁ A₂ Phat)) hμ1 hv htop hmid hbot)

/-- Real eigenvalue version of `eigenvalue_ibs4PrecondMatrix_mem_Ioo`. -/
theorem hasEigenvalue_ibs4PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) :
    μ ∈ Set.Ioo 0 2 := by
  simpa using (eigenvalue_ibs4PrecondMatrix_mem_Ioo hPhat hspd h
    (ofReal_mem_spectrum_map_ofReal_of_hasEigenvalue hμ)).2

/-- **Complete eigenstructure of `ibs4PrecondMatrix`**: under `Phat.PosDef`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef`, the
preconditioned matrix `M₄⁻¹ A` has
`Fintype.card ι₁ + Fintype.card ι₃ + dim(ker(Phat - A₁ᵀ A₁) ⊓ ker(A₂)) + h` linearly independent
real eigenvectors (`h ≤ Fintype.card ι₂`), eigenvalue `1` has geometric multiplicity
`Fintype.card ι₁ + Fintype.card ι₃ + dim(ker(Phat - A₁ᵀ A₁) ⊓ ker(A₂))`, non-unit eigenpairs lift
from `ibsReducedMatrix A₁ A₂ Phat` via `(-A₁ y; y; (μ - 1)⁻¹ • A₂ y)`, and all eigenvalues lie in
`Set.Ioo 0 2`. -/
theorem ibs4PrecondMatrix_eigenstructure
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) :
    let h_nonunit := Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ)
    let d_ker := Module.finrank ℝ
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) =
      Fintype.card ι₁ + Fintype.card ι₃ + d_ker + h_nonunit ∧
    h_nonunit = Fintype.card ι₂ -
      Module.finrank ℝ ↥(Module.End.eigenspace (ibsReducedMatrix A₁ A₂ Phat).mulVecLin 1) ∧
    h_nonunit ≤ Fintype.card ι₂ ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ + d_ker ∧
    (∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ),
      vec3 x y z ∈ Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
        (Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0) ∧
    (∀ μ : ℝ, μ ≠ 1 →
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
        h_nonunit ∧
      ∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ),
        vec3 x y z ∈ Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
          x = -(A₁ *ᵥ y) ∧ z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
            ibsReducedMatrix A₁ A₂ Phat *ᵥ y = μ • y) ∧
    (∀ μ : ℂ, μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal) →
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) :=
  ⟨finrank_iSup_eigenspace_ibs4PrecondMatrix A₁ A₂ hPhat.isUnit,
    finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix A₁ A₂ hPhat,
    finrank_biSup_ne_one_eigenspace_ibs4PrecondMatrix_le A₁ A₂ hPhat.isUnit,
    finrank_eigenspace_ibs4PrecondMatrix_one_of_posDef A₁ A₂ hPhat,
    mem_eigenspace_ibs4PrecondMatrix_one_iff_of_posDef A₁ A₂ hPhat,
    fun μ hμ ↦ ⟨(finrank_eigenspace_ibs4PrecondMatrix_ne_one_le A₁ A₂ hPhat.isUnit μ hμ).1,
      mem_eigenspace_ibs4PrecondMatrix_ne_one_iff A₁ A₂ hPhat.isUnit hμ⟩,
    fun _ hμ ↦ eigenvalue_ibs4PrecondMatrix_mem_Ioo hPhat hspd h hμ⟩

end IBS4Eigenstructure

end Papers.arxiv_2603_00419

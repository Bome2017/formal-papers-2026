module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.SumOfSquares.MomentCone
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Calculus.Rademacher

/-!
# Facial Geometry of Positive Semidefinite and Spectrahedral Cones

This module formalizes symmetric matrix congruence, minimal faces of the positive semidefinite cone
and spectrahedral cones, almost-everywhere exposure of extreme points by random linear functionals
via Rademacher's theorem, and the correspondence between extreme points of trace-one slices and
extreme rays of Kang and Yang (`arXiv:2605.06854v1`, Sections 4 and 5.1) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».instMeasurableSpaceSymmFrobenius`,
  `Papers.«arxiv-2605.06854».instBorelSpaceSymmFrobenius`: scoped Borel measurable space on
  `Matrix.SymmFrobenius ι`, activating canonical Lebesgue/Haar measure `MeasureTheory.volume`.
- `Papers.«arxiv-2605.06854».congSymm`, `Papers.«arxiv-2605.06854».congSymm_inter_psdCone_eq`,
  `Papers.«arxiv-2605.06854».minFace_psdCone_congSymm_of_posDef`: symmetric matrix congruence,
  positive semidefinite intersection formula, and minimal-face formula on positive definite cores.
- `Papers.«arxiv-2605.06854».spectrahedralCone`, `Papers.«arxiv-2605.06854».IsSpectrahedralCone`,
  `Papers.«arxiv-2605.06854».mem_minFace_spectrahedral_iff_range_le`,
  `Papers.«arxiv-2605.06854».isSpectrahedralCone_of_isFaceOf`: spectrahedral cones, range
  characterization of minimal faces, and stability of spectrahedral cones under taking faces.
- `Papers.«arxiv-2605.06854».ae_unique_argmin_mem_extremePoints`,
  `Papers.«arxiv-2605.06854».exists_null_unique_argmin_mem_extremePoints`: almost-everywhere
  uniqueness and extremality of linear minimizers over nonempty compact convex sets.
- `Papers.«arxiv-2605.06854».IsExtremeRay`, `Papers.«arxiv-2605.06854».traceOneSlice`,
  `Papers.«arxiv-2605.06854».mem_extremePoints_traceOneSlice_iff_isExtremeRay`: extreme rays of
  pointed cones and trace-one slice extreme-point equivalence.

## Source correspondence

- `sections/simplex.tex`: `\label{lem:sim:V-sym-Vt-psd}`,
  `\label{lem:sim:minimal-faces-psd-cone}`.
- `sections/raydecomp.tex`: `\label{lem:ray:extreme-point}`, `\label{lem:ray:face}`,
  `\label{lem:ray:point-ray}`.

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open MeasureTheory
open scoped Matrix Topology

/-! ### Scoped Borel and Lebesgue/Haar measure on `Matrix.SymmFrobenius ι` -/

/-- Scoped Borel measurable space structure on `Matrix.SymmFrobenius ι`. -/
noncomputable scoped instance instMeasurableSpaceSymmFrobenius (ι : Type*) [Fintype ι] :
    MeasurableSpace (Matrix.SymmFrobenius ι) :=
  borel (Matrix.SymmFrobenius ι)

/-- Scoped `BorelSpace` witness on `Matrix.SymmFrobenius ι`. -/
scoped instance instBorelSpaceSymmFrobenius (ι : Type*) [Fintype ι] :
    BorelSpace (Matrix.SymmFrobenius ι) :=
  ⟨rfl⟩

/-! ### Congruence on `Matrix.SymmFrobenius`, PSD intersections, and spectrahedral faces -/

section CongruenceAndSpectrahedral

/-- Symmetric matrix congruence `C ↦ V C Vᵀ` from `Matrix.SymmFrobenius κ` to
`Matrix.SymmFrobenius ι`. -/
def congSymm {ι κ : Type*} [Fintype κ] (V : Matrix ι κ ℝ) :
    Matrix.SymmFrobenius κ →ₗ[ℝ] Matrix.SymmFrobenius ι where
  toFun C := Matrix.SymmFrobenius.ofIsSymm (V * C.toMatrix * Vᵀ) <| by
    change (V * C.toMatrix * Vᵀ)ᵀ = V * C.toMatrix * Vᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      C.transpose_toMatrix, Matrix.mul_assoc]
  map_add' _ _ := by ext; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by ext; simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional matrix formula for `congSymm V C`. -/
lemma congSymm_def {ι κ : Type*} [Fintype κ] (V : Matrix ι κ ℝ)
    (C : Matrix.SymmFrobenius κ) : (congSymm V C).toMatrix = V * C.toMatrix * Vᵀ := rfl

@[simp, grind =]
lemma toMatrix_congSymm {ι κ : Type*} [Fintype κ] (V : Matrix ι κ ℝ)
    (C : Matrix.SymmFrobenius κ) : (congSymm V C).toMatrix = V * C.toMatrix * Vᵀ := rfl

private lemma ker_VtV_eq_bot_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin) :
    LinearMap.ker (Vᵀ * V).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hu
  have hdot : dotProduct (V.mulVec u) (V.mulVec u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  exact hV (by simpa only [Matrix.mulVecLin_apply, map_zero] using dotProduct_self_eq_zero.mp hdot)

private lemma mulVecLin_transpose_surjective_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin) :
    Function.Surjective Vᵀ.mulVecLin := fun y ↦ by
  have hsurj : Function.Surjective (Vᵀ * V).mulVecLin :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp (ker_VtV_eq_bot_of_injective hV))
  obtain ⟨u, hu⟩ := hsurj y
  exact ⟨V.mulVec u, by simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hu⟩

/-- Positive semidefiniteness is preserved under `congSymm V`. -/
theorem congSymm_mem_psdCone {ι κ : Type*} [Fintype ι] [Fintype κ] (V : Matrix ι κ ℝ)
    {C : Matrix.SymmFrobenius κ} (hC : C ∈ ProperCone.psdCone κ) :
    congSymm V C ∈ ProperCone.psdCone ι := by
  have hC' : C.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hC
  rw [ProperCone.mem_psdCone_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (congSymm V C).isHermitian_toMatrix
    fun x ↦ ?_
  rw [star_trivial, toMatrix_congSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simpa only [star_trivial] using hC'.dotProduct_mulVec_nonneg (Vᵀ.mulVec x)

/-- Converse of `congSymm_mem_psdCone` when `V` has full column rank. -/
theorem mem_psdCone_of_congSymm_mem_psdCone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin) {C : Matrix.SymmFrobenius κ}
    (hVC : congSymm V C ∈ ProperCone.psdCone ι) :
    C ∈ ProperCone.psdCone κ := by
  have hVC' : (congSymm V C).toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hVC
  rw [ProperCone.mem_psdCone_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg C.isHermitian_toMatrix fun y ↦ ?_
  obtain ⟨x, hx⟩ := mulVecLin_transpose_surjective_of_injective hV y
  rw [Matrix.mulVecLin_apply] at hx
  rw [star_trivial, ← hx]
  have hquad : dotProduct (Vᵀ.mulVec x) (C.toMatrix.mulVec (Vᵀ.mulVec x)) =
      dotProduct x ((congSymm V C).toMatrix.mulVec x) := by
    symm
    rw [toMatrix_congSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  simpa only [star_trivial] using hVC'.dotProduct_mulVec_nonneg x

/-- If `V` has full column rank, then `congSymm V` is injective. -/
theorem congSymm_injective_of_injective {ι κ : Type*} [Finite ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin) :
    Function.Injective (congSymm V) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro C hC
  rw [LinearMap.mem_ker] at hC
  exact ProperCone.isSalient_psdCone κ
    (mem_psdCone_of_congSymm_mem_psdCone hV (hC.symm ▸ (ProperCone.psdCone ι).zero_mem))
    (mem_psdCone_of_congSymm_mem_psdCone hV
      ((map_neg (congSymm V) C).trans (neg_eq_zero.mpr hC) ▸ (ProperCone.psdCone ι).zero_mem))

/-- Facial intersection identity for the positive semidefinite cone under a full-column-rank
matrix `V`: `(Set.range (congSymm V)) ∩ psdCone ι = congSymm V '' psdCone κ`. -/
theorem congSymm_inter_psdCone_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin) :
    Set.range (congSymm V) ∩ (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) =
      congSymm V '' (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) := by
  ext X
  exact ⟨fun ⟨⟨C, hC⟩, hX⟩ ↦ ⟨C, mem_psdCone_of_congSymm_mem_psdCone hV (hC ▸ hX), hC⟩,
    fun ⟨C, hC, hX⟩ ↦ ⟨⟨C, hX⟩, hX ▸ congSymm_mem_psdCone V hC⟩⟩

/-- The spectrahedral cone `L ∩ S₊^ι` associated to a linear subspace `L` of symmetric matrices. -/
noncomputable def spectrahedralCone {ι : Type*} [Fintype ι]
    (L : Submodule ℝ (Matrix.SymmFrobenius ι)) : PointedCone ℝ (Matrix.SymmFrobenius ι) :=
  (L : PointedCone ℝ (Matrix.SymmFrobenius ι)) ⊓ (ProperCone.psdCone ι).toPointedCone

/-- Definitional formula for `spectrahedralCone`. -/
lemma spectrahedralCone_def {ι : Type*} [Fintype ι] (L : Submodule ℝ (Matrix.SymmFrobenius ι)) :
    spectrahedralCone L =
      (L : PointedCone ℝ (Matrix.SymmFrobenius ι)) ⊓ (ProperCone.psdCone ι).toPointedCone := rfl

@[simp, grind =]
lemma mem_spectrahedralCone_iff {ι : Type*} [Fintype ι]
    {L : Submodule ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι} :
    X ∈ spectrahedralCone L ↔ X ∈ L ∧ X.toMatrix.PosSemidef := Iff.rfl

/-- A pointed cone `C` in `Matrix.SymmFrobenius ι` is a spectrahedral cone if `C = L ∩ S₊^ι` for
some linear subspace `L`. -/
def IsSpectrahedralCone {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) : Prop :=
  ∃ L : Submodule ℝ (Matrix.SymmFrobenius ι), C = spectrahedralCone L

/-- Definitional formula for `IsSpectrahedralCone`. -/
lemma isSpectrahedralCone_def {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
    IsSpectrahedralCone C = ∃ L : Submodule ℝ (Matrix.SymmFrobenius ι), C = spectrahedralCone L :=
  rfl

@[simp, grind =]
lemma isSpectrahedralCone_iff {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} :
    IsSpectrahedralCone C ↔ ∃ L : Submodule ℝ (Matrix.SymmFrobenius ι), C = spectrahedralCone L :=
  Iff.rfl

/-- `spectrahedralCone L` is a spectrahedral cone. -/
theorem isSpectrahedralCone_spectrahedralCone {ι : Type*} [Fintype ι]
    (L : Submodule ℝ (Matrix.SymmFrobenius ι)) :
    IsSpectrahedralCone (spectrahedralCone L) := ⟨L, rfl⟩

/-- The full positive semidefinite cone `(ProperCone.psdCone ι).toPointedCone` is spectrahedral. -/
theorem isSpectrahedralCone_psdCone (ι : Type*) [Fintype ι] :
    IsSpectrahedralCone (ProperCone.psdCone ι).toPointedCone := ⟨⊤, (top_inf_eq _).symm⟩

/-- Every spectrahedral cone is contained in `ProperCone.psdCone ι`. -/
theorem IsSpectrahedralCone.le_psdCone {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    C ≤ (ProperCone.psdCone ι).toPointedCone := by
  obtain ⟨L, rfl⟩ := hC; exact inf_le_right

/-- Every cone satisfying `IsSpectrahedralCone` is closed in `Matrix.SymmFrobenius ι`. -/
theorem IsSpectrahedralCone.isClosed {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    IsClosed (C : Set (Matrix.SymmFrobenius ι)) := by
  obtain ⟨L, rfl⟩ := hC
  exact (Submodule.isClosed_of_finiteDimensional L).inter (ProperCone.psdCone ι).isClosed

/-- Every subcone of `ProperCone.psdCone ι` is salient. -/
theorem salient_of_le_psdCone {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)}
    (hC : C ≤ (ProperCone.psdCone ι).toPointedCone) :
    (C : ConvexCone ℝ (Matrix.SymmFrobenius ι)).Salient :=
  fun _ hX hX0 hneg ↦ hX0 (ProperCone.isSalient_psdCone ι (hC hX) (hC hneg))

/-- Every cone satisfying `IsSpectrahedralCone` is salient. -/
theorem IsSpectrahedralCone.salient {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C) :
    (C : ConvexCone ℝ (Matrix.SymmFrobenius ι)).Salient :=
  salient_of_le_psdCone hC.le_psdCone

private lemma range_le_iff_ker_le_of_isSymm {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin ↔
      LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
  classical
  refine ⟨fun hrange x hx ↦ ?_, fun hker ↦ ?_⟩
  · have hM_s : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM
    have hN_s : Nᵀ = N := Matrix.isHermitian_iff_isSymm.mp hN
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    obtain ⟨u, hu⟩ := hrange ⟨N.mulVec x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hu
    refine dotProduct_self_eq_zero.mp ?_
    calc dotProduct (N.mulVec x) (N.mulVec x)
        = dotProduct x (N.mulVec (N.mulVec x)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hN_s,
              dotProduct_comm]
      _ = dotProduct (M.mulVec x) u := by
            rw [← hu, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_s]
      _ = 0 := by rw [hx, zero_dotProduct]
  · have hkerE :
        LinearMap.ker (Matrix.toEuclideanLin M) ≤ LinearMap.ker (Matrix.toEuclideanLin N) := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hv' : v.ofLp ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hv
      have hNv := hker hv'
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hNv
      exact WithLp.ofLp_injective 2
        (by simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using hNv)
    have hrangeE :
        LinearMap.range (Matrix.toEuclideanLin N) ≤ LinearMap.range (Matrix.toEuclideanLin M) := by
      rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).adjoint_eq, ← LinearMap.orthogonal_ker,
        ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN).adjoint_eq, ← LinearMap.orthogonal_ker]
      exact Submodule.orthogonal_le hkerE
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hrangeE ⟨WithLp.toLp 2 x, rfl⟩
    exact ⟨z.ofLp, by
      simpa only [Matrix.mulVecLin_apply, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hz⟩

private def rangeLeSubmodule {ι : Type*} [Fintype ι] (X : Matrix.SymmFrobenius ι) :
    Submodule ℝ (Matrix.SymmFrobenius ι) where
  carrier := {Y | LinearMap.ker X.toMatrix.mulVecLin ≤ LinearMap.ker Y.toMatrix.mulVecLin}
  add_mem' {Y₁ Y₂} h₁ h₂ v hv := by
    have hv₁ := h₁ hv; have hv₂ := h₂ hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv₁ hv₂ ⊢
    rw [map_add, Matrix.add_mulVec, hv₁, hv₂, add_zero]
  zero_mem' v _ := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, map_zero, Matrix.zero_mulVec]
  smul_mem' c {Y} hY v hv := by
    have hvY := hY hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvY ⊢
    rw [map_smul, Matrix.smul_mulVec, hvY, smul_zero]

private lemma mem_rangeLeSubmodule_iff {ι : Type*} [Fintype ι]
    {X Y : Matrix.SymmFrobenius ι} :
    Y ∈ rangeLeSubmodule X ↔
      LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.range X.toMatrix.mulVecLin :=
  (range_le_iff_ker_le_of_isSymm X.isHermitian_toMatrix Y.isHermitian_toMatrix).symm

/-- Range characterization of minimal faces of a spectrahedral cone: for `X ∈ C`, a matrix `Y`
belongs to `C.minFace X` if and only if `Y ∈ C` and `range Y ≤ range X`. -/
theorem mem_minFace_spectrahedral_iff_range_le {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    {X Y : Matrix.SymmFrobenius ι} (hX : X ∈ C) :
    Y ∈ C.minFace X ↔
      Y ∈ C ∧ LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.range X.toMatrix.mulVecLin := by
  obtain ⟨L, rfl⟩ := hC
  let Fcone : PointedCone ℝ (Matrix.SymmFrobenius ι) := spectrahedralCone (L ⊓ rangeLeSubmodule X)
  have hF_face : Fcone.IsFaceOf (spectrahedralCone L) := by
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (inf_le_inf_right _ ((PointedCone.ofSubmodule_le_ofSubmodule).mpr inf_le_left)) ?_
    intro Y₁ Y₂ hY₁ hY₂ hsum
    refine ⟨⟨hY₁.1, fun v hv ↦ ?_⟩, hY₁.2⟩
    have hsum_ker : v ∈ LinearMap.ker (Y₁ + Y₂).toMatrix.mulVecLin := hsum.1.2 hv
    rw [map_add, hY₁.2.ker_add_eq_inf hY₂.2] at hsum_ker
    exact hsum_ker.1
  let F : (spectrahedralCone L).Face := ⟨Fcone, hF_face⟩
  have hX_range : X ∈ rangeLeSubmodule X := fun _ hv ↦ hv
  have hmin_le : (spectrahedralCone L).minFace X ≤ F :=
    (PointedCone.minFace_le_iff hX).mpr ⟨⟨hX.1, hX_range⟩, hX.2⟩
  refine ⟨fun hY ↦ ?_, fun ⟨hYC, hrange⟩ ↦ ?_⟩
  · have hYF : Y ∈ Fcone := hmin_le hY
    exact ⟨⟨hYF.1.1, hYF.2⟩, mem_rangeLeSubmodule_iff.mp hYF.1.2⟩
  · obtain ⟨ε, hε, hpsd⟩ :=
      (hX.2.range_le_iff_exists_pos_sub_posSemidef hYC.2).mp hrange
    have hsub : X - ε • Y ∈ spectrahedralCone L := by
      rw [mem_spectrahedralCone_iff, map_sub, map_smul]
      exact ⟨L.sub_mem hX.1 (L.smul_mem ε hYC.1), hpsd⟩
    exact PointedCone.mem_minFace_of_sub_smul_mem hX hYC hε hsub

/-- Minimal-face formula in the positive semidefinite cone: if `V` has full column rank and
`Λ` is positive definite, then `minFace(V Λ Vᵀ, S₊^ι) = V S₊^κ Vᵀ`. -/
theorem minFace_psdCone_congSymm_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : Function.Injective V.mulVecLin)
    {Λ : Matrix.SymmFrobenius κ} (hΛ : Λ.toMatrix.PosDef) :
    ((((ProperCone.psdCone ι).toPointedCone).minFace (congSymm V Λ) :
        PointedCone ℝ (Matrix.SymmFrobenius ι)) : Set (Matrix.SymmFrobenius ι)) =
      congSymm V '' (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) := by
  have hX_psd : congSymm V Λ ∈ (ProperCone.psdCone ι).toPointedCone :=
    congSymm_mem_psdCone V hΛ.posSemidef
  have hrange_eq : LinearMap.range (congSymm V Λ).toMatrix.mulVecLin =
      LinearMap.range V.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, toMatrix_congSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact ⟨(Λ.toMatrix * Vᵀ).mulVec x, rfl⟩
    · have hker_Λ : LinearMap.ker Λ.toMatrix.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
        by_contra hy0
        have hpos : 0 < dotProduct y (Λ.toMatrix.mulVec y) := by
          simpa only [star_trivial] using hΛ.dotProduct_mulVec_pos hy0
        rw [hy, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      have hsurj_Λ : Function.Surjective Λ.toMatrix.mulVecLin :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_Λ)
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hsurj_Λ y
      obtain ⟨x, hx⟩ := mulVecLin_transpose_surjective_of_injective hV z
      refine ⟨x, ?_⟩
      rw [Matrix.mulVecLin_apply] at hx hz ⊢
      rw [Matrix.mulVecLin_apply, toMatrix_congSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hx, hz]
  rw [← congSymm_inter_psdCone_eq hV]
  ext Y
  change Y ∈ ((ProperCone.psdCone ι).toPointedCone).minFace (congSymm V Λ) ↔ _
  rw [mem_minFace_spectrahedral_iff_range_le (isSpectrahedralCone_psdCone ι) hX_psd, hrange_eq]
  constructor
  · rintro ⟨hY_psd, hrangeY⟩
    refine ⟨?_, hY_psd⟩
    classical
    have hex : ∀ j : ι, ∃ u : κ → ℝ, V.mulVec u = fun i ↦ Y.toMatrix i j := fun j ↦ by
      obtain ⟨u, hu⟩ := hrangeY ⟨Pi.single j 1, rfl⟩
      exact ⟨u, funext fun i ↦ by
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using
          congrFun hu i⟩
    choose u hu using hex
    let M : Matrix κ ι ℝ := Matrix.of fun k j ↦ u j k
    have hYM : Y.toMatrix = V * M := Matrix.ext fun i j ↦ by
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, M] using
        (congrFun (hu j) i).symm
    have hsurj_VtV : Function.Surjective (Vᵀ * V).mulVecLin :=
      LinearMap.injective_iff_surjective.mp
        (LinearMap.ker_eq_bot.mp (ker_VtV_eq_bot_of_injective hV))
    choose w hw using fun k : κ ↦ hsurj_VtV (Pi.single k 1)
    have hexL : ∃ Lmat : Matrix κ ι ℝ, Lmat * V = 1 := by
      refine ⟨(Matrix.of fun k j ↦ w k j) * Vᵀ, Matrix.ext fun k l ↦ ?_⟩
      have hkl := congrFun (hw k) l
      have hsymm_VtV : (Vᵀ * V)ᵀ = Vᵀ * V := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc ((Matrix.of fun k j ↦ w k j) * Vᵀ * V) k l
          = ((Matrix.of fun k j ↦ w k j) * (Vᵀ * V)ᵀ) k l := by rw [hsymm_VtV, Matrix.mul_assoc]
        _ = ((Vᵀ * V).mulVec (w k)) l := by
              simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
        _ = (1 : Matrix κ κ ℝ) k l := by
              rw [Matrix.mulVecLin_apply] at hkl
              rw [hkl, Matrix.one_apply]
              by_cases h : k = l
              · subst h; simp
              · simp [h, Ne.symm h]
    obtain ⟨Lmat, hLV⟩ := hexL
    let Cmat : Matrix κ κ ℝ := Lmat * Y.toMatrix * Lmatᵀ
    have hCsymm : Cmat.IsSymm := by
      change (Lmat * Y.toMatrix * Lmatᵀ)ᵀ = Lmat * Y.toMatrix * Lmatᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Y.transpose_toMatrix, Matrix.mul_assoc]
    refine ⟨Matrix.SymmFrobenius.ofIsSymm Cmat hCsymm, ?_⟩
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_congSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    have hY_symm : Y.toMatrix = Mᵀ * Vᵀ :=
      Y.transpose_toMatrix.symm.trans
        ((congrArg Matrix.transpose hYM).trans (Matrix.transpose_mul V M))
    have hM_eq : M = Lmat * Y.toMatrix := by
      rw [hYM, ← Matrix.mul_assoc, hLV, Matrix.one_mul]
    have hC_eq : Cmat = M * Lmatᵀ := by simp only [Cmat, hM_eq]
    have hMLtV : M * Lmatᵀ * Vᵀ = M := by
      calc M * Lmatᵀ * Vᵀ
          = Lmat * Y.toMatrix * Lmatᵀ * Vᵀ := by rw [← hM_eq]
        _ = Lmat * (Mᵀ * Vᵀ) * Lmatᵀ * Vᵀ := by rw [← hY_symm]
        _ = Lmat * Mᵀ * (Lmat * V)ᵀ * Vᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M := by
              rw [hLV, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc, ← hY_symm, hM_eq]
    calc V * Cmat * Vᵀ
        = V * (M * Lmatᵀ * Vᵀ) := by rw [hC_eq, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Y.toMatrix := by rw [hMLtV, hYM]
  · rintro ⟨⟨C, rfl⟩, hY_psd⟩
    refine ⟨hY_psd, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, toMatrix_congSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact ⟨(C.toMatrix * Vᵀ).mulVec x, rfl⟩

private lemma ker_sum_posSemidef {ι α : Type*} [Fintype ι] (S : Finset α)
    (f : α → Matrix.SymmFrobenius ι) (hf : ∀ s ∈ S, (f s).toMatrix.PosSemidef) :
    LinearMap.ker (∑ s ∈ S, f s).toMatrix.mulVecLin =
      ⨅ s ∈ S, LinearMap.ker (f s).toMatrix.mulVecLin := by
  classical
  induction S using Finset.induction_on with
  | empty => ext; simp
  | @insert a S ha ih =>
    have hsum_psd : (∑ s ∈ S, f s).toMatrix.PosSemidef := by
      rw [map_sum]; exact Matrix.posSemidef_sum S fun s hs ↦ hf s (Finset.mem_insert_of_mem hs)
    rw [Finset.sum_insert ha, map_add, (hf a (Finset.mem_insert_self a S)).ker_add_eq_inf hsum_psd,
      Finset.iInf_insert, ih (fun s hs ↦ hf s (Finset.mem_insert_of_mem hs))]

private lemma exists_finset_subset_span_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : Set E) :
    ∃ S : Finset E, (S : Set E) ⊆ T ∧ Submodule.span ℝ (S : Set E) = Submodule.span ℝ T := by
  classical
  let W : Submodule ℝ E := Submodule.span ℝ T
  let b := Module.finBasis ℝ W
  let G : Finset E := Finset.univ.image fun i ↦ (b i : E)
  have hG : Submodule.span ℝ (G : Set E) = Submodule.span ℝ T := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (b i).2
    · intro x hx
      have hval : (∑ i, b.repr ⟨x, hx⟩ i • (b i : E)) = x := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using
          congrArg W.subtype (b.sum_repr ⟨x, hx⟩)
      rw [← hval]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  choose Sg hSg_sub hSg_mem using fun g (hg : g ∈ G) ↦
    Submodule.mem_span_finite_of_mem_span (hG ▸ Submodule.subset_span hg)
  let S : Finset E := G.attach.biUnion fun g ↦ Sg g.1 g.2
  have hS_sub : (S : Set E) ⊆ T := fun x hx ↦ by
    obtain ⟨g, -, hxg⟩ := Finset.mem_biUnion.mp hx
    exact hSg_sub g.1 g.2 hxg
  refine ⟨S, hS_sub, le_antisymm (Submodule.span_mono hS_sub) ?_⟩
  rw [← hG, Submodule.span_le]
  intro g hg
  exact Submodule.span_mono
    (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun x : {x // x ∈ G} ↦ Sg x.1 x.2)
      (Finset.mem_attach G ⟨g, hg⟩)))
    (hSg_mem g hg)

/-- Every face of a spectrahedral cone is generated as `C.minFace X` by a single element `X ∈ F`. -/
theorem exists_eq_minFace_of_isFaceOf_spectrahedral {ι : Type*} [Fintype ι]
    {C F : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    (hF : F.IsFaceOf C) :
    ∃ X ∈ F, F = (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) := by
  classical
  obtain ⟨S, hS_sub, hspan_S⟩ := exists_finset_subset_span_eq (F : Set (Matrix.SymmFrobenius ι))
  let X : Matrix.SymmFrobenius ι := ∑ s ∈ S, s
  have hXF : X ∈ F := F.sum_mem fun s hs ↦ hS_sub hs
  have hXC : X ∈ C := hF.le hXF
  refine ⟨X, hXF, le_antisymm ?_ ?_⟩
  · intro Y hYF
    have hYW : Y ∈ Submodule.span ℝ (S : Set (Matrix.SymmFrobenius ι)) :=
      hspan_S ▸ Submodule.subset_span hYF
    rw [show Y ∈ (C.minFace X : PointedCone ℝ _) ↔ Y ∈ C.minFace X from Iff.rfl,
      mem_minFace_spectrahedral_iff_range_le hC hXC]
    refine ⟨hF.le hYF, (range_le_iff_ker_le_of_isSymm X.isHermitian_toMatrix
      Y.isHermitian_toMatrix).mpr fun v hv ↦ ?_⟩
    have hvS : ∀ s ∈ S, v ∈ LinearMap.ker s.toMatrix.mulVecLin := fun s hs ↦ by
      have hker := ker_sum_posSemidef S id fun t ht ↦ hC.le_psdCone (hF.le (hS_sub ht))
      simp only [id_eq] at hker
      rw [show X = ∑ t ∈ S, t from rfl, hker] at hv
      simp only [Submodule.mem_iInf] at hv
      exact hv s hs
    refine Submodule.span_induction (p := fun Z _ ↦ v ∈ LinearMap.ker Z.toMatrix.mulVecLin)
      (fun s hs ↦ hvS s hs) ?_ ?_ ?_ hYW
    · rw [LinearMap.mem_ker, map_zero, Matrix.mulVecLin_apply, Matrix.zero_mulVec]
    · intro Z₁ Z₂ _ _ h₁ h₂
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h₁ h₂ ⊢
      rw [map_add, Matrix.add_mulVec, h₁, h₂, add_zero]
    · intro c Z _ hZ
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hZ ⊢
      rw [map_smul, Matrix.smul_mulVec, hZ, smul_zero]
  · let Fface : C.Face := ⟨F, hF⟩
    exact (PointedCone.minFace_le_iff hXC (F := Fface)).mpr hXF

/-- Every face of a spectrahedral cone is again a spectrahedral cone. -/
theorem isSpectrahedralCone_of_isFaceOf {ι : Type*} [Fintype ι]
    {C F : PointedCone ℝ (Matrix.SymmFrobenius ι)} (hC : IsSpectrahedralCone C)
    (hF : F.IsFaceOf C) :
    IsSpectrahedralCone F := by
  obtain ⟨X, hXF, hFeq⟩ := exists_eq_minFace_of_isFaceOf_spectrahedral hC hF
  have hXC : X ∈ C := hF.le hXF
  obtain ⟨L, rfl⟩ := hC
  rw [hFeq]
  refine ⟨L ⊓ rangeLeSubmodule X, ?_⟩
  ext Y
  rw [show Y ∈ ((spectrahedralCone L).minFace X : PointedCone ℝ _) ↔
      Y ∈ (spectrahedralCone L).minFace X from Iff.rfl,
    mem_minFace_spectrahedral_iff_range_le (isSpectrahedralCone_spectrahedralCone L) hXC,
    mem_spectrahedralCone_iff, mem_spectrahedralCone_iff, Submodule.mem_inf,
    mem_rangeLeSubmodule_iff]
  tauto

end CongruenceAndSpectrahedral

/-! ### Random linear functional exposes an extreme point -/

section ExtremePointExposure

private noncomputable def supportFun {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (u : E) : ℝ :=
  sSup ((fun x ↦ inner ℝ u x) '' K)

private lemma exists_mem_eq_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (u : E) :
    ∃ x ∈ K, inner ℝ u x = supportFun K u ∧ ∀ z ∈ K, inner ℝ u z ≤ inner ℝ u x := by
  have himg_comp : IsCompact ((fun x ↦ inner ℝ u x) '' K) :=
    hK_comp.image (continuous_const.inner continuous_id)
  obtain ⟨x, hxK, hxu⟩ := himg_comp.sSup_mem (hK_ne.image _)
  dsimp only at hxu
  exact ⟨x, hxK, hxu, fun z hz ↦ hxu.symm ▸ le_csSup himg_comp.bddAbove ⟨z, hz, rfl⟩⟩

private lemma le_supportFun_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) (u : E) {x : E} (hx : x ∈ K) :
    inner ℝ u x ≤ supportFun K u :=
  le_csSup (hK_comp.image (continuous_const.inner continuous_id)).bddAbove ⟨x, hx, rfl⟩

private lemma convexOn_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ConvexOn ℝ Set.univ (supportFun K) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  obtain ⟨x, hxK, hxu, _⟩ := exists_mem_eq_supportFun hK_ne hK_comp (a • u + b • v)
  rw [← hxu, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_supportFun_of_mem hK_comp u hxK) ha)
    (mul_le_mul_of_nonneg_left (le_supportFun_of_mem hK_comp v hxK) hb)

private lemma unique_argmin_mem_extremePoints_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {c : E}
    (hdiff : DifferentiableAt ℝ (supportFun K) (-c)) :
    ∃ x ∈ K ∩ K.extremePoints ℝ, {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} = {x} := by
  obtain ⟨x, hxK, hxu, hxmax⟩ := exists_mem_eq_supportFun hK_ne hK_comp (-c)
  have hx_min : x ∈ {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} := by
    refine ⟨hxK, fun z hz ↦ ?_⟩
    have h := hxmax z hz
    rwa [inner_neg_left, inner_neg_left, neg_le_neg_iff] at h
  have hderiv_eq : ∀ y ∈ {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z},
      ∀ v : E, inner ℝ v y = fderiv ℝ (supportFun K) (-c) v := by
    intro y hy v
    have hy_sup : supportFun K (-c) = inner ℝ (-c) y := by
      refine le_antisymm ?_ (le_supportFun_of_mem hK_comp (-c) hy.1)
      rw [← hxu, inner_neg_left, inner_neg_left, neg_le_neg_iff]
      exact hy.2 x hxK
    have hbound : ∀ w : E, inner ℝ w y ≤ fderiv ℝ (supportFun K) (-c) w := fun w ↦ by
      refine ge_of_tendsto (hdiff.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hstep := le_supportFun_of_mem hK_comp (-c + t • w) hy.1
      rw [inner_add_left, inner_smul_left, conj_trivial, ← hy_sup] at hstep
      rw [smul_eq_mul, le_inv_mul_iff₀ ht]
      linarith
    refine le_antisymm (hbound v) ?_
    have hneg := hbound (-v)
    rwa [inner_neg_left, map_neg, neg_le_neg_iff] at hneg
  have huniq : {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} = {x} := by
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ext_inner_right ℝ fun v ↦ ?_, fun hyx ↦ hyx ▸ hx_min⟩
    rw [real_inner_comm v y, real_inner_comm v x, hderiv_eq y hy v, hderiv_eq x hx_min v]
  refine ⟨x, ⟨hxK, mem_extremePoints_iff_left.mpr ⟨hxK, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩⟩, huniq⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hx₁_ge : inner ℝ c x ≤ inner ℝ c x₁ := hx_min.2 x₁ hx₁
  have hx₂_ge : inner ℝ c x ≤ inner ℝ c x₂ := hx_min.2 x₂ hx₂
  have hcomb_in : inner ℝ c x = a * inner ℝ c x₁ + b * inner ℝ c x₂ := by
    rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
  have hx₁_eq : inner ℝ c x₁ = inner ℝ c x := by
    by_contra hne
    have hlt : inner ℝ c x < inner ℝ c x₁ := lt_of_le_of_ne hx₁_ge (Ne.symm hne)
    have hsum_gt : inner ℝ c x < a * inner ℝ c x₁ + b * inner ℝ c x₂ := by
      calc inner ℝ c x = a * inner ℝ c x + b * inner ℝ c x := by rw [← add_mul, hab, one_mul]
        _ < a * inner ℝ c x₁ + b * inner ℝ c x₂ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
              (mul_le_mul_of_nonneg_left hx₂_ge hb.le)
    linarith
  have hx₁_min : x₁ ∈ {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} :=
    ⟨hx₁, fun z hz ↦ hx₁_eq.trans_le (hx_min.2 z hz)⟩
  rwa [huniq, Set.mem_singleton_iff] at hx₁_min

/-- For any nonempty compact subset `K` of a finite-dimensional real inner product space `E` and any
additive Haar measure `μ` on `E`, for `μ`-almost every linear cost `c`, the minimizer set
`argmin_{y ∈ K} ⟪c, y⟫` is a singleton whose unique element is an extreme point of `K`. -/
theorem ae_unique_argmin_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ c ∂μ, ∃ x ∈ K ∩ K.extremePoints ℝ,
      {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} = {x} := by
  have hae_diff : ∀ᵐ u ∂μ, DifferentiableAt ℝ (supportFun K) u := by
    filter_upwards [(convexOn_supportFun hK_ne hK_comp).ae_differentiableAt_of_mem (μ := μ)]
      with u hu using hu (Set.mem_univ u)
  filter_upwards [(Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae hae_diff] with c hc
  exact unique_argmin_mem_extremePoints_of_differentiableAt hK_ne hK_comp hc

/-- Explicit Lebesgue/Haar-null set formulation of random linear exposure of extreme points on a
nonempty compact convex set `K`: there exists a `μ`-null set `N` outside which
`argmin_{y ∈ K} ⟪c, y⟫` is a singleton `{x}` with `x ∈ K ∩ K.extremePoints ℝ` and `K \ {x}`
convex. -/
theorem exists_null_unique_argmin_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (μ : Measure E := by volume_tac) [Measure.IsAddHaarMeasure μ] :
    ∃ N : Set E, μ N = 0 ∧ ∀ c ∈ Nᶜ, ∃ x ∈ K ∩ K.extremePoints ℝ,
      {y ∈ K | ∀ z ∈ K, inner ℝ c y ≤ inner ℝ c z} = {x} ∧ Convex ℝ (K \ {x}) := by
  have hae := ae_unique_argmin_mem_extremePoints hK_ne hK_comp (μ := μ)
  rw [MeasureTheory.ae_iff] at hae
  refine ⟨_, hae, fun c hc ↦ ?_⟩
  obtain ⟨x, ⟨hxK, hx_ext⟩, huniq⟩ := of_not_not hc
  exact ⟨x, ⟨hxK, hx_ext⟩, huniq, (hK_conv.mem_extremePoints_iff_convex_sdiff.mp hx_ext).2⟩

end ExtremePointExposure

/-! ### Extreme rays and trace-one slices -/

section ExtremeRaysAndSlice

/-- An element `X` generates an extreme ray of a pointed cone `C` if `X ∈ C`, `X ≠ 0`, and the
ray `PointedCone.hull ℝ {X}` is a face of `C`. -/
def IsExtremeRay {M : Type*} [AddCommGroup M] [Module ℝ M]
    (C : PointedCone ℝ M) (X : M) : Prop :=
  X ∈ C ∧ X ≠ 0 ∧ (PointedCone.hull ℝ ({X} : Set M)).IsFaceOf C

/-- Definitional formula for `IsExtremeRay`. -/
lemma isExtremeRay_def {M : Type*} [AddCommGroup M] [Module ℝ M]
    (C : PointedCone ℝ M) (X : M) :
    IsExtremeRay C X = (X ∈ C ∧ X ≠ 0 ∧ (PointedCone.hull ℝ ({X} : Set M)).IsFaceOf C) := rfl

@[simp, grind =]
lemma isExtremeRay_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C : PointedCone ℝ M} {X : M} :
    IsExtremeRay C X ↔ X ∈ C ∧ X ≠ 0 ∧ (PointedCone.hull ℝ ({X} : Set M)).IsFaceOf C := Iff.rfl

/-- Membership in the single-ray cone `PointedCone.hull ℝ {X}` is equivalent to being a nonnegative
scalar multiple of `X`. -/
theorem mem_hull_singleton_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {X Y : M} :
    Y ∈ PointedCone.hull ℝ ({X} : Set M) ↔ ∃ c : ℝ, 0 ≤ c ∧ c • X = Y := by
  have himg : ({X} : Set M) = (fun _ : Unit ↦ X) '' Set.univ := by simp
  rw [himg, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨f, -, hf0, rfl⟩
    refine ⟨f (), hf0 (), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul ℝ X),
      Finset.univ_unique, Finset.sum_singleton]
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨Finsupp.single () c, ?_, fun u ↦ ?_, Finsupp.linearCombination_single _ _ _⟩
    · rw [Finsupp.supported_univ]; exact Submodule.mem_top
    · rw [Subsingleton.elim u (), Finsupp.single_eq_same]; exact hc0

/-- Equivalence of `IsExtremeRay C X` with the additive decomposition condition: whenever
`Y, Z ∈ C` satisfy `Y + Z = X`, both `Y` and `Z` lie in `PointedCone.hull ℝ {X}`. -/
theorem isExtremeRay_iff_forall_add_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C : PointedCone ℝ M} {X : M} :
    IsExtremeRay C X ↔
      X ∈ C ∧ X ≠ 0 ∧
        ∀ Y ∈ C, ∀ Z ∈ C, Y + Z = X →
          Y ∈ PointedCone.hull ℝ ({X} : Set M) ∧ Z ∈ PointedCone.hull ℝ ({X} : Set M) := by
  rw [isExtremeRay_iff]
  refine and_congr_right fun hXC ↦
    and_congr_right fun _ ↦ ⟨fun hface Y hY Z hZ hsum ↦ ?_, fun hadd ↦ ?_⟩
  · exact (hface.add_mem_iff_mem hY hZ).mp (hsum.symm ▸ PointedCone.subset_hull rfl)
  · refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hXC)) fun {Y Z} hY hZ hsum ↦ ?_
    obtain ⟨c, hc0, hcX⟩ := mem_hull_singleton_iff.mp hsum
    rcases eq_or_lt_of_le hc0 with rfl | hc_pos
    · rw [zero_smul] at hcX
      exact (hadd Y hY (Z + X) (C.add_mem hZ hXC) (by rw [← add_assoc, ← hcX, zero_add])).1
    · have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have h1 := (hadd (c⁻¹ • Y) (C.smul_mem hc_inv.le hY) (c⁻¹ • Z) (C.smul_mem hc_inv.le hZ)
        (by rw [← smul_add, ← hcX, inv_smul_smul₀ hc_pos.ne'])).1
      simpa only [smul_inv_smul₀ hc_pos.ne'] using PointedCone.smul_mem _ hc0 h1

/-- Transitivity of extreme rays across faces: if `F` is a face of `C`, then `IsExtremeRay F X`
implies `IsExtremeRay C X`. -/
theorem IsExtremeRay.of_isFaceOf {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C F : PointedCone ℝ M} {X : M} (hF : F.IsFaceOf C) (hX : IsExtremeRay F X) :
    IsExtremeRay C X :=
  ⟨hF.le hX.1, hX.2.1, hX.2.2.trans hF⟩

/-- Spectral expansion of `dotProduct x (A.mulVec x)` and `dotProduct x x` in an orthonormal
eigenvector basis of a real Hermitian matrix `A`. -/
theorem quadForm_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    dotProduct x (A.mulVec x) =
      ∑ i : ι, hA.eigenvalues i * (dotProduct (hA.eigenvectorBasis i).ofLp x) ^ 2 ∧
    dotProduct x x = ∑ i : ι, (dotProduct (hA.eigenvectorBasis i).ofLp x) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hinner : ∀ i : ι, inner ℝ (b i) (WithLp.toLp 2 x) = dotProduct (b i).ofLp x := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hx_repr : x = ∑ i : ι, (dotProduct (b i).ofLp x) • (b i).ofLp := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner] using
      congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x)).symm
  refine ⟨?_, ?_⟩
  · have hAv : A.mulVec x = ∑ i : ι, (hA.eigenvalues i * dotProduct (b i).ofLp x) • (b i).ofLp := by
      conv_lhs => rw [hx_repr]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm]
    rw [hAv, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring
  · have hnorm := b.sum_sq_inner_right (WithLp.toLp 2 x)
    simp only [hinner, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hnorm
    rw [dotProduct]
    simpa only [sq] using hnorm.symm

/-- Every nonzero positive semidefinite symmetric matrix has strictly positive trace. -/
theorem trace_pos_of_posSemidef_ne_zero {ι : Type*} [Fintype ι]
    {X : Matrix.SymmFrobenius ι} (hX : X.toMatrix.PosSemidef) (hne : X ≠ 0) :
    0 < X.toMatrix.trace :=
  lt_of_le_of_ne hX.trace_nonneg fun h0 ↦
    hne (Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp (hX.trace_eq_zero_iff.mp h0.symm))

/-- For any positive semidefinite symmetric matrix `Y`, `‖Y‖ ≤ Y.toMatrix.trace`. -/
theorem norm_le_trace_of_posSemidef {ι : Type*} [Fintype ι]
    {Y : Matrix.SymmFrobenius ι} (hY : Y.toMatrix.PosSemidef) :
    ‖Y‖ ≤ Y.toMatrix.trace := by
  classical
  have htr_nn : 0 ≤ Y.toMatrix.trace := hY.trace_nonneg
  have hsq : ‖Y‖ ^ 2 ≤ Y.toMatrix.trace ^ 2 := by
    rw [Y.norm_sq_eq_trace_sq]
    have hdiff_herm : (Y.toMatrix.trace • (1 : Matrix ι ι ℝ) - Y.toMatrix).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      change (Y.toMatrix.trace • (1 : Matrix ι ι ℝ) - Y.toMatrix)ᵀ = _
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Y.transpose_toMatrix]
    have hdiff_psd : (Y.toMatrix.trace • (1 : Matrix ι ι ℝ) - Y.toMatrix).PosSemidef := by
      have hY_eig := Y.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hY
      have htr_eq : Y.toMatrix.trace = ∑ i, Y.isHermitian_toMatrix.eigenvalues i := by
        simpa using Y.isHermitian_toMatrix.trace_eq_sum_eigenvalues
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun x ↦ ?_
      obtain ⟨hYx, hxx⟩ := quadForm_eq_sum_eigenvalues Y.isHermitian_toMatrix x
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hYx, hxx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [htr_eq]
      exact Finset.single_le_sum (fun j _ ↦ hY_eig j) (Finset.mem_univ i)
    have hprod := hY.trace_mul_nonneg hdiff_psd
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hprod
    simpa only [sq] using hprod
  nlinarith [norm_nonneg Y]

/-- The trace-one slice `{Y ∈ C | tr(Y) = 1}` of a pointed cone `C` of symmetric matrices. -/
def traceOneSlice {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) : Set (Matrix.SymmFrobenius ι) :=
  {Y ∈ C | Y.toMatrix.trace = 1}

/-- Definitional formula for `traceOneSlice`. -/
lemma traceOneSlice_def {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
    traceOneSlice C = {Y ∈ C | Y.toMatrix.trace = 1} := rfl

@[simp, grind =]
lemma mem_traceOneSlice_iff {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {Y : Matrix.SymmFrobenius ι} :
    Y ∈ traceOneSlice C ↔ Y ∈ C ∧ Y.toMatrix.trace = 1 := Iff.rfl

/-- Continuity of `Y ↦ Y.toMatrix.trace` on `Matrix.SymmFrobenius ι`. -/
theorem continuous_trace_symmFrobenius (ι : Type*) [Fintype ι] :
    Continuous (fun Y : Matrix.SymmFrobenius ι ↦ Y.toMatrix.trace) :=
  LinearMap.continuous_of_finiteDimensional
    ((Matrix.traceLinearMap ι ℝ ℝ).comp Matrix.SymmFrobenius.toMatrix)

/-- The trace-one slice of any pointed cone is convex. -/
theorem convex_traceOneSlice {ι : Type*} [Fintype ι]
    (C : PointedCone ℝ (Matrix.SymmFrobenius ι)) :
    Convex ℝ (traceOneSlice C) := by
  intro Y₁ hY₁ Y₂ hY₂ a b ha hb hab
  refine ⟨C.add_mem (C.smul_mem ha hY₁.1) (C.smul_mem hb hY₂.1), ?_⟩
  rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    hY₁.2, hY₂.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- If `C ≤ psdCone ι` is closed, then `traceOneSlice C` is compact. -/
theorem isCompact_traceOneSlice {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)}
    (hC_le : C ≤ (ProperCone.psdCone ι).toPointedCone)
    (hC_closed : IsClosed (C : Set (Matrix.SymmFrobenius ι))) :
    IsCompact (traceOneSlice C) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (hC_closed.inter (isClosed_eq (continuous_trace_symmFrobenius ι) continuous_const)) ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1, fun Y hY ↦ (norm_le_trace_of_posSemidef (hC_le hY.1)).trans_eq hY.2⟩

/-- If `C ≤ psdCone ι` contains a nonzero matrix `X`, then `traceOneSlice C` is nonempty. -/
theorem nonempty_traceOneSlice_of_ne_zero {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)}
    (hC_le : C ≤ (ProperCone.psdCone ι).toPointedCone)
    {X : Matrix.SymmFrobenius ι} (hXC : X ∈ C) (hX0 : X ≠ 0) :
    (traceOneSlice C).Nonempty := by
  have htr : 0 < X.toMatrix.trace := trace_pos_of_posSemidef_ne_zero (hC_le hXC) hX0
  refine ⟨(X.toMatrix.trace)⁻¹ • X, C.smul_mem (inv_nonneg.mpr htr.le) hXC, ?_⟩
  rw [map_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']

/-- Correspondence between extreme points of the trace-one slice `{Y ∈ C | tr(Y) = 1}` and
extreme rays of a positive semidefinite subcone `C ≤ psdCone ι`. -/
theorem mem_extremePoints_traceOneSlice_iff_isExtremeRay {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)}
    (hC_le : C ≤ (ProperCone.psdCone ι).toPointedCone)
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ traceOneSlice C) :
    X ∈ (traceOneSlice C).extremePoints ℝ ↔ IsExtremeRay C X := by
  have hX_ne : X ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have htr := hX.2; rwa [h0, map_zero, Matrix.trace_zero] at htr
  rw [mem_extremePoints_iff_left, isExtremeRay_iff_forall_add_eq]
  constructor
  · rintro ⟨-, hext⟩
    refine ⟨hX.1, hX_ne, fun Y hY Z hZ hsum ↦ ?_⟩
    by_cases hY0 : Y = 0
    · subst hY0; rw [zero_add] at hsum; subst hsum
      exact ⟨Submodule.zero_mem _, PointedCone.subset_hull rfl⟩
    · by_cases hZ0 : Z = 0
      · subst hZ0; rw [add_zero] at hsum; subst hsum
        exact ⟨PointedCone.subset_hull rfl, Submodule.zero_mem _⟩
      · have htrY : 0 < Y.toMatrix.trace := trace_pos_of_posSemidef_ne_zero (hC_le hY) hY0
        have htrZ : 0 < Z.toMatrix.trace := trace_pos_of_posSemidef_ne_zero (hC_le hZ) hZ0
        let Y' := (Y.toMatrix.trace)⁻¹ • Y
        let Z' := (Z.toMatrix.trace)⁻¹ • Z
        have hY' : Y' ∈ traceOneSlice C := ⟨C.smul_mem (inv_nonneg.mpr htrY.le) hY, by
          rw [map_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrY.ne']⟩
        have hZ' : Z' ∈ traceOneSlice C := ⟨C.smul_mem (inv_nonneg.mpr htrZ.le) hZ, by
          rw [map_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrZ.ne']⟩
        have hseg : X ∈ openSegment ℝ Y' Z' :=
          ⟨Y.toMatrix.trace, Z.toMatrix.trace, htrY, htrZ,
            by rw [← Matrix.trace_add, ← map_add, hsum, hX.2],
            by dsimp only [Y', Z']; rw [smul_inv_smul₀ htrY.ne', smul_inv_smul₀ htrZ.ne', hsum]⟩
        have hY'_eq : Y' = X := hext Y' hY' Z' hZ' hseg
        have hZ'_eq : Z' = X := hext Z' hZ' Y' hY' (by rwa [openSegment_symm])
        exact ⟨mem_hull_singleton_iff.mpr ⟨Y.toMatrix.trace, htrY.le,
            by rw [← hY'_eq]; exact smul_inv_smul₀ htrY.ne' Y⟩,
          mem_hull_singleton_iff.mpr ⟨Z.toMatrix.trace, htrZ.le,
            by rw [← hZ'_eq]; exact smul_inv_smul₀ htrZ.ne' Z⟩⟩
  · rintro ⟨-, -, hray⟩
    refine ⟨hX, fun Y hY Z hZ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
    obtain ⟨c, _, hcX⟩ := mem_hull_singleton_iff.mp
      (hray (a • Y) (C.smul_mem ha.le hY.1) (b • Z) (C.smul_mem hb.le hZ.1) hcomb).1
    have hY_eq : Y = (a⁻¹ * c) • X := by rw [← smul_smul, hcX, inv_smul_smul₀ ha.ne']
    have htr_eq : Y.toMatrix.trace = a⁻¹ * c := by
      rw [hY_eq, map_smul, Matrix.trace_smul, hX.2, smul_eq_mul, mul_one]
    rw [hY_eq, ← htr_eq, hY.2, one_smul]

end ExtremeRaysAndSlice


end Papers.arxiv_2605_06854

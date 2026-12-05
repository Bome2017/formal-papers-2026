module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkai Li, "First-Order Geometry,
   Spectral Compression, and Structural Compatibility under Bounded Computation",
   arXiv:2603.08494, https://arxiv.org/abs/2603.08494. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Range
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Geometric Setting of Bounded Computation

Formalization of the minimal Riemannian geometric setting and computational-operator framework
from Sections 2 and 3 of Changkai Li, *First-Order Geometry, Spectral Compression, and
Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`).

## Main declarations

* `Papers.arxiv_2603_08494.feasibleSet`: the feasible strategy set `{θ | C θ ≤ κ}` under
  complexity cost `C` and computational budget `κ`, with `Papers.arxiv_2603_08494.feasibleSet_def`
  and `Papers.arxiv_2603_08494.mem_feasibleSet_iff`.
* `Papers.arxiv_2603_08494.feasibleTangentCone`: the local feasible tangent cone at `θ` defined by
  `⟪mgradient I C θ, v⟫ ≤ 0`, with `Papers.arxiv_2603_08494.feasibleTangentCone_def` and
  `Papers.arxiv_2603_08494.mem_feasibleTangentCone_iff`.
* `Papers.arxiv_2603_08494.curve_mem_feasibleTangentCone`: first-order feasibility of the
  right-hand velocity of any differentiable curve starting on the boundary `C θ = κ` and remaining
  in the feasible set.
* `Papers.arxiv_2603_08494.isClosed_reachableSubspace`: closedness of any reachable linear
  subspace in a finite-dimensional tangent space (assumption `(A2)` from `(A1)`).
* `Papers.arxiv_2603_08494.IsMeasurableSubspaceField`: measurability of a subspace assignment
  `θ ↦ V θ` via its local-trivialization orthogonal projection maps (assumption `(A3)`), with
  `Papers.arxiv_2603_08494.isMeasurableSubspaceField_def`,
  `Papers.arxiv_2603_08494.isMeasurableSubspaceField_iff`, and
  `Papers.arxiv_2603_08494.IsMeasurableSubspaceField.measurable_trivialization`.
* `Papers.arxiv_2603_08494.IsCompGeometryOp`: computational geometry operator axioms `(B1)`–`(B4)`
  (symmetry, positive semidefiniteness, range `V`, and kernel `Vᗮ`), together with
  `Papers.arxiv_2603_08494.IsCompGeometryOp.isPositive`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.of_isPositive_range_eq`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.starProjection` (isotropic case), and the full API
  for `H_C.moorePenroseInverse`:
  `Papers.arxiv_2603_08494.IsCompGeometryOp.isSymmetric_moorePenroseInverse`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.isPositive_moorePenroseInverse`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.inner_moorePenroseInverse_nonneg`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.comp_moorePenroseInverse_eq_starProjection`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.moorePenroseInverse_comp_eq_starProjection`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.range_moorePenroseInverse`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.ker_moorePenroseInverse`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.apply_moorePenroseInverse_of_mem`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.moorePenroseInverse_apply_of_mem`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.moorePenroseInverse_apply_mem`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.moorePenroseInverse_apply_of_mem_orthogonal`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.apply_eq_zero_iff_moorePenroseInverse_apply_eq_zero`,
  and `Papers.arxiv_2603_08494.IsCompGeometryOp.isCompGeometryOp_moorePenroseInverse`.
* `Papers.arxiv_2603_08494.tangentSpace_isCompl_reachableSubspace` and
  `Papers.arxiv_2603_08494.tangentSpace_eq_starProjection_add_orthogonal`: orthogonal
  decomposition of the tangent space into a reachable subspace and its orthogonal complement.

## Source correspondence

Corresponds to `main.tex` (lines 126–249):
* Section 2.2 ("Complexity Constraint and Computational Budget", lines 146–166): `feasibleSet`.
* Section 2.3 ("Local Feasibility Structure", lines 167–181): `feasibleTangentCone` and
  `curve_mem_feasibleTangentCone`.
* Section 3.1 ("Reachable Direction Structure", lines 193–207, assumptions `(A1)`–`(A3)`):
  `isClosed_reachableSubspace` and `IsMeasurableSubspaceField`.
* Section 3.2 ("Computational Geometry Operator", lines 208–228, assumptions `(B1)`–`(B4)`):
  `IsCompGeometryOp` and `IsCompGeometryOp.starProjection`.
* Section 3.3 ("Pseudoinverse Structure", lines 229–239): Moore–Penrose API on
  `IsCompGeometryOp`.
* Section 3.4 ("Decomposition of Tangent Space", lines 240–249):
  `tangentSpace_isCompl_reachableSubspace` and `tangentSpace_eq_starProjection_add_orthogonal`.
-/

@[expose] public section

namespace Papers.arxiv_2603_08494

open Bundle
open scoped Manifold Topology

section FeasibleSet

/-- The feasible strategy set `{θ | C θ ≤ κ}` determined by complexity cost `C` and computational
budget `κ`. -/
def feasibleSet {Θ : Type*} (C : Θ → ℝ) (κ : ℝ) : Set Θ :=
  {θ | C θ ≤ κ}

/-- Unfolding lemma for `feasibleSet`. -/
theorem feasibleSet_def {Θ : Type*} (C : Θ → ℝ) (κ : ℝ) :
    feasibleSet C κ = {θ | C θ ≤ κ} :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {Θ : Type*} (C : Θ → ℝ) (κ : ℝ) (θ : Θ) :
    θ ∈ feasibleSet C κ ↔ C θ ≤ κ :=
  Iff.rfl

end FeasibleSet

section FeasibleTangentCone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] [IsManifold I 1 Θ]
  [RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

variable (I) in
/-- The local feasible tangent cone at `θ` for complexity cost `C`: the closed convex cone of
tangent vectors `v` satisfying `inner ℝ (TauCeti.Manifold.mgradient I C θ) v ≤ 0`. -/
noncomputable def feasibleTangentCone (C : Θ → ℝ) (θ : Θ) : ProperCone ℝ (TangentSpace I θ) :=
  (ProperCone.positive ℝ ℝ).comap (-(innerSL ℝ (TauCeti.Manifold.mgradient I C θ)))

/-- Unfolding lemma for `feasibleTangentCone`. -/
theorem feasibleTangentCone_def (C : Θ → ℝ) (θ : Θ) :
    feasibleTangentCone I C θ =
      (ProperCone.positive ℝ ℝ).comap (-(innerSL ℝ (TauCeti.Manifold.mgradient I C θ))) :=
  rfl

/-- Membership characterization for `feasibleTangentCone`. -/
@[simp, grind =]
theorem mem_feasibleTangentCone_iff (C : Θ → ℝ) (θ : Θ) (v : TangentSpace I θ) :
    v ∈ feasibleTangentCone I C θ ↔ inner ℝ (TauCeti.Manifold.mgradient I C θ) v ≤ 0 := by
  rw [feasibleTangentCone_def, ProperCone.mem_comap, ProperCone.mem_positive,
    neg_apply, coe_innerSL_apply, neg_nonneg]

/-- If a curve `γ : ℝ → Θ` starts at `θ` on the boundary `C θ = κ`, stays in `feasibleSet C κ`
for small `t ≥ 0`, and both `C` at `θ` and `γ` on `[0, ∞)` at `0` are differentiable, then the
right-hand velocity of `γ` at `0` lies in `feasibleTangentCone I C θ`. -/
theorem curve_mem_feasibleTangentCone {C : Θ → ℝ} {γ : ℝ → Θ} {θ : Θ} {κ : ℝ}
    (hγ0 : γ 0 = θ) (hCκ : C θ = κ) (hC : MDifferentiableAt I 𝓘(ℝ) C θ)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ (Set.Ici 0) 0)
    (hfeas : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ feasibleSet C κ) :
    mfderivWithin 𝓘(ℝ) I γ (Set.Ici 0) 0 (1 : ℝ) ∈ feasibleTangentCone I C θ := by
  subst hγ0
  have hv := TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ
  rw [TauCeti.Manifold.curveVelocityWithin_apply] at hv
  have hd : HasDerivWithinAt (C ∘ γ)
      (mvfderiv I C (γ 0) (mfderivWithin 𝓘(ℝ) I γ (Set.Ici 0) 0 (1 : ℝ)))
      (Set.Ici 0) 0 :=
    TauCeti.Manifold.hasDerivWithinAt_comp_curve hC hv
  have hmax : IsLocalMaxOn (C ∘ γ) (Set.Ici 0) 0 := by
    filter_upwards [hfeas] with t ht
    change C (γ t) ≤ C (γ 0)
    simpa [hCκ] using ht
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro t ht
    rw [zero_add, segment_eq_Icc (zero_le_one' ℝ)] at ht
    exact ht.1
  have hle : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mvfderiv I C (γ 0) (mfderivWithin 𝓘(ℝ) I γ (Set.Ici 0) 0 (1 : ℝ)))) 1 ≤ 0 :=
    hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at hle
  rw [mem_feasibleTangentCone_iff, TauCeti.Manifold.inner_mgradient]
  exact hle

end FeasibleTangentCone

section ReachableSubspace

/-- Every linear subspace `V` of a finite-dimensional tangent space is topologically closed
(assumption `(A2)` follows automatically from `(A1)` in finite dimension). -/
theorem isClosed_reachableSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] {θ : Θ}
    (V : Submodule ℝ (TangentSpace I θ)) :
    IsClosed (V : Set (TangentSpace I θ)) :=
  V.isClosed_of_finiteDimensional

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] [IsManifold I 1 Θ]
  [RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

variable (I) in
/-- Measurability of a subspace assignment `V : Π θ : Θ, Submodule ℝ (TangentSpace I θ)`
(assumption `(A3)`): in every local trivialization `e := trivializationAt E (TangentSpace I) p`,
the coordinate orthogonal-projection map
`θ ↦ (e.continuousLinearMapAt ℝ θ).comp ((V θ).starProjection.comp (e.symmL ℝ θ))` is measurable on
`e.baseSet` with respect to the Borel σ-algebra on `E →L[ℝ] E`. -/
def IsMeasurableSubspaceField [MeasurableSpace Θ]
    (V : Π θ : Θ, Submodule ℝ (TangentSpace I θ)) : Prop :=
  ∀ p : Θ,
    let e := trivializationAt E (TangentSpace I) p
    let _ := borel (E →L[ℝ] E)
    Measurable fun θ : e.baseSet ↦
      (e.continuousLinearMapAt ℝ θ.1).comp ((V θ.1).starProjection.comp (e.symmL ℝ θ.1))

/-- Unfolding lemma for `IsMeasurableSubspaceField`. -/
theorem isMeasurableSubspaceField_def [MeasurableSpace Θ]
    (V : Π θ : Θ, Submodule ℝ (TangentSpace I θ)) :
    IsMeasurableSubspaceField I V ↔
      ∀ p : Θ,
        let e := trivializationAt E (TangentSpace I) p
        let _ := borel (E →L[ℝ] E)
        Measurable fun θ : e.baseSet ↦
          (e.continuousLinearMapAt ℝ θ.1).comp ((V θ.1).starProjection.comp (e.symmL ℝ θ.1)) :=
  Iff.rfl

/-- Equivalence characterization for `IsMeasurableSubspaceField`. -/
@[simp, grind =]
theorem isMeasurableSubspaceField_iff [MeasurableSpace Θ]
    (V : Π θ : Θ, Submodule ℝ (TangentSpace I θ)) :
    IsMeasurableSubspaceField I V ↔
      ∀ p : Θ,
        let e := trivializationAt E (TangentSpace I) p
        let _ := borel (E →L[ℝ] E)
        Measurable fun θ : e.baseSet ↦
          (e.continuousLinearMapAt ℝ θ.1).comp ((V θ.1).starProjection.comp (e.symmL ℝ θ.1)) :=
  Iff.rfl

/-- Coordinate measurability on `e.baseSet` for a measurable subspace field `V`. -/
theorem IsMeasurableSubspaceField.measurable_trivialization [MeasurableSpace Θ]
    {V : Π θ : Θ, Submodule ℝ (TangentSpace I θ)} (hV : IsMeasurableSubspaceField I V)
    (p : Θ) :
    let e := trivializationAt E (TangentSpace I) p
    let _ := borel (E →L[ℝ] E)
    Measurable fun θ : e.baseSet ↦
      (e.continuousLinearMapAt ℝ θ.1).comp ((V θ.1).starProjection.comp (e.symmL ℝ θ.1)) :=
  hV p

end ReachableSubspace

section CompGeometryOp

/-- Axioms `(B1)`–`(B4)` for the computational geometry operator `H_C : W →ₗ[ℝ] W` relative to a
reachable subspace `V : Submodule ℝ W`: `H_C` is symmetric (`B1`), positive semidefinite (`B2`),
has range `V` (`B3`), and has kernel `Vᗮ` (`B4`). -/
structure IsCompGeometryOp {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (V : Submodule ℝ W) (H_C : W →ₗ[ℝ] W) : Prop where
  /-- `(B1)`: `H_C` is self-adjoint (symmetric). -/
  isSymmetric : H_C.IsSymmetric
  /-- `(B2)`: `H_C` is positive semidefinite. -/
  inner_nonneg : ∀ v : W, 0 ≤ inner ℝ v (H_C v)
  /-- `(B3)`: the image of `H_C` equals the reachable subspace `V`. -/
  range_eq : LinearMap.range H_C = V
  /-- `(B4)`: the kernel of `H_C` equals the orthogonal complement `Vᗮ`. -/
  ker_eq : LinearMap.ker H_C = Vᗮ

namespace IsCompGeometryOp

section General

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A computational geometry operator is positive in the sense of `LinearMap.IsPositive`. -/
theorem isPositive {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}
    (hOp : IsCompGeometryOp V H_C) : H_C.IsPositive :=
  (LinearMap.isPositive_iff H_C).mpr ⟨hOp.isSymmetric, fun v ↦ by
    rw [real_inner_comm]
    exact hOp.inner_nonneg v⟩

/-- Conditions `(B1)`–`(B3)` automatically imply `(B4)` via
`LinearMap.IsSymmetric.orthogonal_range`. -/
theorem of_isPositive_range_eq {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}
    (hPos : H_C.IsPositive) (hRange : LinearMap.range H_C = V) :
    IsCompGeometryOp V H_C where
  isSymmetric := hPos.isSymmetric
  inner_nonneg := hPos.inner_nonneg_right
  range_eq := hRange
  ker_eq := hPos.isSymmetric.orthogonal_range.symm.trans (congrArg Submodule.orthogonal hRange)

/-- Isotropic case: when `V` admits an orthogonal projection, `V.starProjection.toLinearMap`
is a computational geometry operator for `V`. -/
theorem starProjection (V : Submodule ℝ W) [V.HasOrthogonalProjection] :
    IsCompGeometryOp V V.starProjection.toLinearMap :=
  of_isPositive_range_eq (V.isSymmetricProjection_starProjection).isPositive
    V.range_starProjection

end General

section FiniteDim

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}

/-- The Moore–Penrose pseudoinverse `H_C.moorePenroseInverse` is symmetric. -/
theorem isSymmetric_moorePenroseInverse (hOp : IsCompGeometryOp V H_C) :
    H_C.moorePenroseInverse.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  change H_C.moorePenroseInverse.adjoint = H_C.moorePenroseInverse
  rw [← LinearMap.moorePenroseInverse_adjoint, hOp.isSymmetric.adjoint_eq]

/-- The Moore–Penrose pseudoinverse `H_C.moorePenroseInverse` is positive semidefinite. -/
theorem isPositive_moorePenroseInverse (hOp : IsCompGeometryOp V H_C) :
    H_C.moorePenroseInverse.IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨hOp.isSymmetric_moorePenroseInverse, fun v ↦ ?_⟩
  calc 0 ≤ inner ℝ (H_C.moorePenroseInverse v) (H_C (H_C.moorePenroseInverse v)) :=
        hOp.inner_nonneg _
    _ = inner ℝ (H_C (H_C.moorePenroseInverse v)) (H_C.moorePenroseInverse v) :=
        real_inner_comm _ _
    _ = inner ℝ (H_C.moorePenroseInverse (H_C (H_C.moorePenroseInverse v))) v :=
        (hOp.isSymmetric_moorePenroseInverse _ _).symm
    _ = inner ℝ (H_C.moorePenroseInverse v) v := by
        rw [H_C.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply' v]

/-- Pointwise nonnegativity of the quadratic form of `H_C.moorePenroseInverse`. -/
theorem inner_moorePenroseInverse_nonneg (hOp : IsCompGeometryOp V H_C) (v : W) :
    0 ≤ inner ℝ v (H_C.moorePenroseInverse v) :=
  hOp.isPositive_moorePenroseInverse.inner_nonneg_right v

/-- `H_C ∘ₗ H_C.moorePenroseInverse` equals the orthogonal projection onto `V`. -/
theorem comp_moorePenroseInverse_eq_starProjection (hOp : IsCompGeometryOp V H_C) :
    H_C ∘ₗ H_C.moorePenroseInverse = V.starProjection.toLinearMap := by
  ext x
  rw [LinearMap.comp_apply, hOp.isSymmetric.moorePenroseInverse_eq_rangeEquiv_symm_comp]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, LinearMap.IsSymmetric.apply_rangeEquiv_symm,
    Submodule.coe_orthogonalProjectionOnto_apply]
  refine (V.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · exact hOp.range_eq ▸ (LinearMap.range H_C).starProjection_apply_mem x
  · exact hOp.range_eq ▸ (LinearMap.range H_C).sub_starProjection_mem_orthogonal x

/-- `H_C.moorePenroseInverse ∘ₗ H_C` equals the orthogonal projection onto `V`. -/
theorem moorePenroseInverse_comp_eq_starProjection (hOp : IsCompGeometryOp V H_C) :
    H_C.moorePenroseInverse ∘ₗ H_C = V.starProjection.toLinearMap := by
  rw [← hOp.comp_moorePenroseInverse_eq_starProjection]
  have hsymm1 : (H_C.moorePenroseInverse ∘ₗ H_C).adjoint = H_C.moorePenroseInverse ∘ₗ H_C :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
      H_C.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hsymm2 : (H_C.moorePenroseInverse ∘ₗ H_C).adjoint = H_C ∘ₗ H_C.moorePenroseInverse := by
    rw [LinearMap.adjoint_comp, hOp.isSymmetric.adjoint_eq,
      hOp.isSymmetric_moorePenroseInverse.adjoint_eq]
  exact hsymm1.symm.trans hsymm2

/-- The range of `H_C.moorePenroseInverse` equals `V`. -/
theorem range_moorePenroseInverse (hOp : IsCompGeometryOp V H_C) :
    LinearMap.range H_C.moorePenroseInverse = V := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have h := LinearMap.congr_fun hOp.moorePenroseInverse_comp_eq_starProjection
      (H_C.moorePenroseInverse y)
    rw [LinearMap.comp_apply,
      H_C.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply' y,
      ContinuousLinearMap.coe_coe] at h
    rw [h]
    exact V.starProjection_apply_mem _
  · intro v hv
    have h := LinearMap.congr_fun hOp.moorePenroseInverse_comp_eq_starProjection v
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      V.starProjection_eq_self_iff.mpr hv] at h
    exact ⟨H_C v, h⟩

/-- The kernel of `H_C.moorePenroseInverse` equals `Vᗮ`. -/
theorem ker_moorePenroseInverse (hOp : IsCompGeometryOp V H_C) :
    LinearMap.ker H_C.moorePenroseInverse = Vᗮ := by
  rw [← hOp.isSymmetric_moorePenroseInverse.orthogonal_range, hOp.range_moorePenroseInverse]

/-- On `V`, `H_C` is a left inverse of `H_C.moorePenroseInverse`. -/
theorem apply_moorePenroseInverse_of_mem (hOp : IsCompGeometryOp V H_C) {v : W} (hv : v ∈ V) :
    H_C (H_C.moorePenroseInverse v) = v := by
  have h := LinearMap.congr_fun hOp.comp_moorePenroseInverse_eq_starProjection v
  simpa [V.starProjection_eq_self_iff.mpr hv] using h

/-- On `V`, `H_C.moorePenroseInverse` is a left inverse of `H_C`. -/
theorem moorePenroseInverse_apply_of_mem (hOp : IsCompGeometryOp V H_C) {v : W} (hv : v ∈ V) :
    H_C.moorePenroseInverse (H_C v) = v := by
  have h := LinearMap.congr_fun hOp.moorePenroseInverse_comp_eq_starProjection v
  simpa [V.starProjection_eq_self_iff.mpr hv] using h

/-- Every value of `H_C.moorePenroseInverse` lies in `V`. -/
theorem moorePenroseInverse_apply_mem (hOp : IsCompGeometryOp V H_C) (v : W) :
    H_C.moorePenroseInverse v ∈ V := by
  rw [← hOp.range_moorePenroseInverse]
  exact LinearMap.mem_range_self _ v

/-- `H_C.moorePenroseInverse` vanishes on `Vᗮ`. -/
theorem moorePenroseInverse_apply_of_mem_orthogonal (hOp : IsCompGeometryOp V H_C)
    {v : W} (hv : v ∈ Vᗮ) : H_C.moorePenroseInverse v = 0 := by
  rw [← LinearMap.mem_ker, hOp.ker_moorePenroseInverse]
  exact hv

/-- `H_C g = 0` if and only if `H_C.moorePenroseInverse g = 0`. -/
theorem apply_eq_zero_iff_moorePenroseInverse_apply_eq_zero
    (hOp : IsCompGeometryOp V H_C) (g : W) :
    H_C g = 0 ↔ H_C.moorePenroseInverse g = 0 := by
  rw [← LinearMap.mem_ker, hOp.ker_eq, ← hOp.ker_moorePenroseInverse, LinearMap.mem_ker]

/-- `H_C.moorePenroseInverse` is itself a computational geometry operator for `V`. -/
theorem isCompGeometryOp_moorePenroseInverse (hOp : IsCompGeometryOp V H_C) :
    IsCompGeometryOp V H_C.moorePenroseInverse where
  isSymmetric := hOp.isSymmetric_moorePenroseInverse
  inner_nonneg := hOp.inner_moorePenroseInverse_nonneg
  range_eq := hOp.range_moorePenroseInverse
  ker_eq := hOp.ker_moorePenroseInverse

end FiniteDim

end IsCompGeometryOp

end CompGeometryOp

section TangentDecomposition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ]
  [RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

/-- Orthogonal complementarity of a reachable subspace `V` and `Vᗮ` in `TangentSpace I θ`. -/
theorem tangentSpace_isCompl_reachableSubspace {θ : Θ}
    (V : Submodule ℝ (TangentSpace I θ)) :
    IsCompl V Vᗮ :=
  V.isCompl_orthogonal

/-- Orthogonal decomposition of a tangent vector `v : TangentSpace I θ` along a reachable
subspace `V` and its orthogonal complement `Vᗮ`. -/
theorem tangentSpace_eq_starProjection_add_orthogonal {θ : Θ}
    (V : Submodule ℝ (TangentSpace I θ)) (v : TangentSpace I θ) :
    v = V.starProjection v + Vᗮ.starProjection v :=
  (V.starProjection_add_starProjection_orthogonal v).symm

end TangentDecomposition

end Papers.arxiv_2603_08494

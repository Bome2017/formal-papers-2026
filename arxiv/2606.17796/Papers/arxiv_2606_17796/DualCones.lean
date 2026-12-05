module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17796.FinDimSubspaces
public import Papers.arxiv_2606_17796.BoundedNormalDual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded Dual Cones $B\mathscr{F}(H')$ and $B^*\mathscr{F}(H')$ (Section 3.1)
`sn-article.tex:240–275` (`arXiv:2606.17796`): `finDimToDualConeMulEquiv`, `DualBoundedCone`,
`DualBoundedNormalDual`, `mkObj_dualConeOfOp_eq_starProj`, `phiTransform`,
`existsUnique_phiTransform`. Erratum (`253`): $T \mapsto \tau^T$ is $\mathbf{K}$-linear
(`dualBoundedConeOfOp_smul`), not conjugate-linear (`not_conjLinear_dualBoundedConeOfOp`). -/

public section

namespace Papers.arxiv_2606_17796

open CategoryTheory Semigroup
open FinDimSubspaceCat (hom hom_ext eqToHom_apply_coe incl_apply_coe)
open InnerProductSpace (toDual)
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_comp opNorm_le_bound)
open Submodule (orthogonalProjectionOnto_mem_subspace_eq_self coe_orthogonalProjectionOnto_apply)
open scoped InnerProduct

attribute [local instance] FinDimSubspaceCat.finiteDimensional
/-! ### 1. Conjugate-Linear Isometry of $\mathscr{F}(H) \cong \mathscr{F}(H')$ and
$T\mathscr{F}(H) \cong T\mathscr{F}(H')$ -/
section DualSubspacesAndIso
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
private lemma toDual_mem_dualSubspace_iff {M : FinDimSubspaceCat 𝕜 H} {m : H} :
    toDual 𝕜 H m ∈ (dualSubspace M).toSubmodule ↔ m ∈ M.toSubmodule := by simp
theorem dualSubspace_injective : Function.Injective (dualSubspace (𝕜 := 𝕜) (H := H)) :=
  fun M N h ↦ by rw [← preDualSubspace_dualSubspace M, ← preDualSubspace_dualSubspace N, h]
theorem dualSubspace_surjective : Function.Surjective (dualSubspace (𝕜 := 𝕜) (H := H)) :=
  fun K ↦ ⟨preDualSubspace K, dualSubspace_preDualSubspace K⟩
@[simp] theorem dualHomOfMap_smul {M N : FinDimSubspaceCat 𝕜 H} (c : 𝕜)
    (A : M.toSubmodule →ₗ[𝕜] N.toSubmodule) :
    hom (dualHomOfMap (M := M) (N := N) (c • A)) =
      starRingEnd 𝕜 c • hom (dualHomOfMap (M := M) (N := N) A) := by
  ext; simp [dualHomOfMap_apply_coe, map_smulₛₗ]
theorem dualHomOfMap_norm {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N) :
    ‖(hom (dualHomOfMap A)).toContinuousLinearMap‖ = ‖(hom A).toContinuousLinearMap‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun m ↦ ?_)
  · change ‖(hom (dualHomOfMap A) f : StrongDual 𝕜 H)‖ ≤ _
    rw [dualHomOfMap_apply_coe, (toDual 𝕜 H).norm_map]
    exact ((hom A).toContinuousLinearMap.le_opNorm _).trans_eq
      (congrArg (_ * ·) ((toDual 𝕜 H).symm.norm_map f.1))
  · change ‖(hom A m : H)‖ ≤ _ * ‖m‖; rw [← (toDual 𝕜 H).norm_map, ← dualHomOfMap_apply_toDual]
    exact ((hom (dualHomOfMap A)).toContinuousLinearMap.le_opNorm _).trans_eq
      (congrArg (_ * ·) ((toDual 𝕜 H).norm_map m.1))
theorem dualHomOfMap_injective {M N : FinDimSubspaceCat 𝕜 H} :
    Function.Injective (dualHomOfMap (M := M) (N := N)) := fun _ _ h ↦
  hom_ext fun m ↦ Subtype.ext <| (toDual 𝕜 H).injective <| by
    simpa only [dualHomOfMap_apply_toDual] using congrArg (fun φ : _ ⟶ _ ↦
      (hom φ ⟨toDual 𝕜 H m.1, toDual_mem_dualSubspace m.2⟩ : StrongDual 𝕜 H)) h
theorem dualHomOfMap_surjective {M N : FinDimSubspaceCat 𝕜 H} :
    Function.Surjective (dualHomOfMap (M := M) (N := N)) := fun B ↦
  ⟨eqToHom (preDualSubspace_dualSubspace M).symm ≫ preDualHomOfMap B ≫
    eqToHom (preDualSubspace_dualSubspace N),
    hom_ext fun _ ↦ Subtype.ext (by simp [eqToHom_apply_coe])⟩
/-- Induced cone semigroup isomorphism $T\mathscr{F}(H) \simeq^* T\mathscr{F}(H')$. -/
noncomputable def finDimToDualConeMulEquiv :
    Cone (FinDimSubspaceCat 𝕜 H) ≃* Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :=
  @NormalCatIso.coneMulEquiv _ _ _ _ FinDimSubspaceCat.instNormalCategory
    FinDimSubspaceCat.instNormalCategoryStrongDual finDimSubspaceDualNormalCatIso.symm
@[simp, grind =] theorem finDimToDualConeMulEquiv_apply (γ : Cone (FinDimSubspaceCat 𝕜 H)) :
    finDimToDualConeMulEquiv γ = finDimSubspaceDualNormalCatIso.symm.mapCone γ := by rfl
private lemma mapCone_app_apply_coe (γ : Cone (FinDimSubspaceCat 𝕜 H))
    (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (f : M'.toSubmodule) :
    (hom ((finDimSubspaceDualNormalCatIso.symm.mapCone γ).app M') f : StrongDual 𝕜 H) =
      toDual 𝕜 H (hom (γ.app (preDualSubspace M'))
        ⟨(toDual 𝕜 H).symm f.1, (mem_preDualSubspace_iff M' _).mpr (by simp)⟩).1 :=
  finDimSubspaceDualNormalCatIso_symm_mapCone_app_apply_coe γ M' f
/-- Every normal cone in $\mathscr{F}(H')$ is induced by a unique `FiniteRankLinearOp 𝕜 H`. -/
theorem existsUnique_finiteRankLinearOp_of_dualCone
    (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    ∃! T : FiniteRankLinearOp 𝕜 H,
      τ = finDimSubspaceDualNormalCatIso.symm.mapCone (coneOfFiniteRankOp T) := by
  refine ⟨finiteRankLinearOpOfCone (finDimToDualConeMulEquiv.symm τ), by dsimp only; rw
    [← finDimToDualConeMulEquiv_apply, coneOfFiniteRankOp_finiteRankLinearOpOfCone]; exact
    (finDimToDualConeMulEquiv.apply_symm_apply τ).symm, fun T hT ↦ ?_⟩
  have hγ := congrArg (finDimToDualConeMulEquiv (𝕜 := 𝕜) (H := H)).symm hT.symm
  rw [← finDimToDualConeMulEquiv_apply, MulEquiv.symm_apply_apply] at hγ
  rw [← hγ, finiteRankLinearOpOfCone_coneOfFiniteRankOp]
theorem isIdempotentElem_dualCone_iff_finiteRankLinearOp (T : FiniteRankLinearOp 𝕜 H) :
    IsIdempotentElem (finDimSubspaceDualNormalCatIso.symm.mapCone (coneOfFiniteRankOp T)) ↔
      IsIdempotentElem T := by
  rw [← finDimToDualConeMulEquiv_apply, ← isIdempotentElem_coneOfFiniteRankOp_iff T]
  exact ⟨fun h ↦ finDimToDualConeMulEquiv.injective (by rw [map_mul, h.eq]),
    fun h ↦ by change finDimToDualConeMulEquiv _ * _ = _; rw [← map_mul, h.eq]⟩
end DualSubspacesAndIso

/-! ### 2. Bounded Normal Cones $\tau^T$ and Normed Algebra $B\mathscr{F}(H')$ -/
section DualBoundedCones
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Boundedness predicate for normal cones in $\mathscr{F}(H')$. -/
def IsDualBoundedCone (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) : Prop :=
  ∃ α : ℝ, ∀ M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
    ‖(hom (τ.app M')).toContinuousLinearMap‖ ≤ α
theorem isDualBoundedCone_def (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    IsDualBoundedCone τ = ∃ α : ℝ, ∀ M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
      ‖(hom (τ.app M')).toContinuousLinearMap‖ ≤ α := by rfl
@[simp, grind =] theorem isDualBoundedCone_iff (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    IsDualBoundedCone τ ↔ ∃ α : ℝ, ∀ M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
      ‖(hom (τ.app M')).toContinuousLinearMap‖ ≤ α := by rfl
variable [CompleteSpace H]
private lemma adjoint_hasFiniteRange {T : H →L[𝕜] H} (hT : (T : H →ₗ[𝕜] H).HasFiniteRange) :
    (((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).HasFiniteRange := by
  let R := LinearMap.range (T : H →ₗ[𝕜] H)
  have _ := Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hT)
  have hadj : (T†) ∘L R.starProjection = (T†) := by
    simpa only [adjoint_comp, (isSelfAdjoint_starProjection R).adjoint_eq] using congrArg
      ContinuousLinearMap.adjoint (ContinuousLinearMap.ext fun x ↦
        R.starProjection_eq_self_iff.mpr ⟨x, rfl⟩ : R.starProjection ∘L T = T)
  rw [LinearMap.hasFiniteRange_iff_range, ← hadj, show (((T†) ∘L R.starProjection : H →L[𝕜] H) :
    H →ₗ[𝕜] H) = (T†).toLinearMap.comp (R.starProjection : H →ₗ[𝕜] H) from rfl,
    LinearMap.range_comp, Submodule.range_starProjection]
  exact (Module.Finite.iff_fg.mp inferInstance).map (T†).toLinearMap
/-- Adjoint $T^*$ inside `finiteRankSubalgebra 𝕜 H`. -/
noncomputable def adjointFinRankOp (T : finiteRankSubalgebra 𝕜 H) : finiteRankSubalgebra 𝕜 H :=
  ⟨(T : H →L[𝕜] H)†, mem_finiteRankSubalgebra_iff.mpr
    (adjoint_hasFiniteRange (mem_finiteRankSubalgebra_iff.mp T.2))⟩
@[simp, grind =] theorem coe_adjointFinRankOp (T : finiteRankSubalgebra 𝕜 H) :
    (adjointFinRankOp T : H →L[𝕜] H) = (T : H →L[𝕜] H)† := by rfl
@[simp] theorem adjointFinRankOp_adjointFinRankOp (T : finiteRankSubalgebra 𝕜 H) :
    adjointFinRankOp (adjointFinRankOp T) = T := Subtype.ext (ContinuousLinearMap.adjoint_adjoint _)
@[simp] theorem adjointFinRankOp_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    adjointFinRankOp (T₁ * T₂) = adjointFinRankOp T₂ * adjointFinRankOp T₁ :=
  Subtype.ext (adjoint_comp _ _)
@[simp] theorem adjointFinRankOp_starProjSubalgebra (M : FinDimSubspaceCat 𝕜 H) :
    adjointFinRankOp (starProjSubalgebra M) = starProjSubalgebra M :=
  Subtype.ext (isSelfAdjoint_starProjection M.toSubmodule).adjoint_eq
private noncomputable def dualConeOfOpApp (T : finiteRankSubalgebra 𝕜 H)
    (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    M' ⟶ dualSubspace (projSubspace (toFiniteRankLinearOp (adjointFinRankOp T))) where
  toFun f := ⟨toDual 𝕜 H (((T : H →L[𝕜] H)†) ((toDual 𝕜 H).symm f.1)),
    toDual_mem_dualSubspace ⟨(toDual 𝕜 H).symm f.1, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c f := Subtype.ext <| by
    change toDual 𝕜 H (((T : H →L[𝕜] H)†) ((toDual 𝕜 H).symm (c • f.1))) = _
    rw [map_smulₛₗ, map_smul]; exact (map_smulₛₗ _ (starRingEnd 𝕜 c) _).trans (by simp)
/-- Normal cone $\tau^T$ in $\mathscr{F}(H')$ induced by $T^*$ (`sn-article.tex:244–245`). -/
noncomputable def dualConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) where
  vertex := dualSubspace (projSubspace (toFiniteRankLinearOp (adjointFinRankOp T)))
  app := dualConeOfOpApp T; naturality' _ := rfl
  exists_isIso' := by
    let γ := coneOfFiniteRankOp (toFiniteRankLinearOp (adjointFinRankOp T))
    obtain ⟨M, _⟩ := γ.exists_isIso; refine ⟨dualSubspace M, ?_⟩
    have : IsIso (dualHomOfMap (γ.app M)) :=
      ⟨⟨dualHomOfMap (inv (γ.app M)),
        by rw [← dualHomOfMap_comp, IsIso.hom_inv_id, dualHomOfMap_id],
        by rw [← dualHomOfMap_comp, IsIso.inv_hom_id, dualHomOfMap_id]⟩⟩
    rw [show dualConeOfOpApp T (dualSubspace M) = dualHomOfMap (γ.app M) ≫
      eqToHom (congrArg dualSubspace (coneOfFiniteRankOp_vertex _)) from
        hom_ext fun _ ↦ Subtype.ext <| by simp [eqToHom_apply_coe]; rfl]; infer_instance
theorem dualConeOfOp_def (T : finiteRankSubalgebra 𝕜 H) :
    (dualConeOfOp T).vertex = dualSubspace (projSubspace (toFiniteRankLinearOp
      (adjointFinRankOp T))) ∧ ∀ (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
        (f : M'.toSubmodule), (hom ((dualConeOfOp T).app M') f : StrongDual 𝕜 H) =
          toDual 𝕜 H (((T : H →L[𝕜] H)†) ((toDual 𝕜 H).symm f.1)) := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem dualConeOfOp_vertex (T : finiteRankSubalgebra 𝕜 H) :
    (dualConeOfOp T).vertex =
      dualSubspace (projSubspace (toFiniteRankLinearOp (adjointFinRankOp T))) := by rfl
@[simp, grind =] theorem dualConeOfOp_app_apply_coe (T : finiteRankSubalgebra 𝕜 H)
    (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (f : M'.toSubmodule) :
    (hom ((dualConeOfOp T).app M') f : StrongDual 𝕜 H) =
      toDual 𝕜 H (((T : H →L[𝕜] H)†) ((toDual 𝕜 H).symm f.1)) := by rfl
theorem dualConeOfOp_app_toDual (T : finiteRankSubalgebra 𝕜 H) (M : FinDimSubspaceCat 𝕜 H)
    (m : M.toSubmodule) : (hom ((dualConeOfOp T).app (dualSubspace M))
      ⟨toDual 𝕜 H m.1, toDual_mem_dualSubspace m.2⟩ : StrongDual 𝕜 H) =
      toDual 𝕜 H (((T : H →L[𝕜] H)†) m.1) := by simp
theorem dualConeOfOp_app_eq_transpose (T : finiteRankSubalgebra 𝕜 H) (M : FinDimSubspaceCat 𝕜 H)
    (f : (dualSubspace M).toSubmodule) :
    let N := projSubspace (toFiniteRankLinearOp (adjointFinRankOp T))
    (hom ((dualConeOfOp T).app (dualSubspace M)) f : StrongDual 𝕜 H) = f.1.comp
      (M.toSubmodule.starProjection ∘L (T : H →L[𝕜] H) ∘L N.toSubmodule.starProjection) := by
  intro N; ext x; simp only [dualConeOfOp_app_apply_coe, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← (toDual 𝕜 H).apply_symm_apply f.1, InnerProductSpace.toDual_apply_apply]
  rw [← adjoint_inner_left _, (isSelfAdjoint_starProjection _).adjoint_eq,
    M.toSubmodule.starProjection_eq_self_iff.mpr ((mem_dualSubspace_iff M _).mp f.2),
    ← adjoint_inner_left (T : H →L[𝕜] H), ← adjoint_inner_left _,
    (isSelfAdjoint_starProjection _).adjoint_eq,
    N.toSubmodule.starProjection_eq_self_iff.mpr ⟨(toDual 𝕜 H).symm f.1, by simp⟩]
theorem dualConeOfOp_eq_mapCone (T : finiteRankSubalgebra 𝕜 H) :
    dualConeOfOp T = finDimSubspaceDualNormalCatIso.symm.mapCone
      (coneOfFiniteRankOp (toFiniteRankLinearOp (adjointFinRankOp T))) :=
  Cone.ext_of_vertex_eq (by
    rw [dualConeOfOp_vertex, NormalCatIso.mapCone_vertex]
    exact (finDimSubspaceDualNormalCatIso_inverse_obj _).symm) fun _ ↦
    hom_ext fun _ ↦ Subtype.ext <| by
      rw [FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, mapCone_app_apply_coe,
        dualConeOfOp_app_apply_coe, coneOfFiniteRankOp_app_apply_coe]; rfl
theorem dualConeOfOp_injective : Function.Injective (dualConeOfOp (𝕜 := 𝕜) (H := H)) := by
  intro T₁ T₂ h; rw [dualConeOfOp_eq_mapCone, dualConeOfOp_eq_mapCone,
    ← finDimToDualConeMulEquiv_apply, ← finDimToDualConeMulEquiv_apply] at h
  have h3 := toFiniteRankLinearOp_injective
    (coneOfFiniteRankOp_injective (finDimToDualConeMulEquiv.injective h))
  rw [← adjointFinRankOp_adjointFinRankOp T₁, ← adjointFinRankOp_adjointFinRankOp T₂, h3]
@[simp] theorem dualConeOfOp_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    dualConeOfOp T₁ * dualConeOfOp T₂ = dualConeOfOp (T₁ * T₂) := by
  simp only [dualConeOfOp_eq_mapCone, ← finDimToDualConeMulEquiv_apply, ← map_mul,
    coneOfFiniteRankOp_mul, ← toFiniteRankLinearOp_mul, ← adjointFinRankOp_mul]
theorem isIdempotentElem_dualConeOfOp_iff (T : finiteRankSubalgebra 𝕜 H) :
    IsIdempotentElem (dualConeOfOp T) ↔ IsIdempotentElem T :=
  ⟨fun h ↦ dualConeOfOp_injective (by simpa only [dualConeOfOp_mul] using h.eq),
   fun h ↦ by change dualConeOfOp T * _ = _; rw [dualConeOfOp_mul, h.eq]⟩
private lemma dualConeOfOp_app_opNorm_le (T : finiteRankSubalgebra 𝕜 H)
    (M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    ‖(hom ((dualConeOfOp T).app M')).toContinuousLinearMap‖ ≤ ‖(T : H →L[𝕜] H)‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
    change ‖(hom ((dualConeOfOp T).app M') f : StrongDual 𝕜 H)‖ ≤ _ * ‖f.1‖
    rw [dualConeOfOp_app_apply_coe, (toDual 𝕜 H).norm_map]
    exact (((T : H →L[𝕜] H)†).le_opNorm _).trans_eq (by simp)
theorem isDualBoundedCone_dualConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    IsDualBoundedCone (dualConeOfOp T) := ⟨‖(T : H →L[𝕜] H)‖, dualConeOfOp_app_opNorm_le T⟩
private lemma le_norm_dualCone_of_apply (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)))
    {M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} {x y : H} (hx : toDual 𝕜 H x ∈ M'.toSubmodule)
    (heval : (hom (τ.app M') ⟨toDual 𝕜 H x, hx⟩ : StrongDual 𝕜 H) = toDual 𝕜 H y) :
    ‖y‖ ≤ ‖(hom (τ.app M')).toContinuousLinearMap‖ * ‖x‖ := by
  have hle := (hom (τ.app M')).toContinuousLinearMap.le_opNorm ⟨toDual 𝕜 H x, hx⟩
  change ‖(hom (τ.app M') ⟨toDual 𝕜 H x, hx⟩ : StrongDual 𝕜 H)‖ ≤ _ * ‖toDual 𝕜 H x‖ at hle
  rwa [heval, (toDual 𝕜 H).norm_map, (toDual 𝕜 H).norm_map] at hle
theorem isDualBoundedCone_iff_exists_finiteRankSubalgebra
    {τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))} :
    IsDualBoundedCone τ ↔ ∃ T : finiteRankSubalgebra 𝕜 H, τ = dualConeOfOp T := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, by rintro ⟨T, rfl⟩; exact isDualBoundedCone_dualConeOfOp T⟩
  obtain ⟨S, hS_eq, -⟩ := existsUnique_finiteRankLinearOp_of_dualCone τ
  have hS_op : ∀ x : H, ‖S x‖ ≤ α * ‖x‖ := fun x ↦ (le_norm_dualCone_of_apply τ
    (toDual_mem_dualSubspace (FinDimSubspaceCat.mem_spanSingleton_self x)) (by
      rw [hS_eq, mapCone_app_apply_coe, coneOfFiniteRankOp_app_apply_coe]
      exact congrArg (fun z : H ↦ toDual 𝕜 H (S z))
        (LinearIsometryEquiv.symm_apply_apply _ _))).trans
    (mul_le_mul_of_nonneg_right (hα _) (norm_nonneg x))
  let T₀ : finiteRankSubalgebra 𝕜 H :=
    ⟨S.toLinearMap.mkContinuous α hS_op, mem_finiteRankSubalgebra_iff.mpr S.hasFiniteRange⟩
  exact ⟨adjointFinRankOp T₀, by
    rw [dualConeOfOp_eq_mapCone, show toFiniteRankLinearOp (adjointFinRankOp
      (adjointFinRankOp T₀)) = S from by ext x; simp [T₀], hS_eq]⟩
end DualBoundedCones
/-- Normed algebra $B\mathscr{F}(H')$ of bounded normal cones (`sn-article.tex:244–253`). -/
@[ext] structure DualBoundedCone (𝕜 : Type*) (H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- Underlying normal cone in $\mathscr{F}(H')$. -/
  toCone : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
  isDualBounded : IsDualBoundedCone toCone
section DualBoundedConeOps
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
/-- Construct a `DualBoundedCone 𝕜 H` from `T : finiteRankSubalgebra 𝕜 H`. -/
noncomputable def dualBoundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) : DualBoundedCone 𝕜 H :=
  ⟨dualConeOfOp T, isDualBoundedCone_dualConeOfOp T⟩
theorem dualBoundedConeOfOp_def (T : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeOfOp T = ⟨dualConeOfOp T, isDualBoundedCone_dualConeOfOp T⟩ := by rfl
@[simp, grind =] theorem dualBoundedConeOfOp_toCone (T : finiteRankSubalgebra 𝕜 H) :
    (dualBoundedConeOfOp T).toCone = dualConeOfOp T := by rfl
theorem dualBoundedConeOfOp_injective :
    Function.Injective (dualBoundedConeOfOp (𝕜 := 𝕜) (H := H)) := fun _ _ h ↦
  dualConeOfOp_injective (congrArg DualBoundedCone.toCone h)
/-- Recover the unique `T : finiteRankSubalgebra 𝕜 H` inducing `τ : DualBoundedCone 𝕜 H`. -/
noncomputable def dualBoundedConeOp (τ : DualBoundedCone 𝕜 H) : finiteRankSubalgebra 𝕜 H :=
  Classical.choose (isDualBoundedCone_iff_exists_finiteRankSubalgebra.mp τ.isDualBounded)
theorem dualBoundedConeOp_def (τ : DualBoundedCone 𝕜 H) : dualBoundedConeOp τ = Classical.choose
    (isDualBoundedCone_iff_exists_finiteRankSubalgebra.mp τ.isDualBounded) := by rfl
@[simp] theorem dualBoundedConeOfOp_dualBoundedConeOp (τ : DualBoundedCone 𝕜 H) :
    dualBoundedConeOfOp (dualBoundedConeOp τ) = τ := DualBoundedCone.ext (Classical.choose_spec
  (isDualBoundedCone_iff_exists_finiteRankSubalgebra.mp τ.isDualBounded)).symm
@[simp] theorem dualBoundedConeOp_dualBoundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeOp (dualBoundedConeOfOp T) = T :=
  dualBoundedConeOfOp_injective (dualBoundedConeOfOp_dualBoundedConeOp _)
theorem dualBoundedConeOp_injective :
    Function.Injective (dualBoundedConeOp (𝕜 := 𝕜) (H := H)) := fun τ₁ τ₂ h ↦ by
  rw [← dualBoundedConeOfOp_dualBoundedConeOp τ₁, ← dualBoundedConeOfOp_dualBoundedConeOp τ₂, h]
namespace DualBoundedCone
noncomputable instance instMul : Mul (DualBoundedCone 𝕜 H) where
  mul a b := ⟨a.toCone * b.toCone, by
    rw [← dualBoundedConeOfOp_dualBoundedConeOp a, ← dualBoundedConeOfOp_dualBoundedConeOp b]
    change IsDualBoundedCone (dualConeOfOp _ * dualConeOfOp _)
    rw [dualConeOfOp_mul]; exact isDualBoundedCone_dualConeOfOp _⟩
@[simp, grind =] theorem mul_toCone (a b : DualBoundedCone 𝕜 H) :
    (a * b).toCone = a.toCone * b.toCone := by rfl
noncomputable instance instZero : Zero (DualBoundedCone 𝕜 H) := ⟨dualBoundedConeOfOp 0⟩
noncomputable instance instAdd : Add (DualBoundedCone 𝕜 H) :=
  ⟨fun a b ↦ dualBoundedConeOfOp (dualBoundedConeOp a + dualBoundedConeOp b)⟩
noncomputable instance instNeg : Neg (DualBoundedCone 𝕜 H) :=
  ⟨fun a ↦ dualBoundedConeOfOp (-dualBoundedConeOp a)⟩
noncomputable instance instSub : Sub (DualBoundedCone 𝕜 H) :=
  ⟨fun a b ↦ dualBoundedConeOfOp (dualBoundedConeOp a - dualBoundedConeOp b)⟩
noncomputable instance instSMulNat : SMul ℕ (DualBoundedCone 𝕜 H) :=
  ⟨fun n a ↦ dualBoundedConeOfOp (n • dualBoundedConeOp a)⟩
noncomputable instance instSMulInt : SMul ℤ (DualBoundedCone 𝕜 H) :=
  ⟨fun z a ↦ dualBoundedConeOfOp (z • dualBoundedConeOp a)⟩
noncomputable instance instSMul : SMul 𝕜 (DualBoundedCone 𝕜 H) :=
  ⟨fun c a ↦ dualBoundedConeOfOp (c • dualBoundedConeOp a)⟩
end DualBoundedCone
@[simp] theorem dualBoundedConeOp_zero :
    dualBoundedConeOp (0 : DualBoundedCone 𝕜 H) = 0 := dualBoundedConeOp_dualBoundedConeOfOp 0
@[simp] theorem dualBoundedConeOp_add (a b : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (a + b) = dualBoundedConeOp a + dualBoundedConeOp b :=
  dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_neg (a : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (-a) = -dualBoundedConeOp a := dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_sub (a b : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (a - b) = dualBoundedConeOp a - dualBoundedConeOp b :=
  dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_nsmul (n : ℕ) (a : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (n • a) = n • dualBoundedConeOp a := dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_zsmul (z : ℤ) (a : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (z • a) = z • dualBoundedConeOp a := dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_smul (c : 𝕜) (a : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (c • a) = c • dualBoundedConeOp a := dualBoundedConeOp_dualBoundedConeOfOp _
@[simp] theorem dualBoundedConeOp_mul (a b : DualBoundedCone 𝕜 H) :
    dualBoundedConeOp (a * b) = dualBoundedConeOp a * dualBoundedConeOp b :=
  dualBoundedConeOfOp_injective <| DualBoundedCone.ext <| by
    rw [dualBoundedConeOfOp_dualBoundedConeOp, DualBoundedCone.mul_toCone,
      dualBoundedConeOfOp_toCone, ← dualConeOfOp_mul]; congr 1 <;> exact
        (congrArg DualBoundedCone.toCone (dualBoundedConeOfOp_dualBoundedConeOp _)).symm
namespace DualBoundedCone
noncomputable instance instNonUnitalRing : NonUnitalRing (DualBoundedCone 𝕜 H) :=
  Function.Injective.nonUnitalRing dualBoundedConeOp dualBoundedConeOp_injective
    dualBoundedConeOp_zero dualBoundedConeOp_add dualBoundedConeOp_mul dualBoundedConeOp_neg
    dualBoundedConeOp_sub dualBoundedConeOp_nsmul dualBoundedConeOp_zsmul
noncomputable instance instModule : Module 𝕜 (DualBoundedCone 𝕜 H) :=
  Function.Injective.module 𝕜 ⟨⟨dualBoundedConeOp, dualBoundedConeOp_zero⟩,
    dualBoundedConeOp_add⟩ dualBoundedConeOp_injective dualBoundedConeOp_smul
noncomputable instance instNorm : Norm (DualBoundedCone 𝕜 H) :=
  ⟨fun a ↦ ‖(dualBoundedConeOp a : H →L[𝕜] H)‖⟩
theorem norm_def (τ : DualBoundedCone 𝕜 H) : ‖τ‖ = ‖(dualBoundedConeOp τ : H →L[𝕜] H)‖ := by rfl
@[simp, grind =] theorem norm_dualBoundedCone_eq (τ : DualBoundedCone 𝕜 H) :
    ‖τ‖ = ‖dualBoundedConeOp τ‖ := by rfl
noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (DualBoundedCone 𝕜 H) where
  dist a b := ‖dualBoundedConeOp a - dualBoundedConeOp b‖
  dist_self _ := by simp
  dist_comm _ _ := by rw [← neg_sub, norm_neg]
  dist_triangle a b c := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (dualBoundedConeOp a - dualBoundedConeOp b) (dualBoundedConeOp b - dualBoundedConeOp c)
  eq_of_dist_eq_zero h := dualBoundedConeOp_injective (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq a b := by
    rw [norm_dualBoundedCone_eq, dualBoundedConeOp_add, dualBoundedConeOp_neg, neg_add_eq_sub,
      ← neg_sub, norm_neg]
  norm_mul_le _ _ := by rw [norm_dualBoundedCone_eq, dualBoundedConeOp_mul]; exact norm_mul_le _ _
noncomputable instance instNormedSpace : NormedSpace 𝕜 (DualBoundedCone 𝕜 H) where
  norm_smul_le _ _ := by
    rw [norm_dualBoundedCone_eq, dualBoundedConeOp_smul]; exact norm_smul_le _ _
end DualBoundedCone
@[simp] theorem dualBoundedConeOfOp_zero :
    dualBoundedConeOfOp (0 : finiteRankSubalgebra 𝕜 H) = 0 := by rfl
@[simp] theorem dualBoundedConeOfOp_add (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeOfOp (T₁ + T₂) = dualBoundedConeOfOp T₁ + dualBoundedConeOfOp T₂ :=
  dualBoundedConeOp_injective (by simp)
@[simp] theorem dualBoundedConeOfOp_smul (c : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeOfOp (c • T) = c • dualBoundedConeOfOp T := dualBoundedConeOp_injective (by simp)
theorem smul_dualBoundedConeOfOp (c : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    c • dualBoundedConeOfOp T = dualBoundedConeOfOp (c • T) := (dualBoundedConeOfOp_smul c T).symm
@[simp] theorem dualBoundedConeOfOp_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeOfOp T₁ * dualBoundedConeOfOp T₂ = dualBoundedConeOfOp (T₁ * T₂) :=
  DualBoundedCone.ext (dualConeOfOp_mul T₁ T₂)
theorem norm_dualBoundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    ‖dualBoundedConeOfOp T‖ = ‖(T : H →L[𝕜] H)‖ := by simp
theorem norm_dualBoundedCone_eq_iSup (τ : DualBoundedCone 𝕜 H) :
    ‖τ‖ = ⨆ M' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
      ‖(hom (τ.toCone.app M')).toContinuousLinearMap‖ := by
  have hτ : τ.toCone = dualConeOfOp (dualBoundedConeOp τ) :=
    (congrArg DualBoundedCone.toCone (dualBoundedConeOfOp_dualBoundedConeOp τ)).symm
  have hle : ∀ M', ‖(hom (τ.toCone.app M')).toContinuousLinearMap‖ ≤
      ‖(dualBoundedConeOp τ : H →L[𝕜] H)‖ := fun M' ↦ hτ ▸ dualConeOfOp_app_opNorm_le _ M'
  have : Nonempty (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) := ⟨⟨⊥, inferInstance⟩⟩
  refine le_antisymm ?_ (DualBoundedCone.norm_def τ ▸ ciSup_le hle)
  rw [DualBoundedCone.norm_def, ← ContinuousLinearMap.adjoint.norm_map _]
  refine opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun x ↦
    (le_norm_dualCone_of_apply τ.toCone (toDual_mem_dualSubspace
      (FinDimSubspaceCat.mem_spanSingleton_self x)) (by
        rw [hτ]
        exact dualConeOfOp_app_toDual _ _ ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩)).trans
      (mul_le_mul_of_nonneg_right (le_ciSup ⟨_, Set.forall_mem_range.mpr hle⟩ _) (norm_nonneg x))
/-- Semigroup isomorphism $B\mathscr{F}(H') \simeq^* \mathcal{S}$ (`sn-article.tex:251–253`). -/
noncomputable def dualBoundedConeEquiv : DualBoundedCone 𝕜 H ≃* finiteRankSubalgebra 𝕜 H where
  toFun := dualBoundedConeOp; invFun := dualBoundedConeOfOp
  left_inv := dualBoundedConeOfOp_dualBoundedConeOp
  right_inv := dualBoundedConeOp_dualBoundedConeOfOp; map_mul' := dualBoundedConeOp_mul
@[simp, grind =] theorem dualBoundedConeEquiv_apply (τ : DualBoundedCone 𝕜 H) :
    dualBoundedConeEquiv τ = dualBoundedConeOp τ := by rfl
@[simp, grind =] theorem dualBoundedConeEquiv_symm_apply (T : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeEquiv.symm T = dualBoundedConeOfOp T := by rfl
/-- Linear isometric equivalence $B\mathscr{F}(H') \simeq_{\mathrm{li}} \mathcal{S}$ (`248–250`). -/
noncomputable def dualBoundedConeLinearIsometryEquiv :
    DualBoundedCone 𝕜 H ≃ₗᵢ[𝕜] finiteRankSubalgebra 𝕜 H where
  toFun := dualBoundedConeOp; invFun := dualBoundedConeOfOp
  left_inv := dualBoundedConeOfOp_dualBoundedConeOp
  right_inv := dualBoundedConeOp_dualBoundedConeOfOp
  map_add' := dualBoundedConeOp_add; map_smul' := dualBoundedConeOp_smul
  norm_map' τ := (DualBoundedCone.norm_dualBoundedCone_eq τ).symm
@[simp, grind =] theorem dualBoundedConeLinearIsometryEquiv_apply (τ : DualBoundedCone 𝕜 H) :
    dualBoundedConeLinearIsometryEquiv τ = dualBoundedConeOp τ := by rfl
@[simp, grind =] theorem dualBoundedConeLinearIsometryEquiv_symm_apply
    (T : finiteRankSubalgebra 𝕜 H) :
    dualBoundedConeLinearIsometryEquiv.symm T = dualBoundedConeOfOp T := by rfl
theorem isIdempotentElem_dualBoundedConeOfOp_iff (T : finiteRankSubalgebra 𝕜 H) :
    IsIdempotentElem (dualBoundedConeOfOp T) ↔ IsIdempotentElem T := by
  simpa only [IsIdempotentElem, DualBoundedCone.ext_iff, dualBoundedConeOfOp_toCone,
    DualBoundedCone.mul_toCone] using isIdempotentElem_dualConeOfOp_iff T
end DualBoundedConeOps

/-- Erratum (`253`): over $\mathbb{C}$, $T \mapsto \tau^T$ is not conjugate-linear. -/
theorem not_conjLinear_dualBoundedConeOfOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ ∃ Φ : finiteRankSubalgebra ℂ H →ₛₗ[starRingEnd ℂ] DualBoundedCone ℂ H,
      ∀ T, Φ T = dualBoundedConeOfOp T := by
  rintro ⟨Φ, hΦ⟩; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let T : finiteRankSubalgebra ℂ H := ⟨InnerProductSpace.rankOne ℂ v v,
    mem_finiteRankSubalgebra_iff.mpr (ContinuousLinearMap.hasFiniteRange_smulRight _ _)⟩
  have h1 := hΦ (Complex.I • T); rw [map_smulₛₗ, hΦ T, ← dualBoundedConeOfOp_smul] at h1
  have h3 := congrArg (fun S : finiteRankSubalgebra ℂ H ↦ (S : H →L[ℂ] H) v)
    (dualBoundedConeOfOp_injective h1).symm
  simp only [SetLike.val_smul, smul_apply, Complex.conj_I] at h3
  have h0 : (Complex.I - -Complex.I) • (T : H →L[ℂ] H) v = 0 := by rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.mp h0 with hc | hv0
  · norm_num [Complex.ext_iff] at hc
  · exact hv (by simpa [T] using hv0)

/-! ### 3. Bounded Normal Dual $B^*\mathscr{F}(H')$, Lemma @ 255–258, and $\varphi_T$ -/
section BoundedNormalDualDefs
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
/-- Objects of $B^*\mathscr{F}(H')$: $H$-functors generated by $\tau^P$ (`254–258`). -/
def IsDualBoundedNormalDualObj (F : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) : Prop :=
  ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
    F = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff P).mpr hP)
theorem isDualBoundedNormalDualObj_def (F : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    IsDualBoundedNormalDualObj F = ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
      F = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff P).mpr hP) := by rfl
@[simp, grind =] theorem isDualBoundedNormalDualObj_iff
    (F : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    IsDualBoundedNormalDualObj F ↔ ∃ (P : finiteRankSubalgebra 𝕜 H) (hP : IsIdempotentElem P),
      F = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff P).mpr hP) := by rfl
end BoundedNormalDualDefs
/-- Full subcategory $B^*\mathscr{F}(H') \subseteq N^*\mathscr{F}(H')$ of bounded $H$-functors. -/
@[ext] structure DualBoundedNormalDual (𝕜 : Type*) (H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- Underlying $H$-functor in $N^*\mathscr{F}(H')$. -/
  toNormalDual : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
  isDualBounded : IsDualBoundedNormalDualObj toNormalDual
namespace DualBoundedNormalDual
section
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
noncomputable instance instSmallCategory : SmallCategory (DualBoundedNormalDual 𝕜 H) where
  Hom F G := F.toNormalDual ⟶ G.toNormalDual; id F := 𝟙 F.toNormalDual; comp η θ := η ≫ θ
noncomputable instance instSubobjectCategory : SubobjectCategory (DualBoundedNormalDual 𝕜 H) where
  subLE F G := subLE F.toNormalDual G.toNormalDual; subLE_refl F := subLE_refl F.toNormalDual
  subLE_trans h₁ h₂ := subLE_trans h₁ h₂
  subLE_antisymm h₁ h₂ := DualBoundedNormalDual.ext (subLE_antisymm h₁ h₂)
  incl h := SubobjectCategory.incl (C := NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) h
  incl_refl _ := SubobjectCategory.incl_refl _; incl_comp := SubobjectCategory.incl_comp
  mono_incl h := ⟨fun {_} g₁ g₂ e ↦ (SubobjectCategory.mono_incl h).right_cancellation g₁ g₂ e⟩
  incl_of_comp h₁ h₂ k hk := SubobjectCategory.incl_of_comp h₁ h₂ k hk
end
end DualBoundedNormalDual

section LiftDualFinDimHom
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Lift `A : M ⟶ N` in `FinDimSubspaceCat 𝕜 H` to `P_M A P_N` (`sn-article.tex:262`). -/
noncomputable def liftDualFinDimHom (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    finiteRankSubalgebra 𝕜 H :=
  ⟨N.toSubmodule.subtypeL.comp
      ((hom A).toContinuousLinearMap.comp M.toSubmodule.orthogonalProjectionOnto), by
    rw [mem_finiteRankSubalgebra_iff, LinearMap.hasFiniteRange_iff_range]
    exact Module.Finite.iff_fg.mp <| Submodule.finiteDimensional_of_le <| by
      rintro _ ⟨x, rfl⟩; exact (hom A (M.toSubmodule.orthogonalProjectionOnto x)).2⟩
theorem liftDualFinDimHom_def (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    (liftDualFinDimHom M N A : H →L[𝕜] H) = N.toSubmodule.subtypeL.comp
      ((hom A).toContinuousLinearMap.comp M.toSubmodule.orthogonalProjectionOnto) := by rfl
@[simp, grind =] theorem liftDualFinDimHom_apply (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N)
    (x : H) : (liftDualFinDimHom M N A : H →L[𝕜] H) x =
      (hom A (M.toSubmodule.orthogonalProjectionOnto x) : H) := by rfl
theorem liftDualFinDimHom_apply_mem {M N : FinDimSubspaceCat 𝕜 H} (A : M ⟶ N)
    (m : M.toSubmodule) : (liftDualFinDimHom M N A : H →L[𝕜] H) m.1 = (hom A m : H) := by
  rw [liftDualFinDimHom_apply, orthogonalProjectionOnto_mem_subspace_eq_self]
theorem starProjSubalgebra_mul_liftDualFinDimHom (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    starProjSubalgebra N * liftDualFinDimHom M N A = liftDualFinDimHom M N A :=
  Subtype.ext <| ContinuousLinearMap.ext fun _ ↦
    N.toSubmodule.starProjection_eq_self_iff.mpr (hom A _).2
theorem liftDualFinDimHom_mul_starProjSubalgebra (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    liftDualFinDimHom M N A * starProjSubalgebra M = liftDualFinDimHom M N A :=
  Subtype.ext <| ContinuousLinearMap.ext fun x ↦ congrArg (fun z ↦ (hom A z : H)) <|
    Subtype.ext <| by simpa [coe_orthogonalProjectionOnto_apply] using
      M.toSubmodule.starProjection_eq_self_iff.mpr (M.toSubmodule.starProjection_apply_mem x)
theorem liftDualFinDimHom_comp {L M N : FinDimSubspaceCat 𝕜 H} (A : L ⟶ M) (B : M ⟶ N) :
    liftDualFinDimHom M N B * liftDualFinDimHom L M A = liftDualFinDimHom L N (A ≫ B) :=
  Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    simp [orthogonalProjectionOnto_mem_subspace_eq_self, FinDimSubspaceCat.comp_apply]
@[simp] theorem liftDualFinDimHom_id (N : FinDimSubspaceCat 𝕜 H) :
    liftDualFinDimHom N N (𝟙 N) = starProjSubalgebra N :=
  Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [coe_orthogonalProjectionOnto_apply]
theorem liftDualFinDimHom_incl {M N K : FinDimSubspaceCat 𝕜 H} (h : subLE N K) (A : M ⟶ N) :
    liftDualFinDimHom M K (A ≫ incl h) = liftDualFinDimHom M N A := Subtype.ext <| by ext; rfl
theorem starProjSubalgebra_range_mul_eq_self (P : finiteRankSubalgebra 𝕜 H) :
    let N := projSubspace (toFiniteRankLinearOp P); starProjSubalgebra N * P = P :=
  Subtype.ext <| ContinuousLinearMap.ext fun x ↦
    (projSubspace (toFiniteRankLinearOp P)).toSubmodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
theorem mul_starProjSubalgebra_range_eq {P : finiteRankSubalgebra 𝕜 H} (hP : IsIdempotentElem P) :
    let N := projSubspace (toFiniteRankLinearOp P)
    P * starProjSubalgebra N = starProjSubalgebra N := by
  intro N; apply Subtype.ext; ext x; obtain ⟨y, hy⟩ := N.toSubmodule.starProjection_apply_mem x
  change (P : H →L[𝕜] H) (N.toSubmodule.starProjection x) = N.toSubmodule.starProjection x
  rw [← hy]; exact congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) y) hP.eq
end LiftDualFinDimHom

section BoundedNormalDualSection
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
private noncomputable abbrev starProjObj (N : FinDimSubspaceCat 𝕜 H) :
    NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :=
  NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
    (isIdempotentElem_starProjSubalgebra N))
theorem adjoint_restrict_bijective_of_isIdempotentElem {P : finiteRankSubalgebra 𝕜 H}
    (_ : IsIdempotentElem P) :
    let N := projSubspace (toFiniteRankLinearOp P)
    let M := projSubspace (toFiniteRankLinearOp (adjointFinRankOp P))
    Function.Bijective (fun x : N.toSubmodule ↦
      (⟨((P : H →L[𝕜] H)†) x.1, ⟨x.1, by simp⟩⟩ : M.toSubmodule)) := by
  intro N M; refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_, fun ⟨y, ⟨w, hw⟩⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := N.toSubmodule.sub_mem x₁.2 x₂.2
    have hu' : (P : H →L[𝕜] H) u = x₁.1 - x₂.1 := by simpa using hu
    exact sub_eq_zero.mp <| inner_self_eq_zero.mp <| by
      rw [← hu', ← adjoint_inner_right, hu', map_sub, sub_eq_zero.mpr (congrArg Subtype.val h),
        inner_zero_right]
  · refine ⟨⟨N.toSubmodule.starProjection w, N.toSubmodule.starProjection_apply_mem w⟩,
      Subtype.ext <| by simpa [ContinuousLinearMap.mul_def, N] using (congrArg
        (fun φ : finiteRankSubalgebra 𝕜 H ↦ (adjointFinRankOp φ : H →L[𝕜] H) w)
        (starProjSubalgebra_range_mul_eq_self P)).trans (by simpa using hw)⟩
/-- **Lemma @ 255–258 (`sn-article.tex:254–258`)**: $H(\tau^P, -) = H(\tau^{P_N}, -)$. -/
theorem mkObj_dualConeOfOp_eq_starProj {P : finiteRankSubalgebra 𝕜 H} (hP : IsIdempotentElem P) :
    let N := projSubspace (toFiniteRankLinearOp P)
    NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff P).mpr hP) =
      NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
        (isIdempotentElem_starProjSubalgebra N)) := by
  intro N; rw [NormalDual.mkObj_eq_mkObj_iff]
  exact ⟨((dualConeOfOp_mul _ P).trans (congrArg dualConeOfOp
      (starProjSubalgebra_range_mul_eq_self P))) ▸ greenRLE_mul_right _ _,
    ((dualConeOfOp_mul P _).trans (congrArg dualConeOfOp
      (mul_starProjSubalgebra_range_eq hP))) ▸ greenRLE_mul_right _ _⟩
theorem isDualBoundedNormalDualObj_iff_exists_starProj
    (F : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    IsDualBoundedNormalDualObj F ↔ ∃ N : FinDimSubspaceCat 𝕜 H,
      F = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
        (isIdempotentElem_starProjSubalgebra N)) :=
  ⟨by rintro ⟨P, hP, rfl⟩; exact ⟨_, mkObj_dualConeOfOp_eq_starProj hP⟩,
   by rintro ⟨N, rfl⟩; exact ⟨starProjSubalgebra N, isIdempotentElem_starProjSubalgebra N, rfl⟩⟩
private lemma adjoint_liftDualFinDimHom_mem (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) (w : H) :
    ((liftDualFinDimHom M N A : H →L[𝕜] H)†) w ∈ M.toSubmodule := by
  have h := congrArg ContinuousLinearMap.adjoint
    (congrArg Subtype.val (liftDualFinDimHom_mul_starProjSubalgebra M N A))
  simp only [NonUnitalSubalgebra.coe_mul, ContinuousLinearMap.mul_def, adjoint_comp,
    coe_starProjSubalgebra, (isSelfAdjoint_starProjection M.toSubmodule).adjoint_eq] at h
  rw [← h]; exact M.toSubmodule.starProjection_apply_mem _
theorem dualConeOfOp_liftDualFinDimHom_vertex_subLE (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    subLE (dualConeOfOp (liftDualFinDimHom M N A)).vertex (dualSubspace M) := by
  rw [dualConeOfOp_vertex, dualSubspace_le_iff]
  rintro _ ⟨x, rfl⟩; exact adjoint_liftDualFinDimHom_mem M N A x
theorem dualConeOfOp_liftDualFinDimHom_mem (M N : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N) :
    dualConeOfOp (liftDualFinDimHom M N A) ∈
      (NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
        (isIdempotentElem_starProjSubalgebra N))).carrier (dualSubspace M) := by
  rw [NormalDual.mkObj_carrier, Set.mem_ofPred_eq]
  exact ⟨((dualConeOfOp_mul _ _).trans (congrArg dualConeOfOp
      (starProjSubalgebra_mul_liftDualFinDimHom M N A))) ▸ greenRLE_mul_right _ _,
    dualConeOfOp_liftDualFinDimHom_vertex_subLE M N A⟩
private lemma isDualBoundedCone_of_greenRLE_starProj {N : FinDimSubspaceCat 𝕜 H}
    {τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))}
    (hR : GreenRLE τ (dualConeOfOp (starProjSubalgebra N))) : IsDualBoundedCone τ := by
  obtain ⟨f, _, hτ⟩ := cone_greenRLE_iff.mp hR; rw [hτ]
  refine ⟨‖(hom f).toContinuousLinearMap‖, fun K' ↦ opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_⟩
  change ‖(hom ((dualConeOfOp (starProjSubalgebra N)).app K' ≫ f) g : StrongDual 𝕜 H)‖ ≤ _
  rw [FinDimSubspaceCat.comp_apply]
  refine ((hom f).toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _))
  change ‖(hom ((dualConeOfOp (starProjSubalgebra N)).app K') g : StrongDual 𝕜 H)‖ ≤ ‖g.1‖
  rw [dualConeOfOp_app_apply_coe, (toDual 𝕜 H).norm_map, coe_starProjSubalgebra,
    (isSelfAdjoint_starProjection N.toSubmodule).adjoint_eq]
  exact (N.toSubmodule.norm_starProjection_apply_le _).trans ((toDual 𝕜 H).symm.norm_map g.1).le
/-- Characterization of $H(\tau^{P_N}, M')$ (`sn-article.tex:260–263`). -/
theorem mem_normalDual_tau_iff (N M : FinDimSubspaceCat 𝕜 H)
    {τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))} :
    τ ∈ (NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
        (isIdempotentElem_starProjSubalgebra N))).carrier (dualSubspace M) ↔
      ∃ A : M ⟶ N, τ = dualConeOfOp (liftDualFinDimHom M N A) := by
  refine ⟨fun hmem ↦ ?_, by rintro ⟨A, rfl⟩; exact dualConeOfOp_liftDualFinDimHom_mem M N A⟩
  rw [NormalDual.mkObj_carrier, Set.mem_ofPred_eq] at hmem
  obtain ⟨T, rfl⟩ := isDualBoundedCone_iff_exists_finiteRankSubalgebra.mp
    (isDualBoundedCone_of_greenRLE_starProj hmem.1)
  have hmul : starProjSubalgebra N * T = T := dualConeOfOp_injective <| by
    rw [← dualConeOfOp_mul]; exact (isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
      (isIdempotentElem_starProjSubalgebra N) |>.mul_eq_right_of_greenRLE hmem.1
  have hT_proj : T * starProjSubalgebra M = T := by
    simpa using congrArg adjointFinRankOp (Subtype.ext <| ContinuousLinearMap.ext fun y ↦
      M.toSubmodule.starProjection_eq_self_iff.mpr (toDual_mem_dualSubspace_iff.mp
        (hmem.2 (toDual_mem_dualSubspace ⟨y, rfl⟩))) :
      starProjSubalgebra M * adjointFinRankOp T = adjointFinRankOp T)
  refine ⟨(
      { toFun := fun m ↦ ⟨(T : H →L[𝕜] H) m.1, (congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦
          (φ : H →L[𝕜] H) m.1) hmul) ▸ N.toSubmodule.starProjection_apply_mem _⟩
        map_add' := fun _ _ ↦ Subtype.ext ((T : H →L[𝕜] H).map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext ((T : H →L[𝕜] H).map_smul _ _) } : M ⟶ N),
    congrArg dualConeOfOp (Subtype.ext (ContinuousLinearMap.ext fun x ↦ by
      rw [← congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) x) hT_proj]; rfl))⟩
private lemma inner_sub_eq_inner_proj {M : FinDimSubspaceCat 𝕜 H} (z : M.toSubmodule) (x : H) :
    inner 𝕜 (z : H) x = inner 𝕜 z (M.toSubmodule.orthogonalProjectionOnto x) := by
  rw [← M.toSubmodule.starProjection_eq_self_iff.mpr z.2,
    ← (isSelfAdjoint_starProjection M.toSubmodule).adjoint_eq, adjoint_inner_left,
    ← coe_orthogonalProjectionOnto_apply M.toSubmodule x, ← Submodule.coe_inner]
private lemma dualS_apply_coe {N M₁ M₂ : FinDimSubspaceCat 𝕜 H} (T : M₂ ⟶ M₁) (A : M₁ ⟶ N)
    (w : H) (f : (dualSubspace M₁).toSubmodule)
    (hf : f.1 = toDual 𝕜 H (((liftDualFinDimHom M₁ N A : H →L[𝕜] H)†) w)) :
    (hom (dualMapOfHom T) f : StrongDual 𝕜 H) =
      toDual 𝕜 H (((liftDualFinDimHom M₂ N (T ≫ A) : H →L[𝕜] H)†) w) := by
  rw [dualMapOfHom_def, dualHomOfMap_apply_coe,
    show (⟨(toDual 𝕜 H).symm f.1, (mem_dualSubspace_iff M₁ f.1).mp f.2⟩ : M₁.toSubmodule) =
      ⟨((liftDualFinDimHom M₁ N A : H →L[𝕜] H)†) w, adjoint_liftDualFinDimHom_mem M₁ N A w⟩
      from Subtype.ext (by simp [hf])]
  refine congrArg (toDual 𝕜 H) (ext_inner_right 𝕜 fun x ↦ ?_)
  rw [inner_sub_eq_inner_proj, LinearMap.adjoint_inner_left, Submodule.coe_inner]; dsimp only
  rw [adjoint_inner_left, liftDualFinDimHom_apply_mem, ← FinDimSubspaceCat.comp_apply,
    ← liftDualFinDimHom_apply M₂ N (T ≫ A) x, ← adjoint_inner_left]
/-- Functorial action of $H(\tau^{P_N}, -)$ on $(P_{M_2} T P_{M_1})'|_{M_1'}$ (`264–268`). -/
theorem normalDual_tau_map {N M₁ M₂ : FinDimSubspaceCat 𝕜 H} (T : M₂ ⟶ M₁) (A : M₁ ⟶ N) :
    let F := NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N)).mpr
      (isIdempotentElem_starProjSubalgebra N))
    let S : dualSubspace M₁ ⟶ dualSubspace M₂ := dualMapOfHom T
    (F.toFunctor.map S
      ⟨dualConeOfOp (liftDualFinDimHom M₁ N A), dualConeOfOp_liftDualFinDimHom_mem M₁ N A⟩).1 =
      dualConeOfOp (liftDualFinDimHom M₂ N (T ≫ A)) := by
  intro F S; rw [NormalDual.toFunctor_map_coe]
  let τ₁ := dualConeOfOp (liftDualFinDimHom M₁ N A)
  let τ₂ := dualConeOfOp (liftDualFinDimHom M₂ N (T ≫ A))
  let f : τ₁.vertex ⟶ dualSubspace M₂ :=
    incl (dualConeOfOp_liftDualFinDimHom_vertex_subLE M₁ N A) ≫ S
  let hle := dualConeOfOp_liftDualFinDimHom_vertex_subLE M₂ N (T ≫ A)
  let q : τ₁.vertex ⟶ τ₂.vertex :=
    { toFun := fun y ↦ ⟨(hom f y : StrongDual 𝕜 H), by
        obtain ⟨w, hw⟩ := (mem_dualSubspace_iff _ _).mp y.2
        change (hom S (hom (incl _) y) : StrongDual 𝕜 H) ∈ _
        rw [dualS_apply_coe T A w _ (by
          rw [incl_apply_coe, ← (toDual 𝕜 H).apply_symm_apply y.1, ← hw]; simp)]
        exact toDual_mem_dualSubspace ⟨w, by simp⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp only [map_add]; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp only [map_smul]; rfl) }
  have hq_epi : Epi q := FinDimSubspaceCat.epi_of_surjective fun ⟨z, hz⟩ ↦ by
    obtain ⟨w, hw⟩ := (mem_dualSubspace_iff _ _).mp hz
    refine ⟨⟨toDual 𝕜 H (((liftDualFinDimHom M₁ N A : H →L[𝕜] H)†) w),
      toDual_mem_dualSubspace ⟨w, by simp⟩⟩, Subtype.ext ?_⟩
    change (hom S (hom (incl _) _) : StrongDual 𝕜 H) = z
    rw [dualS_apply_coe T A w _ rfl,
      show ((liftDualFinDimHom M₂ N (T ≫ A) : H →L[𝕜] H)†) w = (toDual 𝕜 H).symm z from
        by simpa using hw, LinearIsometryEquiv.apply_symm_apply]
  have him : im f = τ₂.vertex :=
    @im_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle (hom_ext fun _ ↦ Subtype.ext rfl)
  refine Cone.ext_of_vertex_eq him fun K' ↦ hom_ext fun g ↦ Subtype.ext <| by
    change (hom ((τ₁.app K' ≫ epiPart f) ≫ eqToHom him) g : StrongDual 𝕜 H) = _
    rw [Category.assoc, (show epiPart f ≫ eqToHom him = q from
        @epiPart_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle
          (hom_ext fun _ ↦ Subtype.ext rfl)), FinDimSubspaceCat.comp_apply]
    exact dualS_apply_coe T A ((toDual 𝕜 H).symm g.1) _ (dualConeOfOp_app_apply_coe _ K' g)
theorem dualHomOfMap_adjoint_eq_transpose {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (T : M₂ ⟶ M₁)
    (f : (dualSubspace M₁).toSubmodule) :
    (hom (dualMapOfHom T) f : StrongDual 𝕜 H) =
      f.1.comp (liftDualFinDimHom M₂ M₁ T : H →L[𝕜] H) := by
  ext x
  rw [dualMapOfHom_eq_transpose, strongDualTranspose_apply]
  rfl
/-- Natural transformation $\varphi_T : H(\tau^{P_{N_1}}, -) \to H(\tau^{P_{N_2}}, -)$. -/
noncomputable def phiTransform {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂) :
    NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N₁)).mpr
        (isIdempotentElem_starProjSubalgebra N₁)) ⟶
      NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N₂)).mpr
        (isIdempotentElem_starProjSubalgebra N₂)) :=
  NormalDual.leftMulHom (dualConeOfOp (liftDualFinDimHom N₁ N₂ T))
    ((NormalDual.mkObj _).greenRLE_gen_of_mem (dualConeOfOp_liftDualFinDimHom_mem N₁ N₂ T))
theorem phiTransform_def {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂) :
    phiTransform T = NormalDual.leftMulHom (dualConeOfOp (liftDualFinDimHom N₁ N₂ T))
      ((NormalDual.mkObj _).greenRLE_gen_of_mem (dualConeOfOp_liftDualFinDimHom_mem N₁ N₂ T)) := by
  rfl
@[simp] theorem phiTransform_apply_coe {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂)
    (M : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N₁) : ((phiTransform T).app (dualSubspace M)
      ⟨dualConeOfOp (liftDualFinDimHom M N₁ A), dualConeOfOp_liftDualFinDimHom_mem M N₁ A⟩).1 =
      dualConeOfOp (liftDualFinDimHom M N₂ (A ≫ T)) := by
  rw [phiTransform, NormalDual.leftMulHom_app_apply_coe, dualConeOfOp_mul, liftDualFinDimHom_comp]
private lemma phi_hom_ext {N₁ N₂ : FinDimSubspaceCat 𝕜 H} {φ₁ φ₂ : starProjObj N₁ ⟶ starProjObj N₂}
    (h : ∀ (M : FinDimSubspaceCat 𝕜 H) (A : M ⟶ N₁), (φ₁.app (dualSubspace M)
      ⟨dualConeOfOp (liftDualFinDimHom M N₁ A), dualConeOfOp_liftDualFinDimHom_mem M N₁ A⟩).1 =
      (φ₂.app (dualSubspace M) ⟨dualConeOfOp (liftDualFinDimHom M N₁ A),
        dualConeOfOp_liftDualFinDimHom_mem M N₁ A⟩).1) : φ₁ = φ₂ :=
  NormalDual.hom_ext_val fun M' ⟨_, hτ⟩ ↦ by
    obtain ⟨M, rfl⟩ := dualSubspace_surjective M'
    obtain ⟨A, rfl⟩ := (mem_normalDual_tau_iff N₁ M).mp hτ; exact h M A
@[simp] theorem phiTransform_id (N : FinDimSubspaceCat 𝕜 H) : phiTransform (𝟙 N) = 𝟙 _ :=
  phi_hom_ext fun _ _ ↦ by rw [phiTransform_apply_coe, NormalDual.id_app_apply, Category.comp_id]
@[simp] theorem phiTransform_comp {N₁ N₂ N₃ : FinDimSubspaceCat 𝕜 H} (T₁ : N₁ ⟶ N₂)
    (T₂ : N₂ ⟶ N₃) : phiTransform T₁ ≫ phiTransform T₂ = phiTransform (T₁ ≫ T₂) :=
  phi_hom_ext fun M A ↦ by
    rw [NormalDual.comp_app_apply, show (phiTransform T₁).app (dualSubspace M) _ = ⟨_,
      dualConeOfOp_liftDualFinDimHom_mem M N₂ (A ≫ T₁)⟩ from Subtype.ext
        (phiTransform_apply_coe T₁ M A), phiTransform_apply_coe, phiTransform_apply_coe,
      Category.assoc]
theorem phiTransform_incl {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (h : subLE N₁ N₂) :
    phiTransform (incl h) = incl (show subLE _ _ from fun M' τ hτ ↦ by
        obtain ⟨M, rfl⟩ := dualSubspace_surjective M'
        obtain ⟨A, rfl⟩ := (mem_normalDual_tau_iff N₁ M).mp hτ
        rw [← liftDualFinDimHom_incl h A]; exact dualConeOfOp_liftDualFinDimHom_mem M N₂ _) := by
  exact phi_hom_ext fun _ _ ↦ by
    rw [phiTransform_apply_coe, liftDualFinDimHom_incl, NormalDual.incl_app_apply_coe]
theorem phiTransform_injective {N₁ N₂ : FinDimSubspaceCat 𝕜 H} :
    Function.Injective (phiTransform (𝕜 := 𝕜) (H := H) (N₁ := N₁) (N₂ := N₂)) := by
  intro T₁ T₂ hEq; refine hom_ext fun n ↦ Subtype.ext ?_
  have hy := congrArg (fun φ : _ ⟶ _ ↦ (φ.app (dualSubspace N₁)
    ⟨dualConeOfOp (liftDualFinDimHom N₁ N₁ (𝟙 N₁)),
      dualConeOfOp_liftDualFinDimHom_mem N₁ N₁ (𝟙 N₁)⟩).1) hEq
  simp only [phiTransform_apply_coe, Category.id_comp] at hy
  simpa only [liftDualFinDimHom_apply_mem] using congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦
    (φ : H →L[𝕜] H) n.1) (dualConeOfOp_injective hy)
/-- Every $\varphi : H(\tau^{P_{N_1}}, -) \to H(\tau^{P_{N_2}}, -)$ is uniquely $\varphi_T$. -/
theorem existsUnique_phiTransform {N₁ N₂ : FinDimSubspaceCat 𝕜 H}
    (φ : NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N₁)).mpr
        (isIdempotentElem_starProjSubalgebra N₁)) ⟶
      NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff (starProjSubalgebra N₂)).mpr
        (isIdempotentElem_starProjSubalgebra N₂))) :
    ∃! T : N₁ ⟶ N₂, φ = phiTransform T := by
  let τ₁ := dualConeOfOp (liftDualFinDimHom N₁ N₁ (𝟙 N₁))
  have hτ₁ := dualConeOfOp_liftDualFinDimHom_mem N₁ N₁ (𝟙 N₁)
  let δ := φ.app (dualSubspace N₁) ⟨τ₁, hτ₁⟩
  obtain ⟨T, hT⟩ := (mem_normalDual_tau_iff N₂ N₁).mp δ.2
  have hφ_eq : φ = phiTransform T := phi_hom_ext fun M A ↦ by
    let S := dualMapOfHom A
    have hnat : (φ.app (dualSubspace M) ((starProjObj N₁).toFunctor.map S ⟨τ₁, hτ₁⟩)).1 =
        ((starProjObj N₂).toFunctor.map S δ).1 :=
      congrArg (fun ψ : _ ⟶ _ ↦ (ψ ⟨τ₁, hτ₁⟩).1) (φ.naturality S)
    rw [phiTransform_apply_coe, show (⟨dualConeOfOp (liftDualFinDimHom M N₁ A),
        dualConeOfOp_liftDualFinDimHom_mem M N₁ A⟩ : (starProjObj N₁).carrier _) =
        (starProjObj N₁).toFunctor.map S ⟨τ₁, hτ₁⟩ from Subtype.ext <| by
          simpa only [Category.comp_id] using (normalDual_tau_map (N := N₁) A (𝟙 N₁)).symm,
      hnat, show δ = ⟨_, dualConeOfOp_liftDualFinDimHom_mem N₁ N₂ T⟩ from Subtype.ext hT]
    exact normalDual_tau_map (N := N₂) A T
  exact ⟨T, hφ_eq, fun T' hT' ↦ phiTransform_injective (hT'.symm.trans hφ_eq)⟩
end BoundedNormalDualSection

end Papers.arxiv_2606_17796

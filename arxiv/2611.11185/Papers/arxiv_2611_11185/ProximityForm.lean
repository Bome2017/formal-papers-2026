module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11185.Defs
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The Noetherian Form of `L`-Normed Groups

This module formalizes Section 2 of Dayaram, Janelidze, and Kerario's paper *On proximity
subgroups of groups* (`arXiv:2611.11185v1`), constructing the fibre-complete Noetherian form
`U_L : NGrp_L ⥤ Grp` of `L`-normed groups and establishing its interval, kernel/image,
normality/conormality, characteristic-norm, two-element-lattice, `C_2`, and nontriviality
properties.

## Main declarations

- `forgetNormedGrp_amnestic`, `normedGrpFunctorialForm`: amnesticity of `forgetNormedGrp L`.
- `directNorm`, `inverseNorm`, `gc_direct_inverse`, `proximitySubgroupForm`: the Galois
  connection `(f_!, f^*)` and resulting `SubgroupForm` on `GrpCat`.
- `charFiber`, `direct_inverse_of_surjective`, `inverse_direct_of_surjective`,
  `surjective_interval_orderIso`, `extendNormByTop`, `dir_subtype_eq_extendNormByTop`,
  `inverse_direct_of_subtype`, `direct_inverse_of_subtype`, `subtype_interval_orderIso`:
  characteristic norms `κ_A` and fibre interval identifications (`lem:intervals`).
- `proximityNoetherianForm`, `instIsFibreCompleteProximity`, `proximity_ker_eq`,
  `proximity_im_eq`, `proximity_isEmbedding_iff_injective`,
  `proximity_isProjection_iff_surjective`: fibre-complete Noetherian form for nontrivial `L`
  (`thm:nf`).
- `proximity_isNormal_iff`, `proximity_isConormal_iff`, `proximity_isConormal_of_isNormal`:
  characterizations of normal and conormal clusters (`cor:normalconormal`).
- `charFiber_iInf`, `charFiber_iSup`, `charFiber_inv`, `charFiber_dir`, `charFullOperator`,
  `charNoetherianFormMorphism`: full operator and Noetherian form morphism `S → U_L`
  (`prop:characteristic`).
- `two_formIso_subgroupForm`, `two_noetherianFormMorphism_iso`, `normFiber_c2_orderIso`,
  `not_isNormal_not_isConormal_c2`, `trivial_coeff_fails_factorization`: isomorphism `U_2 ≅ S`,
  `Norm_L(C_2) ≃o Lᵒᵈ`, non-conormal/non-normal norms on `C_2`, and nontriviality (`eq:C2`).

## Source correspondence

Corresponds to Section 2 (lines 243--398) of `paper.tex`
(`lem:bifibration`, `eq:characteristic`, `lem:intervals`, `thm:nf`, `cor:normalconormal`,
`prop:characteristic`, `eq:C2`).
-/

public section

namespace Papers.arxiv_2611_11185

open CategoryTheory

universe u w

/-! ### Bifibration and subgroup form of `L`-normed groups (`lem:bifibration`) -/

/-- The forgetful functor `forgetNormedGrp L : NormedGrpCat L ⥤ GrpCat` is amnestic. -/
theorem forgetNormedGrp_amnestic (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {X Y : NormedGrpCat.{u, w} L} (e : X ≅ Y)
    (h : (forgetNormedGrp L).obj X = (forgetNormedGrp L).obj Y)
    (he : (forgetNormedGrp L).map e.hom = eqToHom h) : X = Y := by
  rcases X with ⟨GX, ν⟩; rcases Y with ⟨GY, μ⟩
  rw [forgetNormedGrp_obj, forgetNormedGrp_obj] at h; subst h
  have h1 : e.hom.hom = 𝟙 GX := by
    simp only [forgetNormedGrp_map] at he; exact he.trans (by cases h; rfl)
  have h2 : e.inv.hom = 𝟙 GX := by
    have hinv := congrArg NormedGrpHom.hom e.inv_hom_id
    simp only [normedGrpCat_comp_hom, normedGrpCat_id_hom, h1, Category.comp_id] at hinv
    exact hinv
  have hnorm : ν = μ := by
    ext g
    exact le_antisymm (by simpa [h2] using e.inv.nonexpansive g)
      (by simpa [h1] using e.hom.nonexpansive g)
  subst hnorm; rfl

/-- The functorial form `U_L : NGrp_L ⥤ GrpCat` associated to `L`-normed groups. -/
@[expose] def normedGrpFunctorialForm (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    FunctorialForm.{u + 1, u, max (u + 1) w, u} GrpCat.{u} where
  Total := NormedGrpCat.{u, w} L
  functor := forgetNormedGrp L
  amnestic := forgetNormedGrp_amnestic L

/-- Direct image `f_! ν = c_H(r_f ν)` of an `L`-valued norm along `f : G ⟶ H` (`eq:direct`). -/
@[expose] noncomputable def directNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) (ν : NormFiber L G) : NormFiber L H :=
  ⟨normClosure (rawDirect f.hom ν.toNorm)⟩

lemma directNorm_toNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (ν : NormFiber L G) :
    (directNorm L f ν).toNorm = normClosure (rawDirect f.hom ν.toNorm) := rfl

/-- Inverse image `f^* μ = μ ∘ f` of an `L`-valued norm along `f : G ⟶ H`
(`lem:bifibration`). -/
@[expose] def inverseNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (μ : NormFiber L H) : NormFiber L G :=
  ⟨μ.toNorm.comap f.hom⟩

lemma inverseNorm_toNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (μ : NormFiber L H) :
    (inverseNorm L f μ).toNorm = μ.toNorm.comap f.hom := rfl

@[simp]
lemma inverseNorm_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (μ : NormFiber L H) (g : G) :
    (inverseNorm L f μ).toNorm g = μ.toNorm (f.hom g) := rfl

/-- Adjunction `f_! ν ⪯ μ ↔ ν ⪯ f^* μ` in the fibre order (`lem:bifibration`). -/
theorem gc_direct_inverse (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    GaloisConnection (directNorm L f) (inverseNorm L f) := by
  intro ν μ; rw [NormFiber.le_iff, NormFiber.le_iff]; constructor
  · intro h g
    have hle := (h (f.hom g)).trans (normClosure_le (rawDirect f.hom ν.toNorm) (f.hom g))
    rw [rawDirect_apply] at hle
    exact hle.trans (iInf₂_le (f := fun g' _ ↦ ν.toNorm g') g rfl)
  · intro h; refine le_normClosure fun h' ↦ ?_; rw [rawDirect_apply]
    refine le_iInf₂ fun g hg ↦ ?_; subst hg; exact h g

private lemma inverseNorm_id (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : GrpCat.{u}) (μ : NormFiber L G) : inverseNorm L (𝟙 G) μ = μ := by ext g; simp

private lemma inverseNorm_comp (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {G H I : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ I) (μ : NormFiber L I) :
    inverseNorm L (f ≫ g) μ = inverseNorm L f (inverseNorm L g μ) := by ext x; simp

/-- The subgroup form on `GrpCat` induced by `L`-valued group norms (`lem:bifibration`). -/
@[expose] noncomputable def proximitySubgroupForm (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] : SubgroupForm.{max u w} GrpCat.{u} where
  Sub G := NormFiber L G
  instLattice _ := inferInstance
  instBoundedOrder _ := inferInstance
  dir f := directNorm L f
  inv f := inverseNorm L f
  gc f := gc_direct_inverse L f
  dir_id G S := by
    have hgc : GaloisConnection (id : NormFiber L G → NormFiber L G) (inverseNorm L (𝟙 G)) :=
      fun A B ↦ by rw [inverseNorm_id]; rfl
    exact (gc_direct_inverse L (𝟙 G)).l_unique hgc (fun _ ↦ rfl)
  dir_comp f g S := by
    have hgc : GaloisConnection (directNorm L g ∘ directNorm L f) (inverseNorm L (f ≫ g)) :=
      fun A B ↦ by rw [inverseNorm_comp]; exact ((gc_direct_inverse L f).compose
        (gc_direct_inverse L g)) A B
    exact (gc_direct_inverse L (f ≫ g)).l_unique hgc (fun _ ↦ rfl)

@[simp]
lemma proximitySubgroupForm_sub (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (G : GrpCat.{u}) :
    (proximitySubgroupForm.{u, w} L).Sub G = NormFiber L G := rfl

@[simp]
lemma proximitySubgroupForm_dir (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) (ν : NormFiber L G) :
    (proximitySubgroupForm.{u, w} L).dir f ν = directNorm L f ν := rfl

@[simp]
lemma proximitySubgroupForm_inv (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) (μ : NormFiber L H) :
    (proximitySubgroupForm.{u, w} L).inv f μ = inverseNorm L f μ := rfl

private lemma directNorm_comp (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H I : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ I) (ν : NormFiber L G) :
    directNorm L (f ≫ g) ν = directNorm L g (directNorm L f ν) :=
  (proximitySubgroupForm L).dir_comp f g ν

/-! ### Characteristic norms and fibre intervals (`eq:characteristic`, `lem:intervals`) -/

/-- Characteristic norm `κ_A` in the fibre `NormFiber L G` (`eq:characteristic`). -/
@[expose] noncomputable def charFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (A : Subgroup G) : NormFiber L G :=
  ⟨charNorm L A⟩

lemma charFiber_toNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) :
    (charFiber L A).toNorm = charNorm L A := rfl

@[simp]
lemma charFiber_apply_mem (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) {g : G} (hg : g ∈ A) :
    (charFiber L A).toNorm g = 0 := charNorm_apply_mem A hg

@[simp]
lemma charFiber_apply_not_mem (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) {g : G} (hg : g ∉ A) :
    (charFiber L A).toNorm g = ⊤ := charNorm_apply_not_mem A hg

@[simp]
lemma charFiber_bot (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] : charFiber L (⊥ : Subgroup G) = ⊥ := rfl

@[simp]
lemma charFiber_top (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] : charFiber L (⊤ : Subgroup G) = ⊤ := rfl

lemma charFiber_mono (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] : Monotone (charFiber L (G := G)) := by
  intro A B hAB g
  by_cases hg : g ∈ A
  · rw [charFiber_apply_mem L A hg, charFiber_apply_mem L B (hAB hg)]
  · rw [charFiber_apply_not_mem L A hg]; exact le_top

lemma charFiber_le_iff (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    [Nontrivial L] {G : Type u} [Group G] (A B : Subgroup G) :
    charFiber L A ≤ charFiber L B ↔ A ≤ B := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ charFiber_mono L h⟩
  have hle : (charFiber L B).toNorm g ≤ (charFiber L A).toNorm g := h g
  rw [charFiber_apply_mem L A hg] at hle
  by_contra hgB
  rw [charFiber_apply_not_mem L B hgB, mcl_zero_eq_bot] at hle
  exact top_ne_bot (top_le_iff.mp hle).symm

/-- The zero set `{g : G | ν g = 0}` of any `L`-valued norm is a subgroup of `G`. -/
@[expose] def zeroSubgroup {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (ν : NormFiber L G) : Subgroup G where
  carrier := {g : G | ν.toNorm g = 0}
  one_mem' := ν.toNorm.map_one
  mul_mem' {a b} ha hb := le_antisymm
    ((ν.toNorm.map_mul_le a b).trans (by
      have ha' : ν.toNorm a = 0 := ha; have hb' : ν.toNorm b = 0 := hb; simp [ha', hb']))
    (mcl_zero_le _)
  inv_mem' {a} ha := by change ν.toNorm a⁻¹ = 0; rw [GroupNormVal.map_inv]; exact ha

@[simp]
lemma mem_zeroSubgroup {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (ν : NormFiber L G) (g : G) :
    g ∈ zeroSubgroup ν ↔ ν.toNorm g = 0 := Iff.rfl

private lemma charFiber_le_iff_le_zeroSubgroup {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (A : Subgroup G) (ν : NormFiber L G) :
    charFiber L A ≤ ν ↔ A ≤ zeroSubgroup ν := by
  refine ⟨fun h g hg ↦ ?_, fun h g ↦ ?_⟩
  · exact le_antisymm ((h g).trans_eq (charFiber_apply_mem L A hg)) (mcl_zero_le _)
  by_cases hg : g ∈ A
  · rw [charFiber_apply_mem L A hg, h hg]
  · rw [charFiber_apply_not_mem L A hg]; exact le_top

private lemma normClosure_toNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (η : GroupNormVal L G) : normClosure η = η :=
  le_antisymm (fun g ↦ normClosure_le η g) (le_normClosure fun _ ↦ le_rfl)

lemma charFiber_ker_le_inverseNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) (μ : NormFiber L H) :
    charFiber L f.hom.ker ≤ inverseNorm L f μ := by
  rw [charFiber_le_iff_le_zeroSubgroup]; intro g hg
  have hfg : f.hom g = 1 := hg
  change (inverseNorm L f μ).toNorm g = 0; rw [inverseNorm_apply, hfg, μ.toNorm.map_one]

/-- First identity of `lem:intervals (i)`: for surjective `p : G ⟶ H`, `p_! p^* = id`. -/
theorem direct_inverse_of_surjective (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H} (hp : Function.Surjective p.hom)
    (μ : NormFiber L H) : directNorm L p (inverseNorm L p μ) = μ := by
  apply le_antisymm ((gc_direct_inverse L p).l_u_le μ)
  intro h; obtain ⟨g, rfl⟩ := hp h; rw [directNorm_toNorm]
  refine (normClosure_le _ _).trans ?_; rw [rawDirect_apply]
  exact iInf₂_le (f := fun g' _ ↦ (inverseNorm L p μ).toNorm g') g rfl

/-- Second identity of `lem:intervals (i)`: for surjective `p : G ⟶ H`,
`p^* p_! ν = ν ⊔ κ_{ker p}`. -/
theorem inverse_direct_of_surjective (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H} (hp : Function.Surjective p.hom)
    (ν : NormFiber L G) : inverseNorm L p (directNorm L p ν) = ν ⊔ charFiber L p.hom.ker := by
  apply le_antisymm _ (sup_le ((gc_direct_inverse L p).le_u_l ν)
    (charFiber_ker_le_inverseNorm L p (directNorm L p ν)))
  let ξ : NormFiber L G := ν ⊔ charFiber L p.hom.ker
  have hker : ∀ n : G, p.hom n = 1 → ξ.toNorm n = 0 := fun n hn ↦
    ((charFiber_le_iff_le_zeroSubgroup p.hom.ker ξ).mp le_sup_right) hn
  have hconst : ∀ g₁ g₂ : G, p.hom g₁ = p.hom g₂ → ξ.toNorm g₁ = ξ.toNorm g₂ := by
    have hle : ∀ a b : G, p.hom a = p.hom b → ξ.toNorm b ≤ ξ.toNorm a := fun a b hab ↦ by
      calc ξ.toNorm b = ξ.toNorm (a * (a⁻¹ * b)) := by simp
        _ ≤ ξ.toNorm a + ξ.toNorm (a⁻¹ * b) := ξ.toNorm.map_mul_le a (a⁻¹ * b)
        _ = ξ.toNorm a := by rw [hker (a⁻¹ * b) (by simp [hab]), add_zero]
    exact fun g₁ g₂ h12 ↦ le_antisymm (hle g₂ g₁ h12.symm) (hle g₁ g₂ h12)
  let s : H → G := fun h ↦ Classical.choose (hp h)
  have hs : ∀ h : H, p.hom (s h) = h := fun h ↦ Classical.choose_spec (hp h)
  let μ : NormFiber L H := ⟨{
    toFun := fun h ↦ ξ.toNorm (s h)
    map_one' := by rw [hconst (s 1) 1 (by simp [hs]), ξ.toNorm.map_one]
    map_inv' := fun h ↦ by rw [hconst (s h⁻¹) (s h)⁻¹ (by simp [hs]), ξ.toNorm.map_inv]
    map_mul_le' := fun h₁ h₂ ↦ by
      rw [hconst (s (h₁ * h₂)) (s h₁ * s h₂) (by simp [hs])]
      exact ξ.toNorm.map_mul_le (s h₁) (s h₂) }⟩
  have hinv_eq : inverseNorm L p μ = ξ := by
    ext g; simp only [inverseNorm_apply, μ]; exact hconst (s (p.hom g)) g (hs (p.hom g))
  have hdir_le : directNorm L p ν ≤ μ := by rw [gc_direct_inverse, hinv_eq]; exact le_sup_left
  exact ((gc_direct_inverse L p).monotone_u hdir_le).trans_eq hinv_eq

/-- Order isomorphism `Norm_L(H) ≃o [κ_{ker p}, ⊤]` (`lem:intervals (i)`). -/
@[expose] noncomputable def surjective_interval_orderIso (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H}
    (hp : Function.Surjective p.hom) :
    NormFiber L H ≃o Set.Ici (charFiber L p.hom.ker) where
  toFun μ := ⟨inverseNorm L p μ, Set.mem_Ici.mpr (charFiber_ker_le_inverseNorm L p μ)⟩
  invFun ν := directNorm L p ν.1
  left_inv μ := direct_inverse_of_surjective L hp μ
  right_inv ν := Subtype.ext <| by
    dsimp only; rw [inverse_direct_of_surjective L hp ν.1, sup_eq_left.mpr ν.2]
  map_rel_iff' {μ₁ μ₂} := by
    change inverseNorm L p μ₁ ≤ inverseNorm L p μ₂ ↔ μ₁ ≤ μ₂
    refine ⟨fun h ↦ ?_, fun h ↦ (gc_direct_inverse L p).monotone_u h⟩
    have h' := (gc_direct_inverse L p).monotone_l h
    rwa [direct_inverse_of_surjective L hp, direct_inverse_of_surjective L hp] at h'

@[simp]
lemma surjective_interval_orderIso_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H} (hp : Function.Surjective p.hom)
    (μ : NormFiber L H) : (surjective_interval_orderIso L hp μ).1 = inverseNorm L p μ := rfl

@[simp]
lemma surjective_interval_orderIso_symm_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H} (hp : Function.Surjective p.hom)
    (ν : Set.Ici (charFiber L p.hom.ker)) :
    (surjective_interval_orderIso L hp).symm ν = directNorm L p ν.1 := rfl

/-- Extension of an `L`-valued norm on `A ≤ G` to `G` by `⊤` outside `A`
(`lem:intervals (ii)`). -/
@[expose] noncomputable def extendNormByTop (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (A : Subgroup G) (ν : GroupNormVal L A) :
    GroupNormVal L G where
  toFun g := by classical exact if hg : g ∈ A then ν ⟨g, hg⟩ else ⊤
  map_one' := by classical simp only [A.one_mem, ↓reduceDIte]; exact ν.map_one
  map_inv' g := by
    classical
    by_cases hg : g ∈ A
    · have hginv : g⁻¹ ∈ A := A.inv_mem hg
      simp only [hg, hginv, ↓reduceDIte]; exact ν.map_inv ⟨g, hg⟩
    · have hginv : g⁻¹ ∉ A := fun h ↦ hg (by simpa using A.inv_mem h)
      simp only [hg, hginv, ↓reduceDIte]
  map_mul_le' g h := by
    classical
    by_cases hg : g ∈ A <;> by_cases hh : h ∈ A
    · simp only [hg, hh, A.mul_mem hg hh, ↓reduceDIte]
      exact ν.map_mul_le ⟨g, hg⟩ ⟨h, hh⟩
    · simp only [hg, hh, ↓reduceDIte, mcl_add_top, le_top]
    · simp only [hg, hh, ↓reduceDIte, mcl_top_add, le_top]
    · simp only [hg, hh, ↓reduceDIte, mcl_add_top, le_top]

@[simp]
lemma extendNormByTop_apply_mem (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (A : Subgroup G) (ν : GroupNormVal L A)
    {g : G} (hg : g ∈ A) : extendNormByTop L A ν g = ν ⟨g, hg⟩ := by
  classical
  change (if h : g ∈ A then ν ⟨g, h⟩ else ⊤) = ν ⟨g, hg⟩; simp [hg]

@[simp]
lemma extendNormByTop_apply_not_mem (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (A : Subgroup G) (ν : GroupNormVal L A)
    {g : G} (hg : g ∉ A) : extendNormByTop L A ν g = ⊤ := by
  classical
  change (if h : g ∈ A then ν ⟨g, h⟩ else ⊤) = ⊤; simp [hg]

/-- Direct image along `A ↪ G` equals extension by `⊤` outside `A` (`lem:intervals (ii)`). -/
theorem dir_subtype_eq_extendNormByTop (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (ν : NormFiber L A) :
    directNorm L (GrpCat.ofHom A.subtype) ν = ⟨extendNormByTop L A ν.toNorm⟩ := by
  have hraw : rawDirect (GrpCat.ofHom A.subtype).hom ν.toNorm = extendNormByTop L A ν.toNorm := by
    funext g; rw [rawDirect_apply]
    by_cases hg : g ∈ A
    · rw [extendNormByTop_apply_mem L A ν.toNorm hg]
      refine le_antisymm (iInf₂_le (f := fun (x : A) _ ↦ ν.toNorm x) ⟨g, hg⟩ rfl)
        (le_iInf₂ fun (x : A) hx ↦ ?_)
      have hxeq : x = ⟨g, hg⟩ := Subtype.ext hx; rw [hxeq]
    · rw [extendNormByTop_apply_not_mem L A ν.toNorm hg]
      exact top_le_iff.mp (le_iInf₂ fun (x : A) hx ↦ absurd (hx ▸ x.2) hg)
  ext g; rw [directNorm_toNorm, hraw, normClosure_toNorm]

/-- First identity of `lem:intervals (ii)`: for subgroup inclusion `i : A ↪ G`, `i^* i_! = id`. -/
theorem inverse_direct_of_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (ν : NormFiber L A) :
    inverseNorm L (GrpCat.ofHom A.subtype) (directNorm L (GrpCat.ofHom A.subtype) ν) = ν := by
  ext x
  rw [inverseNorm_apply, dir_subtype_eq_extendNormByTop, NormFiber.toNorm_mk,
    GrpCat.hom_ofHom, Subgroup.coe_subtype, extendNormByTop_apply_mem L A ν.toNorm x.2]

/-- Second identity of `lem:intervals (ii)`: `i_! i^* μ = μ ⊓ κ_A`. -/
theorem direct_inverse_of_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (μ : NormFiber L G) :
    directNorm L (GrpCat.ofHom A.subtype) (inverseNorm L (GrpCat.ofHom A.subtype) μ) =
      μ ⊓ charFiber L A := by
  ext g
  rw [dir_subtype_eq_extendNormByTop, NormFiber.toNorm_mk, NormFiber.inf_apply]
  by_cases hg : g ∈ A
  · rw [extendNormByTop_apply_mem L A _ hg, inverseNorm_apply,
      charFiber_apply_mem L A hg, mcl_zero_eq_bot, sup_bot_eq]; rfl
  · rw [extendNormByTop_apply_not_mem L A _ hg, charFiber_apply_not_mem L A hg, sup_top_eq]

lemma dir_subtype_le_charFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (ν : NormFiber L A) :
    directNorm L (GrpCat.ofHom A.subtype) ν ≤ charFiber L A := by
  intro g; rw [dir_subtype_eq_extendNormByTop, NormFiber.toNorm_mk]
  by_cases hg : g ∈ A
  · rw [charFiber_apply_mem L A hg]; exact mcl_zero_le _
  · rw [extendNormByTop_apply_not_mem L A ν.toNorm hg]; exact le_top

/-- Order isomorphism `Norm_L(A) ≃o [⊥, κ_A]` (`lem:intervals (ii)`). -/
@[expose] noncomputable def subtype_interval_orderIso (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) :
    NormFiber L A ≃o Set.Iic (charFiber L A) where
  toFun ν := ⟨directNorm L (GrpCat.ofHom A.subtype) ν,
    Set.mem_Iic.mpr (dir_subtype_le_charFiber L A ν)⟩
  invFun μ := inverseNorm L (GrpCat.ofHom A.subtype) μ.1
  left_inv ν := inverse_direct_of_subtype L A ν
  right_inv μ := Subtype.ext <| by
    dsimp only; rw [direct_inverse_of_subtype L A μ.1, inf_eq_left.mpr μ.2]
  map_rel_iff' {ν₁ ν₂} := by
    change directNorm L (GrpCat.ofHom A.subtype) ν₁ ≤
      directNorm L (GrpCat.ofHom A.subtype) ν₂ ↔ ν₁ ≤ ν₂
    refine ⟨fun h ↦ ?_, fun h ↦ (gc_direct_inverse L (GrpCat.ofHom A.subtype)).monotone_l h⟩
    have h' := (gc_direct_inverse L (GrpCat.ofHom A.subtype)).monotone_u h
    rwa [inverse_direct_of_subtype, inverse_direct_of_subtype] at h'

@[simp]
lemma subtype_interval_orderIso_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (ν : NormFiber L A) :
    (subtype_interval_orderIso L A ν).1 = directNorm L (GrpCat.ofHom A.subtype) ν := rfl

@[simp]
lemma subtype_interval_orderIso_symm_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (μ : Set.Iic (charFiber L A)) :
    (subtype_interval_orderIso L A).symm μ = inverseNorm L (GrpCat.ofHom A.subtype) μ.1 := rfl

/-! ### Characteristic norm operations and functoriality (`prop:characteristic`, `thm:nf`) -/

/-- Characteristic norms preserve arbitrary meets in the fibre order (`prop:characteristic`). -/
theorem charFiber_iInf (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] {ι : Sort*} (A : ι → Subgroup G) :
    (⨅ i, charFiber L (A i)) = charFiber L (⨅ i, A i) := by
  ext g; rw [iInf, NormFiber.sInf_apply]
  by_cases hg : g ∈ ⨅ i, A i
  · rw [charFiber_apply_mem L (⨅ i, A i) hg, mcl_zero_eq_bot]
    refine le_antisymm (iSup₂_le ?_) bot_le
    rintro _ ⟨i, rfl⟩
    rw [charFiber_apply_mem L (A i) (Subgroup.mem_iInf.mp hg i), mcl_zero_eq_bot]
  · rw [charFiber_apply_not_mem L (⨅ i, A i) hg]
    have hnot : ∃ i, g ∉ A i := by
      by_contra hall; push Not at hall; exact hg (Subgroup.mem_iInf.mpr hall)
    obtain ⟨i, hi⟩ := hnot
    exact top_le_iff.mp ((charFiber_apply_not_mem L (A i) hi).symm.trans_le
      (le_iSup₂ (f := fun ν _ ↦ ν.toNorm g) (charFiber L (A i)) ⟨i, rfl⟩))

/-- Characteristic norms preserve binary meets in the fibre order (`eq:normaloperations`). -/
theorem charFiber_inf (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A B : Subgroup G) :
    charFiber L A ⊓ charFiber L B = charFiber L (A ⊓ B) := by
  ext g; rw [NormFiber.inf_apply]
  by_cases hgA : g ∈ A <;> by_cases hgB : g ∈ B
  · rw [charFiber_apply_mem L A hgA, charFiber_apply_mem L B hgB,
      charFiber_apply_mem L (A ⊓ B) ⟨hgA, hgB⟩, sup_idem]
  · rw [charFiber_apply_not_mem L B hgB,
      charFiber_apply_not_mem L (A ⊓ B) (fun h ↦ hgB h.2), sup_top_eq]
  · rw [charFiber_apply_not_mem L A hgA,
      charFiber_apply_not_mem L (A ⊓ B) (fun h ↦ hgA h.1), top_sup_eq]
  · rw [charFiber_apply_not_mem L A hgA,
      charFiber_apply_not_mem L (A ⊓ B) (fun h ↦ hgA h.1), top_sup_eq]

/-- Characteristic norms preserve arbitrary joins in the fibre order (`prop:characteristic`). -/
theorem charFiber_iSup (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] {ι : Sort*} (A : ι → Subgroup G) :
    (⨆ i, charFiber L (A i)) = charFiber L (⨆ i, A i) := by
  refine le_antisymm (iSup_le fun i ↦ charFiber_mono L (le_iSup A i)) ?_
  rw [charFiber_le_iff_le_zeroSubgroup]
  exact iSup_le fun i ↦
    (charFiber_le_iff_le_zeroSubgroup _ _).mp (le_iSup (fun j ↦ charFiber L (A j)) i)

/-- Characteristic norms preserve binary joins in the fibre order (`eq:normaloperations`). -/
theorem charFiber_sup (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A B : Subgroup G) :
    charFiber L A ⊔ charFiber L B = charFiber L (A ⊔ B) := by
  refine le_antisymm (sup_le (charFiber_mono L le_sup_left) (charFiber_mono L le_sup_right)) ?_
  rw [charFiber_le_iff_le_zeroSubgroup]
  exact sup_le ((charFiber_le_iff_le_zeroSubgroup _ _).mp le_sup_left)
    ((charFiber_le_iff_le_zeroSubgroup _ _).mp le_sup_right)

/-- Inverse image of a characteristic norm (`prop:characteristic`). -/
theorem charFiber_inv (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (B : Subgroup H) :
    inverseNorm L f (charFiber L B) = charFiber L (B.comap f.hom) := by
  ext g; rw [inverseNorm_apply]
  by_cases hg : f.hom g ∈ B
  · rw [charFiber_apply_mem L B hg, charFiber_apply_mem L (B.comap f.hom) hg]
  · rw [charFiber_apply_not_mem L B hg, charFiber_apply_not_mem L (B.comap f.hom) hg]

/-- Direct image of a characteristic norm (`prop:characteristic`). -/
theorem charFiber_dir (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (A : Subgroup G) :
    directNorm L f (charFiber L A) = charFiber L (A.map f.hom) := by
  apply le_antisymm
  · rw [gc_direct_inverse, charFiber_inv]
    exact charFiber_mono L (Subgroup.le_comap_map (f := f.hom) A)
  · rw [charFiber_le_iff_le_zeroSubgroup]; rintro _ ⟨a, ha, rfl⟩
    have hle := (gc_direct_inverse L f).le_u_l (charFiber L A)
    exact (mem_zeroSubgroup _ _).mpr
      (le_antisymm ((hle a).trans_eq (charFiber_apply_mem L A ha)) (mcl_zero_le _))

private lemma proximitySubgroupForm_im (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximitySubgroupForm.{u, w} L).im f = charFiber L f.hom.range := by
  change directNorm L f ⊤ = charFiber L f.hom.range
  rw [← charFiber_top L, charFiber_dir, MonoidHom.range_eq_map]

private lemma proximitySubgroupForm_ker (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximitySubgroupForm.{u, w} L).ker f = charFiber L f.hom.ker := by
  change inverseNorm L f ⊥ = charFiber L f.hom.ker
  rw [← charFiber_bot L, charFiber_inv]; rfl

private lemma proximity_isEmbeddingOf_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (A : Subgroup G) :
    (proximitySubgroupForm.{u, w} L).IsEmbeddingOf (GrpCat.ofHom A.subtype) (charFiber L A) := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · change (proximitySubgroupForm L).im (GrpCat.ofHom A.subtype) ≤ charFiber L A
    rw [proximitySubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype]; exact le_rfl
  · change (proximitySubgroupForm L).im f ≤ charFiber L A at hf
    rw [proximitySubgroupForm_im] at hf
    change charFiber L f.hom.range ≤ charFiber L A at hf; rw [charFiber_le_iff] at hf
    refine ⟨GrpCat.ofHom (f.hom.codRestrict A (fun x ↦ hf ⟨x, rfl⟩)), rfl, ?_⟩
    intro u hu; ext x; exact congrArg (fun k : U ⟶ G ↦ k x) hu

private lemma proximity_isProjectionOf_mk' (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (N : Subgroup G) [N.Normal] :
    (proximitySubgroupForm.{u, w} L).IsProjectionOf
      (GrpCat.ofHom (QuotientGroup.mk' N)) (charFiber L N) := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · change charFiber L N ≤ (proximitySubgroupForm L).ker (GrpCat.ofHom (QuotientGroup.mk' N))
    rw [proximitySubgroupForm_ker, GrpCat.hom_ofHom, QuotientGroup.ker_mk']
  · change charFiber L N ≤ (proximitySubgroupForm L).ker g at hg
    rw [proximitySubgroupForm_ker] at hg
    change charFiber L N ≤ charFiber L g.hom.ker at hg; rw [charFiber_le_iff] at hg
    refine ⟨GrpCat.ofHom (QuotientGroup.lift N g.hom (fun x hx ↦ hg hx)), rfl, ?_⟩
    intro v hv; apply GrpCat.hom_ext; apply MonoidHom.ext; intro q
    induction q using QuotientGroup.induction_on with
    | H x => exact congrArg (fun k : G ⟶ V ↦ k x) hv

/-! ### Theorem 2.5: `U_L` is a fibre-complete Noetherian form (`thm:nf`) -/

/-- For every nontrivial additive MCL `L`, `proximitySubgroupForm L` is a Noetherian form on
`GrpCat` (`thm:nf`). -/
@[expose] noncomputable def proximityNoetherianForm (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Nontrivial L] : NoetherianForm.{max u w} GrpCat.{u} :=
  NoetherianForm.mkOfSomeFactorization (proximitySubgroupForm.{u, w} L)
    (fun {G H} f B ↦ by
      let B' : NormFiber L H := B
      let p : G ⟶ GrpCat.of f.hom.range := GrpCat.ofHom f.hom.rangeRestrict
      let i : GrpCat.of f.hom.range ⟶ H := GrpCat.ofHom f.hom.range.subtype
      have hf : f = p ≫ i := by ext x; rfl
      change directNorm L f (inverseNorm L f B') = B' ⊓ (proximitySubgroupForm L).im f
      rw [proximitySubgroupForm_im]
      calc directNorm L f (inverseNorm L f B')
            = directNorm L (p ≫ i) (inverseNorm L (p ≫ i) B') := by conv_lhs => rw [hf]
        _ = directNorm L i (directNorm L p (inverseNorm L p (inverseNorm L i B'))) := by
          rw [directNorm_comp, inverseNorm_comp]
        _ = directNorm L i (inverseNorm L i B') := by
          rw [direct_inverse_of_surjective L f.hom.rangeRestrict_surjective]
        _ = B' ⊓ charFiber L f.hom.range := direct_inverse_of_subtype L f.hom.range B')
    (fun {G H} f A ↦ by
      let A' : NormFiber L G := A
      let p : G ⟶ GrpCat.of f.hom.range := GrpCat.ofHom f.hom.rangeRestrict
      let i : GrpCat.of f.hom.range ⟶ H := GrpCat.ofHom f.hom.range.subtype
      have hf : f = p ≫ i := by ext x; rfl
      have hker : p.hom.ker = f.hom.ker := by rw [GrpCat.hom_ofHom, MonoidHom.ker_rangeRestrict]
      change inverseNorm L f (directNorm L f A') = A' ⊔ (proximitySubgroupForm L).ker f
      rw [proximitySubgroupForm_ker]
      calc inverseNorm L f (directNorm L f A')
            = inverseNorm L (p ≫ i) (directNorm L (p ≫ i) A') := by conv_lhs => rw [hf]
        _ = inverseNorm L p (inverseNorm L i (directNorm L i (directNorm L p A'))) := by
          rw [inverseNorm_comp, directNorm_comp]
        _ = inverseNorm L p (directNorm L p A') := by rw [inverse_direct_of_subtype]
        _ = A' ⊔ charFiber L f.hom.ker := by
          rw [inverse_direct_of_surjective L f.hom.rangeRestrict_surjective, hker])
    (fun {G} {S} ⟨E, f, hf⟩ ↦ by
      let S' : NormFiber L G := S
      have hf' : S' = charFiber L f.hom.range := hf.trans (proximitySubgroupForm_im L f)
      change ∃ E ι, (proximitySubgroupForm L).IsEmbeddingOf ι S'
      rw [hf']; exact ⟨_, _, proximity_isEmbeddingOf_subtype L f.hom.range⟩)
    (fun {G} {S} ⟨H, f, hf⟩ ↦ by
      let S' : NormFiber L G := S
      have hf' : S' = charFiber L f.hom.ker := hf.trans (proximitySubgroupForm_ker L f)
      change ∃ Q π, (proximitySubgroupForm L).IsProjectionOf π S'
      rw [hf']; exact ⟨_, _, proximity_isProjectionOf_mk' L f.hom.ker⟩)
    (fun {G H} f ↦ by
      let h : GrpCat.of (G ⧸ f.hom.ker) ≅ GrpCat.of f.hom.range :=
        (QuotientGroup.quotientKerEquivRange f.hom).toGrpIso
      refine ⟨_, _, GrpCat.ofHom f.hom.range.subtype, GrpCat.ofHom (QuotientGroup.mk' f.hom.ker),
        h, ?_, ?_, by ext x; rfl⟩
      · simpa [proximitySubgroupForm_im] using proximity_isEmbeddingOf_subtype L f.hom.range
      · simpa [proximitySubgroupForm_ker] using proximity_isProjectionOf_mk' L f.hom.ker)
    (fun {G} {A B} ⟨H₁, f₁, h1⟩ ⟨H₂, f₂, h2⟩ ↦ by
      let A' : NormFiber L G := A; let B' : NormFiber L G := B
      have h1' : A' = charFiber L f₁.hom.ker := h1.trans (proximitySubgroupForm_ker L f₁)
      have h2' : B' = charFiber L f₂.hom.ker := h2.trans (proximitySubgroupForm_ker L f₂)
      refine ⟨GrpCat.of (G ⧸ (f₁.hom.ker ⊔ f₂.hom.ker)),
        GrpCat.ofHom (QuotientGroup.mk' (f₁.hom.ker ⊔ f₂.hom.ker)), ?_⟩
      change A' ⊔ B' = (proximitySubgroupForm L).ker _
      rw [h1', h2', charFiber_sup, proximitySubgroupForm_ker, GrpCat.hom_ofHom,
        QuotientGroup.ker_mk'])
    (fun {G} {A B} ⟨E₁, f₁, h1⟩ ⟨E₂, f₂, h2⟩ ↦ by
      let A' : NormFiber L G := A; let B' : NormFiber L G := B
      have h1' : A' = charFiber L f₁.hom.range := h1.trans (proximitySubgroupForm_im L f₁)
      have h2' : B' = charFiber L f₂.hom.range := h2.trans (proximitySubgroupForm_im L f₂)
      refine ⟨GrpCat.of ↥(f₁.hom.range ⊓ f₂.hom.range),
        GrpCat.ofHom (f₁.hom.range ⊓ f₂.hom.range).subtype, ?_⟩
      change A' ⊓ B' = (proximitySubgroupForm L).im _
      rw [h1', h2', charFiber_inf, proximitySubgroupForm_im, GrpCat.hom_ofHom,
        Subgroup.range_subtype])

lemma proximityNoetherianForm_toSubgroupForm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    (proximityNoetherianForm.{u, w} L).toSubgroupForm = proximitySubgroupForm.{u, w} L := rfl

/-- `proximityNoetherianForm L` is fibre-complete (`thm:nf`). -/
noncomputable instance instIsFibreCompleteProximity (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Nontrivial L] :
    IsFibreComplete (proximityNoetherianForm.{u, w} L) where
  sSup G s := @sSup (NormFiber L G) _ s
  sInf G s := @sInf (NormFiber L G) _ s
  le_sSup G _ _ ha := @le_sSup (NormFiber L G) _ _ _ ha
  sSup_le G _ _ ha := @sSup_le (NormFiber L G) _ _ _ ha
  sInf_le G _ _ ha := @sInf_le (NormFiber L G) _ _ _ ha
  le_sInf G _ _ ha := @le_sInf (NormFiber L G) _ _ _ ha

@[simp]
theorem proximity_ker_eq (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximityNoetherianForm.{u, w} L).ker f = charFiber L f.hom.ker :=
  proximitySubgroupForm_ker L f

@[simp]
theorem proximity_im_eq (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximityNoetherianForm.{u, w} L).im f = charFiber L f.hom.range :=
  proximitySubgroupForm_im L f

/-- Embeddings in `proximityNoetherianForm L` are injective homomorphisms (`thm:nf`). -/
theorem proximity_isEmbedding_iff_injective (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximityNoetherianForm.{u, w} L).IsEmbedding f ↔ Function.Injective f.hom := by
  rw [(proximityNoetherianForm L).isEmbedding_iff_ker_eq_bot f, proximity_ker_eq]
  change charFiber L f.hom.ker = (⊥ : NormFiber L G) ↔ Function.Injective f.hom
  rw [← charFiber_bot L, le_antisymm_iff, charFiber_le_iff, charFiber_le_iff, ← le_antisymm_iff,
    MonoidHom.ker_eq_bot_iff]

/-- Projections in `proximityNoetherianForm L` are surjective homomorphisms (`thm:nf`). -/
theorem proximity_isProjection_iff_surjective (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (proximityNoetherianForm.{u, w} L).IsProjection f ↔ Function.Surjective f.hom := by
  rw [(proximityNoetherianForm L).isProjection_iff_im_eq_top f, proximity_im_eq]
  change charFiber L f.hom.range = (⊤ : NormFiber L H) ↔ Function.Surjective f.hom
  rw [← charFiber_top L, le_antisymm_iff, charFiber_le_iff, charFiber_le_iff, ← le_antisymm_iff,
    MonoidHom.range_eq_top]

/-! ### Corollary 2.6: Normal and conormal clusters (`cor:normalconormal`) -/

/-- Normal clusters of `proximityNoetherianForm L` are characteristic norms `κ_N` of normal
subgroups `N ◁ G` (`cor:normalconormal`). -/
theorem proximity_isNormal_iff (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (ν : NormFiber L G) :
    (proximityNoetherianForm.{u, w} L).IsNormal ν ↔
      ∃ N : Subgroup G, N.Normal ∧ ν = charFiber L N := by
  constructor
  · rintro ⟨H, f, rfl⟩; exact ⟨f.hom.ker, inferInstance, proximity_ker_eq L f⟩
  · rintro ⟨N, hN, rfl⟩
    refine ⟨GrpCat.of (G ⧸ N), GrpCat.ofHom (QuotientGroup.mk' N), ?_⟩
    rw [proximity_ker_eq, GrpCat.hom_ofHom, QuotientGroup.ker_mk']

/-- Conormal clusters of `proximityNoetherianForm L` are characteristic norms `κ_A` of
subgroups `A ≤ G` (`cor:normalconormal`). -/
theorem proximity_isConormal_iff (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (ν : NormFiber L G) :
    (proximityNoetherianForm.{u, w} L).IsConormal ν ↔
      ∃ A : Subgroup G, ν = charFiber L A := by
  constructor
  · rintro ⟨E, f, rfl⟩; exact ⟨f.hom.range, proximity_im_eq L f⟩
  · rintro ⟨A, rfl⟩
    refine ⟨GrpCat.of A, GrpCat.ofHom A.subtype, ?_⟩
    rw [proximity_im_eq, GrpCat.hom_ofHom, Subgroup.range_subtype]

/-- Every normal cluster of `proximityNoetherianForm L` is conormal (`cor:normalconormal`). -/
theorem proximity_isConormal_of_isNormal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} {ν : NormFiber L G}
    (hν : (proximityNoetherianForm.{u, w} L).IsNormal ν) :
    (proximityNoetherianForm.{u, w} L).IsConormal ν := by
  obtain ⟨N, _, h⟩ := (proximity_isNormal_iff L ν).mp hν
  exact (proximity_isConormal_iff L ν).mpr ⟨N, h⟩

/-! ### Proposition 2.7: Full operator and Noetherian form morphism `S → U_L` -/

/-- The characteristic norm assignment `A ↦ κ_A` as a full operator `S → U_L`
(`prop:characteristic`). -/
@[expose] noncomputable def charFullOperator (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm
      (proximityNoetherianForm.{u, w} L).toSubgroupForm where
  mapObj _ A := charFiber L A
  map_rel {X Y} f {S T} h := by
    let S' : Subgroup X := S; let T' : Subgroup Y := T
    change S'.map f.hom ≤ T' at h
    change directNorm L f (charFiber L S') ≤ charFiber L T'
    rw [charFiber_dir]; exact charFiber_mono L h
  reflect_rel {X Y} f {S T} h := by
    let S' : Subgroup X := S; let T' : Subgroup Y := T
    change directNorm L f (charFiber L S') ≤ charFiber L T' at h
    rw [charFiber_dir, charFiber_le_iff] at h; exact h

@[simp]
lemma charFullOperator_mapObj (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] (G : GrpCat.{u}) (A : Subgroup G) :
    (charFullOperator.{u, w} L).mapObj G A = charFiber L A := rfl

/-- The characteristic norm assignment `A ↦ κ_A` as a morphism of Noetherian forms `S → U_L`
(`prop:characteristic`). -/
@[expose] noncomputable def charNoetherianFormMorphism (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Nontrivial L] :
    NoetherianFormMorphism GrpCat.noetherianForm.{u} (proximityNoetherianForm.{u, w} L) where
  mapObj _ :=
    { toFun := charFiber L
      map_sup' := fun A B ↦ (charFiber_sup L A B).symm
      map_inf' := fun A B ↦ (charFiber_inf L A B).symm
      map_top' := charFiber_top L
      map_bot' := charFiber_bot L }
  dir_map f A := (charFiber_dir L f A).symm
  inv_map f B := (charFiber_inv L f B).symm

@[simp]
lemma charNoetherianFormMorphism_mapObj (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] (G : GrpCat.{u}) (A : Subgroup G) :
    (charNoetherianFormMorphism.{u, w} L).mapObj G A = charFiber L A := rfl

/-! ### `U_2 ≅ S`, `Norm_L(C_2) ≃o Lᵒᵈ`, and nontriviality (`eq:C2`, L391--397) -/

private lemma twoMCL_eq_zero_or_top (a : twoMCL.{w}) : a = 0 ∨ a = ⊤ := by
  rcases a with ⟨⟨b⟩⟩; cases b <;> [left; right] <;> rfl

lemma charFiber_zeroSubgroup_twoMCL {G : Type u} [Group G] (ν : NormFiber twoMCL.{w} G) :
    charFiber twoMCL.{w} (zeroSubgroup ν) = ν := by
  ext g
  rcases twoMCL_eq_zero_or_top (ν.toNorm g) with h | h
  · rw [charFiber_apply_mem twoMCL.{w} (zeroSubgroup ν) h, h]
  · have hg : g ∉ zeroSubgroup ν := by
      rw [mem_zeroSubgroup, h, mcl_zero_eq_bot]; exact top_ne_bot
    rw [charFiber_apply_not_mem twoMCL.{w} (zeroSubgroup ν) hg, h]

lemma zeroSubgroup_charFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : Type u} [Group G] (A : Subgroup G) :
    zeroSubgroup (charFiber L A) = A := by
  ext g; rw [mem_zeroSubgroup]
  refine ⟨fun h ↦ ?_, fun hg ↦ charFiber_apply_mem L A hg⟩
  by_contra hg; rw [charFiber_apply_not_mem L A hg, mcl_zero_eq_bot] at h; exact top_ne_bot h

lemma zeroSubgroup_sup_eq {G : Type u} [Group G] (ν μ : NormFiber twoMCL.{w} G) :
    zeroSubgroup (ν ⊔ μ) = zeroSubgroup ν ⊔ zeroSubgroup μ := by
  rw [← zeroSubgroup_charFiber twoMCL.{w} (zeroSubgroup ν ⊔ zeroSubgroup μ),
    ← charFiber_sup, charFiber_zeroSubgroup_twoMCL, charFiber_zeroSubgroup_twoMCL]

lemma zeroSubgroup_inf_eq {G : Type u} [Group G] (ν μ : NormFiber twoMCL.{w} G) :
    zeroSubgroup (ν ⊓ μ) = zeroSubgroup ν ⊓ zeroSubgroup μ := by
  rw [← zeroSubgroup_charFiber twoMCL.{w} (zeroSubgroup ν ⊓ zeroSubgroup μ),
    ← charFiber_inf, charFiber_zeroSubgroup_twoMCL, charFiber_zeroSubgroup_twoMCL]

/-- Isomorphism of subgroup forms `U_2 ≅ S` (`eq:C2` context, L391). -/
noncomputable def two_formIso_subgroupForm :
    FormIso (proximityNoetherianForm.{u, u} twoMCL.{u}).toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm where
  hom :=
    { mapObj := fun _ ν ↦ zeroSubgroup ν
      map_rel := fun {X Y} f {ν μ} h ↦ by
        let ν' : NormFiber twoMCL.{u} X := ν; let μ' : NormFiber twoMCL.{u} Y := μ
        change directNorm twoMCL.{u} f ν' ≤ μ' at h
        change (zeroSubgroup ν').map f.hom ≤ zeroSubgroup μ'
        rw [← charFiber_le_iff twoMCL.{u}, ← charFiber_dir,
          charFiber_zeroSubgroup_twoMCL, charFiber_zeroSubgroup_twoMCL]
        exact h }
  inv := (charFullOperator.{u, u} twoMCL.{u}).toFormOperator
  hom_inv_id := by ext G ν; exact charFiber_zeroSubgroup_twoMCL ν
  inv_hom_id := by ext G A; exact zeroSubgroup_charFiber twoMCL.{u} A

/-- Inverse morphism of Noetherian forms `U_2 ⟶ S` (L391). -/
@[expose] noncomputable def twoToGrpMorphism :
    NoetherianFormMorphism (proximityNoetherianForm.{u, u} twoMCL.{u})
      GrpCat.noetherianForm.{u} where
  mapObj _ :=
    { toFun := zeroSubgroup
      map_sup' := fun ν μ ↦ zeroSubgroup_sup_eq ν μ
      map_inf' := fun ν μ ↦ zeroSubgroup_inf_eq ν μ
      map_top' := by
        change zeroSubgroup (⊤ : NormFiber twoMCL.{u} _) = ⊤
        rw [← charFiber_top twoMCL.{u}]; exact zeroSubgroup_charFiber twoMCL.{u} ⊤
      map_bot' := by
        change zeroSubgroup (⊥ : NormFiber twoMCL.{u} _) = ⊥
        rw [← charFiber_bot twoMCL.{u}]; exact zeroSubgroup_charFiber twoMCL.{u} ⊥ }
  dir_map f ν := by
    let ν' : NormFiber twoMCL.{u} _ := ν
    change zeroSubgroup (directNorm twoMCL.{u} f ν') = (zeroSubgroup ν').map f.hom
    conv_lhs => rw [← charFiber_zeroSubgroup_twoMCL ν', charFiber_dir]
    exact zeroSubgroup_charFiber twoMCL.{u} _
  inv_map f μ := by
    let μ' : NormFiber twoMCL.{u} _ := μ
    change zeroSubgroup (inverseNorm twoMCL.{u} f μ') = (zeroSubgroup μ').comap f.hom
    conv_lhs => rw [← charFiber_zeroSubgroup_twoMCL μ', charFiber_inv]
    exact zeroSubgroup_charFiber twoMCL.{u} _

/-- Isomorphism `U_2 ≅ S` in the category `NFCat GrpCat` of Noetherian forms (L391). -/
noncomputable def two_noetherianFormMorphism_iso :
    (⟨proximityNoetherianForm.{u, u} twoMCL.{u}⟩ : NFCat.{u + 1, u, u} GrpCat.{u}) ≅
      ⟨GrpCat.noetherianForm.{u}⟩ where
  hom := twoToGrpMorphism.{u}
  inv := charNoetherianFormMorphism.{u, u} twoMCL.{u}
  hom_inv_id := by
    apply NoetherianFormMorphism.ext; funext G; ext ν; exact charFiber_zeroSubgroup_twoMCL ν
  inv_hom_id := by
    apply NoetherianFormMorphism.ext; funext G; ext A; exact zeroSubgroup_charFiber twoMCL.{u} A

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma mul_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with h | h
  · left; exact congrArg Multiplicative.ofAdd h
  · right; exact congrArg Multiplicative.ofAdd h

private lemma mul_zmod2_one_ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 :=
  fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- The `L`-valued norm on `C_2 = Multiplicative (ZMod 2)` sending `1 ↦ 0` and `-1 ↦ a`. -/
@[expose] def c2Norm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a : L) : GroupNormVal L (Multiplicative (ZMod 2)) where
  toFun x := by classical exact if x = 1 then 0 else a
  map_one' := by classical simp
  map_inv' x := by classical simp only [inv_eq_one]
  map_mul_le' x y := by
    classical
    rcases mul_zmod2_cases x with rfl | rfl <;> rcases mul_zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · have hprod : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide
      simp [hprod, mcl_zero_le]

lemma c2Norm_one (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L] (a : L) :
    c2Norm L a 1 = 0 := (c2Norm L a).map_one

@[simp]
lemma c2Norm_gen (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L] (a : L) :
    c2Norm L a (Multiplicative.ofAdd (1 : ZMod 2)) = a := by
  classical
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (0 : L) else a) = a
  exact ite_eq_right_iff.mpr fun h ↦ absurd h mul_zmod2_one_ne

/-- Order isomorphism `Norm_L(C_2) ≃o Lᵒᵈ` (`eq:C2`). -/
@[expose] def normFiber_c2_orderIso (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] : NormFiber L (Multiplicative (ZMod 2)) ≃o Lᵒᵈ where
  toFun ν := OrderDual.toDual (ν.toNorm (Multiplicative.ofAdd (1 : ZMod 2)))
  invFun a := ⟨c2Norm L (OrderDual.ofDual a)⟩
  left_inv ν := by
    ext x; rcases mul_zmod2_cases x with rfl | rfl
    · simp
    · simp [c2Norm_gen]
  right_inv a := by dsimp only; rw [c2Norm_gen]; rfl
  map_rel_iff' {ν μ} := by
    change OrderDual.toDual (ν.toNorm (Multiplicative.ofAdd (1 : ZMod 2))) ≤
      OrderDual.toDual (μ.toNorm (Multiplicative.ofAdd (1 : ZMod 2))) ↔ ν ≤ μ
    rw [OrderDual.toDual_le_toDual, NormFiber.le_iff]
    refine ⟨fun h x ↦ ?_, fun h ↦ h (Multiplicative.ofAdd (1 : ZMod 2))⟩
    rcases mul_zmod2_cases x with rfl | rfl
    · simp
    · exact h

/-- Universe-lifted `L`-valued norm on `ULift (Multiplicative (ZMod 2))`. -/
@[expose] def c2UliftNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a : L) : GroupNormVal L (ULift.{u} (Multiplicative (ZMod 2))) where
  toFun x := c2Norm L a x.down
  map_one' := c2Norm_one L a
  map_inv' x := (c2Norm L a).map_inv x.down
  map_mul_le' x y := (c2Norm L a).map_mul_le x.down y.down

/-- Universe-lifted order isomorphism `Norm_L(ULift C_2) ≃o Lᵒᵈ` (`eq:C2`). -/
@[expose] def normFiber_c2_ulift_orderIso (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] : NormFiber L (ULift.{u} (Multiplicative (ZMod 2))) ≃o Lᵒᵈ where
  toFun ν := OrderDual.toDual (ν.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))))
  invFun a := ⟨c2UliftNorm L (OrderDual.ofDual a)⟩
  left_inv ν := by
    ext ⟨x⟩; rcases mul_zmod2_cases x with rfl | rfl
    · simp only [c2UliftNorm, c2Norm_one]; exact ν.toNorm.map_one.symm
    · simp only [c2UliftNorm, c2Norm_gen]; rfl
  right_inv a := by
    change OrderDual.toDual (c2Norm L (OrderDual.ofDual a) (Multiplicative.ofAdd (1 : ZMod 2))) = a
    rw [c2Norm_gen]; rfl
  map_rel_iff' {ν μ} := by
    change OrderDual.toDual (ν.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))) ≤
      OrderDual.toDual (μ.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))) ↔ ν ≤ μ
    rw [OrderDual.toDual_le_toDual, NormFiber.le_iff]
    refine ⟨fun h ⟨x⟩ ↦ ?_, fun h ↦ h (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))⟩
    rcases mul_zmod2_cases x with rfl | rfl
    · change μ.toNorm 1 ≤ ν.toNorm 1; rw [μ.toNorm.map_one, ν.toNorm.map_one]
    · exact h

/-- For `⊥ < a < ⊤` in `L`, the corresponding norm on `C_2` is neither normal nor conormal
in `proximityNoetherianForm L` (L396). -/
theorem not_isNormal_not_isConormal_c2 (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {a : L} (hbot : ⊥ < a) (htop : a < ⊤) :
    ¬ (proximityNoetherianForm.{0, w} L).IsNormal
        (G := GrpCat.of (Multiplicative (ZMod 2))) (NormFiber.mk (c2Norm L a)) ∧
      ¬ (proximityNoetherianForm.{0, w} L).IsConormal
        (G := GrpCat.of (Multiplicative (ZMod 2))) (NormFiber.mk (c2Norm L a)) := by
  have hnc : ¬ (proximityNoetherianForm.{0, w} L).IsConormal
      (G := GrpCat.of (Multiplicative (ZMod 2))) (NormFiber.mk (c2Norm L a)) := by
    intro hc
    obtain ⟨A, hA⟩ := (proximity_isConormal_iff L
      (G := GrpCat.of (Multiplicative (ZMod 2))) (NormFiber.mk (c2Norm L a))).mp hc
    have hval := congrArg (fun (η : NormFiber L (Multiplicative (ZMod 2))) ↦
      η.toNorm (Multiplicative.ofAdd (1 : ZMod 2))) hA
    simp only [c2Norm_gen] at hval
    by_cases hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ A
    · rw [charFiber_apply_mem L A hmem, mcl_zero_eq_bot] at hval; exact hbot.ne' hval
    · rw [charFiber_apply_not_mem L A hmem] at hval; exact htop.ne hval
  exact ⟨fun hn ↦ hnc (proximity_isConormal_of_isNormal L hn), hnc⟩

/-- If `L` is a subsingleton, every fibre of `proximitySubgroupForm L` is a subsingleton. -/
theorem proximitySubgroupForm_subsingleton_of_subsingleton (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Subsingleton L] (G : GrpCat.{u}) :
    Subsingleton ((proximitySubgroupForm.{u, w} L).Sub G) :=
  ⟨fun _ _ ↦ NormFiber.ext (GroupNormVal.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩

/-- Nontriviality is essential: no `NoetherianForm` on `GrpCat` can have all fibres
subsingletons, since factorization would force `C_2 ⟶ 1` to be an isomorphism (L397). -/
theorem trivial_coeff_fails_factorization :
    ∀ (F : NoetherianForm.{w} GrpCat.{u}), (∀ G, Subsingleton (F.Sub G)) → False := by
  intro F hsub
  let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
  let H : GrpCat.{u} := GrpCat.of PUnit.{u + 1}
  let f : G ⟶ H := GrpCat.ofHom (1 : G →* H)
  have hiso : IsIso f := (F.isIso_iff_ker_eq_bot_and_im_eq_top f).mpr
    ⟨(hsub G).elim _ _, (hsub H).elim _ _⟩
  let t : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 : f.hom t = f.hom 1 := Subsingleton.elim _ _
  have hinv := congrArg (fun (k : G ⟶ G) ↦ k.hom t) (IsIso.hom_inv_id f)
  have hinv1 := congrArg (fun (k : G ⟶ G) ↦ k.hom 1) (IsIso.hom_inv_id f)
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_id, MonoidHom.id_apply]
    at hinv hinv1
  rw [h1] at hinv
  exact mul_zmod2_one_ne (congrArg ULift.down (hinv.symm.trans hinv1))

/-- Consequently, when `Subsingleton L`, `proximitySubgroupForm L` cannot underlie any
`NoetherianForm` on `GrpCat` (L397). -/
theorem not_exists_noetherianForm_proximity_of_subsingleton (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Subsingleton L] :
    ¬ ∃ F : NoetherianForm.{max u w} GrpCat.{u},
      F.toSubgroupForm = proximitySubgroupForm.{u, w} L := by
  rintro ⟨F, hF⟩
  refine trivial_coeff_fails_factorization F fun G ↦ ?_
  have hsub := proximitySubgroupForm_subsingleton_of_subsingleton.{u, w} L G
  rw [← hF] at hsub; exact hsub

end Papers.arxiv_2611_11185

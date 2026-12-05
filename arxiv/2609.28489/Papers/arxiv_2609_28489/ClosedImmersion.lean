module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2609_28489.Centres
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-!
# Closed Immersions, Ideal Sheaves, and Effective Cartier Centres

Formalization of the six-way characterization of closed immersions (Stacks Project Tag 01QN) and
the bridges between Mathlib's `IdealSheafData` (with TauCeti's `IsEffectiveCartier`) and the
presented/quotiented centres `PreClos` and `Clos`, proved under standard Lean axioms.

## Main declarations

* `kerSections`, `kerSubmodule`, `kerSheaf`, `kerSheafIsoKer`: the kernel ideal sheaf
  `ker(i^#) ⊆ O_X` of an arbitrary morphism of schemes `i : Z ⟶ X` as an `O_X`-module, and its
  canonical isomorphism with `i.ker.sheaf` when `i` is a closed immersion.
* `closedImmersion_tfae`: six-way equivalence characterizing closed immersions of schemes.
* `affineOpensCover`, `specQuotientIsoPullback`, `specQuotientIsoPullback_hom_isOver`.
* `toPreClos`, `toClos`, `pullbackClos_toClos`.
* `PreClos.isClosedImmersion`, `PreClos.ker_comap_chart`, `PreClos.ker_ideal_chart`,
  `PreClos.mk_eq_toClos_ker`.
* `IsPrincipalNZDOn`, `exists_isPrincipalNZDOn_of_finite`, `affineOpensCoverOn`,
  `toPreClosOn`, `isCars_toClos_iff`, `isCars_pullback_toClos_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u w

/-! ### Characterization of closed immersions (Stacks Project Tag 01QN) -/

/-- Sections over an open `U ⊆ X` of the kernel ideal sheaf `ker(i^#) ⊆ O_X` of a morphism of
schemes `i : Z ⟶ X`. -/
def kerSections {X Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) : Ideal Γ(X, U) :=
  RingHom.ker (i.app U).hom

/-- A regular function over `U` lies in `kerSections i U` iff it restricts to zero on `i⁻¹(U)`. -/
theorem mem_kerSections_iff {X Z : Scheme.{u}} (i : Z ⟶ X) {U : X.Opens} {s : Γ(X, U)} :
    s ∈ kerSections i U ↔ i.app U s = 0 :=
  RingHom.mem_ker

theorem kerSubmodule_map {X Z : Scheme.{u}} (i : Z ⟶ X) {U V : X.Opens} (f : V ⟶ U)
    {s : Γ(X, U)} (hs : s ∈ kerSections i U) :
    X.presheaf.map f.op s ∈ kerSections i V := by
  rw [mem_kerSections_iff] at hs ⊢
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply, hs,
    map_zero]

theorem kerSubmodule_isSheaf {X Z : Scheme.{u}} (i : Z ⟶ X) {U : X.Opens} {s : Γ(X, U)}
    (hs : ∀ x ∈ U,
      ∃ (V : X.Opens) (f : V ⟶ U), x ∈ V ∧ X.presheaf.map f.op s ∈ kerSections i V) :
    s ∈ kerSections i U := by
  rw [mem_kerSections_iff]
  refine Z.IsSheaf.section_ext fun z hz ↦ ?_
  obtain ⟨V, f, hxV, hV⟩ := hs (i z) hz
  refine ⟨i ⁻¹ᵁ V, i.preimage_mono f.le, hxV, ?_⟩
  rw [mem_kerSections_iff] at hV
  rw [map_zero, ← hV, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    Scheme.Hom.naturality]
  rfl

/-- The kernel ideal sheaf `ker(i^#)` of `i : Z ⟶ X` as an `O_X`-submodule of `O_X`. -/
noncomputable def kerSubmodule {X Z : Scheme.{u}} (i : Z ⟶ X) :
    (SheafOfModules.unit X.ringCatSheaf).Submodule where
  obj U := kerSections i U.unop
  map f _ hs := kerSubmodule_map i f.unop hs
  isSheaf {U} s hs := kerSubmodule_isSheaf i fun x hx ↦ by
    obtain ⟨V, f, hf, hxV⟩ := hs x hx
    exact ⟨V, f, hxV, hf⟩

/-- The kernel ideal sheaf `ker(i^#) ⊆ O_X` of a morphism `i : Z ⟶ X` as an `O_X`-module. -/
noncomputable def kerSheaf {X Z : Scheme.{u}} (i : Z ⟶ X) : X.Modules :=
  (kerSubmodule i).toSheafOfModules

private noncomputable def kerSheafIsoKer {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    kerSheaf i ≅ i.ker.sheaf :=
  have _ : IsIso ((kerSubmodule i).lift i.ker.sheafι fun U s ↦ by
      have hs : Scheme.Modules.Hom.app i.ker.sheafι U.unop s ∈ i.ker.sections U.unop :=
        i.ker.sheafι_app_mem U.unop s
      exact (mem_kerSections_iff i).mpr ((Scheme.Hom.mem_ker_sections_iff i).mp hs)) :=
    SheafOfModules.Submodule.isIso_lift (kerSubmodule i) i.ker.sheafι
      (fun U s ↦ (mem_kerSections_iff i).mpr
        ((Scheme.Hom.mem_ker_sections_iff i).mp (i.ker.sheafι_app_mem U.unop s)))
      (fun U ↦ i.ker.sheafι_app_injective U.unop)
      (fun U s hs ↦ ⟨i.ker.sectionMk s ((Scheme.Hom.mem_ker_sections_iff i).mpr
        ((mem_kerSections_iff i).mp hs)), i.ker.sheafι_app_sectionMk s _⟩)
  (@asIso _ _ _ _ ((kerSubmodule i).lift i.ker.sheafι _) ‹_›).symm

private noncomputable def quotientRingEquivIso {R S : CommRingCat.{u}} (e : R ≅ S) (I : Ideal R) :
    CommRingCat.of (R ⧸ I) ≅ CommRingCat.of (S ⧸ I.map e.hom.hom) where
  hom := CommRingCat.ofHom (Ideal.quotientMap (I.map e.hom.hom) e.hom.hom Ideal.le_comap_map)
  inv := CommRingCat.ofHom (Ideal.quotientMap I e.inv.hom (by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
    change I ≤ I.comap (e.hom ≫ e.inv).hom
    simp))
  hom_inv_id := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp [CommRingCat.hom_comp, Ideal.quotientMap_mk]
  inv_hom_id := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp [CommRingCat.hom_comp, Ideal.quotientMap_mk]

private theorem quotientRingEquivIso_comp_mk {R S : CommRingCat.{u}} (e : R ≅ S) (I : Ideal R) :
    CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ (quotientRingEquivIso e I).hom =
      e.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.map e.hom.hom)) := by
  apply CommRingCat.hom_ext
  ext x
  simp [quotientRingEquivIso, Ideal.quotientMap_mk]

/-- Six-way equivalence characterizing closed immersions of schemes (Stacks Project Tag 01QN). -/
theorem closedImmersion_tfae {X Z : Scheme.{u}} (i : Z ⟶ X) :
    List.TFAE
      [ IsClosedImmersion i,
        ∀ U : X.affineOpens,
          ∃ (I : Ideal Γ(X, U))
            (e : Spec (.of (Γ(X, U) ⧸ I)) ≅ pullback i U.2.fromSpec),
            e.hom ≫ pullback.snd i U.2.fromSpec =
              Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)),
        ∃ (cov : Scheme.AffineOpenCover.{u} X)
          (I : ∀ j : cov.I₀, Ideal (cov.X j))
          (e : ∀ j, Spec (.of (cov.X j ⧸ I j)) ≅ pullback i (cov.f j)),
          ∀ j, (e j).hom ≫ pullback.snd i (cov.f j) =
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I j))),
        Topology.IsClosedEmbedding i ∧ SurjectiveOnStalks i,
        Topology.IsClosedEmbedding i ∧ SurjectiveOnStalks i ∧
          ∃ J : X.IdealSheafData, ∀ U : X.affineOpens, J.ideal U = RingHom.ker (i.app U).hom,
        Topology.IsClosedEmbedding i ∧ SurjectiveOnStalks i ∧
          Nonempty (SheafOfModules.LocalGeneratorsData.{u} (kerSheaf i)) ] := by
  tfae_have 1 ↔ 4 := by
    refine ⟨fun _ ↦ ⟨i.isClosedEmbedding, inferInstance⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    exact ⟨h₁⟩
  tfae_have 1 → 2 := by
    intro _ U
    have : IsClosedImmersion (pullback.snd i U.2.fromSpec) := inferInstance
    obtain ⟨I, e', he'⟩ := IsClosedImmersion.Spec_iff.mp this
    refine ⟨I, e'.symm, ?_⟩
    rw [Iso.symm_hom, he', Iso.inv_hom_id_assoc]
  tfae_have 2 → 3 := by
    intro h
    let cov := X.affineOpenCover
    have hspec : ∀ j : cov.I₀,
        ∃ (I : Ideal (cov.X j))
          (e : Spec (.of (cov.X j ⧸ I)) ≅ pullback i (cov.f j)),
          e.hom ≫ pullback.snd i (cov.f j) =
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      intro j
      let U : X.affineOpens := ⟨(cov.f j).opensRange, isAffineOpen_opensRange (cov.f j)⟩
      obtain ⟨I₀, e₀, he₀⟩ := h U
      let iso : Spec (cov.X j) ≅ Spec Γ(X, U) :=
        (cov.f j).isoOpensRange ≪≫ U.2.isoSpec
      have hiso : iso.hom ≫ U.2.fromSpec = cov.f j := by
        dsimp only [iso]
        rw [Iso.trans_hom, Category.assoc, U.2.isoSpec_hom_fromSpec]
        exact (cov.f j).isoOpensRange_hom_ι
      let rIso : Γ(X, U) ≅ cov.X j := (Spec.fullyFaithful.preimageIso iso).unop
      have hrIso : Spec.map rIso.hom = iso.hom :=
        Spec.fullyFaithful.map_preimage iso.hom
      have hisoInv : rIso.inv = (Spec.fullyFaithful.preimage iso.inv).unop := rfl
      have hspecInv : Spec.map rIso.inv = iso.inv := by
        simp [hisoInv]
      let qIso := quotientRingEquivIso rIso I₀
      let specQIso :
          Spec (.of (cov.X j ⧸ I₀.map rIso.hom.hom)) ≅ Spec (.of (Γ(X, U) ⧸ I₀)) :=
        Scheme.Spec.mapIso qIso.op
      let pbIso : pullback i U.2.fromSpec ≅ pullback i (cov.f j) :=
        { hom := pullback.map i U.2.fromSpec i (cov.f j) (𝟙 Z) iso.inv (𝟙 X)
            (by simp) (by simp [← hiso])
          inv := pullback.map i (cov.f j) i U.2.fromSpec (𝟙 Z) iso.hom (𝟙 X)
            (by simp) (by simp [hiso])
          hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
          inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
      refine ⟨I₀.map rIso.hom.hom, specQIso ≪≫ e₀ ≪≫ pbIso, ?_⟩
      simp only [Iso.trans_hom, Category.assoc]
      have hpb : pbIso.hom ≫ pullback.snd i (cov.f j) =
          pullback.snd i U.2.fromSpec ≫ iso.inv := by
        simp [pbIso]
      have hsq : specQIso.hom = Spec.map qIso.hom := rfl
      rw [hpb, reassoc_of% he₀, hsq, ← hspecInv, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      have hcomp : rIso.inv ≫ CommRingCat.ofHom (Ideal.Quotient.mk I₀) ≫ qIso.hom =
          CommRingCat.ofHom (Ideal.Quotient.mk (I₀.map rIso.hom.hom)) := by
        rw [quotientRingEquivIso_comp_mk, ← Category.assoc, rIso.inv_hom_id, Category.id_comp]
      simpa [Category.assoc] using hcomp
    choose I e he using hspec
    exact ⟨cov, I, e, he⟩
  tfae_have 3 → 1 := by
    rintro ⟨cov, I, e, he⟩
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) cov.openCover]
    intro j
    change IsClosedImmersion (pullback.snd i (cov.f j))
    rw [← (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion (e j).hom), he j]
    infer_instance
  tfae_have 1 → 5 := by
    intro hi
    have h4 : Topology.IsClosedEmbedding i ∧ SurjectiveOnStalks i :=
      ⟨i.isClosedEmbedding, inferInstance⟩
    have : QuasiCompact i := inferInstance
    exact ⟨h4.1, h4.2, i.ker, fun U ↦ i.ker_apply U⟩
  tfae_have 5 → 4 := fun h ↦ ⟨h.1, h.2.1⟩
  tfae_have 1 → 6 := by
    intro hi
    have h4 : Topology.IsClosedEmbedding i ∧ SurjectiveOnStalks i :=
      ⟨i.isClosedEmbedding, inferInstance⟩
    have hq : (kerSheaf i).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (kerSheafIsoKer i).symm
        i.ker.isQuasicoherent_sheaf
    obtain ⟨qd⟩ := hq.nonempty_quasicoherentData
    exact ⟨h4.1, h4.2, ⟨qd.localGeneratorsData⟩⟩
  tfae_have 6 → 4 := fun h ↦ ⟨h.1, h.2.1⟩
  tfae_finish

/-! ### From Mathlib ideal sheaves to `PreClos` and `Clos` -/

/-- The affine open cover of a scheme `X` indexed by all affine open subsets of `X`. -/
@[reducible]
noncomputable def affineOpensCover (X : Scheme.{u}) : Scheme.AffineOpenCover.{u} X where
  I₀ := X.affineOpens
  X U := Γ(X, U.1)
  f U := U.2.fromSpec
  idx x :=
    (TopologicalSpace.Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))).choose
  covers x := by
    let U :=
      (TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))).choose
    have hx : x ∈ U.1 :=
      (TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))).choose_spec
    change x ∈ Set.range U.2.fromSpec
    rw [IsAffineOpen.range_fromSpec U.2]
    exact hx
  map_prop U := U.2.isOpenImmersion_fromSpec

@[simp]
theorem affineOpensCover_I₀ (X : Scheme.{u}) :
    (affineOpensCover X).I₀ = X.affineOpens :=
  rfl

@[simp]
theorem affineOpensCover_X (X : Scheme.{u}) (U : X.affineOpens) :
    (affineOpensCover X).X U = Γ(X, U) :=
  rfl

@[simp]
theorem affineOpensCover_f (X : Scheme.{u}) (U : X.affineOpens) :
    (affineOpensCover X).f U = U.2.fromSpec :=
  rfl

/-- For an ideal sheaf `I` on `X` and an affine open `U`, `Spec (Γ(X, U) ⧸ I.ideal U)` is
canonically isomorphic to `I.subscheme ×_X Spec Γ(X, U)` over `Spec Γ(X, U)`. -/
noncomputable def specQuotientIsoPullback {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    Spec (.of (Γ(X, U) ⧸ I.ideal U)) ≅ pullback I.subschemeι U.2.fromSpec := by
  have hcomm :
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec =
        I.subschemeCover.f U ≫ I.subschemeι := by
    rw [I.subschemeCover_map_subschemeι U, I.glueDataObjι_ι U]
  have hker :
      I.subschemeι.ker.comap U.2.fromSpec =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))).ker := by
    rw [I.ker_subschemeι, I.comap_fromSpec_eq_ofIdealTop U.2, Scheme.Hom.ker_Spec_map,
      CommRingCat.hom_ofHom, Ideal.mk_ker]
    rfl
  exact (AlgebraicGeometry.isPullback_of_isClosedImmersion
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))) I.subschemeι
    (I.subschemeCover.f U) U.2.fromSpec hcomm hker).flip.isoPullback

/-- Compatibility of `specQuotientIsoPullback` with the projection to `Spec Γ(X, U)`. -/
@[simp, reassoc]
theorem specQuotientIsoPullback_hom_snd {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (specQuotientIsoPullback I U).hom ≫ pullback.snd I.subschemeι U.2.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) :=
  IsPullback.isoPullback_hom_snd _

/-- `specQuotientIsoPullback I U` is an isomorphism of `Spec Γ(X, U)`-schemes. -/
theorem specQuotientIsoPullback_hom_isOver {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    @Scheme.Hom.IsOver _ _ (specQuotientIsoPullback I U).hom (Spec Γ(X, U))
      inferInstance ⟨pullback.snd I.subschemeι U.2.fromSpec⟩ :=
  @HomIsOver.mk Scheme _ _ _ (specQuotientIsoPullback I U).hom (Spec Γ(X, U))
    inferInstance ⟨pullback.snd I.subschemeι U.2.fromSpec⟩
    (by
      change (specQuotientIsoPullback I U).hom ≫ pullback.snd I.subschemeι U.2.fromSpec =
        Spec (.of (Γ(X, U) ⧸ I.ideal U)) ↘ Spec Γ(X, U)
      rw [specQuotientIsoPullback_hom_snd]
      exact (AlgebraicGeometry.specOverSpec_over (R := Γ(X, U))
        (A := .of (Γ(X, U) ⧸ I.ideal U))).symm)

/-- The presented centre on `X` associated to an indexed family of ideal sheaves `I`. -/
noncomputable def toPreClos {X : Scheme.{u}} {ι : Type w}
    (I : ι → X.IdealSheafData) : PreClos.{u, w} X where
  indnumb := ι
  subscheme i := (I i).subscheme
  over i := ⟨(I i).subschemeι⟩
  cov := affineOpensCover X
  ideal i U := (I i).ideal U
  condiso i U := specQuotientIsoPullback (I i) U
  condover i U := ⟨by
    change (specQuotientIsoPullback (I i) U).hom ≫ pullback.snd (I i).subschemeι U.2.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((I i).ideal U)))
    exact specQuotientIsoPullback_hom_snd (I i) U⟩

@[simp]
theorem toPreClos_indnumb {X : Scheme.{u}} {ι : Type w} (I : ι → X.IdealSheafData) :
    (toPreClos I).indnumb = ι :=
  rfl

@[simp]
theorem toPreClos_subscheme {X : Scheme.{u}} {ι : Type w} (I : ι → X.IdealSheafData) (i : ι) :
    (toPreClos I).subscheme i = (I i).subscheme :=
  rfl

@[simp]
theorem toPreClos_cov {X : Scheme.{u}} {ι : Type w} (I : ι → X.IdealSheafData) :
    (toPreClos I).cov = affineOpensCover X :=
  rfl

@[simp]
theorem toPreClos_ideal {X : Scheme.{u}} {ι : Type w} (I : ι → X.IdealSheafData)
    (i : ι) (U : X.affineOpens) :
    (toPreClos I).ideal i U = (I i).ideal U :=
  rfl

/-- The centre on `X` associated to an indexed family of ideal sheaves `I`. -/
noncomputable def toClos {X : Scheme.{u}} {ι : Type w}
    (I : ι → X.IdealSheafData) : Clos.{u, w} X :=
  Quotient.mk (relSetoid X) (toPreClos I)

/-- Definitional unfolding of `toClos`. -/
theorem toClos_def {X : Scheme.{u}} {ι : Type w} (I : ι → X.IdealSheafData) :
    toClos I = Quotient.mk (relSetoid X) (toPreClos I) :=
  rfl

/-- Pulling back the centre associated to ideal sheaves `I` along `f : X' ⟶ X` agrees with
pulling back each ideal sheaf along `f`. -/
theorem pullbackClos_toClos {X' X : Scheme.{u}} (f : X' ⟶ X) {ι : Type w}
    (I : ι → X.IdealSheafData) :
    pullbackClos f (toClos I) = toClos (fun i ↦ (I i).comap f) := by
  rw [toClos_def, pullbackClos_mk, toClos_def]
  apply Quotient.sound
  refine ⟨⟨Equiv.refl ι, fun i ↦
    pullbackSymmetry ((I i).subschemeι) f ≪≫ ((I i).comapIso f).symm, fun i ↦ ⟨?_⟩⟩⟩
  change (pullbackSymmetry ((I i).subschemeι) f ≪≫ ((I i).comapIso f).symm).hom ≫
      ((I i).comap f).subschemeι =
    pullback.snd ((I i).subschemeι) f
  simp

/-! ### From `PreClos` to closed immersions and ideal sheaves -/

namespace PreClos

/-- Each component morphism `Z.subscheme i ↘ X` of a presented centre is a closed immersion. -/
theorem isClosedImmersion {X : Scheme.{u}} (Z : PreClos.{u, w} X) (i : Z.indnumb) :
    IsClosedImmersion (Z.subscheme i ↘ X) := by
  have h := (closedImmersion_tfae (Z.subscheme i ↘ X)).out 3 1
  exact h.mp ⟨Z.cov, Z.ideal i, Z.condiso i, fun γ ↦ Z.condiso_hom_comp_snd i γ⟩

/-- On each chart `Z.cov.f γ : Spec (Z.cov.X γ) ⟶ X`, pulling back the kernel ideal sheaf of
`Z.subscheme i ↘ X` yields `Z.ideal i γ` transported to `Spec (Z.cov.X γ)`. -/
theorem ker_comap_chart {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) :
    (Z.subscheme i ↘ X).ker.comap (Z.cov.f γ) =
      Scheme.IdealSheafData.ofIdealTop
        ((Z.ideal i γ).map (Scheme.ΓSpecIso (Z.cov.X γ)).inv.hom) := by
  have : IsClosedImmersion (Z.subscheme i ↘ X) := Z.isClosedImmersion i
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (Z.subscheme i ↘ X) (Z.cov.f γ),
    ← pullbackSymmetry_hom_comp_snd (Z.cov.f γ) (Z.subscheme i ↘ X),
    Scheme.Hom.ker_comp_of_isIso,
    ← Scheme.Hom.ker_comp_of_isIso (Z.condiso i γ).hom, Z.condiso_hom_comp_snd i γ,
    Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  rfl

/-- Evaluating `(Z.subscheme i ↘ X).ker.comap (Z.cov.f γ)` on global sections of
`Spec (Z.cov.X γ)` gives `(Z.ideal i γ).map (Scheme.ΓSpecIso (Z.cov.X γ)).inv.hom`. -/
theorem ker_comap_chart_ideal {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) :
    ((Z.subscheme i ↘ X).ker.comap (Z.cov.f γ)).ideal
        ⟨⊤, isAffineOpen_top (Spec (Z.cov.X γ))⟩ =
      (Z.ideal i γ).map (Scheme.ΓSpecIso (Z.cov.X γ)).inv.hom := by
  rw [Z.ker_comap_chart i γ]
  simp

private theorem γIsoTop_inv_eq_appLE {X : Scheme.{u}} {A : CommRingCat.{u}}
    (f : Spec A ⟶ X) [IsOpenImmersion f] :
    (IsOpenImmersion.ΓIsoTop f).inv =
      f.appLE f.opensRange ⊤ (le_of_eq f.preimage_opensRange.symm) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
    eqToIso.inv, Iso.symm_inv, Scheme.Hom.appIso_hom', Scheme.Hom.appLE]
  rw [f.naturality_assoc]
  simp only [← Functor.map_comp, ← op_comp, eqToHom_op]
  rfl

/-- On the affine open `(Z.cov.f γ).opensRange` of `X`, the kernel ideal sheaf of
`Z.subscheme i ↘ X` agrees with `Z.ideal i γ` transported along the canonical isomorphism
`Z.cov.X γ ≅ Γ(X, (Z.cov.f γ).opensRange)`. -/
theorem ker_ideal_chart {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) :
    (Z.subscheme i ↘ X).ker.ideal
        ⟨(Z.cov.f γ).opensRange, isAffineOpen_opensRange (Z.cov.f γ)⟩ =
      (Z.ideal i γ).map
        ((Scheme.ΓSpecIso (Z.cov.X γ)).inv ≫
          (IsOpenImmersion.ΓIsoTop (Z.cov.f γ)).hom).hom := by
  let f := Z.cov.f γ
  let U : X.affineOpens := ⟨f.opensRange, isAffineOpen_opensRange f⟩
  have h1 :
      ((Z.subscheme i ↘ X).ker.comap f).ideal ⟨⊤, isAffineOpen_top (Spec (Z.cov.X γ))⟩ =
        ((Z.subscheme i ↘ X).ker.ideal U).map (IsOpenImmersion.ΓIsoTop f).inv.hom := by
    rw [Scheme.IdealSheafData.ideal_comap_of_le _ f U
        ⟨⊤, isAffineOpen_top (Spec (Z.cov.X γ))⟩ (le_of_eq f.preimage_opensRange.symm),
      γIsoTop_inv_eq_appLE]
  rw [Z.ker_comap_chart_ideal i γ] at h1
  have h2 := congrArg (Ideal.map (IsOpenImmersion.ΓIsoTop f).hom.hom) h1.symm
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id] at h2
  exact h2

/-- Every presented centre is equivalent to the centre constructed from the kernel ideal
sheaves of its component closed immersions. -/
theorem mk_eq_toClos_ker {X : Scheme.{u}} (Z : PreClos.{u, w} X) :
    Quotient.mk (relSetoid X) Z = toClos (fun i ↦ (Z.subscheme i ↘ X).ker) := by
  have hi : ∀ i : Z.indnumb, IsClosedImmersion (Z.subscheme i ↘ X) := Z.isClosedImmersion
  rw [toClos_def]
  apply Quotient.sound
  refine ⟨⟨Equiv.refl Z.indnumb, fun i ↦ ?_, fun i ↦ ⟨?_⟩⟩⟩
  · have := hi i
    have hiso : IsIso (Z.subscheme i ↘ X).toImage :=
      IsClosedImmersion.isIso_of_ker_eq (Z.subscheme i ↘ X)
        ((Z.subscheme i ↘ X).ker.subschemeι) (Z.subscheme i ↘ X).toImage
        (Z.subscheme i ↘ X).toImage_imageι
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    exact @asIso _ _ _ _ (Z.subscheme i ↘ X).toImage hiso
  · exact (Z.subscheme i ↘ X).toImage_imageι

end PreClos

/-! ### Effective Cartier ideal sheaves and `IsCars` (`prop:cartier-mathlib`) -/

/-- An ideal sheaf `I` on `X` is generated by a non-zero-divisor on an affine open `U` if
there exists `g ∈ nonZeroDivisors Γ(X, U)` with `I.ideal U = Ideal.span {g}`. -/
def IsPrincipalNZDOn {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) : Prop :=
  ∃ g ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {g}

/-- Characterization of `IsPrincipalNZDOn`. -/
theorem isPrincipalNZDOn_iff {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    IsPrincipalNZDOn I U ↔ ∃ g ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {g} :=
  Iff.rfl

private theorem isSMulRegular_iff_mem_nonZeroDivisors {R : Type*} [CommRing R] {a : R} :
    IsSMulRegular R a ↔ a ∈ nonZeroDivisors R :=
  isLeftRegular_iff.symm.trans
    ((Commute.isRegular_iff (Commute.all a)).symm.trans isRegular_iff_mem_nonZeroDivisors)

/-- Equivalence between `IsPrincipalNZDOn` and generation by an `IsSMulRegular` element. -/
theorem isPrincipalNZDOn_iff_exists_isSMulRegular {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) :
    IsPrincipalNZDOn I U ↔
      ∃ a : Γ(X, U), IsSMulRegular Γ(X, U) a ∧ I.ideal U = Ideal.span {a} := by
  simp only [isPrincipalNZDOn_iff, isSMulRegular_iff_mem_nonZeroDivisors]

/-- Being generated by a non-zero-divisor is preserved under shrinking to a smaller affine
open. -/
theorem IsPrincipalNZDOn.mono {X : Scheme.{u}} {I : X.IdealSheafData}
    {U V : X.affineOpens} (hVU : V.1 ≤ U.1) (h : IsPrincipalNZDOn I U) :
    IsPrincipalNZDOn I V := by
  obtain ⟨g, hg, hUg⟩ := h
  have hreg : IsSMulRegular Γ(X, U) g := isSMulRegular_iff_mem_nonZeroDivisors.mpr hg
  refine ⟨X.presheaf.map (homOfLE hVU).op g,
    isSMulRegular_iff_mem_nonZeroDivisors.mp (U.2.isSMulRegular_map hVU hreg), ?_⟩
  rw [← I.map_ideal hVU, hUg, Ideal.map_span, Set.image_singleton]
  rfl

/-- Given a finite family of effective Cartier ideal sheaves on `T`, every point of `T` admits
an affine open neighbourhood on which every ideal sheaf in the family is generated by a
non-zero-divisor. -/
theorem exists_isPrincipalNZDOn_of_finite {T : Scheme.{u}} {ι : Type w} [Finite ι]
    (J : ι → T.IdealSheafData) (hJ : ∀ i, (J i).IsEffectiveCartier) (x : T) :
    ∃ U : T.affineOpens, x ∈ U.1 ∧ ∀ i, IsPrincipalNZDOn (J i) U := by
  classical
  have := Fintype.ofFinite ι
  have hfin :
      ∀ s : Finset ι, ∃ U : T.affineOpens, x ∈ U.1 ∧ ∀ i ∈ s, IsPrincipalNZDOn (J i) U := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact ⟨⟨U, hU⟩, hxU, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert i s _ ih =>
      obtain ⟨U, hxU, hU⟩ := ih
      obtain ⟨V, hVU, hxV, a, ha, hVa⟩ := (hJ i).exists_eq_span_singleton_le U.1 hxU
      refine ⟨V, hxV, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨a, isSMulRegular_iff_mem_nonZeroDivisors.mp ha, hVa⟩
      · exact (hU j hj).mono hVU
  obtain ⟨U, hxU, hU⟩ := hfin Finset.univ
  exact ⟨U, hxU, fun i ↦ hU i (Finset.mem_univ i)⟩

/-- An affine open cover of `T` built from a covering family `S` of affine opens. -/
@[reducible] noncomputable def affineOpensCoverOn {T : Scheme.{u}} (S : Set T.affineOpens)
    (hS : ∀ x : T, ∃ U ∈ S, x ∈ U.1) : Scheme.AffineOpenCover.{u} T where
  I₀ := S
  X U := Γ(T, U.1.1)
  f U := U.1.2.fromSpec
  idx x := ⟨(hS x).choose, (hS x).choose_spec.1⟩
  covers x := by
    let U := (hS x).choose
    have hx : x ∈ U.1 := (hS x).choose_spec.2
    change x ∈ Set.range U.2.fromSpec
    rw [IsAffineOpen.range_fromSpec U.2]
    exact hx
  map_prop U := U.1.2.isOpenImmersion_fromSpec

/-- Presentation of a family of ideal sheaves `J` on `T` using a covering family `S` of
affine opens. -/
noncomputable def toPreClosOn {T : Scheme.{u}} {ι : Type w}
    (J : ι → T.IdealSheafData) (S : Set T.affineOpens)
    (hS : ∀ x : T, ∃ U ∈ S, x ∈ U.1) : PreClos.{u, w} T where
  indnumb := ι
  subscheme i := (J i).subscheme
  over i := ⟨(J i).subschemeι⟩
  cov := affineOpensCoverOn S hS
  ideal i U := (J i).ideal U.1
  condiso i U := specQuotientIsoPullback (J i) U.1
  condover i U := ⟨by
    change (specQuotientIsoPullback (J i) U.1).hom ≫
        pullback.snd (J i).subschemeι U.1.2.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((J i).ideal U.1)))
    exact specQuotientIsoPullback_hom_snd (J i) U.1⟩

/-- The centre represented by `toPreClosOn J S hS` agrees with `toClos J`. -/
theorem toPreClosOn_mk_eq_toClos {T : Scheme.{u}} {ι : Type w}
    (J : ι → T.IdealSheafData) (S : Set T.affineOpens)
    (hS : ∀ x : T, ∃ U ∈ S, x ∈ U.1) :
    Quotient.mk (relSetoid T) (toPreClosOn J S hS) = toClos J := by
  rw [toClos_def]
  apply Quotient.sound
  refine ⟨⟨Equiv.refl ι, fun _ ↦ Iso.refl _, fun _ ↦ ⟨?_⟩⟩⟩
  change 𝟙 _ ≫ (J _).subschemeι = (J _).subschemeι
  rw [Category.id_comp]

/-- If every ideal sheaf `J i` is generated by a non-zero-divisor on every affine open in `S`,
then `toPreClosOn J S hS` is Cartier. -/
theorem isPreCars_toPreClosOn {T : Scheme.{u}} {ι : Type w}
    (J : ι → T.IdealSheafData) (S : Set T.affineOpens)
    (hS : ∀ x : T, ∃ U ∈ S, x ∈ U.1)
    (hNZD : ∀ (i : ι) (U : S), IsPrincipalNZDOn (J i) U.1) :
    IsPreCars (toPreClosOn J S hS) := by
  classical
  choose g hg_nzd hg_span using hNZD
  exact isPreCars_of_generators (toPreClosOn J S hS) g hg_nzd hg_span

private theorem mem_nonZeroDivisors_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {g : R} (hg : g ∈ nonZeroDivisors R) :
    e g ∈ nonZeroDivisors S := by
  refine isSMulRegular_iff_mem_nonZeroDivisors.mp ?_
  intro x y hxy
  apply e.symm.injective
  apply isSMulRegular_iff_mem_nonZeroDivisors.mpr hg
  apply e.injective
  simpa using hxy

/-- For a finite family of ideal sheaves `J` on `T`, the centre `toClos J` is Cartier if and
only if every `J i` is an effective Cartier ideal sheaf. -/
theorem isCars_toClos_iff {T : Scheme.{u}} {ι : Type w} [Finite ι]
    (J : ι → T.IdealSheafData) :
    IsCars (toClos J) ↔ ∀ i : ι, (J i).IsEffectiveCartier := by
  constructor
  · rintro ⟨⟨W, hW_cars, hW_eq⟩⟩ i
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
    intro x
    have hrel : rel W (toPreClos J) := Quotient.exact (hW_eq.trans (toClos_def J))
    obtain ⟨e⟩ := hrel
    let k := e.indnumbEquiv.symm i
    have hk : e.indnumbEquiv k = i := e.indnumbEquiv.apply_symm_apply i
    have hker : (W.subscheme k ↘ T).ker = J i := by
      rw [← e.subschemeIso_hom_over k, Scheme.Hom.ker_comp_of_isIso]
      change ((J (e.indnumbEquiv k)).subschemeι).ker = J i
      rw [Scheme.IdealSheafData.ker_subschemeι, hk]
    let γ := W.cov.idx x
    let U : T.affineOpens :=
      ⟨(W.cov.f γ).opensRange, isAffineOpen_opensRange (W.cov.f γ)⟩
    have hxU : x ∈ U.1 := W.cov.covers x
    obtain ⟨g, hg_nzd, hg_span⟩ := hW_cars.nonzerodiv k γ
    let φ : W.cov.X γ ≅ Γ(T, U) :=
      (Scheme.ΓSpecIso (W.cov.X γ)).symm ≪≫ IsOpenImmersion.ΓIsoTop (W.cov.f γ)
    refine ⟨U, hxU, φ.hom g, isSMulRegular_iff_mem_nonZeroDivisors.mpr ?_, ?_⟩
    · exact mem_nonZeroDivisors_map_ringEquiv φ.commRingCatIsoToRingEquiv hg_nzd
    · rw [← hker, W.ker_ideal_chart k γ, hg_span, Ideal.map_span, Set.image_singleton]
      rfl
  · intro hJ
    let S : Set T.affineOpens := { U : T.affineOpens | ∀ i, IsPrincipalNZDOn (J i) U }
    have hS : ∀ x : T, ∃ U ∈ S, x ∈ U.1 := by
      intro x
      obtain ⟨U, hxU, hU⟩ := exists_isPrincipalNZDOn_of_finite J hJ x
      exact ⟨U, hU, hxU⟩
    exact ⟨toPreClosOn J S hS,
      isPreCars_toPreClosOn J S hS fun i U ↦ U.2 i,
      toPreClosOn_mk_eq_toClos J S hS⟩

/-- For a finite family of ideal sheaves `I` on `X` and a morphism `f : T ⟶ X`, the pullback
centre `pullbackClos f (toClos I)` is Cartier if and only if every inverse image ideal sheaf
`(I i).comap f` is effective Cartier. -/
theorem isCars_pullback_toClos_iff {X T : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) (f : T ⟶ X) :
    IsCars (pullbackClos f (toClos I)) ↔ ∀ i : ι, ((I i).comap f).IsEffectiveCartier := by
  rw [pullbackClos_toClos, isCars_toClos_iff]

/-- A centre represented by a presented centre `Z` with finite index type is Cartier if and
only if the kernel ideal sheaf of each component `Z.subscheme i ↘ X` is effective Cartier. -/
theorem isCars_mk_iff {X : Scheme.{u}} (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    IsCars (Quotient.mk (relSetoid X) Z) ↔
      ∀ i : Z.indnumb, (Z.subscheme i ↘ X).ker.IsEffectiveCartier := by
  rw [Z.mk_eq_toClos_ker, isCars_toClos_iff]

end Papers.arxiv_2609_28489

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2609_06428.Normality

/-!
# Exact Sequences, Dinversion, Homological Self-Duality, and the Pure Snake Lemma

This module formalizes Sections 4, 6.1, 7.1 (pure configurations), and 9.1–9.2 of
Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):
coimage-to-image comparisons, exactness, dinversion, normality of null morphisms, normal chain
complexes and homology, pure configurations, homological self-duality, the Third Isomorphism
Property, exactness via homology, the Pure Snake Lemma, and foundational exactness/closure classes.

## Main declarations

- `twoCoimObj`, `twoCoim`, `twoImgObj`, `twoImg`, `coimToImg`, `normalCoim`,
  `isNormal1Cell_iff_isEquivalence_coimToImg`, `IsTwoExactPair`, `isTwoExactPair_tfae`,
  `isTwoExactPair_op_iff`, `IsTwoExactSeq`.
- `dinversion`, `isShortTwoExact_iff_isEssNull_dinversion`, `dinversionTwoCokerEquiv`,
  `dinversionTwoKerEquiv`, `IsEssNull.isNormal1Cell`, `NormalChainComplex`, `PureConfiguration`.
- `IsHomologicallySelfDual`, `isHomologicallySelfDual_tfae`,
  `isHomologicallySelfDual_tfae_thirdIso`, `exactness_via_homology_tfae`, `IsTwoDiExact`,
  `DinversionPreservesNormality`, `IsNormalTwoEpiClosed`, `IsNormalTwoMonoClosed`,
  `IsTwoGrandisHomological`.

## Source correspondence

- `\label{Normal Iff Comparison Iso}`: `twoCoimObj`, `twoCoim`, `twoImgObj`, `twoImg`, `coimToImg`,
  `coimToImgIso`, `coimToImg_unique`, `isNormal1Cell_iff_isEquivalence_coimToImg`, `normalCoim`,
  `normalCoimIso`.
- `\label{Exactness Self-Dual}`, `\label{Def:ExactSequence}`: `IsTwoExactPair`,
  `isTwoExactPair_iff`, `isTwoExactPair_tfae`, `IsTwoExactPair.comp_isEssNull`,
  `isTwoExactPair_op_iff`, `IsTwoExactSeq`.
- `\label{Def:Dinversion}`, `\label{P:NullDinversion}`, `\label{Cor Exact Null Dinversion}`,
  `\label{L:DinversionCoker}`, `\label{Rem Dinversion Coker}`: `dinversion`,
  `isShortTwoExact_iff_isEssNull_comp_ker_coker`, `isShortTwoExact_iff_isEssNull_dinversion`,
  `isTwoExactPair_iff_isEssNull_dinversion`, `dinversionCokerEquivOfIsTwoCokernel`,
  `dinversionKerEquivOfIsTwoKernel`, `dinversionTwoCokerEquiv`, `dinversionTwoKerEquiv`.
- `\label{P:NullNormal}`, `\label{Def:Homology}`, `\label{Rem Padding}`: `IsEssNull.isNormal1Cell`,
  `NormalChainComplex`, `NormalChainComplex.hcokerObj`, `NormalChainComplex.hkerObj`,
  `NormalChainComplex.hcokerEquivTwoCoimObj`, `NormalChainComplex.hkerEquivTwoImgObj`,
  `NormalChainComplex.homologyComparison`, `NormalChainComplex.ofComposablePair`.
- `\label{Def:PureConfiguration}`, `\label{Rem Pure Snake Cost}`, `\label{Def:HSD}`,
  `\label{Criteria HSD}`, `\label{Def:TotallyNormal}`, `\label{Third Iso}`,
  `\label{Exactness via Homology}`, `\label{Pure Snake Lemma}`: `PureConfiguration`,
  `PureConfiguration.isTwoKernel_f`, `PureConfiguration.isTwoCokernel_h`,
  `PureConfiguration.pureSnakeComparison`, `PureConfiguration.pureSnakeComparison_unique`,
  `IsHomologicallySelfDual`, `isHomologicallySelfDual_tfae`, `IsTotallyNormalMonoSeq`,
  `IsTotallyNormalEpiSeq`, `isHomologicallySelfDual_tfae_thirdIso`, `exactness_via_homology_tfae`,
  `PureConfiguration.isNormalTwoMono_f`, `PureConfiguration.isNormalTwoEpi_h`,
  `PureConfiguration.isEquivalence_pureSnakeComparison`,
  `PureConfiguration.isTwoExactPair_f_dinversion`, `PureConfiguration.isTwoExactPair_dinversion_h`.
- `\label{Def:DiExact}`, `\label{P:DiExactHSD}`, `\label{Rem Grandis}`, `\label{Def:DPN}`,
  `\label{P:DPNPlace}`, `\label{Def:NEC}`, `\label{P:TwoSites}`: `IsTwoDiExact`,
  `IsTwoDiExact.isNormal1Cell_dinversion`, `IsTwoDiExact.instIsHomologicallySelfDual`,
  `DinversionPreservesNormality`, `IsTwoDiExact.dinversionPreservesNormality`,
  `DinversionPreservesNormality.isHomologicallySelfDual`,
  `isNormal1Cell_twoKer_comp_iff_comp_twoCoim`, `IsNormalTwoEpiClosed`, `IsNormalTwoMonoClosed`,
  `IsTwoGrandisHomological`, `isTwoGrandisHomological_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite

universe w v u

/-! ### 1. Epi-Mono Reflection and General Strong-Bizero Results -/

section EpiMonoReflection

variable {B : Type u} [Bicategory.{w, v} B]

/-- Left-whiskering by a 2-epimorphism and right-whiskering by a 2-monomorphism is bijective. -/
theorem existsUnique_hom_of_epi_mono {A P I C : B} {e : A ⟶ P} {m : I ⟶ C} (he : IsTwoEpi e)
    (hm : IsTwoMono m) {u v : P ⟶ I} (lam : e ≫ u ≫ m ⟶ e ≫ v ≫ m) :
    ∃! μ : u ⟶ v, e ◁ (μ ▷ m) = lam := by
  obtain ⟨ν, hν, hνu⟩ := (isTwoEpi_iff e).1 he lam; obtain ⟨μ, hμ, hμu⟩ := (isTwoMono_iff m).1 hm ν
  refine ⟨μ, ?_, fun μ' hμ' ↦ hμu μ' (hνu (μ' ▷ m) hμ')⟩; dsimp only; rw [hμ, hν]
/-- Reflect `φ : e ≫ u ≫ m ≅ e ≫ v ≫ m` across a 2-epimorphism `e` and a 2-monomorphism `m`. -/
noncomputable def isoOfEpiMono {A P I C : B} {e : A ⟶ P} {m : I ⟶ C} (he : IsTwoEpi e)
    (hm : IsTwoMono m) {u v : P ⟶ I} (φ : e ≫ u ≫ m ≅ e ≫ v ≫ m) : u ≅ v :=
  hm.isoOfCompIso (he.isoOfCompIso φ)
@[simp, grind =]
theorem isoOfEpiMono_hom_whisker {A P I C : B} {e : A ⟶ P} {m : I ⟶ C} (he : IsTwoEpi e)
    (hm : IsTwoMono m) {u v : P ⟶ I} (φ : e ≫ u ≫ m ≅ e ≫ v ≫ m) :
    e ◁ ((isoOfEpiMono he hm φ).hom ▷ m) = φ.hom := by simp [isoOfEpiMono]
/-- Uniqueness of 2-isomorphisms filling `e ≫ j ≫ m ≅ w` for 2-epimorphic `e` and 2-monic `m`. -/
theorem existsUnique_iso_of_epi_mono {A P I C : B} {e : A ⟶ P} {m : I ⟶ C} {w : A ⟶ C}
    (he : IsTwoEpi e) (hm : IsTwoMono m) {j₁ j₂ : P ⟶ I}
    (φ₁ : e ≫ j₁ ≫ m ≅ w) (φ₂ : e ≫ j₂ ≫ m ≅ w) :
    ∃! α : j₁ ≅ j₂, whiskerLeftIso e (whiskerRightIso α m) ≪≫ φ₂ = φ₁ := by
  refine ⟨isoOfEpiMono he hm (φ₁ ≪≫ φ₂.symm), Iso.ext (by simp), fun α hα ↦ Iso.ext ?_⟩
  have h1 := congrArg Iso.hom hα
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h1
  have hhom : e ◁ (α.hom ▷ m) = (φ₁ ≪≫ φ₂.symm).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]; rw [← h1, Category.assoc, φ₂.hom_inv_id, comp_id]
  exact (existsUnique_hom_of_epi_mono he hm (φ₁ ≪≫ φ₂.symm).hom).unique hhom
    (isoOfEpiMono_hom_whisker he hm (φ₁ ≪≫ φ₂.symm))

end EpiMonoReflection

section StrongBizeroGeneral

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- Precomposing a 2-kernel `k` of `f` with an internal equivalence `u` yields a 2-kernel of `f`. -/
theorem IsTwoKernel.of_equiv_left {K' K A C : B} {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ C}
    (hk : IsTwoKernel k f) (u : K' ⟶ K) [IsEquivalence u] (α : k' ≅ u ≫ k) : IsTwoKernel k' f := by
  let eu := IsEquivalence.asEquivalence u
  refine (isTwoKernel_iff k' f).2
    ⟨(hk.comp_isEssNull.comp_left u).of_iso ((α_ u k f).symm ≪≫ whiskerRightIso α.symm f),
     fun Z z hz ↦ ?_, ((IsEquivalence.isTwoMono u).comp hk.isTwoMono).of_iso α.symm⟩
  obtain ⟨v, ⟨β⟩⟩ := hk.exists_factor z hz
  exact ⟨v ≫ eu.inv, ⟨β ≪≫ whiskerRightIso ((ρ_ v).symm ≪≫ whiskerLeftIso v eu.counit.symm ≪≫
    (α_ v eu.inv u).symm) k ≪≫ α_ (v ≫ eu.inv) u k ≪≫ whiskerLeftIso (v ≫ eu.inv) α.symm⟩⟩
/-- Postcomposing a 2-cokernel `q` of `f` with an equivalence `v` yields a 2-cokernel of `f`. -/
theorem IsTwoCokernel.of_equiv_right {A C Q Q' : B} {f : A ⟶ C} {q : C ⟶ Q} {q' : C ⟶ Q'}
    (hq : IsTwoCokernel f q) (v : Q ⟶ Q') [IsEquivalence v] (α : q' ≅ q ≫ v) :
    IsTwoCokernel f q' := by
  have : IsEquivalence v.op := (isEquivalence_op_iff v).2 inferInstance
  exact (isTwoKernel_op_iff q' f).1 (((isTwoKernel_op_iff q f).2 hq).of_equiv_left v.op α.op2)
/-- Promote two 2-kernels of the same 1-morphism to an internal equivalence `K ≌ K'`. -/
noncomputable def IsTwoKernel.equivOfIsTwoKernel {K K' A C : B} {k : K ⟶ A} {k' : K' ⟶ A}
    {f : A ⟶ C} (hk : IsTwoKernel k f) (hk' : IsTwoKernel k' f) : K ≌ K' :=
  @IsEquivalence.asEquivalence _ _ _ _ _ (Classical.choose_spec (hk.exists_equivalence hk')).1
/-- Promote two 2-cokernels of the same 1-morphism to an internal equivalence `Q ≌ Q'`. -/
noncomputable def IsTwoCokernel.equivOfIsTwoCokernel {A C Q Q' : B} {f : A ⟶ C} {q : C ⟶ Q}
    {q' : C ⟶ Q'} (hq : IsTwoCokernel f q) (hq' : IsTwoCokernel f q') : Q ≌ Q' :=
  @IsEquivalence.asEquivalence _ _ _ _ _ (Classical.choose_spec (hq.exists_equivalence hq')).1
private lemma exists_equiv_comp_of_ker_coker {K₁ K₂ X Q₁ Q₂ D E : B} {k₁ : K₁ ⟶ X} {k₂ : K₂ ⟶ X}
    {g : X ⟶ D} {f : E ⟶ X} {q₁ : X ⟶ Q₁} {q₂ : X ⟶ Q₂} (hk₁ : IsTwoKernel k₁ g)
    (hk₂ : IsTwoKernel k₂ g) (hq₁ : IsTwoCokernel f q₁) (hq₂ : IsTwoCokernel f q₂) :
    ∃ (u : K₁ ⟶ K₂) (v : Q₂ ⟶ Q₁),
      IsEquivalence u ∧ IsEquivalence v ∧ Nonempty (k₁ ≫ q₁ ≅ u ≫ (k₂ ≫ q₂) ≫ v) := by
  obtain ⟨u, hu, ⟨αu⟩⟩ := hk₁.exists_equivalence hk₂
  obtain ⟨v, hv, ⟨αv⟩⟩ := hq₂.exists_equivalence hq₁
  exact ⟨u, v, hu, hv, ⟨whiskerRightIso αu q₁ ≪≫ whiskerLeftIso (u ≫ k₂) αv ≪≫
    α_ u k₂ (q₂ ≫ v) ≪≫ whiskerLeftIso u (α_ k₂ q₂ v).symm⟩⟩
private lemma isNormal1Cell_comp_iff_of_ker_coker {K₁ K₂ X Q₁ Q₂ D E : B} {k₁ : K₁ ⟶ X}
    {k₂ : K₂ ⟶ X} {g : X ⟶ D} {f : E ⟶ X} {q₁ : X ⟶ Q₁} {q₂ : X ⟶ Q₂} (hk₁ : IsTwoKernel k₁ g)
    (hk₂ : IsTwoKernel k₂ g) (hq₁ : IsTwoCokernel f q₁) (hq₂ : IsTwoCokernel f q₂) :
    IsNormal1Cell (k₁ ≫ q₁) ↔ IsNormal1Cell (k₂ ≫ q₂) := by
  obtain ⟨u, v, hu, hv, ⟨hiso⟩⟩ := exists_equiv_comp_of_ker_coker hk₁ hk₂ hq₁ hq₂
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  exact isNormal1Cell_iff_comp_equiv u v hiso
/-- General factorisation form of exactness without 2-z-exactness. -/
theorem exactness_factorisation_tfae {A If C Ig D : B} {f : A ⟶ C} {g : C ⟶ D} {ef : A ⟶ If}
    {mf : If ⟶ C} (hef : IsNormalTwoEpi ef) (hmf : IsNormalTwoMono mf) (αf : f ≅ ef ≫ mf)
    {eg : C ⟶ Ig} {mg : Ig ⟶ D} (heg : IsNormalTwoEpi eg) (hmg : IsNormalTwoMono mg)
    (αg : g ≅ eg ≫ mg) :
    List.TFAE [IsTwoKernel mf g, IsTwoCokernel f eg, IsShortTwoExact mf eg] := by
  tfae_have 1 ↔ 3 := by
    rw [isTwoKernel_iff_of_comp_isTwoMono mf αg hmg.isTwoMono, isShortTwoExact_iff]
    exact ⟨fun hk ↦ heg.isShortTwoExact_of_isTwoKernel hk, fun h ↦ h.1⟩
  tfae_have 2 ↔ 3 := by
    rw [isTwoCokernel_iff_of_comp_isTwoEpi eg αf hef.isTwoEpi, isShortTwoExact_iff]
    exact ⟨fun hq ↦ hmf.isShortTwoExact_of_isTwoCokernel hq, fun h ↦ h.2⟩
  tfae_finish
/-- General 2-categorical characterization of short 2-exactness via nullity of the dinversion. -/
theorem isShortTwoExact_iff_isEssNull_comp_ker_coker {K X R N C : B} {m : K ⟶ X} {e : X ⟶ R}
    {k : N ⟶ X} {q : X ⟶ C} (hm : IsNormalTwoMono m) (he : IsNormalTwoEpi e)
    (hme : IsEssNull (m ≫ e)) (hk : IsTwoKernel k e) (hq : IsTwoCokernel m q) :
    IsShortTwoExact m e ↔ IsEssNull (k ≫ q) := by
  refine ⟨fun hse ↦ ?_, fun hkq ↦ ?_⟩
  · obtain ⟨u, ⟨α⟩⟩ := hse.1.exists_factor k hk.comp_isEssNull
    exact (hq.comp_isEssNull.comp_left u).of_iso ((α_ u m q).symm ≪≫ whiskerRightIso α.symm q)
  · refine he.isShortTwoExact_of_isTwoKernel
      ((isTwoKernel_iff m e).2 ⟨hme, fun Z t hte ↦ ?_, hm.isTwoMono⟩)
    obtain ⟨u, ⟨α⟩⟩ := hk.exists_factor t hte
    exact (hm.isTwoKernel_of_isTwoCokernel hq).exists_factor t
      ((hkq.comp_left u).of_iso ((α_ u k q).symm ≪≫ whiskerRightIso α.symm q))
/-- Auxiliary comparison step between 2-cokernels of `m ≫ e` and `k ≫ q`. -/
noncomputable def dinversionCokerStep {K X R N C Q₁ Q₂ : B} {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X}
    {q : X ⟶ C} {q₁ : R ⟶ Q₁} {q₂ : C ⟶ Q₂} (hq : IsTwoCokernel m q) (he : IsTwoCokernel k e)
    (hq₁ : IsTwoCokernel (m ≫ e) q₁) (hq₂ : IsTwoCokernel (k ≫ q) q₂) :
    Σ' (x : Q₂ ⟶ Q₁), q ≫ q₂ ≫ x ≅ e ≫ q₁ :=
  let hm_eq₁ := hq₁.comp_isEssNull.of_iso (α_ m e q₁)
  let α₁ := (Classical.choose_spec (hq.exists_factor (e ≫ q₁) hm_eq₁)).some
  let hk_qq₁' := (he.comp_isEssNull.comp_right q₁).of_iso
    (α_ k e q₁ ≪≫ whiskerLeftIso k α₁ ≪≫ (α_ k q _).symm)
  ⟨Classical.choose (hq₂.exists_factor _ hk_qq₁'),
    whiskerLeftIso q (Classical.choose_spec (hq₂.exists_factor _ hk_qq₁')).some.symm ≪≫ α₁.symm⟩
/-- Minimal-hypothesis 2-cokernel invariance under dinversion (`Q₁ ≌ Q₂`). -/
noncomputable def dinversionCokerEquivOfIsTwoCokernel {K X R N C Q₁ Q₂ : B} {m : K ⟶ X} {e : X ⟶ R}
    {k : N ⟶ X} {q : X ⟶ C} {q₁ : R ⟶ Q₁} {q₂ : C ⟶ Q₂} (hq : IsTwoCokernel m q)
    (he : IsTwoCokernel k e) (hq₁ : IsTwoCokernel (m ≫ e) q₁) (hq₂ : IsTwoCokernel (k ≫ q) q₂) :
    Q₁ ≌ Q₂ :=
  let sx := dinversionCokerStep hq he hq₁ hq₂; let sy := dinversionCokerStep he hq hq₂ hq₁
  equivalenceOfBiInvertible sy.1
    (hq₂.isTwoEpi.isoOfCompIso (hq.isTwoEpi.isoOfCompIso
      (whiskerLeftIso q (α_ q₂ sx.1 sy.1).symm ≪≫ (α_ q (q₂ ≫ sx.1) sy.1).symm ≪≫
        whiskerRightIso sx.2 sy.1 ≪≫ α_ e q₁ sy.1 ≪≫ sy.2) ≪≫ (ρ_ q₂).symm))
    (hq₁.isTwoEpi.isoOfCompIso (he.isTwoEpi.isoOfCompIso
      (whiskerLeftIso e (α_ q₁ sy.1 sx.1).symm ≪≫ (α_ e (q₁ ≫ sy.1) sx.1).symm ≪≫
        whiskerRightIso sy.2 sx.1 ≪≫ α_ q q₂ sx.1 ≪≫ sx.2) ≪≫ (ρ_ q₁).symm))
/-- Minimal-hypothesis 2-kernel invariance under dinversion (`K₁ ≌ K₂`). -/
noncomputable def dinversionKerEquivOfIsTwoKernel {K X R N C K₁ K₂ : B} {m : K ⟶ X} {e : X ⟶ R}
    {k : N ⟶ X} {q : X ⟶ C} {k₁ : K₁ ⟶ K} {k₂ : K₂ ⟶ N} (hm : IsTwoKernel m q)
    (hk : IsTwoKernel k e) (hk₁ : IsTwoKernel k₁ (m ≫ e)) (hk₂ : IsTwoKernel k₂ (k ≫ q)) :
    K₁ ≌ K₂ :=
  let eop := dinversionCokerEquivOfIsTwoCokernel ((isTwoCokernel_op_iff e k).2 hk)
    ((isTwoCokernel_op_iff q m).2 hm) ((isTwoCokernel_op_iff (m ≫ e) k₁).2 hk₁)
    ((isTwoCokernel_op_iff (k ≫ q) k₂).2 hk₂)
  equivalenceOfBiInvertible eop.inv.unop eop.counit.unop2 eop.unit.symm.unop2
private lemma isTwoCokernel_id_toBizero (A : B) : IsTwoCokernel (𝟙 A) (toBizero A) := by
  refine (isTwoCokernel_iff (𝟙 A) (toBizero A)).2
    ⟨(isBizero_bizeroObj B).isTrivialObj.isEssNull_to _,
     fun Z z hz ↦ ⟨fromBizero Z, ⟨(hz.of_iso (λ_ z)).isoNull ≪≫ eqToIso (nullHom_def A Z)⟩⟩,
     (isTwoEpi_iff _).2 fun Z u v lam ↦ ?_⟩
  have hu := ((isBizero_bizeroObj B).unique_hom_from u v).some
  have hlam := (((isStrongBizero_iff (bizeroObj B)).1 (isStrongBizero_bizeroObj B)).2
    ((factorsThrough_iff _ _).2 ⟨toBizero A, u, rfl⟩)
    ((factorsThrough_iff _ _).2 ⟨toBizero A, v, rfl⟩)).some
  exact ⟨hu.default, (hlam.uniq _).trans (hlam.uniq lam).symm, fun μ _ ↦ hu.uniq μ⟩
private lemma isTwoKernel_fromBizero_id (C : B) : IsTwoKernel (fromBizero C) (𝟙 C) := by
  refine (isTwoKernel_iff (fromBizero C) (𝟙 C)).2
    ⟨(isBizero_bizeroObj B).isTrivialObj.isEssNull_from _,
     fun Z z hz ↦ ⟨toBizero Z, ⟨(hz.of_iso (ρ_ z)).isoNull ≪≫ eqToIso (nullHom_def Z C)⟩⟩,
     (isTwoMono_iff _).2 fun Z u v lam ↦ ?_⟩
  have hu := ((isBizero_bizeroObj B).unique_hom_to u v).some
  have hlam := (((isStrongBizero_iff (bizeroObj B)).1 (isStrongBizero_bizeroObj B)).2
    ((factorsThrough_iff _ _).2 ⟨u, fromBizero C, rfl⟩)
    ((factorsThrough_iff _ _).2 ⟨v, fromBizero C, rfl⟩)).some
  exact ⟨hu.default, (hlam.uniq _).trans (hlam.uniq lam).symm, fun μ _ ↦ hu.uniq μ⟩
/-- Every essentially null 1-morphism in a bicategory with a strong bizero object is normal. -/
theorem IsEssNull.isNormal1Cell {A C : B} {f : A ⟶ C} (hf : IsEssNull f) : IsNormal1Cell f :=
  (isNormal1Cell_iff f).2 ⟨bizeroObj B, toBizero A, fromBizero C,
    (isNormalTwoEpi_iff (toBizero A)).2 ⟨A, 𝟙 A, isTwoCokernel_id_toBizero A⟩,
    (isNormalTwoMono_iff (fromBizero C)).2 ⟨C, 𝟙 C, isTwoKernel_fromBizero_id C⟩,
    ⟨hf.isoNull ≪≫ eqToIso (nullHom_def A C)⟩⟩
/-- A composable sequence `A ⟶ X ⟶ Y` is totally normal monic if `a`, `c`, and `a ≫ c` are all
normal 2-monomorphisms. -/
def IsTotallyNormalMonoSeq {A X Y : B} (a : A ⟶ X) (c : X ⟶ Y) : Prop :=
  IsNormalTwoMono a ∧ IsNormalTwoMono c ∧ IsNormalTwoMono (a ≫ c)
@[grind =]
theorem isTotallyNormalMonoSeq_iff {A X Y : B} (a : A ⟶ X) (c : X ⟶ Y) :
    IsTotallyNormalMonoSeq a c ↔
      IsNormalTwoMono a ∧ IsNormalTwoMono c ∧ IsNormalTwoMono (a ≫ c) := Iff.rfl
/-- A composable sequence `X ⟶ Y ⟶ Z` is totally normal epic if `p`, `q`, and `p ≫ q` are all
normal 2-epimorphisms. -/
def IsTotallyNormalEpiSeq {X Y Z : B} (p : X ⟶ Y) (q : Y ⟶ Z) : Prop :=
  IsNormalTwoEpi p ∧ IsNormalTwoEpi q ∧ IsNormalTwoEpi (p ≫ q)
@[grind =]
theorem isTotallyNormalEpiSeq_iff {X Y Z : B} (p : X ⟶ Y) (q : Y ⟶ Z) : IsTotallyNormalEpiSeq p q ↔
    IsNormalTwoEpi p ∧ IsNormalTwoEpi q ∧ IsNormalTwoEpi (p ≫ q) := Iff.rfl
@[simp, grind =]
theorem isTotallyNormalMonoSeq_op_iff {X Y Z : B} (p : X ⟶ Y) (q : Y ⟶ Z) :
    IsTotallyNormalMonoSeq q.op p.op ↔ IsTotallyNormalEpiSeq p q :=
  ⟨fun ⟨hq, hp, hpq⟩ ↦ ⟨(isNormalTwoMono_op_iff p).1 hp, (isNormalTwoMono_op_iff q).1 hq,
      (isNormalTwoMono_op_iff (p ≫ q)).1 hpq⟩,
   fun ⟨hp, hq, hpq⟩ ↦ ⟨(isNormalTwoMono_op_iff q).2 hq, (isNormalTwoMono_op_iff p).2 hp,
      (isNormalTwoMono_op_iff (p ≫ q)).2 hpq⟩⟩
@[simp, grind =]
theorem isTotallyNormalEpiSeq_op_iff {A X Y : B} (a : A ⟶ X) (c : X ⟶ Y) :
    IsTotallyNormalEpiSeq c.op a.op ↔ IsTotallyNormalMonoSeq a c :=
  ⟨fun ⟨hc, ha, hac⟩ ↦ ⟨(isNormalTwoEpi_op_iff a).1 ha, (isNormalTwoEpi_op_iff c).1 hc,
      (isNormalTwoEpi_op_iff (a ≫ c)).1 hac⟩,
   fun ⟨ha, hc, hac⟩ ↦ ⟨(isNormalTwoEpi_op_iff c).2 hc, (isNormalTwoEpi_op_iff a).2 ha,
      (isNormalTwoEpi_op_iff (a ≫ c)).2 hac⟩⟩

end StrongBizeroGeneral

/-! ### 2. 2-z-Exact Comparison, Exactness, and Dinversion -/

section ZExactTheory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- Every chosen 2-kernel `twoKer f` is a normal 2-monomorphism. -/
theorem twoKer_isNormalTwoMono {A C : B} (f : A ⟶ C) : IsNormalTwoMono (twoKer f) :=
  (isNormalTwoMono_iff (twoKer f)).2 ⟨C, f, twoKer_isTwoKernel f⟩
/-- Every chosen 2-cokernel `twoCoker f` is a normal 2-epimorphism. -/
theorem twoCoker_isNormalTwoEpi {A C : B} (f : A ⟶ C) : IsNormalTwoEpi (twoCoker f) :=
  (isNormalTwoEpi_iff (twoCoker f)).2 ⟨A, f, twoCoker_isTwoCokernel f⟩
/-- The chosen 2-coimage object `twoCokerObj (twoKer f)` of `f : A ⟶ C`. -/
noncomputable def twoCoimObj {A C : B} (f : A ⟶ C) : B := twoCokerObj (twoKer f)
theorem twoCoimObj_def {A C : B} (f : A ⟶ C) : twoCoimObj f = twoCokerObj (twoKer f) := rfl
/-- The chosen 2-coimage 1-morphism `twoCoker (twoKer f) : A ⟶ twoCoimObj f`. -/
noncomputable def twoCoim {A C : B} (f : A ⟶ C) : A ⟶ twoCoimObj f := twoCoker (twoKer f)
theorem twoCoim_def {A C : B} (f : A ⟶ C) : twoCoim f = twoCoker (twoKer f) := rfl
theorem twoCoim_isTwoCokernel {A C : B} (f : A ⟶ C) : IsTwoCokernel (twoKer f) (twoCoim f) :=
  twoCoker_isTwoCokernel (twoKer f)
theorem twoCoim_isNormalTwoEpi {A C : B} (f : A ⟶ C) : IsNormalTwoEpi (twoCoim f) :=
  twoCoker_isNormalTwoEpi (twoKer f)
theorem twoCoim_isTwoEpi {A C : B} (f : A ⟶ C) : IsTwoEpi (twoCoim f) := twoCoker_isTwoEpi _
theorem twoCoim_isShortTwoExact {A C : B} (f : A ⟶ C) : IsShortTwoExact (twoKer f) (twoCoim f) :=
  (twoKer_isNormalTwoMono f).isShortTwoExact_twoCoker
/-- The chosen 2-image object `twoKerObj (twoCoker f)` of `f : A ⟶ C`. -/
noncomputable def twoImgObj {A C : B} (f : A ⟶ C) : B := twoKerObj (twoCoker f)
theorem twoImgObj_def {A C : B} (f : A ⟶ C) : twoImgObj f = twoKerObj (twoCoker f) := rfl
/-- The chosen 2-image 1-morphism `twoKer (twoCoker f) : twoImgObj f ⟶ C`. -/
noncomputable def twoImg {A C : B} (f : A ⟶ C) : twoImgObj f ⟶ C := twoKer (twoCoker f)
theorem twoImg_def {A C : B} (f : A ⟶ C) : twoImg f = twoKer (twoCoker f) := rfl
theorem twoImg_isTwoKernel {A C : B} (f : A ⟶ C) : IsTwoKernel (twoImg f) (twoCoker f) :=
  twoKer_isTwoKernel (twoCoker f)
theorem twoImg_isNormalTwoMono {A C : B} (f : A ⟶ C) : IsNormalTwoMono (twoImg f) :=
  twoKer_isNormalTwoMono (twoCoker f)
theorem twoImg_isTwoMono {A C : B} (f : A ⟶ C) : IsTwoMono (twoImg f) := twoKer_isTwoMono _
theorem twoImg_isShortTwoExact {A C : B} (f : A ⟶ C) : IsShortTwoExact (twoImg f) (twoCoker f) :=
  (twoCoker_isNormalTwoEpi f).isShortTwoExact_twoKer
/-- The lift of `f` through `twoImg f` is annihilated on the left by `twoKer f`. -/
theorem coimToImg_null {A C : B} (f : A ⟶ C) :
    IsEssNull (twoKer f ≫ twoKerLift (twoCoker f) f (twoCoker_comp_isEssNull f)) :=
  (twoImg_isTwoMono f).reflectsNull _ ((twoKer_comp_isEssNull f).of_iso
    (whiskerLeftIso (twoKer f) (twoKerLiftIso (twoCoker f) f (twoCoker_comp_isEssNull f)) ≪≫
      (α_ (twoKer f) _ (twoImg f)).symm))
/-- The canonical comparison 1-morphism `coimToImg f : twoCoimObj f ⟶ twoImgObj f`. -/
noncomputable def coimToImg {A C : B} (f : A ⟶ C) : twoCoimObj f ⟶ twoImgObj f :=
  twoCokerDesc (twoKer f) (twoKerLift (twoCoker f) f (twoCoker_comp_isEssNull f)) (coimToImg_null f)
theorem coimToImg_def {A C : B} (f : A ⟶ C) : coimToImg f =
    twoCokerDesc (twoKer f) (twoKerLift (twoCoker f) f (twoCoker_comp_isEssNull f))
      (coimToImg_null f) := rfl
/-- The canonical factorisation 2-isomorphism `twoCoim f ≫ coimToImg f ≫ twoImg f ≅ f`. -/
noncomputable def coimToImgIso {A C : B} (f : A ⟶ C) : twoCoim f ≫ coimToImg f ≫ twoImg f ≅ f :=
  (α_ (twoCoim f) (coimToImg f) (twoImg f)).symm ≪≫
    whiskerRightIso (twoCokerDescIso (twoKer f) _ (coimToImg_null f)).symm (twoImg f) ≪≫
    (twoKerLiftIso (twoCoker f) f (twoCoker_comp_isEssNull f)).symm
/-- Essential uniqueness of `coimToImg f` up to a unique compatible invertible 2-cell. -/
theorem coimToImg_unique {A C : B} (f : A ⟶ C) (j : twoCoimObj f ⟶ twoImgObj f)
    (φ : twoCoim f ≫ j ≫ twoImg f ≅ f) : ∃! α : j ≅ coimToImg f,
      whiskerLeftIso (twoCoim f) (whiskerRightIso α (twoImg f)) ≪≫ coimToImgIso f = φ :=
  existsUnique_iso_of_epi_mono (twoCoim_isTwoEpi f) (twoImg_isTwoMono f) φ (coimToImgIso f)
private lemma isNormal1Cell_iff_isEquivalence_comparison {K A C Q : B} {k : K ⟶ A} {w : A ⟶ C}
    {q : C ⟶ Q} {j : twoCokerObj k ⟶ twoKerObj q} (hk : IsTwoKernel k w) (hq : IsTwoCokernel w q)
    (φ : twoCoker k ≫ j ≫ twoKer q ≅ w) : IsNormal1Cell w ↔ IsEquivalence j := by
  refine ⟨fun hw ↦ ?_, fun _ ↦ (isNormal1Cell_iff w).2 ⟨twoKerObj q, twoCoker k ≫ j, twoKer q,
    (twoCoker_isNormalTwoEpi k).comp_equiv_right j, twoKer_isNormalTwoMono q,
    ⟨φ.symm ≪≫ (α_ (twoCoker k) j (twoKer q)).symm⟩⟩⟩
  obtain ⟨I, e, m, he, hm, ⟨α⟩⟩ := (isNormal1Cell_iff w).1 hw
  obtain ⟨u, hu, ⟨γ₁⟩⟩ := (twoCoker_isTwoCokernel k).exists_equivalence
    (he.isTwoCokernel_of_isTwoKernel ((isTwoKernel_iff_of_comp_isTwoMono k α hm.isTwoMono).1 hk))
  obtain ⟨v, hv, ⟨γ₂⟩⟩ := (hm.isTwoKernel_of_isTwoCokernel
    ((isTwoCokernel_iff_of_comp_isTwoEpi q α he.isTwoEpi).1 hq)).exists_equivalence
      (twoKer_isTwoKernel q)
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  exact isEquivalence_of_iso (isoOfEpiMono (twoCoker_isTwoEpi k) (twoKer_isTwoMono q)
    (whiskerLeftIso (twoCoker k) (α_ u v (twoKer q)) ≪≫
      (α_ (twoCoker k) u (v ≫ twoKer q)).symm ≪≫ whiskerRightIso γ₁.symm (v ≫ twoKer q) ≪≫
      whiskerLeftIso e γ₂.symm ≪≫ α.symm ≪≫ φ.symm))
/-- A 1-morphism `f` in a 2-z-exact 2-category is normal iff `coimToImg f` is an equivalence. -/
theorem isNormal1Cell_iff_isEquivalence_coimToImg {A C : B} (f : A ⟶ C) :
    IsNormal1Cell f ↔ IsEquivalence (coimToImg f) :=
  isNormal1Cell_iff_isEquivalence_comparison (twoKer_isTwoKernel f) (twoCoker_isTwoCokernel f)
    (coimToImgIso f)
theorem IsNormal1Cell.isEquivalence_coimToImg {A C : B} {f : A ⟶ C} (hf : IsNormal1Cell f) :
    IsEquivalence (coimToImg f) := (isNormal1Cell_iff_isEquivalence_coimToImg f).1 hf
/-- The composite `normalCoim f := twoCoim f ≫ coimToImg f : A ⟶ twoImgObj f`. -/
noncomputable def normalCoim {A C : B} (f : A ⟶ C) : A ⟶ twoImgObj f := twoCoim f ≫ coimToImg f
theorem normalCoim_def {A C : B} (f : A ⟶ C) : normalCoim f = twoCoim f ≫ coimToImg f := rfl
/-- The canonical factorisation 2-isomorphism `normalCoim f ≫ twoImg f ≅ f`. -/
noncomputable def normalCoimIso {A C : B} (f : A ⟶ C) : normalCoim f ≫ twoImg f ≅ f :=
  α_ (twoCoim f) (coimToImg f) (twoImg f) ≪≫ coimToImgIso f
/-- When `f` is normal, `normalCoim f : A ⟶ twoImgObj f` is a normal 2-epimorphism. -/
theorem IsNormal1Cell.isNormalTwoEpi_normalCoim {A C : B} {f : A ⟶ C} (hf : IsNormal1Cell f) :
    IsNormalTwoEpi (normalCoim f) := by
  have _ : IsEquivalence (coimToImg f) := hf.isEquivalence_coimToImg
  exact (twoCoim_isNormalTwoEpi f).comp_equiv_right (coimToImg f)
/-- When `f` is normal, `(twoKer f, normalCoim f)` is a short 2-exact sequence. -/
theorem IsNormal1Cell.isShortTwoExact_normalCoim {A C : B} {f : A ⟶ C} (hf : IsNormal1Cell f) :
    IsShortTwoExact (twoKer f) (normalCoim f) :=
  hf.isNormalTwoEpi_normalCoim.isShortTwoExact_of_isTwoKernel
    ((isTwoKernel_iff_of_comp_isTwoMono (twoKer f) (normalCoimIso f).symm (twoImg_isTwoMono f)).1
      (twoKer_isTwoKernel f))
/-- A normal 1-morphism `p` is essentially null iff `twoImgObj p` is trivial. -/
theorem IsNormal1Cell.isEssNull_iff_isTrivialObj_twoImgObj {A C : B} {p : A ⟶ C}
    (hp : IsNormal1Cell p) : IsEssNull p ↔ IsTrivialObj (twoImgObj p) :=
  ⟨fun hp0 ↦ (isTrivialObj_iff (twoImgObj p)).2 ((twoImg_isTwoMono p).reflectsNull _
    ((hp.isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull (twoImg p)
      (hp0.of_iso (normalCoimIso p).symm)).of_iso (λ_ (twoImg p)).symm)),
   fun htriv ↦ ((htriv.isEssNull_from (twoImg p)).comp_left (normalCoim p)).of_iso
    (normalCoimIso p)⟩
/-- A composable pair `(f, g)` in a 2-z-exact 2-category is 2-exact when `f` and `g` are normal and
`(twoImg f, twoCoim g)` is short 2-exact. -/
def IsTwoExactPair {A C D : B} (f : A ⟶ C) (g : C ⟶ D) : Prop :=
  IsNormal1Cell f ∧ IsNormal1Cell g ∧ IsShortTwoExact (twoImg f) (twoCoim g)
@[grind =]
theorem isTwoExactPair_iff {A C D : B} (f : A ⟶ C) (g : C ⟶ D) : IsTwoExactPair f g ↔
    IsNormal1Cell f ∧ IsNormal1Cell g ∧ IsShortTwoExact (twoImg f) (twoCoim g) := Iff.rfl
/-- Three-way characterization of exactness for composable normal morphisms `(f, g)`. -/
theorem isTwoExactPair_tfae {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hf : IsNormal1Cell f)
    (hg : IsNormal1Cell g) : List.TFAE [IsTwoKernel (twoImg f) g, IsTwoCokernel f (twoCoim g),
      IsShortTwoExact (twoImg f) (twoCoim g)] := by
  have _ : IsEquivalence (coimToImg g) := hg.isEquivalence_coimToImg
  exact exactness_factorisation_tfae hf.isNormalTwoEpi_normalCoim (twoImg_isNormalTwoMono f)
    (normalCoimIso f).symm (twoCoim_isNormalTwoEpi g)
    ((twoImg_isNormalTwoMono g).comp_equiv_left (coimToImg g)) (coimToImgIso g).symm
theorem IsTwoExactPair.isTwoKernel_twoImg {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (h : IsTwoExactPair f g) : IsTwoKernel (twoImg f) g :=
  ((isTwoExactPair_tfae h.1 h.2.1).out 3 1).1 h.2.2
theorem IsTwoExactPair.isTwoCokernel_twoCoim {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (h : IsTwoExactPair f g) : IsTwoCokernel f (twoCoim g) :=
  ((isTwoExactPair_tfae h.1 h.2.1).out 3 2).1 h.2.2
theorem isTwoExactPair_iff_isTwoKernel_twoImg {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) : IsTwoExactPair f g ↔ IsTwoKernel (twoImg f) g :=
  ⟨fun h ↦ h.isTwoKernel_twoImg, fun hk ↦ ⟨hf, hg, ((isTwoExactPair_tfae hf hg).out 1 3).1 hk⟩⟩
theorem isTwoExactPair_iff_isTwoCokernel_twoCoim {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) :
    IsTwoExactPair f g ↔ IsTwoCokernel f (twoCoim g) :=
  ⟨fun h ↦ h.isTwoCokernel_twoCoim, fun hq ↦ ⟨hf, hg, ((isTwoExactPair_tfae hf hg).out 2 3).1 hq⟩⟩
/-- Every 2-exact pair `(f, g)` composes to an essentially null 1-morphism. -/
theorem IsTwoExactPair.comp_isEssNull {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (h : IsTwoExactPair f g) : IsEssNull (f ≫ g) :=
  (h.isTwoKernel_twoImg.comp_isEssNull.comp_left (normalCoim f)).of_iso
    ((α_ (normalCoim f) (twoImg f) g).symm ≪≫ whiskerRightIso (normalCoimIso f) g)
private lemma isTwoKernel_unop_twoCoim_op_iff {A C D : B} (f : A ⟶ C) (g : C ⟶ D) :
    IsTwoKernel (twoCoim f.op).unop g ↔ IsTwoKernel (twoImg f) g := by
  obtain ⟨u, hu, ⟨γu⟩⟩ := (twoCoker_isTwoCokernel f).exists_equivalence
    ((isTwoKernel_op_iff (twoKer f.op).unop f).1 (twoKer_isTwoKernel f.op))
  have _ : IsEquivalence u := hu
  obtain ⟨v, hv, ⟨γv⟩⟩ := ((isTwoKernel_iff_of_comp_isTwoMono (twoCoim f.op).unop γu
    (IsEquivalence.isTwoMono u)).1 ((isTwoCokernel_op_iff (twoKer f.op).unop (twoCoim f.op).unop).1
      (twoCoim_isTwoCokernel f.op))).exists_equivalence (twoImg_isTwoKernel f)
  have _ : IsEquivalence v := hv; let ev := IsEquivalence.asEquivalence v
  exact ⟨fun hk ↦ hk.of_equiv_left ev.inv ((λ_ (twoImg f)).symm ≪≫
    whiskerRightIso ev.counit.symm (twoImg f) ≪≫ α_ ev.inv v (twoImg f) ≪≫
    whiskerLeftIso ev.inv γv.symm), fun hk ↦ hk.of_equiv_left v γv⟩
/-- Exactness of a composable pair is self-dual under 1-cell opposition `Bᵒᵖ`. -/
@[simp, grind =]
theorem isTwoExactPair_op_iff {A C D : B} (f : A ⟶ C) (g : C ⟶ D) :
    IsTwoExactPair g.op f.op ↔ IsTwoExactPair f g :=
  ⟨fun h ↦ (isTwoExactPair_iff_isTwoKernel_twoImg ((isNormal1Cell_op_iff f).1 h.2.1)
      ((isNormal1Cell_op_iff g).1 h.1)).2 ((isTwoKernel_unop_twoCoim_op_iff f g).1
        ((isTwoCokernel_op_iff g (twoCoim f.op).unop).1 h.isTwoCokernel_twoCoim)),
   fun h ↦ (isTwoExactPair_iff_isTwoCokernel_twoCoim ((isNormal1Cell_op_iff g).2 h.2.1)
      ((isNormal1Cell_op_iff f).2 h.1)).2 ((isTwoCokernel_op_iff g (twoCoim f.op).unop).2
        ((isTwoKernel_unop_twoCoim_op_iff f g).2 h.isTwoKernel_twoImg))⟩
/-- A `ℤ`-indexed sequence `d : ∀ n, X n ⟶ X (n - 1)` is 2-exact if `(d n, d (n - 1))` is 2-exact
for every `n : ℤ`. -/
def IsTwoExactSeq (X : ℤ → B) (d : ∀ n : ℤ, X n ⟶ X (n - 1)) : Prop :=
  ∀ n : ℤ, IsTwoExactPair (d n) (d (n - 1))
@[grind =]
theorem isTwoExactSeq_iff (X : ℤ → B) (d : ∀ n : ℤ, X n ⟶ X (n - 1)) :
    IsTwoExactSeq X d ↔ ∀ n : ℤ, IsTwoExactPair (d n) (d (n - 1)) := Iff.rfl
/-- The dinversion `twoKer e ≫ twoCoker m : twoKerObj e ⟶ twoCokerObj m` of `(m, e)`. -/
noncomputable def dinversion {K X R : B} (m : K ⟶ X) (e : X ⟶ R) :
    twoKerObj e ⟶ twoCokerObj m := twoKer e ≫ twoCoker m
theorem dinversion_def {K X R : B} (m : K ⟶ X) (e : X ⟶ R) :
    dinversion m e = twoKer e ≫ twoCoker m := rfl
/-- Every dinversion `dinversion m e` is an antinormal 1-morphism. -/
theorem dinversion_isAntinormal1Cell {K X R : B} (m : K ⟶ X) (e : X ⟶ R) :
    IsAntinormal1Cell (dinversion m e) :=
  (isAntinormal1Cell_iff (dinversion m e)).2
    ⟨X, twoKer e, twoCoker m, twoKer_isNormalTwoMono e, twoCoker_isNormalTwoEpi m, ⟨Iso.refl _⟩⟩
/-- Involutivity of dinversion up to outer internal equivalences. -/
theorem exists_equiv_dinversion_dinversion {K X R : B} {m : K ⟶ X} {e : X ⟶ R}
    (hm : IsNormalTwoMono m) (he : IsNormalTwoEpi e) :
    ∃ (u : K ⟶ twoKerObj (twoCoker m)) (v : twoCokerObj (twoKer e) ⟶ R),
      IsEquivalence u ∧ IsEquivalence v ∧
        Nonempty (m ≫ e ≅ u ≫ dinversion (twoKer e) (twoCoker m) ≫ v) :=
  exists_equiv_comp_of_ker_coker
    (hm.isTwoKernel_of_isTwoCokernel (twoCoker_isTwoCokernel m)) (twoKer_isTwoKernel (twoCoker m))
    (he.isTwoCokernel_of_isTwoKernel (twoKer_isTwoKernel e)) (twoCoker_isTwoCokernel (twoKer e))
/-- An antinormal decomposition of the zero map `(m, e)` is short 2-exact iff `dinversion m e` is
essentially null. -/
theorem isShortTwoExact_iff_isEssNull_dinversion {K X R : B} {m : K ⟶ X} {e : X ⟶ R}
    (hm : IsNormalTwoMono m) (he : IsNormalTwoEpi e) (hme : IsEssNull (m ≫ e)) :
    IsShortTwoExact m e ↔ IsEssNull (dinversion m e) :=
  isShortTwoExact_iff_isEssNull_comp_ker_coker hm he hme
    (twoKer_isTwoKernel e) (twoCoker_isTwoCokernel m)
/-- If `f` and `g` are normal and `f ≫ g` is essentially null, then `twoImg f ≫ twoCoim g` is
essentially null. -/
theorem isEssNull_twoImg_comp_twoCoim {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hf : IsNormal1Cell f)
    (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g)) : IsEssNull (twoImg f ≫ twoCoim g) := by
  have _ : IsEquivalence (coimToImg g) := hg.isEquivalence_coimToImg
  exact ((IsEquivalence.isTwoMono (coimToImg g)).comp (twoImg_isTwoMono g)).reflectsNull _
    (hf.isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull _
      (hfg.of_iso (whiskerRightIso (normalCoimIso f).symm g ≪≫ α_ (normalCoim f) (twoImg f) g ≪≫
        whiskerLeftIso (normalCoim f) (whiskerLeftIso (twoImg f) (coimToImgIso g).symm ≪≫
          (α_ (twoImg f) (twoCoim g) (coimToImg g ≫ twoImg g)).symm))))
private lemma twoKer_isTwoKernel_twoCoim {C D : B} {g : C ⟶ D} (hg : IsNormal1Cell g) :
    IsTwoKernel (twoKer g) (twoCoim g) := by
  have _ : IsEquivalence (coimToImg g) := hg.isEquivalence_coimToImg
  exact (isTwoKernel_iff_of_comp_isTwoMono (twoKer g) (coimToImgIso g).symm
    ((IsEquivalence.isTwoMono (coimToImg g)).comp (twoImg_isTwoMono g))).1 (twoKer_isTwoKernel g)
private lemma twoCoker_isTwoCokernel_twoImg {A C : B} {f : A ⟶ C} (hf : IsNormal1Cell f) :
    IsTwoCokernel (twoImg f) (twoCoker f) :=
  (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker f) (normalCoimIso f).symm
    hf.isNormalTwoEpi_normalCoim.isTwoEpi).1 (twoCoker_isTwoCokernel f)
/-- Self-dual dinversion criterion for exactness of composable normal morphisms `(f, g)`. -/
theorem isTwoExactPair_iff_isEssNull_dinversion {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g)) :
    IsTwoExactPair f g ↔ IsEssNull (twoKer g ≫ twoCoker f) := by
  have hiff := isShortTwoExact_iff_isEssNull_comp_ker_coker (twoImg_isNormalTwoMono f)
    (twoCoim_isNormalTwoEpi g) (isEssNull_twoImg_comp_twoCoim hf hg hfg)
    (twoKer_isTwoKernel_twoCoim hg) (twoCoker_isTwoCokernel_twoImg hf)
  rw [isTwoExactPair_iff]; exact ⟨fun h ↦ hiff.1 h.2.2, fun h0 ↦ ⟨hf, hg, hiff.2 h0⟩⟩
/-- When `e` is a normal 2-epimorphism, `twoCokerObj (m ≫ e) ≌ twoCokerObj (dinversion m e)`. -/
noncomputable def dinversionTwoCokerEquiv {K X R : B} (m : K ⟶ X) {e : X ⟶ R}
    (he : IsNormalTwoEpi e) : twoCokerObj (m ≫ e) ≌ twoCokerObj (dinversion m e) :=
  dinversionCokerEquivOfIsTwoCokernel (twoCoker_isTwoCokernel m)
    (he.isTwoCokernel_of_isTwoKernel (twoKer_isTwoKernel e))
    (twoCoker_isTwoCokernel (m ≫ e)) (twoCoker_isTwoCokernel (dinversion m e))
/-- When `m` is a normal 2-monomorphism, `twoKerObj (m ≫ e) ≌ twoKerObj (dinversion m e)`. -/
noncomputable def dinversionTwoKerEquiv {K X R : B} {m : K ⟶ X} (hm : IsNormalTwoMono m)
    (e : X ⟶ R) : twoKerObj (m ≫ e) ≌ twoKerObj (dinversion m e) :=
  dinversionKerEquivOfIsTwoKernel (hm.isTwoKernel_of_isTwoCokernel (twoCoker_isTwoCokernel m))
    (twoKer_isTwoKernel e) (twoKer_isTwoKernel (m ≫ e)) (twoKer_isTwoKernel (dinversion m e))
/-- When `f` is normal and `f ≫ g` is essentially null, `twoImg f ≫ g` is essentially null. -/
theorem isEssNull_twoImg_comp {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hf : IsNormal1Cell f)
    (hfg : IsEssNull (f ≫ g)) : IsEssNull (twoImg f ≫ g) :=
  hf.isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull (twoImg f ≫ g)
    (hfg.of_iso (whiskerRightIso (normalCoimIso f).symm g ≪≫ α_ (normalCoim f) (twoImg f) g))
/-- When `g` is normal and `f ≫ g` is essentially null, `f ≫ twoCoim g` is essentially null. -/
theorem isEssNull_comp_twoCoim {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hg : IsNormal1Cell g)
    (hfg : IsEssNull (f ≫ g)) : IsEssNull (f ≫ twoCoim g) := by
  have _ : IsEquivalence (coimToImg g) := hg.isEquivalence_coimToImg
  exact ((IsEquivalence.isTwoMono (coimToImg g)).comp (twoImg_isTwoMono g)).reflectsNull _
    (hfg.of_iso (whiskerLeftIso f (coimToImgIso g).symm ≪≫
      (α_ f (twoCoim g) (coimToImg g ≫ twoImg g)).symm))
/-- Canonical lift `twoImgObj f ⟶ twoKerObj g` when `f` is normal and `f ≫ g` is null. -/
noncomputable def imgToKerHom {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hf : IsNormal1Cell f)
    (hfg : IsEssNull (f ≫ g)) : twoImgObj f ⟶ twoKerObj g :=
  twoKerLift g (twoImg f) (isEssNull_twoImg_comp hf hfg)
/-- Canonical descent `twoCokerObj f ⟶ twoCoimObj g` when `g` is normal and `f ≫ g` is null. -/
noncomputable def cokerToCoimHom {A C D : B} {f : A ⟶ C} {g : C ⟶ D} (hg : IsNormal1Cell g)
    (hfg : IsEssNull (f ≫ g)) : twoCokerObj f ⟶ twoCoimObj g :=
  twoCokerDesc f (twoCoim g) (isEssNull_comp_twoCoim hg hfg)

end ZExactTheory

/-! ### 3. Pure Configurations, Normal Chain Complexes, and Homological Self-Duality -/

/-- A pure configuration in `B` is a morphism of short 2-exact sequences `(a, b) ⟶ (c, d)` whose
middle vertical component is the identity on the shared object `Y`. -/
structure PureConfiguration (B : Type u) [Bicategory.{w, v} B] [HasStrongBizero B] where
  /-- Top-left object `A`. -/
  A : B
  /-- Shared middle object `Y` of the top and bottom rows. -/
  Y : B
  /-- Top-right object `C`. -/
  C : B
  /-- Bottom-left object `X`. -/
  X : B
  /-- Bottom-right object `Z`. -/
  Z : B
  /-- Top-left 1-morphism `a : A ⟶ Y`. -/
  a : A ⟶ Y
  /-- Top-right 1-morphism `b : Y ⟶ C`. -/
  b : Y ⟶ C
  /-- Short 2-exactness of the top row `(a, b)`. -/
  topExact : IsShortTwoExact a b
  /-- Bottom-left 1-morphism `c : X ⟶ Y`. -/
  c : X ⟶ Y
  /-- Bottom-right 1-morphism `d : Y ⟶ Z`. -/
  d : Y ⟶ Z
  /-- Short 2-exactness of the bottom row `(c, d)`. -/
  botExact : IsShortTwoExact c d
  /-- Left vertical 1-morphism `f : A ⟶ X`. -/
  f : A ⟶ X
  /-- Right vertical 1-morphism `h : C ⟶ Z`. -/
  h : C ⟶ Z
  /-- Left filling 2-isomorphism `θf : a ≅ f ≫ c`. -/
  θf : a ≅ f ≫ c
  /-- Right filling 2-isomorphism `θh : b ≫ h ≅ d`. -/
  θh : b ≫ h ≅ d

/-- A normal chain complex `(X, d)` consists of `ℤ`-graded objects `X n` and normal differentials
`d n : X n ⟶ X (n - 1)` whose adjacent composites are essentially null. -/
structure NormalChainComplex (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [IsTwoZExact B] where
  /-- Graded objects `X n`. -/
  X : ℤ → B
  /-- Differentials `d n : X n ⟶ X (n - 1)`. -/
  d : ∀ n : ℤ, X n ⟶ X (n - 1)
  /-- Normality of each differential `d n`. -/
  normal : ∀ n : ℤ, IsNormal1Cell (d n)
  /-- Essential nullity of each adjacent composite `d n ≫ d (n - 1)`. -/
  comp_null : ∀ n : ℤ, IsEssNull (d n ≫ d (n - 1))

/-- A 2-z-exact 2-category `B` is homologically self-dual if for every antinormal decomposition of
the zero map `(m, e)`, `dinversion m e` is normal. -/
class IsHomologicallySelfDual (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [IsTwoZExact B] : Prop where
  /-- Normality of `dinversion m e` whenever `(m, e)` is an antinormal pair with `m ≫ e` null. -/
  isNormal1Cell_dinversion_of_isEssNull : ∀ ⦃K X R : B⦄ {m : K ⟶ X} {e : X ⟶ R},
    IsNormalTwoMono m → IsNormalTwoEpi e → IsEssNull (m ≫ e) → IsNormal1Cell (dinversion m e)

section PureConfigBase

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

namespace PureConfiguration

/-- The dinversion `P.c ≫ P.b : P.X ⟶ P.C` of a pure configuration `P`. -/
def dinversion (P : PureConfiguration B) : P.X ⟶ P.C := P.c ≫ P.b
theorem dinversion_def (P : PureConfiguration B) : P.dinversion = P.c ≫ P.b := rfl
/-- Opposite pure configuration in `Bᵒᵖ`, swapping the roles of `f` and `h`. -/
def op (P : PureConfiguration B) : PureConfiguration Bᵒᵖ :=
  { A := Opposite.op P.Z, Y := Opposite.op P.Y, C := Opposite.op P.X
    X := Opposite.op P.C, Z := Opposite.op P.A, a := P.d.op, b := P.c.op
    topExact := (isShortTwoExact_op_iff P.c P.d).2 P.botExact, c := P.b.op, d := P.a.op
    botExact := (isShortTwoExact_op_iff P.a P.b).2 P.topExact, f := P.h.op, h := P.f.op
    θf := P.θh.symm.op2, θh := P.θf.symm.op2 }
/-- Without homological self-duality or 2-z-exactness, `P.f` is a 2-kernel of `P.c ≫ P.b`. -/
theorem isTwoKernel_f (P : PureConfiguration B) : IsTwoKernel P.f (P.c ≫ P.b) := by
  refine (isTwoKernel_iff P.f (P.c ≫ P.b)).2
    ⟨P.topExact.1.comp_isEssNull.of_iso (whiskerRightIso P.θf P.b ≪≫ α_ P.f P.c P.b),
     fun T t ht ↦ ?_,
     isTwoMono_of_comp_faithful P.θf P.topExact.1.isTwoMono P.botExact.1.isTwoMono.isFaithful1Cell⟩
  obtain ⟨s, ⟨β⟩⟩ := P.topExact.1.exists_factor (t ≫ P.c) (ht.of_iso (α_ t P.c P.b).symm)
  exact ⟨s, ⟨P.botExact.1.isTwoMono.isoOfCompIso
    (β ≪≫ whiskerLeftIso s P.θf ≪≫ (α_ s P.f P.c).symm)⟩⟩
/-- Without homological self-duality or 2-z-exactness, `P.h` is a 2-cokernel of `P.c ≫ P.b`. -/
theorem isTwoCokernel_h (P : PureConfiguration B) : IsTwoCokernel (P.c ≫ P.b) P.h :=
  (isTwoKernel_op_iff P.h (P.c ≫ P.b)).1 P.op.isTwoKernel_f
/-- The left vertical `P.f` of any pure configuration is a normal 2-monomorphism. -/
theorem isNormalTwoMono_f (P : PureConfiguration B) : IsNormalTwoMono P.f :=
  (isNormalTwoMono_iff P.f).2 ⟨P.C, P.c ≫ P.b, P.isTwoKernel_f⟩
/-- The right vertical `P.h` of any pure configuration is a normal 2-epimorphism. -/
theorem isNormalTwoEpi_h (P : PureConfiguration B) : IsNormalTwoEpi P.h :=
  (isNormalTwoEpi_iff P.h).2 ⟨P.X, P.c ≫ P.b, P.isTwoCokernel_h⟩
/-- In any pure configuration `P`, `P.a ≫ P.d` is essentially null. -/
theorem isEssNull_a_comp_d (P : PureConfiguration B) : IsEssNull (P.a ≫ P.d) :=
  (P.botExact.1.comp_isEssNull.comp_left P.f).of_iso
    ((α_ P.f P.c P.d).symm ≪≫ whiskerRightIso P.θf.symm P.d)

end PureConfiguration

end PureConfigBase

section HSDAndSnakeTheory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

namespace PureConfiguration

/-- The lift of `P.c ≫ P.b` through `twoKer P.h` is annihilated on the left by `P.f`. -/
theorem pureSnakeComparison_null (P : PureConfiguration B) :
    IsEssNull (P.f ≫ twoKerLift P.h (P.c ≫ P.b) P.isTwoCokernel_h.comp_isEssNull) :=
  (twoKer_isTwoMono P.h).reflectsNull _ (P.isTwoKernel_f.comp_isEssNull.of_iso
    (whiskerLeftIso P.f (twoKerLiftIso P.h (P.c ≫ P.b) P.isTwoCokernel_h.comp_isEssNull) ≪≫
      (α_ P.f _ (twoKer P.h)).symm))
/-- The Pure Snake comparison `P.pureSnakeComparison : twoCokerObj P.f ⟶ twoKerObj P.h`. -/
noncomputable def pureSnakeComparison (P : PureConfiguration B) :
    twoCokerObj P.f ⟶ twoKerObj P.h :=
  twoCokerDesc P.f (twoKerLift P.h (P.c ≫ P.b) P.isTwoCokernel_h.comp_isEssNull)
    P.pureSnakeComparison_null
theorem pureSnakeComparison_def (P : PureConfiguration B) : P.pureSnakeComparison =
    twoCokerDesc P.f (twoKerLift P.h (P.c ≫ P.b) P.isTwoCokernel_h.comp_isEssNull)
      P.pureSnakeComparison_null := rfl
/-- Defining 2-isomorphism `twoCoker P.f ≫ P.pureSnakeComparison ≫ twoKer P.h ≅ P.c ≫ P.b`. -/
noncomputable def pureSnakeComparisonIso (P : PureConfiguration B) :
    twoCoker P.f ≫ P.pureSnakeComparison ≫ twoKer P.h ≅ P.c ≫ P.b :=
  (α_ (twoCoker P.f) P.pureSnakeComparison (twoKer P.h)).symm ≪≫
    whiskerRightIso (twoCokerDescIso P.f _ P.pureSnakeComparison_null).symm (twoKer P.h) ≪≫
    (twoKerLiftIso P.h (P.c ≫ P.b) P.isTwoCokernel_h.comp_isEssNull).symm
/-- Essential uniqueness of `P.pureSnakeComparison` up to a unique compatible invertible 2-cell. -/
theorem pureSnakeComparison_unique (P : PureConfiguration B) (j : twoCokerObj P.f ⟶ twoKerObj P.h)
    (φ : twoCoker P.f ≫ j ≫ twoKer P.h ≅ P.c ≫ P.b) : ∃! α : j ≅ P.pureSnakeComparison,
      whiskerLeftIso (twoCoker P.f) (whiskerRightIso α (twoKer P.h)) ≪≫
        P.pureSnakeComparisonIso = φ :=
  existsUnique_iso_of_epi_mono (twoCoker_isTwoEpi P.f) (twoKer_isTwoMono P.h)
    φ P.pureSnakeComparisonIso
/-- `P.pureSnakeComparison` is an internal equivalence iff `P.dinversion` is normal. -/
theorem isEquivalence_pureSnakeComparison_iff (P : PureConfiguration B) :
    IsEquivalence P.pureSnakeComparison ↔ IsNormal1Cell P.dinversion :=
  (isNormal1Cell_iff_isEquivalence_comparison P.isTwoKernel_f P.isTwoCokernel_h
    P.pureSnakeComparisonIso).symm
/-- Pure configuration built from an antinormal decomposition `(m, e)` of the zero map. -/
noncomputable def ofAntinormalZero {K X R : B} {m : K ⟶ X} {e : X ⟶ R}
    (hm : IsNormalTwoMono m) (he : IsNormalTwoEpi e) (hme : IsEssNull (m ≫ e)) :
    PureConfiguration B :=
  { A := K, Y := X, C := twoCokerObj m, X := twoKerObj e, Z := R
    a := m, b := twoCoker m, topExact := hm.isShortTwoExact_twoCoker
    c := twoKer e, d := e, botExact := he.isShortTwoExact_twoKer
    f := twoKerLift e m hme, h := twoCokerDesc m e hme
    θf := twoKerLiftIso e m hme, θh := (twoCokerDescIso m e hme).symm }
@[simp]
theorem ofAntinormalZero_dinversion {K X R : B} {m : K ⟶ X} {e : X ⟶ R}
    (hm : IsNormalTwoMono m) (he : IsNormalTwoEpi e) (hme : IsEssNull (m ≫ e)) :
    (ofAntinormalZero hm he hme).dinversion = Papers.arxiv_2609_06428.dinversion m e := rfl

end PureConfiguration

namespace NormalChainComplex

/-- Incoming differential `C.dSucc n : C.X (n + 1) ⟶ C.X n` transported along `n + 1 - 1 = n`. -/
def dSucc (C : NormalChainComplex B) (n : ℤ) : C.X (n + 1) ⟶ C.X n :=
  C.d (n + 1) ≫ eqToHom (congrArg C.X (Int.add_sub_cancel n 1))
theorem dSucc_def (C : NormalChainComplex B) (n : ℤ) :
    C.dSucc n = C.d (n + 1) ≫ eqToHom (congrArg C.X (Int.add_sub_cancel n 1)) := rfl
theorem normal_dSucc (C : NormalChainComplex B) (n : ℤ) : IsNormal1Cell (C.dSucc n) := by
  have aux : ∀ {Y : B} (f : C.X (n + 1) ⟶ Y) (h : Y = C.X n),
      IsNormal1Cell f → IsNormal1Cell (f ≫ eqToHom h) := by
    rintro _ f rfl hf; change IsNormal1Cell (f ≫ 𝟙 _); rwa [Bicategory.Strict.comp_id]
  exact aux (C.d (n + 1)) (congrArg C.X (Int.add_sub_cancel n 1)) (C.normal (n + 1))
theorem dSucc_comp_isEssNull (C : NormalChainComplex B) (n : ℤ) :
    IsEssNull (C.dSucc n ≫ C.d n) := by
  have aux : ∀ {m : ℤ} (hm : m = n) (f : C.X (n + 1) ⟶ C.X m),
      IsEssNull (f ≫ C.d m) → IsEssNull ((f ≫ eqToHom (congrArg C.X hm)) ≫ C.d n) := by
    rintro _ rfl f h; change IsEssNull ((f ≫ 𝟙 _) ≫ _); rwa [Bicategory.Strict.comp_id]
  exact aux (Int.add_sub_cancel n 1) (C.d (n + 1)) (C.comp_null (n + 1))
/-- Pure configuration at position `n` associated to the canonical factorisations of `C`. -/
noncomputable abbrev homologyPureConfig (C : NormalChainComplex B) (n : ℤ) : PureConfiguration B :=
  { A := twoImgObj (C.dSucc n), Y := C.X n, C := twoCokerObj (C.dSucc n)
    X := twoKerObj (C.d n), Z := twoCoimObj (C.d n)
    a := twoImg (C.dSucc n), b := twoCoker (C.dSucc n), topExact := twoImg_isShortTwoExact _
    c := twoKer (C.d n), d := twoCoim (C.d n), botExact := twoCoim_isShortTwoExact _
    f := imgToKerHom (C.normal_dSucc n) (C.dSucc_comp_isEssNull n)
    h := cokerToCoimHom (C.normal n) (C.dSucc_comp_isEssNull n)
    θf := twoKerLiftIso (C.d n) (twoImg (C.dSucc n)) _
    θh := (twoCokerDescIso (C.dSucc n) (twoCoim (C.d n)) _).symm }
/-- Cokernel homology `C.hcokerObj n` of a normal chain complex `C` at position `n`. -/
noncomputable def hcokerObj (C : NormalChainComplex B) (n : ℤ) : B :=
  twoCokerObj (imgToKerHom (C.normal_dSucc n) (C.dSucc_comp_isEssNull n))
/-- Kernel homology `C.hkerObj n` of a normal chain complex `C` at position `n`. -/
noncomputable def hkerObj (C : NormalChainComplex B) (n : ℤ) : B :=
  twoKerObj (cokerToCoimHom (C.normal n) (C.dSucc_comp_isEssNull n))
/-- The homology dinversion `C.dinversion n := twoKer (C.d n) ≫ twoCoker (C.dSucc n)`. -/
noncomputable def dinversion (C : NormalChainComplex B) (n : ℤ) :
    twoKerObj (C.d n) ⟶ twoCokerObj (C.dSucc n) := twoKer (C.d n) ≫ twoCoker (C.dSucc n)
theorem dinversion_def (C : NormalChainComplex B) (n : ℤ) :
    C.dinversion n = twoKer (C.d n) ≫ twoCoker (C.dSucc n) := rfl
/-- Canonical internal equivalence `C.hcokerObj n ≌ twoCoimObj (C.dinversion n)`. -/
noncomputable def hcokerEquivTwoCoimObj (C : NormalChainComplex B) (n : ℤ) :
    C.hcokerObj n ≌ twoCoimObj (C.dinversion n) := by
  let hex := (C.homologyPureConfig n).isTwoKernel_f.exists_equivalence
    (twoKer_isTwoKernel (C.dinversion n))
  have _ : IsEquivalence (Classical.choose hex) := (Classical.choose_spec hex).1
  exact ((isTwoCokernel_iff_of_comp_isTwoEpi _ (Classical.choose_spec hex).2.some
    (IsEquivalence.isTwoEpi _)).1 (twoCoker_isTwoCokernel _)).equivOfIsTwoCokernel
    (twoCoim_isTwoCokernel (C.dinversion n))
/-- Canonical internal equivalence `C.hkerObj n ≌ twoImgObj (C.dinversion n)`. -/
noncomputable def hkerEquivTwoImgObj (C : NormalChainComplex B) (n : ℤ) :
    C.hkerObj n ≌ twoImgObj (C.dinversion n) := by
  let hex := (twoCoker_isTwoCokernel (C.dinversion n)).exists_equivalence
    (C.homologyPureConfig n).isTwoCokernel_h
  have _ : IsEquivalence (Classical.choose hex) := (Classical.choose_spec hex).1
  exact ((isTwoKernel_iff_of_comp_isTwoMono _ (Classical.choose_spec hex).2.some
    (IsEquivalence.isTwoMono _)).1 (twoKer_isTwoKernel _)).equivOfIsTwoKernel
    (twoImg_isTwoKernel (C.dinversion n))
/-- The canonical homology comparison `C.homologyComparison n : C.hcokerObj n ⟶ C.hkerObj n`. -/
noncomputable def homologyComparison (C : NormalChainComplex B) (n : ℤ) :
    C.hcokerObj n ⟶ C.hkerObj n := (C.homologyPureConfig n).pureSnakeComparison
/-- `C.homologyComparison n` is an internal equivalence iff `C.dinversion n` is normal. -/
theorem isEquivalence_homologyComparison_iff (C : NormalChainComplex B) (n : ℤ) :
    IsEquivalence (C.homologyComparison n) ↔ IsNormal1Cell (C.dinversion n) :=
  (C.homologyPureConfig n).isEquivalence_pureSnakeComparison_iff
/-- Graded objects obtained by padding `K, X, R` in degrees `2, 1, 0` with `Z`. -/
def padPairObj (Z K X R : B) : ℤ → B
  | .ofNat 2 => K | .ofNat 1 => X | .ofNat 0 => R | _ => Z
/-- Computable constructor padding `(f, g)` with `(Z, n0)`. -/
def mkPadComplex (Z : B) (n0 : ∀ A C : B, A ⟶ C) (hn0 : ∀ A C : B, IsEssNull (n0 A C))
    {K X R : B} {f : K ⟶ X} {g : X ⟶ R} (hf : IsNormal1Cell f) (hg : IsNormal1Cell g)
    (hfg : IsEssNull (f ≫ g)) : NormalChainComplex B where
  X := padPairObj Z K X R
  d | .ofNat 2 => f | .ofNat 1 => g | n => n0 (padPairObj Z K X R n) (padPairObj Z K X R (n - 1))
  normal
    | .ofNat 2 => hf | .ofNat 1 => hg
    | .ofNat 0 | .ofNat (_ + 3) | .negSucc _ => (hn0 _ _).isNormal1Cell
  comp_null
    | .ofNat 2 => hfg | .ofNat 1 => (hn0 R Z).comp_left g
    | .ofNat 0 | .ofNat (_ + 3) | .negSucc _ => (hn0 _ _).comp_right _
/-- Pad a composable pair `(f, g)` of normal morphisms with `f ≫ g` essentially null into a
`NormalChainComplex B` supported in degrees `2, 1, 0`. -/
noncomputable abbrev ofComposablePair {K X R : B} {f : K ⟶ X} {g : X ⟶ R}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g)) :
    NormalChainComplex B := mkPadComplex (bizeroObj B) nullHom isEssNull_nullHom hf hg hfg
theorem ofComposablePair_isNormal1Cell_dinversion_one {K X R : B} {f : K ⟶ X} {g : X ⟶ R}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g)) :
    IsNormal1Cell ((ofComposablePair hf hg hfg).dinversion 1) ↔
      IsNormal1Cell (Papers.arxiv_2609_06428.dinversion f g) := by
  have hd : (ofComposablePair hf hg hfg).dSucc 1 = f := Bicategory.Strict.comp_id f
  change IsNormal1Cell (twoKer g ≫ twoCoker ((ofComposablePair hf hg hfg).dSucc 1)) ↔
    IsNormal1Cell (twoKer g ≫ twoCoker f); rw [hd]; rfl

end NormalChainComplex

theorem isHomologicallySelfDual_iff : IsHomologicallySelfDual B ↔
    ∀ ⦃K X R : B⦄ {m : K ⟶ X} {e : X ⟶ R}, IsNormalTwoMono m → IsNormalTwoEpi e →
      IsEssNull (m ≫ e) → IsNormal1Cell (dinversion m e) :=
  ⟨fun h ↦ h.isNormal1Cell_dinversion_of_isEssNull, fun h ↦ ⟨h⟩⟩
private lemma isNormal1Cell_unop_dinversion_iff {K X R : Bᵒᵖ} (m : K ⟶ X) (e : X ⟶ R) :
    IsNormal1Cell (dinversion m e).unop ↔ IsNormal1Cell (dinversion e.unop m.unop) :=
  isNormal1Cell_comp_iff_of_ker_coker
    ((isTwoCokernel_op_iff m.unop (twoCoker m).unop).1 (twoCoker_isTwoCokernel m))
    (twoKer_isTwoKernel m.unop)
    ((isTwoKernel_op_iff (twoKer e).unop e.unop).1 (twoKer_isTwoKernel e))
    (twoCoker_isTwoCokernel e.unop)
private lemma isNormal1Cell_unop_iff {A C : Bᵒᵖ} (f : A ⟶ C) :
    IsNormal1Cell f.unop ↔ IsNormal1Cell f := (isNormal1Cell_op_iff f.unop).symm
/-- Homological self-duality is self-dual under 1-cell opposition `Bᵒᵖ`. -/
instance instIsHomologicallySelfDualOpposite [IsHomologicallySelfDual B] :
    IsHomologicallySelfDual Bᵒᵖ where
  isNormal1Cell_dinversion_of_isEssNull _ _ _ m e hm he hme := by
    rw [← isNormal1Cell_unop_iff (dinversion m e), isNormal1Cell_unop_dinversion_iff]
    exact IsHomologicallySelfDual.isNormal1Cell_dinversion_of_isEssNull
      ((isNormalTwoEpi_op_iff e.unop).1 he) ((isNormalTwoMono_op_iff m.unop).1 hm)
      ((isEssNull_op_iff (e.unop ≫ m.unop)).1 hme)
/-- In a homologically self-dual 2-category, `twoKer g ≫ twoCoker f` is normal for composable
normal morphisms `(f, g)` with `f ≫ g` essentially null. -/
theorem isNormal1Cell_twoKer_comp_twoCoker [IsHomologicallySelfDual B] {A C D : B}
    {f : A ⟶ C} {g : C ⟶ D} (hf : IsNormal1Cell f) (hg : IsNormal1Cell g)
    (hfg : IsEssNull (f ≫ g)) : IsNormal1Cell (twoKer g ≫ twoCoker f) :=
  (isNormal1Cell_comp_iff_of_ker_coker (twoKer_isTwoKernel_twoCoim hg)
    (twoKer_isTwoKernel (twoCoim g)) (twoCoker_isTwoCokernel_twoImg hf)
    (twoCoker_isTwoCokernel (twoImg f))).2
      (IsHomologicallySelfDual.isNormal1Cell_dinversion_of_isEssNull
        (twoImg_isNormalTwoMono f) (twoCoim_isNormalTwoEpi g)
        (isEssNull_twoImg_comp_twoCoim hf hg hfg))
/-- In a homologically self-dual 2-category, `P.dinversion` is normal for every pure configuration
`P`. -/
theorem PureConfiguration.isNormal1Cell_dinversion [IsHomologicallySelfDual B]
    (P : PureConfiguration B) : IsNormal1Cell P.dinversion :=
  (isNormal1Cell_comp_iff_of_ker_coker P.botExact.1 (twoKer_isTwoKernel P.d)
    P.topExact.2 (twoCoker_isTwoCokernel P.a)).2
      (IsHomologicallySelfDual.isNormal1Cell_dinversion_of_isEssNull
        ((isNormalTwoMono_iff P.a).2 ⟨P.C, P.b, P.topExact.1⟩)
        ((isNormalTwoEpi_iff P.d).2 ⟨P.X, P.c, P.botExact.2⟩) P.isEssNull_a_comp_d)
/-- Three-way characterization of homological self-duality via homology and pure configurations. -/
theorem isHomologicallySelfDual_tfae : List.TFAE [IsHomologicallySelfDual B,
    ∀ (C : NormalChainComplex B) (n : ℤ), IsEquivalence (C.homologyComparison n),
    ∀ P : PureConfiguration B, IsEquivalence P.pureSnakeComparison] := by
  tfae_have 1 → 2 := fun _ C n ↦ (C.isEquivalence_homologyComparison_iff n).2
    (isNormal1Cell_twoKer_comp_twoCoker (C.normal_dSucc n) (C.normal n) (C.dSucc_comp_isEssNull n))
  tfae_have 2 → 1 := fun h ↦ ⟨fun K X R m e hm he hme ↦ by
    let C := NormalChainComplex.ofComposablePair hm.isNormal1Cell he.isNormal1Cell hme
    exact (NormalChainComplex.ofComposablePair_isNormal1Cell_dinversion_one hm.isNormal1Cell
      he.isNormal1Cell hme).1 ((C.isEquivalence_homologyComparison_iff 1).1 (h C 1))⟩
  tfae_have 1 → 3 := fun _ P ↦
    P.isEquivalence_pureSnakeComparison_iff.2 P.isNormal1Cell_dinversion
  tfae_have 3 → 1 := fun h ↦ ⟨fun K X R m e hm he hme ↦
    (PureConfiguration.ofAntinormalZero hm he hme).isEquivalence_pureSnakeComparison_iff.1 (h _)⟩
  tfae_finish
/-- The Pure Snake Lemma (comparison equivalence): in a homologically self-dual 2-category,
`P.pureSnakeComparison : twoCokerObj P.f ⟶ twoKerObj P.h` is an internal equivalence. -/
instance PureConfiguration.isEquivalence_pureSnakeComparison [IsHomologicallySelfDual B]
    (P : PureConfiguration B) : IsEquivalence P.pureSnakeComparison :=
  P.isEquivalence_pureSnakeComparison_iff.2 P.isNormal1Cell_dinversion
/-- The Pure Snake Lemma (left exactness): `(P.f, P.dinversion)` is a 2-exact pair. -/
theorem PureConfiguration.isTwoExactPair_f_dinversion [IsHomologicallySelfDual B]
    (P : PureConfiguration B) : IsTwoExactPair P.f P.dinversion := by
  obtain ⟨u, -, ⟨α⟩⟩ := (twoKer_isTwoKernel P.dinversion).exists_equivalence P.isTwoKernel_f
  exact (isTwoExactPair_iff_isEssNull_dinversion P.isNormalTwoMono_f.isNormal1Cell
    P.isNormal1Cell_dinversion P.isTwoKernel_f.comp_isEssNull).2
      (((twoCoker_comp_isEssNull P.f).comp_left u).of_iso
        ((α_ u P.f (twoCoker P.f)).symm ≪≫ whiskerRightIso α.symm (twoCoker P.f)))
/-- The Pure Snake Lemma (right exactness): `(P.dinversion, P.h)` is a 2-exact pair. -/
theorem PureConfiguration.isTwoExactPair_dinversion_h [IsHomologicallySelfDual B]
    (P : PureConfiguration B) : IsTwoExactPair P.dinversion P.h :=
  (isTwoExactPair_op_iff P.dinversion P.h).1 P.op.isTwoExactPair_f_dinversion
/-- First induced 1-morphism `twoCokerObj a ⟶ twoCokerObj (a ≫ c)` of the Third Isomorphism
sequence. -/
noncomputable def thirdIsoCokerLeft {A X Y : B} (a : A ⟶ X) (c : X ⟶ Y) :
    twoCokerObj a ⟶ twoCokerObj (a ≫ c) := twoCokerMap a (a ≫ c) (𝟙 A) c (λ_ (a ≫ c)).symm
/-- Second induced 1-morphism `twoCokerObj (a ≫ c) ⟶ twoCokerObj c` of the Third Isomorphism
sequence. -/
noncomputable def thirdIsoCokerRight {A X Y : B} (a : A ⟶ X) (c : X ⟶ Y) :
    twoCokerObj (a ≫ c) ⟶ twoCokerObj c := twoCokerMap (a ≫ c) c a (𝟙 Y) (ρ_ (a ≫ c))
/-- First induced 1-morphism `twoKerObj p ⟶ twoKerObj (p ≫ q)` of the dual Third Isomorphism
sequence. -/
noncomputable def thirdIsoKerLeft {X Y Z : B} (p : X ⟶ Y) (q : Y ⟶ Z) :
    twoKerObj p ⟶ twoKerObj (p ≫ q) := twoKerMap p (p ≫ q) (𝟙 X) q (λ_ (p ≫ q)).symm
/-- Second induced 1-morphism `twoKerObj (p ≫ q) ⟶ twoKerObj q` of the dual Third Isomorphism
sequence. -/
noncomputable def thirdIsoKerRight {X Y Z : B} (p : X ⟶ Y) (q : Y ⟶ Z) :
    twoKerObj (p ≫ q) ⟶ twoKerObj q := twoKerMap (p ≫ q) q p (𝟙 Z) (ρ_ (p ≫ q))
/-- The Third Isomorphism Property characterizing homological self-duality. -/
theorem isHomologicallySelfDual_tfae_thirdIso : List.TFAE [IsHomologicallySelfDual B,
    ∀ ⦃A X Y : B⦄ (a : A ⟶ X) (c : X ⟶ Y), IsTotallyNormalMonoSeq a c →
      IsShortTwoExact (thirdIsoCokerLeft a c) (thirdIsoCokerRight a c),
    ∀ ⦃X Y Z : B⦄ (p : X ⟶ Y) (q : Y ⟶ Z), IsTotallyNormalEpiSeq p q →
      IsShortTwoExact (thirdIsoKerLeft p q) (thirdIsoKerRight p q)] := by
  tfae_have 1 → 2 := fun _ A X Y a c h ↦ by
    let P : PureConfiguration B :=
      { A := A, Y := Y, C := twoCokerObj (a ≫ c), X := X, Z := twoCokerObj c, a := a ≫ c
        b := twoCoker (a ≫ c), topExact := h.2.2.isShortTwoExact_twoCoker, c := c, d := twoCoker c
        botExact := h.2.1.isShortTwoExact_twoCoker, f := a, h := thirdIsoCokerRight a c
        θf := Iso.refl _, θh := (twoCokerMapIso (a ≫ c) c a (𝟙 Y) (ρ_ _)).symm ≪≫ λ_ (twoCoker c) }
    exact P.isNormalTwoEpi_h.isShortTwoExact_of_isTwoKernel ((twoKer_isTwoKernel _).of_equiv_left
      P.pureSnakeComparison ((twoCoker_isTwoEpi a).isoOfCompIso
        ((twoCokerMapIso a (a ≫ c) (𝟙 A) c (λ_ _).symm).symm ≪≫ P.pureSnakeComparisonIso.symm)))
  tfae_have 2 → 1 := fun h2 ↦ ⟨fun K X R m e hm he hme ↦ by
    let t := twoKerLift e m hme; let α := twoKerLiftIso e m hme
    have hse := h2 t (twoKer e) ⟨isNormalTwoMono_of_comp_isTwoMono α (twoKer_isTwoMono e) hm,
      twoKer_isNormalTwoMono e, hm.of_iso α⟩
    exact (isNormal1Cell_comp_iff_of_ker_coker (twoKer_isTwoKernel e) (twoKer_isTwoKernel e)
      ((twoCoker_isTwoCokernel m).of_iso α) (twoCoker_isTwoCokernel (t ≫ twoKer e))).2
      ((isNormal1Cell_iff _).2 ⟨twoCokerObj t, twoCoker t, thirdIsoCokerLeft t (twoKer e),
        twoCoker_isNormalTwoEpi t, (isNormalTwoMono_iff _).2 ⟨_, _, hse.1⟩,
        ⟨twoCokerMapIso t (t ≫ twoKer e) (𝟙 K) (twoKer e) (λ_ (t ≫ twoKer e)).symm⟩⟩)⟩
  tfae_have 1 → 3 := fun _ X Y Z p q h ↦ by
    let P : PureConfiguration B :=
      { A := twoKerObj p, Y := X, C := Y, X := twoKerObj (p ≫ q), Z := Z, a := twoKer p, b := p
        topExact := h.1.isShortTwoExact_twoKer, c := twoKer (p ≫ q), d := p ≫ q
        botExact := h.2.2.isShortTwoExact_twoKer, f := thirdIsoKerLeft p q, h := q, θh := Iso.refl _
        θf := (ρ_ (twoKer p)).symm ≪≫ twoKerMapIso p (p ≫ q) (𝟙 X) q (λ_ (p ≫ q)).symm }
    exact P.isNormalTwoMono_f.isShortTwoExact_of_isTwoCokernel
      ((twoCoker_isTwoCokernel _).of_equiv_right P.pureSnakeComparison
        ((twoKer_isTwoMono q).isoOfCompIso ((twoKerMapIso (p ≫ q) q p (𝟙 Z) (ρ_ _)).symm ≪≫
          P.pureSnakeComparisonIso.symm ≪≫
          (α_ (twoCoker (thirdIsoKerLeft p q)) P.pureSnakeComparison (twoKer q)).symm)))
  tfae_have 3 → 1 := fun h3 ↦ ⟨fun K X R m e hm he hme ↦ by
    let r := twoCokerDesc m e hme; let α := twoCokerDescIso m e hme
    have hse := h3 (twoCoker m) r ⟨twoCoker_isNormalTwoEpi m,
      isNormalTwoEpi_of_comp_isTwoEpi α (twoCoker_isTwoEpi m) he, he.of_iso α⟩
    exact (isNormal1Cell_comp_iff_of_ker_coker ((twoKer_isTwoKernel e).of_iso α)
      (twoKer_isTwoKernel (twoCoker m ≫ r)) (twoCoker_isTwoCokernel m)
      (twoCoker_isTwoCokernel m)).2 ((isNormal1Cell_iff _).2
        ⟨twoKerObj r, thirdIsoKerRight (twoCoker m) r, twoKer r,
          (isNormalTwoEpi_iff _).2 ⟨_, _, hse.2⟩, twoKer_isNormalTwoMono r,
          ⟨twoKerMapIso (twoCoker m ≫ r) r (twoCoker m) (𝟙 R) (ρ_ (twoCoker m ≫ r))⟩⟩)⟩
  tfae_finish
/-- Minimal-hypothesis exactness via homology given normality of `twoKer g ≫ twoCoker f`. -/
theorem exactness_via_homology_of_isNormal1Cell_tfae {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g))
    (hp : IsNormal1Cell (twoKer g ≫ twoCoker f)) :
    List.TFAE [IsTwoEpi (twoKerLift g f hfg), IsTwoMono (twoCokerDesc f g hfg),
      IsTwoExactPair f g, IsTrivialObj (twoImgObj (twoKer g ≫ twoCoker f))] := by
  tfae_have 3 ↔ 4 := by
    rw [isTwoExactPair_iff_isEssNull_dinversion hf hg hfg, hp.isEssNull_iff_isTrivialObj_twoImgObj]
  tfae_have 1 → 3 := fun he ↦ (isTwoExactPair_iff_isEssNull_dinversion hf hg hfg).2
    (((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker f) (twoKerLiftIso g f hfg) he).1
      (twoCoker_isTwoCokernel f)).comp_isEssNull)
  tfae_have 3 → 1 := fun hex ↦ by
    obtain ⟨t, ht, ⟨σ⟩⟩ := hex.isTwoKernel_twoImg.exists_equivalence (twoKer_isTwoKernel g)
    have _ : IsEquivalence t := ht
    exact (hf.isNormalTwoEpi_normalCoim.isTwoEpi.comp (IsEquivalence.isTwoEpi t)).of_iso
      ((twoKer_isTwoMono g).isoOfCompIso ((twoKerLiftIso g f hfg).symm ≪≫
        (normalCoimIso f).symm ≪≫ whiskerLeftIso (normalCoim f) σ ≪≫
        (α_ (normalCoim f) t (twoKer g)).symm)).symm
  tfae_have 2 → 3 := fun hm ↦ (isTwoExactPair_iff_isEssNull_dinversion hf hg hfg).2
    (((isTwoKernel_iff_of_comp_isTwoMono (twoKer g) (twoCokerDescIso f g hfg) hm).1
      (twoKer_isTwoKernel g)).comp_isEssNull)
  tfae_have 3 → 2 := fun hex ↦ by
    have _ : IsEquivalence (coimToImg g) := hg.isEquivalence_coimToImg
    obtain ⟨t, ht, ⟨γ⟩⟩ := (twoCoker_isTwoCokernel f).exists_equivalence hex.isTwoCokernel_twoCoim
    have _ : IsEquivalence t := ht
    exact ((IsEquivalence.isTwoMono t).comp
      ((IsEquivalence.isTwoMono (coimToImg g)).comp (twoImg_isTwoMono g))).of_iso
      ((twoCoker_isTwoEpi f).isoOfCompIso ((twoCokerDescIso f g hfg).symm ≪≫
        (coimToImgIso g).symm ≪≫ whiskerRightIso γ (coimToImg g ≫ twoImg g) ≪≫
        α_ (twoCoker f) t (coimToImg g ≫ twoImg g))).symm
  tfae_finish
/-- Exactness via homology in a homologically self-dual 2-category. -/
theorem exactness_via_homology_tfae [IsHomologicallySelfDual B] {A C D : B} {f : A ⟶ C}
    {g : C ⟶ D} (hf : IsNormal1Cell f) (hg : IsNormal1Cell g) (hfg : IsEssNull (f ≫ g)) :
    List.TFAE [IsTwoEpi (twoKerLift g f hfg), IsTwoMono (twoCokerDesc f g hfg),
      IsTwoExactPair f g, IsTrivialObj (twoImgObj (twoKer g ≫ twoCoker f))] :=
  exactness_via_homology_of_isNormal1Cell_tfae hf hg hfg
    (isNormal1Cell_twoKer_comp_twoCoker hf hg hfg)

end HSDAndSnakeTheory

/-! ### 4. 2-Di-Exactness, Dinversion Preservation of Normality, Closure, and Grandis Homology -/

/-- A strict bicategory `B` is 2-di-exact if it is 2-z-exact (`DI1`) and every antinormal
1-morphism in `B` is normal (`DI2`). -/
class IsTwoDiExact (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] : Prop
    extends IsTwoZExact B where
  /-- Condition `(DI2)`: every antinormal 1-morphism is normal. -/
  isNormal1Cell_of_isAntinormal1Cell :
    ∀ ⦃A C : B⦄ {f : A ⟶ C}, IsAntinormal1Cell f → IsNormal1Cell f

/-- Condition `(DPN)` (*dinversion preserves normality*): for every antinormal pair `(m, e)` in a
2-z-exact 2-category `B`, `m ≫ e` is normal if and only if `dinversion m e` is normal. -/
class DinversionPreservesNormality (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [IsTwoZExact B] : Prop where
  /-- `m ≫ e` is normal iff `dinversion m e` is normal for every antinormal pair `(m, e)`. -/
  isNormal1Cell_comp_iff_dinversion : ∀ ⦃K X R : B⦄ {m : K ⟶ X} {e : X ⟶ R},
    IsNormalTwoMono m → IsNormalTwoEpi e → (IsNormal1Cell (m ≫ e) ↔ IsNormal1Cell (dinversion m e))

/-- Condition `(NEC)`: normal 2-epimorphisms in `B` are closed under composition. -/
class IsNormalTwoEpiClosed (B : Type u) [Bicategory.{w, v} B] [HasStrongBizero B] : Prop where
  /-- The composite of two normal 2-epimorphisms is a normal 2-epimorphism. -/
  comp : ∀ ⦃A C D : B⦄ {e₁ : A ⟶ C} {e₂ : C ⟶ D},
    IsNormalTwoEpi e₁ → IsNormalTwoEpi e₂ → IsNormalTwoEpi (e₁ ≫ e₂)

/-- Dual closure condition: normal 2-monomorphisms in `B` are closed under composition. -/
class IsNormalTwoMonoClosed (B : Type u) [Bicategory.{w, v} B] [HasStrongBizero B] : Prop where
  /-- The composite of two normal 2-monomorphisms is a normal 2-monomorphism. -/
  comp : ∀ ⦃A C D : B⦄ {m₁ : A ⟶ C} {m₂ : C ⟶ D},
    IsNormalTwoMono m₁ → IsNormalTwoMono m₂ → IsNormalTwoMono (m₁ ≫ m₂)

/-- A 2-Grandis-homological 2-category is a 2-z-exact strict bicategory whose normal
2-monomorphisms and normal 2-epimorphisms are each closed under composition, and in which every
antinormal composite `m ≫ e` whose `twoKer e` factors through `m` is normal. -/
class IsTwoGrandisHomological (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] : Prop
    extends IsTwoZExact B where
  /-- Closure of normal 2-monomorphisms under composition. -/
  normalTwoMonoClosed : IsNormalTwoMonoClosed B
  /-- Closure of normal 2-epimorphisms under composition. -/
  normalTwoEpiClosed : IsNormalTwoEpiClosed B
  /-- Every antinormal composite `m ≫ e` for which `twoKer e` factors through `m` is normal. -/
  isNormal1Cell_of_twoKer_factors : ∀ ⦃K X R : B⦄ {m : K ⟶ X} {e : X ⟶ R},
    IsNormalTwoMono m → IsNormalTwoEpi e →
      (∃ u : twoKerObj e ⟶ K, Nonempty (twoKer e ≅ u ≫ m)) → IsNormal1Cell (m ≫ e)

attribute [instance] IsTwoGrandisHomological.normalTwoMonoClosed
attribute [instance] IsTwoGrandisHomological.normalTwoEpiClosed

section ClosureProps

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

theorem isNormalTwoEpiClosed_iff : IsNormalTwoEpiClosed B ↔ ∀ ⦃A C D : B⦄ {e₁ : A ⟶ C}
    {e₂ : C ⟶ D}, IsNormalTwoEpi e₁ → IsNormalTwoEpi e₂ → IsNormalTwoEpi (e₁ ≫ e₂) :=
  ⟨fun h ↦ h.comp, fun h ↦ ⟨h⟩⟩
theorem isNormalTwoMonoClosed_iff : IsNormalTwoMonoClosed B ↔ ∀ ⦃A C D : B⦄ {m₁ : A ⟶ C}
    {m₂ : C ⟶ D}, IsNormalTwoMono m₁ → IsNormalTwoMono m₂ → IsNormalTwoMono (m₁ ≫ m₂) :=
  ⟨fun h ↦ h.comp, fun h ↦ ⟨h⟩⟩
/-- Normal 2-epimorphism closure in `Bᵒᵖ` from normal 2-monomorphism closure in `B`. -/
instance instIsNormalTwoEpiClosedOpposite [IsNormalTwoMonoClosed B] : IsNormalTwoEpiClosed Bᵒᵖ where
  comp _ _ _ e₁ e₂ h₁ h₂ := (isNormalTwoEpi_op_iff (e₂.unop ≫ e₁.unop)).2
    (IsNormalTwoMonoClosed.comp ((isNormalTwoEpi_op_iff e₂.unop).1 h₂)
      ((isNormalTwoEpi_op_iff e₁.unop).1 h₁))
/-- Normal 2-monomorphism closure in `Bᵒᵖ` from normal 2-epimorphism closure in `B`. -/
instance instIsNormalTwoMonoClosedOpposite [IsNormalTwoEpiClosed B] :
    IsNormalTwoMonoClosed Bᵒᵖ where
  comp _ _ _ m₁ m₂ h₁ h₂ := (isNormalTwoMono_op_iff (m₂.unop ≫ m₁.unop)).2
    (IsNormalTwoEpiClosed.comp ((isNormalTwoMono_op_iff m₂.unop).1 h₂)
      ((isNormalTwoMono_op_iff m₁.unop).1 h₁))
@[simp, grind =]
theorem isNormalTwoEpiClosed_op_iff : IsNormalTwoEpiClosed Bᵒᵖ ↔ IsNormalTwoMonoClosed B :=
  ⟨fun h ↦ ⟨fun _ _ _ m₁ m₂ h₁ h₂ ↦ (isNormalTwoEpi_op_iff (m₁ ≫ m₂)).1
      (@IsNormalTwoEpiClosed.comp Bᵒᵖ _ _ h _ _ _ m₂.op m₁.op
        ((isNormalTwoEpi_op_iff m₂).2 h₂) ((isNormalTwoEpi_op_iff m₁).2 h₁))⟩,
   fun _ ↦ inferInstance⟩
@[simp, grind =]
theorem isNormalTwoMonoClosed_op_iff : IsNormalTwoMonoClosed Bᵒᵖ ↔ IsNormalTwoEpiClosed B :=
  ⟨fun h ↦ ⟨fun _ _ _ e₁ e₂ h₁ h₂ ↦ (isNormalTwoMono_op_iff (e₁ ≫ e₂)).1
      (@IsNormalTwoMonoClosed.comp Bᵒᵖ _ _ h _ _ _ e₂.op e₁.op
        ((isNormalTwoMono_op_iff e₂).2 h₂) ((isNormalTwoMono_op_iff e₁).2 h₁))⟩,
   fun _ ↦ inferInstance⟩

end ClosureProps

section DiExactAndDPNProps

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

theorem isTwoDiExact_iff [HasStrongBizero B] : IsTwoDiExact B ↔ IsTwoZExact B ∧
    ∀ ⦃A C : B⦄ {f : A ⟶ C}, IsAntinormal1Cell f → IsNormal1Cell f :=
  ⟨fun h ↦ ⟨h.toIsTwoZExact, h.isNormal1Cell_of_isAntinormal1Cell⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsTwoZExact := h₁, isNormal1Cell_of_isAntinormal1Cell := h₂ }⟩
/-- 2-di-exactness is self-dual under 1-cell opposition `Bᵒᵖ`. -/
instance instIsTwoDiExactOpposite [IsTwoDiExact B] : IsTwoDiExact Bᵒᵖ where
  isNormal1Cell_of_isAntinormal1Cell _ _ f hf := (isNormal1Cell_op_iff f.unop).2
    (IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell ((isAntinormal1Cell_op_iff f.unop).1 hf))
/-- In a 2-di-exact 2-category, the dinversion of every composable pair is normal. -/
theorem IsTwoDiExact.isNormal1Cell_dinversion [IsTwoDiExact B] {K X R : B}
    (m : K ⟶ X) (e : X ⟶ R) : IsNormal1Cell (dinversion m e) :=
  IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell (dinversion_isAntinormal1Cell m e)
/-- Every 2-di-exact 2-category is homologically self-dual. -/
instance (priority := 100) IsTwoDiExact.instIsHomologicallySelfDual [IsTwoDiExact B] :
    IsHomologicallySelfDual B where
  isNormal1Cell_dinversion_of_isEssNull _ _ _ m e _ _ _ := IsTwoDiExact.isNormal1Cell_dinversion m e
/-- Every 2-di-exact 2-category satisfies `DinversionPreservesNormality`. -/
instance (priority := 100) IsTwoDiExact.dinversionPreservesNormality [IsTwoDiExact B] :
    DinversionPreservesNormality B where
  isNormal1Cell_comp_iff_dinversion _ X _ m e hm he :=
    ⟨fun _ ↦ IsTwoDiExact.isNormal1Cell_dinversion m e,
     fun _ ↦ IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell
      ((isAntinormal1Cell_iff (m ≫ e)).2 ⟨X, m, e, hm, he, ⟨Iso.refl _⟩⟩)⟩

section WithZExact

variable [IsTwoZExact B]

theorem dinversionPreservesNormality_iff : DinversionPreservesNormality B ↔
    ∀ ⦃K X R : B⦄ {m : K ⟶ X} {e : X ⟶ R}, IsNormalTwoMono m → IsNormalTwoEpi e →
      (IsNormal1Cell (m ≫ e) ↔ IsNormal1Cell (dinversion m e)) :=
  ⟨fun h ↦ h.isNormal1Cell_comp_iff_dinversion, fun h ↦ ⟨h⟩⟩
/-- `DinversionPreservesNormality` is self-dual under 1-cell opposition `Bᵒᵖ`. -/
instance instDinversionPreservesNormalityOpposite [DinversionPreservesNormality B] :
    DinversionPreservesNormality Bᵒᵖ where
  isNormal1Cell_comp_iff_dinversion _ _ _ m e hm he := by
    rw [← isNormal1Cell_unop_iff (m ≫ e), ← isNormal1Cell_unop_iff (dinversion m e),
      isNormal1Cell_unop_dinversion_iff]
    exact DinversionPreservesNormality.isNormal1Cell_comp_iff_dinversion
      ((isNormalTwoEpi_op_iff e.unop).1 he) ((isNormalTwoMono_op_iff m.unop).1 hm)
/-- Every 2-z-exact 2-category satisfying `DinversionPreservesNormality` is homologically
self-dual. -/
instance (priority := 100) DinversionPreservesNormality.isHomologicallySelfDual
    [DinversionPreservesNormality B] : IsHomologicallySelfDual B where
  isNormal1Cell_dinversion_of_isEssNull _ _ _ _ _ hm he hme :=
    (DinversionPreservesNormality.isNormal1Cell_comp_iff_dinversion hm he).1 hme.isNormal1Cell
/-- For a short 2-exact sequence `(a, b)` in a 2-z-exact 2-category satisfying
`DinversionPreservesNormality` and any `g : X ⟶ Y`, `twoKer g ≫ b` is normal iff
`a ≫ twoCoim g` is normal. -/
theorem isNormal1Cell_twoKer_comp_iff_comp_twoCoim [DinversionPreservesNormality B]
    {A X C Y : B} {a : A ⟶ X} {b : X ⟶ C} (hab : IsShortTwoExact a b) (g : X ⟶ Y) :
    IsNormal1Cell (twoKer g ≫ b) ↔ IsNormal1Cell (a ≫ twoCoim g) := by
  have hb : IsNormalTwoEpi b := (isNormalTwoEpi_iff b).2 ⟨A, a, hab.2⟩
  rw [DinversionPreservesNormality.isNormal1Cell_comp_iff_dinversion (twoKer_isNormalTwoMono g) hb]
  exact isNormal1Cell_comp_iff_of_ker_coker (twoKer_isTwoKernel b) hab.1
    (twoCoim_isTwoCokernel g) (twoCoim_isTwoCokernel g)
private lemma exists_twoKer_factor_iff_isEssNull_dinversion {K X R : B} {m : K ⟶ X} {e : X ⟶ R}
    (hm : IsNormalTwoMono m) :
    (∃ u : twoKerObj e ⟶ K, Nonempty (twoKer e ≅ u ≫ m)) ↔ IsEssNull (dinversion m e) :=
  let hmk := hm.isTwoKernel_of_isTwoCokernel (twoCoker_isTwoCokernel m)
  ⟨fun ⟨u, ⟨α⟩⟩ ↦ ((twoCoker_comp_isEssNull m).comp_left u).of_iso
      ((α_ u m (twoCoker m)).symm ≪≫ whiskerRightIso α.symm (twoCoker m)),
   fun h0 ↦ hmk.exists_factor (twoKer e) h0⟩
/-- In a 2-z-exact 2-category, `IsTwoGrandisHomological B` is equivalent to homological
self-duality together with closure of normal 2-monomorphisms and normal 2-epimorphisms under
composition. -/
theorem isTwoGrandisHomological_iff : IsTwoGrandisHomological B ↔
    IsHomologicallySelfDual B ∧ IsNormalTwoMonoClosed B ∧ IsNormalTwoEpiClosed B := by
  refine ⟨fun hG ↦ ⟨⟨fun K X R m e hm he hme ↦ ?_⟩,
      hG.normalTwoMonoClosed, hG.normalTwoEpiClosed⟩,
    fun ⟨hHSD, hM, hE⟩ ↦
      { normalTwoMonoClosed := hM, normalTwoEpiClosed := hE
        isNormal1Cell_of_twoKer_factors := fun K X R m e hm he hfac ↦ ?_ }⟩
  · obtain ⟨u, v, hu, hv, ⟨hiso⟩⟩ := exists_equiv_dinversion_dinversion hm he
    have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
    have h0 := (IsEquivalence.isTwoMono v).reflectsNull _
      ((IsEquivalence.isTwoEpi u).coreflectsNull _ (hme.of_iso hiso))
    exact @IsTwoGrandisHomological.isNormal1Cell_of_twoKer_factors B _ _ hG _ _ _
      (twoKer e) (twoCoker m) (twoKer_isNormalTwoMono e) (twoCoker_isNormalTwoEpi m)
      ((exists_twoKer_factor_iff_isEssNull_dinversion (twoKer_isNormalTwoMono e)).2 h0)
  · obtain ⟨u, v, hu, hv, ⟨hiso⟩⟩ := exists_equiv_dinversion_dinversion hm he
    have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
    exact (isNormal1Cell_iff_comp_equiv u v hiso).2
      (@IsHomologicallySelfDual.isNormal1Cell_dinversion_of_isEssNull B _ _ _ hHSD _ _ _
        (twoKer e) (twoCoker m) (twoKer_isNormalTwoMono e) (twoCoker_isNormalTwoEpi m)
        ((exists_twoKer_factor_iff_isEssNull_dinversion hm).1 hfac))

end WithZExact

/-- Every 2-Grandis-homological 2-category is homologically self-dual. -/
instance (priority := 100) IsTwoGrandisHomological.instIsHomologicallySelfDual
    [hG : IsTwoGrandisHomological B] : IsHomologicallySelfDual B :=
  ((isTwoGrandisHomological_iff (B := B)).1 hG).1
/-- `IsTwoGrandisHomological` is self-dual under 1-cell opposition `Bᵒᵖ`. -/
instance instIsTwoGrandisHomologicalOpposite [IsTwoGrandisHomological B] :
    IsTwoGrandisHomological Bᵒᵖ :=
  (isTwoGrandisHomological_iff (B := Bᵒᵖ)).2 ⟨inferInstance, inferInstance, inferInstance⟩

end DiExactAndDPNProps

end Papers.arxiv_2609_06428

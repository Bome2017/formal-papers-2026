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

public import Papers.arxiv_2609_06428.SnakeLemma

/-!
# 2-Naturality of the Pure Snake Comparison and the Snake Sequence

This module formalizes Section 7 (`\label{S:Naturality}`) of Caviglia–Mesiti–Van der Linden,
*A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

1. **Morphisms of pure configurations and induced verticals** (`\label{SS:PureConfigurations}`,
   `\label{Def:MorphismPure}`, `\label{L:InducedVerticals}`): `PureConfigurationMorphism`, unique
   reflection/coreflection of the left and right vertical 2-isomorphisms `πf` and `πh`, and the
   induced 1-morphisms `cokerMap` on `twoCokerObj P.f` and `kerMap` on `twoKerObj P.h`.
2. **2-naturality of the Pure Snake comparison** (`\label{SS:NaturalComparison}`,
   `\label{T:NaturalComparison}`, `\label{Rem Natural Comparison Cost}`): unique existence of the
   naturality 2-isomorphism `naturalComparisonIso` relating `P.pureSnakeComparison` and
   `P'.pureSnakeComparison` in any 2-z-exact strict bicategory, together with its homologically
   self-dual specialization where both comparisons are internal equivalences.
3. **Morphisms of snake ladders and 2-naturality of the snake sequence**
   (`\label{SS:NaturalSnake}`, `\label{Def:MorphismLadder}`, `\label{T:NaturalSnake}`,
   `\label{Rem Naturality Choices}`): `SnakeLadderMorphism`, the six induced maps
   `kerMapA`, `kerMapB`, `kerMapC`, `cokerMapX`, `cokerMapY`, `cokerMapZ`, the four outer
   naturality 2-isomorphisms, short-row connecting naturality `natIsoConnectingShort` across the
   three pure configurations `P₁, P₂, P₃`, functoriality of `reducedShortLadder` using both cube
   coherences `compatLeft` and `compatRight`, general connecting naturality `natIsoConnecting`,
   the full five-square **2-Naturality of the Snake Lemma** `naturality_snake`, and invariance
   under 2-isomorphic choices of connecting 1-morphisms.

## Main declarations

- `PureConfigurationMorphism`, `PureConfigurationMorphism.existsUnique_πf`,
  `PureConfigurationMorphism.πf`, `PureConfigurationMorphism.existsUnique_πf_spec`,
  `PureConfigurationMorphism.existsUnique_πh`, `PureConfigurationMorphism.πh`,
  `PureConfigurationMorphism.existsUnique_πh_spec`
- `PureConfigurationMorphism.cokerMap`, `PureConfigurationMorphism.cokerMapIso`,
  `PureConfigurationMorphism.kerMap`, `PureConfigurationMorphism.kerMapIso`,
  `PureConfigurationMorphism.existsUnique_naturalComparisonIso`,
  `PureConfigurationMorphism.naturalComparisonIso`,
  `PureConfigurationMorphism.existsUnique_naturalComparisonIso_hsd`
- `pasteSquare`, `twoCoimMap`, `twoImgMap`, `SnakeLadderMorphism`,
  `SnakeLadderMorphism.kerMapA`, `SnakeLadderMorphism.kerMapB`, `SnakeLadderMorphism.kerMapC`,
  `SnakeLadderMorphism.cokerMapX`, `SnakeLadderMorphism.cokerMapY`, `SnakeLadderMorphism.cokerMapZ`,
  `SnakeLadderMorphism.natIsoKerA`, `SnakeLadderMorphism.natIsoKerB`,
  `SnakeLadderMorphism.natIsoCokerC`, `SnakeLadderMorphism.natIsoCokerD`
- `SnakeLadderMorphism.shortPureConfigMorphism₁`, `SnakeLadderMorphism.shortPureConfigMorphism₂`,
  `SnakeLadderMorphism.shortPureConfigMorphism₃`,
  `SnakeLadderMorphism.shortPureConfigMorphism₁_kerMap_eq`,
  `SnakeLadderMorphism.shortPureConfigMorphism₂_cokerMap_eq`,
  `SnakeLadderMorphism.natIsoConnectingShort`,
  `SnakeLadderMorphism.reducedShortLadderMorphism`, `SnakeLadderMorphism.natIsoKerCorestrictEquiv`,
  `SnakeLadderMorphism.natIsoCokerRestrictEquiv`, `SnakeLadderMorphism.natIsoConnecting`,
  `SnakeLadderMorphism.naturality_snake`, `SnakeLadderMorphism.natIsoConnecting_of_iso`

## Source correspondence

Compiled source: `snake.tex` (`arXiv:2609.06428v1`, Section 7).

- `\label{Def:MorphismPure}`: `PureConfigurationMorphism`,
  `PureConfigurationMorphism.topShortMorphism`, `PureConfigurationMorphism.botShortMorphism`.
- `\label{L:InducedVerticals}`: `PureConfigurationMorphism.existsUnique_πf`,
  `PureConfigurationMorphism.πf`, `PureConfigurationMorphism.existsUnique_πf_spec`,
  `PureConfigurationMorphism.existsUnique_πh`, `PureConfigurationMorphism.πh`,
  `PureConfigurationMorphism.existsUnique_πh_spec`.
- `\label{T:NaturalComparison}`, `\label{Rem Natural Comparison Cost}`:
  `PureConfigurationMorphism.cokerMap`, `PureConfigurationMorphism.cokerMapIso`,
  `PureConfigurationMorphism.kerMap`, `PureConfigurationMorphism.kerMapIso`,
  `PureConfigurationMorphism.existsUnique_naturalComparisonIso`,
  `PureConfigurationMorphism.naturalComparisonIso`,
  `PureConfigurationMorphism.naturalComparisonIso_spec`,
  `PureConfigurationMorphism.existsUnique_naturalComparisonIso_hsd`.
- `\label{Def:MorphismLadder}`: `SnakeLadderMorphism`.
- `\label{T:NaturalSnake}`, `\label{Rem Naturality Choices}`:
  `SnakeLadderMorphism.kerMapA`, `SnakeLadderMorphism.kerMapB`, `SnakeLadderMorphism.kerMapC`,
  `SnakeLadderMorphism.cokerMapX`, `SnakeLadderMorphism.cokerMapY`, `SnakeLadderMorphism.cokerMapZ`,
  `SnakeLadderMorphism.natIsoKerA`, `SnakeLadderMorphism.natIsoKerB`,
  `SnakeLadderMorphism.shortPureConfigMorphism₁_kerMap_eq`,
  `SnakeLadderMorphism.shortPureConfigMorphism₂_cokerMap_eq`,
  `SnakeLadderMorphism.natIsoConnectingShort`, `SnakeLadderMorphism.reducedShortLadderMorphism`,
  `SnakeLadderMorphism.natIsoKerCorestrictEquiv`, `SnakeLadderMorphism.natIsoCokerRestrictEquiv`,
  `SnakeLadderMorphism.natIsoConnecting`, `SnakeLadderMorphism.natIsoCokerC`,
  `SnakeLadderMorphism.natIsoCokerD`, `SnakeLadderMorphism.naturality_snake`,
  `SnakeLadderMorphism.natIsoConnecting_of_iso`,
  `SnakeLadderMorphism.naturality_snake_locallyDiscrete`,
  `SnakeLadderMorphism.naturality_snake_locallyDiscrete_abelian`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite

universe w v u

/-! ### 1. Morphisms of Pure Configurations and Induced Vertical 2-Cells
(`SS:PureConfigurations`) -/

section PureConfigurations

variable {B : Type u} [Bicategory.{w, v} B]

/-- A **morphism of pure configurations** `π : P ⟶ P'` (`\label{Def:MorphismPure}`) consists of a
morphism of short 2-exact sequences `(πA, πY, πC, πa, πb)` from the top row of `P` to the top row
of `P'` and a morphism of short 2-exact sequences `(πX, πY, πZ, πc, πd)` from the bottom row of `P`
to the bottom row of `P'`, sharing the same middle vertical component `πY : P.Y ⟶ P'.Y`. -/
structure PureConfigurationMorphism [HasStrongBizero B] (P P' : PureConfiguration B) where
  /-- Top-left vertical 1-morphism `P.A ⟶ P'.A`. -/
  πA : P.A ⟶ P'.A
  /-- Shared middle vertical 1-morphism `P.Y ⟶ P'.Y`. -/
  πY : P.Y ⟶ P'.Y
  /-- Top-right vertical 1-morphism `P.C ⟶ P'.C`. -/
  πC : P.C ⟶ P'.C
  /-- Bottom-left vertical 1-morphism `P.X ⟶ P'.X`. -/
  πX : P.X ⟶ P'.X
  /-- Bottom-right vertical 1-morphism `P.Z ⟶ P'.Z`. -/
  πZ : P.Z ⟶ P'.Z
  /-- Filling 2-isomorphism `P.a ≫ πY ≅ πA ≫ P'.a` of the top-left square. -/
  πa : P.a ≫ πY ≅ πA ≫ P'.a
  /-- Filling 2-isomorphism `P.b ≫ πC ≅ πY ≫ P'.b` of the top-right square. -/
  πb : P.b ≫ πC ≅ πY ≫ P'.b
  /-- Filling 2-isomorphism `P.c ≫ πY ≅ πX ≫ P'.c` of the bottom-left square. -/
  πc : P.c ≫ πY ≅ πX ≫ P'.c
  /-- Filling 2-isomorphism `P.d ≫ πZ ≅ πY ≫ P'.d` of the bottom-right square. -/
  πd : P.d ≫ πZ ≅ πY ≫ P'.d

namespace PureConfigurationMorphism

section InducedVerticals

variable [HasStrongBizero B] {P P' : PureConfiguration B} (π : PureConfigurationMorphism P P')

/-- Underlying morphism of short 2-exact sequences `(P.a, P.b) ⟶ (P'.a, P'.b)` on the top row
(`\label{Def:MorphismPure}`). -/
def topShortMorphism : ShortTwoExactMorphism P.a P.b P'.a P'.b where
  f := π.πA
  g := π.πY
  h := π.πC
  φK := π.πa
  φQ := π.πb

/-- Underlying morphism of short 2-exact sequences `(P.c, P.d) ⟶ (P'.c, P'.d)` on the bottom row
(`\label{Def:MorphismPure}`). -/
def botShortMorphism : ShortTwoExactMorphism P.c P.d P'.c P'.d where
  f := π.πX
  g := π.πY
  h := π.πZ
  φK := π.πc
  φQ := π.πd

/-- Unique existence of the induced left vertical 2-isomorphism `πf : P.f ≫ π.πX ≅ π.πA ≫ P'.f`
compatible with `P.θf`, `P'.θf`, `π.πa`, and `π.πc` (`\label{L:InducedVerticals}`). -/
theorem existsUnique_πf :
    ∃! πf : P.f ≫ π.πX ≅ π.πA ≫ P'.f,
      πf.hom ▷ P'.c =
        (α_ P.f π.πX P'.c).hom ≫ (P.f ◁ π.πc.inv) ≫ (α_ P.f P.c π.πY).inv ≫
          (P.θf.inv ▷ π.πY) ≫ π.πa.hom ≫ (π.πA ◁ P'.θf.hom) ≫ (α_ π.πA P'.f P'.c).inv := by
  let paste : (P.f ≫ π.πX) ≫ P'.c ≅ (π.πA ≫ P'.f) ≫ P'.c :=
    α_ P.f π.πX P'.c ≪≫ whiskerLeftIso P.f π.πc.symm ≪≫ (α_ P.f P.c π.πY).symm ≪≫
      whiskerRightIso P.θf.symm π.πY ≪≫ π.πa ≪≫ whiskerLeftIso π.πA P'.θf ≪≫
      (α_ π.πA P'.f P'.c).symm
  have hc' : IsTwoMono P'.c := P'.botExact.1.isTwoMono
  refine ⟨hc'.isoOfCompIso paste, hc'.isoOfCompIso_hom_whiskerRight paste, fun α hα ↦ Iso.ext ?_⟩
  exact hc'.isFaithful1Cell (hα.trans (hc'.isoOfCompIso_hom_whiskerRight paste).symm)

/-- Chosen induced left vertical 2-isomorphism `π.πf : P.f ≫ π.πX ≅ π.πA ≫ P'.f`
(`\label{L:InducedVerticals}`). -/
noncomputable def πf : P.f ≫ π.πX ≅ π.πA ≫ P'.f :=
  π.existsUnique_πf.choose

/-- Right-whiskered pasting specification for `π.πf` (`\label{L:InducedVerticals}`). -/
theorem existsUnique_πf_spec :
    π.πf.hom ▷ P'.c =
      (α_ P.f π.πX P'.c).hom ≫ (P.f ◁ π.πc.inv) ≫ (α_ P.f P.c π.πY).inv ≫
        (P.θf.inv ▷ π.πY) ≫ π.πa.hom ≫ (π.πA ◁ P'.θf.hom) ≫ (α_ π.πA P'.f P'.c).inv :=
  π.existsUnique_πf.choose_spec.1

/-- Unique existence of the induced right vertical 2-isomorphism `πh : P.h ≫ π.πZ ≅ π.πC ≫ P'.h`
compatible with `P.θh`, `P'.θh`, `π.πb`, and `π.πd` (`\label{L:InducedVerticals}`). -/
theorem existsUnique_πh :
    ∃! πh : P.h ≫ π.πZ ≅ π.πC ≫ P'.h,
      P.b ◁ πh.hom =
        (α_ P.b P.h π.πZ).inv ≫ (P.θh.hom ▷ π.πZ) ≫ π.πd.hom ≫
          (π.πY ◁ P'.θh.inv) ≫ (α_ π.πY P'.b P'.h).inv ≫ (π.πb.inv ▷ P'.h) ≫
          (α_ P.b π.πC P'.h).hom := by
  let paste : P.b ≫ (P.h ≫ π.πZ) ≅ P.b ≫ (π.πC ≫ P'.h) :=
    (α_ P.b P.h π.πZ).symm ≪≫ whiskerRightIso P.θh π.πZ ≪≫ π.πd ≪≫
      whiskerLeftIso π.πY P'.θh.symm ≪≫ (α_ π.πY P'.b P'.h).symm ≪≫
      whiskerRightIso π.πb.symm P'.h ≪≫ α_ P.b π.πC P'.h
  have hb : IsTwoEpi P.b := P.topExact.2.isTwoEpi
  refine ⟨hb.isoOfCompIso paste, hb.isoOfCompIso_hom_whiskerLeft paste, fun α hα ↦ Iso.ext ?_⟩
  exact hb.isCofaithful1Cell (hα.trans (hb.isoOfCompIso_hom_whiskerLeft paste).symm)

/-- Chosen induced right vertical 2-isomorphism `π.πh : P.h ≫ π.πZ ≅ π.πC ≫ P'.h`
(`\label{L:InducedVerticals}`). -/
noncomputable def πh : P.h ≫ π.πZ ≅ π.πC ≫ P'.h :=
  π.existsUnique_πh.choose

/-- Left-whiskered pasting specification for `π.πh` (`\label{L:InducedVerticals}`). -/
theorem existsUnique_πh_spec :
    P.b ◁ π.πh.hom =
      (α_ P.b P.h π.πZ).inv ≫ (P.θh.hom ▷ π.πZ) ≫ π.πd.hom ≫
        (π.πY ◁ P'.θh.inv) ≫ (α_ π.πY P'.b P'.h).inv ≫ (π.πb.inv ▷ P'.h) ≫
        (α_ P.b π.πC P'.h).hom :=
  π.existsUnique_πh.choose_spec.1

end InducedVerticals

/-! ### 2. 2-Naturality of the Pure Snake Comparison (`SS:NaturalComparison`) -/

section NaturalComparison

variable [Bicategory.Strict B] [IsTwoZExact B] {P P' : PureConfiguration B}
  (π : PureConfigurationMorphism P P')

/-- Induced 1-morphism `π̲_f : twoCokerObj P.f ⟶ twoCokerObj P'.f` on 2-cokernels
(`\label{SS:PureConfigurations}`). -/
noncomputable def cokerMap : twoCokerObj P.f ⟶ twoCokerObj P'.f :=
  twoCokerMap P.f P'.f π.πA π.πX π.πf

/-- Defining 2-isomorphism `π.πX ≫ twoCoker P'.f ≅ twoCoker P.f ≫ π.cokerMap`. -/
noncomputable def cokerMapIso : π.πX ≫ twoCoker P'.f ≅ twoCoker P.f ≫ π.cokerMap :=
  twoCokerMapIso P.f P'.f π.πA π.πX π.πf

/-- Induced 1-morphism `π̄_h : twoKerObj P.h ⟶ twoKerObj P'.h` on 2-kernels
(`\label{SS:PureConfigurations}`). -/
noncomputable def kerMap : twoKerObj P.h ⟶ twoKerObj P'.h :=
  twoKerMap P.h P'.h π.πC π.πZ π.πh

/-- Defining 2-isomorphism `twoKer P.h ≫ π.πC ≅ π.kerMap ≫ twoKer P'.h`. -/
noncomputable def kerMapIso : twoKer P.h ≫ π.πC ≅ π.kerMap ≫ twoKer P'.h :=
  twoKerMapIso P.h P'.h π.πC π.πZ π.πh

/-- **2-Naturality of the Pure Snake Comparison** (`\label{T:NaturalComparison}`,
`\label{Rem Natural Comparison Cost}`): in any 2-z-exact strict bicategory `B`, for any morphism
`π : P ⟶ P'` of pure configurations, there is a unique invertible 2-cell
`ν : π.cokerMap ≫ P'.pureSnakeComparison ≅ P.pureSnakeComparison ≫ π.kerMap` compatible with the
characterising 2-isomorphisms of `P.pureSnakeComparison` and `P'.pureSnakeComparison`.

As noted in `\label{Rem Natural Comparison Cost}`, homological self-duality is only needed to make
`P.pureSnakeComparison` and `P'.pureSnakeComparison` internal equivalences; both their existence
and their unique 2-naturality hold in any 2-z-exact strict bicategory `B`. -/
theorem existsUnique_naturalComparisonIso :
    let lhsPaste :
        twoCoker P.f ≫ (π.cokerMap ≫ P'.pureSnakeComparison) ≫ twoKer P'.h ≅
          (P.c ≫ P.b) ≫ π.πC :=
      whiskerLeftIso (twoCoker P.f) (α_ π.cokerMap P'.pureSnakeComparison (twoKer P'.h)) ≪≫
        (α_ (twoCoker P.f) π.cokerMap (P'.pureSnakeComparison ≫ twoKer P'.h)).symm ≪≫
        whiskerRightIso π.cokerMapIso.symm (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
        α_ π.πX (twoCoker P'.f) (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
        whiskerLeftIso π.πX P'.pureSnakeComparisonIso ≪≫
        (α_ π.πX P'.c P'.b).symm ≪≫ whiskerRightIso π.πc.symm P'.b ≪≫
        α_ P.c π.πY P'.b ≪≫ whiskerLeftIso P.c π.πb.symm ≪≫ (α_ P.c P.b π.πC).symm
    let rhsPaste :
        twoCoker P.f ≫ (P.pureSnakeComparison ≫ π.kerMap) ≫ twoKer P'.h ≅
          (P.c ≫ P.b) ≫ π.πC :=
      whiskerLeftIso (twoCoker P.f)
          (α_ P.pureSnakeComparison π.kerMap (twoKer P'.h) ≪≫
            whiskerLeftIso P.pureSnakeComparison π.kerMapIso.symm ≪≫
            (α_ P.pureSnakeComparison (twoKer P.h) π.πC).symm) ≪≫
        (α_ (twoCoker P.f) (P.pureSnakeComparison ≫ twoKer P.h) π.πC).symm ≪≫
        whiskerRightIso P.pureSnakeComparisonIso π.πC
    ∃! ν : π.cokerMap ≫ P'.pureSnakeComparison ≅ P.pureSnakeComparison ≫ π.kerMap,
      whiskerLeftIso (twoCoker P.f) (whiskerRightIso ν (twoKer P'.h)) ≪≫ rhsPaste = lhsPaste :=
  existsUnique_iso_of_epi_mono (twoCoker_isTwoEpi P.f) (twoKer_isTwoMono P'.h) _ _

/-- Chosen naturality 2-isomorphism
`π.cokerMap ≫ P'.pureSnakeComparison ≅ P.pureSnakeComparison ≫ π.kerMap`
(`\label{T:NaturalComparison}`). -/
noncomputable def naturalComparisonIso :
    π.cokerMap ≫ P'.pureSnakeComparison ≅ P.pureSnakeComparison ≫ π.kerMap :=
  π.existsUnique_naturalComparisonIso.choose

/-- Characterising pasting equation of `π.naturalComparisonIso` (`\label{T:NaturalComparison}`). -/
theorem naturalComparisonIso_spec :
    let lhsPaste :
        twoCoker P.f ≫ (π.cokerMap ≫ P'.pureSnakeComparison) ≫ twoKer P'.h ≅
          (P.c ≫ P.b) ≫ π.πC :=
      whiskerLeftIso (twoCoker P.f) (α_ π.cokerMap P'.pureSnakeComparison (twoKer P'.h)) ≪≫
        (α_ (twoCoker P.f) π.cokerMap (P'.pureSnakeComparison ≫ twoKer P'.h)).symm ≪≫
        whiskerRightIso π.cokerMapIso.symm (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
        α_ π.πX (twoCoker P'.f) (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
        whiskerLeftIso π.πX P'.pureSnakeComparisonIso ≪≫
        (α_ π.πX P'.c P'.b).symm ≪≫ whiskerRightIso π.πc.symm P'.b ≪≫
        α_ P.c π.πY P'.b ≪≫ whiskerLeftIso P.c π.πb.symm ≪≫ (α_ P.c P.b π.πC).symm
    let rhsPaste :
        twoCoker P.f ≫ (P.pureSnakeComparison ≫ π.kerMap) ≫ twoKer P'.h ≅
          (P.c ≫ P.b) ≫ π.πC :=
      whiskerLeftIso (twoCoker P.f)
          (α_ P.pureSnakeComparison π.kerMap (twoKer P'.h) ≪≫
            whiskerLeftIso P.pureSnakeComparison π.kerMapIso.symm ≪≫
            (α_ P.pureSnakeComparison (twoKer P.h) π.πC).symm) ≪≫
        (α_ (twoCoker P.f) (P.pureSnakeComparison ≫ twoKer P.h) π.πC).symm ≪≫
        whiskerRightIso P.pureSnakeComparisonIso π.πC
    whiskerLeftIso (twoCoker P.f) (whiskerRightIso π.naturalComparisonIso (twoKer P'.h)) ≪≫
      rhsPaste = lhsPaste :=
  π.existsUnique_naturalComparisonIso.choose_spec.1

/-- Homologically self-dual specialization of `\label{T:NaturalComparison}`: in a homologically
self-dual 2-category `B`, both `P.pureSnakeComparison` and `P'.pureSnakeComparison` are internal
equivalences and are related by the unique compatible 2-isomorphism `π.naturalComparisonIso`. -/
theorem existsUnique_naturalComparisonIso_hsd [IsHomologicallySelfDual B] :
    IsEquivalence P.pureSnakeComparison ∧ IsEquivalence P'.pureSnakeComparison ∧
      ∃! ν : π.cokerMap ≫ P'.pureSnakeComparison ≅ P.pureSnakeComparison ≫ π.kerMap,
        whiskerLeftIso (twoCoker P.f) (whiskerRightIso ν (twoKer P'.h)) ≪≫
          (whiskerLeftIso (twoCoker P.f)
              (α_ P.pureSnakeComparison π.kerMap (twoKer P'.h) ≪≫
                whiskerLeftIso P.pureSnakeComparison π.kerMapIso.symm ≪≫
                (α_ P.pureSnakeComparison (twoKer P.h) π.πC).symm) ≪≫
            (α_ (twoCoker P.f) (P.pureSnakeComparison ≫ twoKer P.h) π.πC).symm ≪≫
            whiskerRightIso P.pureSnakeComparisonIso π.πC) =
          (whiskerLeftIso (twoCoker P.f) (α_ π.cokerMap P'.pureSnakeComparison (twoKer P'.h)) ≪≫
            (α_ (twoCoker P.f) π.cokerMap (P'.pureSnakeComparison ≫ twoKer P'.h)).symm ≪≫
            whiskerRightIso π.cokerMapIso.symm (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
            α_ π.πX (twoCoker P'.f) (P'.pureSnakeComparison ≫ twoKer P'.h) ≪≫
            whiskerLeftIso π.πX P'.pureSnakeComparisonIso ≪≫
            (α_ π.πX P'.c P'.b).symm ≪≫ whiskerRightIso π.πc.symm P'.b ≪≫
            α_ P.c π.πY P'.b ≪≫ whiskerLeftIso P.c π.πb.symm ≪≫ (α_ P.c P.b π.πC).symm) :=
  ⟨P.isEquivalence_pureSnakeComparison, P'.isEquivalence_pureSnakeComparison,
    π.existsUnique_naturalComparisonIso⟩

end NaturalComparison

end PureConfigurationMorphism

end PureConfigurations

/-! ### 3. Induced 2-Coimage / 2-Image Maps, Square Pasting, and Cube Coherence Reflection -/

section CoimageImageMapsAndCubes

section GeneralBicategoryHelpers

variable {B : Type u} [Bicategory.{w, v} B]

/-- Horizontal pasting of two adjacent 2-commutative squares
`α₁ : f₁ ≫ v₂ ≅ v₁ ≫ g₁` and `α₂ : f₂ ≫ v₃ ≅ v₂ ≫ g₂`. -/
def pasteSquare {X₁ X₂ X₃ Y₁ Y₂ Y₃ : B}
    {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {g₁ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃}
    {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃}
    (α₁ : f₁ ≫ v₂ ≅ v₁ ≫ g₁) (α₂ : f₂ ≫ v₃ ≅ v₂ ≫ g₂) :
    (f₁ ≫ f₂) ≫ v₃ ≅ v₁ ≫ (g₁ ≫ g₂) :=
  α_ f₁ f₂ v₃ ≪≫ whiskerLeftIso f₁ α₂ ≪≫ (α_ f₁ v₂ g₂).symm ≪≫
    whiskerRightIso α₁ g₂ ≪≫ α_ v₁ g₁ g₂

/-- Invert a 2-commutative square `ν : u ≫ e₂.hom ≅ e₁.hom ≫ v` along two internal adjoint
equivalences `e₁ : A ≌ C` and `e₂ : A' ≌ C'` to obtain `e₁.inv ≫ u ≅ v ≫ e₂.inv`. -/
private def equivInvSquareIso {A C A' C' : B} (e₁ : A ≌ C) (e₂ : A' ≌ C')
    {u : A ⟶ A'} {v : C ⟶ C'} (ν : u ≫ e₂.hom ≅ e₁.hom ≫ v) :
    e₁.inv ≫ u ≅ v ≫ e₂.inv :=
  (ρ_ (e₁.inv ≫ u)).symm ≪≫
    whiskerLeftIso (e₁.inv ≫ u) e₂.unit ≪≫
    α_ e₁.inv u (e₂.hom ≫ e₂.inv) ≪≫
    whiskerLeftIso e₁.inv ((α_ u e₂.hom e₂.inv).symm ≪≫
      whiskerRightIso ν e₂.inv ≪≫ α_ e₁.hom v e₂.inv) ≪≫
    (α_ e₁.inv e₁.hom (v ≫ e₂.inv)).symm ≪≫
    whiskerRightIso e₁.counit (v ≫ e₂.inv) ≪≫
    λ_ (v ≫ e₂.inv)

/-- Reflection of left-end cube coherence across 2-epimorphisms `e : A ⟶ Q` and `e' : A' ⟶ Q'`. -/
private lemma cube_compatLeft_of_epi
    {A Q B₀ X Y A' Q' B₀' X' Y' : B}
    {e : A ⟶ Q} {a₀ : Q ⟶ B₀} {a : A ⟶ B₀} {f₀ : Q ⟶ X} {f : A ⟶ X}
    {g : B₀ ⟶ Y} {c : X ⟶ Y}
    {e' : A' ⟶ Q'} {a₀' : Q' ⟶ B₀'} {a' : A' ⟶ B₀'} {f₀' : Q' ⟶ X'} {f' : A' ⟶ X'}
    {g' : B₀' ⟶ Y'} {c' : X' ⟶ Y'}
    {pA : A ⟶ A'} {pQ : Q ⟶ Q'} {pB : B₀ ⟶ B₀'} {pX : X ⟶ X'} {pY : Y ⟶ Y'}
    (he : IsTwoEpi e) (he' : IsTwoEpi e')
    (αa : e ≫ a₀ ≅ a) (αf : e ≫ f₀ ≅ f)
    (αa' : e' ≫ a₀' ≅ a') (αf' : e' ≫ f₀' ≅ f')
    (αe : pA ≫ e' ≅ e ≫ pQ)
    (φ : a ≫ g ≅ f ≫ c) (φ' : a' ≫ g' ≅ f' ≫ c')
    (pa : a ≫ pB ≅ pA ≫ a') (pc : c ≫ pY ≅ pX ≫ c')
    (pf : f ≫ pX ≅ pA ≫ f') (pg : g ≫ pY ≅ pB ≫ g')
    (hcompat :
      (α_ a g pY).hom ≫ (a ◁ pg.hom) ≫ (α_ a pB g').inv ≫
        (pa.hom ▷ g') ≫ (α_ pA a' g').hom ≫ (pA ◁ φ'.hom) =
      (φ.hom ▷ pY) ≫ (α_ f c pY).hom ≫ (f ◁ pc.hom) ≫
        (α_ f pX c').inv ≫ (pf.hom ▷ c') ≫ (α_ pA f' c').hom) :
    let φ₀ : a₀ ≫ g ≅ f₀ ≫ c := he.isoOfCompIso
      ((α_ e a₀ g).symm ≪≫ whiskerRightIso αa g ≪≫ φ ≪≫
        whiskerRightIso αf.symm c ≪≫ α_ e f₀ c)
    let φ₀' : a₀' ≫ g' ≅ f₀' ≫ c' := he'.isoOfCompIso
      ((α_ e' a₀' g').symm ≪≫ whiskerRightIso αa' g' ≪≫ φ' ≪≫
        whiskerRightIso αf'.symm c' ≪≫ α_ e' f₀' c')
    let pa₀ : a₀ ≫ pB ≅ pQ ≫ a₀' := he.isoOfCompIso
      ((α_ e a₀ pB).symm ≪≫ whiskerRightIso αa pB ≪≫ pa ≪≫
        whiskerLeftIso pA αa'.symm ≪≫ (α_ pA e' a₀').symm ≪≫
        whiskerRightIso αe a₀' ≪≫ α_ e pQ a₀')
    let pf₀ : f₀ ≫ pX ≅ pQ ≫ f₀' := he.isoOfCompIso
      ((α_ e f₀ pX).symm ≪≫ whiskerRightIso αf pX ≪≫ pf ≪≫
        whiskerLeftIso pA αf'.symm ≪≫ (α_ pA e' f₀').symm ≪≫
        whiskerRightIso αe f₀' ≪≫ α_ e pQ f₀')
    (α_ a₀ g pY).hom ≫ (a₀ ◁ pg.hom) ≫ (α_ a₀ pB g').inv ≫
      (pa₀.hom ▷ g') ≫ (α_ pQ a₀' g').hom ≫ (pQ ◁ φ₀'.hom) =
    (φ₀.hom ▷ pY) ≫ (α_ f₀ c pY).hom ≫ (f₀ ◁ pc.hom) ≫
      (α_ f₀ pX c').inv ≫ (pf₀.hom ▷ c') ≫ (α_ pQ f₀' c').hom := by
  intro φ₀ φ₀' pa₀ pf₀
  apply he.isCofaithful1Cell
  have hφ₀ := he.isoOfCompIso_hom_whiskerLeft
    ((α_ e a₀ g).symm ≪≫ whiskerRightIso αa g ≪≫ φ ≪≫
      whiskerRightIso αf.symm c ≪≫ α_ e f₀ c)
  change e ◁ φ₀.hom = _ at hφ₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at hφ₀
  have hφ₀' := he'.isoOfCompIso_hom_whiskerLeft
    ((α_ e' a₀' g').symm ≪≫ whiskerRightIso αa' g' ≪≫ φ' ≪≫
      whiskerRightIso αf'.symm c' ≪≫ α_ e' f₀' c')
  change e' ◁ φ₀'.hom = _ at hφ₀'
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at hφ₀'
  have hpa₀ := he.isoOfCompIso_hom_whiskerLeft
    ((α_ e a₀ pB).symm ≪≫ whiskerRightIso αa pB ≪≫ pa ≪≫
      whiskerLeftIso pA αa'.symm ≪≫ (α_ pA e' a₀').symm ≪≫
      whiskerRightIso αe a₀' ≪≫ α_ e pQ a₀')
  change e ◁ pa₀.hom = _ at hpa₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hpa₀
  have hpf₀ := he.isoOfCompIso_hom_whiskerLeft
    ((α_ e f₀ pX).symm ≪≫ whiskerRightIso αf pX ≪≫ pf ≪≫
      whiskerLeftIso pA αf'.symm ≪≫ (α_ pA e' f₀').symm ≪≫
      whiskerRightIso αe f₀' ≪≫ α_ e pQ f₀')
  change e ◁ pf₀.hom = _ at hpf₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hpf₀
  have hL :
      e ◁ ((α_ a₀ g pY).hom ≫ (a₀ ◁ pg.hom) ≫ (α_ a₀ pB g').inv ≫
          (pa₀.hom ▷ g') ≫ (α_ pQ a₀' g').hom ≫ (pQ ◁ φ₀'.hom)) =
        𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫
          ((α_ a g pY).hom ≫ (a ◁ pg.hom) ≫ (α_ a pB g').inv ≫
            (pa.hom ▷ g') ≫ (α_ pA a' g').hom ≫ (pA ◁ φ'.hom)) ⊗≫
          pA ◁ αf'.inv ▷ c' ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (e ≫ a₀) ◁ pg.hom ⊗≫ (e ◁ pa₀.hom) ▷ g' ⊗≫
            (e ≫ pQ) ◁ φ₀'.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((e ≫ a₀) ◁ pg.hom ≫ αa.hom ▷ (pB ≫ g')) ⊗≫ pa.hom ▷ g' ⊗≫
            pA ◁ αa'.inv ▷ g' ⊗≫ (αe.hom ▷ (a₀' ≫ g') ≫ (e ≫ pQ) ◁ φ₀'.hom) ⊗≫ 𝟙 _ := by
            rw [hpa₀]; bicategory
      _ = 𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫ a ◁ pg.hom ⊗≫ pa.hom ▷ g' ⊗≫
            pA ◁ αa'.inv ▷ g' ⊗≫ pA ◁ (e' ◁ φ₀'.hom) ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
            rw [whisker_exchange αa.hom pg.hom, ← whisker_exchange αe.hom φ₀'.hom]; bicategory
      _ = 𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫ a ◁ pg.hom ⊗≫ pa.hom ▷ g' ⊗≫
            pA ◁ ((αa'.inv ≫ αa'.hom) ▷ g') ⊗≫ pA ◁ φ'.hom ⊗≫
            pA ◁ αf'.inv ▷ c' ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
            rw [hφ₀']; bicategory
      _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; bicategory
  have hR :
      e ◁ ((φ₀.hom ▷ pY) ≫ (α_ f₀ c pY).hom ≫ (f₀ ◁ pc.hom) ≫
          (α_ f₀ pX c').inv ≫ (pf₀.hom ▷ c') ≫ (α_ pQ f₀' c').hom) =
        𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫
          ((φ.hom ▷ pY) ≫ (α_ f c pY).hom ≫ (f ◁ pc.hom) ≫
            (α_ f pX c').inv ≫ (pf.hom ▷ c') ≫ (α_ pA f' c').hom) ⊗≫
          pA ◁ αf'.inv ▷ c' ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (e ◁ φ₀.hom) ▷ pY ⊗≫ (e ≫ f₀) ◁ pc.hom ⊗≫
            (e ◁ pf₀.hom) ▷ c' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫ φ.hom ▷ pY ⊗≫
            (αf.inv ▷ (c ≫ pY) ≫ (e ≫ f₀) ◁ pc.hom) ⊗≫
            (αf.hom ▷ pX) ▷ c' ⊗≫ pf.hom ▷ c' ⊗≫
            pA ◁ αf'.inv ▷ c' ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
            rw [hφ₀, hpf₀]; bicategory
      _ = 𝟙 _ ⊗≫ αa.hom ▷ (g ≫ pY) ⊗≫ φ.hom ▷ pY ⊗≫ f ◁ pc.hom ⊗≫
            ((αf.inv ≫ αf.hom) ▷ pX) ▷ c' ⊗≫ pf.hom ▷ c' ⊗≫
            pA ◁ αf'.inv ▷ c' ⊗≫ αe.hom ▷ (f₀' ≫ c') ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange αf.inv pc.hom]; bicategory
      _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight]; bicategory
  rw [hL, hR, hcompat]

/-- Dual reflection of right-end cube coherence across 2-monomorphisms `m : I ⟶ Z` and
`m' : I' ⟶ Z'`. -/
private lemma cube_compatRight_of_mono
    {B₀ C Y I Z B₀' C' Y' I' Z' : B}
    {m : I ⟶ Z} {d₀ : Y ⟶ I} {d : Y ⟶ Z} {h₀ : C ⟶ I} {h : C ⟶ Z}
    {b : B₀ ⟶ C} {g : B₀ ⟶ Y}
    {m' : I' ⟶ Z'} {d₀' : Y' ⟶ I'} {d' : Y' ⟶ Z'} {h₀' : C' ⟶ I'} {h' : C' ⟶ Z'}
    {b' : B₀' ⟶ C'} {g' : B₀' ⟶ Y'}
    {pB : B₀ ⟶ B₀'} {pC : C ⟶ C'} {pY : Y ⟶ Y'} {pI : I ⟶ I'} {pZ : Z ⟶ Z'}
    (hm : IsTwoMono m) (hm' : IsTwoMono m')
    (αd : d₀ ≫ m ≅ d) (αh : h₀ ≫ m ≅ h)
    (αd' : d₀' ≫ m' ≅ d') (αh' : h₀' ≫ m' ≅ h')
    (αm : m ≫ pZ ≅ pI ≫ m')
    (ψ : b ≫ h ≅ g ≫ d) (ψ' : b' ≫ h' ≅ g' ≫ d')
    (pb : b ≫ pC ≅ pB ≫ b') (pd : d ≫ pZ ≅ pY ≫ d')
    (pg : g ≫ pY ≅ pB ≫ g') (ph : h ≫ pZ ≅ pC ≫ h')
    (hcompat :
      (α_ b h pZ).hom ≫ (b ◁ ph.hom) ≫ (α_ b pC h').inv ≫
        (pb.hom ▷ h') ≫ (α_ pB b' h').hom ≫ (pB ◁ ψ'.hom) =
      (ψ.hom ▷ pZ) ≫ (α_ g d pZ).hom ≫ (g ◁ pd.hom) ≫
        (α_ g pY d').inv ≫ (pg.hom ▷ d') ≫ (α_ pB g' d').hom) :
    let ψ₀ : b ≫ h₀ ≅ g ≫ d₀ := hm.isoOfCompIso
      (α_ b h₀ m ≪≫ whiskerLeftIso b αh ≪≫ ψ ≪≫
        whiskerLeftIso g αd.symm ≪≫ (α_ g d₀ m).symm)
    let ψ₀' : b' ≫ h₀' ≅ g' ≫ d₀' := hm'.isoOfCompIso
      (α_ b' h₀' m' ≪≫ whiskerLeftIso b' αh' ≪≫ ψ' ≪≫
        whiskerLeftIso g' αd'.symm ≪≫ (α_ g' d₀' m').symm)
    let pd₀ : d₀ ≫ pI ≅ pY ≫ d₀' := hm'.isoOfCompIso
      (α_ d₀ pI m' ≪≫ whiskerLeftIso d₀ αm.symm ≪≫ (α_ d₀ m pZ).symm ≪≫
        whiskerRightIso αd pZ ≪≫ pd ≪≫ whiskerLeftIso pY αd'.symm ≪≫
        (α_ pY d₀' m').symm)
    let ph₀ : h₀ ≫ pI ≅ pC ≫ h₀' := hm'.isoOfCompIso
      (α_ h₀ pI m' ≪≫ whiskerLeftIso h₀ αm.symm ≪≫ (α_ h₀ m pZ).symm ≪≫
        whiskerRightIso αh pZ ≪≫ ph ≪≫ whiskerLeftIso pC αh'.symm ≪≫
        (α_ pC h₀' m').symm)
    (α_ b h₀ pI).hom ≫ (b ◁ ph₀.hom) ≫ (α_ b pC h₀').inv ≫
      (pb.hom ▷ h₀') ≫ (α_ pB b' h₀').hom ≫ (pB ◁ ψ₀'.hom) =
    (ψ₀.hom ▷ pI) ≫ (α_ g d₀ pI).hom ≫ (g ◁ pd₀.hom) ≫
      (α_ g pY d₀').inv ≫ (pg.hom ▷ d₀') ≫ (α_ pB g' d₀').hom := by
  intro ψ₀ ψ₀' pd₀ ph₀
  apply hm'.isFaithful1Cell
  have hψ₀ := hm.isoOfCompIso_hom_whiskerRight
    (α_ b h₀ m ≪≫ whiskerLeftIso b αh ≪≫ ψ ≪≫
      whiskerLeftIso g αd.symm ≪≫ (α_ g d₀ m).symm)
  change ψ₀.hom ▷ m = _ at hψ₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at hψ₀
  have hψ₀' := hm'.isoOfCompIso_hom_whiskerRight
    (α_ b' h₀' m' ≪≫ whiskerLeftIso b' αh' ≪≫ ψ' ≪≫
      whiskerLeftIso g' αd'.symm ≪≫ (α_ g' d₀' m').symm)
  change ψ₀'.hom ▷ m' = _ at hψ₀'
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at hψ₀'
  have hpd₀ := hm'.isoOfCompIso_hom_whiskerRight
    (α_ d₀ pI m' ≪≫ whiskerLeftIso d₀ αm.symm ≪≫ (α_ d₀ m pZ).symm ≪≫
      whiskerRightIso αd pZ ≪≫ pd ≪≫ whiskerLeftIso pY αd'.symm ≪≫
      (α_ pY d₀' m').symm)
  change pd₀.hom ▷ m' = _ at hpd₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hpd₀
  have hph₀ := hm'.isoOfCompIso_hom_whiskerRight
    (α_ h₀ pI m' ≪≫ whiskerLeftIso h₀ αm.symm ≪≫ (α_ h₀ m pZ).symm ≪≫
      whiskerRightIso αh pZ ≪≫ ph ≪≫ whiskerLeftIso pC αh'.symm ≪≫
      (α_ pC h₀' m').symm)
  change ph₀.hom ▷ m' = _ at hph₀
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hph₀
  have hL :
      ((α_ b h₀ pI).hom ≫ (b ◁ ph₀.hom) ≫ (α_ b pC h₀').inv ≫
          (pb.hom ▷ h₀') ≫ (α_ pB b' h₀').hom ≫ (pB ◁ ψ₀'.hom)) ▷ m' =
        𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ b ◁ (αh.hom ▷ pZ) ⊗≫
          ((α_ b h pZ).hom ≫ (b ◁ ph.hom) ≫ (α_ b pC h').inv ≫
            (pb.hom ▷ h') ≫ (α_ pB b' h').hom ≫ (pB ◁ ψ'.hom)) ⊗≫
          pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ b ◁ (ph₀.hom ▷ m') ⊗≫ pb.hom ▷ (h₀' ≫ m') ⊗≫
            pB ◁ (ψ₀'.hom ▷ m') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ b ◁ (αh.hom ▷ pZ) ⊗≫ b ◁ ph.hom ⊗≫
            ((b ≫ pC) ◁ αh'.inv ≫ pb.hom ▷ (h₀' ≫ m')) ⊗≫
            pB ◁ (b' ◁ αh'.hom) ⊗≫ pB ◁ ψ'.hom ⊗≫ pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
            rw [hph₀, hψ₀']; bicategory
      _ = 𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ b ◁ (αh.hom ▷ pZ) ⊗≫ b ◁ ph.hom ⊗≫
            pb.hom ▷ h' ⊗≫ pB ◁ (b' ◁ (αh'.inv ≫ αh'.hom)) ⊗≫
            pB ◁ ψ'.hom ⊗≫ pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange pb.hom αh'.inv]; bicategory
      _ = _ := by simp only [Iso.inv_hom_id, whiskerLeft_id]; bicategory
  have hR :
      ((ψ₀.hom ▷ pI) ≫ (α_ g d₀ pI).hom ≫ (g ◁ pd₀.hom) ≫
          (α_ g pY d₀').inv ≫ (pg.hom ▷ d₀') ≫ (α_ pB g' d₀').hom) ▷ m' =
        𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ b ◁ (αh.hom ▷ pZ) ⊗≫
          ((ψ.hom ▷ pZ) ≫ (α_ g d pZ).hom ≫ (g ◁ pd.hom) ≫
            (α_ g pY d').inv ≫ (pg.hom ▷ d') ≫ (α_ pB g' d').hom) ⊗≫
          pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ψ₀.hom ▷ (pI ≫ m') ⊗≫ g ◁ (pd₀.hom ▷ m') ⊗≫
            pg.hom ▷ (d₀' ≫ m') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (ψ₀.hom ▷ (pI ≫ m') ≫ (g ≫ d₀) ◁ αm.inv) ⊗≫
            g ◁ (αd.hom ▷ pZ) ⊗≫ g ◁ pd.hom ⊗≫
            ((g ≫ pY) ◁ αd'.inv ≫ pg.hom ▷ (d₀' ≫ m')) ⊗≫ 𝟙 _ := by
            rw [hpd₀]; bicategory
      _ = 𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ (ψ₀.hom ▷ m) ▷ pZ ⊗≫
            g ◁ (αd.hom ▷ pZ) ⊗≫ g ◁ pd.hom ⊗≫
            pg.hom ▷ d' ⊗≫ pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange ψ₀.hom αm.inv, whisker_exchange pg.hom αd'.inv]; bicategory
      _ = 𝟙 _ ⊗≫ (b ≫ h₀) ◁ αm.inv ⊗≫ b ◁ (αh.hom ▷ pZ) ⊗≫ ψ.hom ▷ pZ ⊗≫
            g ◁ ((αd.inv ≫ αd.hom) ▷ pZ) ⊗≫ g ◁ pd.hom ⊗≫
            pg.hom ▷ d' ⊗≫ pB ◁ (g' ◁ αd'.inv) ⊗≫ 𝟙 _ := by
            rw [hψ₀]; bicategory
      _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; bicategory
  rw [hL, hR, hcompat]

end GeneralBicategoryHelpers

section CoimAndImgMaps

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- Induced 1-morphism `twoCoimObj f ⟶ twoCoimObj g` on chosen 2-coimages from a 2-commutative
square `φ : f ≫ c ≅ a ≫ g`. -/
noncomputable def twoCoimMap {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C')
    (a : A ⟶ A') (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) :
    twoCoimObj f ⟶ twoCoimObj g :=
  twoCokerMap (twoKer f) (twoKer g) (twoKerMap f g a c φ) a (twoKerMapIso f g a c φ)

/-- Left defining square `a ≫ twoCoim g ≅ twoCoim f ≫ twoCoimMap f g a c φ` on 2-coimages. -/
noncomputable def twoCoimMapLeftIso {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C')
    (a : A ⟶ A') (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) :
    a ≫ twoCoim g ≅ twoCoim f ≫ twoCoimMap f g a c φ :=
  twoCokerMapIso (twoKer f) (twoKer g) (twoKerMap f g a c φ) a (twoKerMapIso f g a c φ)

/-- Induced 1-morphism `twoImgObj f ⟶ twoImgObj g` on chosen 2-images from a 2-commutative square
`φ : f ≫ c ≅ a ≫ g`. -/
noncomputable def twoImgMap {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C')
    (a : A ⟶ A') (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) :
    twoImgObj f ⟶ twoImgObj g :=
  twoKerMap (twoCoker f) (twoCoker g) c (twoCokerMap f g a c φ) (twoCokerMapIso f g a c φ).symm

/-- Right defining square `twoImg f ≫ c ≅ twoImgMap f g a c φ ≫ twoImg g` on 2-images. -/
noncomputable def twoImgMapRightIso {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C')
    (a : A ⟶ A') (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) :
    twoImg f ≫ c ≅ twoImgMap f g a c φ ≫ twoImg g :=
  twoKerMapIso (twoCoker f) (twoCoker g) c (twoCokerMap f g a c φ) (twoCokerMapIso f g a c φ).symm

/-- Left compatibility square `normalCoim f ≫ twoImgMap f g a c φ ≅ a ≫ normalCoim g` on
`normalCoim`, reflected across the 2-monomorphism `twoImg g`. -/
noncomputable def twoImgMapLeftIso {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C')
    (a : A ⟶ A') (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) :
    normalCoim f ≫ twoImgMap f g a c φ ≅ a ≫ normalCoim g :=
  (twoImg_isTwoMono g).isoOfCompIso <|
    α_ (normalCoim f) (twoImgMap f g a c φ) (twoImg g) ≪≫
      whiskerLeftIso (normalCoim f) (twoImgMapRightIso f g a c φ).symm ≪≫
      (α_ (normalCoim f) (twoImg f) c).symm ≪≫
      whiskerRightIso (normalCoimIso f) c ≪≫ φ ≪≫
      whiskerLeftIso a (normalCoimIso g).symm ≪≫
      (α_ a (normalCoim g) (twoImg g)).symm

end CoimAndImgMaps

end CoimageImageMapsAndCubes

/-! ### 4. Morphisms of Snake Ladders and Outer Naturality Squares (`SS:NaturalSnake`) -/

section SnakeLadders

/-- A **morphism of snake ladders** `p : L ⟶ L'` (`\label{Def:MorphismLadder}`) consists of six
component 1-morphisms `(pA, pB, pC, pX, pY, pZ)` and seven invertible 2-cells filling the four
horizontal squares and the three vertical squares, subject to the left-end and right-end cube
coherence conditions matching `\label{L:InducedVerticals}`. -/
structure SnakeLadderMorphism {B : Type u} [Bicategory.{w, v} B] (L L' : SnakeLadder B) where
  /-- Top-left component 1-morphism `L.A ⟶ L'.A`. -/
  pA : L.A ⟶ L'.A
  /-- Top-middle component 1-morphism `L.B₀ ⟶ L'.B₀`. -/
  pB : L.B₀ ⟶ L'.B₀
  /-- Top-right component 1-morphism `L.C ⟶ L'.C`. -/
  pC : L.C ⟶ L'.C
  /-- Bottom-left component 1-morphism `L.X ⟶ L'.X`. -/
  pX : L.X ⟶ L'.X
  /-- Bottom-middle component 1-morphism `L.Y ⟶ L'.Y`. -/
  pY : L.Y ⟶ L'.Y
  /-- Bottom-right component 1-morphism `L.Z ⟶ L'.Z`. -/
  pZ : L.Z ⟶ L'.Z
  /-- Top-left horizontal square 2-isomorphism `L.a ≫ pB ≅ pA ≫ L'.a`. -/
  pa : L.a ≫ pB ≅ pA ≫ L'.a
  /-- Top-right horizontal square 2-isomorphism `L.b ≫ pC ≅ pB ≫ L'.b`. -/
  pb : L.b ≫ pC ≅ pB ≫ L'.b
  /-- Bottom-left horizontal square 2-isomorphism `L.c ≫ pY ≅ pX ≫ L'.c`. -/
  pc : L.c ≫ pY ≅ pX ≫ L'.c
  /-- Bottom-right horizontal square 2-isomorphism `L.d ≫ pZ ≅ pY ≫ L'.d`. -/
  pd : L.d ≫ pZ ≅ pY ≫ L'.d
  /-- Left vertical square 2-isomorphism `L.f ≫ pX ≅ pA ≫ L'.f`. -/
  pf : L.f ≫ pX ≅ pA ≫ L'.f
  /-- Middle vertical square 2-isomorphism `L.g ≫ pY ≅ pB ≫ L'.g`. -/
  pg : L.g ≫ pY ≅ pB ≫ L'.g
  /-- Right vertical square 2-isomorphism `L.h ≫ pZ ≅ pC ≫ L'.h`. -/
  ph : L.h ≫ pZ ≅ pC ≫ L'.h
  /-- Left-end cube coherence relating `L.φ`, `L'.φ`, `pa`, `pc`, `pf`, and `pg`. -/
  compatLeft :
    (α_ L.a L.g pY).hom ≫ (L.a ◁ pg.hom) ≫ (α_ L.a pB L'.g).inv ≫
      (pa.hom ▷ L'.g) ≫ (α_ pA L'.a L'.g).hom ≫ (pA ◁ L'.φ.hom) =
    (L.φ.hom ▷ pY) ≫ (α_ L.f L.c pY).hom ≫ (L.f ◁ pc.hom) ≫
      (α_ L.f pX L'.c).inv ≫ (pf.hom ▷ L'.c) ≫ (α_ pA L'.f L'.c).hom
  /-- Right-end cube coherence relating `L.ψ`, `L'.ψ`, `pb`, `pd`, `pg`, and `ph`. -/
  compatRight :
    (α_ L.b L.h pZ).hom ≫ (L.b ◁ ph.hom) ≫ (α_ L.b pC L'.h).inv ≫
      (pb.hom ▷ L'.h) ≫ (α_ pB L'.b L'.h).hom ≫ (pB ◁ L'.ψ.hom) =
    (L.ψ.hom ▷ pZ) ≫ (α_ L.g L.d pZ).hom ≫ (L.g ◁ pd.hom) ≫
      (α_ L.g pY L'.d).inv ≫ (pg.hom ▷ L'.d) ≫ (α_ pB L'.g L'.d).hom

namespace SnakeLadderMorphism

section InducedSixMaps

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]
  {L L' : SnakeLadder B} (p : SnakeLadderMorphism L L')

/-- Induced 1-morphism `p̄_A : twoKerObj L.f ⟶ twoKerObj L'.f` on 2-kernels
(`\label{T:NaturalSnake}`). -/
noncomputable def kerMapA : twoKerObj L.f ⟶ twoKerObj L'.f :=
  twoKerMap L.f L'.f p.pA p.pX p.pf

/-- Defining 2-isomorphism `twoKer L.f ≫ p.pA ≅ p.kerMapA ≫ twoKer L'.f`. -/
noncomputable def kerMapAIso : twoKer L.f ≫ p.pA ≅ p.kerMapA ≫ twoKer L'.f :=
  twoKerMapIso L.f L'.f p.pA p.pX p.pf

/-- Induced 1-morphism `p̄_B : twoKerObj L.g ⟶ twoKerObj L'.g` on 2-kernels
(`\label{T:NaturalSnake}`). -/
noncomputable def kerMapB : twoKerObj L.g ⟶ twoKerObj L'.g :=
  twoKerMap L.g L'.g p.pB p.pY p.pg

/-- Defining 2-isomorphism `twoKer L.g ≫ p.pB ≅ p.kerMapB ≫ twoKer L'.g`. -/
noncomputable def kerMapBIso : twoKer L.g ≫ p.pB ≅ p.kerMapB ≫ twoKer L'.g :=
  twoKerMapIso L.g L'.g p.pB p.pY p.pg

/-- Induced 1-morphism `p̄_C : twoKerObj L.h ⟶ twoKerObj L'.h` on 2-kernels
(`\label{T:NaturalSnake}`). -/
noncomputable def kerMapC : twoKerObj L.h ⟶ twoKerObj L'.h :=
  twoKerMap L.h L'.h p.pC p.pZ p.ph

/-- Defining 2-isomorphism `twoKer L.h ≫ p.pC ≅ p.kerMapC ≫ twoKer L'.h`. -/
noncomputable def kerMapCIso : twoKer L.h ≫ p.pC ≅ p.kerMapC ≫ twoKer L'.h :=
  twoKerMapIso L.h L'.h p.pC p.pZ p.ph

/-- Induced 1-morphism `p̲_X : twoCokerObj L.f ⟶ twoCokerObj L'.f` on 2-cokernels
(`\label{T:NaturalSnake}`). -/
noncomputable def cokerMapX : twoCokerObj L.f ⟶ twoCokerObj L'.f :=
  twoCokerMap L.f L'.f p.pA p.pX p.pf

/-- Defining 2-isomorphism `p.pX ≫ twoCoker L'.f ≅ twoCoker L.f ≫ p.cokerMapX`. -/
noncomputable def cokerMapXIso : p.pX ≫ twoCoker L'.f ≅ twoCoker L.f ≫ p.cokerMapX :=
  twoCokerMapIso L.f L'.f p.pA p.pX p.pf

/-- Induced 1-morphism `p̲_Y : twoCokerObj L.g ⟶ twoCokerObj L'.g` on 2-cokernels
(`\label{T:NaturalSnake}`). -/
noncomputable def cokerMapY : twoCokerObj L.g ⟶ twoCokerObj L'.g :=
  twoCokerMap L.g L'.g p.pB p.pY p.pg

/-- Defining 2-isomorphism `p.pY ≫ twoCoker L'.g ≅ twoCoker L.g ≫ p.cokerMapY`. -/
noncomputable def cokerMapYIso : p.pY ≫ twoCoker L'.g ≅ twoCoker L.g ≫ p.cokerMapY :=
  twoCokerMapIso L.g L'.g p.pB p.pY p.pg

/-- Induced 1-morphism `p̲_Z : twoCokerObj L.h ⟶ twoCokerObj L'.h` on 2-cokernels
(`\label{T:NaturalSnake}`). -/
noncomputable def cokerMapZ : twoCokerObj L.h ⟶ twoCokerObj L'.h :=
  twoCokerMap L.h L'.h p.pC p.pZ p.ph

/-- Defining 2-isomorphism `p.pZ ≫ twoCoker L'.h ≅ twoCoker L.h ≫ p.cokerMapZ`. -/
noncomputable def cokerMapZIso : p.pZ ≫ twoCoker L'.h ≅ twoCoker L.h ≫ p.cokerMapZ :=
  twoCokerMapIso L.h L'.h p.pC p.pZ p.ph

/-- First outer naturality square `L.kerA ≫ p.kerMapB ≅ p.kerMapA ≫ L'.kerA`
(`\label{T:NaturalSnake}`). -/
noncomputable def natIsoKerA : L.kerA ≫ p.kerMapB ≅ p.kerMapA ≫ L'.kerA :=
  (twoKer_isTwoMono L'.g).isoOfCompIso <|
    α_ L.kerA p.kerMapB (twoKer L'.g) ≪≫
      whiskerLeftIso L.kerA p.kerMapBIso.symm ≪≫
      (α_ L.kerA (twoKer L.g) p.pB).symm ≪≫ whiskerRightIso L.kerAIso.symm p.pB ≪≫
      α_ (twoKer L.f) L.a p.pB ≪≫ whiskerLeftIso (twoKer L.f) p.pa ≪≫
      (α_ (twoKer L.f) p.pA L'.a).symm ≪≫
      whiskerRightIso p.kerMapAIso L'.a ≪≫
      α_ p.kerMapA (twoKer L'.f) L'.a ≪≫ whiskerLeftIso p.kerMapA L'.kerAIso ≪≫
      (α_ p.kerMapA L'.kerA (twoKer L'.g)).symm

/-- Second outer naturality square `L.kerB ≫ p.kerMapC ≅ p.kerMapB ≫ L'.kerB`
(`\label{T:NaturalSnake}`). -/
noncomputable def natIsoKerB : L.kerB ≫ p.kerMapC ≅ p.kerMapB ≫ L'.kerB :=
  (twoKer_isTwoMono L'.h).isoOfCompIso <|
    α_ L.kerB p.kerMapC (twoKer L'.h) ≪≫
      whiskerLeftIso L.kerB p.kerMapCIso.symm ≪≫
      (α_ L.kerB (twoKer L.h) p.pC).symm ≪≫ whiskerRightIso L.kerBIso.symm p.pC ≪≫
      α_ (twoKer L.g) L.b p.pC ≪≫ whiskerLeftIso (twoKer L.g) p.pb ≪≫
      (α_ (twoKer L.g) p.pB L'.b).symm ≪≫
      whiskerRightIso p.kerMapBIso L'.b ≪≫
      α_ p.kerMapB (twoKer L'.g) L'.b ≪≫ whiskerLeftIso p.kerMapB L'.kerBIso ≪≫
      (α_ p.kerMapB L'.kerB (twoKer L'.h)).symm

/-- Fourth outer naturality square `L.cokerC ≫ p.cokerMapY ≅ p.cokerMapX ≫ L'.cokerC`
(`\label{T:NaturalSnake}`). -/
noncomputable def natIsoCokerC : L.cokerC ≫ p.cokerMapY ≅ p.cokerMapX ≫ L'.cokerC :=
  (twoCoker_isTwoEpi L.f).isoOfCompIso <|
    (α_ (twoCoker L.f) L.cokerC p.cokerMapY).symm ≪≫
      whiskerRightIso L.cokerCIso.symm p.cokerMapY ≪≫
      α_ L.c (twoCoker L.g) p.cokerMapY ≪≫
      whiskerLeftIso L.c p.cokerMapYIso.symm ≪≫
      (α_ L.c p.pY (twoCoker L'.g)).symm ≪≫ whiskerRightIso p.pc (twoCoker L'.g) ≪≫
      α_ p.pX L'.c (twoCoker L'.g) ≪≫ whiskerLeftIso p.pX L'.cokerCIso ≪≫
      (α_ p.pX (twoCoker L'.f) L'.cokerC).symm ≪≫
      whiskerRightIso p.cokerMapXIso L'.cokerC ≪≫
      α_ (twoCoker L.f) p.cokerMapX L'.cokerC

/-- Fifth outer naturality square `L.cokerD ≫ p.cokerMapZ ≅ p.cokerMapY ≫ L'.cokerD`
(`\label{T:NaturalSnake}`). -/
noncomputable def natIsoCokerD : L.cokerD ≫ p.cokerMapZ ≅ p.cokerMapY ≫ L'.cokerD :=
  (twoCoker_isTwoEpi L.g).isoOfCompIso <|
    (α_ (twoCoker L.g) L.cokerD p.cokerMapZ).symm ≪≫
      whiskerRightIso L.cokerDIso.symm p.cokerMapZ ≪≫
      α_ L.d (twoCoker L.h) p.cokerMapZ ≪≫
      whiskerLeftIso L.d p.cokerMapZIso.symm ≪≫
      (α_ L.d p.pZ (twoCoker L'.h)).symm ≪≫ whiskerRightIso p.pd (twoCoker L'.h) ≪≫
      α_ p.pY L'.d (twoCoker L'.h) ≪≫ whiskerLeftIso p.pY L'.cokerDIso ≪≫
      (α_ p.pY (twoCoker L'.g) L'.cokerD).symm ≪≫
      whiskerRightIso p.cokerMapYIso L'.cokerD ≪≫
      α_ (twoCoker L.g) p.cokerMapY L'.cokerD

/-! ### 5. Functoriality of Short-Row Reduction (`SS:GeneralCase`, `T:NaturalSnake`) -/

/-- Induced morphism of short-row snake ladders
`p₀ : L.reducedShortLadder hc hb ⟶ L'.reducedShortLadder hc' hb'`, whose left-end and right-end
cube coherences follow from `p.compatLeft` and `p.compatRight` by cancelling `twoCoim L.a` and
`twoImg L'.d` (`\label{T:NaturalSnake}`, `\label{SS:GeneralCase}`). -/
@[no_expose]
noncomputable def reducedShortLadderMorphism
    (hc : IsTwoMono L.c) (hb : IsTwoEpi L.b)
    (hc' : IsTwoMono L'.c) (hb' : IsTwoEpi L'.b) :
    SnakeLadderMorphism (L.reducedShortLadder hc hb) (L'.reducedShortLadder hc' hb') :=
  let pCoimA := twoCoimMap L.a L'.a p.pA p.pB p.pa
  let αCoimA := twoCoimMapLeftIso L.a L'.a p.pA p.pB p.pa
  let pImgD := twoImgMap L.d L'.d p.pY p.pZ p.pd
  let αImgD := twoImgMapRightIso L.d L'.d p.pY p.pZ p.pd
  { pA := pCoimA
    pB := p.pB
    pC := p.pC
    pX := p.pX
    pY := p.pY
    pZ := pImgD
    pa := (twoCoim_isTwoEpi L.a).isoOfCompIso <|
      (α_ (twoCoim L.a) (coimToImg L.a ≫ twoImg L.a) p.pB).symm ≪≫
        whiskerRightIso (coimToImgIso L.a) p.pB ≪≫ p.pa ≪≫
        whiskerLeftIso p.pA (coimToImgIso L'.a).symm ≪≫
        (α_ p.pA (twoCoim L'.a) (coimToImg L'.a ≫ twoImg L'.a)).symm ≪≫
        whiskerRightIso αCoimA (coimToImg L'.a ≫ twoImg L'.a) ≪≫
        α_ (twoCoim L.a) pCoimA (coimToImg L'.a ≫ twoImg L'.a)
    pb := p.pb
    pc := p.pc
    pd := (twoImg_isTwoMono L'.d).isoOfCompIso <|
      α_ (normalCoim L.d) pImgD (twoImg L'.d) ≪≫
        whiskerLeftIso (normalCoim L.d) αImgD.symm ≪≫
        (α_ (normalCoim L.d) (twoImg L.d) p.pZ).symm ≪≫
        whiskerRightIso (normalCoimIso L.d) p.pZ ≪≫ p.pd ≪≫
        whiskerLeftIso p.pY (normalCoimIso L'.d).symm ≪≫
        (α_ p.pY (normalCoim L'.d) (twoImg L'.d)).symm
    pf := (twoCoim_isTwoEpi L.a).isoOfCompIso <|
      (α_ (twoCoim L.a) (L.restrictF hc) p.pX).symm ≪≫
        whiskerRightIso (L.restrictFIso hc) p.pX ≪≫ p.pf ≪≫
        whiskerLeftIso p.pA (L'.restrictFIso hc').symm ≪≫
        (α_ p.pA (twoCoim L'.a) (L'.restrictF hc')).symm ≪≫
        whiskerRightIso αCoimA (L'.restrictF hc') ≪≫
        α_ (twoCoim L.a) pCoimA (L'.restrictF hc')
    pg := p.pg
    ph := (twoImg_isTwoMono L'.d).isoOfCompIso <|
      α_ (L.corestrictH hb) pImgD (twoImg L'.d) ≪≫
        whiskerLeftIso (L.corestrictH hb) αImgD.symm ≪≫
        (α_ (L.corestrictH hb) (twoImg L.d) p.pZ).symm ≪≫
        whiskerRightIso (L.corestrictHIso hb) p.pZ ≪≫ p.ph ≪≫
        whiskerLeftIso p.pC (L'.corestrictHIso hb').symm ≪≫
        (α_ p.pC (L'.corestrictH hb') (twoImg L'.d)).symm
    compatLeft := cube_compatLeft_of_epi (twoCoim_isTwoEpi L.a) (twoCoim_isTwoEpi L'.a)
      (coimToImgIso L.a) (L.restrictFIso hc)
      (coimToImgIso L'.a) (L'.restrictFIso hc')
      αCoimA L.φ L'.φ p.pa p.pc p.pf p.pg p.compatLeft
    compatRight := cube_compatRight_of_mono (twoImg_isTwoMono L.d) (twoImg_isTwoMono L'.d)
      (normalCoimIso L.d) (L.corestrictHIso hb)
      (normalCoimIso L'.d) (L'.corestrictHIso hb')
      αImgD L.ψ L'.ψ p.pb p.pd p.pg p.ph p.compatRight }

/-- Compatibility of `SnakeLadder.kerCorestrictEquiv` with `p` and `p.reducedShortLadderMorphism`
(`\label{SS:GeneralCase}`, `\label{T:NaturalSnake}`). -/
@[no_expose]
noncomputable def natIsoKerCorestrictEquiv
    (hc : IsTwoMono L.c) (hb : IsTwoEpi L.b)
    (hc' : IsTwoMono L'.c) (hb' : IsTwoEpi L'.b) :
    L.kerCorestrictEquiv hb ≫ (p.reducedShortLadderMorphism hc hb hc' hb').kerMapC ≅
      p.kerMapC ≫ L'.kerCorestrictEquiv hb' :=
  let p₀ := p.reducedShortLadderMorphism hc hb hc' hb'
  (twoKer_isTwoMono (L'.corestrictH hb')).isoOfCompIso <|
    α_ (L.kerCorestrictEquiv hb) p₀.kerMapC (twoKer (L'.corestrictH hb')) ≪≫
      whiskerLeftIso (L.kerCorestrictEquiv hb) p₀.kerMapCIso.symm ≪≫
      (α_ (L.kerCorestrictEquiv hb) (twoKer (L.corestrictH hb)) p.pC).symm ≪≫
      whiskerRightIso (L.kerCorestrictEquivIso hb).symm p.pC ≪≫
      p.kerMapCIso ≪≫
      whiskerLeftIso p.kerMapC (L'.kerCorestrictEquivIso hb') ≪≫
      (α_ p.kerMapC (L'.kerCorestrictEquiv hb') (twoKer (L'.corestrictH hb'))).symm

/-- Compatibility of `SnakeLadder.cokerRestrictEquiv` with `p` and `p.reducedShortLadderMorphism`
(`\label{SS:GeneralCase}`, `\label{T:NaturalSnake}`). -/
@[no_expose]
noncomputable def natIsoCokerRestrictEquiv
    (hc : IsTwoMono L.c) (hb : IsTwoEpi L.b)
    (hc' : IsTwoMono L'.c) (hb' : IsTwoEpi L'.b) :
    L.cokerRestrictEquiv hc ≫ p.cokerMapX ≅
      (p.reducedShortLadderMorphism hc hb hc' hb').cokerMapX ≫ L'.cokerRestrictEquiv hc' :=
  let p₀ := p.reducedShortLadderMorphism hc hb hc' hb'
  (twoCoker_isTwoEpi (L.restrictF hc)).isoOfCompIso <|
    (α_ (twoCoker (L.restrictF hc)) (L.cokerRestrictEquiv hc) p.cokerMapX).symm ≪≫
      whiskerRightIso (L.cokerRestrictEquivIso hc).symm p.cokerMapX ≪≫
      p.cokerMapXIso.symm ≪≫
      whiskerLeftIso p.pX (L'.cokerRestrictEquivIso hc') ≪≫
      (α_ p.pX (twoCoker (L'.restrictF hc')) (L'.cokerRestrictEquiv hc')).symm ≪≫
      whiskerRightIso p₀.cokerMapXIso (L'.cokerRestrictEquiv hc') ≪≫
      α_ (twoCoker (L.restrictF hc)) p₀.cokerMapX (L'.cokerRestrictEquiv hc')

end InducedSixMaps

/-! ### 6. Short-Row Connecting Naturality and Full 2-Naturality of the Snake Sequence -/

section ConnectingNaturality

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoDiExact B]
  {L L' : SnakeLadder B} (p : SnakeLadderMorphism L L')

/-- Induced morphism `π₁ : L.shortPureConfig₁ hb hh ⟶ L'.shortPureConfig₁ hb' hh'` on the first
pure configuration of the short-row snake construction (`\label{T:NaturalSnake}`). -/
noncomputable def shortPureConfigMorphism₁
    (hb : IsNormalTwoEpi L.b) (hh : IsNormal1Cell L.h)
    (hb' : IsNormalTwoEpi L'.b) (hh' : IsNormal1Cell L'.h) :
    PureConfigurationMorphism (L.shortPureConfig₁ hb hh) (L'.shortPureConfig₁ hb' hh') :=
  let kb := twoKer L.g ≫ L.b
  let kb' := twoKer L'.g ≫ L'.b
  let kbSq := pasteSquare p.kerMapBIso p.pb
  let π₁A := twoImgMap kb kb' p.kerMapB p.pC kbSq
  let π₁a := twoImgMapRightIso kb kb' p.kerMapB p.pC kbSq
  { πA := π₁A
    πY := p.pC
    πC := twoCokerMap (twoImg kb) (twoImg kb') π₁A p.pC π₁a
    πX := p.kerMapC
    πZ := twoImgMap L.h L'.h p.pC p.pZ p.ph
    πa := π₁a
    πb := (twoCokerMapIso (twoImg kb) (twoImg kb') π₁A p.pC π₁a).symm
    πc := p.kerMapCIso
    πd := twoImgMapLeftIso L.h L'.h p.pC p.pZ p.ph }

/-- Induced morphism `π₃ : L.shortPureConfig₃ hc hf ⟶ L'.shortPureConfig₃ hc' hf'` on the third
pure configuration of the short-row snake construction (`\label{T:NaturalSnake}`). -/
noncomputable def shortPureConfigMorphism₃
    (hc : IsNormalTwoMono L.c) (hf : IsNormal1Cell L.f)
    (hc' : IsNormalTwoMono L'.c) (hf' : IsNormal1Cell L'.f) :
    PureConfigurationMorphism (L.shortPureConfig₃ hc hf) (L'.shortPureConfig₃ hc' hf') :=
  let cq := L.c ≫ twoCoker L.g
  let cq' := L'.c ≫ twoCoker L'.g
  let cqSq := pasteSquare p.pc p.cokerMapYIso.symm
  let π₃Z := twoCoimMap cq cq' p.pX p.cokerMapY cqSq
  let π₃d := (twoCoimMapLeftIso cq cq' p.pX p.cokerMapY cqSq).symm
  { πA := twoImgMap L.f L'.f p.pA p.pX p.pf
    πY := p.pX
    πC := p.cokerMapX
    πX := twoKerMap (twoCoim cq) (twoCoim cq') p.pX π₃Z π₃d
    πZ := π₃Z
    πa := twoImgMapRightIso L.f L'.f p.pA p.pX p.pf
    πb := p.cokerMapXIso.symm
    πc := twoKerMapIso (twoCoim cq) (twoCoim cq') p.pX π₃Z π₃d
    πd := π₃d }

/-- Induced morphism `π₂ : L.shortPureConfig₂ ... ⟶ L'.shortPureConfig₂ ...` on the second pure
configuration of the short-row snake construction (`\label{T:NaturalSnake}`). -/
noncomputable def shortPureConfigMorphism₂
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsShortTwoExact L'.a L'.b) (hbot' : IsShortTwoExact L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    PureConfigurationMorphism (L.shortPureConfig₂ htop hbot hf hg hh)
      (L'.shortPureConfig₂ htop' hbot' hf' hg' hh') :=
  let hb : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  let hc : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  let hb' : IsNormalTwoEpi L'.b := ⟨L'.A, L'.a, htop'.2⟩
  let hc' : IsNormalTwoMono L'.c := ⟨L'.Z, L'.d, hbot'.1⟩
  let π₁ := p.shortPureConfigMorphism₁ hb hh hb' hh'
  let π₃ := p.shortPureConfigMorphism₃ hc hf hc' hf'
  let π₂Y := twoImgMap L.g L'.g p.pB p.pY p.pg
  let αImgG_L := twoImgMapLeftIso L.g L'.g p.pB p.pY p.pg
  let αImgG_R := twoImgMapRightIso L.g L'.g p.pB p.pY p.pg
  let αImgF_L := twoImgMapLeftIso L.f L'.f p.pA p.pX p.pf
  let αImgH_R := twoImgMapRightIso L.h L'.h p.pC p.pZ p.ph
  { πA := π₃.πA
    πY := π₂Y
    πC := π₁.πC
    πX := π₃.πX
    πZ := π₁.πZ
    πa := hf.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso <|
      (α_ (normalCoim L.f) (L.shortEll hf) π₂Y).symm ≪≫
        whiskerRightIso (L.shortEllIso hf).symm π₂Y ≪≫
        α_ L.a (normalCoim L.g) π₂Y ≪≫
        whiskerLeftIso L.a αImgG_L ≪≫
        (α_ L.a p.pB (normalCoim L'.g)).symm ≪≫
        whiskerRightIso p.pa (normalCoim L'.g) ≪≫
        α_ p.pA L'.a (normalCoim L'.g) ≪≫
        whiskerLeftIso p.pA (L'.shortEllIso hf') ≪≫
        (α_ p.pA (normalCoim L'.f) (L'.shortEll hf')).symm ≪≫
        whiskerRightIso αImgF_L.symm (L'.shortEll hf') ≪≫
        α_ (normalCoim L.f) π₃.πA (L'.shortEll hf')
    πb := hg.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso <|
      (α_ (normalCoim L.g) (L.shortPi hg) π₁.πC).symm ≪≫
        whiskerRightIso (L.shortPiIso hg).symm π₁.πC ≪≫
        α_ L.b (twoCoker (twoImg (twoKer L.g ≫ L.b))) π₁.πC ≪≫
        whiskerLeftIso L.b π₁.πb ≪≫
        (α_ L.b p.pC (twoCoker (twoImg (twoKer L'.g ≫ L'.b)))).symm ≪≫
        whiskerRightIso p.pb (twoCoker (twoImg (twoKer L'.g ≫ L'.b))) ≪≫
        α_ p.pB L'.b (twoCoker (twoImg (twoKer L'.g ≫ L'.b))) ≪≫
        whiskerLeftIso p.pB (L'.shortPiIso hg') ≪≫
        (α_ p.pB (normalCoim L'.g) (L'.shortPi hg')).symm ≪≫
        whiskerRightIso αImgG_L.symm (L'.shortPi hg') ≪≫
        α_ (normalCoim L.g) π₂Y (L'.shortPi hg')
    πc := (twoImg_isTwoMono L'.g).isoOfCompIso <|
      α_ L.shortEll' π₂Y (twoImg L'.g) ≪≫
        whiskerLeftIso L.shortEll' αImgG_R.symm ≪≫
        (α_ L.shortEll' (twoImg L.g) p.pY).symm ≪≫
        whiskerRightIso L.shortEll'Iso p.pY ≪≫
        α_ (twoKer (twoCoim (L.c ≫ twoCoker L.g))) L.c p.pY ≪≫
        whiskerLeftIso (twoKer (twoCoim (L.c ≫ twoCoker L.g))) p.pc ≪≫
        (α_ (twoKer (twoCoim (L.c ≫ twoCoker L.g))) p.pX L'.c).symm ≪≫
        whiskerRightIso π₃.πc L'.c ≪≫
        α_ π₃.πX (twoKer (twoCoim (L'.c ≫ twoCoker L'.g))) L'.c ≪≫
        whiskerLeftIso π₃.πX L'.shortEll'Iso.symm ≪≫
        (α_ π₃.πX L'.shortEll' (twoImg L'.g)).symm
    πd := (twoImg_isTwoMono L'.h).isoOfCompIso <|
      α_ (L.shortPi' hg) π₁.πZ (twoImg L'.h) ≪≫
        whiskerLeftIso (L.shortPi' hg) αImgH_R.symm ≪≫
        (α_ (L.shortPi' hg) (twoImg L.h) p.pZ).symm ≪≫
        whiskerRightIso (L.shortPi'Iso hg) p.pZ ≪≫
        α_ (twoImg L.g) L.d p.pZ ≪≫
        whiskerLeftIso (twoImg L.g) p.pd ≪≫
        (α_ (twoImg L.g) p.pY L'.d).symm ≪≫
        whiskerRightIso αImgG_R L'.d ≪≫
        α_ π₂Y (twoImg L'.g) L'.d ≪≫
        whiskerLeftIso π₂Y (L'.shortPi'Iso hg').symm ≪≫
        (α_ π₂Y (L'.shortPi' hg') (twoImg L'.h)).symm }

/-- Consecutive pure configurations `P₁` and `P₂` induce the same 1-morphism on
`twoKerObj (L.shortT hb)` (`\label{T:NaturalSnake}`). -/
theorem shortPureConfigMorphism₁_kerMap_eq
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsShortTwoExact L'.a L'.b) (hbot' : IsShortTwoExact L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    (p.shortPureConfigMorphism₁ ⟨L.A, L.a, htop.2⟩ hh ⟨L'.A, L'.a, htop'.2⟩ hh').kerMap =
      (p.shortPureConfigMorphism₂ htop hbot hf hg hh htop' hbot' hf' hg' hh').kerMap :=
  rfl

/-- Consecutive pure configurations `P₂` and `P₃` induce the same 1-morphism on
`twoCokerObj (L.shortS hc hf)` (`\label{T:NaturalSnake}`). -/
theorem shortPureConfigMorphism₂_cokerMap_eq
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsShortTwoExact L'.a L'.b) (hbot' : IsShortTwoExact L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    (p.shortPureConfigMorphism₂ htop hbot hf hg hh htop' hbot' hf' hg' hh').cokerMap =
      (p.shortPureConfigMorphism₃ ⟨L.Z, L.d, hbot.1⟩ hf ⟨L'.Z, L'.d, hbot'.1⟩ hf').cokerMap :=
  rfl

/-- Short-row connecting naturality 2-isomorphism
`L.connectingShort ... ≫ p.cokerMapX ≅ p.kerMapC ≫ L'.connectingShort ...`
obtained by pasting the naturality squares of `P₁`, `P₂` (inverted), and `P₃` with those of
`shortU₁`, `shortV₃`, `twoCoker L.kerB`, and `twoKer L.cokerC` (`\label{T:NaturalSnake}`). -/
@[no_expose]
noncomputable def natIsoConnectingShort
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsShortTwoExact L'.a L'.b) (hbot' : IsShortTwoExact L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    L.connectingShort htop hbot hf hg hh ≫ p.cokerMapX ≅
      p.kerMapC ≫ L'.connectingShort htop' hbot' hf' hg' hh' :=
  let hb : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  let hc : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  let hb' : IsNormalTwoEpi L'.b := ⟨L'.A, L'.a, htop'.2⟩
  let hc' : IsNormalTwoMono L'.c := ⟨L'.Z, L'.d, hbot'.1⟩
  let π₁ := p.shortPureConfigMorphism₁ hb hh hb' hh'
  let π₂ := p.shortPureConfigMorphism₂ htop hbot hf hg hh htop' hbot' hf' hg' hh'
  let π₃ := p.shortPureConfigMorphism₃ hc hf hc' hf'
  let v₁ := twoCokerMap L.kerB L'.kerB p.kerMapB p.kerMapC p.natIsoKerB
  let sq₁ : twoCoker L.kerB ≫ v₁ ≅ p.kerMapC ≫ twoCoker L'.kerB :=
    (twoCokerMapIso L.kerB L'.kerB p.kerMapB p.kerMapC p.natIsoKerB).symm
  let sq₂ : L.shortU₁ hb ≫ π₁.cokerMap ≅ v₁ ≫ L'.shortU₁ hb' :=
    (twoCoker_isTwoEpi L.kerB).isoOfCompIso <|
      (α_ (twoCoker L.kerB) (L.shortU₁ hb) π₁.cokerMap).symm ≪≫
        whiskerRightIso (L.shortU₁Iso hb).symm π₁.cokerMap ≪≫
        π₁.cokerMapIso.symm ≪≫
        whiskerLeftIso p.kerMapC (L'.shortU₁Iso hb') ≪≫
        (α_ p.kerMapC (twoCoker L'.kerB) (L'.shortU₁ hb')).symm ≪≫
        whiskerRightIso sq₁.symm (L'.shortU₁ hb') ≪≫
        α_ (twoCoker L.kerB) v₁ (L'.shortU₁ hb')
  let sq₃ := π₁.naturalComparisonIso.symm
  let z₂_eqv := @IsEquivalence.asEquivalence _ _ _ _
    (L.shortPureConfig₂ htop hbot hf hg hh).pureSnakeComparison
    (L.shortPureConfig₂ htop hbot hf hg hh).isEquivalence_pureSnakeComparison
  let z₂'_eqv := @IsEquivalence.asEquivalence _ _ _ _
    (L'.shortPureConfig₂ htop' hbot' hf' hg' hh').pureSnakeComparison
    (L'.shortPureConfig₂ htop' hbot' hf' hg' hh').isEquivalence_pureSnakeComparison
  let sq₄ := equivInvSquareIso z₂_eqv z₂'_eqv π₂.naturalComparisonIso
  let sq₅ := π₃.naturalComparisonIso.symm
  let v₆ := twoKerMap L.cokerC L'.cokerC p.cokerMapX p.cokerMapY p.natIsoCokerC
  let sq₇ : twoKer L.cokerC ≫ p.cokerMapX ≅ v₆ ≫ twoKer L'.cokerC :=
    twoKerMapIso L.cokerC L'.cokerC p.cokerMapX p.cokerMapY p.natIsoCokerC
  let sq₆ : L.shortV₃ hc ≫ v₆ ≅ π₃.kerMap ≫ L'.shortV₃ hc' :=
    (twoKer_isTwoMono L'.cokerC).isoOfCompIso <|
      α_ (L.shortV₃ hc) v₆ (twoKer L'.cokerC) ≪≫
        whiskerLeftIso (L.shortV₃ hc) sq₇.symm ≪≫
        (α_ (L.shortV₃ hc) (twoKer L.cokerC) p.cokerMapX).symm ≪≫
        whiskerRightIso (L.shortV₃Iso hc).symm p.cokerMapX ≪≫
        π₃.kerMapIso ≪≫
        whiskerLeftIso π₃.kerMap (L'.shortV₃Iso hc') ≪≫
        (α_ π₃.kerMap (L'.shortV₃ hc') (twoKer L'.cokerC)).symm
  let sq_z₁ := pasteSquare sq₂ sq₃
  let sq_z₃ := pasteSquare sq₅ sq₆
  let sq_z := pasteSquare sq_z₁ (pasteSquare sq₄ sq_z₃)
  pasteSquare sq₁ (pasteSquare sq_z sq₇)

/-- General connecting naturality 2-isomorphism
`L.connecting ... ≫ p.cokerMapX ≅ p.kerMapC ≫ L'.connecting ...`
obtained by combining `natIsoKerCorestrictEquiv`, `natIsoConnectingShort` on
`p.reducedShortLadderMorphism` (which uses both `p.compatLeft` and `p.compatRight`), and
`natIsoCokerRestrictEquiv` (`\label{T:NaturalSnake}`). -/
@[no_expose]
noncomputable def natIsoConnecting
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsTwoExactPair L'.a L'.b) (hb'_epi : IsNormalTwoEpi L'.b)
    (hc'_mono : IsNormalTwoMono L'.c) (hbot' : IsTwoExactPair L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    L.connecting htop hb_epi hc_mono hbot hf hg hh ≫ p.cokerMapX ≅
      p.kerMapC ≫ L'.connecting htop' hb'_epi hc'_mono hbot' hf' hg' hh' :=
  let p₀ := p.reducedShortLadderMorphism
    hc_mono.isTwoMono hb_epi.isTwoEpi hc'_mono.isTwoMono hb'_epi.isTwoEpi
  let sqK := p.natIsoKerCorestrictEquiv
    hc_mono.isTwoMono hb_epi.isTwoEpi hc'_mono.isTwoMono hb'_epi.isTwoEpi
  let sqMid := p₀.natIsoConnectingShort
    (L.isShortTwoExact_reducedShortLadder_top htop hb_epi hc_mono.isTwoMono)
    (L.isShortTwoExact_reducedShortLadder_bot hb_epi.isTwoEpi hc_mono hbot)
    (L.isNormal1Cell_restrictF hc_mono.isTwoMono hf) hg
    (L.isNormal1Cell_corestrictH hb_epi.isTwoEpi hh)
    (L'.isShortTwoExact_reducedShortLadder_top htop' hb'_epi hc'_mono.isTwoMono)
    (L'.isShortTwoExact_reducedShortLadder_bot hb'_epi.isTwoEpi hc'_mono hbot')
    (L'.isNormal1Cell_restrictF hc'_mono.isTwoMono hf') hg'
    (L'.isNormal1Cell_corestrictH hb'_epi.isTwoEpi hh')
  let sqC := p.natIsoCokerRestrictEquiv
    hc_mono.isTwoMono hb_epi.isTwoEpi hc'_mono.isTwoMono hb'_epi.isTwoEpi
  pasteSquare sqK (pasteSquare sqMid sqC)

/-- Choice-invariance of connecting naturality (`\label{Rem Naturality Choices}`): transporting
`p.natIsoConnecting` along invertible 2-cells `dConn ≅ L.connecting ...` and
`dConn' ≅ L'.connecting ...` yields a naturality 2-isomorphism
`dConn ≫ p.cokerMapX ≅ p.kerMapC ≫ dConn'` for any choices `dConn` and `dConn'` of the connecting
1-morphisms. -/
noncomputable def natIsoConnecting_of_iso
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsTwoExactPair L'.a L'.b) (hb'_epi : IsNormalTwoEpi L'.b)
    (hc'_mono : IsNormalTwoMono L'.c) (hbot' : IsTwoExactPair L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h)
    {dConn : twoKerObj L.h ⟶ twoCokerObj L.f}
    {dConn' : twoKerObj L'.h ⟶ twoCokerObj L'.f}
    (α : dConn ≅ L.connecting htop hb_epi hc_mono hbot hf hg hh)
    (α' : dConn' ≅ L'.connecting htop' hb'_epi hc'_mono hbot' hf' hg' hh') :
    dConn ≫ p.cokerMapX ≅ p.kerMapC ≫ dConn' :=
  whiskerRightIso α p.cokerMapX ≪≫
    p.natIsoConnecting htop hb_epi hc_mono hbot hf hg hh
      htop' hb'_epi hc'_mono hbot' hf' hg' hh' ≪≫
    whiskerLeftIso p.kerMapC α'.symm

/-- **2-Naturality of the Two-Categorical Snake Lemma** (`\label{T:NaturalSnake}`): in a
2-di-exact strict bicategory `B`, any morphism `p : L ⟶ L'` between two snake ladders satisfying
the hypotheses of `SnakeLadder.snake_lemma_twoDiExact` induces six vertical 1-morphisms
`(p.kerMapA, p.kerMapB, p.kerMapC, p.cokerMapX, p.cokerMapY, p.cokerMapZ)` between their six-term
snake sequences such that all five squares commute up to invertible 2-cells. -/
theorem naturality_snake
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsTwoExactPair L'.a L'.b) (hb'_epi : IsNormalTwoEpi L'.b)
    (hc'_mono : IsNormalTwoMono L'.c) (hbot' : IsTwoExactPair L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    let dConn := L.connecting htop hb_epi hc_mono hbot hf hg hh
    let dConn' := L'.connecting htop' hb'_epi hc'_mono hbot' hf' hg' hh'
    Nonempty (L.kerA ≫ p.kerMapB ≅ p.kerMapA ≫ L'.kerA) ∧
      Nonempty (L.kerB ≫ p.kerMapC ≅ p.kerMapB ≫ L'.kerB) ∧
      Nonempty (dConn ≫ p.cokerMapX ≅ p.kerMapC ≫ dConn') ∧
      Nonempty (L.cokerC ≫ p.cokerMapY ≅ p.cokerMapX ≫ L'.cokerC) ∧
      Nonempty (L.cokerD ≫ p.cokerMapZ ≅ p.cokerMapY ≫ L'.cokerD) :=
  ⟨⟨p.natIsoKerA⟩, ⟨p.natIsoKerB⟩,
    ⟨p.natIsoConnecting htop hb_epi hc_mono hbot hf hg hh
      htop' hb'_epi hc'_mono hbot' hf' hg' hh'⟩,
    ⟨p.natIsoCokerC⟩, ⟨p.natIsoCokerD⟩⟩

end ConnectingNaturality

/-- 1-categorical specialization of `\label{T:NaturalSnake}` to any di-exact 1-category `C` via
`LocallyDiscrete C`: every morphism of snake ladders induces a strictly commutative ladder of
six-term snake sequences. -/
theorem naturality_snake_locallyDiscrete {C : Type u} [Category.{v} C]
    [IsTwoDiExact (LocallyDiscrete C)]
    {L L' : SnakeLadder (LocallyDiscrete C)} (p : SnakeLadderMorphism L L')
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (htop' : IsTwoExactPair L'.a L'.b) (hb'_epi : IsNormalTwoEpi L'.b)
    (hc'_mono : IsNormalTwoMono L'.c) (hbot' : IsTwoExactPair L'.c L'.d)
    (hf' : IsNormal1Cell L'.f) (hg' : IsNormal1Cell L'.g) (hh' : IsNormal1Cell L'.h) :
    let dConn := L.connecting htop hb_epi hc_mono hbot hf hg hh
    let dConn' := L'.connecting htop' hb'_epi hc'_mono hbot' hf' hg' hh'
    L.kerA ≫ p.kerMapB = p.kerMapA ≫ L'.kerA ∧ L.kerB ≫ p.kerMapC = p.kerMapB ≫ L'.kerB ∧
      dConn ≫ p.cokerMapX = p.kerMapC ≫ dConn' ∧
      L.cokerC ≫ p.cokerMapY = p.cokerMapX ≫ L'.cokerC ∧
      L.cokerD ≫ p.cokerMapZ = p.cokerMapY ≫ L'.cokerD :=
  ⟨LocallyDiscrete.eq_of_hom p.natIsoKerA.hom,
    LocallyDiscrete.eq_of_hom p.natIsoKerB.hom,
    LocallyDiscrete.eq_of_hom
      (p.natIsoConnecting htop hb_epi hc_mono hbot hf hg hh
        htop' hb'_epi hc'_mono hbot' hf' hg' hh').hom,
    LocallyDiscrete.eq_of_hom p.natIsoCokerC.hom,
    LocallyDiscrete.eq_of_hom p.natIsoCokerD.hom⟩

/-- Abelian specialization of `\label{T:NaturalSnake}` (`\label{Ex DiExact}`): in any abelian
category `C`, every morphism of snake ladders with exact rows induces a strictly commutative ladder
of six-term snake sequences. -/
theorem naturality_snake_locallyDiscrete_abelian {C : Type u} [Category.{v} C] [Abelian C]
    {L L' : SnakeLadder (LocallyDiscrete C)} (p : SnakeLadderMorphism L L')
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (htop' : IsTwoExactPair L'.a L'.b) (hb'_epi : IsNormalTwoEpi L'.b)
    (hc'_mono : IsNormalTwoMono L'.c) (hbot' : IsTwoExactPair L'.c L'.d) :
    let dConn := L.connecting htop hb_epi hc_mono hbot
      (isNormal1Cell_locallyDiscrete L.f)
      (isNormal1Cell_locallyDiscrete L.g)
      (isNormal1Cell_locallyDiscrete L.h)
    let dConn' := L'.connecting htop' hb'_epi hc'_mono hbot'
      (isNormal1Cell_locallyDiscrete L'.f)
      (isNormal1Cell_locallyDiscrete L'.g)
      (isNormal1Cell_locallyDiscrete L'.h)
    L.kerA ≫ p.kerMapB = p.kerMapA ≫ L'.kerA ∧ L.kerB ≫ p.kerMapC = p.kerMapB ≫ L'.kerB ∧
      dConn ≫ p.cokerMapX = p.kerMapC ≫ dConn' ∧
      L.cokerC ≫ p.cokerMapY = p.cokerMapX ≫ L'.cokerC ∧
      L.cokerD ≫ p.cokerMapZ = p.cokerMapY ≫ L'.cokerD :=
  p.naturality_snake_locallyDiscrete htop hb_epi hc_mono hbot
    (isNormal1Cell_locallyDiscrete L.f)
    (isNormal1Cell_locallyDiscrete L.g)
    (isNormal1Cell_locallyDiscrete L.h)
    htop' hb'_epi hc'_mono hbot'
    (isNormal1Cell_locallyDiscrete L'.f)
    (isNormal1Cell_locallyDiscrete L'.g)
    (isNormal1Cell_locallyDiscrete L'.h)

end SnakeLadderMorphism

end SnakeLadders

end Papers.arxiv_2609_06428

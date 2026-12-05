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

public import Papers.arxiv_2609_06428.Preliminaries

/-!
# 2-Kernels, 2-Cokernels, Normality, and the Normal Short Five Lemma

This module formalizes Section 3 of Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma*
(`arXiv:2609.06428v1`, excluding Example `\label{Ex Hypoabelianisation}`): 2-z-exact 2-categories,
chosen 2-kernels and 2-cokernels and induced comparison morphisms, normal 2-monomorphisms and
normal 2-epimorphisms, normal and antinormal 1-morphisms, composition and cancellation, short
2-exact sequences, uniqueness of the normal image factorisation, morphisms of short 2-exact
sequences, automatic coherence, and the Normal Short Five Lemma.

## Main declarations

- `IsTwoZExact`, `instIsTwoZExactOpposite`, `twoKerObj`, `twoKer`, `twoKerLift`, `twoKerMap`,
  `twoCokerObj`, `twoCoker`, `twoCokerDesc`, `twoCokerMap`: 2-z-exact strict bicategories and
  chosen 2-kernel/2-cokernel APIs.
- `IsNormalTwoMono`, `IsNormalTwoEpi`, `IsNormal1Cell`, `IsAntinormal1Cell`: normal and
  antinormal 1-morphisms with `Bᵒᵖ` duality bridges.
- `isTwoMono_of_comp_faithful`, `isNormalTwoMono_of_comp_isTwoMono`,
  `isNormal1Cell_iff_comp_equiv`, `isTwoKernel_iff_of_comp_isTwoMono`: composition, transport,
  and kernel/cokernel cancellation.
- `IsShortTwoExact`, `IsNormalTwoEpi.isTwoCokernel_of_isTwoKernel`,
  `IsShortTwoExact.isTrivialObj_left_iff_isEquivalence`, `isEquivalence_tfae_normal`,
  `isNormalTwoMono_iff_isTwoMono_and_isNormal1Cell`: short 2-exact sequences and criteria.
- `normal_image_factorisation_unique`, `isNormal1Cell_of_comp_isTwoMono`: normal image
  factorisation and cancellation of normality.
- `ShortTwoExactMorphism`, `ShortTwoExactMorphism.coherence_free`, `normal_short_five_mono`,
  `normal_short_five_epi`, `normal_short_five_equiv`: morphisms of short 2-exact sequences,
  automatic coherence, and the Normal Short Five Lemma.

## Source correspondence

Compiled source: `snake.tex` (`arXiv:2609.06428v1`, Section 3,
excluding `\label{Ex Hypoabelianisation}`).

- `\label{Def ZExact}`: `IsTwoZExact`, `instIsTwoZExactOpposite`, `twoKerObj`, `twoKer`,
  `twoKerLift`, `twoKerMap`, `twoCokerObj`, `twoCoker`, `twoCokerDesc`, `twoCokerMap`.
- `\label{Def Normal Mono}`, `\label{Def Normal}`: `IsNormalTwoMono`, `IsNormalTwoEpi`,
  `IsNormal1Cell`, `IsAntinormal1Cell`, `isNormal1Cell_op_iff`, `isAntinormal1Cell_op_iff`.
- `\label{Composites of Normal Monos}`: `isTwoMono_of_comp_faithful`,
  `isNormalTwoMono_of_comp_isTwoMono`, `isTwoEpi_of_comp_cofaithful`,
  `isNormalTwoEpi_of_comp_isTwoEpi`.
- `\label{C:NormalTransport}`: `IsNormalTwoMono.comp_equiv_left`,
  `IsNormalTwoMono.comp_equiv_right`, `IsNormalTwoEpi.comp_equiv_left`,
  `IsNormalTwoEpi.comp_equiv_right`, `isNormal1Cell_iff_comp_equiv`,
  `isAntinormal1Cell_iff_comp_equiv`.
- `\label{CoKernel of Composite}`: `isTwoKernel_iff_of_comp_isTwoMono`,
  `isTwoCokernel_iff_of_comp_isTwoEpi`, `twoKerObj_equiv_of_comp_isTwoMono`,
  `twoCokerObj_equiv_of_comp_isTwoEpi`, `isTwoKernel_iff_of_epi_mono`,
  `isTwoCokernel_iff_of_epi_mono`.
- `\label{kernel is kernel of its cokernel}`: `IsNormalTwoEpi.isTwoCokernel_of_isTwoKernel`,
  `IsNormalTwoMono.isTwoKernel_of_isTwoCokernel`.
- `\label{Def:SES}`, `\label{Ex SES}`: `IsShortTwoExact`,
  `IsNormalTwoMono.isShortTwoExact_of_isTwoCokernel`,
  `IsNormalTwoEpi.isShortTwoExact_of_isTwoKernel`.
- `\label{Prop Equivalence CoKernel}`: `IsShortTwoExact.isTrivialObj_left_iff_isEquivalence`,
  `IsShortTwoExact.isTrivialObj_right_iff_isEquivalence`.
- `\label{Trivial Kernel Normal Mono}`: `IsNormal1Cell.isNormalTwoMono_of_isTrivialObj_kernel`,
  `IsNormal1Cell.isNormalTwoEpi_of_isTrivialObj_cokernel`.
- `\label{Normal Epi Mono Equivalence}`: `IsNormalTwoEpi.isEquivalence_of_isTwoMono`,
  `IsNormalTwoMono.isEquivalence_of_isTwoEpi`.
- `\label{Equivalence Is Mono Plus Normal Epi}`: `isEquivalence_tfae_normal`.
- `\label{Normal Mono Criterion}`: `isNormalTwoMono_iff_isTwoMono_and_isNormal1Cell`,
  `isNormalTwoEpi_iff_isTwoEpi_and_isNormal1Cell`.
- `\label{Normal Equivalence Trivial}`: `IsNormal1Cell.isEquivalence_iff_trivial_kernel_cokernel`.
- `\label{Image Factorisation of Normal Map is Unique}`: `normal_image_factorisation_unique`,
  `isNormalTwoEpi_and_isNormalTwoMono_of_factor_isNormal1Cell`.
- `\label{P:NormalCancel}`: `isNormal1Cell_of_comp_isTwoMono`, `isNormal1Cell_of_isTwoEpi_comp`.
- `\label{Def:morphism of SES}`, `\label{P:CoherenceFree}`: `ShortTwoExactMorphism`,
  `ShortTwoExactMorphism.coherence_free`.
- `\label{NSFL}`, `\label{Rem NSFL Hypotheses}`: `isTrivialObj_kernel_of_shortFive_mono`,
  `isTrivialObj_cokernel_of_shortFive_epi`, `normal_short_five_mono`, `normal_short_five_epi`,
  `normal_short_five_equiv`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite

universe w v u

/-! ### 1. 2-z-Exact 2-Categories and Chosen 2-Kernels / 2-Cokernels -/

section ZExact

/-- A strict bicategory `B` is 2-z-exact if it has a strong bizero object and admits 2-kernels
and 2-cokernels for all 1-morphisms. -/
class IsTwoZExact (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] : Prop
    extends HasStrongBizero B where
  /-- Every 1-morphism admits a 2-kernel. -/
  exists_twoKernel : ∀ ⦃A C : B⦄ (f : A ⟶ C), ∃ (K : B) (k : K ⟶ A), IsTwoKernel k f
  /-- Every 1-morphism admits a 2-cokernel. -/
  exists_twoCokernel : ∀ ⦃A C : B⦄ (f : A ⟶ C), ∃ (Q : B) (q : C ⟶ Q), IsTwoCokernel f q

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The 1-cell opposite of a 2-z-exact 2-category is again 2-z-exact. -/
instance instIsTwoZExactOpposite [IsTwoZExact B] : IsTwoZExact Bᵒᵖ where
  exists_twoKernel _ _ f :=
    let ⟨Q, q, hq⟩ := IsTwoZExact.exists_twoCokernel f.unop
    ⟨op Q, q.op, (isTwoKernel_op_iff q f.unop).2 hq⟩
  exists_twoCokernel _ _ f :=
    let ⟨K, k, hk⟩ := IsTwoZExact.exists_twoKernel f.unop
    ⟨op K, k.op, (isTwoCokernel_op_iff f.unop k).2 hk⟩

section ChosenKernels

variable [IsTwoZExact B]

/-- The chosen 2-kernel object of `f : A ⟶ C`. -/
noncomputable def twoKerObj {A C : B} (f : A ⟶ C) : B :=
  Classical.choose (IsTwoZExact.exists_twoKernel f)

/-- The chosen 2-kernel 1-morphism `twoKerObj f ⟶ A`. -/
noncomputable def twoKer {A C : B} (f : A ⟶ C) : twoKerObj f ⟶ A :=
  Classical.choose (Classical.choose_spec (IsTwoZExact.exists_twoKernel f))

/-- The chosen `twoKer f` is a 2-kernel of `f`. -/
theorem twoKer_isTwoKernel {A C : B} (f : A ⟶ C) : IsTwoKernel (twoKer f) f :=
  Classical.choose_spec (Classical.choose_spec (IsTwoZExact.exists_twoKernel f))

theorem twoKer_isTwoMono {A C : B} (f : A ⟶ C) : IsTwoMono (twoKer f) :=
  (twoKer_isTwoKernel f).isTwoMono

theorem twoKer_comp_isEssNull {A C : B} (f : A ⟶ C) : IsEssNull (twoKer f ≫ f) :=
  (twoKer_isTwoKernel f).comp_isEssNull

/-- Chosen lift of `z : Z ⟶ A` through `twoKer f` when `z ≫ f` is essentially null. -/
noncomputable def twoKerLift {A C Z : B} (f : A ⟶ C) (z : Z ⟶ A) (hz : IsEssNull (z ≫ f)) :
    Z ⟶ twoKerObj f :=
  Classical.choose ((twoKer_isTwoKernel f).exists_factor z hz)

/-- The witness 2-isomorphism `z ≅ twoKerLift f z hz ≫ twoKer f`. -/
noncomputable def twoKerLiftIso {A C Z : B} (f : A ⟶ C) (z : Z ⟶ A) (hz : IsEssNull (z ≫ f)) :
    z ≅ twoKerLift f z hz ≫ twoKer f :=
  (Classical.choose_spec ((twoKer_isTwoKernel f).exists_factor z hz)).some

/-- For a 2-commutative square `f ≫ c ≅ a ≫ g`, `(twoKer f ≫ a) ≫ g` is essentially null. -/
theorem twoKerMap_null {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A') (c : C ⟶ C')
    (φ : f ≫ c ≅ a ≫ g) : IsEssNull ((twoKer f ≫ a) ≫ g) :=
  ((twoKer_comp_isEssNull f).comp_right c).of_iso
    (α_ (twoKer f) f c ≪≫ whiskerLeftIso (twoKer f) φ ≪≫ (α_ (twoKer f) a g).symm)

/-- Induced morphism `twoKerObj f ⟶ twoKerObj g` from a 2-commutative square `f ≫ c ≅ a ≫ g`. -/
noncomputable def twoKerMap {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A') (c : C ⟶ C')
    (φ : f ≫ c ≅ a ≫ g) : twoKerObj f ⟶ twoKerObj g :=
  twoKerLift g (twoKer f ≫ a) (twoKerMap_null f g a c φ)

/-- The comparison 2-isomorphism `twoKer f ≫ a ≅ twoKerMap f g a c φ ≫ twoKer g`. -/
noncomputable def twoKerMapIso {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A') (c : C ⟶ C')
    (φ : f ≫ c ≅ a ≫ g) : twoKer f ≫ a ≅ twoKerMap f g a c φ ≫ twoKer g :=
  twoKerLiftIso g (twoKer f ≫ a) (twoKerMap_null f g a c φ)

/-- The chosen 2-cokernel object of `f : A ⟶ C`. -/
noncomputable def twoCokerObj {A C : B} (f : A ⟶ C) : B :=
  Classical.choose (IsTwoZExact.exists_twoCokernel f)

/-- The chosen 2-cokernel 1-morphism `C ⟶ twoCokerObj f`. -/
noncomputable def twoCoker {A C : B} (f : A ⟶ C) : C ⟶ twoCokerObj f :=
  Classical.choose (Classical.choose_spec (IsTwoZExact.exists_twoCokernel f))

/-- The chosen `twoCoker f` is a 2-cokernel of `f`. -/
theorem twoCoker_isTwoCokernel {A C : B} (f : A ⟶ C) : IsTwoCokernel f (twoCoker f) :=
  Classical.choose_spec (Classical.choose_spec (IsTwoZExact.exists_twoCokernel f))

theorem twoCoker_isTwoEpi {A C : B} (f : A ⟶ C) : IsTwoEpi (twoCoker f) :=
  (twoCoker_isTwoCokernel f).isTwoEpi

theorem twoCoker_comp_isEssNull {A C : B} (f : A ⟶ C) : IsEssNull (f ≫ twoCoker f) :=
  (twoCoker_isTwoCokernel f).comp_isEssNull

/-- Chosen descent of `z : C ⟶ Z` through `twoCoker f` when `f ≫ z` is essentially null. -/
noncomputable def twoCokerDesc {A C Z : B} (f : A ⟶ C) (z : C ⟶ Z) (hz : IsEssNull (f ≫ z)) :
    twoCokerObj f ⟶ Z :=
  Classical.choose ((twoCoker_isTwoCokernel f).exists_factor z hz)

/-- The witness 2-isomorphism `z ≅ twoCoker f ≫ twoCokerDesc f z hz`. -/
noncomputable def twoCokerDescIso {A C Z : B} (f : A ⟶ C) (z : C ⟶ Z) (hz : IsEssNull (f ≫ z)) :
    z ≅ twoCoker f ≫ twoCokerDesc f z hz :=
  (Classical.choose_spec ((twoCoker_isTwoCokernel f).exists_factor z hz)).some

/-- For a 2-commutative square `f ≫ c ≅ a ≫ g`, `f ≫ (c ≫ twoCoker g)` is essentially null. -/
theorem twoCokerMap_null {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A') (c : C ⟶ C')
    (φ : f ≫ c ≅ a ≫ g) : IsEssNull (f ≫ (c ≫ twoCoker g)) :=
  ((twoCoker_comp_isEssNull g).comp_left a).of_iso
    ((α_ a g (twoCoker g)).symm ≪≫ whiskerRightIso φ.symm (twoCoker g) ≪≫ α_ f c (twoCoker g))

/-- Induced morphism `twoCokerObj f ⟶ twoCokerObj g` from a 2-commutative square
`f ≫ c ≅ a ≫ g`. -/
noncomputable def twoCokerMap {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A') (c : C ⟶ C')
    (φ : f ≫ c ≅ a ≫ g) : twoCokerObj f ⟶ twoCokerObj g :=
  twoCokerDesc f (c ≫ twoCoker g) (twoCokerMap_null f g a c φ)

/-- The comparison 2-isomorphism `c ≫ twoCoker g ≅ twoCoker f ≫ twoCokerMap f g a c φ`. -/
noncomputable def twoCokerMapIso {A C A' C' : B} (f : A ⟶ C) (g : A' ⟶ C') (a : A ⟶ A')
    (c : C ⟶ C') (φ : f ≫ c ≅ a ≫ g) : c ≫ twoCoker g ≅ twoCoker f ≫ twoCokerMap f g a c φ :=
  twoCokerDescIso f (c ≫ twoCoker g) (twoCokerMap_null f g a c φ)

end ChosenKernels

end ZExact

/-! ### 2. Normal 2-Monomorphisms, Normal 2-Epimorphisms, and (Anti)Normal 1-Morphisms -/

section NormalityDefs

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- A 1-morphism `k : K ⟶ A` is a normal 2-monomorphism if it is a 2-kernel of some 1-morphism. -/
def IsNormalTwoMono {K A : B} (k : K ⟶ A) : Prop :=
  ∃ (C : B) (f : A ⟶ C), IsTwoKernel k f

theorem isNormalTwoMono_iff {K A : B} (k : K ⟶ A) :
    IsNormalTwoMono k ↔ ∃ (C : B) (f : A ⟶ C), IsTwoKernel k f := Iff.rfl

/-- A 1-morphism `q : C ⟶ Q` is a normal 2-epimorphism if it is a 2-cokernel of some 1-morphism. -/
def IsNormalTwoEpi {C Q : B} (q : C ⟶ Q) : Prop :=
  ∃ (A : B) (f : A ⟶ C), IsTwoCokernel f q

theorem isNormalTwoEpi_iff {C Q : B} (q : C ⟶ Q) :
    IsNormalTwoEpi q ↔ ∃ (A : B) (f : A ⟶ C), IsTwoCokernel f q := Iff.rfl

/-- A 1-morphism `f : A ⟶ C` is normal if it is 2-isomorphic to a composite `e ≫ m` with `e` a
normal 2-epimorphism and `m` a normal 2-monomorphism. -/
def IsNormal1Cell {A C : B} (f : A ⟶ C) : Prop :=
  ∃ (I : B) (e : A ⟶ I) (m : I ⟶ C), IsNormalTwoEpi e ∧ IsNormalTwoMono m ∧ Nonempty (f ≅ e ≫ m)

theorem isNormal1Cell_iff {A C : B} (f : A ⟶ C) :
    IsNormal1Cell f ↔
      ∃ (I : B) (e : A ⟶ I) (m : I ⟶ C),
        IsNormalTwoEpi e ∧ IsNormalTwoMono m ∧ Nonempty (f ≅ e ≫ m) := Iff.rfl

/-- A 1-morphism `f : A ⟶ C` is antinormal if it is 2-isomorphic to a composite `m ≫ e` with `m`
a normal 2-monomorphism and `e` a normal 2-epimorphism. -/
def IsAntinormal1Cell {A C : B} (f : A ⟶ C) : Prop :=
  ∃ (I : B) (m : A ⟶ I) (e : I ⟶ C), IsNormalTwoMono m ∧ IsNormalTwoEpi e ∧ Nonempty (f ≅ m ≫ e)

theorem isAntinormal1Cell_iff {A C : B} (f : A ⟶ C) :
    IsAntinormal1Cell f ↔
      ∃ (I : B) (m : A ⟶ I) (e : I ⟶ C),
        IsNormalTwoMono m ∧ IsNormalTwoEpi e ∧ Nonempty (f ≅ m ≫ e) := Iff.rfl

/-- Every normal 2-monomorphism is a 2-monomorphism. -/
theorem IsNormalTwoMono.isTwoMono {K A : B} {k : K ⟶ A} (hk : IsNormalTwoMono k) : IsTwoMono k :=
  let ⟨_, _, h⟩ := hk; h.isTwoMono

/-- Every normal 2-epimorphism is a 2-epimorphism. -/
theorem IsNormalTwoEpi.isTwoEpi {C Q : B} {q : C ⟶ Q} (hq : IsNormalTwoEpi q) : IsTwoEpi q :=
  let ⟨_, _, h⟩ := hq; h.isTwoEpi

@[simp, grind =]
theorem isNormalTwoMono_op_iff {C Q : B} (q : C ⟶ Q) :
    IsNormalTwoMono q.op ↔ IsNormalTwoEpi q :=
  ⟨fun ⟨A, f, hf⟩ ↦ ⟨A.unop, f.unop, (isTwoKernel_op_iff q f.unop).1 hf⟩,
   fun ⟨A, f, hf⟩ ↦ ⟨op A, f.op, (isTwoKernel_op_iff q f).2 hf⟩⟩

@[simp, grind =]
theorem isNormalTwoEpi_op_iff {K A : B} (k : K ⟶ A) :
    IsNormalTwoEpi k.op ↔ IsNormalTwoMono k :=
  ⟨fun ⟨C, f, hf⟩ ↦ ⟨C.unop, f.unop, (isTwoCokernel_op_iff f.unop k).1 hf⟩,
   fun ⟨C, f, hf⟩ ↦ ⟨op C, f.op, (isTwoCokernel_op_iff f k).2 hf⟩⟩

/-- Normality of 1-morphisms is self-dual under 1-cell opposition `Bᵒᵖ`. -/
@[simp, grind =]
theorem isNormal1Cell_op_iff {A C : B} (f : A ⟶ C) : IsNormal1Cell f.op ↔ IsNormal1Cell f :=
  ⟨fun ⟨I, e, m, he, hm, ⟨α⟩⟩ ↦
      ⟨I.unop, m.unop, e.unop, (isNormalTwoMono_op_iff m.unop).1 hm,
        (isNormalTwoEpi_op_iff e.unop).1 he, ⟨α.unop2⟩⟩,
   fun ⟨I, e, m, he, hm, ⟨α⟩⟩ ↦
      ⟨op I, m.op, e.op, (isNormalTwoEpi_op_iff m).2 hm,
        (isNormalTwoMono_op_iff e).2 he, ⟨α.op2⟩⟩⟩

/-- Antinormality of 1-morphisms is self-dual under 1-cell opposition `Bᵒᵖ`. -/
@[simp, grind =]
theorem isAntinormal1Cell_op_iff {A C : B} (f : A ⟶ C) :
    IsAntinormal1Cell f.op ↔ IsAntinormal1Cell f :=
  ⟨fun ⟨I, m, e, hm, he, ⟨α⟩⟩ ↦
      ⟨I.unop, e.unop, m.unop, (isNormalTwoEpi_op_iff e.unop).1 he,
        (isNormalTwoMono_op_iff m.unop).1 hm, ⟨α.unop2⟩⟩,
   fun ⟨I, m, e, hm, he, ⟨α⟩⟩ ↦
      ⟨op I, e.op, m.op, (isNormalTwoMono_op_iff e).2 he,
        (isNormalTwoEpi_op_iff m).2 hm, ⟨α.op2⟩⟩⟩

theorem IsNormalTwoMono.of_iso {K A : B} {k k' : K ⟶ A} (hk : IsNormalTwoMono k) (e : k ≅ k') :
    IsNormalTwoMono k' := let ⟨C, f, hf⟩ := hk; ⟨C, f, hf.of_iso_ker e⟩

theorem isNormalTwoMono_congr {K A : B} {k k' : K ⟶ A} (e : k ≅ k') :
    IsNormalTwoMono k ↔ IsNormalTwoMono k' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem IsNormalTwoEpi.of_iso {C Q : B} {q q' : C ⟶ Q} (hq : IsNormalTwoEpi q) (e : q ≅ q') :
    IsNormalTwoEpi q' := let ⟨A, f, hf⟩ := hq; ⟨A, f, hf.of_iso_coker e⟩

theorem isNormalTwoEpi_congr {C Q : B} {q q' : C ⟶ Q} (e : q ≅ q') :
    IsNormalTwoEpi q ↔ IsNormalTwoEpi q' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem IsNormal1Cell.of_iso {A C : B} {f g : A ⟶ C} (hf : IsNormal1Cell f) (α : f ≅ g) :
    IsNormal1Cell g := let ⟨I, e, m, he, hm, ⟨β⟩⟩ := hf; ⟨I, e, m, he, hm, ⟨α.symm ≪≫ β⟩⟩

theorem isNormal1Cell_congr {A C : B} {f g : A ⟶ C} (α : f ≅ g) :
    IsNormal1Cell f ↔ IsNormal1Cell g := ⟨fun h ↦ h.of_iso α, fun h ↦ h.of_iso α.symm⟩

theorem IsAntinormal1Cell.of_iso {A C : B} {f g : A ⟶ C} (hf : IsAntinormal1Cell f) (α : f ≅ g) :
    IsAntinormal1Cell g := let ⟨I, m, e, hm, he, ⟨β⟩⟩ := hf; ⟨I, m, e, hm, he, ⟨α.symm ≪≫ β⟩⟩

theorem isAntinormal1Cell_congr {A C : B} {f g : A ⟶ C} (α : f ≅ g) :
    IsAntinormal1Cell f ↔ IsAntinormal1Cell g := ⟨fun h ↦ h.of_iso α, fun h ↦ h.of_iso α.symm⟩

end NormalityDefs

/-! ### 3. Composition, Transport, and Kernel/Cokernel Cancellation -/

section CompositionCancellation

variable {B : Type u} [Bicategory.{w, v} B]

/-- If `h ≅ f ≫ g` is a 2-monomorphism and `g` is faithful, then `f` is a 2-monomorphism. -/
theorem isTwoMono_of_comp_faithful {A C D : B} {f : A ⟶ C} {g : C ⟶ D} {h : A ⟶ D}
    (e : h ≅ f ≫ g) (hh : IsTwoMono h) (hg : IsFaithful1Cell g) : IsTwoMono f := by
  have hfg : IsTwoMono (f ≫ g) := hh.of_iso e
  intro Z u v lam
  let lam' : u ≫ f ≫ g ⟶ v ≫ f ≫ g := (α_ u f g).inv ≫ (lam ▷ g) ≫ (α_ v f g).hom
  obtain ⟨φ, hφ, hφu⟩ := hfg lam'
  refine ⟨φ, ?_, fun ξ hξ ↦ hφu ξ ?_⟩
  · apply hg
    have h1 : (α_ u f g).inv ≫ (φ ▷ f) ▷ g ≫ (α_ v f g).hom =
        (α_ u f g).inv ≫ lam ▷ g ≫ (α_ v f g).hom := by
      rw [← whiskerRight_comp]; exact hφ
    exact (cancel_mono (α_ v f g).hom).1 ((cancel_epi (α_ u f g).inv).1 h1)
  · change ξ ▷ (f ≫ g) = lam'
    rw [whiskerRight_comp, hξ]

/-- Dual: if `h ≅ f ≫ g` is a 2-epimorphism and `f` is cofaithful, then `g` is a 2-epimorphism. -/
theorem isTwoEpi_of_comp_cofaithful {A C D : B} {f : A ⟶ C} {g : C ⟶ D} {h : A ⟶ D}
    (e : h ≅ f ≫ g) (hh : IsTwoEpi h) (hf : IsCofaithful1Cell f) : IsTwoEpi g :=
  (isTwoMono_op_iff g).1 (isTwoMono_of_comp_faithful e.op2
    ((isTwoMono_op_iff h).2 hh) ((isFaithful1Cell_op_iff f).2 hf))

section WithBizero

variable [HasStrongBizero B]

/-- If `h ≅ f ≫ g` is a normal 2-monomorphism and `g` is a 2-monomorphism, then `f` is a normal
2-monomorphism. -/
theorem isNormalTwoMono_of_comp_isTwoMono {A C D : B} {f : A ⟶ C} {g : C ⟶ D} {h : A ⟶ D}
    (e : h ≅ f ≫ g) (hg : IsTwoMono g) (hh : IsNormalTwoMono h) : IsNormalTwoMono f := by
  obtain ⟨E, ℓ, hℓ⟩ := hh
  have hfg : IsTwoKernel (f ≫ g) ℓ := hℓ.of_iso_ker e
  refine ⟨E, g ≫ ℓ, (isTwoKernel_iff f (g ≫ ℓ)).2 ⟨?_, fun M r hr ↦ ?_, ?_⟩⟩
  · exact hfg.comp_isEssNull.of_iso (α_ f g ℓ)
  · obtain ⟨s, ⟨β⟩⟩ := hfg.exists_factor (r ≫ g) (hr.of_iso (α_ r g ℓ).symm)
    exact ⟨s, ⟨hg.isoOfCompIso (β ≪≫ (α_ s f g).symm)⟩⟩
  · exact isTwoMono_of_comp_faithful e hℓ.isTwoMono hg.isFaithful1Cell

/-- Dual: if `h ≅ f ≫ g` is a normal 2-epimorphism and `f` is a 2-epimorphism, then `g` is a normal
2-epimorphism. -/
theorem isNormalTwoEpi_of_comp_isTwoEpi {A C D : B} {f : A ⟶ C} {g : C ⟶ D} {h : A ⟶ D}
    (e : h ≅ f ≫ g) (hf : IsTwoEpi f) (hh : IsNormalTwoEpi h) : IsNormalTwoEpi g :=
  (isNormalTwoMono_op_iff g).1 (isNormalTwoMono_of_comp_isTwoMono e.op2
    ((isTwoMono_op_iff f).2 hf) ((isNormalTwoMono_op_iff h).2 hh))

/-- Composing a 2-kernel `k : K ⟶ A` of `f` with internal equivalences `u : K' ⟶ K` and
`w : A ⟶ A'` yields a 2-kernel `u ≫ k ≫ w` of `IsEquivalence.inv w ≫ f`. -/
theorem IsTwoKernel.comp_equiv {K' K A A' C : B} {k : K ⟶ A} {f : A ⟶ C} (hk : IsTwoKernel k f)
    (u : K' ⟶ K) (w : A ⟶ A') [IsEquivalence u] [IsEquivalence w] :
    IsTwoKernel (u ≫ k ≫ w) (IsEquivalence.inv w ≫ f) := by
  let ew := IsEquivalence.asEquivalence w
  let eu := IsEquivalence.asEquivalence u
  refine (isTwoKernel_iff _ _).2 ⟨?_, fun Z z hz ↦ ?_,
    (IsEquivalence.isTwoMono u).comp (hk.isTwoMono.comp (IsEquivalence.isTwoMono w))⟩
  · have hiso : (u ≫ k ≫ w) ≫ (IsEquivalence.inv w ≫ f) ≅ u ≫ (k ≫ f) :=
      α_ u (k ≫ w) (ew.inv ≫ f) ≪≫
        whiskerLeftIso u (α_ k w (ew.inv ≫ f) ≪≫
          whiskerLeftIso k ((α_ w ew.inv f).symm ≪≫ whiskerRightIso ew.unit.symm f ≪≫ λ_ f))
    exact (hk.comp_isEssNull.comp_left u).of_iso hiso.symm
  · obtain ⟨s, ⟨α⟩⟩ := hk.exists_factor (z ≫ ew.inv) (hz.of_iso (α_ z ew.inv f).symm)
    refine ⟨s ≫ eu.inv, ⟨?_⟩⟩
    have hz1 : z ≅ (s ≫ k) ≫ w :=
      (ρ_ z).symm ≪≫ whiskerLeftIso z ew.counit.symm ≪≫ (α_ z ew.inv w).symm ≪≫
        whiskerRightIso α w
    exact hz1 ≪≫ α_ s k w ≪≫ whiskerRightIso ((ρ_ s).symm ≪≫ whiskerLeftIso s eu.counit.symm ≪≫
      (α_ s eu.inv u).symm) (k ≫ w) ≪≫ α_ (s ≫ eu.inv) u (k ≫ w)

/-- Precomposing a normal 2-monomorphism with an internal equivalence yields a normal
2-monomorphism. -/
theorem IsNormalTwoMono.comp_equiv_left {K' K A : B} (u : K' ⟶ K) [IsEquivalence u] {k : K ⟶ A}
    (hk : IsNormalTwoMono k) : IsNormalTwoMono (u ≫ k) :=
  let ⟨C, f, hf⟩ := hk
  ⟨C, IsEquivalence.inv (𝟙 A) ≫ f,
    (hf.comp_equiv u (𝟙 A)).of_iso_ker (whiskerLeftIso u (ρ_ k))⟩

/-- Postcomposing a normal 2-monomorphism with an internal equivalence yields a normal
2-monomorphism. -/
theorem IsNormalTwoMono.comp_equiv_right {K A A' : B} {k : K ⟶ A} (hk : IsNormalTwoMono k)
    (w : A ⟶ A') [IsEquivalence w] : IsNormalTwoMono (k ≫ w) :=
  let ⟨C, f, hf⟩ := hk
  ⟨C, IsEquivalence.inv w ≫ f, (hf.comp_equiv (𝟙 K) w).of_iso_ker (λ_ (k ≫ w))⟩

/-- Precomposing a normal 2-epimorphism with an internal equivalence yields a normal
2-epimorphism. -/
theorem IsNormalTwoEpi.comp_equiv_left {A' A Q : B} (u : A' ⟶ A) [IsEquivalence u] {q : A ⟶ Q}
    (hq : IsNormalTwoEpi q) : IsNormalTwoEpi (u ≫ q) := by
  have _ : IsEquivalence u.op := (isEquivalence_op_iff u).2 inferInstance
  exact (isNormalTwoMono_op_iff (u ≫ q)).1 (((isNormalTwoMono_op_iff q).2 hq).comp_equiv_right u.op)

/-- Postcomposing a normal 2-epimorphism with an internal equivalence yields a normal
2-epimorphism. -/
theorem IsNormalTwoEpi.comp_equiv_right {A Q Q' : B} {q : A ⟶ Q} (hq : IsNormalTwoEpi q)
    (w : Q ⟶ Q') [IsEquivalence w] : IsNormalTwoEpi (q ≫ w) := by
  have _ : IsEquivalence w.op := (isEquivalence_op_iff w).2 inferInstance
  exact (isNormalTwoMono_op_iff (q ≫ w)).1 (((isNormalTwoMono_op_iff q).2 hq).comp_equiv_left w.op)

/-- Normality is invariant under pre- and postcomposition with internal equivalences. -/
theorem isNormal1Cell_iff_comp_equiv {A' A C C' : B} {f : A' ⟶ C'} {w : A ⟶ C}
    (u : A' ⟶ A) (v : C ⟶ C') [IsEquivalence u] [IsEquivalence v]
    (e : f ≅ u ≫ w ≫ v) : IsNormal1Cell f ↔ IsNormal1Cell w := by
  refine ⟨fun hf ↦ ?_, fun ⟨I, p, m, hp, hm, ⟨α⟩⟩ ↦ ?_⟩
  · obtain ⟨I, p, m, hp, hm, ⟨α⟩⟩ := hf
    let eu := IsEquivalence.asEquivalence u
    let ev := IsEquivalence.asEquivalence v
    have hw : w ≅ (eu.inv ≫ p) ≫ (m ≫ ev.inv) :=
      (λ_ w).symm ≪≫ whiskerRightIso eu.counit.symm w ≪≫ α_ eu.inv u w ≪≫
        whiskerLeftIso eu.inv ((ρ_ (u ≫ w)).symm ≪≫ whiskerLeftIso (u ≫ w) ev.unit ≪≫
          (α_ (u ≫ w) v ev.inv).symm ≪≫ whiskerRightIso (α_ u w v ≪≫ e.symm ≪≫ α) ev.inv) ≪≫
        (α_ eu.inv (p ≫ m) ev.inv).symm ≪≫ whiskerRightIso (α_ eu.inv p m).symm ev.inv ≪≫
        α_ (eu.inv ≫ p) m ev.inv
    exact ⟨I, eu.inv ≫ p, m ≫ ev.inv, hp.comp_equiv_left eu.inv, hm.comp_equiv_right ev.inv, ⟨hw⟩⟩
  · refine ⟨I, u ≫ p, m ≫ v, hp.comp_equiv_left u, hm.comp_equiv_right v, ⟨?_⟩⟩
    exact e ≪≫ whiskerLeftIso u (whiskerRightIso α v ≪≫ α_ p m v) ≪≫ (α_ u p (m ≫ v)).symm

/-- Antinormality is invariant under pre- and postcomposition with internal equivalences. -/
theorem isAntinormal1Cell_iff_comp_equiv {A' A C C' : B} {f : A' ⟶ C'} {w : A ⟶ C}
    (u : A' ⟶ A) (v : C ⟶ C') [IsEquivalence u] [IsEquivalence v]
    (e : f ≅ u ≫ w ≫ v) : IsAntinormal1Cell f ↔ IsAntinormal1Cell w := by
  refine ⟨fun hf ↦ ?_, fun ⟨I, m, p, hm, hp, ⟨α⟩⟩ ↦ ?_⟩
  · obtain ⟨I, m, p, hm, hp, ⟨α⟩⟩ := hf
    let eu := IsEquivalence.asEquivalence u
    let ev := IsEquivalence.asEquivalence v
    have hw : w ≅ (eu.inv ≫ m) ≫ (p ≫ ev.inv) :=
      (λ_ w).symm ≪≫ whiskerRightIso eu.counit.symm w ≪≫ α_ eu.inv u w ≪≫
        whiskerLeftIso eu.inv ((ρ_ (u ≫ w)).symm ≪≫ whiskerLeftIso (u ≫ w) ev.unit ≪≫
          (α_ (u ≫ w) v ev.inv).symm ≪≫ whiskerRightIso (α_ u w v ≪≫ e.symm ≪≫ α) ev.inv) ≪≫
        (α_ eu.inv (m ≫ p) ev.inv).symm ≪≫ whiskerRightIso (α_ eu.inv m p).symm ev.inv ≪≫
        α_ (eu.inv ≫ m) p ev.inv
    exact ⟨I, eu.inv ≫ m, p ≫ ev.inv, hm.comp_equiv_left eu.inv, hp.comp_equiv_right ev.inv, ⟨hw⟩⟩
  · refine ⟨I, u ≫ m, p ≫ v, hm.comp_equiv_left u, hp.comp_equiv_right v, ⟨?_⟩⟩
    exact e ≪≫ whiskerLeftIso u (whiskerRightIso α v ≪≫ α_ m p v) ≪≫ (α_ u m (p ≫ v)).symm

/-- Postcomposing `g` with a 2-monomorphism `m` does not change 2-kernels. -/
theorem isTwoKernel_iff_of_comp_isTwoMono {K A C D : B} (k : K ⟶ A) {f : A ⟶ D} {g : A ⟶ C}
    {m : C ⟶ D} (e : f ≅ g ≫ m) (hm : IsTwoMono m) : IsTwoKernel k f ↔ IsTwoKernel k g := by
  rw [isTwoKernel_congr k e, isTwoKernel_iff, isTwoKernel_iff]
  have hnull : ∀ {Z : B} (r : Z ⟶ A), IsEssNull (r ≫ g ≫ m) ↔ IsEssNull (r ≫ g) := fun r ↦
    ⟨fun h ↦ hm.reflectsNull (r ≫ g) (h.of_iso (α_ r g m).symm),
     fun h ↦ (h.comp_right m).of_iso (α_ r g m)⟩
  simp only [hnull]

/-- Precomposing `g'` with a 2-epimorphism `e'` does not change 2-cokernels. -/
theorem isTwoCokernel_iff_of_comp_isTwoEpi {A C D Q : B} (q : D ⟶ Q) {f : A ⟶ D} {e' : A ⟶ C}
    {g' : C ⟶ D} (α : f ≅ e' ≫ g') (he : IsTwoEpi e') :
    IsTwoCokernel f q ↔ IsTwoCokernel g' q := by
  rw [← isTwoKernel_op_iff, ← isTwoKernel_op_iff]
  exact isTwoKernel_iff_of_comp_isTwoMono q.op α.op2 ((isTwoMono_op_iff e').2 he)

/-- If `f ≅ e ≫ m` with `e` a 2-epimorphism and `m` a 2-monomorphism, `f` and `e` have the same
2-kernels. -/
theorem isTwoKernel_iff_of_epi_mono {K A I C : B} (k : K ⟶ A) {f : A ⟶ C} {e : A ⟶ I} {m : I ⟶ C}
    (α : f ≅ e ≫ m) (hm : IsTwoMono m) : IsTwoKernel k f ↔ IsTwoKernel k e :=
  isTwoKernel_iff_of_comp_isTwoMono k α hm

/-- If `f ≅ e ≫ m` with `e` a 2-epimorphism and `m` a 2-monomorphism, `f` and `m` have the same
2-cokernels. -/
theorem isTwoCokernel_iff_of_epi_mono {A I C Q : B} (q : C ⟶ Q) {f : A ⟶ C} {e : A ⟶ I}
    {m : I ⟶ C} (α : f ≅ e ≫ m) (he : IsTwoEpi e) : IsTwoCokernel f q ↔ IsTwoCokernel m q :=
  isTwoCokernel_iff_of_comp_isTwoEpi q α he

end WithBizero

section WithZExact

variable [Bicategory.Strict B] [IsTwoZExact B]

/-- Chosen-object form of kernel cancellation under postcomposition with a 2-monomorphism. -/
theorem twoKerObj_equiv_of_comp_isTwoMono {A C D : B} {f : A ⟶ D} {g : A ⟶ C} {m : C ⟶ D}
    (e : f ≅ g ≫ m) (hm : IsTwoMono m) :
    ∃ u : twoKerObj f ⟶ twoKerObj g, IsEquivalence u ∧ Nonempty (twoKer f ≅ u ≫ twoKer g) :=
  ((isTwoKernel_iff_of_comp_isTwoMono (twoKer f) e hm).1 (twoKer_isTwoKernel f)).exists_equivalence
    (twoKer_isTwoKernel g)

/-- Chosen-object form of cokernel cancellation under precomposition with a 2-epimorphism. -/
theorem twoCokerObj_equiv_of_comp_isTwoEpi {A C D : B} {f : A ⟶ D} {e' : A ⟶ C} {g' : C ⟶ D}
    (α : f ≅ e' ≫ g') (he : IsTwoEpi e') :
    ∃ u : twoCokerObj f ⟶ twoCokerObj g',
      IsEquivalence u ∧ Nonempty (twoCoker g' ≅ twoCoker f ≫ u) :=
  ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker f) α he).1
    (twoCoker_isTwoCokernel f)).exists_equivalence (twoCoker_isTwoCokernel g')

end WithZExact

end CompositionCancellation

/-! ### 4. Short 2-Exact Sequences and Characterizations -/

section ShortExact

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- Any normal 2-epimorphism is a 2-cokernel of its 2-kernel. -/
theorem IsNormalTwoEpi.isTwoCokernel_of_isTwoKernel {K C Q : B} {k : K ⟶ C} {q : C ⟶ Q}
    (hq : IsNormalTwoEpi q) (hk : IsTwoKernel k q) : IsTwoCokernel k q := by
  obtain ⟨A, f, hf⟩ := hq
  obtain ⟨w, ⟨γ⟩⟩ := hk.exists_factor f hf.comp_isEssNull
  refine (isTwoCokernel_iff k q).2 ⟨hk.comp_isEssNull, fun Z z hz ↦ ?_, hf.isTwoEpi⟩
  have hfz : IsEssNull (f ≫ z) :=
    (hz.comp_left w).of_iso ((α_ w k z).symm ≪≫ whiskerRightIso γ.symm z)
  exact hf.exists_factor z hfz

/-- Any normal 2-monomorphism is a 2-kernel of its 2-cokernel. -/
theorem IsNormalTwoMono.isTwoKernel_of_isTwoCokernel {K A Q : B} {k : K ⟶ A} {q : A ⟶ Q}
    (hk : IsNormalTwoMono k) (hq : IsTwoCokernel k q) : IsTwoKernel k q :=
  (isTwoCokernel_op_iff q k).1 (((isNormalTwoEpi_op_iff k).2 hk).isTwoCokernel_of_isTwoKernel
    ((isTwoKernel_op_iff q k).2 hq))

/-- A composable pair `(k, q)` forms a short 2-exact sequence if `k` is a 2-kernel of `q` and `q`
is a 2-cokernel of `k`. -/
def IsShortTwoExact {K A Q : B} (k : K ⟶ A) (q : A ⟶ Q) : Prop :=
  IsTwoKernel k q ∧ IsTwoCokernel k q

theorem isShortTwoExact_iff {K A Q : B} (k : K ⟶ A) (q : A ⟶ Q) :
    IsShortTwoExact k q ↔ IsTwoKernel k q ∧ IsTwoCokernel k q := Iff.rfl

@[simp, grind =]
theorem isShortTwoExact_op_iff {K A Q : B} (k : K ⟶ A) (q : A ⟶ Q) :
    IsShortTwoExact q.op k.op ↔ IsShortTwoExact k q := by
  rw [isShortTwoExact_iff, isShortTwoExact_iff, isTwoKernel_op_iff, isTwoCokernel_op_iff, and_comm]

/-- A normal 2-monomorphism and its 2-cokernel form a short 2-exact sequence. -/
theorem IsNormalTwoMono.isShortTwoExact_of_isTwoCokernel {K A Q : B} {m : K ⟶ A} {q : A ⟶ Q}
    (hm : IsNormalTwoMono m) (hq : IsTwoCokernel m q) : IsShortTwoExact m q :=
  ⟨hm.isTwoKernel_of_isTwoCokernel hq, hq⟩

/-- A normal 2-epimorphism and its 2-kernel form a short 2-exact sequence. -/
theorem IsNormalTwoEpi.isShortTwoExact_of_isTwoKernel {K A Q : B} {k : K ⟶ A} {e : A ⟶ Q}
    (he : IsNormalTwoEpi e) (hk : IsTwoKernel k e) : IsShortTwoExact k e :=
  ⟨hk, he.isTwoCokernel_of_isTwoKernel hk⟩

/-- In a short 2-exact sequence `K ⟶ A ⟶ Q`, `K` is trivial iff `q` is an internal equivalence. -/
theorem IsShortTwoExact.isTrivialObj_left_iff_isEquivalence {K A Q : B} {k : K ⟶ A} {q : A ⟶ Q}
    (h : IsShortTwoExact k q) : IsTrivialObj K ↔ IsEquivalence q := by
  constructor
  · intro hK
    rw [isEquivalence_iff_forall_precomp]
    intro Z
    obtain ⟨_, _⟩ := (isTwoEpi_iff_forall_full_faithful q).1 h.2.isTwoEpi Z
    have _ : (precomp Z q).EssSurj := ⟨fun z ↦
      let ⟨u, ⟨α⟩⟩ := h.2.exists_factor z ((hK.isEssNull_from k).comp_right z)
      ⟨u, ⟨α.symm⟩⟩⟩
    exact {}
  · intro _
    let eq := IsEquivalence.asEquivalence q
    have hk0 : IsEssNull k :=
      (h.1.comp_isEssNull.comp_right eq.inv).of_iso
        (α_ k q eq.inv ≪≫ whiskerLeftIso k eq.unit.symm ≪≫ ρ_ k)
    exact h.1.reflectsNull (𝟙 K) (hk0.of_iso (λ_ k).symm)

/-- In a short 2-exact sequence `K ⟶ A ⟶ Q`, `Q` is trivial iff `k` is an internal equivalence. -/
theorem IsShortTwoExact.isTrivialObj_right_iff_isEquivalence {K A Q : B} {k : K ⟶ A} {q : A ⟶ Q}
    (h : IsShortTwoExact k q) : IsTrivialObj Q ↔ IsEquivalence k := by
  rw [← isTrivialObj_op_iff Q, ← isEquivalence_op_iff k]
  exact ((isShortTwoExact_op_iff k q).2 h).isTrivialObj_left_iff_isEquivalence

/-- If `f ≅ e ≫ m` is a normal factorisation and a 2-kernel of `f` has trivial domain, then `e` is
an internal equivalence and `f` is a normal 2-monomorphism. -/
theorem isEquivalence_and_isNormalTwoMono_of_isTrivialObj_kernel {K A I C : B} {k : K ⟶ A}
    {f : A ⟶ C} {e : A ⟶ I} {m : I ⟶ C} (he : IsNormalTwoEpi e) (hm : IsNormalTwoMono m)
    (α : f ≅ e ≫ m) (hk : IsTwoKernel k f) (hK : IsTrivialObj K) :
    IsEquivalence e ∧ IsNormalTwoMono f := by
  have hke : IsTwoKernel k e := (isTwoKernel_iff_of_comp_isTwoMono k α hm.isTwoMono).1 hk
  have heq : IsEquivalence e :=
    (he.isShortTwoExact_of_isTwoKernel hke).isTrivialObj_left_iff_isEquivalence.1 hK
  exact ⟨heq, (hm.comp_equiv_left e).of_iso α.symm⟩

/-- A normal 1-morphism with a trivial 2-kernel is a normal 2-monomorphism. -/
theorem IsNormal1Cell.isNormalTwoMono_of_isTrivialObj_kernel {K A C : B} {k : K ⟶ A} {f : A ⟶ C}
    (hf : IsNormal1Cell f) (hk : IsTwoKernel k f) (hK : IsTrivialObj K) : IsNormalTwoMono f :=
  let ⟨_, _, _, he, hm, ⟨α⟩⟩ := hf
  (isEquivalence_and_isNormalTwoMono_of_isTrivialObj_kernel he hm α hk hK).2

/-- If `f ≅ e ≫ m` is a normal factorisation and a 2-cokernel of `f` has trivial codomain, then
`m` is an internal equivalence and `f` is a normal 2-epimorphism. -/
theorem isEquivalence_and_isNormalTwoEpi_of_isTrivialObj_cokernel {A I C Q : B}
    {f : A ⟶ C} {e : A ⟶ I} {m : I ⟶ C} {q : C ⟶ Q}
    (he : IsNormalTwoEpi e) (hm : IsNormalTwoMono m)
    (α : f ≅ e ≫ m) (hq : IsTwoCokernel f q) (hQ : IsTrivialObj Q) :
    IsEquivalence m ∧ IsNormalTwoEpi f := by
  obtain ⟨hmeq, hfop⟩ := isEquivalence_and_isNormalTwoMono_of_isTrivialObj_kernel
    ((isNormalTwoEpi_op_iff m).2 hm) ((isNormalTwoMono_op_iff e).2 he)
    α.op2 ((isTwoKernel_op_iff q f).2 hq) ((isTrivialObj_op_iff Q).2 hQ)
  exact ⟨(isEquivalence_op_iff m).1 hmeq, (isNormalTwoMono_op_iff f).1 hfop⟩

/-- A normal 1-morphism with a trivial 2-cokernel is a normal 2-epimorphism. -/
theorem IsNormal1Cell.isNormalTwoEpi_of_isTrivialObj_cokernel {A C Q : B} {f : A ⟶ C} {q : C ⟶ Q}
    (hf : IsNormal1Cell f) (hq : IsTwoCokernel f q) (hQ : IsTrivialObj Q) : IsNormalTwoEpi f :=
  let ⟨_, _, _, he, hm, ⟨α⟩⟩ := hf
  (isEquivalence_and_isNormalTwoEpi_of_isTrivialObj_cokernel he hm α hq hQ).2

/-- A normal 2-epimorphism that is also a 2-monomorphism is an internal equivalence. -/
theorem IsNormalTwoEpi.isEquivalence_of_isTwoMono {A Q : B} {q : A ⟶ Q}
    (hq : IsNormalTwoEpi q) (hm : IsTwoMono q) : IsEquivalence q := by
  obtain ⟨G, g, hg⟩ := hq
  have hg0 : IsEssNull g := hm.reflectsNull g hg.comp_isEssNull
  obtain ⟨u, ⟨α⟩⟩ := hg.exists_factor (𝟙 A) (hg0.of_iso (ρ_ g).symm)
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  have hqu : q ≫ (u ≫ q) ≅ q ≫ 𝟙 Q :=
    (α_ q u q).symm ≪≫ whiskerRightIso α.symm q ≪≫ λ_ q ≪≫ (ρ_ q).symm
  exact ⟨⟨u, ⟨hg.isTwoEpi.isoOfCompIso hqu⟩⟩, ⟨u, ⟨α.symm⟩⟩⟩

/-- A normal 2-monomorphism that is also a 2-epimorphism is an internal equivalence. -/
theorem IsNormalTwoMono.isEquivalence_of_isTwoEpi {K A : B} {m : K ⟶ A}
    (hm : IsNormalTwoMono m) (he : IsTwoEpi m) : IsEquivalence m :=
  (isEquivalence_op_iff m).1 (((isNormalTwoEpi_op_iff m).2 hm).isEquivalence_of_isTwoMono
    ((isTwoMono_op_iff m).2 he))

/-- The identity `𝟙 A` is a 2-kernel of `toBizero A : A ⟶ bizeroObj B`. -/
theorem isTwoKernel_id_toBizero (A : B) : IsTwoKernel (𝟙 A) (toBizero A) :=
  (isTwoKernel_iff _ _).2 ⟨(isBizero_bizeroObj B).isTrivialObj.isEssNull_to _,
    fun _ z _ ↦ ⟨z, ⟨(ρ_ z).symm⟩⟩, isTwoMono_id A⟩

/-- Every identity 1-morphism is a normal 2-monomorphism. -/
theorem isNormalTwoMono_id (A : B) : IsNormalTwoMono (𝟙 A) :=
  ⟨bizeroObj B, toBizero A, isTwoKernel_id_toBizero A⟩

/-- Every identity 1-morphism is a normal 2-epimorphism. -/
theorem isNormalTwoEpi_id (A : B) : IsNormalTwoEpi (𝟙 A) :=
  (isNormalTwoMono_op_iff (𝟙 A)).1 (isNormalTwoMono_id (op A))

/-- Every internal equivalence is a normal 2-monomorphism. -/
theorem IsEquivalence.isNormalTwoMono {A C : B} (f : A ⟶ C) [IsEquivalence f] :
    IsNormalTwoMono f := ((isNormalTwoMono_id A).comp_equiv_right f).of_iso (λ_ f)

/-- Every internal equivalence is a normal 2-epimorphism. -/
theorem IsEquivalence.isNormalTwoEpi {A C : B} (f : A ⟶ C) [IsEquivalence f] :
    IsNormalTwoEpi f := ((isNormalTwoEpi_id C).comp_equiv_left f).of_iso (ρ_ f)

/-- Four-way characterization of internal equivalences in terms of normal 2-monomorphisms and
normal 2-epimorphisms. -/
theorem isEquivalence_tfae_normal {A C : B} (f : A ⟶ C) :
    List.TFAE
      [ IsEquivalence f,
        IsNormalTwoMono f ∧ IsNormalTwoEpi f,
        IsNormalTwoMono f ∧ IsTwoEpi f,
        IsTwoMono f ∧ IsNormalTwoEpi f ] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨IsEquivalence.isNormalTwoMono f, IsEquivalence.isNormalTwoEpi f⟩
  tfae_have 2 → 3 := fun ⟨hm, he⟩ ↦ ⟨hm, he.isTwoEpi⟩
  tfae_have 2 → 4 := fun ⟨hm, he⟩ ↦ ⟨hm.isTwoMono, he⟩
  tfae_have 3 → 1 := fun ⟨hm, he⟩ ↦ hm.isEquivalence_of_isTwoEpi he
  tfae_have 4 → 1 := fun ⟨hm, he⟩ ↦ he.isEquivalence_of_isTwoMono hm
  tfae_finish

/-- Every normal 2-monomorphism is normal. -/
theorem IsNormalTwoMono.isNormal1Cell {K A : B} {m : K ⟶ A} (hm : IsNormalTwoMono m) :
    IsNormal1Cell m := ⟨K, 𝟙 K, m, isNormalTwoEpi_id K, hm, ⟨(λ_ m).symm⟩⟩

/-- Every normal 2-epimorphism is normal. -/
theorem IsNormalTwoEpi.isNormal1Cell {C Q : B} {e : C ⟶ Q} (he : IsNormalTwoEpi e) :
    IsNormal1Cell e := ⟨Q, e, 𝟙 Q, he, isNormalTwoMono_id Q, ⟨(ρ_ e).symm⟩⟩

/-- A normal 1-morphism with a 2-kernel `k` and 2-cokernel `q` is an internal equivalence iff both
the 2-kernel domain and 2-cokernel codomain are trivial. -/
theorem IsNormal1Cell.isEquivalence_iff_trivial_kernel_cokernel {K A C Q : B} {f : A ⟶ C}
    {k : K ⟶ A} {q : C ⟶ Q} (hf : IsNormal1Cell f) (hk : IsTwoKernel k f)
    (hq : IsTwoCokernel f q) : IsEquivalence f ↔ IsTrivialObj K ∧ IsTrivialObj Q := by
  refine ⟨fun _ ↦ ⟨(IsEquivalence.isTwoMono f).isTrivialObj_of_isTwoKernel hk,
      (IsEquivalence.isTwoEpi f).isTrivialObj_of_isTwoCokernel hq⟩, fun ⟨hK, hQ⟩ ↦ ?_⟩
  exact (hf.isNormalTwoMono_of_isTrivialObj_kernel hk hK).isEquivalence_of_isTwoEpi
    (hf.isNormalTwoEpi_of_isTrivialObj_cokernel hq hQ).isTwoEpi

end ShortExact

section ZExactCriteria

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- A normal 2-monomorphism and its chosen 2-cokernel form a short 2-exact sequence. -/
theorem IsNormalTwoMono.isShortTwoExact_twoCoker {K A : B} {m : K ⟶ A} (hm : IsNormalTwoMono m) :
    IsShortTwoExact m (twoCoker m) :=
  hm.isShortTwoExact_of_isTwoCokernel (twoCoker_isTwoCokernel m)

/-- A normal 2-epimorphism and its chosen 2-kernel form a short 2-exact sequence. -/
theorem IsNormalTwoEpi.isShortTwoExact_twoKer {A Q : B} {e : A ⟶ Q} (he : IsNormalTwoEpi e) :
    IsShortTwoExact (twoKer e) e :=
  he.isShortTwoExact_of_isTwoKernel (twoKer_isTwoKernel e)

/-- In a 2-z-exact 2-category, `f` is a normal 2-monomorphism iff it is a 2-monomorphism and
normal. -/
theorem isNormalTwoMono_iff_isTwoMono_and_isNormal1Cell {A C : B} (f : A ⟶ C) :
    IsNormalTwoMono f ↔ IsTwoMono f ∧ IsNormal1Cell f :=
  ⟨fun h ↦ ⟨h.isTwoMono, h.isNormal1Cell⟩,
   fun ⟨hm, hn⟩ ↦ hn.isNormalTwoMono_of_isTrivialObj_kernel (twoKer_isTwoKernel f)
      (hm.isTrivialObj_of_isTwoKernel (twoKer_isTwoKernel f))⟩

/-- In a 2-z-exact 2-category, `f` is a normal 2-epimorphism iff it is a 2-epimorphism and
normal. -/
theorem isNormalTwoEpi_iff_isTwoEpi_and_isNormal1Cell {A C : B} (f : A ⟶ C) :
    IsNormalTwoEpi f ↔ IsTwoEpi f ∧ IsNormal1Cell f := by
  rw [← isNormalTwoMono_op_iff, isNormalTwoMono_iff_isTwoMono_and_isNormal1Cell,
    isTwoMono_op_iff, isNormal1Cell_op_iff]

/-- Chosen-object form: a normal morphism in a 2-z-exact 2-category is an equivalence iff
`twoKerObj f` and `twoCokerObj f` are trivial. -/
theorem IsNormal1Cell.isEquivalence_iff_trivial_twoKer_twoCoker {A C : B} {f : A ⟶ C}
    (hf : IsNormal1Cell f) :
    IsEquivalence f ↔ IsTrivialObj (twoKerObj f) ∧ IsTrivialObj (twoCokerObj f) :=
  hf.isEquivalence_iff_trivial_kernel_cokernel (twoKer_isTwoKernel f) (twoCoker_isTwoCokernel f)

end ZExactCriteria

/-! ### 5. Uniqueness of Normal Image Factorisation and Cancellation of Normality -/

section ImageFactorisation

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- Uniqueness up to equivalence of the normal image factorisation, and automatic normality of any
`(2-epi, 2-mono)` factorisation of a normal morphism. -/
theorem normal_image_factorisation_unique {A I I' C : B} {f : A ⟶ C}
    {e : A ⟶ I} {m : I ⟶ C} (he : IsNormalTwoEpi e) (hm : IsNormalTwoMono m) (α : f ≅ e ≫ m)
    {e' : A ⟶ I'} {m' : I' ⟶ C} (he' : IsTwoEpi e') (hm' : IsTwoMono m') (β : f ≅ e' ≫ m') :
    (∃ t : I ⟶ I', IsEquivalence t ∧ Nonempty (e' ≅ e ≫ t) ∧ Nonempty (t ≫ m' ≅ m)) ∧
      IsNormalTwoEpi e' ∧ IsNormalTwoMono m' := by
  let k := twoKer f
  have hke : IsTwoKernel k e :=
    (isTwoKernel_iff_of_comp_isTwoMono k α hm.isTwoMono).1 (twoKer_isTwoKernel f)
  have hec : IsTwoCokernel k e := he.isTwoCokernel_of_isTwoKernel hke
  have hke' : IsEssNull (k ≫ e') := hm'.reflectsNull (k ≫ e')
    (((twoKer_comp_isEssNull f).of_iso (whiskerLeftIso k β)).of_iso (α_ k e' m').symm)
  obtain ⟨t, ⟨γ⟩⟩ := hec.exists_factor e' hke'
  have hetm : e ≫ (t ≫ m') ≅ e ≫ m :=
    (α_ e t m').symm ≪≫ whiskerRightIso γ.symm m' ≪≫ β.symm ≪≫ α
  have σ : t ≫ m' ≅ m := he.isTwoEpi.isoOfCompIso hetm
  have htm : IsNormalTwoMono t := isNormalTwoMono_of_comp_isTwoMono σ.symm hm' hm
  have hte : IsTwoEpi t := isTwoEpi_of_comp_cofaithful γ he' he.isTwoEpi.isCofaithful1Cell
  have ht : IsEquivalence t := htm.isEquivalence_of_isTwoEpi hte
  let et := IsEquivalence.asEquivalence t
  have hm'iso : m' ≅ et.inv ≫ m :=
    (λ_ m').symm ≪≫ whiskerRightIso et.counit.symm m' ≪≫ α_ et.inv t m' ≪≫ whiskerLeftIso et.inv σ
  exact ⟨⟨t, ht, ⟨γ⟩, ⟨σ⟩⟩, (he.comp_equiv_right t).of_iso γ.symm,
    (hm.comp_equiv_left et.inv).of_iso hm'iso.symm⟩

/-- Any `(2-epi, 2-mono)` factorisation of a normal 1-morphism consists of a normal 2-epimorphism
and a normal 2-monomorphism. -/
theorem isNormalTwoEpi_and_isNormalTwoMono_of_factor_isNormal1Cell {A I' C : B} {f : A ⟶ C}
    (hf : IsNormal1Cell f) {e' : A ⟶ I'} {m' : I' ⟶ C}
    (he' : IsTwoEpi e') (hm' : IsTwoMono m') (β : f ≅ e' ≫ m') :
    IsNormalTwoEpi e' ∧ IsNormalTwoMono m' :=
  let ⟨_, _, _, he, hm, ⟨α⟩⟩ := hf
  (normal_image_factorisation_unique he hm α he' hm' β).2

/-- Cancellation of normality on the right by a 2-monomorphism: if `u ≫ m` is normal and `m` is a
2-monomorphism, then `u` is normal. -/
theorem isNormal1Cell_of_comp_isTwoMono {A C D : B} {u : A ⟶ C} {m : C ⟶ D}
    (hm : IsTwoMono m) (h : IsNormal1Cell (u ≫ m)) : IsNormal1Cell u := by
  obtain ⟨I, p, n, hp, hn, ⟨α⟩⟩ := h
  let k := twoKer (u ≫ m)
  have hku : IsTwoKernel k u :=
    (isTwoKernel_iff_of_comp_isTwoMono k (Iso.refl (u ≫ m)) hm).1 (twoKer_isTwoKernel (u ≫ m))
  have hkp : IsTwoKernel k p :=
    (isTwoKernel_iff_of_comp_isTwoMono k α hn.isTwoMono).1 (twoKer_isTwoKernel (u ≫ m))
  have hpc : IsTwoCokernel k p := hp.isTwoCokernel_of_isTwoKernel hkp
  obtain ⟨u', ⟨γ⟩⟩ := hpc.exists_factor u hku.comp_isEssNull
  have hpu'm : p ≫ (u' ≫ m) ≅ p ≫ n :=
    (α_ p u' m).symm ≪≫ whiskerRightIso γ.symm m ≪≫ α
  have σ : u' ≫ m ≅ n := hp.isTwoEpi.isoOfCompIso hpu'm
  exact ⟨I, p, u', hp, isNormalTwoMono_of_comp_isTwoMono σ.symm hm hn, ⟨γ⟩⟩

/-- Dual cancellation of normality on the left by a 2-epimorphism: if `e ≫ u` is normal and `e` is
a 2-epimorphism, then `u` is normal. -/
theorem isNormal1Cell_of_isTwoEpi_comp {A C D : B} {e : A ⟶ C} {u : C ⟶ D}
    (he : IsTwoEpi e) (h : IsNormal1Cell (e ≫ u)) : IsNormal1Cell u :=
  (isNormal1Cell_op_iff u).1 (isNormal1Cell_of_comp_isTwoMono ((isTwoMono_op_iff e).2 he)
    ((isNormal1Cell_op_iff (e ≫ u)).2 h))

end ImageFactorisation

/-! ### 6. Morphisms of Short 2-Exact Sequences, Coherence, and Normal Short Five Lemma -/

section ShortFive

variable {B : Type u} [Bicategory.{w, v} B]

/-- A morphism of short 2-exact sequences `(k', q') ⟶ (k, q)` consists of vertical 1-morphisms
`f : K' ⟶ K`, `g : A' ⟶ A`, `h : Q' ⟶ Q` and 2-isomorphisms `φK : k' ≫ g ≅ f ≫ k` and
`φQ : q' ≫ h ≅ g ≫ q` filling the two squares. -/
structure ShortTwoExactMorphism {K' A' Q' K A Q : B}
    (k' : K' ⟶ A') (q' : A' ⟶ Q') (k : K ⟶ A) (q : A ⟶ Q) where
  /-- Left vertical 1-morphism `K' ⟶ K`. -/
  f : K' ⟶ K
  /-- Middle vertical 1-morphism `A' ⟶ A`. -/
  g : A' ⟶ A
  /-- Right vertical 1-morphism `Q' ⟶ Q`. -/
  h : Q' ⟶ Q
  /-- 2-isomorphism filling the left square `k' ≫ g ≅ f ≫ k`. -/
  φK : k' ≫ g ≅ f ≫ k
  /-- 2-isomorphism filling the right square `q' ≫ h ≅ g ≫ q`. -/
  φQ : q' ≫ h ≅ g ≫ q

/-- The 1-cell opposite of a `ShortTwoExactMorphism` between `(k', q')` and `(k, q)` is a
`ShortTwoExactMorphism` between `(q.op, k.op)` and `(q'.op, k'.op)`. -/
def ShortTwoExactMorphism.op {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q) : ShortTwoExactMorphism q.op k.op q'.op k'.op where
  f := m.h.op
  g := m.g.op
  h := m.f.op
  φK := m.φQ.symm.op2
  φQ := m.φK.symm.op2

section CoherenceAndNSFL

variable [HasStrongBizero B]

/-- Automatic coherence for morphisms of short 2-exact sequences: the two pasted invertible 2-cells
`k' ≫ g ≫ q ⟶ nullHom K' Q` induced by `(φK, κ)` and `(φQ⁻¹, κ')` automatically coincide. -/
theorem ShortTwoExactMorphism.coherence_free {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q)
    (κ' : k' ≫ q' ≅ nullHom K' Q') (κ : k ≫ q ≅ nullHom K Q) :
    (α_ k' m.g q).inv ≫ (m.φK.hom ▷ q) ≫ (α_ m.f k q).hom ≫ (m.f ◁ κ.hom) ≫
        ((isEssNull_nullHom K Q).comp_left m.f).isoNull.hom =
      (k' ◁ m.φQ.inv) ≫ (α_ k' q' m.h).inv ≫ (κ'.hom ▷ m.h) ≫
        ((isEssNull_nullHom K' Q').comp_right m.h).isoNull.hom := by
  have hdom : IsEssNull (k' ≫ m.g ≫ q) :=
    ((isEssNull_nullHom K Q).of_iso κ.symm).comp_left m.f |>.of_iso
      ((α_ m.f k q).symm ≪≫ whiskerRightIso m.φK.symm q ≪≫ α_ k' m.g q)
  exact hom_eq_of_isEssNull hdom (isEssNull_nullHom K' Q) _ _

/-- Minimal-hypothesis core of part (1) of the Normal Short Five Lemma: if `k'` is a 2-kernel of
`q'`, `k`, `f`, `h` are 2-monomorphisms, `φK : k' ≫ g ≅ f ≫ k`, and `φQ : q' ≫ h ≅ g ≫ q`, then
any 2-kernel `n : N ⟶ A'` of `g` has trivial domain `N`. -/
theorem isTrivialObj_kernel_of_shortFive_mono {K' A' Q' K A Q N : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q} {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    {n : N ⟶ A'} (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hk' : IsTwoKernel k' q') (hk : IsTwoMono k) (hf : IsTwoMono f) (hh : IsTwoMono h)
    (hn : IsTwoKernel n g) : IsTrivialObj N := by
  have hnq'h : IsEssNull ((n ≫ q') ≫ h) :=
    (hn.comp_isEssNull.comp_right q).of_iso
      (α_ n g q ≪≫ whiskerLeftIso n φQ.symm ≪≫ (α_ n q' h).symm)
  obtain ⟨r, ⟨α⟩⟩ := hk'.exists_factor n (hh.reflectsNull (n ≫ q') hnq'h)
  have hrfk : IsEssNull ((r ≫ f) ≫ k) :=
    hn.comp_isEssNull.of_iso
      (whiskerRightIso α g ≪≫ α_ r k' g ≪≫ whiskerLeftIso r φK ≪≫ (α_ r f k).symm)
  have hr0 : IsEssNull r := hf.reflectsNull r (hk.reflectsNull (r ≫ f) hrfk)
  have hn0 : IsEssNull n := (hr0.comp_right k').of_iso α.symm
  exact hn.reflectsNull (𝟙 N) (hn0.of_iso (λ_ n).symm)

/-- Minimal-hypothesis core of part (2) of the Normal Short Five Lemma: dual to
`isTrivialObj_kernel_of_shortFive_mono`. -/
theorem isTrivialObj_cokernel_of_shortFive_epi {K' A' Q' K A Q P : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q} {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    {p : A ⟶ P} (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hq : IsTwoCokernel k q) (hq' : IsTwoEpi q') (hf : IsTwoEpi f) (hh : IsTwoEpi h)
    (hp : IsTwoCokernel g p) : IsTrivialObj P :=
  (isTrivialObj_op_iff P).1 (isTrivialObj_kernel_of_shortFive_mono φQ.symm.op2 φK.symm.op2
    ((isTwoKernel_op_iff q k).2 hq) ((isTwoMono_op_iff q').2 hq')
    ((isTwoMono_op_iff h).2 hh) ((isTwoMono_op_iff f).2 hf) ((isTwoKernel_op_iff p g).2 hp))

/-- Minimal-hypothesis form of part (1) of the Normal Short Five Lemma without 2-z-exactness. -/
theorem isNormalTwoMono_of_shortFive_mono {K' A' Q' K A Q N : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q} {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    {n : N ⟶ A'} (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hk' : IsTwoKernel k' q') (hk : IsTwoMono k) (hf : IsTwoMono f) (hh : IsTwoMono h)
    (hn : IsTwoKernel n g) (hg : IsNormal1Cell g) : IsNormalTwoMono g :=
  hg.isNormalTwoMono_of_isTrivialObj_kernel hn
    (isTrivialObj_kernel_of_shortFive_mono φK φQ hk' hk hf hh hn)

/-- Minimal-hypothesis form of part (2) of the Normal Short Five Lemma without 2-z-exactness. -/
theorem isNormalTwoEpi_of_shortFive_epi {K' A' Q' K A Q P : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q} {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    {p : A ⟶ P} (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hq : IsTwoCokernel k q) (hq' : IsTwoEpi q') (hf : IsTwoEpi f) (hh : IsTwoEpi h)
    (hp : IsTwoCokernel g p) (hg : IsNormal1Cell g) : IsNormalTwoEpi g :=
  hg.isNormalTwoEpi_of_isTrivialObj_cokernel hp
    (isTrivialObj_cokernel_of_shortFive_epi φK φQ hq hq' hf hh hp)

end CoherenceAndNSFL

section NSFLZExact

variable [Bicategory.Strict B] [IsTwoZExact B]

/-- The Normal Short Five Lemma (1): in a morphism of short 2-exact sequences with `m.g` normal,
if `m.f` and `m.h` are 2-monomorphisms then `m.g` is a normal 2-monomorphism. -/
theorem normal_short_five_mono {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q)
    (m : ShortTwoExactMorphism k' q' k q) (hg : IsNormal1Cell m.g)
    (hf : IsTwoMono m.f) (hh : IsTwoMono m.h) : IsNormalTwoMono m.g :=
  isNormalTwoMono_of_shortFive_mono m.φK m.φQ h'.1 h.1.isTwoMono hf hh (twoKer_isTwoKernel m.g) hg

/-- The Normal Short Five Lemma (2): in a morphism of short 2-exact sequences with `m.g` normal,
if `m.f` and `m.h` are 2-epimorphisms then `m.g` is a normal 2-epimorphism. -/
theorem normal_short_five_epi {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q)
    (m : ShortTwoExactMorphism k' q' k q) (hg : IsNormal1Cell m.g)
    (hf : IsTwoEpi m.f) (hh : IsTwoEpi m.h) : IsNormalTwoEpi m.g :=
  isNormalTwoEpi_of_shortFive_epi m.φK m.φQ h.2 h'.2.isTwoEpi hf hh (twoCoker_isTwoCokernel m.g) hg

/-- The Normal Short Five Lemma (3): in a morphism of short 2-exact sequences with `m.g` normal,
if `m.f` and `m.h` are internal equivalences then `m.g` is an internal equivalence. -/
theorem normal_short_five_equiv {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q)
    (m : ShortTwoExactMorphism k' q' k q) (hg : IsNormal1Cell m.g)
    [IsEquivalence m.f] [IsEquivalence m.h] : IsEquivalence m.g :=
  (normal_short_five_mono h' h m hg (IsEquivalence.isTwoMono m.f)
      (IsEquivalence.isTwoMono m.h)).isEquivalence_of_isTwoEpi
    (normal_short_five_epi h' h m hg (IsEquivalence.isTwoEpi m.f)
      (IsEquivalence.isTwoEpi m.h)).isTwoEpi

end NSFLZExact

end ShortFive

end Papers.arxiv_2609_06428

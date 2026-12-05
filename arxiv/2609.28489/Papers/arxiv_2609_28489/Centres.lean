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

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Presented Centres, Pullbacks, and Cartier Centres

Formalization of presented centres (`PreClos`), equivalence of presentations and centres (`Clos`),
pullback of centres along scheme morphisms (`pullbackClos`), the Cartier condition (`IsPreCars`,
`IsCars`), ideal-sheaf identification on charts (`preClos_ideal_eq_of_rel`), stability of Cartier
centres under flat base change (`IsCars.pullback`), and affine presented centres (`locToPreClos`,
`locToClos`), proved under standard Lean axioms.

## Main declarations

* `PreClos`, `RelStructure`, `rel`, `relSetoid`, `Clos`.
* `pullbackAffineOpenCover`, `pullbackCoverRingHom`, `specQuotientPullbackIso`.
* `pullbackPreClos`, `pullbackClos`, `pullbackClos_id`, `pullbackClos_comp`,
  `pullbackClos_congr`.
* `IsPrePri`, `IsPreCars`, `IsPri`, `Pri`, `IsCars`, `isPreCars_of_generators`.
* `preClos_ideal_eq_of_rel`, `IsCars.pullback`, `pullback_isCars`.
* `locToPreClos`, `locToClos`, `locToClos_baseChange`,
  `isCars_pullback_locToClos_of_nzd`, `exists_cover_nzd_of_isCars_pullback_locToClos`.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u w

/-! ### Presented centres and equivalence (`PreClos` and `Clos`) -/

/-- A presented centre on a scheme `X`, consisting of an indexed family of `X`-schemes `Z_i`, an
affine open cover `(Spec A_γ → X)`, and ideals `I_{iγ} ⊆ A_γ` identifying `Spec (A_γ ⧸ I_{iγ})`
with `Z_i ×_X Spec A_γ` over `Spec A_γ`. -/
structure PreClos (X : Scheme.{u}) : Type (max (u + 1) (w + 1)) where
  /-- The indexing type of the family of closed subschemes. -/
  indnumb : Type w
  /-- The component schemes of the family. -/
  subscheme : indnumb → Scheme.{u}
  /-- Each component scheme is equipped with a structure morphism to `X`. -/
  [over : ∀ i : indnumb, (subscheme i).Over X]
  /-- An affine open cover of `X` presenting the subschemes. -/
  cov : Scheme.AffineOpenCover.{u} X
  /-- For each component `i` and chart `γ`, the ideal cutting out `Z_i ×_X Spec A_γ`. -/
  ideal : ∀ (_ : indnumb) (γ : cov.I₀), Ideal (cov.X γ)
  /-- Isomorphism identifying `Spec (A_γ ⧸ I_{iγ})` with `Z_i ×_X Spec A_γ`. -/
  condiso : ∀ (i : indnumb) (γ : cov.I₀),
    Spec (CommRingCat.of (cov.X γ ⧸ ideal i γ)) ≅ pullback (subscheme i ↘ X) (cov.f γ)
  /-- Compatibility of `condiso` with the structure morphisms to `Spec A_γ`. -/
  condover : ∀ (i : indnumb) (γ : cov.I₀), (condiso i γ).hom.IsOver (Spec (cov.X γ))

/-- Expose the `X`-scheme structure on each component `Z.subscheme i` of a presented centre. -/
instance instOverPreClosSubscheme {X : Scheme.{u}} (Z : PreClos.{u, w} X) (i : Z.indnumb) :
    (Z.subscheme i).Over X :=
  Z.over i

namespace PreClos

/-- On each chart `γ`, `(Z.condiso i γ).hom` followed by `pullback.snd` is the closed immersion
associated to `Z.cov.X γ ⧸ Z.ideal i γ`. -/
@[simp, reassoc]
theorem condiso_hom_comp_snd {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) :
    (Z.condiso i γ).hom ≫ pullback.snd (Z.subscheme i ↘ X) (Z.cov.f γ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Z.ideal i γ))) := by
  have := Z.condover i γ
  exact comp_over (Z.condiso i γ).hom (Spec (Z.cov.X γ))

end PreClos

/-- An equivalence datum between two presented centres `Z` and `Z'` on `X`: a bijection of index
types together with `X`-scheme isomorphisms between corresponding subschemes. -/
structure RelStructure {X : Scheme.{u}} (Z Z' : PreClos.{u, w} X) : Type (max u w) where
  /-- Bijection between the index types of `Z` and `Z'`. -/
  indnumbEquiv : Z.indnumb ≃ Z'.indnumb
  /-- Isomorphisms between corresponding component schemes. -/
  subschemeIso : ∀ i : Z.indnumb, Z.subscheme i ≅ Z'.subscheme (indnumbEquiv i)
  /-- Compatibility of the component isomorphisms with the structure morphisms to `X`. -/
  subschemeIsoOver : ∀ i : Z.indnumb, (subschemeIso i).hom.IsOver X

namespace RelStructure

/-- Register `e.subschemeIso i` as an `X`-morphism for `Over` rewriting. -/
@[simp, reassoc]
theorem subschemeIso_hom_over {X : Scheme.{u}} {Z Z' : PreClos.{u, w} X}
    (e : RelStructure Z Z') (i : Z.indnumb) :
    (e.subschemeIso i).hom ≫ Z'.subscheme (e.indnumbEquiv i) ↘ X = Z.subscheme i ↘ X :=
  have := e.subschemeIsoOver i
  comp_over (e.subschemeIso i).hom X

/-- Reflexivity of `RelStructure`. -/
def refl {X : Scheme.{u}} (Z : PreClos.{u, w} X) : RelStructure Z Z where
  indnumbEquiv := Equiv.refl _
  subschemeIso _ := Iso.refl _
  subschemeIsoOver _ := ⟨by simp⟩

private theorem eqToHom_subscheme_isOver {X : Scheme.{u}} {Z : PreClos.{u, w} X}
    {j₁ j₂ : Z.indnumb} (h : j₁ = j₂) :
    (eqToHom (congrArg Z.subscheme h)).IsOver X := by
  subst h
  exact ⟨by simp⟩

/-- Symmetry of `RelStructure`. -/
def symm {X : Scheme.{u}} {Z Z' : PreClos.{u, w} X} (e : RelStructure Z Z') :
    RelStructure Z' Z where
  indnumbEquiv := e.indnumbEquiv.symm
  subschemeIso j :=
    eqToIso (congrArg Z'.subscheme (e.indnumbEquiv.apply_symm_apply j).symm) ≪≫
      (e.subschemeIso (e.indnumbEquiv.symm j)).symm
  subschemeIsoOver j := by
    have := e.subschemeIsoOver (e.indnumbEquiv.symm j)
    have := eqToHom_subscheme_isOver (Z := Z') (e.indnumbEquiv.apply_symm_apply j).symm
    exact ⟨by simp⟩

/-- Transitivity of `RelStructure`. -/
def trans {X : Scheme.{u}} {Z₁ Z₂ Z₃ : PreClos.{u, w} X}
    (e₁ : RelStructure Z₁ Z₂) (e₂ : RelStructure Z₂ Z₃) :
    RelStructure Z₁ Z₃ where
  indnumbEquiv := e₁.indnumbEquiv.trans e₂.indnumbEquiv
  subschemeIso i := e₁.subschemeIso i ≪≫ e₂.subschemeIso (e₁.indnumbEquiv i)
  subschemeIsoOver i := by
    have := e₁.subschemeIsoOver i
    have := e₂.subschemeIsoOver (e₁.indnumbEquiv i)
    exact ⟨by simp⟩

end RelStructure

/-- Equivalence relation on presented centres on `X`: existence of a `RelStructure`. -/
@[expose] def rel {X : Scheme.{u}} (Z Z' : PreClos.{u, w} X) : Prop :=
  Nonempty (RelStructure Z Z')

/-- Definitional unfolding of `rel`. -/
theorem rel_def {X : Scheme.{u}} :
    (rel : PreClos.{u, w} X → PreClos.{u, w} X → Prop) =
      fun Z Z' ↦ Nonempty (RelStructure Z Z') :=
  rfl

/-- `rel` is reflexive. -/
theorem rel_refl {X : Scheme.{u}} (Z : PreClos.{u, w} X) : rel Z Z :=
  ⟨RelStructure.refl Z⟩

/-- `rel` is symmetric. -/
theorem rel_symm {X : Scheme.{u}} {Z Z' : PreClos.{u, w} X} (h : rel Z Z') : rel Z' Z :=
  h.map RelStructure.symm

/-- `rel` is transitive. -/
theorem rel_trans {X : Scheme.{u}} {Z₁ Z₂ Z₃ : PreClos.{u, w} X}
    (h₁ : rel Z₁ Z₂) (h₂ : rel Z₂ Z₃) : rel Z₁ Z₃ :=
  ⟨RelStructure.trans h₁.some h₂.some⟩

/-- The setoid on `PreClos.{u, w} X` induced by `rel`. -/
@[expose] def relSetoid (X : Scheme.{u}) : Setoid (PreClos.{u, w} X) where
  r := rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

/-- The type of centres on a scheme `X`, obtained by quotienting presented centres by `rel`. -/
@[expose] def Clos (X : Scheme.{u}) : Type (max (u + 1) (w + 1)) :=
  Quotient (relSetoid.{u, w} X)

/-- Induction principle for centres `Clos X` in terms of presented centres `PreClos X`. -/
theorem Clos.ind {X : Scheme.{u}} {motive : Clos.{u, w} X → Prop}
    (h : ∀ Z : PreClos.{u, w} X, motive (Quotient.mk (relSetoid X) Z)) (Z : Clos.{u, w} X) :
    motive Z :=
  Quotient.inductionOn Z h

/-! ### Pullback of covers, affine quotients, and centres -/

/-- Pullback of an affine open cover `cov` of `X` along a morphism `f : X' ⟶ X`, obtained by
taking an affine open cover of each base change `X' ×_X U_γ`. -/
@[reducible, expose] noncomputable def pullbackAffineOpenCover {X' X : Scheme.{u}} (f : X' ⟶ X)
    (cov : Scheme.AffineOpenCover.{u} X) : Scheme.AffineOpenCover.{u} X' where
  I₀ := Σ γ : cov.I₀, (pullback f (cov.f γ)).affineOpenCover.I₀
  X p := (pullback f (cov.f p.1)).affineOpenCover.X p.2
  f p := (pullback f (cov.f p.1)).affineOpenCover.f p.2 ≫ pullback.fst f (cov.f p.1)
  idx x' :=
    ⟨(Scheme.Cover.exists_eq (cov.openCover.pullback₁ f) x').choose,
      (pullback f (cov.f _)).affineOpenCover.idx
        (Scheme.Cover.exists_eq (cov.openCover.pullback₁ f) x').choose_spec.choose⟩
  covers x' := by
    dsimp only
    set γ := (Scheme.Cover.exists_eq (cov.openCover.pullback₁ f) x').choose
    set z := (Scheme.Cover.exists_eq (cov.openCover.pullback₁ f) x').choose_spec.choose
    have hz : pullback.fst f (cov.f γ) z = x' :=
      (Scheme.Cover.exists_eq (cov.openCover.pullback₁ f) x').choose_spec.choose_spec
    obtain ⟨w, hw⟩ := (pullback f (cov.f γ)).affineOpenCover.covers z
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hz]⟩
  map_prop p := by
    have : IsOpenImmersion (pullback.fst f (cov.f p.1)) := inferInstance
    have : IsOpenImmersion ((pullback f (cov.f p.1)).affineOpenCover.f p.2) := inferInstance
    infer_instance

/-- The canonical ring map `cov.X p.1 ⟶ (pullbackAffineOpenCover f cov).X p` induced by the
projection `(pullback f (cov.f p.1)).affineOpenCover.f p.2 ≫ pullback.snd _ _`. -/
@[expose] noncomputable def pullbackCoverRingHom {X' X : Scheme.{u}} (f : X' ⟶ X)
    (cov : Scheme.AffineOpenCover.{u} X) (p : (pullbackAffineOpenCover f cov).I₀) :
    cov.X p.1 ⟶ (pullbackAffineOpenCover f cov).X p :=
  Spec.preimage ((pullback f (cov.f p.1)).affineOpenCover.f p.2 ≫ pullback.snd f (cov.f p.1))

/-- The spectrum of `pullbackCoverRingHom f cov p` is the composite projection to
`Spec (cov.X p.1)`. -/
@[simp]
theorem SpecMap_pullbackCoverRingHom {X' X : Scheme.{u}} (f : X' ⟶ X)
    (cov : Scheme.AffineOpenCover.{u} X) (p : (pullbackAffineOpenCover f cov).I₀) :
    Spec.map (pullbackCoverRingHom f cov p) =
      (pullback f (cov.f p.1)).affineOpenCover.f p.2 ≫ pullback.snd f (cov.f p.1) :=
  Spec.map_preimage _

/-- Commutativity between the pulled-back chart map and `pullbackCoverRingHom`. -/
@[reassoc]
theorem pullbackAffineOpenCover_f_comp {X' X : Scheme.{u}} (f : X' ⟶ X)
    (cov : Scheme.AffineOpenCover.{u} X) (p : (pullbackAffineOpenCover f cov).I₀) :
    (pullbackAffineOpenCover f cov).f p ≫ f =
      Spec.map (pullbackCoverRingHom f cov p) ≫ cov.f p.1 := by
  dsimp only [pullbackAffineOpenCover]
  rw [Category.assoc, pullback.condition, ← Category.assoc, SpecMap_pullbackCoverRingHom]

private noncomputable def pullbackLeftIso {X Y₁ Y₂ S : Scheme.{u}}
    {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {g : X ⟶ S} (e : Y₁ ≅ Y₂) (he : e.hom ≫ f₂ = f₁) :
    pullback f₁ g ≅ pullback f₂ g where
  hom := pullback.map f₁ g f₂ g e.hom (𝟙 _) (𝟙 _) (by simp [he]) (by simp)
  inv := pullback.map f₂ g f₁ g e.inv (𝟙 _) (𝟙 _)
    (by rw [← he, Iso.inv_hom_id_assoc, Category.comp_id]) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]

@[simp, reassoc]
private theorem pullbackLeftIso_hom_snd {X Y₁ Y₂ S : Scheme.{u}}
    {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {g : X ⟶ S} (e : Y₁ ≅ Y₂) (he : e.hom ≫ f₂ = f₁) :
    (pullbackLeftIso e he).hom ≫ pullback.snd f₂ g = pullback.snd f₁ g := by
  simp [pullbackLeftIso]

/-- Base change of an affine closed immersion `Spec (R ⧸ I) ⟶ Spec R` along `Spec φ : Spec S ⟶
Spec R` is canonically isomorphic over `Spec S` to `Spec (S ⧸ I.map φ.hom)`. -/
noncomputable def specQuotientPullbackIso {R S : CommRingCat.{u}} (I : Ideal R) (φ : R ⟶ S) :
    Spec (.of (S ⧸ I.map φ.hom)) ≅
      pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.map φ) := by
  let ψ : CommRingCat.of (R ⧸ I) ⟶ CommRingCat.of (S ⧸ I.map φ.hom) :=
    CommRingCat.ofHom (Ideal.quotientMap (I.map φ.hom) φ.hom Ideal.le_comap_map)
  have hcomm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom))) ≫ Spec.map φ =
      Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hker :
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap (Spec.map φ) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom)))).ker := by
    simp only [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    rfl
  exact (AlgebraicGeometry.isPullback_of_isClosedImmersion
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (Spec.map ψ) (Spec.map φ) hcomm hker).flip.isoPullback

/-- Compatibility of `specQuotientPullbackIso` with the second projection to `Spec S`. -/
@[simp, reassoc]
theorem specQuotientPullbackIso_hom_snd {R S : CommRingCat.{u}} (I : Ideal R) (φ : R ⟶ S) :
    (specQuotientPullbackIso I φ).hom ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.map φ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom))) :=
  IsPullback.isoPullback_hom_snd _

/-- Given a presented centre `Z` on `X`, a chart `γ`, and a ring map `h : Z.cov.X γ ⟶ B`,
`Spec (B ⧸ (Z.ideal i γ).map h.hom)` is canonically isomorphic over `Spec B` to
`Z.subscheme i ×_X Spec B`. -/
noncomputable def preClosPullbackChartIso {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) {B : CommRingCat.{u}} (h : Z.cov.X γ ⟶ B) :
    Spec (.of (B ⧸ (Z.ideal i γ).map h.hom)) ≅
      pullback (Z.subscheme i ↘ X) (Spec.map h ≫ Z.cov.f γ) :=
  specQuotientPullbackIso (Z.ideal i γ) h ≪≫
    pullbackLeftIso (Z.condiso i γ) (Z.condiso_hom_comp_snd i γ) ≪≫
      pullbackLeftPullbackSndIso (Z.subscheme i ↘ X) (Z.cov.f γ) (Spec.map h)

@[simp, reassoc]
theorem preClosPullbackChartIso_hom_snd {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) {B : CommRingCat.{u}} (h : Z.cov.X γ ⟶ B) :
    (preClosPullbackChartIso Z i γ h).hom ≫
        pullback.snd (Z.subscheme i ↘ X) (Spec.map h ≫ Z.cov.f γ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((Z.ideal i γ).map h.hom))) := by
  simp [preClosPullbackChartIso]

/-- `preClosPullbackChartIso` is an isomorphism of `Spec B`-schemes. -/
instance preClosPullbackChartIso_hom_isOver {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (γ : Z.cov.I₀) {B : CommRingCat.{u}} (h : Z.cov.X γ ⟶ B) :
    (preClosPullbackChartIso Z i γ h).hom.IsOver (Spec B) :=
  ⟨by simp [Scheme.canonicallyOverPullback_over, AlgebraicGeometry.specOverSpec_over]⟩

/-- Pullback of a presented centre `Z` on `X` along `f : X' ⟶ X`. -/
@[expose] noncomputable def pullbackPreClos {X' X : Scheme.{u}} (f : X' ⟶ X)
    (Z : PreClos.{u, w} X) : PreClos.{u, w} X' where
  indnumb := Z.indnumb
  subscheme i := pullback (Z.subscheme i ↘ X) f
  over _ := inferInstance
  cov := pullbackAffineOpenCover f Z.cov
  ideal i p := (Z.ideal i p.1).map (pullbackCoverRingHom f Z.cov p).hom
  condiso i p :=
    preClosPullbackChartIso Z i p.1 (pullbackCoverRingHom f Z.cov p) ≪≫
      pullback.congrHom rfl (pullbackAffineOpenCover_f_comp f Z.cov p).symm ≪≫
        (pullbackLeftPullbackSndIso (Z.subscheme i ↘ X) f
          ((pullbackAffineOpenCover f Z.cov).f p)).symm
  condover i p := ⟨by
    change (preClosPullbackChartIso Z i p.1 (pullbackCoverRingHom f Z.cov p)).hom ≫
      (pullback.congrHom rfl (pullbackAffineOpenCover_f_comp f Z.cov p).symm).hom ≫
      (pullbackLeftPullbackSndIso (Z.subscheme i ↘ X) f
        ((pullbackAffineOpenCover f Z.cov).f p)).inv ≫
      pullback.snd (pullback.snd (Z.subscheme i ↘ X) f)
        ((pullbackAffineOpenCover f Z.cov).f p) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((Z.ideal i p.1).map (pullbackCoverRingHom f Z.cov p).hom)))
    rw [pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_hom]
    simp⟩

@[simp]
theorem pullbackPreClos_indnumb {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : PreClos.{u, w} X) :
    (pullbackPreClos f Z).indnumb = Z.indnumb :=
  rfl

@[simp]
theorem pullbackPreClos_subscheme {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : PreClos.{u, w} X)
    (i : Z.indnumb) :
    (pullbackPreClos f Z).subscheme i = pullback (Z.subscheme i ↘ X) f :=
  rfl

@[simp]
theorem pullbackPreClos_cov {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : PreClos.{u, w} X) :
    (pullbackPreClos f Z).cov = pullbackAffineOpenCover f Z.cov :=
  rfl

@[simp]
theorem pullbackPreClos_ideal {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : PreClos.{u, w} X)
    (i : Z.indnumb) (p : (pullbackAffineOpenCover f Z.cov).I₀) :
    (pullbackPreClos f Z).ideal i p =
      (Z.ideal i p.1).map (pullbackCoverRingHom f Z.cov p).hom :=
  rfl

/-- Pullback of presented centres respects `rel`. -/
theorem pullbackPreClos_rel {X' X : Scheme.{u}} (f : X' ⟶ X) {Z Z' : PreClos.{u, w} X}
    (h : rel Z Z') : rel (pullbackPreClos f Z) (pullbackPreClos f Z') := by
  obtain ⟨e⟩ := h
  let iso : ∀ i : Z.indnumb,
      (pullbackPreClos f Z).subscheme i ≅ (pullbackPreClos f Z').subscheme (e.indnumbEquiv i) :=
    fun i ↦
      { hom := pullback.map (Z.subscheme i ↘ X) f (Z'.subscheme (e.indnumbEquiv i) ↘ X) f
          (e.subschemeIso i).hom (𝟙 _) (𝟙 _) (by simp) (by simp)
        inv := pullback.map (Z'.subscheme (e.indnumbEquiv i) ↘ X) f (Z.subscheme i ↘ X) f
          (e.subschemeIso i).inv (𝟙 _) (𝟙 _)
          (by
            rw [← (e.subschemeIsoOver i).comp_over, Iso.inv_hom_id_assoc, Category.comp_id])
          (by simp)
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
  refine ⟨⟨e.indnumbEquiv, iso, fun i ↦ ⟨?_⟩⟩⟩
  dsimp only [pullbackPreClos] at i
  change (iso i).hom ≫ pullback.snd _ f = pullback.snd _ f
  dsimp only [iso]
  simp

/-- Pullback of centres `f^* : Clos X → Clos X'` along `f : X' ⟶ X`. -/
@[expose] noncomputable def pullbackClos {X' X : Scheme.{u}} (f : X' ⟶ X) :
    Clos.{u, w} X → Clos.{u, w} X' :=
  Quotient.map (pullbackPreClos f) fun _ _ ↦ pullbackPreClos_rel f

/-- Evaluation of `pullbackClos` on a presented centre. -/
@[simp]
theorem pullbackClos_mk {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : PreClos.{u, w} X) :
    pullbackClos f (Quotient.mk (relSetoid X) Z) =
      Quotient.mk (relSetoid X') (pullbackPreClos f Z) :=
  rfl

/-- Pulling back along the identity morphism is the identity on `Clos X`. -/
@[simp]
theorem pullbackClos_id {X : Scheme.{u}} (Z : Clos.{u, w} X) :
    pullbackClos (𝟙 X) Z = Z := by
  induction Z using Clos.ind with | _ W =>
    apply Quotient.sound
    let iso : ∀ i : W.indnumb, (pullbackPreClos (𝟙 X) W).subscheme i ≅ W.subscheme i :=
      fun i ↦ @asIso _ _ _ _ (pullback.fst (W.subscheme i ↘ X) (𝟙 X))
        (Limits.pullback_fst_iso_of_right_iso _ _)
    refine ⟨⟨Equiv.refl W.indnumb, iso, fun i ↦ ⟨?_⟩⟩⟩
    dsimp only [pullbackPreClos] at i ⊢
    change pullback.fst (W.subscheme i ↘ X) (𝟙 X) ≫ W.subscheme i ↘ X =
      pullback.snd (W.subscheme i ↘ X) (𝟙 X)
    exact pullback.condition.trans (Category.comp_id _)

/-- Contravariant functoriality of `pullbackClos`: `(g ≫ f)^* = g^* ∘ f^*`. -/
theorem pullbackClos_comp {X'' X' X : Scheme.{u}} (g : X'' ⟶ X') (f : X' ⟶ X)
    (Z : Clos.{u, w} X) :
    pullbackClos (g ≫ f) Z = pullbackClos g (pullbackClos f Z) := by
  induction Z using Clos.ind with | _ W =>
    apply Quotient.sound
    let iso : ∀ i : W.indnumb,
        (pullbackPreClos (g ≫ f) W).subscheme i ≅
          (pullbackPreClos g (pullbackPreClos f W)).subscheme i :=
      fun i ↦ (pullbackLeftPullbackSndIso (W.subscheme i ↘ X) f g).symm
    refine ⟨⟨Equiv.refl _, iso, fun i ↦ ⟨?_⟩⟩⟩
    exact pullbackLeftPullbackSndIso_inv_snd_snd _ _ _

/-- Congruence of `pullbackClos` under equality of morphisms. -/
theorem pullbackClos_congr {X' X : Scheme.{u}} {f g : X' ⟶ X} (h : f = g)
    (Z : Clos.{u, w} X) :
    pullbackClos f Z = pullbackClos g Z := by
  subst h
  rfl

/-! ### Cartier centres, chart-ideal identification, and flat base change -/

/-- A presented centre `Z` is principal if every chart ideal `Z.ideal i γ` is principal. -/
structure IsPrePri {X : Scheme.{u}} (Z : PreClos.{u, w} X) : Prop where
  /-- Every chart ideal `Z.ideal i γ` is principal. -/
  prin : ∀ (i : Z.indnumb) (γ : Z.cov.I₀), (Z.ideal i γ).IsPrincipal

/-- A presented centre `Z` is Cartier if every chart ideal `Z.ideal i γ` is principal and
generated by a non-zero-divisor of `Z.cov.X γ`. -/
structure IsPreCars {X : Scheme.{u}} (Z : PreClos.{u, w} X) : Prop extends IsPrePri Z where
  /-- Every chart ideal is spanned by a non-zero-divisor. -/
  nonzerodiv : ∀ (i : Z.indnumb) (γ : Z.cov.I₀),
    ∃ g ∈ nonZeroDivisors (Z.cov.X γ), Z.ideal i γ = Ideal.span {g}

/-- A centre `Z : Clos X` is principal if it admits a principal presentation. -/
structure IsPri {X : Scheme.{u}} (Z : Clos.{u, w} X) : Prop where
  /-- Existence of a principal representative presentation. -/
  exists_rep : ∃ Z' : PreClos.{u, w} X, IsPrePri Z' ∧ Quotient.mk (relSetoid X) Z' = Z

/-- The set of principal centres on `X`. -/
@[expose] def Pri (X : Scheme.{u}) : Set (Clos.{u, w} X) :=
  { Z : Clos.{u, w} X | IsPri Z }

/-- A centre `Z : Clos X` is Cartier if it admits a Cartier presentation. -/
structure IsCars {X : Scheme.{u}} (Z : Clos.{u, w} X) : Prop where
  /-- Existence of a Cartier representative presentation. -/
  exists_rep : ∃ Z' : PreClos.{u, w} X, IsPreCars Z' ∧ Quotient.mk (relSetoid X) Z' = Z

/-- Construct `IsPreCars Z` by supplying a non-zero-divisor generator on each chart. -/
theorem isPreCars_of_generators {X : Scheme.{u}} (Z : PreClos.{u, w} X)
    (g : Z.indnumb → ∀ γ : Z.cov.I₀, Z.cov.X γ)
    (hg_nzd : ∀ i γ, g i γ ∈ nonZeroDivisors (Z.cov.X γ))
    (hg_span : ∀ i γ, Z.ideal i γ = Ideal.span {g i γ}) :
    IsPreCars Z where
  prin i γ := ⟨⟨g i γ, hg_span i γ⟩⟩
  nonzerodiv i γ := ⟨g i γ, hg_nzd i γ, hg_span i γ⟩

/-- If two elements of a commutative ring generate the same ideal and one is a non-zero-divisor,
then so is the other. -/
theorem mem_nonZeroDivisors_of_span_eq {R : Type*} [CommRing R] {g g' : R}
    (hspan : Ideal.span {g} = Ideal.span {g'}) (hg : g ∈ nonZeroDivisors R) :
    g' ∈ nonZeroDivisors R := by
  have hmem : g ∈ Ideal.span {g'} := by
    rw [← hspan]
    exact Ideal.mem_span_singleton_self g
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  exact (mul_mem_nonZeroDivisors.mp hg).1

/-- Any chosen `Submodule.IsPrincipal.generator` of a chart ideal of a Cartier presented centre
is a non-zero-divisor. -/
theorem IsPreCars.generator_mem_nonZeroDivisors {X : Scheme.{u}} {Z : PreClos.{u, w} X}
    (hZ : IsPreCars Z) (i : Z.indnumb) (γ : Z.cov.I₀) [(Z.ideal i γ).IsPrincipal] :
    Submodule.IsPrincipal.generator (Z.ideal i γ) ∈ nonZeroDivisors (Z.cov.X γ) := by
  obtain ⟨g, hg_nzd, hg_span⟩ := hZ.nonzerodiv i γ
  exact mem_nonZeroDivisors_of_span_eq
    (hg_span.symm.trans (Ideal.span_singleton_generator (Z.ideal i γ)).symm) hg_nzd

/-- Chart-ideal identification for equivalent presented centres (ring-homomorphism form): if `e`
is a `RelStructure` between `Z` and `Z'`, and `Spec.map h₁ ≫ Z.cov.f γ = Spec.map h₂ ≫ Z'.cov.f δ`
for `h₁ : Z.cov.X γ ⟶ B` and `h₂ : Z'.cov.X δ ⟶ B`, then `(Z.ideal i γ).map h₁.hom` and
`(Z'.ideal (e.indnumbEquiv i) δ).map h₂.hom` are equal in `B`. -/
theorem preClos_ideal_eq_of_rel_of_ringHom {X : Scheme.{u}} {Z Z' : PreClos.{u, w} X}
    (e : RelStructure Z Z') (i : Z.indnumb) (γ : Z.cov.I₀) (δ : Z'.cov.I₀)
    {B : CommRingCat.{u}} (h₁ : Z.cov.X γ ⟶ B) (h₂ : Z'.cov.X δ ⟶ B)
    (hcomm : Spec.map h₁ ≫ Z.cov.f γ = Spec.map h₂ ≫ Z'.cov.f δ) :
    (Z.ideal i γ).map h₁.hom = (Z'.ideal (e.indnumbEquiv i) δ).map h₂.hom := by
  have hker₁ :
      (pullback.snd (Z.subscheme i ↘ X) (Spec.map h₁ ≫ Z.cov.f γ)).ker =
        Scheme.IdealSheafData.ofIdealTop
          (((Z.ideal i γ).map h₁.hom).map (Scheme.ΓSpecIso B).inv.hom) := by
    rw [← Scheme.Hom.ker_comp_of_isIso (preClosPullbackChartIso Z i γ h₁).hom,
      preClosPullbackChartIso_hom_snd, Scheme.Hom.ker_Spec_map,
      CommRingCat.hom_ofHom, Ideal.mk_ker]
    rfl
  have hker₂ :
      (pullback.snd (Z'.subscheme (e.indnumbEquiv i) ↘ X) (Spec.map h₂ ≫ Z'.cov.f δ)).ker =
        Scheme.IdealSheafData.ofIdealTop
          (((Z'.ideal (e.indnumbEquiv i) δ).map h₂.hom).map (Scheme.ΓSpecIso B).inv.hom) := by
    rw [← Scheme.Hom.ker_comp_of_isIso
        (preClosPullbackChartIso Z' (e.indnumbEquiv i) δ h₂).hom,
      preClosPullbackChartIso_hom_snd, Scheme.Hom.ker_Spec_map,
      CommRingCat.hom_ofHom, Ideal.mk_ker]
    rfl
  let φ :
      pullback (Z.subscheme i ↘ X) (Spec.map h₁ ≫ Z.cov.f γ) ⟶
        pullback (Z'.subscheme (e.indnumbEquiv i) ↘ X) (Spec.map h₂ ≫ Z'.cov.f δ) :=
    pullback.map (Z.subscheme i ↘ X) (Spec.map h₁ ≫ Z.cov.f γ)
      (Z'.subscheme (e.indnumbEquiv i) ↘ X) (Spec.map h₂ ≫ Z'.cov.f δ)
      (e.subschemeIso i).hom (𝟙 _) (𝟙 _) (by simp) (by simp [hcomm])
  have hφ : IsIso φ := by
    refine ⟨⟨pullback.map _ _ _ _ (e.subschemeIso i).inv (𝟙 _) (𝟙 _)
        (by
          rw [← (e.subschemeIsoOver i).comp_over, Iso.inv_hom_id_assoc, Category.comp_id])
        (by simp [hcomm]), ?_, ?_⟩⟩
    · apply pullback.hom_ext <;> simp [φ, Category.assoc]
    · apply pullback.hom_ext <;> simp [φ, Category.assoc]
  have hkermid :
      (pullback.snd (Z.subscheme i ↘ X) (Spec.map h₁ ≫ Z.cov.f γ)).ker =
        (pullback.snd (Z'.subscheme (e.indnumbEquiv i) ↘ X)
          (Spec.map h₂ ≫ Z'.cov.f δ)).ker := by
    have hpb :
        φ ≫ pullback.snd (Z'.subscheme (e.indnumbEquiv i) ↘ X) (Spec.map h₂ ≫ Z'.cov.f δ) =
          pullback.snd (Z.subscheme i ↘ X) (Spec.map h₁ ≫ Z.cov.f γ) := by
      simp [φ]
    rw [← hpb, Scheme.Hom.ker_comp_of_isIso]
  have hid := hker₁.symm.trans (hkermid.trans hker₂)
  have heq := Scheme.IdealSheafData.equivOfIsAffine (X := Spec B) |>.symm.injective hid
  have htop := congrArg (Ideal.map (Scheme.ΓSpecIso B).hom.hom) heq
  simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, CommRingCat.hom_id, Ideal.map_id] using htop

/-- Chart-ideal identification for equivalent presented centres: if `e : RelStructure Z Z'` and
`u : Spec B ⟶ Spec (Z.cov.X γ)`, `v : Spec B ⟶ Spec (Z'.cov.X δ)` satisfy
`u ≫ Z.cov.f γ = v ≫ Z'.cov.f δ`, then pulling back `Z.ideal i γ` along
`(Spec.fullyFaithful.preimage u).unop` agrees with pulling back `Z'.ideal (e.indnumbEquiv i) δ`
along `(Spec.fullyFaithful.preimage v).unop`. -/
theorem preClos_ideal_eq_of_rel {X : Scheme.{u}} {Z Z' : PreClos.{u, w} X}
    (e : RelStructure Z Z') (i : Z.indnumb) (γ : Z.cov.I₀) (δ : Z'.cov.I₀)
    {B : CommRingCat.{u}} (u : Spec B ⟶ Spec (Z.cov.X γ))
    (v : Spec B ⟶ Spec (Z'.cov.X δ))
    (hcomm : u ≫ Z.cov.f γ = v ≫ Z'.cov.f δ) :
    (Z.ideal i γ).map (Spec.fullyFaithful.preimage u).unop.hom =
      (Z'.ideal (e.indnumbEquiv i) δ).map (Spec.fullyFaithful.preimage v).unop.hom :=
  preClos_ideal_eq_of_rel_of_ringHom e i γ δ
    (Spec.fullyFaithful.preimage u).unop (Spec.fullyFaithful.preimage v).unop
    (by simpa [Spec.map_preimage_unop] using hcomm)

/-- A flat ring homomorphism sends non-zero-divisors to non-zero-divisors. -/
theorem mem_nonZeroDivisors_of_flat {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Flat) {r : R} (hr : r ∈ nonZeroDivisors R) :
    φ r ∈ nonZeroDivisors S := by
  let := φ.toAlgebra
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hφ
  have hreg : IsSMulRegular R r := (isRegular_iff_mem_nonZeroDivisors.mpr hr).left
  have hregS : IsSMulRegular S (φ r) := by
    simpa [RingHom.algebraMap_toAlgebra] using hreg.of_flat (S := S)
  exact isRegular_iff_mem_nonZeroDivisors.mp
    ((Commute.isRegular_iff (fun _ ↦ mul_comm _ _)).mpr hregS.isLeftRegular)

/-- Stability of Cartier presented centres under flat base change. -/
theorem IsPreCars.pullback {X' X : Scheme.{u}} (f : X' ⟶ X) [Flat f]
    {Z : PreClos.{u, w} X} (hZ : IsPreCars Z) :
    IsPreCars (pullbackPreClos f Z) := by
  classical
  choose g hg_nzd hg_span using hZ.nonzerodiv
  refine isPreCars_of_generators (pullbackPreClos f Z)
    (fun (i : Z.indnumb) (p : (pullbackAffineOpenCover f Z.cov).I₀) ↦
      (pullbackCoverRingHom f Z.cov p).hom (g i p.1))
    (fun (i : Z.indnumb) (p : (pullbackAffineOpenCover f Z.cov).I₀) ↦ ?_)
    (fun (i : Z.indnumb) (p : (pullbackAffineOpenCover f Z.cov).I₀) ↦ ?_)
  · have hflatSpec : Flat (Spec.map (pullbackCoverRingHom f Z.cov p)) := by
      rw [SpecMap_pullbackCoverRingHom]
      have : Flat (Limits.pullback.snd f (Z.cov.f p.1)) := inferInstance
      have : Flat ((Limits.pullback f (Z.cov.f p.1)).affineOpenCover.f p.2) := inferInstance
      infer_instance
    exact mem_nonZeroDivisors_of_flat _ (Flat.SpecMap_iff.mp hflatSpec) (hg_nzd i p.1)
  · dsimp only [pullbackPreClos]
    rw [hg_span i p.1, Ideal.map_span, Set.image_singleton]
    rfl

/-- Stability of Cartier centres under flat base change. -/
theorem IsCars.pullback {X' X : Scheme.{u}} (f : X' ⟶ X) [Flat f]
    {Z : Clos.{u, w} X} (hZ : IsCars Z) :
    IsCars (pullbackClos f Z) := by
  obtain ⟨W, hW, rfl⟩ := hZ
  exact ⟨pullbackPreClos f W, hW.pullback f, rfl⟩

/-- Alias of `IsCars.pullback` stating that `pullbackClos f Z` is Cartier when `f` is flat and
`Z` is Cartier. -/
theorem pullback_isCars {X' X : Scheme.{u}} (f : X' ⟶ X) [Flat f]
    {Z : Clos.{u, w} X} (hZ : IsCars Z) :
    IsCars (pullbackClos f Z) :=
  hZ.pullback f

/-! ### Affine presented centres (`locToPreClos` and `locToClos`) -/

/-- The trivial one-chart affine open cover of `Spec A`, indexed by `ULift.{u} PUnit`. -/
@[expose] noncomputable def affineTrivialOpenCover (A : CommRingCat.{u}) :
    Scheme.AffineOpenCover.{u} (Spec A) where
  I₀ := ULift.{u} PUnit
  X _ := A
  f _ := 𝟙 (Spec A)
  idx _ := ⟨PUnit.unit⟩
  covers x := ⟨x, rfl⟩
  map_prop _ := inferInstance

@[simp]
theorem affineTrivialOpenCover_I₀ (A : CommRingCat.{u}) :
    (affineTrivialOpenCover A).I₀ = ULift.{u} PUnit :=
  rfl

@[simp]
theorem affineTrivialOpenCover_X (A : CommRingCat.{u}) (γ : (affineTrivialOpenCover A).I₀) :
    (affineTrivialOpenCover A).X γ = A :=
  rfl

@[simp]
theorem affineTrivialOpenCover_f (A : CommRingCat.{u}) (γ : (affineTrivialOpenCover A).I₀) :
    (affineTrivialOpenCover A).f γ = 𝟙 (Spec A) :=
  rfl

/-- Given a ring `A` and a family of ideals `L : ι → Ideal A`, the canonical presented centre on
`Spec A` using the trivial one-chart cover and closed subschemes `Spec (A ⧸ L i)`. -/
@[expose] noncomputable def locToPreClos (A : CommRingCat.{u}) {ι : Type w}
    (L : ι → Ideal A) : PreClos.{u, w} (Spec A) where
  indnumb := ι
  subscheme i := Spec (.of (A ⧸ L i))
  over _ := inferInstance
  cov :=
    { I₀ := ULift.{u} PUnit
      X := fun _ ↦ A
      f := fun _ ↦ 𝟙 (Spec A)
      idx := fun _ ↦ ⟨PUnit.unit⟩
      covers := fun x ↦ ⟨x, rfl⟩
      map_prop := fun _ ↦ inferInstance }
  ideal i _ := L i
  condiso i _ :=
    (asIso (pullback.fst (Spec (.of (A ⧸ L i)) ↘ Spec A) (𝟙 (Spec A)))).symm
  condover i _ := ⟨by
    change (asIso (pullback.fst (Spec (.of (A ⧸ L i)) ↘ Spec A) (𝟙 (Spec A)))).symm.hom ≫
        pullback.snd (Spec (.of (A ⧸ L i)) ↘ Spec A) (𝟙 (Spec A)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L i)))
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact (pullback.condition.trans (Category.comp_id _)).symm⟩

@[simp]
theorem locToPreClos_indnumb (A : CommRingCat.{u}) {ι : Type w} (L : ι → Ideal A) :
    (locToPreClos A L).indnumb = ι :=
  rfl

@[simp]
theorem locToPreClos_subscheme (A : CommRingCat.{u}) {ι : Type w} (L : ι → Ideal A) (i : ι) :
    (locToPreClos A L).subscheme i = Spec (.of (A ⧸ L i)) :=
  rfl

@[simp]
theorem locToPreClos_ideal (A : CommRingCat.{u}) {ι : Type w} (L : ι → Ideal A) (i : ι)
    (γ : (locToPreClos A L).cov.I₀) :
    (locToPreClos A L).ideal i γ = L i :=
  rfl

/-- The centre on `Spec A` associated to a family of ideals `L : ι → Ideal A`. -/
@[expose] noncomputable def locToClos (A : CommRingCat.{u}) {ι : Type w}
    (L : ι → Ideal A) : Clos.{u, w} (Spec A) :=
  Quotient.mk (relSetoid (Spec A)) (locToPreClos A L)

/-- Definitional unfolding of `locToClos`. -/
theorem locToClos_def (A : CommRingCat.{u}) {ι : Type w} (L : ι → Ideal A) :
    locToClos A L = Quotient.mk (relSetoid (Spec A)) (locToPreClos A L) :=
  rfl

/-- Base change of an affine centre along `Spec φ : Spec B ⟶ Spec A` agrees with extending every
ideal along `φ`. -/
theorem locToClos_baseChange {A B : CommRingCat.{u}} (φ : A ⟶ B) {ι : Type w}
    (L : ι → Ideal A) :
    pullbackClos (Spec.map φ) (locToClos A L) = locToClos B (fun i ↦ (L i).map φ.hom) := by
  apply Quotient.sound
  let iso : ∀ i : ι,
      (pullbackPreClos (Spec.map φ) (locToPreClos A L)).subscheme i ≅
        (locToPreClos B (fun i ↦ (L i).map φ.hom)).subscheme i :=
    fun i ↦
      pullback.congrHom
        (AlgebraicGeometry.specOverSpec_over (R := A) (A := .of (A ⧸ L i))) rfl ≪≫
          (specQuotientPullbackIso (L i) φ).symm
  refine ⟨⟨Equiv.refl ι, iso, fun i ↦ ⟨?_⟩⟩⟩
  dsimp only [pullbackPreClos, locToPreClos] at i
  change (pullback.congrHom
      (AlgebraicGeometry.specOverSpec_over (R := A) (A := .of (A ⧸ L i))) rfl ≪≫
        (specQuotientPullbackIso (L i) φ).symm).hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((L i).map φ.hom))) =
    pullback.snd (Spec (.of (A ⧸ L i)) ↘ Spec A) (Spec.map φ)
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← specQuotientPullbackIso_hom_snd,
    Iso.inv_hom_id_assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]

/-- Presentation on a `Spec A`-scheme `T` of the pullback of `locToPreClos A L`, using an
arbitrary affine open cover `𝓤` of `T` and compatible ring maps `φ γ : A ⟶ 𝓤.X γ`. -/
@[expose] noncomputable def pullbackLocToPreClos {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (𝓤 : Scheme.AffineOpenCover.{u} T) (φ : ∀ γ : 𝓤.I₀, A ⟶ 𝓤.X γ)
    (hφ : ∀ γ, Spec.map (φ γ) = 𝓤.f γ ≫ T ↘ Spec A) : PreClos.{u, w} T where
  indnumb := ι
  subscheme i := pullback (Spec (.of (A ⧸ L i)) ↘ Spec A) (T ↘ Spec A)
  over _ := inferInstance
  cov := 𝓤
  ideal i γ := (L i).map (φ γ).hom
  condiso i γ :=
    specQuotientPullbackIso (L i) (φ γ) ≪≫
      pullback.congrHom
        (AlgebraicGeometry.specOverSpec_over (R := A) (A := .of (A ⧸ L i))).symm
        (hφ γ) ≪≫
        (pullbackLeftPullbackSndIso (Spec (.of (A ⧸ L i)) ↘ Spec A)
          (T ↘ Spec A) (𝓤.f γ)).symm
  condover i γ := ⟨by
    change (specQuotientPullbackIso (L i) (φ γ)).hom ≫
      (pullback.congrHom
        (AlgebraicGeometry.specOverSpec_over (R := A) (A := .of (A ⧸ L i))).symm (hφ γ)).hom ≫
      (pullbackLeftPullbackSndIso (Spec (.of (A ⧸ L i)) ↘ Spec A)
        (T ↘ Spec A) (𝓤.f γ)).inv ≫
      pullback.snd (pullback.snd (Spec (.of (A ⧸ L i)) ↘ Spec A) (T ↘ Spec A)) (𝓤.f γ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((L i).map (φ γ).hom)))
    rw [pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_hom]
    simp⟩

/-- `pullbackLocToPreClos` is equivalent to `pullbackPreClos (T ↘ Spec A) (locToPreClos A L)`. -/
theorem rel_pullbackLocToPreClos_pullbackPreClos {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (𝓤 : Scheme.AffineOpenCover.{u} T) (φ : ∀ γ : 𝓤.I₀, A ⟶ 𝓤.X γ)
    (hφ : ∀ γ, Spec.map (φ γ) = 𝓤.f γ ≫ T ↘ Spec A) :
    rel (pullbackLocToPreClos L 𝓤 φ hφ) (pullbackPreClos (T ↘ Spec A) (locToPreClos A L)) :=
  ⟨⟨Equiv.refl ι, fun _ ↦ Iso.refl _, fun _ ↦ ⟨by
    change 𝟙 _ ≫ pullback.snd _ _ = pullback.snd _ _
    rw [Category.id_comp]⟩⟩⟩

/-- Sufficient chartwise criterion for `pullbackClos (T ↘ Spec A) (locToClos A L)` to be Cartier:
it suffices that `T` admits an affine open cover `𝓤` on each chart `γ` of which every extended
ideal `(L i).map (φ γ).hom` is generated by a non-zero-divisor. -/
theorem isCars_pullback_locToClos_of_nzd {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (𝓤 : Scheme.AffineOpenCover.{u} T) (φ : ∀ γ : 𝓤.I₀, A ⟶ 𝓤.X γ)
    (hφ : ∀ γ, Spec.map (φ γ) = 𝓤.f γ ≫ T ↘ Spec A)
    (z : ι → ∀ γ : 𝓤.I₀, 𝓤.X γ)
    (hz_nzd : ∀ i γ, z i γ ∈ nonZeroDivisors (𝓤.X γ))
    (hz_span : ∀ i γ, (L i).map (φ γ).hom = Ideal.span {z i γ}) :
    IsCars (pullbackClos (T ↘ Spec A) (locToClos A L)) :=
  ⟨pullbackLocToPreClos L 𝓤 φ hφ,
    isPreCars_of_generators _ z hz_nzd hz_span,
    Quotient.sound (rel_pullbackLocToPreClos_pullbackPreClos L 𝓤 φ hφ)⟩

/-- Specialization of `isCars_pullback_locToClos_of_nzd` using `Spec.preimage` for the chart
ring maps. -/
theorem isCars_pullback_locToClos_of_nzd_preimage {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (𝓤 : Scheme.AffineOpenCover.{u} T)
    (z : ι → ∀ γ : 𝓤.I₀, 𝓤.X γ)
    (hz_nzd : ∀ i γ, z i γ ∈ nonZeroDivisors (𝓤.X γ))
    (hz_span : ∀ i γ,
      (L i).map (Spec.preimage (𝓤.f γ ≫ T ↘ Spec A)).hom = Ideal.span {z i γ}) :
    IsCars (pullbackClos (T ↘ Spec A) (locToClos A L)) :=
  isCars_pullback_locToClos_of_nzd L 𝓤
    (fun γ ↦ Spec.preimage (𝓤.f γ ≫ T ↘ Spec A))
    (fun _ ↦ Spec.map_preimage _) z hz_nzd hz_span

/-- Converse extraction: if `pullbackClos (T ↘ Spec A) (locToClos A L)` is Cartier, then `T`
admits an affine open cover `𝓤` on every chart of which each extended ideal `(L i) · 𝓤.X γ` is
generated by a non-zero-divisor of `𝓤.X γ`. -/
theorem exists_cover_nzd_of_isCars_pullback_locToClos {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)]
    (h : IsCars (pullbackClos (T ↘ Spec A) (locToClos A L))) :
    ∃ (𝓤 : Scheme.AffineOpenCover.{u} T)
      (z : ι → ∀ γ : 𝓤.I₀, 𝓤.X γ),
      (∀ i γ, z i γ ∈ nonZeroDivisors (𝓤.X γ)) ∧
      ∀ i γ,
        (L i).map (Spec.preimage (𝓤.f γ ≫ T ↘ Spec A)).hom = Ideal.span {z i γ} := by
  classical
  obtain ⟨W, hW_cars, hW_eq⟩ := h
  have hrel : rel W (pullbackPreClos (T ↘ Spec A) (locToPreClos A L)) :=
    Quotient.exact hW_eq
  let φ : ∀ γ : W.cov.I₀, A ⟶ W.cov.X γ := fun γ ↦ Spec.preimage (W.cov.f γ ≫ T ↘ Spec A)
  have hφ : ∀ γ, Spec.map (φ γ) = W.cov.f γ ≫ T ↘ Spec A := fun γ ↦ Spec.map_preimage _
  let M : PreClos.{u, w} T := pullbackLocToPreClos L W.cov φ hφ
  have he : RelStructure W M :=
    (rel_trans hrel (rel_symm (rel_pullbackLocToPreClos_pullbackPreClos L W.cov φ hφ))).some
  let eIdx : W.indnumb ≃ ι := he.indnumbEquiv
  choose g hg_nzd hg_span using hW_cars.nonzerodiv
  refine ⟨W.cov, fun i γ ↦ g (eIdx.symm i) γ,
    fun i γ ↦ hg_nzd _ γ, fun i γ ↦ ?_⟩
  have hid := preClos_ideal_eq_of_rel_of_ringHom he (eIdx.symm i) γ γ
    (𝟙 (W.cov.X γ)) (𝟙 (W.cov.X γ)) (by simp [M, pullbackLocToPreClos])
  change (W.ideal (eIdx.symm i) γ).map (CommRingCat.Hom.hom (𝟙 (W.cov.X γ))) =
    ((L (eIdx (eIdx.symm i))).map (φ γ).hom).map
      (CommRingCat.Hom.hom (𝟙 (W.cov.X γ))) at hid
  rw [eIdx.apply_symm_apply, hg_span, CommRingCat.hom_id, Ideal.map_id, Ideal.map_id] at hid
  exact hid.symm

/-- Characterization of when the pullback of `locToClos A L` to a `Spec A`-scheme `T` is
Cartier. -/
theorem isCars_pullback_locToClos_iff {A : CommRingCat.{u}} {ι : Type w}
    (L : ι → Ideal A) {T : Scheme.{u}} [T.Over (Spec A)] :
    IsCars (pullbackClos (T ↘ Spec A) (locToClos A L)) ↔
      ∃ (𝓤 : Scheme.AffineOpenCover.{u} T)
        (z : ι → ∀ γ : 𝓤.I₀, 𝓤.X γ),
        (∀ i γ, z i γ ∈ nonZeroDivisors (𝓤.X γ)) ∧
        ∀ i γ,
          (L i).map (Spec.preimage (𝓤.f γ ≫ T ↘ Spec A)).hom = Ideal.span {z i γ} :=
  ⟨exists_cover_nzd_of_isCars_pullback_locToClos L,
    fun ⟨𝓤, z, hz_nzd, hz_span⟩ ↦
      isCars_pullback_locToClos_of_nzd_preimage L 𝓤 z hz_nzd hz_span⟩

end Papers.arxiv_2609_28489

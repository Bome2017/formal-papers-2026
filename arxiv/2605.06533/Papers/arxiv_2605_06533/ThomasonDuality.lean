module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kozicki, Alex Kavvos, "Relational
   Dualities and Bisimulation", arXiv:2605.06533, https://arxiv.org/abs/2605.06533. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06533.RelationalTarski

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Kripke Frames, CABAOs, and Thomason Duality

This module formalizes the first part of Section 5 of Piotr Kozicki and Alex Kavvos, *Relational
Dualities and Bisimulation* (`arXiv:2605.06533`, `main.tex:930-1033`): Kripke frames, modal
operators `frameDiamond` (`◆`) and `frameBox` (`□`), open morphisms, CABAOs, Weak Thomason
duality, and Thomason duality.

## Main definitions

- `Papers.arxiv_2605_06533.KripkeFrm`: the category `Frm` of Kripke frames and transition-
  preserving morphisms (`main.tex:937-945`).
- `Papers.arxiv_2605_06533.frameDiamond` and `frameBox`: the adjoint modal operators
  `◆_R ⊣ □_R` on `Set X` (`SetRel.image R` and `SetRel.core R`, `main.tex:946-975`).
- `Papers.arxiv_2605_06533.CABAOObj`: a complete atomic Boolean algebra equipped with a
  meet-preserving operator `box : sInfHom carrier carrier` and its left adjoint `diamond`.
- `Papers.arxiv_2605_06533.CABAOW`: the category `CABAO⁻` of CABAOs and weakly box-preserving
  CABA morphisms (`main.tex:992-1003`).
- `Papers.arxiv_2605_06533.IsOpenFrameHom` and `FrmOpen`: open morphisms of Kripke frames and
  the wide subcategory `Frm_open` (`main.tex:1016-1022`).
- `Papers.arxiv_2605_06533.CABAO`: the wide subcategory of CABAOs with box-preserving CABA
  morphisms (`main.tex:1024-1027`).

## Main results

- `Papers.arxiv_2605_06533.isFrameHom_iff_preimage_box_le`: frame morphisms correspond to
  `f⁻¹ ∘ □_S ⊆ □_R ∘ f⁻¹` (`lemma:frm-morphism-box`, `main.tex:978-982`).
- `Papers.arxiv_2605_06533.weakThomasonDuality`: Weak Thomason duality
  `KripkeFrm.{u}ᵒᵖ ≌ CABAOW.{u}` (`theorem:thomason`, `main.tex:1005-1008`).
- `Papers.arxiv_2605_06533.isOpenFrameHom_iff_preimage_box_eq`: open frame morphisms correspond
  to `f⁻¹ ∘ □_S = □_R ∘ f⁻¹` (`main.tex:1023-1024`).
- `Papers.arxiv_2605_06533.thomasonDuality`: Thomason duality `FrmOpen.{u}ᵒᵖ ≌ CABAO.{u}`
  (`theorem:open-thomason`, `main.tex:1029-1032`).
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory Opposite
open scoped SetRel

universe u v w

/-! ## Kripke Frames and Modal Operators on Powersets -/

/-- A Kripke frame `(X, R)` (transition system), consisting of a carrier type `X` and a transition
relation `R : SetRel X X` (`main.tex:937-940`). -/
@[ext]
structure KripkeFrm : Type (u + 1) where
  /-- Construct a Kripke frame from a carrier type and transition relation. -/
  of ::
  /-- The type of worlds / states. -/
  carrier : Type u
  /-- The transition relation on `carrier`. -/
  rel : SetRel carrier carrier

instance : CoeSort KripkeFrm.{u} (Type u) :=
  ⟨KripkeFrm.carrier⟩

/-- A function `f : X → Y` is a morphism of Kripke frames `(X, R) → (Y, S)` when it preserves
transitions: `x₁ ~[R] x₂ → f x₁ ~[S] f x₂` (`main.tex:941-943`). -/
def IsFrameHom {X : Type u} {Y : Type v} (R : SetRel X X) (S : SetRel Y Y) (f : X → Y) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄, x₁ ~[R] x₂ → f x₁ ~[S] f x₂

theorem isFrameHom_of_forall {X : Type u} {Y : Type v} {R : SetRel X X} {S : SetRel Y Y}
    {f : X → Y} (h : ∀ ⦃x₁ x₂ : X⦄, x₁ ~[R] x₂ → f x₁ ~[S] f x₂) :
    IsFrameHom R S f :=
  h

theorem IsFrameHom.apply {X : Type u} {Y : Type v} {R : SetRel X X} {S : SetRel Y Y}
    {f : X → Y} (hf : IsFrameHom R S f) {x₁ x₂ : X} (h : x₁ ~[R] x₂) :
    f x₁ ~[S] f x₂ :=
  hf h

theorem isFrameHom_id {X : Type u} (R : SetRel X X) : IsFrameHom R R id :=
  fun _ _ h ↦ h

theorem IsFrameHom.comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X X} {S : SetRel Y Y} {T : SetRel Z Z}
    {f : X → Y} {g : Y → Z} (hf : IsFrameHom R S f) (hg : IsFrameHom S T g) :
    IsFrameHom R T (g ∘ f) :=
  fun _ _ h ↦ hg (hf h)

/-- **Definition (`main.tex:1016-1020`)**: A morphism of Kripke frames `f : (X, R) → (Y, S)` is
*open* (a bounded morphism / p-morphism) iff it preserves transitions and whenever `f x ~[S] y'`,
there exists `x'` with `x ~[R] x'` and `f x' = y'`. -/
structure IsOpenFrameHom {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (f : X → Y) : Prop where
  /-- `f` preserves transitions. -/
  map_rel : IsFrameHom R S f
  /-- Back condition: transitions from `f x` lift to transitions from `x`. -/
  open_lift : ∀ ⦃x : X⦄ ⦃y' : Y⦄, f x ~[S] y' → ∃ x' : X, x ~[R] x' ∧ f x' = y'

theorem isOpenFrameHom_id {X : Type u} (R : SetRel X X) : IsOpenFrameHom R R id where
  map_rel := isFrameHom_id R
  open_lift _ y' h := ⟨y', h, rfl⟩

theorem IsOpenFrameHom.comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X X} {S : SetRel Y Y} {T : SetRel Z Z}
    {f : X → Y} {g : Y → Z} (hf : IsOpenFrameHom R S f) (hg : IsOpenFrameHom S T g) :
    IsOpenFrameHom R T (g ∘ f) where
  map_rel := hf.map_rel.comp hg.map_rel
  open_lift x z' h := by
    obtain ⟨y', hy', hgy'⟩ := hg.open_lift h
    obtain ⟨x', hx', hfx'⟩ := hf.open_lift hy'
    exact ⟨x', hx', by simp [hfx', hgy']⟩

namespace KripkeFrm

/-- Morphisms in `KripkeFrm` are transition-preserving functions (`main.tex:941-944`). -/
@[ext]
structure Hom (F G : KripkeFrm.{u}) : Type u where
  /-- The underlying function on worlds. -/
  toFun : F → G
  /-- Proof that `toFun` preserves transitions. -/
  map_rel : IsFrameHom F.rel G.rel toFun

instance : Category.{u} KripkeFrm.{u} where
  Hom := Hom
  id F := ⟨id, isFrameHom_id F.rel⟩
  comp f g := ⟨g.toFun ∘ f.toFun, f.map_rel.comp g.map_rel⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[ext]
lemma hom_ext {F G : KripkeFrm.{u}} {f g : F ⟶ G} (h : ∀ x : F, f.toFun x = g.toFun x) :
    f = g :=
  Hom.ext (funext h)

@[simp]
lemma id_toFun (F : KripkeFrm.{u}) : (𝟙 F : F ⟶ F).toFun = id :=
  rfl

@[simp]
lemma comp_toFun {F G H : KripkeFrm.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- Construct an isomorphism in `KripkeFrm` from a transition-preserving/reflecting bijection. -/
@[expose]
def isoOfEquiv {F G : KripkeFrm.{u}} (e : F ≃ G)
    (hrel : ∀ x y : F, x ~[F.rel] y ↔ e x ~[G.rel] e y) : F ≅ G where
  hom := ⟨e, isFrameHom_of_forall fun x y h ↦ (hrel x y).mp h⟩
  inv := ⟨e.symm, isFrameHom_of_forall fun x y h ↦
    (hrel (e.symm x) (e.symm y)).mpr (by simpa using h)⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

end KripkeFrm

/-- The wide subcategory `Frm_open` of Kripke frames and open morphisms (`main.tex:1022`). -/
@[ext]
structure FrmOpen : Type (u + 1) where
  /-- Construct an object of `FrmOpen` from a Kripke frame. -/
  of ::
  /-- The underlying Kripke frame. -/
  toKripkeFrm : KripkeFrm.{u}

namespace FrmOpen

instance : CoeSort FrmOpen.{u} (Type u) :=
  ⟨fun F ↦ F.toKripkeFrm.carrier⟩

/-- Morphisms in `FrmOpen` are open morphisms of Kripke frames. -/
@[ext]
structure Hom (F G : FrmOpen.{u}) : Type u where
  /-- The underlying function on worlds. -/
  toFun : F → G
  /-- Proof that `toFun` is an open frame morphism. -/
  isOpen : IsOpenFrameHom F.toKripkeFrm.rel G.toKripkeFrm.rel toFun

instance : Category.{u} FrmOpen.{u} where
  Hom := Hom
  id F := ⟨id, isOpenFrameHom_id F.toKripkeFrm.rel⟩
  comp f g := ⟨g.toFun ∘ f.toFun, f.isOpen.comp g.isOpen⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[ext]
lemma hom_ext {F G : FrmOpen.{u}} {f g : F ⟶ G} (h : ∀ x : F, f.toFun x = g.toFun x) :
    f = g :=
  Hom.ext (funext h)

@[simp]
lemma id_toFun (F : FrmOpen.{u}) : (𝟙 F : F ⟶ F).toFun = id :=
  rfl

@[simp]
lemma comp_toFun {F G H : FrmOpen.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- Construct an isomorphism in `FrmOpen` from a transition-preserving and reflecting bijection. -/
@[expose]
def isoOfEquiv {F G : FrmOpen.{u}} (e : F ≃ G)
    (hrel : ∀ x y : F, x ~[F.toKripkeFrm.rel] y ↔ e x ~[G.toKripkeFrm.rel] e y) : F ≅ G where
  hom :=
    ⟨e,
      { map_rel := isFrameHom_of_forall fun x y h ↦ (hrel x y).mp h
        open_lift := fun x y' h ↦
          ⟨e.symm y', (hrel x (e.symm y')).mpr (by simpa using h), e.apply_symm_apply y'⟩ }⟩
  inv :=
    ⟨e.symm,
      { map_rel := isFrameHom_of_forall fun x y h ↦
          (hrel (e.symm x) (e.symm y)).mpr (by simpa using h)
        open_lift := fun x y' h ↦
          ⟨e y', by simpa using (hrel (e.symm x) y').mp h, e.symm_apply_apply y'⟩ }⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

end FrmOpen

section PowersetModalOperators

variable {X : Type u} {Y : Type v}

/-- The past-diamond / forward-image modal operator `◆_R(A) = {w | ∃ v ∈ A, v ~[R] w}` on `Set X`
(`main.tex:969`), directly reusing `SetRel.image`. -/
abbrev frameDiamond (R : SetRel X X) : Set X → Set X :=
  SetRel.image R

/-- The modal box / core operator `□_R(A) = {w | ∀ v, w ~[R] v → v ∈ A}` on `Set X`
(`main.tex:971`), directly reusing `SetRel.core`. -/
abbrev frameBox (R : SetRel X X) : Set X → Set X :=
  SetRel.core R

/-- The adjunction `◆_R ⊣ □_R` (`main.tex:963-965`), directly from `SetRel.image_core_gc`. -/
theorem frameDiamond_box_gc (R : SetRel X X) :
    GaloisConnection (frameDiamond R) (frameBox R) :=
  SetRel.image_core_gc

/-- `◆_R` as a join-preserving map `sSupHom (Set X) (Set X)`. -/
@[expose]
def frameDiamondHom (R : SetRel X X) : sSupHom (Set X) (Set X) where
  toFun := frameDiamond R
  map_sSup' _ := (frameDiamond_box_gc R).l_sSup_eq_sSup_image

/-- `□_R` as a meet-preserving map `sInfHom (Set X) (Set X)`. -/
@[expose]
def frameBoxHom (R : SetRel X X) : sInfHom (Set X) (Set X) where
  toFun := frameBox R
  map_sInf' _ := (frameDiamond_box_gc R).u_sInf_eq_sInf_image

@[simp]
theorem frameBoxHom_apply (R : SetRel X X) (A : Set X) :
    frameBoxHom R A = frameBox R A :=
  rfl

@[simp]
theorem frameDiamondHom_apply (R : SetRel X X) (A : Set X) :
    frameDiamondHom R A = frameDiamond R A :=
  rfl

/-- `◆_R` is the left adjoint of `frameBoxHom R`. -/
theorem leftAdjoint_frameBoxHom (R : SetRel X X) (A : Set X) :
    leftAdjointOfSInfHom (frameBoxHom R) A = frameDiamond R A :=
  (galoisConnection_leftAdjointOfSInfHom (frameBoxHom R)).l_unique
    (frameDiamond_box_gc R) fun _ ↦ rfl

/-- Action of `◆_R` on singletons: `◆_R({x}) = {w | x ~[R] w}` (`main.tex:946-961`). -/
theorem frameDiamond_singleton (R : SetRel X X) (x : X) :
    frameDiamond R {x} = {w : X | x ~[R] w} := by
  ext w
  simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]

/-- Universal property of `◆_R` (`main.tex:946-961`): `frameDiamondHom R` is the unique `sSupHom`
sending `{x}` to `{w | x ~[R] w}`. -/
theorem frameDiamondHom_unique (R : SetRel X X) (h : sSupHom (Set X) (Set X))
    (hsing : ∀ x : X, h {x} = {w : X | x ~[R] w}) :
    h = frameDiamondHom R := by
  ext A w
  have hA : A = sSup ((fun x ↦ ({x} : Set X)) '' A) := by
    ext x
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image]
    constructor
    · intro hx; exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      exact (Set.mem_singleton_iff.mp hxa).symm ▸ ha
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  rw [map_sSup, map_sSup]
  simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hxA, rfl⟩, rfl⟩, hw⟩
    rw [hsing x] at hw
    refine ⟨frameDiamondHom R {x}, ⟨{x}, ⟨x, hxA, rfl⟩, rfl⟩, ?_⟩
    rw [frameDiamondHom_apply, frameDiamond_singleton]
    exact hw
  · rintro ⟨_, ⟨_, ⟨x, hxA, rfl⟩, rfl⟩, hw⟩
    rw [frameDiamondHom_apply, frameDiamond_singleton] at hw
    refine ⟨h {x}, ⟨{x}, ⟨x, hxA, rfl⟩, rfl⟩, ?_⟩
    rw [hsing x]
    exact hw

/-- **Lemma (`lemma:frm-morphism-box`, `main.tex:978-982`)**: A function `f : X → Y` is a morphism
of Kripke frames `(X, R) → (Y, S)` iff `f⁻¹ ∘ □_S ⊆ □_R ∘ f⁻¹`. -/
theorem isFrameHom_iff_preimage_box_le (R : SetRel X X) (S : SetRel Y Y) (f : X → Y) :
    IsFrameHom R S f ↔ ∀ A : Set Y, f ⁻¹' frameBox S A ⊆ frameBox R (f ⁻¹' A) := by
  constructor
  · intro hf A x hx x' hxx'
    exact hx (hf hxx')
  · intro h x₁ x₂ hx
    let A : Set Y := {y : Y | f x₁ ~[S] y}
    have hx₁ : x₁ ∈ f ⁻¹' frameBox S A := fun _ hy ↦ hy
    exact h A hx₁ hx

/-- Open-map characterization (`main.tex:1023-1024`): A function `f : X → Y` is an open morphism of
Kripke frames `(X, R) → (Y, S)` iff `f⁻¹ ∘ □_S = □_R ∘ f⁻¹`. -/
theorem isOpenFrameHom_iff_preimage_box_eq (R : SetRel X X) (S : SetRel Y Y) (f : X → Y) :
    IsOpenFrameHom R S f ↔ ∀ A : Set Y, f ⁻¹' frameBox S A = frameBox R (f ⁻¹' A) := by
  constructor
  · intro hf A
    refine Set.Subset.antisymm ((isFrameHom_iff_preimage_box_le R S f).mp hf.map_rel A) ?_
    intro x hx y' hfy'
    obtain ⟨x', hxx', hfx'⟩ := hf.open_lift hfy'
    exact hfx' ▸ hx hxx'
  · intro h
    refine ⟨(isFrameHom_iff_preimage_box_le R S f).mpr (fun A ↦ (h A).subset), ?_⟩
    intro x y' hfy'
    by_contra hno
    push Not at hno
    let A : Set Y := ({y'} : Set Y)ᶜ
    have hx : x ∈ frameBox R (f ⁻¹' A) := fun x' hxx' hfx' ↦ hno x' hxx' hfx'
    rw [← h A] at hx
    exact hx hfy' rfl

end PowersetModalOperators

/-! ## CABAOs and Their Atom Kripke Frames -/

/-- A complete atomic Boolean algebra equipped with a meet-preserving modal operator `box`
(`main.tex:984-997`). Its left adjoint `diamond` is uniquely determined by the Adjoint Functor
Theorem. -/
structure CABAOObj : Type (u + 1) where
  /-- Construct a CABAO object from a CABA carrier and a meet-preserving `box` operator. -/
  of ::
  /-- The underlying CABA carrier type. -/
  carrier : Type u
  /-- The complete atomic Boolean algebra structure on `carrier`. -/
  [str : CompleteAtomicBooleanAlgebra carrier]
  /-- The meet-preserving modal operator `□`. -/
  box : sInfHom carrier carrier

namespace CABAOObj

instance : CoeSort CABAOObj.{u} (Type u) :=
  ⟨CABAOObj.carrier⟩

instance (B : CABAOObj.{u}) : CompleteAtomicBooleanAlgebra B.carrier :=
  B.str

/-- The join-preserving modal operator `◆` left adjoint to `box`. -/
noncomputable def diamond (B : CABAOObj.{u}) : B → B :=
  leftAdjointOfSInfHom B.box

/-- The adjunction `◆_B ⊣ □_B` (`main.tex:984-990`). -/
theorem diamond_box_gc (B : CABAOObj.{u}) : GaloisConnection B.diamond B.box :=
  galoisConnection_leftAdjointOfSInfHom B.box

/-- `◆_B` is monotone. -/
theorem diamond_mono (B : CABAOObj.{u}) : Monotone B.diamond :=
  B.diamond_box_gc.monotone_l

/-- `□_B` is monotone. -/
theorem box_mono (B : CABAOObj.{u}) : Monotone B.box :=
  B.diamond_box_gc.monotone_u

/-- `◆_B` preserves arbitrary suprema. -/
theorem diamond_sSup (B : CABAOObj.{u}) (s : Set B) :
    B.diamond (sSup s) = sSup (B.diamond '' s) :=
  B.diamond_box_gc.l_sSup_eq_sSup_image

/-- The CABAO object `(P(X), □_R)` associated to a Kripke frame `(X, R)`. -/
@[expose]
def ofKripkeFrm (F : KripkeFrm.{u}) : CABAOObj.{u} :=
  CABAOObj.of (Set F) (frameBoxHom F.rel)

@[simp]
theorem ofKripkeFrm_box (F : KripkeFrm.{u}) (A : Set F) :
    (ofKripkeFrm F).box A = frameBox F.rel A :=
  rfl

@[simp]
theorem ofKripkeFrm_diamond (F : KripkeFrm.{u}) (A : Set F) :
    (ofKripkeFrm F).diamond A = frameDiamond F.rel A :=
  leftAdjoint_frameBoxHom F.rel A

/-- The canonical transition relation on `AtomType B` induced by a CABAO `B`:
`a ~[atomRel B] b ↔ b ≤ ◆_B(a)`. -/
def atomRel (B : CABAOObj.{u}) : SetRel (AtomType B) (AtomType B) :=
  {p : AtomType B × AtomType B | p.2.1 ≤ B.diamond p.1.1}

theorem mem_atomRel (B : CABAOObj.{u}) (a b : AtomType B) :
    a ~[B.atomRel] b ↔ b.1 ≤ B.diamond a.1 :=
  Iff.rfl

/-- The Kripke frame `(At(B), atomRel B)` associated to a CABAO `B`. -/
@[expose]
def atomFrame (B : CABAOObj.{u}) : KripkeFrm.{u} :=
  KripkeFrm.of (AtomType B) B.atomRel

/-- On `(P(X), □_R)`, `setAtomEquiv X` preserves and reflects the transition relation. -/
theorem setAtomEquiv_rel_iff (F : KripkeFrm.{u}) (x y : F) :
    x ~[F.rel] y ↔
      (setAtomEquiv F x : AtomType (ofKripkeFrm F)) ~[(ofKripkeFrm F).atomRel]
        (setAtomEquiv F y : AtomType (ofKripkeFrm F)) := by
  change x ~[F.rel] y ↔ (setAtomEquiv F y).1 ≤ (ofKripkeFrm F).diamond (setAtomEquiv F x).1
  rw [setAtomEquiv_apply_val, setAtomEquiv_apply_val, ofKripkeFrm_diamond, frameDiamond_singleton]
  simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq]

/-- `CompleteAtomicBooleanAlgebra.toSetOfIsAtom` intertwines `B.diamond` with
`frameDiamond B.atomRel`. -/
theorem toSetOfIsAtom_diamond (B : CABAOObj.{u}) (x : B) :
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom (B.diamond x) =
      frameDiamond B.atomRel (CompleteAtomicBooleanAlgebra.toSetOfIsAtom x) := by
  ext ⟨b, hb⟩
  change b ≤ B.diamond x ↔ ∃ a : AtomType B, a.1 ≤ x ∧ b ≤ B.diamond a.1
  have hx : x = sSup {a : B | IsAtom a ∧ a ≤ x} := (sSup_atoms_le_eq x).symm
  have hdx : B.diamond x = sSup (B.diamond '' {a : B | IsAtom a ∧ a ≤ x}) := by
    conv_lhs => rw [hx]
    exact B.diamond_sSup _
  rw [hdx, hb.le_sSup]
  constructor
  · rintro ⟨_, ⟨a, ⟨ha, hax⟩, rfl⟩, hba⟩
    exact ⟨⟨a, ha⟩, hax, hba⟩
  · rintro ⟨⟨a, ha⟩, hax, hba⟩
    exact ⟨B.diamond a, ⟨a, ⟨ha, hax⟩, rfl⟩, hba⟩

/-- `CompleteAtomicBooleanAlgebra.toSetOfIsAtom` intertwines `B.box` with
`frameBox B.atomRel`. -/
theorem toSetOfIsAtom_box (B : CABAOObj.{u}) (x : B) :
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom (B.box x) =
      frameBox B.atomRel (CompleteAtomicBooleanAlgebra.toSetOfIsAtom x) := by
  ext ⟨a, ha⟩
  change a ≤ B.box x ↔ ∀ b : AtomType B, b.1 ≤ B.diamond a → b.1 ≤ x
  rw [← B.diamond_box_gc.le_iff_le]
  constructor
  · intro h b hba
    exact hba.trans h
  · intro h
    rw [BooleanAlgebra.le_iff_atom_le_imp]
    intro b hb hba
    exact h ⟨b, hb⟩ hba

/-- Join-side intertwining of `frameDiamond B.atomRel` and `B.diamond`. -/
theorem sSup_frameDiamond_atomRel (B : CABAOObj.{u}) (X : Set (AtomType B)) :
    sSup (Subtype.val '' frameDiamond B.atomRel X) = B.diamond (sSup (Subtype.val '' X)) := by
  apply CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective
  rw [toSetOfIsAtom_diamond]
  have h1 : CompleteAtomicBooleanAlgebra.toSetOfIsAtom (sSup (Subtype.val '' X)) = X :=
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom.apply_symm_apply X
  have h2 : CompleteAtomicBooleanAlgebra.toSetOfIsAtom
      (sSup (Subtype.val '' frameDiamond B.atomRel X)) = frameDiamond B.atomRel X :=
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom.apply_symm_apply _
  rw [h1, h2]

/-- Join-side intertwining of `frameBox B.atomRel` and `B.box`. -/
theorem sSup_frameBox_atomRel (B : CABAOObj.{u}) (X : Set (AtomType B)) :
    sSup (Subtype.val '' frameBox B.atomRel X) = B.box (sSup (Subtype.val '' X)) := by
  apply CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective
  rw [toSetOfIsAtom_box]
  have h1 : CompleteAtomicBooleanAlgebra.toSetOfIsAtom (sSup (Subtype.val '' X)) = X :=
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom.apply_symm_apply X
  have h2 : CompleteAtomicBooleanAlgebra.toSetOfIsAtom
      (sSup (Subtype.val '' frameBox B.atomRel X)) = frameBox B.atomRel X :=
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom.apply_symm_apply _
  rw [h1, h2]

/-- Mate correspondence for weak box preservation:
`f* ∘ □_B ≤ □_{B'} ∘ f*` iff `f_! ∘ ◆_{B'} ≤ ◆_B ∘ f_!`. -/
theorem mate_box_le_iff_diamond_le {B B' : CABAOObj.{u}} (f : CompleteLatticeHom B B') :
    (∀ x : B, f (B.box x) ≤ B'.box (f x)) ↔
      (∀ y : B', leftAdjointOfSInfHom f.tosInfHom (B'.diamond y) ≤
        B.diamond (leftAdjointOfSInfHom f.tosInfHom y)) := by
  have hgc : GaloisConnection (leftAdjointOfSInfHom f.tosInfHom) f :=
    galoisConnection_leftAdjointOfSInfHom f.tosInfHom
  constructor
  · intro h y
    rw [hgc.le_iff_le, B'.diamond_box_gc.le_iff_le]
    have hy : y ≤ f (leftAdjointOfSInfHom f.tosInfHom y) := hgc.le_u_l y
    have h1 : y ≤ f (B.box (B.diamond (leftAdjointOfSInfHom f.tosInfHom y))) :=
      hy.trans (OrderHomClass.mono f (B.diamond_box_gc.le_u_l _))
    exact h1.trans (h _)
  · intro h x
    rw [← B'.diamond_box_gc.le_iff_le, ← hgc.le_iff_le]
    calc leftAdjointOfSInfHom f.tosInfHom (B'.diamond (f (B.box x)))
        ≤ B.diamond (leftAdjointOfSInfHom f.tosInfHom (f (B.box x))) := h _
      _ ≤ B.diamond (B.box x) := B.diamond_mono (hgc.l_u_le _)
      _ ≤ x := B.diamond_box_gc.l_u_le x

/-- Mate correspondence for strict box preservation:
`f* ∘ □_B = □_{B'} ∘ f*` iff `f_! ∘ ◆_{B'} = ◆_B ∘ f_!`. -/
theorem mate_box_eq_iff_diamond_eq {B B' : CABAOObj.{u}} (f : CompleteLatticeHom B B') :
    (∀ x : B, f (B.box x) = B'.box (f x)) ↔
      (∀ y : B', leftAdjointOfSInfHom f.tosInfHom (B'.diamond y) =
        B.diamond (leftAdjointOfSInfHom f.tosInfHom y)) := by
  have hgc : GaloisConnection (leftAdjointOfSInfHom f.tosInfHom) f :=
    galoisConnection_leftAdjointOfSInfHom f.tosInfHom
  constructor
  · intro h y
    apply le_antisymm
    · exact (mate_box_le_iff_diamond_le f).mp (fun x ↦ (h x).le) y
    · rw [B.diamond_box_gc.le_iff_le, hgc.le_iff_le, h, ← B'.diamond_box_gc.le_iff_le]
      exact hgc.le_u_l (B'.diamond y)
  · intro h x
    apply le_antisymm
    · exact (mate_box_le_iff_diamond_le f).mpr (fun y ↦ (h y).le) x
    · rw [BooleanAlgebra.le_iff_atom_le_imp]
      intro a _ hle
      rw [← hgc.le_iff_le, ← B.diamond_box_gc.le_iff_le, ← h a, hgc.le_iff_le,
        B'.diamond_box_gc.le_iff_le]
      exact hle

end CABAOObj

/-! ## Category `CABAOW` and Weak Thomason Duality -/

/-- The category `CABAO⁻` (`CABAOW`) of CABAOs and weakly box-preserving complete Boolean
homomorphisms (`main.tex:992-1003`). -/
@[ext]
structure CABAOW : Type (u + 1) where
  /-- Construct an object of `CABAOW` from a `CABAOObj`. -/
  of ::
  /-- The underlying CABAO object. -/
  toObj : CABAOObj.{u}

namespace CABAOW

instance : CoeSort CABAOW.{u} (Type u) :=
  ⟨fun B ↦ B.toObj.carrier⟩

instance (B : CABAOW.{u}) : CompleteAtomicBooleanAlgebra B :=
  B.toObj.str

/-- Morphisms in `CABAOW` are `CompleteLatticeHom`s satisfying `f (□ x) ≤ □ (f x)`. -/
@[ext]
structure Hom (B B' : CABAOW.{u}) : Type u where
  /-- The underlying complete lattice homomorphism. -/
  hom : CompleteLatticeHom B B'
  /-- Weak box preservation: `f* ∘ □_B ≤ □_{B'} ∘ f*`. -/
  map_box_le : ∀ x : B, hom (B.toObj.box x) ≤ B'.toObj.box (hom x)

instance : Category.{u} CABAOW.{u} where
  Hom := Hom
  id B := ⟨CompleteLatticeHom.id B, fun _ ↦ le_rfl⟩
  comp f g :=
    ⟨g.hom.comp f.hom, fun x ↦
      (OrderHomClass.mono g.hom (f.map_box_le x)).trans (g.map_box_le (f.hom x))⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[ext]
lemma hom_ext {B B' : CABAOW.{u}} {f g : B ⟶ B'} (h : ∀ x : B, f.hom x = g.hom x) : f = g :=
  Hom.ext (CompleteLatticeHom.ext h)

@[simp]
lemma hom_id (B : CABAOW.{u}) : (𝟙 B : B ⟶ B).hom = CompleteLatticeHom.id B :=
  rfl

@[simp]
lemma hom_comp {B B' B'' : CABAOW.{u}} (f : B ⟶ B') (g : B' ⟶ B'') :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Construct an isomorphism in `CABAOW` from an order isomorphism commuting with `box`. -/
@[expose]
def isoOfOrderIso {B B' : CABAOW.{u}} (e : B ≃o B')
    (hbox : ∀ x : B, e (B.toObj.box x) = B'.toObj.box (e x)) : B ≅ B' where
  hom := ⟨CompleteLatticeHom.OrderIso.toCompleteLatticeHom e, fun x ↦ (hbox x).le⟩
  inv :=
    ⟨CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.symm, fun y ↦ by
      have h : e (B.toObj.box (e.symm y)) = B'.toObj.box y := by
        rw [hbox, e.apply_symm_apply]
      have h' : B.toObj.box (e.symm y) = e.symm (B'.toObj.box y) := by
        rw [← h, e.symm_apply_apply]
      exact h'.ge⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

end CABAOW

/-- The powerset functor `P : KripkeFrm.{u}ᵒᵖ ⥤ CABAOW.{u}` for Weak Thomason duality. -/
@[expose]
def frmPowersetFunctor : KripkeFrm.{u}ᵒᵖ ⥤ CABAOW.{u} where
  obj F := CABAOW.of (CABAOObj.ofKripkeFrm F.unop)
  map f :=
    ⟨CompleteLatticeHom.setPreimage f.unop.toFun,
      (isFrameHom_iff_preimage_box_le _ _ _).mp f.unop.map_rel⟩
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

/-- Helper showing that the left adjoint of a `CABAOW` morphism restricts to a frame morphism on
atoms. -/
theorem cabaow_leftAdjoint_isFrameHom {B B' : CABAOW.{u}} (f : B ⟶ B') :
    IsFrameHom B'.toObj.atomRel B.toObj.atomRel
      (fun a : AtomType B' ↦
        (⟨leftAdjointOfSInfHom f.hom.tosInfHom a.1, leftAdjoint_isAtom f.hom a.2⟩ : AtomType B)) :=
  fun a b hab ↦ by
    change leftAdjointOfSInfHom f.hom.tosInfHom b.1 ≤
      B.toObj.diamond (leftAdjointOfSInfHom f.hom.tosInfHom a.1)
    have hmate := (CABAOObj.mate_box_le_iff_diamond_le f.hom).mp f.map_box_le
    exact (leftAdjointOfSInfHom_mono f.hom.tosInfHom hab).trans (hmate a.1)

/-- The atoms functor `At : CABAOW.{u} ⥤ KripkeFrm.{u}ᵒᵖ` for Weak Thomason duality. -/
@[expose]
noncomputable def cabaowAtomsFunctor : CABAOW.{u} ⥤ KripkeFrm.{u}ᵒᵖ where
  obj B := op B.toObj.atomFrame
  map f :=
    op ⟨fun a ↦ ⟨leftAdjointOfSInfHom f.hom.tosInfHom a.1, leftAdjoint_isAtom f.hom a.2⟩,
      cabaow_leftAdjoint_isFrameHom f⟩
  map_id B := by
    apply Quiver.Hom.unop_inj
    ext a
    apply Subtype.ext
    exact leftAdjointOfSInfHom_id a.1
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext a
    apply Subtype.ext
    exact leftAdjointOfSInfHom_comp g.hom.tosInfHom f.hom.tosInfHom a.1

/-- Unit isomorphism for Weak Thomason duality. -/
noncomputable def weakThomasonUnitIso :
    𝟭 KripkeFrm.{u}ᵒᵖ ≅ frmPowersetFunctor.{u} ⋙ cabaowAtomsFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦ (KripkeFrm.isoOfEquiv (setAtomEquiv F.unop)
      (CABAOObj.setAtomEquiv_rel_iff F.unop)).symm.op)
    (fun {F G} f ↦ by
      apply Quiver.Hom.unop_inj
      ext a
      obtain ⟨y, hy⟩ := Set.isAtom_iff.mp a.prop
      have ha : a = setAtomEquiv G.unop y := by
        apply Subtype.ext
        rw [setAtomEquiv_apply_val]
        exact hy
      rw [ha]
      change f.unop.toFun ((setAtomEquiv G.unop).symm (setAtomEquiv G.unop y)) =
        (setAtomEquiv F.unop).symm
          ⟨leftAdjointOfSInfHom (CompleteLatticeHom.setPreimage f.unop.toFun).tosInfHom
              (setAtomEquiv G.unop y).1,
            leftAdjoint_isAtom (CompleteLatticeHom.setPreimage f.unop.toFun)
              (setAtomEquiv G.unop y).2⟩
      rw [Equiv.symm_apply_apply]
      symm
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      dsimp only
      rw [setAtomEquiv_apply_val, setAtomEquiv_apply_val, leftAdjoint_setPreimage_eq_image,
        Set.image_singleton])

/-- Counit isomorphism for Weak Thomason duality. -/
noncomputable def weakThomasonCounitIso :
    cabaowAtomsFunctor.{u} ⋙ frmPowersetFunctor.{u} ≅ 𝟭 CABAOW.{u} :=
  NatIso.ofComponents
    (fun B ↦ CABAOW.isoOfOrderIso CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm (fun s ↦ by
      let s₀ : Set (AtomType B) := s
      apply CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective
      change CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm (frameBox B.toObj.atomRel s₀)) =
        CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (B.toObj.box (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀))
      rw [CABAOObj.toSetOfIsAtom_box, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]))
    (fun {B B'} f ↦ by
      ext s
      refine CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective ?_
      ext ⟨a', ha'⟩
      let s₀ : Set (AtomType B) := s
      let s' : Set (AtomType B') := ((cabaowAtomsFunctor ⋙ frmPowersetFunctor).map f).hom s
      have hgc : GaloisConnection (leftAdjointOfSInfHom f.hom.tosInfHom) f.hom :=
        galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom
      change ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s') ↔
        ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀))
      rw [OrderIso.apply_symm_apply]
      change (⟨leftAdjointOfSInfHom f.hom.tosInfHom a',
          leftAdjoint_isAtom f.hom ha'⟩ : AtomType B) ∈ s₀ ↔
        a' ≤ f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀)
      rw [← hgc.le_iff_le]
      have hmem :
          leftAdjointOfSInfHom f.hom.tosInfHom a' ≤
              CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀ ↔
            (⟨leftAdjointOfSInfHom f.hom.tosInfHom a',
                leftAdjoint_isAtom f.hom ha'⟩ : AtomType B) ∈
              CompleteAtomicBooleanAlgebra.toSetOfIsAtom
                (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀) :=
        Iff.rfl
      rw [hmem, OrderIso.apply_symm_apply])

/-- **Theorem (Weak Thomason duality, `theorem:thomason`, `main.tex:1005-1008`)**:
`KripkeFrm.{u}ᵒᵖ ≌ CABAOW.{u}`. -/
noncomputable def weakThomasonDuality : KripkeFrm.{u}ᵒᵖ ≌ CABAOW.{u} :=
  CategoryTheory.Equivalence.mk
    frmPowersetFunctor cabaowAtomsFunctor weakThomasonUnitIso weakThomasonCounitIso

/-! ## Category `CABAO` and Strong Thomason Duality -/

/-- The category `CABAO` of CABAOs and box-preserving complete Boolean homomorphisms
(`main.tex:1024-1027`). -/
@[ext]
structure CABAO : Type (u + 1) where
  /-- Construct an object of `CABAO` from a `CABAOObj`. -/
  of ::
  /-- The underlying CABAO object. -/
  toObj : CABAOObj.{u}

namespace CABAO

instance : CoeSort CABAO.{u} (Type u) :=
  ⟨fun B ↦ B.toObj.carrier⟩

instance (B : CABAO.{u}) : CompleteAtomicBooleanAlgebra B :=
  B.toObj.str

/-- Morphisms in `CABAO` are `CompleteLatticeHom`s strictly preserving `box`:
`f (□ x) = □ (f x)`. -/
@[ext]
structure Hom (B B' : CABAO.{u}) : Type u where
  /-- The underlying complete lattice homomorphism. -/
  hom : CompleteLatticeHom B B'
  /-- Strict box preservation: `f* ∘ □_B = □_{B'} ∘ f*`. -/
  map_box : ∀ x : B, hom (B.toObj.box x) = B'.toObj.box (hom x)

instance : Category.{u} CABAO.{u} where
  Hom := Hom
  id B := ⟨CompleteLatticeHom.id B, fun _ ↦ rfl⟩
  comp {B _ _} f g :=
    ⟨g.hom.comp f.hom, fun x ↦ by
      change g.hom (f.hom (B.toObj.box x)) = _
      rw [f.map_box, g.map_box]
      rfl⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[ext]
lemma hom_ext {B B' : CABAO.{u}} {f g : B ⟶ B'} (h : ∀ x : B, f.hom x = g.hom x) : f = g :=
  Hom.ext (CompleteLatticeHom.ext h)

@[simp]
lemma hom_id (B : CABAO.{u}) : (𝟙 B : B ⟶ B).hom = CompleteLatticeHom.id B :=
  rfl

@[simp]
lemma hom_comp {B B' B'' : CABAO.{u}} (f : B ⟶ B') (g : B' ⟶ B'') :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Forget the `box` operator of a `CABAO` object to obtain a `CABA`. -/
@[expose]
def toCABA (B : CABAO.{u}) : CABA.{u} :=
  CABA.of B

/-- Construct an isomorphism in `CABAO` from an order isomorphism commuting with `box`. -/
@[expose]
def isoOfOrderIso {B B' : CABAO.{u}} (e : B ≃o B')
    (hbox : ∀ x : B, e (B.toObj.box x) = B'.toObj.box (e x)) : B ≅ B' where
  hom := ⟨CompleteLatticeHom.OrderIso.toCompleteLatticeHom e, hbox⟩
  inv :=
    ⟨CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.symm, fun y ↦ by
      change e.symm (B'.toObj.box y) = B.toObj.box (e.symm y)
      have h : e (B.toObj.box (e.symm y)) = B'.toObj.box y := by
        rw [hbox, e.apply_symm_apply]
      rw [← h, e.symm_apply_apply]⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

end CABAO

/-- The powerset functor `P : FrmOpen.{u}ᵒᵖ ⥤ CABAO.{u}` for Thomason duality. -/
@[expose]
def frmOpenPowersetFunctor : FrmOpen.{u}ᵒᵖ ⥤ CABAO.{u} where
  obj F := CABAO.of (CABAOObj.ofKripkeFrm F.unop.toKripkeFrm)
  map f :=
    ⟨CompleteLatticeHom.setPreimage f.unop.toFun,
      (isOpenFrameHom_iff_preimage_box_eq _ _ _).mp f.unop.isOpen⟩
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

/-- Helper showing that the left adjoint of a `CABAO` morphism restricts to an open frame morphism
on atoms. -/
theorem cabao_leftAdjoint_isOpenFrameHom {B B' : CABAO.{u}} (f : B ⟶ B') :
    IsOpenFrameHom B'.toObj.atomRel B.toObj.atomRel
      (fun a : AtomType B' ↦
        (⟨leftAdjointOfSInfHom f.hom.tosInfHom a.1, leftAdjoint_isAtom f.hom a.2⟩ : AtomType B))
    where
  map_rel := fun a b hab ↦ by
    change leftAdjointOfSInfHom f.hom.tosInfHom b.1 ≤
      B.toObj.diamond (leftAdjointOfSInfHom f.hom.tosInfHom a.1)
    have hmate := (CABAOObj.mate_box_eq_iff_diamond_eq f.hom).mp f.map_box
    rw [← hmate a.1]
    exact leftAdjointOfSInfHom_mono f.hom.tosInfHom hab
  open_lift := fun a b hfb ↦ by
    have hmate := (CABAOObj.mate_box_eq_iff_diamond_eq f.hom).mp f.map_box
    have h1 : b.1 ≤ leftAdjointOfSInfHom f.hom.tosInfHom (B'.toObj.diamond a.1) := by
      rw [hmate a.1]
      exact hfb
    have hdecomp : B'.toObj.diamond a.1 =
        sSup {b' : B' | IsAtom b' ∧ b' ≤ B'.toObj.diamond a.1} :=
      (sSup_atoms_le_eq _).symm
    have hsup : leftAdjointOfSInfHom f.hom.tosInfHom (B'.toObj.diamond a.1) =
        sSup (leftAdjointOfSInfHom f.hom.tosInfHom ''
          {b' : B' | IsAtom b' ∧ b' ≤ B'.toObj.diamond a.1}) := by
      conv_lhs => rw [hdecomp]
      exact leftAdjointOfSInfHom_sSup f.hom.tosInfHom _
    rw [hsup] at h1
    obtain ⟨_, ⟨b', ⟨hb'Atom, hb'le⟩, rfl⟩, hbb'⟩ := b.2.le_sSup.mp h1
    have hEq : b.1 = leftAdjointOfSInfHom f.hom.tosInfHom b' :=
      ((leftAdjoint_isAtom f.hom hb'Atom).le_iff_eq b.2.ne_bot).mp hbb'
    exact ⟨⟨b', hb'Atom⟩, hb'le, Subtype.ext hEq.symm⟩

/-- The atoms functor `At : CABAO.{u} ⥤ FrmOpen.{u}ᵒᵖ` for Thomason duality. -/
@[expose]
noncomputable def cabaoAtomsFunctor : CABAO.{u} ⥤ FrmOpen.{u}ᵒᵖ where
  obj B := op (FrmOpen.of B.toObj.atomFrame)
  map f :=
    op ⟨fun a ↦ ⟨leftAdjointOfSInfHom f.hom.tosInfHom a.1, leftAdjoint_isAtom f.hom a.2⟩,
      cabao_leftAdjoint_isOpenFrameHom f⟩
  map_id B := by
    apply Quiver.Hom.unop_inj
    ext a
    apply Subtype.ext
    exact leftAdjointOfSInfHom_id a.1
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext a
    apply Subtype.ext
    exact leftAdjointOfSInfHom_comp g.hom.tosInfHom f.hom.tosInfHom a.1

/-- Unit isomorphism for Thomason duality. -/
noncomputable def thomasonUnitIso :
    𝟭 FrmOpen.{u}ᵒᵖ ≅ frmOpenPowersetFunctor.{u} ⋙ cabaoAtomsFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦ (FrmOpen.isoOfEquiv (setAtomEquiv F.unop.toKripkeFrm)
      (CABAOObj.setAtomEquiv_rel_iff F.unop.toKripkeFrm)).symm.op)
    (fun {F G} f ↦ by
      apply Quiver.Hom.unop_inj
      ext a
      obtain ⟨y, hy⟩ := Set.isAtom_iff.mp a.prop
      have ha : a = setAtomEquiv G.unop.toKripkeFrm y := by
        apply Subtype.ext
        rw [setAtomEquiv_apply_val]
        exact hy
      rw [ha]
      change f.unop.toFun
          ((setAtomEquiv G.unop.toKripkeFrm).symm (setAtomEquiv G.unop.toKripkeFrm y)) =
        (setAtomEquiv F.unop.toKripkeFrm).symm
          ⟨leftAdjointOfSInfHom (CompleteLatticeHom.setPreimage f.unop.toFun).tosInfHom
              (setAtomEquiv G.unop.toKripkeFrm y).1,
            leftAdjoint_isAtom (CompleteLatticeHom.setPreimage f.unop.toFun)
              (setAtomEquiv G.unop.toKripkeFrm y).2⟩
      rw [Equiv.symm_apply_apply]
      symm
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      dsimp only
      rw [setAtomEquiv_apply_val, setAtomEquiv_apply_val, leftAdjoint_setPreimage_eq_image,
        Set.image_singleton])

/-- Counit isomorphism for Thomason duality. -/
noncomputable def thomasonCounitIso :
    cabaoAtomsFunctor.{u} ⋙ frmOpenPowersetFunctor.{u} ≅ 𝟭 CABAO.{u} :=
  NatIso.ofComponents
    (fun B ↦ CABAO.isoOfOrderIso CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm (fun s ↦ by
      let s₀ : Set (AtomType B) := s
      apply CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective
      change CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm (frameBox B.toObj.atomRel s₀)) =
        CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (B.toObj.box (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀))
      rw [CABAOObj.toSetOfIsAtom_box, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]))
    (fun {B B'} f ↦ by
      ext s
      refine CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective ?_
      ext ⟨a', ha'⟩
      let s₀ : Set (AtomType B) := s
      let s' : Set (AtomType B') := ((cabaoAtomsFunctor ⋙ frmOpenPowersetFunctor).map f).hom s
      have hgc : GaloisConnection (leftAdjointOfSInfHom f.hom.tosInfHom) f.hom :=
        galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom
      change ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s') ↔
        ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀))
      rw [OrderIso.apply_symm_apply]
      change (⟨leftAdjointOfSInfHom f.hom.tosInfHom a',
          leftAdjoint_isAtom f.hom ha'⟩ : AtomType B) ∈ s₀ ↔
        a' ≤ f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀)
      rw [← hgc.le_iff_le]
      have hmem :
          leftAdjointOfSInfHom f.hom.tosInfHom a' ≤
              CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀ ↔
            (⟨leftAdjointOfSInfHom f.hom.tosInfHom a',
                leftAdjoint_isAtom f.hom ha'⟩ : AtomType B) ∈
              CompleteAtomicBooleanAlgebra.toSetOfIsAtom
                (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀) :=
        Iff.rfl
      rw [hmem, OrderIso.apply_symm_apply])

/-- **Theorem (Thomason duality, `theorem:open-thomason`, `main.tex:1029-1032`)**:
`FrmOpen.{u}ᵒᵖ ≌ CABAO.{u}`. -/
noncomputable def thomasonDuality : FrmOpen.{u}ᵒᵖ ≌ CABAO.{u} :=
  CategoryTheory.Equivalence.mk
    frmOpenPowersetFunctor cabaoAtomsFunctor thomasonUnitIso thomasonCounitIso

end Papers.arxiv_2605_06533

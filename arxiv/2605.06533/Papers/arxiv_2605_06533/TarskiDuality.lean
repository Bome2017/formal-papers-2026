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

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Tarski Duality and Complete Atomic Boolean Algebras

This module formalizes the order-theoretic preliminaries and Tarski duality from Sections 2–3 of
Piotr Kozicki and Alex Kavvos, *Relational Dualities and Bisimulation* (`arXiv:2605.06533`,
`main.tex:298-486`).

## Main definitions

- `Papers.arxiv_2605_06533.leftAdjointOfSInfHom`: left adjoint of a meet-preserving map between
  complete lattices (Adjoint Functor Theorem, `main.tex:328-333`).
- `Papers.arxiv_2605_06533.rightAdjointOfSSupHom`: right adjoint of a join-preserving map between
  complete lattices.
- `Papers.arxiv_2605_06533.AtomType`: the subtype `{a : P // IsAtom a}` of atoms of a bounded
  below partial order (`main.tex:353-358`).
- `Papers.arxiv_2605_06533.CABA`: the category of complete atomic Boolean algebras and complete
  lattice homomorphisms (`main.tex:366-385`).
- `Papers.arxiv_2605_06533.powersetFunctor`: the powerset functor `(Type u)ᵒᵖ ⥤ CABA.{u}`
  (`main.tex:387-398`).
- `Papers.arxiv_2605_06533.atomsFunctor`: the atoms functor `CABA.{u} ⥤ (Type u)ᵒᵖ`
  (`main.tex:455-460`).

## Main results

- `Papers.arxiv_2605_06533.galoisConnection_leftAdjointOfSInfHom`: adjunction
  `leftAdjointOfSInfHom g ⊣ g`.
- `Papers.arxiv_2605_06533.leftAdjoint_isAtom`: left adjoint of a CABA morphism maps atoms to
  atoms (`lemma:left-adj-atoms`, `main.tex:449-453`).
- `Papers.arxiv_2605_06533.tarskiDuality`: Tarski duality `(Type u)ᵒᵖ ≌ CABA.{u}`
  (`main.tex:465-467`).
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory Opposite

universe u v

/-! ## Order-theoretic Adjoint Functor Theorem -/

section AdjointFunctorTheorem

variable {α : Type u} {β : Type v} [CompleteLattice α] [CompleteLattice β]

/-- The left adjoint of a meet-preserving map between complete lattices, constructed by the
Adjoint Functor Theorem (`main.tex:328-333`): `f_!(y) = ⨅ {x | y ≤ f(x)}`. -/
noncomputable def leftAdjointOfSInfHom (g : sInfHom α β) (y : β) : α :=
  sInf {x : α | y ≤ g x}

/-- The left adjoint `leftAdjointOfSInfHom g` is indeed left adjoint to `g`. -/
theorem galoisConnection_leftAdjointOfSInfHom (g : sInfHom α β) :
    GaloisConnection (leftAdjointOfSInfHom g) g := by
  intro y x
  constructor
  · intro h
    have hle : y ≤ g (leftAdjointOfSInfHom g y) := by
      rw [leftAdjointOfSInfHom, map_sInf]
      refine le_sInf ?_
      rintro _ ⟨x', hx', rfl⟩
      exact hx'
    exact hle.trans (OrderHomClass.mono g h)
  · intro h
    exact sInf_le h

/-- The right adjoint of a join-preserving map between complete lattices, constructed by the
Adjoint Functor Theorem (`main.tex:328-333`): `f_*(y) = ⨆ {x | f(x) ≤ y}`. -/
noncomputable def rightAdjointOfSSupHom (f : sSupHom α β) (y : β) : α :=
  sSup {x : α | f x ≤ y}

/-- The right adjoint `rightAdjointOfSSupHom f` is indeed right adjoint to `f`. -/
theorem galoisConnection_rightAdjointOfSSupHom (f : sSupHom α β) :
    GaloisConnection f (rightAdjointOfSSupHom f) := by
  intro x y
  constructor
  · intro h
    exact le_sSup h
  · intro h
    have hle : f (rightAdjointOfSSupHom f y) ≤ y := by
      rw [rightAdjointOfSSupHom, map_sSup]
      refine sSup_le ?_
      rintro _ ⟨x', hx', rfl⟩
      exact hx'
    exact (OrderHomClass.mono f h).trans hle

/-- The left adjoint of a meet-preserving map preserves arbitrary suprema. -/
theorem leftAdjointOfSInfHom_sSup (g : sInfHom α β) (s : Set β) :
    leftAdjointOfSInfHom g (sSup s) = sSup (leftAdjointOfSInfHom g '' s) :=
  (galoisConnection_leftAdjointOfSInfHom g).l_sSup_eq_sSup_image

/-- The left adjoint of a meet-preserving map is monotone. -/
theorem leftAdjointOfSInfHom_mono (g : sInfHom α β) : Monotone (leftAdjointOfSInfHom g) :=
  (galoisConnection_leftAdjointOfSInfHom g).monotone_l

/-- The left adjoint of a meet-preserving map as a `sSupHom`. -/
noncomputable def leftAdjointOfSInfHomSSupHom (g : sInfHom α β) : sSupHom β α where
  toFun := leftAdjointOfSInfHom g
  map_sSup' := leftAdjointOfSInfHom_sSup g

/-- The left adjoint of the identity `sInfHom` is the identity function. -/
@[simp]
theorem leftAdjointOfSInfHom_id (x : α) :
    leftAdjointOfSInfHom (sInfHom.id α) x = x :=
  (galoisConnection_leftAdjointOfSInfHom (sInfHom.id α)).l_unique
    GaloisConnection.id fun _ ↦ rfl

/-- The left adjoint of a composition of `sInfHom`s is the reversed composition of left adjoints. -/
theorem leftAdjointOfSInfHom_comp {γ : Type*} [CompleteLattice γ]
    (g : sInfHom β γ) (f : sInfHom α β) (z : γ) :
    leftAdjointOfSInfHom (g.comp f) z =
      leftAdjointOfSInfHom f (leftAdjointOfSInfHom g z) := by
  have hgc : GaloisConnection (leftAdjointOfSInfHom f ∘ leftAdjointOfSInfHom g) (g.comp f) :=
    (galoisConnection_leftAdjointOfSInfHom g).compose (galoisConnection_leftAdjointOfSInfHom f)
  exact (galoisConnection_leftAdjointOfSInfHom (g.comp f)).l_unique hgc fun _ ↦ rfl

end AdjointFunctorTheorem

/-! ## Atoms, Atomicity, and Complete Atomic Boolean Algebras -/

section AtomsAndCABA

/-- The type of atoms of a bounded-below partial order (`main.tex:353-358`). -/
abbrev AtomType (P : Type u) [PartialOrder P] [OrderBot P] : Type u :=
  {a : P // IsAtom a}

/-- Paper definition of an atom (`main.tex:353-358`): `a ≠ ⊥` and every `x ≤ a` is `⊥` or `a`. -/
theorem isAtom_iff_paper {P : Type u} [PartialOrder P] [OrderBot P] {a : P} :
    IsAtom a ↔ a ≠ ⊥ ∧ ∀ x, x ≤ a → x = ⊥ ∨ x = a := by
  constructor
  · intro ha
    exact ⟨ha.ne_bot, fun _ hx ↦ ha.le_iff.mp hx⟩
  · rintro ⟨hne, hle⟩
    refine ⟨hne, fun b hlt ↦ ?_⟩
    exact (hle b hlt.le).resolve_right hlt.ne

/-- Paper definition of an atomic complete lattice (`main.tex:360-364`): every element is equal to
the join of all atoms below it. This is equivalent to Mathlib's `IsAtomistic`. -/
theorem isAtomistic_iff_eq_sSup_atoms {L : Type u} [CompleteLattice L] :
    IsAtomistic L ↔ ∀ x : L, x = sSup {a : L | IsAtom a ∧ a ≤ x} := by
  constructor
  · intro _ x
    exact (sSup_atoms_le_eq x).symm
  · intro h
    exact CompleteLattice.isAtomistic_iff.mpr fun x ↦
      ⟨{a : L | IsAtom a ∧ a ≤ x}, h x, fun _ ha ↦ ha.1⟩

/-- Every complete lattice homomorphism between Boolean algebras preserves complements
(`main.tex:373-377`). -/
theorem completeLatticeHom_map_compl {B : Type u} {B' : Type v}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra B']
    (f : CompleteLatticeHom B B') (x : B) :
    f xᶜ = (f x)ᶜ := by
  refine IsCompl.compl_eq ?_ |>.symm
  constructor
  · rw [disjoint_iff, ← map_inf, inf_compl_eq_bot, map_bot]
  · rw [codisjoint_iff, ← map_sup, sup_compl_eq_top, map_top]

/-- The atoms of a powerset `Set X` are precisely the singletons `{x}` (`main.tex:367-369`). -/
noncomputable def setAtomEquiv (X : Type u) : X ≃ AtomType (Set X) where
  toFun x := ⟨{x}, Set.isAtom_singleton x⟩
  invFun s := (Set.isAtom_iff.mp s.prop).choose
  left_inv x := by
    have h := (Set.isAtom_iff.mp (Set.isAtom_singleton x)).choose_spec
    exact Set.singleton_injective h.symm
  right_inv s := by
    ext1
    exact (Set.isAtom_iff.mp s.prop).choose_spec.symm

@[simp]
theorem setAtomEquiv_apply_val {X : Type u} (x : X) :
    ((setAtomEquiv X x : AtomType (Set X)) : Set X) = {x} := by
  rfl

/-- An element of a complete lattice is completely join-prime when `p ≤ sSup s` implies
`∃ x ∈ s, p ≤ x`. -/
def IsCompletelyJoinPrime {L : Type u} [CompleteLattice L] (p : L) : Prop :=
  p ≠ ⊥ ∧ ∀ s : Set L, p ≤ sSup s → ∃ x ∈ s, p ≤ x

/-- In a complete atomic Boolean algebra, atoms and completely join-prime elements coincide
(`main.tex:401-403`). -/
theorem isAtom_iff_isCompletelyJoinPrime {B : Type u} [CompleteAtomicBooleanAlgebra B] {a : B} :
    IsAtom a ↔ IsCompletelyJoinPrime a := by
  constructor
  · intro ha
    exact ⟨ha.ne_bot, fun _ hs ↦ ha.le_sSup.mp hs⟩
  · rintro ⟨hne, hprime⟩
    refine ⟨hne, fun b hlt ↦ ?_⟩
    have hdecomp : a = (a ⊓ b) ⊔ (a ⊓ bᶜ) := by
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hle : a ≤ sSup {a ⊓ b, a ⊓ bᶜ} := by
      rw [sSup_pair]
      exact hdecomp.le
    obtain ⟨x, hx, hax⟩ := hprime _ hle
    rcases hx with rfl | rfl
    · exact absurd (le_trans hax inf_le_right) hlt.not_ge
    · have hbc : a ≤ bᶜ := hax.trans inf_le_right
      have hbot : b ≤ ⊥ := by
        calc b = b ⊓ b := (inf_idem b).symm
          _ ≤ a ⊓ b := inf_le_inf_right b hlt.le
          _ ≤ bᶜ ⊓ b := inf_le_inf_right b hbc
          _ = ⊥ := compl_inf_eq_bot
      exact le_bot_iff.mp hbot

/-- The left adjoint of a `CompleteLatticeHom` preserves completely join-prime elements. -/
theorem leftAdjoint_isCompletelyJoinPrime {L : Type u} {L' : Type v}
    [CompleteLattice L] [CompleteLattice L']
    (f : CompleteLatticeHom L L') {p : L'} (hp : IsCompletelyJoinPrime p) :
    IsCompletelyJoinPrime (leftAdjointOfSInfHom f.tosInfHom p) := by
  have hgc := galoisConnection_leftAdjointOfSInfHom f.tosInfHom
  refine ⟨?_, ?_⟩
  · intro hbot
    apply hp.1
    refine le_bot_iff.mp ?_
    have h1 : p ≤ f ⊥ := hgc.le_iff_le.mp hbot.le
    simpa only [map_bot] using h1
  · intro s hs
    have h1 : p ≤ f (sSup s) := hgc.le_iff_le.mp hs
    rw [map_sSup] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, hpx⟩ := hp.2 (f '' s) h1
    exact ⟨x, hx, hgc.le_iff_le.mpr hpx⟩

/-- **Lemma (`lemma:left-adj-atoms`, `main.tex:449-453`)**: Let `f* : B → B'` be a morphism of
CABAs. Then its left adjoint `f_! : B' → B` maps atoms to atoms. -/
theorem leftAdjoint_isAtom {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    (f : CompleteLatticeHom B B') {a : B'} (ha : IsAtom a) :
    IsAtom (leftAdjointOfSInfHom f.tosInfHom a) :=
  isAtom_iff_isCompletelyJoinPrime.mpr <|
    leftAdjoint_isCompletelyJoinPrime f (isAtom_iff_isCompletelyJoinPrime.mp ha)

/-- For a function `f : X → Y`, the left adjoint of `CompleteLatticeHom.setPreimage f` is direct
image `Set.image f` (`main.tex:393-394`). -/
theorem leftAdjoint_setPreimage_eq_image {X : Type u} {Y : Type v} (f : X → Y) (A : Set X) :
    leftAdjointOfSInfHom (CompleteLatticeHom.setPreimage f).tosInfHom A = f '' A := by
  have hgc : GaloisConnection (Set.image f) (CompleteLatticeHom.setPreimage f).tosInfHom :=
    fun _ _ ↦ Set.image_subset_iff
  exact (galoisConnection_leftAdjointOfSInfHom _).l_unique hgc fun _ ↦ rfl

/-- For a function `f : X → Y`, the right adjoint of `CompleteLatticeHom.setPreimage f` is
`{y | ∀ x, f x = y → x ∈ A}` (`main.tex:395-396`). -/
theorem rightAdjoint_setPreimage_eq {X : Type u} {Y : Type v} (f : X → Y) (A : Set X) :
    rightAdjointOfSSupHom (CompleteLatticeHom.setPreimage f).tosSupHom A =
      {y : Y | ∀ x : X, f x = y → x ∈ A} := by
  have hgc : GaloisConnection (CompleteLatticeHom.setPreimage f).tosSupHom
      (fun A : Set X ↦ {y : Y | ∀ x : X, f x = y → x ∈ A}) := by
    intro B C
    constructor
    · intro h y hy x hx
      exact h (show f x ∈ B from hx.symm ▸ hy)
    · intro h x hx
      exact h hx x rfl
  exact (galoisConnection_rightAdjointOfSSupHom _).u_unique hgc fun _ ↦ rfl

end AtomsAndCABA

/-! ## The Category `CABA` and Tarski Duality -/

/-- The category of complete atomic Boolean algebras (`main.tex:385`). -/
structure CABA : Type (u + 1) where
  /-- Construct a bundled `CABA` from a type equipped with `CompleteAtomicBooleanAlgebra`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The complete atomic Boolean algebra structure on `carrier`. -/
  [str : CompleteAtomicBooleanAlgebra carrier]

namespace CABA

instance : CoeSort CABA.{u} (Type u) :=
  ⟨CABA.carrier⟩

instance (X : CABA.{u}) : CompleteAtomicBooleanAlgebra X.carrier :=
  X.str

/-- Morphisms in `CABA` are complete lattice homomorphisms (`main.tex:371-376`). -/
@[ext]
structure Hom (X Y : CABA.{u}) : Type u where
  /-- Construct a `CABA` morphism from a `CompleteLatticeHom`. -/
  ofHom ::
  /-- The underlying `CompleteLatticeHom`. -/
  hom : CompleteLatticeHom X Y

instance : Category.{u} CABA.{u} where
  Hom := Hom
  id X := ⟨CompleteLatticeHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

instance : ConcreteCategory.{u} CABA.{u} (CompleteLatticeHom · ·) where
  hom := Hom.hom
  ofHom := Hom.ofHom

/-- Construct a `CABA` morphism from a `CompleteLatticeHom`. -/
abbrev ofHom {X Y : Type u} [CompleteAtomicBooleanAlgebra X] [CompleteAtomicBooleanAlgebra Y]
    (f : CompleteLatticeHom X Y) : of X ⟶ of Y :=
  Hom.ofHom f

@[ext]
lemma ext {X Y : CABA.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) : f = g :=
  Hom.ext (CompleteLatticeHom.ext h)

@[simp]
lemma hom_id (X : CABA.{u}) : (𝟙 X : X ⟶ X).hom = CompleteLatticeHom.id X :=
  rfl

@[simp]
lemma hom_comp {X Y Z : CABA.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

@[simp]
lemma hom_ofHom {X Y : Type u} [CompleteAtomicBooleanAlgebra X] [CompleteAtomicBooleanAlgebra Y]
    (f : CompleteLatticeHom X Y) : (ofHom f).hom = f :=
  rfl

/-- The left adjoint `f_! : Y → X` of a morphism `f* : X ⟶ Y` in `CABA`. -/
noncomputable def leftAdjoint {X Y : CABA.{u}} (f : X ⟶ Y) : Y → X :=
  leftAdjointOfSInfHom f.hom.tosInfHom

/-- The left adjoint of a `CABA` morphism maps atoms to atoms (`lemma:left-adj-atoms`). -/
theorem leftAdjoint_isAtom {X Y : CABA.{u}} (f : X ⟶ Y) {a : Y} (ha : IsAtom a) :
    IsAtom (leftAdjoint f a) :=
  Papers.arxiv_2605_06533.leftAdjoint_isAtom f.hom ha

/-- The adjunction `f_! ⊣ f*` for a morphism `f : X ⟶ Y` in `CABA`. -/
theorem leftAdjoint_gc {X Y : CABA.{u}} (f : X ⟶ Y) :
    GaloisConnection (leftAdjoint f) f.hom :=
  galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom

@[simp]
theorem leftAdjoint_id (X : CABA.{u}) (x : X) : leftAdjoint (𝟙 X) x = x :=
  leftAdjointOfSInfHom_id x

theorem leftAdjoint_comp {X Y Z : CABA.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : Z) :
    leftAdjoint (f ≫ g) z = leftAdjoint f (leftAdjoint g z) :=
  leftAdjointOfSInfHom_comp g.hom.tosInfHom f.hom.tosInfHom z

/-- Construct an isomorphism in `CABA` from an order isomorphism. -/
@[expose]
def isoOfOrderIso {X Y : CABA.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := Hom.ofHom (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e)
  inv := Hom.ofHom (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.symm)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp]
theorem isoOfOrderIso_hom_apply {X Y : CABA.{u}} (e : X ≃o Y) (x : X) :
    (isoOfOrderIso e).hom.hom x = e x :=
  rfl

@[simp]
theorem isoOfOrderIso_inv_apply {X Y : CABA.{u}} (e : X ≃o Y) (y : Y) :
    (isoOfOrderIso e).inv.hom y = e.symm y :=
  rfl

end CABA

/-- The powerset functor `P : (Type u)ᵒᵖ ⥤ CABA.{u}` (`main.tex:387-398`). -/
@[expose]
def powersetFunctor : (Type u)ᵒᵖ ⥤ CABA.{u} where
  obj X := CABA.of (Set X.unop)
  map f := CABA.ofHom (CompleteLatticeHom.setPreimage (f.unop : _ → _))
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

@[simp]
theorem powersetFunctor_obj (X : (Type u)ᵒᵖ) :
    powersetFunctor.obj X = CABA.of (Set X.unop) :=
  rfl

@[simp]
theorem powersetFunctor_map_hom {X Y : (Type u)ᵒᵖ} (f : X ⟶ Y) :
    (powersetFunctor.map f).hom = CompleteLatticeHom.setPreimage (f.unop : Y.unop → X.unop) :=
  rfl

/-- The atoms functor `At : CABA.{u} ⥤ (Type u)ᵒᵖ`, mapping `B` to `At(B)` and `f*` to the
restriction of `f_!` to atoms (`main.tex:455-460`). -/
@[expose]
noncomputable def atomsFunctor : CABA.{u} ⥤ (Type u)ᵒᵖ where
  obj B := op (AtomType B)
  map f := op (TypeCat.ofHom fun a ↦ ⟨CABA.leftAdjoint f a.1, CABA.leftAdjoint_isAtom f a.2⟩)
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext a
    exact CABA.leftAdjoint_id X a.1
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext a
    exact CABA.leftAdjoint_comp f g a.1

@[simp]
theorem atomsFunctor_obj (B : CABA.{u}) : atomsFunctor.obj B = op (AtomType B) :=
  rfl

theorem atomsFunctor_map_unop_val {B B' : CABA.{u}} (f : B ⟶ B') (a : AtomType B') :
    (((atomsFunctor.map f).unop : AtomType B' ⟶ AtomType B) a).1 = CABA.leftAdjoint f a.1 :=
  rfl

/-- The unit isomorphism `𝟭 (Type u)ᵒᵖ ≅ powersetFunctor ⋙ atomsFunctor` for Tarski duality. -/
noncomputable def tarskiUnitIso : 𝟭 (Type u)ᵒᵖ ≅ powersetFunctor.{u} ⋙ atomsFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦ (Equiv.toIso (setAtomEquiv X.unop)).symm.op)
    (fun {X Y} f ↦ by
      apply Quiver.Hom.unop_inj
      ext a
      obtain ⟨y, hy⟩ := Set.isAtom_iff.mp a.prop
      have ha : a = setAtomEquiv Y.unop y := Subtype.ext hy
      rw [ha]
      change (f.unop : Y.unop → X.unop) ((setAtomEquiv Y.unop).symm (setAtomEquiv Y.unop y)) =
        (setAtomEquiv X.unop).symm
          ⟨CABA.leftAdjoint (powersetFunctor.map f) ({y} : Set Y.unop),
            CABA.leftAdjoint_isAtom (powersetFunctor.map f) (Set.isAtom_singleton y)⟩
      rw [Equiv.symm_apply_apply]
      symm
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      rw [setAtomEquiv_apply_val]
      change leftAdjointOfSInfHom
        (CompleteLatticeHom.setPreimage (f.unop : Y.unop → X.unop)).tosInfHom {y} =
          {(f.unop : Y.unop → X.unop) y}
      rw [leftAdjoint_setPreimage_eq_image, Set.image_singleton])

/-- The counit isomorphism `atomsFunctor ⋙ powersetFunctor ≅ 𝟭 CABA` for Tarski duality, using
Mathlib's `CompleteAtomicBooleanAlgebra.toSetOfIsAtom`. -/
noncomputable def tarskiCounitIso : atomsFunctor.{u} ⋙ powersetFunctor.{u} ≅ 𝟭 CABA.{u} :=
  NatIso.ofComponents
    (fun B ↦ CABA.isoOfOrderIso CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm)
    (fun {B B'} f ↦ by
      ext s
      refine CompleteAtomicBooleanAlgebra.toSetOfIsAtom.injective ?_
      ext ⟨a', ha'⟩
      let s₀ : Set (AtomType B) := s
      let s' : Set (AtomType B') := ((atomsFunctor ⋙ powersetFunctor).map f).hom s
      change ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s') ↔
        ⟨a', ha'⟩ ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀))
      rw [OrderIso.apply_symm_apply]
      change (⟨CABA.leftAdjoint f a', CABA.leftAdjoint_isAtom f ha'⟩ : AtomType B) ∈ s₀ ↔
        a' ≤ f.hom (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀)
      rw [← (CABA.leftAdjoint_gc f).le_iff_le]
      have hmem :
          CABA.leftAdjoint f a' ≤ CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀ ↔
            (⟨CABA.leftAdjoint f a', CABA.leftAdjoint_isAtom f ha'⟩ : AtomType B) ∈
              CompleteAtomicBooleanAlgebra.toSetOfIsAtom
                (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm s₀) :=
        Iff.rfl
      rw [hmem, OrderIso.apply_symm_apply])

/-- **Theorem (Tarski duality, `main.tex:465-467`)**: `(Type u)ᵒᵖ ≌ CABA.{u}`. -/
noncomputable def tarskiDuality : (Type u)ᵒᵖ ≌ CABA.{u} :=
  CategoryTheory.Equivalence.mk powersetFunctor atomsFunctor tarskiUnitIso tarskiCounitIso

end Papers.arxiv_2605_06533

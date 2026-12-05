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

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_2605_06533.TarskiDuality

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Relational Tarski Duality

This module formalizes Section 4 of Piotr Kozicki and Alex Kavvos, *Relational Dualities and
Bisimulation* (`arXiv:2605.06533`, `main.tex:488-929`), building directly on Mathlib's
`CategoryTheory.RelCat` (`SetRel` morphisms, `RelCat.graphFunctor`, `RelCat.opEquivalence`).

## Main definitions

- `Papers.arxiv_2605_06533.lowerRel`: the lower lifting `L(R)` of a relation `R : SetRel X Y`
  (`main.tex:510-516`).
- `Papers.arxiv_2605_06533.IsBimodule`, `IsLeftDisjunctive`, `IsAtomicFounded`,
  `IsDirectionallyAtomic`: directionally atomic relations (`main.tex:532-549`).
- `Papers.arxiv_2605_06533.CABARel`: category of CABAs and directionally atomic relations
  (`main.tex:598-599`).
- `Papers.arxiv_2605_06533.lowerFunctor`: the lower lifting functor `RelCat.{u} ⥤ CABARel.{u}`
  (`lemma:lower-functor`, `main.tex:658-660`).
- `Papers.arxiv_2605_06533.cabaRelAtomsFunctor`: the atoms pseudo-inverse functor
  `CABARel.{u} ⥤ RelCat.{u}` (`main.tex:719-730`).
- `Papers.arxiv_2605_06533.cabaToCABARel`: the embedding functor `j : CABA.{u} ⥤ CABARel.{u}`
  (`main.tex:791-796`).

## Main results

- `Papers.arxiv_2605_06533.IsDirectionallyAtomic.comp`: directionally atomic relations compose
  (`main.tex:553-557`).
- `Papers.arxiv_2605_06533.isDirectionallyAtomic_leRel`: `≤` is directionally atomic and the
  identity for composition (`main.tex:584-587`).
- `Papers.arxiv_2605_06533.isDirectionallyAtomic_lowerRel`: `lowerRel R` is directionally atomic
  (`lemma:lower-then-cabarel`, `main.tex:640-643`).
- `Papers.arxiv_2605_06533.lowerFunctor_faithful`, `lowerFunctor_full`, `lowerFunctor_essSurj`:
  `lowerFunctor` is faithful, full, and essentially surjective (`lem:lower-faithful`,
  `lem:cabarel-then-lower`, `lemma:lower-dense`, `main.tex:688-756`).
- `Papers.arxiv_2605_06533.cabaRelPreduality`: `RelCat.{u} ≌ CABARel.{u}`
  (`theorem:cabarel-preduality`, `main.tex:758-761`).
- `Papers.arxiv_2605_06533.relationalTarskiDuality`: `RelCat.{u}ᵒᵖ ≌ CABARel.{u}`
  (`theorem:rel-tarski`, `main.tex:771-774`).
- `Papers.arxiv_2605_06533.cabaToCABARel_faithful` & `cabaToCABARel_obj_injective`:
  `j : CABA ⥤ CABARel` is faithful and injective-on-objects (`lemma:j-faithful`,
  `main.tex:799-802`).
- `Papers.arxiv_2605_06533.graphFunctor_faithful` & `graphFunctor_obj_injective`:
  `RelCat.graphFunctor : Type u ⥤ RelCat.{u}` is faithful and injective-on-objects
  (`main.tex:852-854`).
- `Papers.arxiv_2605_06533.relTarski_extends_tarski`: commutativity of Diagram (1)
  (`diagram:reltarski-extends-tarski`, `main.tex:781-788, 860-864`).
- Section 4.1 formal system soundness rules (`main.tex:866-929`).
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory Opposite
open scoped SetRel

universe u v w

/-- View an object of `CategoryTheory.RelCat.{u}` as its underlying `Type u`. -/
abbrev relCarrier (X : RelCat.{u}) : Type u := X

/-! ## Lower Relations and Directionally Atomic Relations -/

/-- **Definition (Lower Relation, `main.tex:510-516`)**: Given a relation `R : SetRel X Y`, the
associated lower relation `lowerRel R : SetRel (Set X) (Set Y)` relates `S` to `T` iff
`∀ s ∈ S, ∃ t ∈ T, s ~[R] t`. -/
def lowerRel {X : Type u} {Y : Type v} (R : SetRel X Y) : SetRel (Set X) (Set Y) :=
  {p : Set X × Set Y | ∀ s ∈ p.1, ∃ t ∈ p.2, s ~[R] t}

theorem mem_lowerRel {X : Type u} {Y : Type v} {R : SetRel X Y} {S : Set X} {T : Set Y} :
    S ~[lowerRel R] T ↔ ∀ s ∈ S, ∃ t ∈ T, s ~[R] t :=
  Iff.rfl

@[simp]
theorem singleton_mem_lowerRel_singleton {X : Type u} {Y : Type v} {R : SetRel X Y}
    {x : X} {y : Y} :
    ({x} : Set X) ~[lowerRel R] ({y} : Set Y) ↔ x ~[R] y := by
  simp only [mem_lowerRel, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- **Definition (`main.tex:536-537`)**: A relation `R : SetRel P Q` between partial orders is a
*bimodule* when `p' ≤ p`, `p ~[R] q`, and `q ≤ q'` imply `p' ~[R] q'`. -/
def IsBimodule {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (R : SetRel P Q) : Prop :=
  ∀ ⦃p' p : P⦄ ⦃q q' : Q⦄, p' ≤ p → p ~[R] q → q ≤ q' → p' ~[R] q'

theorem IsBimodule.apply {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {R : SetRel P Q} (hR : IsBimodule R) {p' p : P} {q q' : Q}
    (hp : p' ≤ p) (hpq : p ~[R] q) (hq : q ≤ q') :
    p' ~[R] q' :=
  hR hp hpq hq

theorem isBimodule_of_forall {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {R : SetRel P Q}
    (h : ∀ ⦃p' p : P⦄ ⦃q q' : Q⦄, p' ≤ p → p ~[R] q → q ≤ q' → p' ~[R] q') :
    IsBimodule R :=
  h

/-- **Definition (`main.tex:538-540`)**: A relation `R : SetRel L Q` from a complete lattice to a
set (in particular, a partial order) is *left-disjunctive* when `∀ a ∈ s, a ~[R] b` implies
`sSup s ~[R] b`. -/
def IsLeftDisjunctive {L : Type u} {Q : Type v} [CompleteLattice L]
    (R : SetRel L Q) : Prop :=
  ∀ (s : Set L) (b : Q), (∀ a ∈ s, a ~[R] b) → sSup s ~[R] b

theorem IsLeftDisjunctive.apply {L : Type u} {Q : Type v} [CompleteLattice L]
    {R : SetRel L Q} (hR : IsLeftDisjunctive R) (s : Set L) (b : Q)
    (hs : ∀ a ∈ s, a ~[R] b) :
    sSup s ~[R] b :=
  hR s b hs

theorem isLeftDisjunctive_of_forall {L : Type u} {Q : Type v} [CompleteLattice L]
    {R : SetRel L Q}
    (h : ∀ (s : Set L) (b : Q), (∀ a ∈ s, a ~[R] b) → sSup s ~[R] b) :
    IsLeftDisjunctive R :=
  h

/-- Left-disjunctivity implies closure under arbitrary indexed joins `⨆ i, a i`. -/
theorem IsLeftDisjunctive.iSup {L : Type u} {Q : Type v} [CompleteLattice L]
    {R : SetRel L Q} (hR : IsLeftDisjunctive R) {ι : Sort*} {a : ι → L} {b : Q}
    (h : ∀ i, a i ~[R] b) :
    (⨆ i, a i) ~[R] b := by
  rw [_root_.iSup]
  refine hR (Set.range a) b ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Equivalence of `IsLeftDisjunctive` with the indexed-family formulation in `main.tex:538-540`. -/
theorem isLeftDisjunctive_iff_iSup {L : Type u} {Q : Type v} [CompleteLattice L]
    {R : SetRel L Q} :
    IsLeftDisjunctive R ↔
      ∀ (ι : Type u) (a : ι → L) (b : Q), (∀ i, a i ~[R] b) → (⨆ i, a i) ~[R] b := by
  constructor
  · intro hR ι a b h
    exact hR.iSup h
  · intro h s b hs
    have hEq : sSup s = ⨆ x : s, x.1 := sSup_eq_iSup' s
    rw [hEq]
    exact h s Subtype.val b (fun x ↦ hs x.1 x.2)

/-- **Definition (`main.tex:541-544`)**: A relation `R : SetRel B B'` between CABAs is
*atomic-founded* when for any atom `a ∈ B`, `a ~[R] b` implies there exists an atom `b' ≤ b` with
`a ~[R] b'`. -/
def IsAtomicFounded {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    (R : SetRel B B') : Prop :=
  ∀ ⦃a : B⦄ ⦃b : B'⦄, IsAtom a → a ~[R] b → ∃ b' : B', IsAtom b' ∧ b' ≤ b ∧ a ~[R] b'

theorem IsAtomicFounded.apply {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'} (hR : IsAtomicFounded R) {a : B} {b : B'}
    (ha : IsAtom a) (hab : a ~[R] b) :
    ∃ b' : B', IsAtom b' ∧ b' ≤ b ∧ a ~[R] b' :=
  hR ha hab

theorem isAtomicFounded_of_forall {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'}
    (h : ∀ ⦃a : B⦄ ⦃b : B'⦄, IsAtom a → a ~[R] b → ∃ b' : B', IsAtom b' ∧ b' ≤ b ∧ a ~[R] b') :
    IsAtomicFounded R :=
  h

/-- **Definition (Directionally atomic relation, `main.tex:545-548`)**: A relation between CABAs
is *directionally atomic* iff it is left-disjunctive, atomic-founded, and a bimodule. -/
structure IsDirectionallyAtomic {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    (R : SetRel B B') : Prop where
  /-- `R` is closed under arbitrary left joins. -/
  leftDisjunctive : IsLeftDisjunctive R
  /-- Every atom related to `b` is related to an atom below `b`. -/
  atomicFounded : IsAtomicFounded R
  /-- `R` is downward-closed on the left and upward-closed on the right. -/
  bimodule : IsBimodule R

/-- The order relation `≤` on a type `B` viewed as a `SetRel B B`. -/
def leRel (B : Type u) [LE B] : SetRel B B :=
  {p : B × B | p.1 ≤ p.2}

theorem mem_leRel {B : Type u} [LE B] {x y : B} : x ~[leRel B] y ↔ x ≤ y :=
  Iff.rfl

/-- **Proposition (`main.tex:553-557`)**: If `R : B ↛ B'` and `S : B' ↛ B''` are directionally
atomic, then so is their composition `R ○ S : B ↛ B''`. -/
theorem IsDirectionallyAtomic.comp {B : Type u} {B' : Type v} {B'' : Type w}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    [CompleteAtomicBooleanAlgebra B'']
    {R : SetRel B B'} {S : SetRel B' B''}
    (hR : IsDirectionallyAtomic R) (hS : IsDirectionallyAtomic S) :
    IsDirectionallyAtomic (R ○ S) where
  leftDisjunctive s z hs := by
    have hchoose : ∀ x : s, ∃ y : B', x.1 ~[R] y ∧ y ~[S] z := fun x ↦ hs x.1 x.2
    choose y hyR hyS using hchoose
    refine ⟨⨆ x : s, y x, ?_, hS.leftDisjunctive.iSup hyS⟩
    refine hR.leftDisjunctive s (⨆ x : s, y x) ?_
    intro a ha
    exact hR.bimodule le_rfl (hyR ⟨a, ha⟩) (le_iSup y ⟨a, ha⟩)
  atomicFounded a z ha haz := by
    obtain ⟨y, hay, hyz⟩ := haz
    obtain ⟨y', hy'Atom, hy'le, hay'⟩ := hR.atomicFounded ha hay
    have hy'z : y' ~[S] z := hS.bimodule hy'le hyz le_rfl
    obtain ⟨z', hz'Atom, hz'le, hy'z'⟩ := hS.atomicFounded hy'Atom hy'z
    exact ⟨z', hz'Atom, hz'le, y', hay', hy'z'⟩
  bimodule x' x z z' hx hxz hz := by
    obtain ⟨y, hxy, hyz⟩ := hxz
    exact ⟨y, hR.bimodule hx hxy le_rfl, hS.bimodule le_rfl hyz hz⟩

/-- **Proposition (part 1, `main.tex:584-587`)**: `≤` on any CABA is directionally atomic. -/
theorem isDirectionallyAtomic_leRel (B : Type u) [CompleteAtomicBooleanAlgebra B] :
    IsDirectionallyAtomic (leRel B) where
  leftDisjunctive _ _ hs := sSup_le hs
  atomicFounded a _ ha hab := ⟨a, ha, hab, le_rfl⟩
  bimodule _ _ _ _ hx hxy hy := hx.trans (hxy.trans hy)

/-- **Proposition (part 2, `main.tex:584-587`)**: `≤` is the right identity for composition of
bimodules (and hence directionally atomic relations). -/
theorem IsBimodule.comp_leRel {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {R : SetRel P Q} (hR : IsBimodule R) :
    R ○ leRel Q = R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨y', hxy', hy'y⟩
    exact hR le_rfl hxy' hy'y
  · intro hxy
    exact ⟨y, hxy, le_rfl⟩

/-- **Proposition (part 3, `main.tex:584-587`)**: `≤` is the left identity for composition of
bimodules (and hence directionally atomic relations). -/
theorem IsBimodule.leRel_comp {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {R : SetRel P Q} (hR : IsBimodule R) :
    leRel P ○ R = R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨x', hxx', hx'y⟩
    exact hR hxx' hx'y le_rfl
  · intro hxy
    exact ⟨x, le_rfl, hxy⟩

/-- Characterization of a directionally atomic relation via its restriction to atoms. -/
theorem IsDirectionallyAtomic.mem_iff_forall_atom {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'} (hR : IsDirectionallyAtomic R) {x : B} {y : B'} :
    x ~[R] y ↔ ∀ a : B, IsAtom a → a ≤ x → ∃ b : B', IsAtom b ∧ b ≤ y ∧ a ~[R] b := by
  constructor
  · intro hxy a ha hax
    exact hR.atomicFounded ha (hR.bimodule hax hxy le_rfl)
  · intro h
    rw [← sSup_atoms_le_eq x]
    refine hR.leftDisjunctive _ y ?_
    rintro a ⟨ha, hax⟩
    obtain ⟨b, _, hby, hab⟩ := h a ha hax
    exact hR.bimodule le_rfl hab hby

/-! ## The Category `CABARel` -/

/-- The category `CABARel` of CABAs and directionally atomic relations (`main.tex:598-599`). -/
structure CABARel : Type (u + 1) where
  /-- Construct an object of `CABARel` from a CABA carrier. -/
  of ::
  /-- The underlying CABA carrier. -/
  carrier : Type u
  /-- The complete atomic Boolean algebra structure on `carrier`. -/
  [str : CompleteAtomicBooleanAlgebra carrier]

namespace CABARel

instance : CoeSort CABARel.{u} (Type u) :=
  ⟨CABARel.carrier⟩

instance (X : CABARel.{u}) : CompleteAtomicBooleanAlgebra X.carrier :=
  X.str

/-- Morphisms in `CABARel` are directionally atomic relations. -/
@[ext]
structure Hom (X Y : CABARel.{u}) : Type u where
  /-- Construct a `CABARel` morphism from a directionally atomic relation. -/
  ofRel ::
  /-- The underlying relation between the CABA carriers. -/
  rel : SetRel X Y
  /-- Proof that `rel` is directionally atomic. -/
  isDirectionallyAtomic : IsDirectionallyAtomic rel

instance : Category.{u} CABARel.{u} where
  Hom := Hom
  id X := ⟨leRel X, isDirectionallyAtomic_leRel X⟩
  comp f g := ⟨f.rel ○ g.rel, f.isDirectionallyAtomic.comp g.isDirectionallyAtomic⟩
  id_comp f := Hom.ext f.isDirectionallyAtomic.bimodule.leRel_comp
  comp_id f := Hom.ext f.isDirectionallyAtomic.bimodule.comp_leRel
  assoc f g h := Hom.ext (SetRel.comp_assoc f.rel g.rel h.rel)

@[simp]
lemma rel_id (X : CABARel.{u}) : (𝟙 X : X ⟶ X).rel = leRel X :=
  rfl

@[simp]
lemma rel_comp {X Y Z : CABARel.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).rel = f.rel ○ g.rel :=
  rfl

end CABARel

/-! ## The Lower Lifting Functor and Relational Tarski Duality -/

/-- **Lemma (`lemma:lower-then-cabarel`, `main.tex:640-643`)**: `lowerRel R` is directionally
atomic for any relation `R : SetRel X Y`. -/
theorem isDirectionallyAtomic_lowerRel {X : Type u} {Y : Type v} (R : SetRel X Y) :
    IsDirectionallyAtomic (lowerRel R) where
  leftDisjunctive S B hS := by
    intro a ha
    obtain ⟨A, hAS, haA⟩ := Set.mem_sUnion.mp ha
    exact hS A hAS a haA
  atomicFounded A B hA hAB := by
    obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp hA
    obtain ⟨b, hbB, hab⟩ := hAB a rfl
    exact ⟨{b}, Set.isAtom_singleton b, Set.singleton_subset_iff.mpr hbB,
      singleton_mem_lowerRel_singleton.mpr hab⟩
  bimodule A' A B B' hA hAB hB := by
    intro a ha
    obtain ⟨b, hbB, hab⟩ := hAB a (hA ha)
    exact ⟨b, hB hbB, hab⟩

/-- `lowerRel` sends the identity relation to the subset order relation (`main.tex:666-668`). -/
theorem lowerRel_id (X : Type u) :
    lowerRel (SetRel.id : SetRel X X) = leRel (Set X) := by
  ext ⟨A, B⟩
  simp only [mem_lowerRel, SetRel.mem_id, mem_leRel]
  constructor
  · intro h s hs
    obtain ⟨t, htB, rfl⟩ := h s hs
    exact htB
  · intro h s hs
    exact ⟨s, h hs, rfl⟩

/-- `lowerRel` preserves relational composition (`main.tex:670-686`). -/
theorem lowerRel_comp {X : Type u} {Y : Type v} {Z : Type w}
    (R : SetRel X Y) (S : SetRel Y Z) :
    lowerRel (R ○ S) = lowerRel R ○ lowerRel S := by
  ext ⟨A, C⟩
  constructor
  · intro hAC
    let B : Set Y := {b | ∃ a ∈ A, a ~[R] b ∧ ∃ c ∈ C, b ~[S] c}
    refine ⟨B, ?_, ?_⟩
    · intro a ha
      obtain ⟨c, hcC, b, hab, hbc⟩ := hAC a ha
      exact ⟨b, ⟨a, ha, hab, c, hcC, hbc⟩, hab⟩
    · rintro b ⟨_, _, _, c, hcC, hbc⟩
      exact ⟨c, hcC, hbc⟩
  · rintro ⟨B, hAB, hBC⟩ a ha
    obtain ⟨b, hbB, hab⟩ := hAB a ha
    obtain ⟨c, hcC, hbc⟩ := hBC b hbB
    exact ⟨c, hcC, b, hab, hbc⟩

/-- **Lemma (`lemma:lower-functor`, `main.tex:658-660`)**: The lower lifting `L` is a functor
`RelCat.{u} ⥤ CABARel.{u}`. -/
@[expose]
def lowerFunctor : RelCat.{u} ⥤ CABARel.{u} where
  obj X := CABARel.of (Set (relCarrier X))
  map {X Y} R :=
    ⟨lowerRel (R.rel : SetRel (relCarrier X) (relCarrier Y)),
      isDirectionallyAtomic_lowerRel (R.rel : SetRel (relCarrier X) (relCarrier Y))⟩
  map_id X := CABARel.Hom.ext (lowerRel_id (relCarrier X))
  map_comp {X Y Z} R S := CABARel.Hom.ext
    (lowerRel_comp (R.rel : SetRel (relCarrier X) (relCarrier Y))
      (S.rel : SetRel (relCarrier Y) (relCarrier Z)))

@[simp]
theorem lowerFunctor_obj (X : RelCat.{u}) :
    lowerFunctor.obj X = CABARel.of (Set (relCarrier X)) :=
  rfl

@[simp]
theorem lowerFunctor_map_rel {X Y : RelCat.{u}} (R : X ⟶ Y) :
    (lowerFunctor.map R).rel = lowerRel (R.rel : SetRel (relCarrier X) (relCarrier Y)) :=
  rfl

/-- **Lemma (`lem:lower-faithful`, `main.tex:688-690`)**: `lowerFunctor : RelCat ⥤ CABARel` is
faithful. -/
instance lowerFunctor_faithful : lowerFunctor.{u}.Faithful where
  map_injective {X Y} R S h := by
    apply RelCat.Hom.ext
    ext ⟨x, y⟩
    let R' : SetRel (relCarrier X) (relCarrier Y) := R.rel
    let S' : SetRel (relCarrier X) (relCarrier Y) := S.rel
    have hRel : lowerRel R' = lowerRel S' := congrArg CABARel.Hom.rel h
    change (x : relCarrier X) ~[R'] (y : relCarrier Y) ↔
      (x : relCarrier X) ~[S'] (y : relCarrier Y)
    rw [← singleton_mem_lowerRel_singleton (R := R'), hRel, singleton_mem_lowerRel_singleton]

/-- Every directionally atomic relation `R : SetRel (Set X) (Set Y)` is equal to `lowerRel S` for
the relation `S = {(x, y) | {x} ~[R] {y}}` (`lem:cabarel-then-lower`, `main.tex:698-717`). -/
theorem eq_lowerRel_of_isDirectionallyAtomic {X : Type u} {Y : Type v}
    {R : SetRel (Set X) (Set Y)} (hR : IsDirectionallyAtomic R) :
    R = lowerRel {p : X × Y | ({p.1} : Set X) ~[R] ({p.2} : Set Y)} := by
  ext ⟨A, B⟩
  constructor
  · intro hAB a ha
    have hsing : ({a} : Set X) ~[R] B :=
      hR.bimodule (Set.singleton_subset_iff.mpr ha) hAB le_rfl
    obtain ⟨B', hB'Atom, hB'B, haB'⟩ := hR.atomicFounded (Set.isAtom_singleton a) hsing
    obtain ⟨b, rfl⟩ := Set.isAtom_iff.mp hB'Atom
    exact ⟨b, Set.singleton_subset_iff.mp hB'B, haB'⟩
  · intro hAB
    have hA : A = sSup ((fun a ↦ ({a} : Set X)) '' A) := by
      ext x
      simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image]
      constructor
      · intro hx; exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
        exact (Set.mem_singleton_iff.mp hxa).symm ▸ ha
    rw [hA]
    refine hR.leftDisjunctive _ B ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hbB, hab⟩ := hAB a ha
    exact hR.bimodule le_rfl hab (Set.singleton_subset_iff.mpr hbB)

/-- **Lemma (`lem:cabarel-then-lower`, `main.tex:698-702`)**: `lowerFunctor : RelCat ⥤ CABARel` is
full. -/
instance lowerFunctor_full : lowerFunctor.{u}.Full where
  map_surjective {X Y} R := by
    let S : SetRel (relCarrier X) (relCarrier Y) :=
      {p : relCarrier X × relCarrier Y |
        ({p.1} : Set (relCarrier X)) ~[R.rel] ({p.2} : Set (relCarrier Y))}
    refine ⟨RelCat.Hom.ofRel S, ?_⟩
    exact CABARel.Hom.ext (eq_lowerRel_of_isDirectionallyAtomic R.isDirectionallyAtomic).symm

/-- The atoms pseudo-inverse functor `At : CABARel.{u} ⥤ RelCat.{u}`, restricting each directionally
atomic relation to atoms (`main.tex:719-730`). -/
@[expose]
def cabaRelAtomsFunctor : CABARel.{u} ⥤ RelCat.{u} where
  obj L := AtomType L
  map {L L'} R := RelCat.Hom.ofRel {p : AtomType L × AtomType L' | p.1.1 ~[R.rel] p.2.1}
  map_id L := by
    apply RelCat.Hom.ext
    ext ⟨a, b⟩
    change a.1 ≤ b.1 ↔ a = b
    rw [b.2.le_iff_eq a.2.ne_bot]
    exact Subtype.ext_iff.symm
  map_comp {L L' L''} R S := by
    apply RelCat.Hom.ext
    ext ⟨a, c⟩
    constructor
    · rintro ⟨y, hay, hyc⟩
      obtain ⟨y', hy'Atom, hy'le, hay'⟩ := R.isDirectionallyAtomic.atomicFounded a.2 hay
      exact ⟨⟨y', hy'Atom⟩, hay', S.isDirectionallyAtomic.bimodule hy'le hyc le_rfl⟩
    · rintro ⟨b, hab, hbc⟩
      exact ⟨b.1, hab, hbc⟩

@[simp]
theorem cabaRelAtomsFunctor_obj (L : CABARel.{u}) :
    cabaRelAtomsFunctor.obj L = AtomType L :=
  rfl

/-- The forward relation `R_L : L ↛ P(At(L))` given by `x ~[R_L] X ↔ x ≤ sSup (val '' X)`
(`lemma:lower-dense`, `main.tex:737-741`). -/
def cabaRelToPowersetAtoms (L : CABARel.{u}) :
    L ⟶ CABARel.of (Set (AtomType L)) where
  rel := {p : L × Set (AtomType L) | p.1 ≤ sSup (Subtype.val '' p.2)}
  isDirectionallyAtomic :=
    { leftDisjunctive := fun _ _ hs ↦ sSup_le hs
      atomicFounded := fun a X ha haX ↦ by
        obtain ⟨_, ⟨a', ha'X, rfl⟩, haa'⟩ := ha.le_sSup.mp haX
        have heq : a = a'.1 := (a'.2.le_iff_eq ha.ne_bot).mp haa'
        refine ⟨({a'} : Set (AtomType L)), Set.isAtom_singleton a',
          Set.singleton_subset_iff.mpr ha'X, ?_⟩
        change a ≤ sSup (Subtype.val '' ({a'} : Set (AtomType L)))
        rw [Set.image_singleton, sSup_singleton]
        exact heq.le
      bimodule := fun _ _ _ _ hx hxy hY ↦
        hx.trans (hxy.trans (sSup_le_sSup (Set.image_mono hY))) }

/-- The inverse relation `R_L⁻¹ : P(At(L)) ↛ L` given by `X ~[R_L⁻¹] x ↔ sSup (val '' X) ≤ x`
(`lemma:lower-dense`, `main.tex:737-741`). -/
def powersetAtomsToCABARel (L : CABARel.{u}) :
    CABARel.of (Set (AtomType L)) ⟶ L where
  rel := {p : Set (AtomType L) × L | sSup (Subtype.val '' p.1) ≤ p.2}
  isDirectionallyAtomic :=
    { leftDisjunctive := fun S x hS ↦ by
        change sSup (Subtype.val '' sSup S) ≤ x
        rw [Set.sSup_eq_sUnion, Set.image_sUnion]
        refine sSup_le ?_
        rintro _ ⟨_, ⟨X, hXS, rfl⟩, a, haX, rfl⟩
        exact (le_sSup (Set.mem_image_of_mem Subtype.val haX)).trans (hS X hXS)
      atomicFounded := fun A x hA hAx ↦ by
        obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp hA
        have hax : a.1 ≤ x := by
          change sSup (Subtype.val '' ({a} : Set (AtomType L))) ≤ x at hAx
          rwa [Set.image_singleton, sSup_singleton] at hAx
        refine ⟨a.1, a.2, hax, ?_⟩
        change sSup (Subtype.val '' ({a} : Set (AtomType L))) ≤ a.1
        rw [Set.image_singleton, sSup_singleton]
      bimodule := fun _ _ _ _ hX hXx hx ↦
        (sSup_le_sSup (Set.image_mono hX)).trans (hXx.trans hx) }

theorem mem_cabaRelToPowersetAtoms (L : CABARel.{u}) (x : L) (X : Set (AtomType L)) :
    x ~[(cabaRelToPowersetAtoms L).rel] X ↔ x ≤ sSup (Subtype.val '' X) :=
  Iff.rfl

theorem mem_powersetAtomsToCABARel (L : CABARel.{u}) (X : Set (AtomType L)) (x : L) :
    X ~[(powersetAtomsToCABARel L).rel] x ↔ sSup (Subtype.val '' X) ≤ x :=
  Iff.rfl

theorem cabaRelToPowersetAtoms_rel (L : CABARel.{u}) :
    (cabaRelToPowersetAtoms L).rel = {p : L × Set (AtomType L) | p.1 ≤ sSup (Subtype.val '' p.2)} :=
  Set.ext fun ⟨x, X⟩ ↦ mem_cabaRelToPowersetAtoms L x X

theorem powersetAtomsToCABARel_rel (L : CABARel.{u}) :
    (powersetAtomsToCABARel L).rel =
      {p : Set (AtomType L) × L | sSup (Subtype.val '' p.1) ≤ p.2} :=
  Set.ext fun ⟨X, x⟩ ↦ mem_powersetAtomsToCABARel L X x

theorem toPowersetAtoms_comp_fromPowersetAtoms (B : Type u) [CompleteAtomicBooleanAlgebra B] :
    {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} ○
        {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} = leRel B := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨X, hxX, hXy⟩
    exact hxX.trans hXy
  · intro hxy
    refine ⟨{a : AtomType B | a.1 ≤ y}, ?_, ?_⟩
    · have hy : sSup (Subtype.val '' {a : AtomType B | a.1 ≤ y}) = y :=
        CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm_apply_apply y
      change x ≤ sSup (Subtype.val '' {a : AtomType B | a.1 ≤ y})
      rw [hy]
      exact hxy
    · exact sSup_le fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ ha

theorem fromPowersetAtoms_comp_toPowersetAtoms (B : Type u) [CompleteAtomicBooleanAlgebra B] :
    {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} ○
        {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} =
      leRel (Set (AtomType B)) := by
  ext ⟨X, Y⟩
  constructor
  · rintro ⟨x, hXx, hxY⟩
    exact (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm.le_iff_le).mp (hXx.trans hxY)
  · intro hXY
    exact ⟨sSup (Subtype.val '' X), le_rfl, sSup_le_sSup (Set.image_mono hXY)⟩

theorem lowerRel_restrict_atoms_comp_fromPowersetAtoms
    {B B' : Type u} [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'} (hR : IsDirectionallyAtomic R) :
    lowerRel {p : AtomType B × AtomType B' | p.1.1 ~[R] p.2.1} ○
        {p : Set (AtomType B') × B' | sSup (Subtype.val '' p.1) ≤ p.2} =
      {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} ○ R := by
  ext ⟨X, y⟩
  constructor
  · rintro ⟨Y, hXY, hYy⟩
    refine ⟨sSup (Subtype.val '' X), le_rfl, ?_⟩
    refine hR.leftDisjunctive _ y ?_
    rintro _ ⟨a, haX, rfl⟩
    obtain ⟨b, hbY, hab⟩ := hXY a haX
    have hby : b.1 ≤ y :=
      (le_sSup (Set.mem_image_of_mem Subtype.val hbY)).trans hYy
    exact hR.bimodule le_rfl hab hby
  · rintro ⟨x, hXx, hxy⟩
    refine ⟨{b : AtomType B' | b.1 ≤ y}, ?_, sSup_le fun _ ⟨b, hb, hEq⟩ ↦ hEq ▸ hb⟩
    intro a haX
    have hax : a.1 ≤ x :=
      (le_sSup (Set.mem_image_of_mem Subtype.val haX)).trans hXx
    obtain ⟨b, hbAtom, hby, hab⟩ :=
      hR.atomicFounded a.2 (hR.bimodule hax hxy le_rfl)
    exact ⟨⟨b, hbAtom⟩, hby, hab⟩

/-- Explicit isomorphism `L ≅ CABARel.of (Set (AtomType L))` in `CABARel`
(`lemma:lower-dense`, `main.tex:736-756`). -/
@[expose]
def cabaRelIsoPowersetAtoms (L : CABARel.{u}) :
    L ≅ CABARel.of (Set (AtomType L)) where
  hom := cabaRelToPowersetAtoms L
  inv := powersetAtomsToCABARel L
  hom_inv_id := by
    apply CABARel.Hom.ext
    ext ⟨x, y⟩
    constructor
    · rintro ⟨X, hxX, hXy⟩
      rw [mem_cabaRelToPowersetAtoms] at hxX
      rw [mem_powersetAtomsToCABARel] at hXy
      exact hxX.trans hXy
    · intro hxy
      refine ⟨({a : AtomType L | a.1 ≤ y} : Set (AtomType L)), ?_, ?_⟩
      · rw [mem_cabaRelToPowersetAtoms]
        have hy : sSup (Subtype.val '' {a : AtomType L | a.1 ≤ y}) = y :=
          CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm_apply_apply y
        rw [hy]
        exact hxy
      · rw [mem_powersetAtomsToCABARel]
        exact sSup_le fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ ha
  inv_hom_id := by
    apply CABARel.Hom.ext
    ext ⟨X, Y⟩
    constructor
    · rintro ⟨x, hXx, hxY⟩
      rw [mem_powersetAtomsToCABARel] at hXx
      rw [mem_cabaRelToPowersetAtoms] at hxY
      have hle : sSup (Subtype.val '' X) ≤ sSup (Subtype.val '' Y) := hXx.trans hxY
      exact (CompleteAtomicBooleanAlgebra.toSetOfIsAtom.symm.le_iff_le).mp hle
    · intro hXY
      refine ⟨sSup (Subtype.val '' X), ?_, ?_⟩
      · rw [mem_powersetAtomsToCABARel]
      · rw [mem_cabaRelToPowersetAtoms]
        exact sSup_le_sSup (Set.image_mono hXY)

/-- **Lemma (`lemma:lower-dense`, `main.tex:732-735`)**: `lowerFunctor : RelCat ⥤ CABARel` is
essentially surjective. -/
instance lowerFunctor_essSurj : lowerFunctor.{u}.EssSurj where
  mem_essImage L := ⟨(AtomType L : RelCat.{u}), ⟨(cabaRelIsoPowersetAtoms L).symm⟩⟩

/-- The unit isomorphism `𝟭 RelCat ≅ lowerFunctor ⋙ cabaRelAtomsFunctor`. -/
noncomputable def cabaRelUnitIso :
    𝟭 RelCat.{u} ≅ lowerFunctor.{u} ⋙ cabaRelAtomsFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦ RelCat.graphFunctor.mapIso (Equiv.toIso (setAtomEquiv (relCarrier X))))
    (fun {X Y} R ↦ by
      apply RelCat.Hom.ext
      ext ⟨x, b⟩
      let x' : relCarrier X := x
      let b' : AtomType (Set (relCarrier Y)) := b
      let R' : SetRel (relCarrier X) (relCarrier Y) := R.rel
      obtain ⟨y, hy⟩ := Set.isAtom_iff.mp b'.prop
      have hb : b' = setAtomEquiv (relCarrier Y) y := by
        apply Subtype.ext
        rw [setAtomEquiv_apply_val]
        exact hy
      constructor
      · rintro ⟨y', hxy', hy'eq⟩
        have hy'eq' : setAtomEquiv (relCarrier Y) y' = b' := hy'eq
        have hEq : y' = y := (setAtomEquiv (relCarrier Y)).injective (hy'eq'.trans hb)
        subst hEq
        refine ⟨setAtomEquiv (relCarrier X) x', rfl, ?_⟩
        change (setAtomEquiv (relCarrier X) x').1 ~[lowerRel R'] b'.1
        rw [setAtomEquiv_apply_val, hy]
        exact singleton_mem_lowerRel_singleton.mpr hxy'
      · rintro ⟨a, haeq, hab⟩
        let a' : AtomType (Set (relCarrier X)) := a
        have ha : a' = setAtomEquiv (relCarrier X) x' := haeq.symm
        refine ⟨y, ?_, hb.symm⟩
        have hab' : ({x'} : Set (relCarrier X)) ~[lowerRel R'] ({y} : Set (relCarrier Y)) := by
          have h1 : a'.1 = ({x'} : Set (relCarrier X)) := by
            rw [ha, setAtomEquiv_apply_val]
          have h2 : b'.1 = ({y} : Set (relCarrier Y)) := hy
          rw [← h1, ← h2]
          exact hab
        exact singleton_mem_lowerRel_singleton.mp hab')

/-- The counit isomorphism `cabaRelAtomsFunctor ⋙ lowerFunctor ≅ 𝟭 CABARel`. -/
def cabaRelCounitIso :
    cabaRelAtomsFunctor.{u} ⋙ lowerFunctor.{u} ≅ 𝟭 CABARel.{u} :=
  NatIso.ofComponents
    (fun L ↦ (cabaRelIsoPowersetAtoms L).symm)
    (fun {L L'} R ↦ by
      apply CABARel.Hom.ext
      ext ⟨X, y⟩
      let X₀ : Set (AtomType L) := X
      constructor
      · rintro ⟨Y, hXY, hYy⟩
        let Y₀ : Set (AtomType L') := Y
        have hYy' : sSup (Subtype.val '' Y₀) ≤ y := (mem_powersetAtomsToCABARel L' Y₀ y).mp hYy
        refine ⟨sSup (Subtype.val '' X₀), (mem_powersetAtomsToCABARel L X₀ _).mpr le_rfl, ?_⟩
        refine R.isDirectionallyAtomic.leftDisjunctive _ y ?_
        rintro _ ⟨a, haX, rfl⟩
        obtain ⟨b, hbY, hab⟩ := hXY a haX
        have hby : b.1 ≤ y :=
          (le_sSup (Set.mem_image_of_mem Subtype.val hbY)).trans hYy'
        exact R.isDirectionallyAtomic.bimodule le_rfl hab hby
      · rintro ⟨x, hXx, hxy⟩
        have hXx' : sSup (Subtype.val '' X₀) ≤ x := (mem_powersetAtomsToCABARel L X₀ x).mp hXx
        let Y₀ : Set (AtomType L') := {b : AtomType L' | b.1 ≤ y}
        refine ⟨Y₀, ?_, ?_⟩
        · intro a haX
          have hax : a.1 ≤ x :=
            (le_sSup (Set.mem_image_of_mem Subtype.val haX)).trans hXx'
          obtain ⟨b, hbAtom, hby, hab⟩ :=
            R.isDirectionallyAtomic.atomicFounded a.2
              (R.isDirectionallyAtomic.bimodule hax hxy le_rfl)
          exact ⟨⟨b, hbAtom⟩, hby, hab⟩
        · exact (mem_powersetAtomsToCABARel L' Y₀ y).mpr
            (sSup_le fun _ ⟨b, hb, hEq⟩ ↦ hEq ▸ hb))

/-- **Theorem (`theorem:cabarel-preduality`, `main.tex:758-761`)**: `RelCat.{u} ≌ CABARel.{u}`. -/
noncomputable def cabaRelPreduality : RelCat.{u} ≌ CABARel.{u} :=
  CategoryTheory.Equivalence.mk lowerFunctor cabaRelAtomsFunctor cabaRelUnitIso cabaRelCounitIso

/-- `lowerFunctor` is an equivalence of categories. -/
instance lowerFunctor_isEquivalence : lowerFunctor.{u}.IsEquivalence :=
  cabaRelPreduality.isEquivalence_functor

/-- **Theorem (Relational Tarski duality, `theorem:rel-tarski`, `main.tex:771-774`)**:
`RelCat.{u}ᵒᵖ ≌ CABARel.{u}`, obtained by composing `lowerFunctor` with the formal duality
`RelCat.opEquivalence.symm : RelCatᵒᵖ ≌ RelCat`. -/
noncomputable def relationalTarskiDuality : RelCat.{u}ᵒᵖ ≌ CABARel.{u} :=
  RelCat.opEquivalence.symm.trans cabaRelPreduality

/-! ## Extension of Tarski Duality (Diagram 1) -/

/-- The relation `j(f*)` associated to a CABA morphism `f* : B ⟶ B'`, defined by
`b ~[j(f*)] b' ↔ b ≤ f_!(b')` (`main.tex:791-796`). -/
noncomputable def cabaHomToRel {B B' : CABA.{u}} (f : B ⟶ B') : SetRel B B' :=
  {p : B × B' | p.1 ≤ CABA.leftAdjoint f p.2}

theorem mem_cabaHomToRel {B B' : CABA.{u}} {f : B ⟶ B'} {b : B} {b' : B'} :
    b ~[cabaHomToRel f] b' ↔ b ≤ CABA.leftAdjoint f b' :=
  Iff.rfl

/-- `cabaHomToRel f` is directionally atomic (`lemma:j-faithful`, `main.tex:804-815`). -/
theorem isDirectionallyAtomic_cabaHomToRel {B B' : CABA.{u}} (f : B ⟶ B') :
    IsDirectionallyAtomic (cabaHomToRel f) where
  leftDisjunctive _ _ hs := sSup_le hs
  atomicFounded x y hx hxy := by
    have hy : y = sSup {a : B' | IsAtom a ∧ a ≤ y} := (sSup_atoms_le_eq y).symm
    have hle : x ≤ sSup (CABA.leftAdjoint f '' {a : B' | IsAtom a ∧ a ≤ y}) := by
      have hsup : CABA.leftAdjoint f y =
          sSup (CABA.leftAdjoint f '' {a : B' | IsAtom a ∧ a ≤ y}) := by
        conv_lhs => rw [hy]
        exact (CABA.leftAdjoint_gc f).l_sSup_eq_sSup_image
      exact hsup ▸ hxy
    obtain ⟨_, ⟨a, ⟨haAtom, hay⟩, rfl⟩, hxa⟩ := hx.le_sSup.mp hle
    exact ⟨a, haAtom, hay, hxa⟩
  bimodule _ _ _ _ hx hxy hy :=
    hx.trans (hxy.trans ((CABA.leftAdjoint_gc f).monotone_l hy))

/-- The embedding functor `j : CABA.{u} ⥤ CABARel.{u}` (`main.tex:791-796, 817-842`). -/
@[expose]
noncomputable def cabaToCABARel : CABA.{u} ⥤ CABARel.{u} where
  obj B := CABARel.of B
  map f := ⟨cabaHomToRel f, isDirectionallyAtomic_cabaHomToRel f⟩
  map_id B := by
    apply CABARel.Hom.ext
    ext ⟨x, y⟩
    simp only [CABARel.rel_id, mem_leRel, mem_cabaHomToRel, CABA.leftAdjoint_id]
  map_comp f g := by
    apply CABARel.Hom.ext
    ext ⟨x, z⟩
    constructor
    · intro hxz
      rw [mem_cabaHomToRel, CABA.leftAdjoint_comp] at hxz
      exact ⟨CABA.leftAdjoint g z, hxz, le_rfl⟩
    · rintro ⟨y, hxy, hyz⟩
      rw [mem_cabaHomToRel, CABA.leftAdjoint_comp]
      exact hxy.trans ((CABA.leftAdjoint_gc f).monotone_l hyz)

/-- **Lemma (`lemma:j-faithful`, `main.tex:799-802`)**: `j : CABA ⥤ CABARel` is faithful. -/
instance cabaToCABARel_faithful : cabaToCABARel.{u}.Faithful where
  map_injective {B B'} f g h := by
    have hRel : cabaHomToRel f = cabaHomToRel g := congrArg CABARel.Hom.rel h
    have hAdj : ∀ y : B', CABA.leftAdjoint f y = CABA.leftAdjoint g y := fun y ↦ by
      apply le_antisymm
      · have h1 : CABA.leftAdjoint f y ~[cabaHomToRel f] y := le_rfl
        rw [hRel] at h1
        exact h1
      · have h2 : CABA.leftAdjoint g y ~[cabaHomToRel g] y := le_rfl
        rw [← hRel] at h2
        exact h2
    ext x
    exact (CABA.leftAdjoint_gc f).u_unique (CABA.leftAdjoint_gc g) hAdj

/-- **Lemma (`lemma:j-faithful`, `main.tex:799-802`)**: `j : CABA ⥤ CABARel` is
injective-on-objects. -/
theorem cabaToCABARel_obj_injective : Function.Injective cabaToCABARel.{u}.obj := by
  rintro ⟨B₁, s₁⟩ ⟨B₂, s₂⟩ h
  cases h
  rfl

/-- **Lemma (`main.tex:852-854`)**: `RelCat.graphFunctor : Type u ⥤ RelCat.{u}` is faithful
(recalled directly from Mathlib's `CategoryTheory.RelCat.graphFunctor_faithful`). -/
theorem graphFunctor_faithful : RelCat.graphFunctor.{u}.Faithful :=
  RelCat.graphFunctor_faithful

/-- **Lemma (`main.tex:852-854`)**: `RelCat.graphFunctor : Type u ⥤ RelCat.{u}` is
injective-on-objects. -/
theorem graphFunctor_obj_injective : Function.Injective RelCat.graphFunctor.{u}.obj :=
  fun _ _ h ↦ h

/-- **Diagram (1) (`diagram:reltarski-extends-tarski`, `main.tex:781-788, 860-864`)**:
Relational Tarski duality extends Tarski duality strictly on objects and morphisms:
`powersetFunctor ⋙ cabaToCABARel = RelCat.graphFunctor.op ⋙ RelCat.unopFunctor ⋙ lowerFunctor`. -/
theorem relTarski_extends_tarski :
    powersetFunctor.{u} ⋙ cabaToCABARel.{u} =
      RelCat.graphFunctor.{u}.op ⋙ RelCat.unopFunctor.{u} ⋙ lowerFunctor.{u} := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun {Y X} f ↦ ?_)
  refine heq_of_eq ?_
  apply CABARel.Hom.ext
  ext ⟨A, B⟩
  change A ≤ CABA.leftAdjoint (powersetFunctor.map f) B ↔
    A ~[lowerRel (Function.graph (f.unop : X.unop → Y.unop)).inv] B
  have hL : CABA.leftAdjoint (powersetFunctor.map f) B = (f.unop : X.unop → Y.unop) '' B :=
    (CABA.leftAdjoint_gc (powersetFunctor.map f)).l_unique
      (fun _ _ ↦ Set.image_subset_iff) fun _ ↦ rfl
  rw [hL]
  constructor
  · intro h y hyA
    obtain ⟨x, hxB, hfx⟩ := h hyA
    exact ⟨x, hxB, hfx⟩
  · intro h y hyA
    obtain ⟨x, hxB, hfx⟩ := h y hyA
    exact ⟨x, hxB, hfx⟩

/-- Diagram (1) as a natural isomorphism of functors. -/
noncomputable def relTarski_extends_tarski_iso :
    powersetFunctor.{u} ⋙ cabaToCABARel.{u} ≅
      RelCat.graphFunctor.{u}.op ⋙ RelCat.unopFunctor.{u} ⋙ lowerFunctor.{u} :=
  eqToIso relTarski_extends_tarski

/-! ## Section 4.1: Sketch of a Formal System -/

section FormalSystem

/-- Consequence rule (`main.tex:881-889`): if `φ' ⊆ φ`, `φ ~[L(R)] ψ`, and `ψ ⊆ ψ'`, then
`φ' ~[L(R)] ψ'`. -/
theorem simulates_consequence {X : Type u} {Y : Type v} {R : SetRel X Y}
    {φ' φ : Set X} {ψ ψ' : Set Y}
    (hφ : φ' ⊆ φ) (hsim : φ ~[lowerRel R] ψ) (hψ : ψ ⊆ ψ') :
    φ' ~[lowerRel R] ψ' :=
  (isDirectionallyAtomic_lowerRel R).bimodule hφ hsim hψ

/-- Left disjunction rule (`main.tex:894-901`): if `φ₁ ~[L(R)] ψ` and `φ₂ ~[L(R)] ψ`, then
`(φ₁ ∪ φ₂) ~[L(R)] ψ`. -/
theorem simulates_or_left {X : Type u} {Y : Type v} {R : SetRel X Y}
    {φ₁ φ₂ : Set X} {ψ : Set Y}
    (h₁ : φ₁ ~[lowerRel R] ψ) (h₂ : φ₂ ~[lowerRel R] ψ) :
    (φ₁ ∪ φ₂) ~[lowerRel R] ψ := by
  have h := (isDirectionallyAtomic_lowerRel R).leftDisjunctive {φ₁, φ₂} ψ
    (by rintro A (rfl | rfl) <;> assumption)
  simpa only [sSup_pair] using h

/-- Infinitary left disjunction rule for `lowerRel R`. -/
theorem simulates_iSup_left {X : Type u} {Y : Type v} {R : SetRel X Y}
    {ι : Sort*} {φ : ι → Set X} {ψ : Set Y}
    (h : ∀ i, φ i ~[lowerRel R] ψ) :
    (⋃ i, φ i) ~[lowerRel R] ψ :=
  (isDirectionallyAtomic_lowerRel R).leftDisjunctive.iSup h

/-- Composition rule (`main.tex:910-915`): if `φ ~[L(R)] ψ` and `ψ ~[L(S)] χ`, then
`φ ~[L(R ○ S)] χ`. -/
theorem simulates_comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X Y} {S : SetRel Y Z} {φ : Set X} {ψ : Set Y} {χ : Set Z}
    (h₁ : φ ~[lowerRel R] ψ) (h₂ : ψ ~[lowerRel S] χ) :
    φ ~[lowerRel (R ○ S)] χ := by
  rw [lowerRel_comp]
  exact ⟨ψ, h₁, h₂⟩

/-- Identity introduction rule (`main.tex:917-921`): `φ ⊆ ψ` implies `φ ~[L(id)] ψ`. -/
theorem simulates_id_intro {X : Type u} {φ ψ : Set X} (h : φ ⊆ ψ) :
    φ ~[lowerRel SetRel.id] ψ := by
  rw [lowerRel_id]
  exact h

/-- Identity elimination rule (`main.tex:923-927`): `φ ~[L(id)] ψ` implies `φ ⊆ ψ`. -/
theorem simulates_id_elim {X : Type u} {φ ψ : Set X} (h : φ ~[lowerRel SetRel.id] ψ) :
    φ ⊆ ψ := by
  rw [lowerRel_id] at h
  exact h

end FormalSystem

end Papers.arxiv_2605_06533

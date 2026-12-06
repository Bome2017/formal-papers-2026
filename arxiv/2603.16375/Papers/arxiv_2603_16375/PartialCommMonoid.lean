/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Order

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Partial Commutative Monoids

Formalization of Section 2 of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375`, v1).

## Main declarations

* `kleeneEq`, `venturiEq`: Kleene equality `≃` and directed definedness equality `≾` on `Option`.
* `PartialCommMonoid`: partial commutative monoid `(E, ⊕, 0)` with `Orth` and `extLE`.
* `PCMHom`, `instCategoryPartialCommMonoid`: category `PCM` of partial commutative monoids.
* `ExtensionOrder`, `le_cong`: extension preorder `(E, ≤)` and monotonicity of `(- ⊕ b)`.
* `pcmOne`, `pcmTwo`, `pcmThree`, `powersetPCM`, `prodPCM`, `rwPCM`, `intervalPCM`,
  `deviceQuantPCM`, `natMaxPCM`, `natPlusPCM`, `joinSemilatticePCM`, `addCommMonoidPCM`:
  concrete PCM constructions from the paper.
* `IsSeparationAlgebra`, `extWitness_unique`, `EffectAlgebra`,
  `EffectAlgebra.isSeparationAlgebra`, `EffectAlgebra.le_top`: separation and effect algebras.

## Source correspondence

* `kleeneEq`, `venturiEq`: Section 2, Definition 1 (`arxivmain.tex` L826–829).
* `PartialCommMonoid`: Section 2, Definition 2 (`arxivmain.tex` L831–842).
* `PCMHom`, `instCategoryPartialCommMonoid`: Section 2, Definition 3 (`arxivmain.tex` L846–854).
* `ExtensionOrder`: Section 2, Definition 4 (`arxivmain.tex` L856–859).
* `le_cong`: Section 2, Lemma 1 (`arxivmain.tex` L868–875).
* `pcmOne`..`joinSemilatticePCM`: Examples 1–3 (`arxivmain.tex` L879–895), Definition 5
  (`arxivmain.tex` L897–906), Examples 7–11 (`arxivmain.tex` L1093–1148), and Example 14
  (`arxivmain.tex` L1368–1382).
* `IsSeparationAlgebra`, `EffectAlgebra`: Section 2, Definitions 6–7 (`arxivmain.tex` L927–935).

## Formalization notes

See `README.md` (`## Formalization Notes`) for notes on `L931–935`
(the prose claim that every separation algebra's extension preorder is a poset and the omission
of Foulis–Bennett's zero-one axiom in the stated effect-algebra definition, illustrated on
`(ℤ, +, 0)`).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe u v w

/-! ### Kleene and directed partial equalities -/

/-- Kleene equality `x ≃ y`: if either side is defined, both are defined and equal. -/
@[expose]
def kleeneEq {α : Type*} (x y : Option α) : Prop := x = y

@[simp]
theorem kleeneEq_iff {α : Type*} (x y : Option α) : kleeneEq x y ↔ x = y := Iff.rfl

/-- Directed partial equality `x ≾ y`: whenever `x` is defined (`some a`), so is `y` and
`y = some a`. -/
@[expose]
def venturiEq {α : Type*} (x y : Option α) : Prop :=
  ∀ a : α, x = some a → y = some a

theorem venturiEq_iff {α : Type*} (x y : Option α) :
    venturiEq x y ↔ ∀ a : α, x = some a → y = some a := Iff.rfl

@[simp]
theorem venturiEq_none {α : Type*} (y : Option α) : venturiEq none y := by
  intro a h; cases h

@[simp]
theorem venturiEq_some_left {α : Type*} (a : α) (y : Option α) :
    venturiEq (some a) y ↔ y = some a :=
  ⟨fun h ↦ h a rfl, fun h _ hx ↦ by cases hx; exact h⟩

theorem venturiEq_refl {α : Type*} (x : Option α) : venturiEq x x := fun _ h ↦ h

theorem venturiEq_trans {α : Type*} {x y z : Option α}
    (hxy : venturiEq x y) (hyz : venturiEq y z) : venturiEq x z :=
  fun a ha ↦ hyz a (hxy a ha)

/-! ### Partial commutative monoids and homomorphisms -/

/-- A partial commutative monoid `(E, ⊕, 0)` with partial binary addition `add?` and unit `zero`. -/
structure PartialCommMonoid : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The identity element `0`. -/
  zero : carrier
  /-- The partial binary operation `a ⊕ b`. -/
  add? : carrier → carrier → Option carrier
  /-- Commutativity `a ⊕ b ≃ b ⊕ a`. -/
  add?_comm (a b : carrier) : add? a b = add? b a
  /-- Right unit law `a ⊕ 0 = some a`. -/
  add?_zero (a : carrier) : add? a zero = some a
  /-- Associativity `(a ⊕ b) ⊕ c ≃ a ⊕ (b ⊕ c)`. -/
  add?_assoc (a b c : carrier) :
    (add? a b).bind (fun d ↦ add? d c) = (add? b c).bind (fun d ↦ add? a d)

instance : CoeSort PartialCommMonoid.{u} (Type u) := ⟨PartialCommMonoid.carrier⟩

namespace PartialCommMonoid

variable {E : PartialCommMonoid.{u}}

/-- Left unit law `0 ⊕ a = some a`. -/
@[simp]
theorem zero_add? (a : E) : E.add? E.zero a = some a := by
  rw [E.add?_comm, E.add?_zero]

scoped[Papers.arxiv_2603_16375] attribute [simp] PartialCommMonoid.add?_zero

/-- Orthogonality `a ⊥ b`: `a ⊕ b` is defined. -/
@[expose]
def Orth (E : PartialCommMonoid.{u}) (a b : E) : Prop := (E.add? a b).isSome

theorem orth_iff (a b : E) : E.Orth a b ↔ ∃ c : E, E.add? a b = some c :=
  Option.isSome_iff_exists

theorem orth_comm {a b : E} (h : E.Orth a b) : E.Orth b a := by
  simpa [Orth, E.add?_comm a b] using h

theorem orth_comm_iff (a b : E) : E.Orth a b ↔ E.Orth b a :=
  ⟨orth_comm, orth_comm⟩

@[simp]
theorem orth_zero (a : E) : E.Orth a E.zero := (E.orth_iff a E.zero).mpr ⟨a, E.add?_zero a⟩

@[simp]
theorem zero_orth (a : E) : E.Orth E.zero a := (E.orth_iff E.zero a).mpr ⟨a, E.zero_add? a⟩

/-- The defined sum `a ⊕ b` when `E.Orth a b` holds. -/
@[expose]
def add (E : PartialCommMonoid.{u}) {a b : E} (h : E.Orth a b) : E :=
  Option.get (E.add? a b) h

theorem add?_eq_some_add {a b : E} (h : E.Orth a b) : E.add? a b = some (E.add h) :=
  (Option.some_get h).symm

theorem add_eq_of_add?_eq_some {a b c : E} (h : E.add? a b = some c) :
    E.add ((E.orth_iff a b).mpr ⟨c, h⟩) = c := by
  have hget : E.add? a b = some (E.add ((E.orth_iff a b).mpr ⟨c, h⟩)) :=
    add?_eq_some_add ((E.orth_iff a b).mpr ⟨c, h⟩)
  exact Option.some.inj (hget.symm.trans h)

theorem add_comm_eq {a b : E} (hab : E.Orth a b) :
    E.add hab = E.add (orth_comm hab) := by
  apply add_eq_of_add?_eq_some
  rw [E.add?_comm]
  exact add?_eq_some_add (orth_comm hab)

@[simp]
theorem add_zero_eq (a : E) : E.add (E.orth_zero a) = a :=
  add_eq_of_add?_eq_some (E.add?_zero a)

@[simp]
theorem zero_add_eq (a : E) : E.add (E.zero_orth a) = a :=
  add_eq_of_add?_eq_some (E.zero_add? a)

theorem add?_bind_left_some {a b c d : E} (hab : E.add? a b = some d) :
    (E.add? a b).bind (fun x ↦ E.add? x c) = E.add? d c := by
  rw [hab]; rfl

theorem add?_bind_right_some {a b c d : E} (hbc : E.add? b c = some d) :
    (E.add? b c).bind (fun x ↦ E.add? a x) = E.add? a d := by
  rw [hbc]; rfl

theorem orth_assoc_right {a b c : E} (hab : E.Orth a b) (hc : E.Orth (E.add hab) c) :
    E.Orth b c := by
  have h1 : (E.add? a b).bind (fun x ↦ E.add? x c) = some (E.add hc) := by
    rw [add?_eq_some_add hab]; exact add?_eq_some_add hc
  rw [E.add?_assoc] at h1
  cases hbc : E.add? b c with
  | none => rw [hbc] at h1; cases h1
  | some d => exact (E.orth_iff b c).mpr ⟨d, hbc⟩

theorem orth_assoc_left {a b c : E} (hbc : E.Orth b c) (ha : E.Orth a (E.add hbc)) :
    E.Orth a b := by
  have h1 : (E.add? b c).bind (fun x ↦ E.add? a x) = some (E.add ha) := by
    rw [add?_eq_some_add hbc]; exact add?_eq_some_add ha
  rw [← E.add?_assoc] at h1
  cases hab : E.add? a b with
  | none => rw [hab] at h1; cases h1
  | some d => exact (E.orth_iff a b).mpr ⟨d, hab⟩

theorem add_assoc_eq {a b c : E} (hab : E.Orth a b) (hc : E.Orth (E.add hab) c)
    (hbc : E.Orth b c := orth_assoc_right hab hc)
    (ha : E.Orth a (E.add hbc) := by
      have h1 : (E.add? a b).bind (fun x ↦ E.add? x c) = some (E.add hc) := by
        rw [add?_eq_some_add hab]; exact add?_eq_some_add hc
      rw [E.add?_assoc, add?_eq_some_add hbc] at h1
      exact (E.orth_iff a (E.add hbc)).mpr ⟨E.add hc, h1⟩) :
    E.add hc = E.add ha := by
  have h1 : (E.add? a b).bind (fun x ↦ E.add? x c) = some (E.add hc) := by
    rw [add?_eq_some_add hab]; exact add?_eq_some_add hc
  rw [E.add?_assoc, add?_eq_some_add hbc] at h1
  exact (add_eq_of_add?_eq_some h1).symm

/-- The extension preorder relation on `E`: `a ≤ b` iff `∃ c, a ⊕ c = some b`. -/
@[expose]
def extLE (E : PartialCommMonoid.{u}) (a b : E) : Prop :=
  ∃ c : E, E.add? a c = some b

theorem extLE_iff (a b : E) : E.extLE a b ↔ ∃ c : E, E.add? a c = some b := Iff.rfl

@[simp]
theorem extLE_refl (a : E) : E.extLE a a := ⟨E.zero, E.add?_zero a⟩

@[simp]
theorem zero_extLE (a : E) : E.extLE E.zero a := ⟨a, E.zero_add? a⟩

theorem extLE_trans {a b c : E} (hab : E.extLE a b) (hbc : E.extLE b c) : E.extLE a c := by
  rcases hab with ⟨u, hu⟩
  rcases hbc with ⟨v, hv⟩
  have h1 : (E.add? a u).bind (fun x ↦ E.add? x v) = some c := by
    rw [hu]; exact hv
  rw [E.add?_assoc] at h1
  cases huv : E.add? u v with
  | none => rw [huv] at h1; cases h1
  | some w =>
    rw [huv] at h1
    exact ⟨w, h1⟩

theorem extLE_add_left {a b : E} (h : E.Orth a b) : E.extLE a (E.add h) :=
  ⟨b, add?_eq_some_add h⟩

theorem extLE_add_right {a b : E} (h : E.Orth a b) : E.extLE b (E.add h) :=
  ⟨a, by rw [E.add?_comm]; exact add?_eq_some_add h⟩

/-- Monotonicity of `(- ⊕ b)` with respect to the extension preorder (Lemma `lem:leqslant-cong`). -/
theorem le_cong {x y b : E} (hxy : E.extLE x y) (hyb : E.Orth y b) :
    ∃ hxb : E.Orth x b, E.extLE (E.add hxb) (E.add hyb) := by
  rcases hxy with ⟨c, hc⟩
  have h1 : (E.add? x c).bind (fun z ↦ E.add? z b) = some (E.add hyb) := by
    rw [hc]; exact add?_eq_some_add hyb
  rw [E.add?_assoc, E.add?_comm c b, ← E.add?_assoc] at h1
  cases hxb? : E.add? x b with
  | none => rw [hxb?] at h1; cases h1
  | some d =>
    rw [hxb?] at h1
    have hxb : E.Orth x b := (E.orth_iff x b).mpr ⟨d, hxb?⟩
    refine ⟨hxb, c, ?_⟩
    simpa [add_eq_of_add?_eq_some hxb?] using h1

end PartialCommMonoid

/-- Type wrapper equipping a PCM `E` with its canonical extension preorder as a `Preorder`
(and hence as a thin `Category` via `Preorder.smallCategory`). -/
@[ext]
structure ExtensionOrder (E : PartialCommMonoid.{u}) : Type u where
  /-- The underlying element of the partial commutative monoid. -/
  val : E

namespace ExtensionOrder

variable {E : PartialCommMonoid.{u}}

instance : Preorder (ExtensionOrder E) where
  le a b := E.extLE a.val b.val
  le_refl a := E.extLE_refl a.val
  le_trans _ _ _ := E.extLE_trans

@[simp]
theorem le_iff (a b : ExtensionOrder E) : a ≤ b ↔ E.extLE a.val b.val := Iff.rfl

theorem of_le_of (a b : E) : (⟨a⟩ : ExtensionOrder E) ≤ ⟨b⟩ ↔ E.extLE a b := Iff.rfl

instance : OrderBot (ExtensionOrder E) where
  bot := ⟨E.zero⟩
  bot_le a := E.zero_extLE a.val

@[simp]
theorem bot_val : (⊥ : ExtensionOrder E).val = E.zero := rfl

end ExtensionOrder

/-- A homomorphism of partial commutative monoids `f : E → E'`, preserving `0` and
satisfying `f(a ⊕ b) ≾ f(a) ⊕ f(b)`. -/
structure PCMHom (E F : PartialCommMonoid.{u}) : Type u where
  /-- The underlying function. -/
  toFun : E → F
  /-- Preservation of zero. -/
  map_zero' : toFun E.zero = F.zero
  /-- Preservation of defined partial sums. -/
  map_add?' : ∀ {a b c : E}, E.add? a b = some c → F.add? (toFun a) (toFun b) = some (toFun c)

instance {E F : PartialCommMonoid.{u}} : FunLike (PCMHom E F) E F where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    dsimp only at h
    subst h
    rfl

namespace PCMHom

variable {E F G : PartialCommMonoid.{u}}

@[ext]
theorem ext {f g : PCMHom E F} (h : ∀ a : E, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : E → F) (hz ha) : ((mk f hz ha : PCMHom E F) : E → F) = f := rfl

@[simp]
theorem map_zero (f : PCMHom E F) : f E.zero = F.zero := f.map_zero'

theorem map_add? (f : PCMHom E F) {a b c : E} (h : E.add? a b = some c) :
    F.add? (f a) (f b) = some (f c) := f.map_add?' h

theorem map_orth (f : PCMHom E F) {a b : E} (h : E.Orth a b) : F.Orth (f a) (f b) :=
  (F.orth_iff (f a) (f b)).mpr ⟨f (E.add h), f.map_add? (PartialCommMonoid.add?_eq_some_add h)⟩

theorem map_add (f : PCMHom E F) {a b : E} (h : E.Orth a b) :
    f (E.add h) = F.add (f.map_orth h) := by
  symm
  exact PartialCommMonoid.add_eq_of_add?_eq_some (f.map_add? (PartialCommMonoid.add?_eq_some_add h))

theorem map_extLE (f : PCMHom E F) {a b : E} (h : E.extLE a b) : F.extLE (f a) (f b) := by
  rcases h with ⟨c, hc⟩
  exact ⟨f c, f.map_add? hc⟩

/-- The identity homomorphism of PCMs. -/
@[expose]
def id (E : PartialCommMonoid.{u}) : PCMHom E E where
  toFun a := a
  map_zero' := rfl
  map_add?' h := h

@[simp]
theorem id_apply (E : PartialCommMonoid.{u}) (a : E) : PCMHom.id E a = a := rfl

/-- Composition of PCM homomorphisms. -/
@[expose]
def comp (g : PCMHom F G) (f : PCMHom E F) : PCMHom E G where
  toFun a := g (f a)
  map_zero' := by simp
  map_add?' h := g.map_add? (f.map_add? h)

@[simp]
theorem comp_apply (g : PCMHom F G) (f : PCMHom E F) (a : E) :
    PCMHom.comp g f a = g (f a) := rfl

end PCMHom

/-- The category `PCM` of partial commutative monoids and their homomorphisms. -/
instance instCategoryPartialCommMonoid : Category PartialCommMonoid.{u} where
  Hom E F := PCMHom E F
  id := PCMHom.id
  comp f g := PCMHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp]
theorem pcm_id_apply (E : PartialCommMonoid.{u}) (a : E) :
    DFunLike.coe (F := PCMHom E E) (𝟙 E) a = a := rfl

@[simp]
theorem pcm_comp_apply {E F G : PartialCommMonoid.{u}} (f : E ⟶ F) (g : F ⟶ G) (a : E) :
    DFunLike.coe (F := PCMHom E G) (f ≫ g) a =
      DFunLike.coe (F := PCMHom F G) g (DFunLike.coe (F := PCMHom E F) f a) := rfl

/-! ### Examples of partial commutative monoids -/

/-- Example `pcmone`: the singleton PCM `1` with unique total operation. -/
@[expose]
def pcmOne : PartialCommMonoid.{u} where
  carrier := PUnit.{u + 1}
  zero := PUnit.unit
  add? _ _ := some PUnit.unit
  add?_comm _ _ := rfl
  add?_zero _ := rfl
  add?_assoc _ _ _ := rfl

@[simp]
theorem pcmOne_add? (a b : pcmOne.{u}) : pcmOne.add? a b = some PUnit.unit := rfl

/-- Example `pcm2`: the two-element PCM `2` on `ULift Bool` (`false = 0`, `true = 1`),
with `1 ⊕ 1` undefined. -/
@[expose]
def pcmTwo : PartialCommMonoid.{u} where
  carrier := ULift.{u} Bool
  zero := ⟨false⟩
  add? a b := match a.down, b.down with
    | false, false => some ⟨false⟩
    | false, true => some ⟨true⟩
    | true, false => some ⟨true⟩
    | true, true => none
  add?_comm a b := by cases a with | up a => cases b with | up b => cases a <;> cases b <;> rfl
  add?_zero a := by cases a with | up a => cases a <;> rfl
  add?_assoc a b c := by
    cases a with | up a => cases b with | up b => cases c with | up c =>
    cases a <;> cases b <;> cases c <;> rfl

/-- The grade `0` element of `pcmTwo`. -/
@[expose]
def pcmTwoZero : pcmTwo.{u} := ⟨false⟩

/-- The grade `1` element of `pcmTwo`. -/
@[expose]
def pcmTwoOne : pcmTwo.{u} := ⟨true⟩

@[simp]
theorem pcmTwo_zero_eq : pcmTwo.{u}.zero = pcmTwoZero.{u} := rfl

@[simp]
theorem pcmTwo_add?_zero_left (a : pcmTwo.{u}) : pcmTwo.add? pcmTwoZero a = some a := by
  cases a with | up a => cases a <;> rfl

@[simp]
theorem pcmTwo_add?_zero_right (a : pcmTwo.{u}) : pcmTwo.add? a pcmTwoZero = some a := by
  cases a with | up a => cases a <;> rfl

@[simp]
theorem pcmTwo_add?_one_one : pcmTwo.add? pcmTwoOne.{u} pcmTwoOne.{u} = none := rfl

@[simp]
theorem pcmTwo_orth_iff (a b : pcmTwo.{u}) :
    pcmTwo.Orth a b ↔ ¬ (a = pcmTwoOne ∧ b = pcmTwoOne) := by
  cases a with | up a => cases b with | up b =>
  cases a <;> cases b <;> simp [PartialCommMonoid.Orth, pcmTwo, pcmTwoOne]

@[simp]
theorem pcmTwo_extLE_iff (a b : pcmTwo.{u}) :
    pcmTwo.extLE a b ↔ (a = pcmTwoZero ∨ a = b) := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  cases a <;> cases b
  · exact iff_of_true (pcmTwo.extLE_refl _) (Or.inl rfl)
  · exact iff_of_true ⟨⟨true⟩, rfl⟩ (Or.inl rfl)
  · simp only [PartialCommMonoid.extLE, pcmTwo, pcmTwoZero, ULift.up.injEq,
      Bool.true_eq_false, false_or]
    constructor
    · rintro ⟨⟨x⟩, hx⟩; cases x <;> cases hx
    · intro h; cases h
  · exact iff_of_true (pcmTwo.extLE_refl _) (Or.inr rfl)

/-- Example `powersetpcm`: the powerset PCM `(P(X), ⊎, ∅)` of disjoint union. -/
@[expose]
noncomputable def powersetPCM (X : Type u) : PartialCommMonoid.{u} where
  carrier := Set X
  zero := ∅
  add? S T := @ite _ (Disjoint S T) (Classical.propDecidable _) (some (S ∪ T)) none
  add?_comm S T := by
    classical
    by_cases h : Disjoint S T
    · rw [ite_eq_left h, ite_eq_left h.symm, Set.union_comm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  add?_zero S := by
    rw [ite_eq_left (Set.disjoint_left.mpr fun _ _ h ↦ h), Set.union_empty]
  add?_assoc S T U := by
    classical
    by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U
    · by_cases hSU : Disjoint S U
      · have hST_U : Disjoint (S ∪ T) U := Set.disjoint_union_left.mpr ⟨hSU, hTU⟩
        have hS_TU : Disjoint S (T ∪ U) := Set.disjoint_union_right.mpr ⟨hST, hSU⟩
        rw [ite_eq_left hST, ite_eq_left hTU]
        dsimp only [Option.bind_some]
        rw [ite_eq_left hST_U, ite_eq_left hS_TU, Set.union_assoc]
      · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hSU (Set.disjoint_union_left.mp h).1
        have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hSU (Set.disjoint_union_right.mp h).2
        rw [ite_eq_left hST, ite_eq_left hTU]
        dsimp only [Option.bind_some]
        rw [ite_eq_right hST_U, ite_eq_right hS_TU]
    · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hTU (Set.disjoint_union_left.mp h).2
      rw [ite_eq_left hST, ite_eq_right hTU]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [ite_eq_right hST_U]
    · have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hST (Set.disjoint_union_right.mp h).1
      rw [ite_eq_right hST, ite_eq_left hTU]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [ite_eq_right hS_TU]
    · rw [ite_eq_right hST, ite_eq_right hTU]; rfl

@[simp]
theorem powersetPCM_zero (X : Type u) : (powersetPCM X).zero = (∅ : Set X) := rfl

theorem powersetPCM_add?_def (X : Type u) (S T : Set X) :
    (powersetPCM X).add? S T =
      @ite _ (Disjoint S T) (Classical.propDecidable _) (some (S ∪ T)) none := rfl

theorem powersetPCM_add?_eq_some (X : Type u) {S T : Set X} (h : Disjoint S T) :
    (powersetPCM X).add? S T = some (S ∪ T) := by
  rw [powersetPCM_add?_def, ite_eq_left h]

theorem powersetPCM_add?_eq_none (X : Type u) {S T : Set X} (h : ¬ Disjoint S T) :
    (powersetPCM X).add? S T = none := by
  rw [powersetPCM_add?_def, ite_eq_right h]; rfl

@[simp]
theorem powersetPCM_orth_iff (X : Type u) (S T : Set X) :
    (powersetPCM X).Orth S T ↔ Disjoint S T := by
  classical
  refine (PartialCommMonoid.orth_iff (E := powersetPCM X) S T).trans ?_
  by_cases h : Disjoint S T
  · rw [powersetPCM_add?_eq_some X h]
    exact iff_of_true ⟨(S ∪ T : Set X), rfl⟩ h
  · rw [powersetPCM_add?_eq_none X h]
    exact iff_of_false (fun ⟨_, hc⟩ ↦ by cases hc) h

/-- The PCM `2` is isomorphic to the powerset PCM of a singleton `PUnit`. -/
noncomputable def pcmTwoIsoPowersetUnit : pcmTwo.{u} ≅ powersetPCM PUnit.{u + 1} where
  hom :=
    { toFun := fun a : pcmTwo ↦
        if a.down then (Set.univ : Set PUnit.{u + 1}) else (∅ : Set PUnit.{u + 1})
      map_zero' := rfl
      map_add?' := fun {a b c} hab ↦ by
        cases a with | up a => cases b with | up b =>
        cases a <;> cases b <;> cases hab
        · change (powersetPCM PUnit.{u + 1}).add? (∅ : Set PUnit.{u + 1})
            (∅ : Set PUnit.{u + 1}) = some (∅ : Set PUnit.{u + 1})
          rw [powersetPCM_add?_eq_some PUnit.{u + 1} (Set.disjoint_left.mpr fun _ h ↦ False.elim h),
            Set.empty_union]
        · change (powersetPCM PUnit.{u + 1}).add? (∅ : Set PUnit.{u + 1})
            (Set.univ : Set PUnit.{u + 1}) = some (Set.univ : Set PUnit.{u + 1})
          rw [powersetPCM_add?_eq_some PUnit.{u + 1} (Set.disjoint_left.mpr fun _ h ↦ False.elim h),
            Set.empty_union]
        · change (powersetPCM PUnit.{u + 1}).add? (Set.univ : Set PUnit.{u + 1})
            (∅ : Set PUnit.{u + 1}) = some (Set.univ : Set PUnit.{u + 1})
          rw [powersetPCM_add?_eq_some PUnit.{u + 1} (Set.disjoint_left.mpr fun _ _ h ↦ h),
            Set.union_empty] }
  inv :=
    { toFun := fun S : Set PUnit.{u + 1} ↦
        @ite _ (Set.Nonempty S) (Classical.propDecidable _) pcmTwoOne pcmTwoZero
      map_zero' := by
        change @ite _ (Set.Nonempty (∅ : Set PUnit.{u + 1})) (Classical.propDecidable _)
          pcmTwoOne pcmTwoZero = pcmTwoZero
        rw [ite_eq_right Set.not_nonempty_empty]
      map_add?' := fun {S T U} hST ↦ by
        classical
        let S' : Set PUnit.{u + 1} := S
        let T' : Set PUnit.{u + 1} := T
        let U' : Set PUnit.{u + 1} := U
        have hST' : (powersetPCM PUnit.{u + 1}).add? S' T' = some U' := hST
        have hd : Disjoint S' T' :=
          (powersetPCM_orth_iff PUnit.{u + 1} S' T').mp
            ((PartialCommMonoid.orth_iff (E := powersetPCM PUnit.{u + 1}) S' T').mpr ⟨U', hST'⟩)
        have hU : S' ∪ T' = U' := by
          rw [powersetPCM_add?_eq_some PUnit.{u + 1} hd] at hST'
          exact Option.some.inj hST'
        change pcmTwo.add?
          (@ite _ (Set.Nonempty S') (Classical.propDecidable _) pcmTwoOne pcmTwoZero)
          (@ite _ (Set.Nonempty T') (Classical.propDecidable _) pcmTwoOne pcmTwoZero) =
          some (@ite _ (Set.Nonempty U') (Classical.propDecidable _) pcmTwoOne pcmTwoZero)
        rw [← hU]
        by_cases hS : S'.Nonempty <;> by_cases hT : T'.Nonempty
        · rcases hS with ⟨⟨⟩, hS⟩
          rcases hT with ⟨⟨⟩, hT⟩
          exact absurd hT (Set.disjoint_left.mp hd hS)
        · have hne : (S' ∪ T').Nonempty := hS.mono Set.subset_union_left
          rw [ite_eq_left hS, ite_eq_right hT, ite_eq_left hne]; rfl
        · have hne : (S' ∪ T').Nonempty := hT.mono Set.subset_union_right
          rw [ite_eq_right hS, ite_eq_left hT, ite_eq_left hne]; rfl
        · have hne : ¬ (S' ∪ T').Nonempty := by
            rintro ⟨x, hx | hx⟩ <;> [exact hS ⟨x, hx⟩; exact hT ⟨x, hx⟩]
          rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right hne]; rfl }
  hom_inv_id := by
    apply PCMHom.ext
    intro a
    rcases a with ⟨_ | _⟩
    · change @ite _ (Set.Nonempty (∅ : Set PUnit.{u + 1})) (Classical.propDecidable _)
        pcmTwoOne pcmTwoZero = ⟨false⟩
      rw [ite_eq_right Set.not_nonempty_empty]; rfl
    · change @ite _ (Set.Nonempty (Set.univ : Set PUnit.{u + 1})) (Classical.propDecidable _)
        pcmTwoOne pcmTwoZero = ⟨true⟩
      rw [ite_eq_left ⟨PUnit.unit, trivial⟩]; rfl
  inv_hom_id := by
    apply PCMHom.ext
    intro S
    let S' : Set PUnit.{u + 1} := S
    change (if (@ite _ (Set.Nonempty S') (Classical.propDecidable _) pcmTwoOne pcmTwoZero).down
      then (Set.univ : Set PUnit.{u + 1}) else ∅) = S'
    apply Set.ext
    rintro ⟨⟩
    classical
    by_cases hS : S'.Nonempty
    · have hite : @ite _ (Set.Nonempty S') (Classical.propDecidable _) pcmTwoOne pcmTwoZero =
          pcmTwoOne := ite_eq_left hS
      rw [hite]
      rcases hS with ⟨⟨⟩, hmem⟩
      simp [pcmTwoOne, hmem]
    · have hite : @ite _ (Set.Nonempty S') (Classical.propDecidable _) pcmTwoOne pcmTwoZero =
          pcmTwoZero := ite_eq_right hS
      rw [hite]
      simp only [pcmTwoZero, Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false, false_iff]
      intro hmem
      exact hS ⟨PUnit.unit, hmem⟩

/-- Definition `prodpcm`: product of an indexed family of PCMs. -/
@[expose]
noncomputable def prodPCM {I : Type v} (A : I → PartialCommMonoid.{u}) :
    PartialCommMonoid.{max v u} where
  carrier := ∀ i : I, A i
  zero i := (A i).zero
  add? a b :=
    @dite _ (∀ i : I, (A i).Orth (a i) (b i)) (Classical.propDecidable _)
      (fun h ↦ some fun i ↦ (A i).add (h i)) (fun _ ↦ none)
  add?_comm a b := by
    classical
    by_cases h : ∀ i, (A i).Orth (a i) (b i)
    · have h' : ∀ i, (A i).Orth (b i) (a i) := fun i ↦ PartialCommMonoid.orth_comm (h i)
      rw [dite_eq_left h, dite_eq_left h']
      congr 1
      funext i
      exact PartialCommMonoid.add_comm_eq (h i)
    · have h' : ¬ ∀ i, (A i).Orth (b i) (a i) :=
        fun hb ↦ h fun i ↦ PartialCommMonoid.orth_comm (hb i)
      rw [dite_eq_right h, dite_eq_right h']
  add?_zero a := by
    classical
    have h : ∀ i, (A i).Orth (a i) (A i).zero := fun i ↦ PartialCommMonoid.orth_zero (a i)
    rw [dite_eq_left h]
    congr 1
    funext i
    exact PartialCommMonoid.add_zero_eq (a i)
  add?_assoc a b c := by
    classical
    by_cases hab : ∀ i, (A i).Orth (a i) (b i)
    · by_cases hbc : ∀ i, (A i).Orth (b i) (c i)
      · rw [dite_eq_left hab, dite_eq_left hbc]
        dsimp only [Option.bind_some]
        by_cases habc : ∀ i, (A i).Orth ((A i).add (hab i)) (c i)
        · have habc' : ∀ i, (A i).Orth (a i) ((A i).add (hbc i)) := fun i ↦ by
            have h := (A i).add?_assoc (a i) (b i) (c i)
            rw [PartialCommMonoid.add?_eq_some_add (hab i),
              PartialCommMonoid.add?_eq_some_add (hbc i)] at h
            dsimp at h
            rw [PartialCommMonoid.add?_eq_some_add (habc i)] at h
            exact ((A i).orth_iff _ _).mpr ⟨(A i).add (habc i), h.symm⟩
          rw [dite_eq_left habc, dite_eq_left habc']
          congr 1
          funext i
          exact PartialCommMonoid.add_assoc_eq (hab i) (habc i) (hbc i) (habc' i)
        · have habc' : ¬ ∀ i, (A i).Orth (a i) ((A i).add (hbc i)) := by
            intro ha
            apply habc
            intro i
            have h := (A i).add?_assoc (a i) (b i) (c i)
            rw [PartialCommMonoid.add?_eq_some_add (hab i),
              PartialCommMonoid.add?_eq_some_add (hbc i)] at h
            dsimp at h
            rw [PartialCommMonoid.add?_eq_some_add (ha i)] at h
            exact ((A i).orth_iff _ _).mpr ⟨(A i).add (ha i), h⟩
          rw [dite_eq_right habc, dite_eq_right habc']
      · have habc : ¬ ∀ i, (A i).Orth ((A i).add (hab i)) (c i) := by
          intro h
          apply hbc
          intro i
          exact PartialCommMonoid.orth_assoc_right (hab i) (h i)
        rw [dite_eq_left hab, dite_eq_right hbc]
        dsimp only [Option.bind_some, Option.bind_none]
        rw [dite_eq_right habc]
    · by_cases hbc : ∀ i, (A i).Orth (b i) (c i)
      · have habc' : ¬ ∀ i, (A i).Orth (a i) ((A i).add (hbc i)) := by
          intro h
          apply hab
          intro i
          exact PartialCommMonoid.orth_assoc_left (hbc i) (h i)
        rw [dite_eq_right hab, dite_eq_left hbc]
        dsimp only [Option.bind_some, Option.bind_none]
        rw [dite_eq_right habc']
      · rw [dite_eq_right hab, dite_eq_right hbc]; rfl

/-- Example `ex:rw`: the read-write PCM `RW := (P(L)^2, ⊕, (∅, ∅))` enforcing non-interference
(read-read overlap allowed, write overlaps forbidden). -/
@[expose]
noncomputable def rwPCM (L : Type u) : PartialCommMonoid.{u} where
  carrier := Set L × Set L
  zero := (∅, ∅)
  add? x y :=
    @ite _ (Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2)) (Classical.propDecidable _)
      (some (x.1 ∪ y.1, x.2 ∪ y.2)) none
  add?_comm x y := by
    classical
    by_cases h1 : Disjoint x.2 (y.1 ∪ y.2) <;> by_cases h2 : Disjoint y.2 (x.1 ∪ x.2)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h2, h1⟩, Set.union_comm x.1 y.1,
        Set.union_comm x.2 y.2]
    · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right (fun h ↦ h2 h.1)]
    · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h1 h.2)]
    · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h2 h.1)]
  add?_zero x := by
    simp
  add?_assoc x y z := by
    classical
    rcases x with ⟨r₁, w₁⟩; rcases y with ⟨r₂, w₂⟩; rcases z with ⟨r₃, w₃⟩
    by_cases h12 : Disjoint w₁ (r₂ ∪ w₂) ∧ Disjoint w₂ (r₁ ∪ w₁) <;>
      by_cases h23 : Disjoint w₂ (r₃ ∪ w₃) ∧ Disjoint w₃ (r₂ ∪ w₂)
    · rw [ite_eq_left h12, ite_eq_left h23]
      dsimp only [Option.bind_some]
      by_cases h13 : Disjoint w₁ (r₃ ∪ w₃) ∧ Disjoint w₃ (r₁ ∪ w₁)
      · have hl : Disjoint (w₁ ∪ w₂) (r₃ ∪ w₃) ∧ Disjoint w₃ (r₁ ∪ r₂ ∪ (w₁ ∪ w₂)) :=
          ⟨Set.disjoint_union_left.mpr ⟨h13.1, h23.1⟩,
           Set.disjoint_union_right.mpr
             ⟨Set.disjoint_union_right.mpr
               ⟨(Set.disjoint_union_right.mp h13.2).1, (Set.disjoint_union_right.mp h23.2).1⟩,
              Set.disjoint_union_right.mpr
               ⟨(Set.disjoint_union_right.mp h13.2).2, (Set.disjoint_union_right.mp h23.2).2⟩⟩⟩
        have hr : Disjoint w₁ (r₂ ∪ r₃ ∪ (w₂ ∪ w₃)) ∧ Disjoint (w₂ ∪ w₃) (r₁ ∪ w₁) :=
          ⟨Set.disjoint_union_right.mpr
             ⟨Set.disjoint_union_right.mpr
               ⟨(Set.disjoint_union_right.mp h12.1).1, (Set.disjoint_union_right.mp h13.1).1⟩,
              Set.disjoint_union_right.mpr
               ⟨(Set.disjoint_union_right.mp h12.1).2, (Set.disjoint_union_right.mp h13.1).2⟩⟩,
           Set.disjoint_union_left.mpr ⟨h12.2, h13.2⟩⟩
        rw [ite_eq_left hl, ite_eq_left hr, Set.union_assoc, Set.union_assoc]
      · have hnl : ¬ (Disjoint (w₁ ∪ w₂) (r₃ ∪ w₃) ∧ Disjoint w₃ (r₁ ∪ r₂ ∪ (w₁ ∪ w₂))) := by
          rintro ⟨ha, hb⟩
          apply h13
          exact ⟨(Set.disjoint_union_left.mp ha).1,
            Set.disjoint_union_right.mpr
              ⟨(Set.disjoint_union_right.mp (Set.disjoint_union_right.mp hb).1).1,
               (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp hb).2).1⟩⟩
        have hnr : ¬ (Disjoint w₁ (r₂ ∪ r₃ ∪ (w₂ ∪ w₃)) ∧ Disjoint (w₂ ∪ w₃) (r₁ ∪ w₁)) := by
          rintro ⟨ha, hb⟩
          apply h13
          exact ⟨Set.disjoint_union_right.mpr
              ⟨(Set.disjoint_union_right.mp (Set.disjoint_union_right.mp ha).1).2,
               (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp ha).2).2⟩,
            (Set.disjoint_union_left.mp hb).2⟩
        rw [ite_eq_right hnl, ite_eq_right hnr]
    · have hnl : ¬ (Disjoint (w₁ ∪ w₂) (r₃ ∪ w₃) ∧ Disjoint w₃ (r₁ ∪ r₂ ∪ (w₁ ∪ w₂))) := by
        rintro ⟨ha, hb⟩
        apply h23
        exact ⟨(Set.disjoint_union_left.mp ha).2,
          Set.disjoint_union_right.mpr
            ⟨(Set.disjoint_union_right.mp (Set.disjoint_union_right.mp hb).1).2,
             (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp hb).2).2⟩⟩
      rw [ite_eq_left h12, ite_eq_right h23]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [ite_eq_right hnl]
    · have hnr : ¬ (Disjoint w₁ (r₂ ∪ r₃ ∪ (w₂ ∪ w₃)) ∧ Disjoint (w₂ ∪ w₃) (r₁ ∪ w₁)) := by
        rintro ⟨ha, hb⟩
        apply h12
        exact ⟨Set.disjoint_union_right.mpr
            ⟨(Set.disjoint_union_right.mp (Set.disjoint_union_right.mp ha).1).1,
             (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp ha).2).1⟩,
          (Set.disjoint_union_left.mp hb).1⟩
      rw [ite_eq_right h12, ite_eq_left h23]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [ite_eq_right hnr]
    · rw [ite_eq_right h12, ite_eq_right h23]; rfl

/-- Example `ex:intgrad`: the real interval PCM `([0, r], ∔, 0)` for `r ≥ 0`. -/
@[expose]
noncomputable def intervalPCM (r : ℝ) (hr : 0 ≤ r) : PartialCommMonoid.{0} where
  carrier := Set.Icc (0 : ℝ) r
  zero := ⟨0, le_rfl, hr⟩
  add? x y :=
    @dite _ (x.1 + y.1 ≤ r) (Classical.propDecidable _)
      (fun h ↦ some ⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, h⟩) (fun _ ↦ none)
  add?_comm x y := by
    classical
    by_cases h : x.1 + y.1 ≤ r
    · have h' : y.1 + x.1 ≤ r := by linarith
      rw [dite_eq_left h, dite_eq_left h']
      congr 1; apply Subtype.ext; exact add_comm x.1 y.1
    · have h' : ¬ (y.1 + x.1 ≤ r) := by linarith
      rw [dite_eq_right h, dite_eq_right h']
  add?_zero x := by
    classical
    have h : x.1 + 0 ≤ r := by linarith [x.2.2]
    rw [dite_eq_left h]
    congr 1; apply Subtype.ext; exact add_zero x.1
  add?_assoc x y z := by
    classical
    by_cases hxy : x.1 + y.1 ≤ r <;> by_cases hyz : y.1 + z.1 ≤ r
    · rw [dite_eq_left hxy, dite_eq_left hyz]
      dsimp only [Option.bind_some]
      by_cases hxyz : x.1 + y.1 + z.1 ≤ r
      · have hxyz' : x.1 + (y.1 + z.1) ≤ r := by linarith
        rw [dite_eq_left hxyz, dite_eq_left hxyz']
        congr 1; apply Subtype.ext; exact add_assoc x.1 y.1 z.1
      · have hxyz' : ¬ (x.1 + (y.1 + z.1) ≤ r) := by linarith
        rw [dite_eq_right hxyz, dite_eq_right hxyz']
    · have hxyz : ¬ (x.1 + y.1 + z.1 ≤ r) := by linarith [x.2.1]
      rw [dite_eq_left hxy, dite_eq_right hyz]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [dite_eq_right hxyz]
    · have hxyz' : ¬ (x.1 + (y.1 + z.1) ≤ r) := by linarith [z.2.1]
      rw [dite_eq_right hxy, dite_eq_left hyz]
      dsimp only [Option.bind_some, Option.bind_none]
      rw [dite_eq_right hxyz']
    · rw [dite_eq_right hxy, dite_eq_right hyz]; rfl

theorem intervalPCM_add?_def (r : ℝ) (hr : 0 ≤ r) (x y : Set.Icc (0 : ℝ) r) :
    (intervalPCM r hr).add? x y =
      @dite _ (x.1 + y.1 ≤ r) (Classical.propDecidable _)
        (fun h ↦ some ⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, h⟩) (fun _ ↦ none) := rfl

@[simp]
theorem intervalPCM_zero (r : ℝ) (hr : 0 ≤ r) :
    (intervalPCM r hr).zero = (⟨0, le_rfl, hr⟩ : Set.Icc (0 : ℝ) r) := rfl

/-- Example `devquant`: quantitative device PCM `[0, b]` as the product of interval PCMs. -/
@[expose]
noncomputable def deviceQuantPCM {D : Type u} (b : D → ℝ) (hb : ∀ d, 0 ≤ b d) :
    PartialCommMonoid.{u} :=
  prodPCM (fun d ↦ intervalPCM (b d) (hb d))

/-- Any additive commutative monoid defines a total PCM. -/
@[expose]
def addCommMonoidPCM (M : Type u) [AddCommMonoid M] : PartialCommMonoid.{u} where
  carrier := M
  zero := 0
  add? a b := some (a + b)
  add?_comm a b := congrArg some (add_comm a b)
  add?_zero a := congrArg some (add_zero a)
  add?_assoc a b c := congrArg some (add_assoc a b c)

@[simp]
theorem addCommMonoidPCM_add? (M : Type u) [AddCommMonoid M] (a b : M) :
    (addCommMonoidPCM M).add? a b = some (a + b) := rfl

@[simp]
theorem addCommMonoidPCM_zero (M : Type u) [AddCommMonoid M] :
    (addCommMonoidPCM M).zero = (0 : M) := rfl

/-- Example `ex:nmax`: the total commutative monoid `(ℕ, max, 0)` as a PCM. -/
@[expose]
def natMaxPCM : PartialCommMonoid.{0} where
  carrier := ℕ
  zero := 0
  add? a b := some (max a b)
  add?_comm a b := congrArg some (Nat.max_comm a b)
  add?_zero a := congrArg some (Nat.max_zero a)
  add?_assoc a b c := congrArg some (Nat.max_assoc a b c)

@[simp]
theorem natMaxPCM_add? (a b : ℕ) : natMaxPCM.add? a b = some (max a b) := rfl

/-- Example `ex:nplus`: the total commutative monoid `(ℕ, +, 0)` as a PCM. -/
@[expose]
def natPlusPCM : PartialCommMonoid.{0} := addCommMonoidPCM ℕ

@[simp]
theorem natPlusPCM_add? (a b : ℕ) : natPlusPCM.add? a b = some (a + b) := rfl

/-- Example (Section 3): any join semilattice with bottom `(S, ⊔, ⊥)` is a total PCM. -/
@[expose]
def joinSemilatticePCM (S : Type u) [SemilatticeSup S] [OrderBot S] :
    PartialCommMonoid.{u} where
  carrier := S
  zero := ⊥
  add? a b := some (a ⊔ b)
  add?_comm a b := congrArg some (sup_comm a b)
  add?_zero a := congrArg some (sup_bot_eq a)
  add?_assoc a b c := congrArg some (sup_assoc a b c)

@[simp]
theorem joinSemilatticePCM_add? (S : Type u) [SemilatticeSup S] [OrderBot S] (a b : S) :
    (joinSemilatticePCM S).add? a b = some (a ⊔ b) := rfl

/-- Example `pcm3`: the three-element PCM `3 = {0, 1, 2}` with `2 ⊕ 2` undefined and
`x ⊕ y = max x y` otherwise. -/
@[expose]
def pcmThree : PartialCommMonoid.{u} where
  carrier := ULift.{u} (Fin 3)
  zero := ⟨0⟩
  add? x y :=
    if x.down = 2 ∧ y.down = 2 then none else some ⟨max x.down y.down⟩
  add?_comm x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> rfl
  add?_zero x := by
    rcases x with ⟨x⟩
    fin_cases x <;> rfl
  add?_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

@[simp]
theorem pcmThree_zero_eq : pcmThree.{u}.zero = ⟨0⟩ := rfl

@[simp]
theorem pcmThree_orth_iff (x y : pcmThree.{u}) :
    pcmThree.Orth x y ↔ ¬ (x.down = 2 ∧ y.down = 2) := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  fin_cases x <;> fin_cases y <;> simp [PartialCommMonoid.Orth, pcmThree]

@[simp]
theorem pcmThree_extLE_iff (x y : pcmThree.{u}) :
    pcmThree.extLE x y ↔ x.down ≤ y.down := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  simp only [PartialCommMonoid.extLE, pcmThree, ULift.exists]
  fin_cases x <;> fin_cases y
  all_goals first
    | exact iff_of_true ⟨0, rfl⟩ (by decide)
    | exact iff_of_true ⟨1, rfl⟩ (by decide)
    | exact iff_of_true ⟨2, rfl⟩ (by decide)
    | exact iff_of_false (by rintro ⟨w, hw⟩; fin_cases w <;> cases hw) (by decide)

/-! ### Separation algebras and effect algebras -/

/-- A separation algebra (Calcagno–O'Hearn–Yang) is a cancellative PCM:
if `a ⊕ c = some d` and `b ⊕ c = some d`, then `a = b`. -/
@[expose]
def IsSeparationAlgebra (E : PartialCommMonoid.{u}) : Prop :=
  ∀ {a b c d : E}, E.add? a c = some d → E.add? b c = some d → a = b

theorem powersetPCM_isSeparationAlgebra (X : Type u) :
    IsSeparationAlgebra (powersetPCM X) := by
  intro (S : Set X) (T : Set X) (U : Set X) (V : Set X) hSU hTV
  have h1 : Disjoint S U :=
    (powersetPCM_orth_iff X S U).mp
      ((PartialCommMonoid.orth_iff (E := powersetPCM X) S U).mpr ⟨V, hSU⟩)
  have h2 : Disjoint T U :=
    (powersetPCM_orth_iff X T U).mp
      ((PartialCommMonoid.orth_iff (E := powersetPCM X) T U).mpr ⟨V, hTV⟩)
  rw [powersetPCM_add?_eq_some X h1] at hSU
  rw [powersetPCM_add?_eq_some X h2] at hTV
  have heq : S ∪ U = T ∪ U := Option.some.inj (hSU.trans hTV.symm)
  apply Set.ext
  intro x
  constructor
  · intro hx
    have hxU : x ∈ T ∪ U := heq ▸ Or.inl hx
    rcases hxU with hxT | hxU
    · exact hxT
    · exact absurd hxU (Set.disjoint_left.mp h1 hx)
  · intro hx
    have hxU : x ∈ S ∪ U := heq.symm ▸ Or.inl hx
    rcases hxU with hxS | hxU
    · exact hxS
    · exact absurd hxU (Set.disjoint_left.mp h2 hx)

theorem extWitness_unique {E : PartialCommMonoid.{u}} (hE : IsSeparationAlgebra E)
    {a b c₁ c₂ : E} (h₁ : E.add? a c₁ = some b) (h₂ : E.add? a c₂ = some b) : c₁ = c₂ := by
  rw [E.add?_comm] at h₁ h₂
  exact hE h₁ h₂

/-- An effect algebra (per Section 2 of the paper) is a PCM equipped with a complement `compl`
such that `a^⊥` is the unique element satisfying `a ⊕ a^⊥ = some (0^⊥)`. -/
structure EffectAlgebra (E : PartialCommMonoid.{u}) : Type u where
  /-- Orthocomplement operation `a^⊥`. -/
  compl : E → E
  /-- `a ⊕ a^⊥ = some 1`, where `1 := 0^⊥`. -/
  add?_compl (a : E) : E.add? a (compl a) = some (compl E.zero)
  /-- Uniqueness of the complement `a^⊥`. -/
  compl_unique {a b : E} : E.add? a b = some (compl E.zero) → b = compl a

namespace EffectAlgebra

/-- The top element `1 := 0^⊥` of an effect algebra. -/
@[expose]
def top {E : PartialCommMonoid.{u}} (ea : EffectAlgebra E) : E := ea.compl E.zero

theorem top_eq_compl_zero {E : PartialCommMonoid.{u}} (ea : EffectAlgebra E) :
    ea.top = ea.compl E.zero := rfl

theorem le_top {E : PartialCommMonoid.{u}} (ea : EffectAlgebra E) (a : E) :
    E.extLE a ea.top :=
  ⟨ea.compl a, ea.add?_compl a⟩

/-- Every effect algebra is a separation algebra (Foulis–Bennett, Theorem 2.5). -/
theorem isSeparationAlgebra {E : PartialCommMonoid.{u}} (ea : EffectAlgebra E) :
    IsSeparationAlgebra E := by
  intro a b c d hac hbc
  have h1 : (E.add? a c).bind (fun x ↦ E.add? x (ea.compl d)) = some (ea.compl E.zero) := by
    rw [hac]; exact ea.add?_compl d
  have h2 : (E.add? b c).bind (fun x ↦ E.add? x (ea.compl d)) = some (ea.compl E.zero) := by
    rw [hbc]; exact ea.add?_compl d
  rw [E.add?_assoc] at h1 h2
  cases hcd : E.add? c (ea.compl d) with
  | none => rw [hcd] at h1; cases h1
  | some e =>
    rw [hcd] at h1 h2
    dsimp at h1 h2
    rw [E.add?_comm a e] at h1
    rw [E.add?_comm b e] at h2
    exact (ea.compl_unique h1).trans (ea.compl_unique h2).symm

end EffectAlgebra

/-- Example `ex:intgrad`: the interval PCM `([0, r], ∔, 0)` carries an effect algebra
structure with `x^⊥ = r - x`. -/
noncomputable def intervalEffectAlgebra (r : ℝ) (hr : 0 ≤ r) :
    EffectAlgebra (intervalPCM r hr) where
  compl := fun x : Set.Icc (0 : ℝ) r ↦ ⟨r - x.1, sub_nonneg.mpr x.2.2, sub_le_self r x.2.1⟩
  add?_compl := fun x : Set.Icc (0 : ℝ) r ↦ by
    classical
    have hsum : x.1 + (r - x.1) ≤ r := by linarith
    rw [intervalPCM_add?_def, dite_eq_left hsum]
    apply congrArg some
    apply Subtype.ext
    dsimp
    linarith
  compl_unique := fun {x y : Set.Icc (0 : ℝ) r} hxy ↦ by
    classical
    rw [intervalPCM_add?_def] at hxy
    by_cases hsum : x.1 + y.1 ≤ r
    · rw [dite_eq_left hsum] at hxy
      have hval := congrArg Subtype.val (Option.some.inj hxy)
      apply Subtype.ext
      dsimp at hval ⊢
      linarith
    · rw [dite_eq_right hsum] at hxy; cases hxy

/-! ### Notes on Section 2 definitions (`README.md` `## Formalization Notes`) -/

/-- `(ℤ, +, 0)` is a separation algebra whose extension preorder is indiscrete (not antisymmetric),
witnessing that cancellativity alone does not force the extension preorder to be a poset. -/
theorem intAddPCM_isSeparationAlgebra_not_antisymm :
    IsSeparationAlgebra (addCommMonoidPCM ℤ) ∧
      ∃ a b : ℤ, (addCommMonoidPCM ℤ).extLE a b ∧ (addCommMonoidPCM ℤ).extLE b a ∧ a ≠ b := by
  refine ⟨?_, (0 : ℤ), (1 : ℤ), ⟨(1 : ℤ), rfl⟩, ⟨(-1 : ℤ), rfl⟩, by decide⟩
  intro a b c d hac hbc
  let a' : ℤ := a; let b' : ℤ := b; let c' : ℤ := c
  have heq : a' + c' = b' + c' := Option.some.inj (hac.trans hbc.symm)
  have hab : a' = b' := add_right_cancel heq
  exact hab

/-- `(ℤ, +, 0)` with `a^⊥ = -a` satisfies Definition `EffectAlgebra` (`L931–933`), showing
that Foulis–Bennett's zero-one law (`a ⊥ 1 → a = 0`) is independent of the stated axioms. -/
def intAddEffectAlgebra : EffectAlgebra (addCommMonoidPCM ℤ) where
  compl := fun a : ℤ ↦ -a
  add?_compl := fun a ↦ by
    let a' : ℤ := a
    change (some (a' + -a') : Option ℤ) = some (-(0 : ℤ))
    rw [add_neg_cancel, neg_zero]
  compl_unique := fun {a b} h ↦ by
    let a' : ℤ := a; let b' : ℤ := b
    have h' : a' + b' = -(0 : ℤ) := Option.some.inj h
    rw [neg_zero] at h'
    exact eq_neg_of_add_eq_zero_right h'

/-! ### Additional API lemmas for downstream modules -/

@[simp]
theorem pcmOne_zero_eq : pcmOne.{u}.zero = PUnit.unit := rfl

@[simp]
theorem powersetPCM_extLE_iff (X : Type u) (S T : Set X) :
    (powersetPCM X).extLE S T ↔ S ⊆ T := by
  classical
  constructor
  · rintro ⟨U, hU⟩
    have hdisj : Disjoint S U :=
      (powersetPCM_orth_iff X S U).mp
        ((PartialCommMonoid.orth_iff (E := powersetPCM X) S U).mpr ⟨T, hU⟩)
    rw [powersetPCM_add?_eq_some X hdisj] at hU
    rw [← Option.some.inj hU]
    exact Set.subset_union_left
  · intro hST
    let S' : Set X := S
    let T' : Set X := T
    refine ⟨(T' \ S' : Set X), ?_⟩
    have hdisj : Disjoint S' (T' \ S') := disjoint_sdiff_self_right
    rw [powersetPCM_add?_eq_some X hdisj, Set.union_sdiff_cancel hST]; rfl

/-- The grade `0` element of `pcmThree`. -/
@[expose]
def pcmThreeZero : pcmThree.{u} := ⟨0⟩

/-- The grade `1` element of `pcmThree`. -/
@[expose]
def pcmThreeOne : pcmThree.{u} := ⟨1⟩

/-- The grade `2` element of `pcmThree`. -/
@[expose]
def pcmThreeTwo : pcmThree.{u} := ⟨2⟩

@[simp]
theorem pcmThreeZero_down : (pcmThreeZero.{u}).down = 0 := rfl

@[simp]
theorem pcmThreeOne_down : (pcmThreeOne.{u}).down = 1 := rfl

@[simp]
theorem pcmThreeTwo_down : (pcmThreeTwo.{u}).down = 2 := rfl

@[simp]
theorem pcmThree_add?_one_one :
    pcmThree.add? pcmThreeOne.{u} pcmThreeOne.{u} = some pcmThreeOne := rfl

@[simp]
theorem pcmThree_add?_one_two :
    pcmThree.add? pcmThreeOne.{u} pcmThreeTwo.{u} = some pcmThreeTwo := rfl

@[simp]
theorem pcmThree_add?_two_one :
    pcmThree.add? pcmThreeTwo.{u} pcmThreeOne.{u} = some pcmThreeTwo := rfl

@[simp]
theorem pcmThree_add?_two_two :
    pcmThree.add? pcmThreeTwo.{u} pcmThreeTwo.{u} = none := rfl

theorem PCMHom.map_add?_venturiEq {E F : PartialCommMonoid.{u}} (f : PCMHom E F) (a b : E) :
    venturiEq ((E.add? a b).map f) (F.add? (f a) (f b)) := by
  intro c hc
  cases hab : E.add? a b with
  | none => rw [hab] at hc; cases hc
  | some d =>
    rw [hab, Option.map_some] at hc
    cases hc
    exact f.map_add? hab

end Papers.arxiv_2603_16375

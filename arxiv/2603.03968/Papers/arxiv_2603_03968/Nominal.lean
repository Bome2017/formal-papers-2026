module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murdoch J. Gabbay, Orestis Melkonian,
   "Nominal techniques as an Agda library", arXiv:2603.03968, https://arxiv.org/abs/2603.03968.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.HasFresh
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Denumerable
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.GroupTheory.Perm.Basic

/-!
# Core Nominal Framework (`arXiv:2603.03968`)

This module formalizes the core nominal setup from Section "Nominal setup"
(`main.tex`, lines 867–1336) of Murdoch J. Gabbay and
Orestis Melkonian, *Nominal techniques as an Agda library* (`arXiv:2603.03968`):

- Atoms with decidable equality and constructive freshness (`Cslib.HasFresh`, constructed from
  infinite enumerability `ℕ ↪ Atom` or `Denumerable Atom`).
- The freshness quantifiers `New` (`И`) and `New2` (`И²`), their equivalence with list-based
  exclusion and Mathlib's `Filter.cofinite`, and the Gabbay–Pitts Some/Any equivalence.
- The `Swap` action, the base atom transposition `instSwapAtom` (via Mathlib's `Equiv.swap`),
  the four `SwapLaws` (`swap_id`, `swap_rev`, `swap_sym`, `swap_swap`), structural instances
  (products, options, lists, finite sets, sums, function spaces), and the induced `MulAction` of
  the finitary symmetric group `FinitaryPerm Atom`.
- Support (`Supports`), finite support (`HasFinSupp`, `FinitelySupported`), equivariance
  (`IsEquivariant`), freshness (`Fresh`), and constructive fresh-atom generation (`freshAtom`).
- Atom abstractions (`Abs`), total concretion (`conc`), and their swap/support/equivariance laws.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_03968

universe u v w

/-! ## Atoms and Infinite Enumerability -/

/-- Any type with decidable equality and a denumerable enumeration (`Atom ≃ ℕ`) admits a computable
`Cslib.HasFresh` instance, matching the `DecEq` + `Enumerable∞` module assumptions of
`main.tex` (lines 879–896). -/
@[instance_reducible]
def hasFreshOfDenumerable (Atom : Type u) [DecidableEq Atom] [Denumerable Atom] :
    Cslib.HasFresh Atom :=
  Cslib.HasFresh.ofNatEmbed (Denumerable.eqv Atom).symm.toEmbedding

/-- Computing a fresh atom outside a finite list of atoms using `Cslib.HasFresh`. -/
def freshForList {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (xs : List Atom) : Atom :=
  Cslib.HasFresh.fresh xs.toFinset

/-- `freshForList xs` does not belong to `xs`. -/
theorem freshForList_notMem {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (xs : List Atom) : freshForList xs ∉ xs := by
  intro h
  exact Cslib.HasFresh.fresh_notMem xs.toFinset (List.mem_toFinset.mpr h)

/-! ## The `И` (New) Quantifiers -/

/-- The unary freshness quantifier `И` (`main.tex`, lines 915–941):
a predicate `φ : Atom → Prop` holds for all atoms outside some finite set. -/
def New {Atom : Type u} (φ : Atom → Prop) : Prop :=
  ∃ s : Finset Atom, ∀ y, y ∉ s → φ y

/-- The binary freshness quantifier `И²` (`main.tex`, lines 944–978):
a binary predicate `φ : Atom → Atom → Prop` holds for all pairs of atoms outside some finite set. -/
def New2 {Atom : Type u} (φ : Atom → Atom → Prop) : Prop :=
  ∃ s : Finset Atom, ∀ y z, y ∉ s → z ∉ s → φ y z

/-- Introduction rule for `New`. -/
theorem New.intro {Atom : Type u} {φ : Atom → Prop} (s : Finset Atom)
    (h : ∀ y, y ∉ s → φ y) : New φ :=
  ⟨s, h⟩

/-- Elimination rule for `New`. -/
theorem New.elim {Atom : Type u} {φ : Atom → Prop} (h : New φ) :
    ∃ s : Finset Atom, ∀ y, y ∉ s → φ y :=
  h

/-- Introduction rule for `New2`. -/
theorem New2.intro {Atom : Type u} {φ : Atom → Atom → Prop} (s : Finset Atom)
    (h : ∀ y z, y ∉ s → z ∉ s → φ y z) : New2 φ :=
  ⟨s, h⟩

/-- Elimination rule for `New2`. -/
theorem New2.elim {Atom : Type u} {φ : Atom → Atom → Prop} (h : New2 φ) :
    ∃ s : Finset Atom, ∀ y z, y ∉ s → z ∉ s → φ y z :=
  h

/-- Equivalence between `New` and the list-based `И` definition in
`main.tex` (lines 923–941). -/
theorem new_iff_exists_list {Atom : Type u} {φ : Atom → Prop} :
    New φ ↔ ∃ xs : List Atom, ∀ y, y ∉ xs → φ y := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.toList, fun y hy ↦ hs y ?_⟩
    simpa [Finset.mem_toList] using hy
  · rintro ⟨xs, hxs⟩
    refine ⟨xs.toFinset, fun y hy ↦ hxs y ?_⟩
    simpa [List.mem_toFinset] using hy

/-- Equivalence between `New2` and the list-based `И²` definition in
`main.tex` (lines 954–978). -/
theorem new2_iff_exists_list {Atom : Type u} {φ : Atom → Atom → Prop} :
    New2 φ ↔ ∃ xs : List Atom, ∀ y z, y ∉ xs → z ∉ xs → φ y z := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.toList, fun y z hy hz ↦ hs y z ?_ ?_⟩
    · simpa [Finset.mem_toList] using hy
    · simpa [Finset.mem_toList] using hz
  · rintro ⟨xs, hxs⟩
    refine ⟨xs.toFinset, fun y z hy hz ↦ hxs y z ?_ ?_⟩
    · simpa [List.mem_toFinset] using hy
    · simpa [List.mem_toFinset] using hz

/-- `New φ` coincides with Mathlib's cofinite filter quantifier `∀ᶠ y in Filter.cofinite, φ y`. -/
theorem new_iff_eventually_cofinite {Atom : Type u} {φ : Atom → Prop} :
    New φ ↔ ∀ᶠ y in Filter.cofinite, φ y := by
  rw [Filter.eventually_cofinite]
  constructor
  · rintro ⟨s, hs⟩
    refine s.finite_toSet.subset ?_
    intro y hy
    exact Classical.byContradiction fun hys ↦ hy (hs y hys)
  · intro hfin
    refine ⟨hfin.toFinset, fun y hy ↦ ?_⟩
    by_contra hny
    exact hy (hfin.mem_toFinset.mpr hny)

/-- Monotonicity of `New`. -/
theorem New.mono {Atom : Type u} {φ ψ : Atom → Prop} (himp : ∀ y, φ y → ψ y)
    (h : New φ) : New ψ := by
  rcases h with ⟨s, hs⟩
  exact ⟨s, fun y hy ↦ himp y (hs y hy)⟩

/-- Every universally valid predicate holds under `New`. -/
theorem New.of_forall {Atom : Type u} {φ : Atom → Prop} (h : ∀ y, φ y) : New φ :=
  ⟨∅, fun y _ ↦ h y⟩

/-- Conjunction introduction for `New`. -/
theorem New.and {Atom : Type u} {φ ψ : Atom → Prop}
    (hφ : New φ) (hψ : New ψ) : New (fun y ↦ φ y ∧ ψ y) := by
  classical
  rcases hφ with ⟨s, hs⟩
  rcases hψ with ⟨t, ht⟩
  refine ⟨s ∪ t, fun y hy ↦ ?_⟩
  rw [Finset.mem_union] at hy
  push Not at hy
  exact ⟨hs y hy.1, ht y hy.2⟩

/-- Modus ponens under `New`. -/
theorem New.imp {Atom : Type u} {φ ψ : Atom → Prop}
    (himp : New (fun y ↦ φ y → ψ y)) (hφ : New φ) : New ψ :=
  (himp.and hφ).mono fun _ h ↦ h.1 h.2

/-- When `Atom` has fresh atoms, `New φ` implies `∃ y, φ y`. -/
theorem New.exists {Atom : Type u} [Cslib.HasFresh Atom] {φ : Atom → Prop}
    (h : New φ) : ∃ y, φ y := by
  rcases h with ⟨s, hs⟩
  exact ⟨Cslib.HasFresh.fresh s, hs _ (Cslib.HasFresh.fresh_notMem s)⟩

/-- When `Atom` has fresh atoms, `New φ` and `New (fun y ↦ ¬ φ y)` are incompatible. -/
theorem New.not_new_not {Atom : Type u} [Cslib.HasFresh Atom]
    {φ : Atom → Prop} (h : New φ) : ¬ New (fun y ↦ ¬ φ y) := by
  intro hn
  rcases (h.and hn).exists with ⟨_, h1, h2⟩
  exact h2 h1

/-- Monotonicity of `New2`. -/
theorem New2.mono {Atom : Type u} {φ ψ : Atom → Atom → Prop}
    (himp : ∀ y z, φ y z → ψ y z) (h : New2 φ) : New2 ψ := by
  rcases h with ⟨s, hs⟩
  exact ⟨s, fun y z hy hz ↦ himp y z (hs y z hy hz)⟩

/-- Every universally valid binary predicate holds under `New2`. -/
theorem New2.of_forall {Atom : Type u} {φ : Atom → Atom → Prop}
    (h : ∀ y z, φ y z) : New2 φ :=
  ⟨∅, fun y z _ _ ↦ h y z⟩

/-- Conjunction introduction for `New2`. -/
theorem New2.and {Atom : Type u} {φ ψ : Atom → Atom → Prop}
    (hφ : New2 φ) (hψ : New2 ψ) : New2 (fun y z ↦ φ y z ∧ ψ y z) := by
  classical
  rcases hφ with ⟨s, hs⟩
  rcases hψ with ⟨t, ht⟩
  refine ⟨s ∪ t, fun y z hy hz ↦ ?_⟩
  rw [Finset.mem_union] at hy hz
  push Not at hy hz
  exact ⟨hs y z hy.1 hz.1, ht y z hy.2 hz.2⟩

/-- `New2 φ` implies nested `New (fun y ↦ New (fun z ↦ φ y z))`. -/
theorem New2.to_new_new {Atom : Type u} {φ : Atom → Atom → Prop} (h : New2 φ) :
    New (fun y ↦ New (fun z ↦ φ y z)) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s, fun y hy ↦ ⟨s, fun z hz ↦ hs y z hy hz⟩⟩

/-- **Some/Any equivalence for `New`**: if `φ` is invariant across atoms outside `s`, then `New φ`
is equivalent to `∃ a ∉ s, φ a`. -/
theorem new_iff_exists_notMem {Atom : Type u} [Cslib.HasFresh Atom]
    {φ : Atom → Prop} {s : Finset Atom}
    (hinv : ∀ a b, a ∉ s → b ∉ s → (φ a ↔ φ b)) :
    New φ ↔ ∃ a, a ∉ s ∧ φ a := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    let a := Cslib.HasFresh.fresh (s ∪ t)
    have ha : a ∉ s ∪ t := Cslib.HasFresh.fresh_notMem (s ∪ t)
    rw [Finset.mem_union] at ha
    push Not at ha
    exact ⟨a, ha.1, ht a ha.2⟩
  · rintro ⟨a, has, hφa⟩
    exact ⟨s, fun b hbs ↦ (hinv a b has hbs).mp hφa⟩

/-- Universal form of the **Some/Any equivalence** for predicates invariant outside `s`. -/
theorem new_iff_forall_notMem {Atom : Type u} [Cslib.HasFresh Atom]
    {φ : Atom → Prop} {s : Finset Atom}
    (hinv : ∀ a b, a ∉ s → b ∉ s → (φ a ↔ φ b)) :
    New φ ↔ ∀ a, a ∉ s → φ a := by
  constructor
  · intro h a ha
    rcases (new_iff_exists_notMem hinv).mp h with ⟨b, hb, hφb⟩
    exact (hinv b a hb ha).mp hφb
  · intro h
    exact ⟨s, h⟩

/-! ## Swapping (`Swap`) and Swapping Laws (`SwapLaws`) -/

/-- Typeclass providing an atom-swapping operation on a carrier `A`
(`main.tex`, lines 988–1012). -/
class Swap (Atom : Type u) (A : Type v) where
  /-- Swap occurrences of two atoms in a value of type `A`. -/
  swap : Atom → Atom → A → A

/-- Base `Swap` instance on `Atom` (`↔Atom` in `main.tex`,
lines 1026–1054), backed canonically by Mathlib's `Equiv.swap`. -/
instance instSwapAtom {Atom : Type u} [DecidableEq Atom] : Swap Atom Atom where
  swap a b c := Equiv.swap a b c

/-- `Swap.swap` on atoms agrees with `Equiv.swap`. -/
@[simp]
theorem swap_atom_eq {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    Swap.swap a b c = Equiv.swap a b c :=
  rfl

/-- `Swap.swap` on atoms unfolds to the conditional formula of
`main.tex` (lines 1040–1054). -/
theorem swap_atom_eq_ite {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    Swap.swap a b c = if c = a then b else if c = b then a else c :=
  Equiv.swap_apply_def a b c

/-- Equational laws for atom swapping (`SwapLaws` in
`main.tex`, lines 1074–1163). -/
class SwapLaws (Atom : Type u) (A : Type v) [DecidableEq Atom] [Swap Atom A] : Prop where
  /-- Swapping an atom with itself is the identity (`swap-id`). -/
  swap_id (a : Atom) (x : A) : Swap.swap a a x = x
  /-- Swapping is symmetric in its two atom arguments (`swap-rev`). -/
  swap_rev (a b : Atom) (x : A) : Swap.swap a b x = Swap.swap b a x
  /-- Swapping `b` with `a` and then `a` with `b` is the identity (`swap-sym`). -/
  swap_sym (a b : Atom) (x : A) : Swap.swap a b (Swap.swap b a x) = x
  /-- Conjugation / equivariance law for swapping (`swap-swap`). -/
  swap_swap (a b c d : Atom) (x : A) :
    Swap.swap a b (Swap.swap c d x) =
      Swap.swap (Swap.swap a b c) (Swap.swap a b d) (Swap.swap a b x)

section SwapLawsBasic

variable {Atom : Type u} {A : Type v} [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]

/-- Swapping `a` and `b` twice is the identity. -/
@[simp]
theorem swap_involutive (a b : Atom) (x : A) :
    Swap.swap a b (Swap.swap a b x) = x := by
  calc
    Swap.swap a b (Swap.swap a b x) = Swap.swap a b (Swap.swap b a x) := by
      rw [SwapLaws.swap_rev a b x]
    _ = x := SwapLaws.swap_sym a b x

/-- Swapping `a` with `a` is the identity. -/
@[simp]
theorem swap_self (a : Atom) (x : A) : Swap.swap a a x = x :=
  SwapLaws.swap_id a x

/-- `Swap.swap a b` is injective. -/
theorem swap_injective (a b : Atom) : Function.Injective (Swap.swap a b : A → A) :=
  Function.LeftInverse.injective (swap_involutive a b)

/-- `Swap.swap a b` is bijective. -/
theorem swap_bijective (a b : Atom) : Function.Bijective (Swap.swap a b : A → A) :=
  Function.Involutive.bijective (swap_involutive a b)

/-- Equivalence induced by `Swap.swap a b`. -/
@[expose]
def swapEquiv (a b : Atom) : Equiv.Perm A where
  toFun := Swap.swap a b
  invFun := Swap.swap a b
  left_inv := swap_involutive a b
  right_inv := swap_involutive a b

/-- Applying `Swap.swap a b` to both sides of an equality is an equivalence. -/
theorem swap_eq_iff (a b : Atom) (x y : A) :
    Swap.swap a b x = y ↔ x = Swap.swap a b y := by
  constructor <;> intro h
  · rw [← h, swap_involutive]
  · rw [h, swap_involutive]

/-- Disjoint transpositions commute. -/
theorem swap_comm_of_disjoint {a b c d : Atom}
    (hac : c ≠ a) (hbc : c ≠ b) (had : d ≠ a) (hbd : d ≠ b) (x : A) :
    Swap.swap a b (Swap.swap c d x) = Swap.swap c d (Swap.swap a b x) := by
  rw [SwapLaws.swap_swap]
  simp [Equiv.swap_apply_of_ne_of_ne hac hbc, Equiv.swap_apply_of_ne_of_ne had hbd]

/-- Conjugating `(b, c)` by `(a, b)` yields `(a, c)` when `c` is distinct from `a` and `b`. -/
theorem swap_braid {a b c : Atom} (hca : c ≠ a) (hcb : c ≠ b) (x : A) :
    Swap.swap a b (Swap.swap b c (Swap.swap a b x)) = Swap.swap a c x := by
  rw [SwapLaws.swap_swap, swap_involutive]
  simp [Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Identity `(m, a) (m, b) x = (a, b) (m, a) x` whenever `b ≠ m` and `a ≠ b`. -/
theorem swap_shared_atom {m a b : Atom} (hbm : b ≠ m) (hab : a ≠ b) (x : A) :
    Swap.swap m a (Swap.swap m b x) = Swap.swap a b (Swap.swap m a x) := by
  rw [SwapLaws.swap_swap]
  simp [Equiv.swap_apply_of_ne_of_ne hbm (Ne.symm hab)]

end SwapLawsBasic

/-- Base `SwapLaws` instance on `Atom`. -/
instance instSwapLawsAtom {Atom : Type u} [DecidableEq Atom] : SwapLaws Atom Atom where
  swap_id a x := by simp
  swap_rev a b x := by simp [Equiv.swap_comm]
  swap_sym a b x := by simp [Equiv.swap_comm]
  swap_swap a b c d x := (Equiv.swap a b).injective.map_swap c d x

/-! ## Structural `Swap` and `SwapLaws` Instances -/

/-- Componentwise swapping on products. -/
instance instSwapProd {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] : Swap Atom (A × B) where
  swap a b p := (Swap.swap a b p.1, Swap.swap a b p.2)

@[simp]
theorem swap_prod_mk {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] (a b : Atom) (x : A) (y : B) :
    Swap.swap a b (x, y) = (Swap.swap a b x, Swap.swap a b y) :=
  rfl

/-- `SwapLaws` for products. -/
instance instSwapLawsProd {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B]
    [SwapLaws Atom A] [SwapLaws Atom B] : SwapLaws Atom (A × B) where
  swap_id a p := Prod.ext (SwapLaws.swap_id a p.1) (SwapLaws.swap_id a p.2)
  swap_rev a b p := Prod.ext (SwapLaws.swap_rev a b p.1) (SwapLaws.swap_rev a b p.2)
  swap_sym a b p := Prod.ext (SwapLaws.swap_sym a b p.1) (SwapLaws.swap_sym a b p.2)
  swap_swap a b c d p :=
    Prod.ext (SwapLaws.swap_swap a b c d p.1) (SwapLaws.swap_swap a b c d p.2)

/-- Functorial swapping on `Option`. -/
instance instSwapOption {Atom : Type u} {A : Type v} [Swap Atom A] :
    Swap Atom (Option A) where
  swap a b o := o.map (Swap.swap a b)

@[simp]
theorem swap_option_none {Atom : Type u} {A : Type v} [Swap Atom A] (a b : Atom) :
    Swap.swap a b (none : Option A) = none :=
  rfl

@[simp]
theorem swap_option_some {Atom : Type u} {A : Type v} [Swap Atom A] (a b : Atom) (x : A) :
    Swap.swap a b (some x) = some (Swap.swap a b x) :=
  rfl

/-- `SwapLaws` for `Option`. -/
instance instSwapLawsOption {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] : SwapLaws Atom (Option A) where
  swap_id a o := by cases o <;> simp
  swap_rev a b o := by cases o <;> simp [SwapLaws.swap_rev]
  swap_sym a b o := by cases o <;> simp [SwapLaws.swap_sym]
  swap_swap a b c d o := by
    cases o with
    | none => rfl
    | some x => exact congrArg some (SwapLaws.swap_swap a b c d x)

/-- Elementwise swapping on `List`. -/
instance instSwapList {Atom : Type u} {A : Type v} [Swap Atom A] :
    Swap Atom (List A) where
  swap a b xs := xs.map (Swap.swap a b)

@[simp]
theorem swap_list_nil {Atom : Type u} {A : Type v} [Swap Atom A] (a b : Atom) :
    Swap.swap a b ([] : List A) = [] :=
  rfl

@[simp]
theorem swap_list_cons {Atom : Type u} {A : Type v} [Swap Atom A]
    (a b : Atom) (x : A) (xs : List A) :
    Swap.swap a b (x :: xs) = Swap.swap a b x :: Swap.swap a b xs :=
  rfl

/-- `SwapLaws` for `List`. -/
instance instSwapLawsList {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] : SwapLaws Atom (List A) where
  swap_id a xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  swap_rev a b xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [SwapLaws.swap_rev, ih]
  swap_sym a b xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [SwapLaws.swap_sym, ih]
  swap_swap a b c d xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [swap_list_cons, swap_list_cons, swap_list_cons, swap_list_cons,
        SwapLaws.swap_swap a b c d x, ih]

/-- Image swapping on `Finset`. -/
instance instSwapFinset {Atom : Type u} {A : Type v} [DecidableEq A] [Swap Atom A] :
    Swap Atom (Finset A) where
  swap a b s := s.image (Swap.swap a b)

/-- `Swap.swap` on a finite set computes the image under `Swap.swap`. -/
theorem swap_finset_eq_image {Atom : Type u} {A : Type v} [DecidableEq A] [Swap Atom A]
    (a b : Atom) (s : Finset A) :
    Swap.swap a b s = s.image (Swap.swap a b) :=
  rfl

/-- `SwapLaws` for `Finset`. -/
instance instSwapLawsFinset {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [DecidableEq A] [Swap Atom A] [SwapLaws Atom A] :
    SwapLaws Atom (Finset A) where
  swap_id a s := by
    ext x
    simp [swap_finset_eq_image]
  swap_rev a b s := by
    ext x
    simp [swap_finset_eq_image, SwapLaws.swap_rev]
  swap_sym a b s := by
    ext x
    simp [swap_finset_eq_image, SwapLaws.swap_sym]
  swap_swap a b c d s := by
    ext x
    simp only [swap_finset_eq_image, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨Swap.swap a b z, ⟨z, hz, rfl⟩, (SwapLaws.swap_swap a b c d z).symm⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨Swap.swap c d z, ⟨z, hz, rfl⟩, SwapLaws.swap_swap a b c d z⟩

/-- Swapping on disjoint sums `A ⊕ B`. -/
instance instSwapSum {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] : Swap Atom (A ⊕ B) where
  swap a b s := s.map (Swap.swap a b) (Swap.swap a b)

@[simp]
theorem swap_sum_inl {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] (a b : Atom) (x : A) :
    Swap.swap a b (Sum.inl x : A ⊕ B) = Sum.inl (Swap.swap a b x) :=
  rfl

@[simp]
theorem swap_sum_inr {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] (a b : Atom) (y : B) :
    Swap.swap a b (Sum.inr y : A ⊕ B) = Sum.inr (Swap.swap a b y) :=
  rfl

/-- `SwapLaws` for disjoint sums. -/
instance instSwapLawsSum {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B]
    [SwapLaws Atom A] [SwapLaws Atom B] : SwapLaws Atom (A ⊕ B) where
  swap_id a s := by cases s <;> simp
  swap_rev a b s := by cases s <;> simp [SwapLaws.swap_rev]
  swap_sym a b s := by cases s <;> simp [SwapLaws.swap_sym]
  swap_swap a b c d s := by
    cases s with
    | inl x => exact congrArg Sum.inl (SwapLaws.swap_swap a b c d x)
    | inr y => exact congrArg Sum.inr (SwapLaws.swap_swap a b c d y)

/-- Conjugation swapping on function spaces `A → B` (realizing equivariant distributivity of
swapping across function application, `main.tex`,
lines 1172–1176). -/
instance instSwapFun {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] : Swap Atom (A → B) where
  swap a b f x := Swap.swap a b (f (Swap.swap b a x))

/-- Pointwise evaluation of the conjugation swap action on functions. -/
theorem swap_fun_apply {Atom : Type u} {A : Type v} {B : Type w}
    [Swap Atom A] [Swap Atom B] (a b : Atom) (f : A → B) (x : A) :
    Swap.swap a b f x = Swap.swap a b (f (Swap.swap b a x)) :=
  rfl

/-- Distributivity of swapping across function application:
`swap a b (f x) = (swap a b f) (swap a b x)`. -/
theorem swap_apply_eq {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B] [SwapLaws Atom A]
    (a b : Atom) (f : A → B) (x : A) :
    Swap.swap a b (f x) = (Swap.swap a b f) (Swap.swap a b x) := by
  rw [swap_fun_apply, SwapLaws.swap_rev b a, swap_involutive]

/-- `SwapLaws` for function spaces under conjugation swapping. -/
instance instSwapLawsFun {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B]
    [SwapLaws Atom A] [SwapLaws Atom B] : SwapLaws Atom (A → B) where
  swap_id a f := by
    funext x
    simp [swap_fun_apply]
  swap_rev a b f := by
    funext x
    simp [swap_fun_apply, SwapLaws.swap_rev a b]
  swap_sym a b f := by
    funext x
    simp [swap_fun_apply, SwapLaws.swap_sym]
  swap_swap a b c d f := by
    funext x
    rw [swap_fun_apply, swap_fun_apply, swap_fun_apply, swap_fun_apply]
    rw [SwapLaws.swap_swap a b c d]
    congr 2
    rw [SwapLaws.swap_rev b a, SwapLaws.swap_rev d c,
      SwapLaws.swap_rev (Swap.swap a b d) (Swap.swap a b c), SwapLaws.swap_rev b a]
    have harg : Swap.swap a b (Swap.swap (Swap.swap a b c) (Swap.swap a b d) x) =
        Swap.swap c d (Swap.swap a b x) := by
      have h1 := (SwapLaws.swap_swap a b c d (Swap.swap a b x)).symm
      rw [swap_involutive] at h1
      rw [h1, swap_involutive]
    rw [harg]

/-! ## Equivalence Between `SwapLaws` and Finitary Symmetric Group Actions -/

/-- The subgroup of finitary permutations of `Atom`, generated by transpositions. -/
def FinitaryPerm (Atom : Type u) [DecidableEq Atom] : Subgroup (Equiv.Perm Atom) :=
  Subgroup.closure {σ : Equiv.Perm Atom | ∃ a b : Atom, σ = Equiv.swap a b}

/-- Evaluate a list of atom transpositions as a permutation of `Atom`. -/
@[expose]
def evalSwaps {Atom : Type u} [DecidableEq Atom] : List (Atom × Atom) → Equiv.Perm Atom
  | [] => 1
  | (a, b) :: l => Equiv.swap a b * evalSwaps l

/-- Apply a list of atom transpositions to an element of a `Swap` carrier. -/
@[expose]
def actSwaps {Atom : Type u} {A : Type v} [Swap Atom A] : List (Atom × Atom) → A → A
  | [], x => x
  | (a, b) :: l, x => Swap.swap a b (actSwaps l x)

@[simp]
theorem evalSwaps_nil {Atom : Type u} [DecidableEq Atom] :
    evalSwaps ([] : List (Atom × Atom)) = 1 :=
  rfl

@[simp]
theorem evalSwaps_cons {Atom : Type u} [DecidableEq Atom]
    (a b : Atom) (l : List (Atom × Atom)) :
    evalSwaps ((a, b) :: l) = Equiv.swap a b * evalSwaps l :=
  rfl

@[simp]
theorem evalSwaps_append {Atom : Type u} [DecidableEq Atom]
    (l₁ l₂ : List (Atom × Atom)) :
    evalSwaps (l₁ ++ l₂) = evalSwaps l₁ * evalSwaps l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rcases p with ⟨a, b⟩
    simp [ih, mul_assoc]

@[simp]
theorem actSwaps_nil {Atom : Type u} {A : Type v} [Swap Atom A] (x : A) :
    actSwaps ([] : List (Atom × Atom)) x = x :=
  rfl

@[simp]
theorem actSwaps_cons {Atom : Type u} {A : Type v} [Swap Atom A]
    (a b : Atom) (l : List (Atom × Atom)) (x : A) :
    actSwaps ((a, b) :: l) x = Swap.swap a b (actSwaps l x) :=
  rfl

@[simp]
theorem actSwaps_append {Atom : Type u} {A : Type v} [Swap Atom A]
    (l₁ l₂ : List (Atom × Atom)) (x : A) :
    actSwaps (l₁ ++ l₂) x = actSwaps l₁ (actSwaps l₂ x) := by
  induction l₁ with
  | nil => rfl
  | cons p l₁ ih =>
    rcases p with ⟨a, b⟩
    simp [ih]

/-- `actSwaps` on `Atom` itself agrees with applying `evalSwaps`. -/
theorem actSwaps_atom {Atom : Type u} [DecidableEq Atom]
    (l : List (Atom × Atom)) (c : Atom) :
    actSwaps l c = evalSwaps l c := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp [ih, Equiv.Perm.mul_apply]

private theorem evalSwaps_reverse {Atom : Type u} [DecidableEq Atom]
    (l : List (Atom × Atom)) : evalSwaps l.reverse = (evalSwaps l)⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp [evalSwaps_append, ih, Equiv.swap_inv]

/-- Every `evalSwaps l` lies in `FinitaryPerm Atom`. -/
theorem evalSwaps_mem_finitaryPerm {Atom : Type u} [DecidableEq Atom]
    (l : List (Atom × Atom)) : evalSwaps l ∈ FinitaryPerm Atom := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, b, rfl⟩) ih

/-- Every element of `FinitaryPerm Atom` is represented by some list of transpositions. -/
theorem exists_evalSwaps_eq {Atom : Type u} [DecidableEq Atom]
    {σ : Equiv.Perm Atom} (hσ : σ ∈ FinitaryPerm Atom) :
    ∃ l : List (Atom × Atom), evalSwaps l = σ := by
  refine Subgroup.closure_induction
    (k := {τ : Equiv.Perm Atom | ∃ a b, τ = Equiv.swap a b})
    (p := fun τ _ ↦ ∃ l : List (Atom × Atom), evalSwaps l = τ) ?_ ?_ ?_ ?_ hσ
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨[(a, b)], by simp⟩
  · exact ⟨[], rfl⟩
  · rintro _ _ _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, evalSwaps_append l₁ l₂⟩
  · rintro _ _ ⟨l, rfl⟩
    exact ⟨l.reverse, evalSwaps_reverse l⟩

private def swapListAtoms {Atom : Type u} [DecidableEq Atom] :
    List (Atom × Atom) → Finset Atom
  | [] => ∅
  | (a, b) :: l => insert a (insert b (swapListAtoms l))

private theorem swapListAtoms_append {Atom : Type u} [DecidableEq Atom]
    (k₁ k₂ : List (Atom × Atom)) :
    swapListAtoms (k₁ ++ k₂) = swapListAtoms k₁ ∪ swapListAtoms k₂ := by
  induction k₁ with
  | nil => simp [swapListAtoms]
  | cons p k₁ ih =>
    rcases p with ⟨u, v⟩
    simp [swapListAtoms, ih, Finset.insert_union]

private theorem evalSwaps_apply_of_notMem {Atom : Type u} [DecidableEq Atom]
    {l : List (Atom × Atom)} {m : Atom} (hm : m ∉ swapListAtoms l) :
    evalSwaps l m = m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp only [swapListAtoms, Finset.mem_insert, not_or] at hm
    rw [evalSwaps_cons, Equiv.Perm.mul_apply, ih hm.2.2]
    exact Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.1

/-- Commute `(m, evalSwaps k c)` past a swap list `k` that does not mention `m`. -/
private theorem push_swap_right {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    (m : Atom) (k : List (Atom × Atom)) (c : Atom) (hm : m ∉ swapListAtoms k) :
    evalSwaps ((m, evalSwaps k c) :: k) = evalSwaps (k ++ [(m, c)]) ∧
      ∀ y : A, actSwaps ((m, evalSwaps k c) :: k) y = actSwaps (k ++ [(m, c)]) y := by
  induction k with
  | nil => simp
  | cons q k ihk =>
    rcases q with ⟨u, v⟩
    simp only [swapListAtoms, Finset.mem_insert, not_or] at hm
    rcases ihk hm.2.2 with ⟨he1, ha1⟩
    have hswap_m : Equiv.swap u v m = m := Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.1
    constructor
    · rw [evalSwaps_cons, evalSwaps_cons, Equiv.Perm.mul_apply, ← mul_assoc]
      have hperm :
          Equiv.swap m (Equiv.swap u v (evalSwaps k c)) * Equiv.swap u v =
          Equiv.swap u v * Equiv.swap m (evalSwaps k c) := by
        ext z
        simp only [Equiv.Perm.mul_apply]
        have hmap := (Equiv.swap u v).injective.map_swap m (evalSwaps k c) z
        rw [hswap_m] at hmap
        exact hmap.symm
      rw [hperm, mul_assoc]
      have he1' : Equiv.swap m (evalSwaps k c) * evalSwaps k =
          evalSwaps k * Equiv.swap m c := by
        simpa [evalSwaps_cons, evalSwaps_append] using he1
      rw [he1', List.cons_append, evalSwaps_cons, evalSwaps_append, evalSwaps_cons,
        evalSwaps_nil, mul_one]
    · intro y
      rw [actSwaps_cons, actSwaps_cons, evalSwaps_cons, Equiv.Perm.mul_apply]
      have hstep :
          Swap.swap m (Equiv.swap u v (evalSwaps k c)) (Swap.swap u v (actSwaps k y)) =
          Swap.swap u v (Swap.swap m (evalSwaps k c) (actSwaps k y)) := by
        rw [SwapLaws.swap_swap u v m (evalSwaps k c)]
        simp [hswap_m]
      rw [hstep, ← actSwaps_cons, ha1 y]
      rfl

/-- Combine `(m, b)` with a normalized pair `(l₀, tail)` for `m ∈ S`. -/
private theorem normalize_prepend_m {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    (S : Finset Atom) (m b : Atom) (hbS : b ∈ S) (hbm : b ≠ m)
    (l₀ : List (Atom × Atom)) (tail : Option {c : Atom // c ∈ S.erase m})
    (hl₀ : swapListAtoms l₀ ⊆ S.erase m) :
    let l_in := match tail with | none => l₀ | some ⟨c, _⟩ => l₀ ++ [(m, c)]
    ∃ (l₁ : List (Atom × Atom)) (tail₁ : Option {c : Atom // c ∈ S.erase m}),
      swapListAtoms l₁ ⊆ S.erase m ∧
      let l_out := match tail₁ with | none => l₁ | some ⟨c, _⟩ => l₁ ++ [(m, c)]
      evalSwaps l_out = evalSwaps ((m, b) :: l_in) ∧
        ∀ x : A, actSwaps l_out x = actSwaps ((m, b) :: l_in) x := by
  have hm_not : m ∉ swapListAtoms l₀ := fun h ↦ (Finset.mem_erase.mp (hl₀ h)).1 rfl
  let b' := (evalSwaps l₀).symm b
  have hbb' : evalSwaps l₀ b' = b := Equiv.apply_symm_apply _ b
  have hb'_ne : b' ≠ m := by
    intro h
    have h1 : evalSwaps l₀ m = b := h ▸ hbb'
    rw [evalSwaps_apply_of_notMem hm_not] at h1
    exact hbm h1.symm
  have hb'_mem : b' ∈ S.erase m := by
    refine Finset.mem_erase.mpr ⟨hb'_ne, ?_⟩
    by_cases hmem : b' ∈ swapListAtoms l₀
    · exact (Finset.mem_erase.mp (hl₀ hmem)).2
    · have hfix : evalSwaps l₀ b' = b' := evalSwaps_apply_of_notMem hmem
      have : b' = b := hfix.symm.trans hbb'
      rw [this]
      exact hbS
  rcases push_swap_right (A := A) m l₀ b' hm_not with ⟨he1, ha1⟩
  rw [hbb'] at he1 ha1
  cases tail with
  | none =>
    exact ⟨l₀, some ⟨b', hb'_mem⟩, hl₀, he1.symm, fun x ↦ (ha1 x).symm⟩
  | some csub =>
    rcases csub with ⟨c, hc⟩
    have hc_ne : c ≠ m := (Finset.mem_erase.mp hc).1
    by_cases hbc : b' = c
    · subst hbc
      refine ⟨l₀, none, hl₀, ?_, ?_⟩
      · dsimp only
        rw [evalSwaps_cons, evalSwaps_append, ← mul_assoc]
        have hmid : Equiv.swap m b * evalSwaps l₀ = evalSwaps l₀ * Equiv.swap m b' := by
          simpa [evalSwaps_cons, evalSwaps_append] using he1
        rw [hmid, mul_assoc, evalSwaps_cons, evalSwaps_nil, mul_one, Equiv.swap_mul_self, mul_one]
      · intro x
        dsimp only
        rw [actSwaps_cons, actSwaps_append, ← actSwaps_cons, ha1, actSwaps_append,
          actSwaps_cons, actSwaps_nil, actSwaps_cons, actSwaps_nil, swap_involutive]
    · refine ⟨l₀ ++ [(b', c)], some ⟨b', hb'_mem⟩, ?_, ?_, ?_⟩
      · rw [swapListAtoms_append]
        refine Finset.union_subset hl₀ ?_
        intro z hz
        simp only [swapListAtoms, Finset.mem_insert, Finset.notMem_empty, or_false] at hz
        rcases hz with rfl | rfl
        · exact hb'_mem
        · exact hc
      · dsimp only
        have hmid : Equiv.swap m b * evalSwaps l₀ = evalSwaps l₀ * Equiv.swap m b' := by
          simpa [evalSwaps_cons, evalSwaps_append] using he1
        calc
          evalSwaps (l₀ ++ [(b', c)] ++ [(m, b')])
              = evalSwaps l₀ * (Equiv.swap b' c * Equiv.swap m b') := by
                simp [evalSwaps_append]
          _ = evalSwaps l₀ * (Equiv.swap m b' * Equiv.swap m c) := by
                congr 1
                ext z
                simp only [Equiv.Perm.mul_apply]
                have hmap := (Equiv.swap m b').injective.map_swap m c z
                simp only [Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hc_ne (Ne.symm hbc)] at hmap
                exact hmap.symm
          _ = (evalSwaps l₀ * Equiv.swap m b') * Equiv.swap m c := (mul_assoc _ _ _).symm
          _ = (Equiv.swap m b * evalSwaps l₀) * Equiv.swap m c := by rw [← hmid]
          _ = evalSwaps ((m, b) :: (l₀ ++ [(m, c)])) := by simp [evalSwaps_append, mul_assoc]
      · intro x
        dsimp only
        calc
          actSwaps (l₀ ++ [(b', c)] ++ [(m, b')]) x
              = actSwaps l₀ (Swap.swap b' c (Swap.swap m b' x)) := by simp [actSwaps_append]
          _ = actSwaps l₀ (Swap.swap m b' (Swap.swap m c x)) := by
                rw [← swap_shared_atom hc_ne hbc x]
          _ = actSwaps (l₀ ++ [(m, b')]) (Swap.swap m c x) := by simp [actSwaps_append]
          _ = actSwaps ((m, b) :: l₀) (Swap.swap m c x) := (ha1 _).symm
          _ = actSwaps ((m, b) :: (l₀ ++ [(m, c)])) x := by simp [actSwaps_append]

/-- Normalize any swap list with atoms in `S` so that `m ∈ S` appears at most once at the end. -/
private theorem normalize_swap_list_at {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    (S : Finset Atom) (m : Atom) (l : List (Atom × Atom)) (hl : swapListAtoms l ⊆ S) :
    ∃ (l₀ : List (Atom × Atom)) (tail : Option {c : Atom // c ∈ S.erase m}),
      swapListAtoms l₀ ⊆ S.erase m ∧
      let l' := match tail with | none => l₀ | some ⟨c, _⟩ => l₀ ++ [(m, c)]
      evalSwaps l' = evalSwaps l ∧ ∀ x : A, actSwaps l' x = actSwaps l x := by
  induction l with
  | nil => exact ⟨[], none, Finset.empty_subset _, rfl, fun _ ↦ rfl⟩
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    have haS : a ∈ S := hl (by simp [swapListAtoms])
    have hbS : b ∈ S := hl (by simp [swapListAtoms])
    have hlS : swapListAtoms l ⊆ S := fun z hz ↦ hl (by simp [swapListAtoms, hz])
    rcases ih hlS with ⟨l₀, tail, hl₀, heval, hact⟩
    by_cases hab : a = b
    · subst hab
      refine ⟨l₀, tail, hl₀, ?_, ?_⟩
      · rw [evalSwaps_cons, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
        exact heval
      · intro x
        simpa [actSwaps_cons] using hact x
    · by_cases ham : a = m
      · subst ham
        rcases normalize_prepend_m (A := A) S a b hbS (Ne.symm hab) l₀ tail hl₀ with
          ⟨l₁, tail₁, hl₁, he1, ha1⟩
        refine ⟨l₁, tail₁, hl₁, ?_, ?_⟩
        · rw [he1, evalSwaps_cons, evalSwaps_cons, heval]
        · intro x
          rw [ha1 x, actSwaps_cons, actSwaps_cons, hact x]
      · by_cases hbm : b = m
        · subst hbm
          rcases normalize_prepend_m (A := A) S b a haS hab l₀ tail hl₀ with
            ⟨l₁, tail₁, hl₁, he1, ha1⟩
          refine ⟨l₁, tail₁, hl₁, ?_, ?_⟩
          · rw [he1, evalSwaps_cons, evalSwaps_cons, Equiv.swap_comm, heval]
          · intro x
            rw [ha1 x, actSwaps_cons, actSwaps_cons, SwapLaws.swap_rev, hact x]
        · have haE : a ∈ S.erase m := Finset.mem_erase.mpr ⟨ham, haS⟩
          have hbE : b ∈ S.erase m := Finset.mem_erase.mpr ⟨hbm, hbS⟩
          refine ⟨(a, b) :: l₀, tail, ?_, ?_, ?_⟩
          · intro z hz
            simp only [swapListAtoms, Finset.mem_insert] at hz
            rcases hz with rfl | rfl | hz
            · exact haE
            · exact hbE
            · exact hl₀ hz
          · cases tail with
            | none => simpa [evalSwaps_cons] using congrArg (Equiv.swap a b * ·) heval
            | some c =>
              simpa [List.cons_append, evalSwaps_cons] using
                congrArg (Equiv.swap a b * ·) heval
          · intro x
            cases tail with
            | none => simpa [actSwaps_cons] using congrArg (Swap.swap a b) (hact x)
            | some c =>
              simpa [List.cons_append, actSwaps_cons] using
                congrArg (Swap.swap a b) (hact x)

/-- If a list of transpositions evaluates to the identity permutation, it acts trivially under any
`SwapLaws` instance. -/
theorem actSwaps_eq_self_of_evalSwaps_eq_one {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    (l : List (Atom × Atom)) (hl : evalSwaps l = 1) (x : A) :
    actSwaps l x = x := by
  suffices h : ∀ (n : ℕ) (S : Finset Atom) (k : List (Atom × Atom)),
      S.card = n → swapListAtoms k ⊆ S → evalSwaps k = 1 → actSwaps k x = x from
    h (swapListAtoms l).card (swapListAtoms l) l rfl (Finset.Subset.refl _) hl
  intro n
  induction n with
  | zero =>
    intro S k hcard hk _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    cases k with
    | nil => rfl
    | cons p k' =>
      rcases p with ⟨a, b⟩
      have ha : a ∈ S := hk (by simp [swapListAtoms])
      rw [hS] at ha
      exact absurd ha (Finset.notMem_empty a)
  | succ n ih =>
    intro S k hcard hk heval
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨m, hm⟩
    rcases normalize_swap_list_at (A := A) S m k hk with ⟨l₀, tail, hl₀, heval', hact'⟩
    cases tail with
    | none =>
      dsimp only at heval' hact'
      rw [← hact' x]
      apply ih (S.erase m) l₀
      · rw [Finset.card_erase_of_mem hm, hcard]
        omega
      · exact hl₀
      · rw [heval', heval]
    | some csub =>
      rcases csub with ⟨c, hc⟩
      dsimp only at heval' hact'
      exfalso
      have hm_not : m ∉ swapListAtoms l₀ := fun h ↦ (Finset.mem_erase.mp (hl₀ h)).1 rfl
      have hcm : c ≠ m := (Finset.mem_erase.mp hc).1
      have h1 : evalSwaps (l₀ ++ [(m, c)]) m = m := by
        rw [heval', heval]
        rfl
      rw [evalSwaps_append, Equiv.Perm.mul_apply, evalSwaps_cons, evalSwaps_nil, mul_one,
        Equiv.swap_apply_left] at h1
      have h2 : evalSwaps l₀ m = m := evalSwaps_apply_of_notMem hm_not
      exact hcm ((evalSwaps l₀).injective (h1.trans h2.symm))

/-- Two transposition lists representing the same permutation of `Atom` act identically on any
`SwapLaws` carrier. -/
theorem actSwaps_congr {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    {l₁ l₂ : List (Atom × Atom)} (h : evalSwaps l₁ = evalSwaps l₂) (x : A) :
    actSwaps l₁ x = actSwaps l₂ x := by
  have hrev : ∀ (k : List (Atom × Atom)) (y : A), actSwaps k.reverse (actSwaps k y) = y := by
    intro k
    induction k with
    | nil => intro y; rfl
    | cons p k ih =>
      intro y
      rcases p with ⟨a, b⟩
      rw [List.reverse_cons, actSwaps_append, actSwaps_cons, actSwaps_cons, actSwaps_nil,
        swap_involutive, ih y]
  have hid : evalSwaps (l₂.reverse ++ l₁) = 1 := by
    rw [evalSwaps_append, evalSwaps_reverse, h, inv_mul_cancel]
  have hstep := actSwaps_eq_self_of_evalSwaps_eq_one (l₂.reverse ++ l₁) hid x
  rw [actSwaps_append] at hstep
  have hact_rev : actSwaps l₂ (actSwaps l₂.reverse (actSwaps l₁ x)) = actSwaps l₁ x := by
    have htmp := hrev l₂.reverse (actSwaps l₁ x)
    simpa using htmp
  rw [← hact_rev, hstep]

/-- Canonical `MulAction` of the finitary symmetric group `FinitaryPerm Atom` induced by
`SwapLaws`. -/
@[instance_reducible]
noncomputable def mulActionFinitaryPerm (Atom : Type u) (A : Type v)
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] :
    MulAction (FinitaryPerm Atom) A where
  smul σ x := actSwaps (exists_evalSwaps_eq σ.2).choose x
  one_smul x := by
    have h := (exists_evalSwaps_eq (1 : FinitaryPerm Atom).2).choose_spec
    exact actSwaps_eq_self_of_evalSwaps_eq_one _ h x
  mul_smul σ τ x := by
    let lσ := (exists_evalSwaps_eq σ.2).choose
    let lτ := (exists_evalSwaps_eq τ.2).choose
    let lστ := (exists_evalSwaps_eq (σ * τ).2).choose
    have hσ : evalSwaps lσ = σ.1 := (exists_evalSwaps_eq σ.2).choose_spec
    have hτ : evalSwaps lτ = τ.1 := (exists_evalSwaps_eq τ.2).choose_spec
    have hστ : evalSwaps lστ = (σ * τ).1 := (exists_evalSwaps_eq (σ * τ).2).choose_spec
    have heq : evalSwaps lστ = evalSwaps (lσ ++ lτ) := by
      rw [hστ, evalSwaps_append, hσ, hτ]
      rfl
    change actSwaps lστ x = actSwaps lσ (actSwaps lτ x)
    simpa [actSwaps_append] using actSwaps_congr heq x

/-- Every atom transposition belongs to `FinitaryPerm Atom`. -/
theorem swap_mem_finitaryPerm {Atom : Type u} [DecidableEq Atom] (a b : Atom) :
    Equiv.swap a b ∈ FinitaryPerm Atom :=
  Subgroup.subset_closure ⟨a, b, rfl⟩

/-- On a transposition `Equiv.swap a b`, the induced `MulAction` equals `Swap.swap a b`. -/
theorem mulActionFinitaryPerm_swap {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] (a b : Atom) (x : A) :
    let _ := mulActionFinitaryPerm Atom A
    (⟨Equiv.swap a b, swap_mem_finitaryPerm a b⟩ : FinitaryPerm Atom) • x =
      Swap.swap a b x := by
  let _ := mulActionFinitaryPerm Atom A
  have hmem : Equiv.swap a b ∈ FinitaryPerm Atom := swap_mem_finitaryPerm a b
  change actSwaps (exists_evalSwaps_eq hmem).choose x = Swap.swap a b x
  have heq : evalSwaps (exists_evalSwaps_eq hmem).choose = evalSwaps [(a, b)] := by
    simpa using (exists_evalSwaps_eq hmem).choose_spec
  simpa using actSwaps_congr heq x

/-! ## Support, Finite Support, Equivariance, Freshness, and `freshAtom` -/

/-- A finite set of atoms `s` supports `x` if swapping any two atoms outside `s` leaves `x`
invariant. -/
def Supports {Atom : Type u} {A : Type v} [Swap Atom A] (s : Finset Atom) (x : A) : Prop :=
  ∀ a b : Atom, a ∉ s → b ∉ s → Swap.swap b a x = x

/-- Introduction rule for `Supports`. -/
theorem Supports.intro {Atom : Type u} {A : Type v} [Swap Atom A]
    {s : Finset Atom} {x : A}
    (h : ∀ a b : Atom, a ∉ s → b ∉ s → Swap.swap b a x = x) : Supports s x :=
  h

/-- Elimination rule for `Supports`. -/
theorem Supports.elim {Atom : Type u} {A : Type v} [Swap Atom A]
    {s : Finset Atom} {x : A} (hs : Supports s x)
    {a b : Atom} (ha : a ∉ s) (hb : b ∉ s) : Swap.swap b a x = x :=
  hs a b ha hb

/-- `x` has finite support (`FinSupp` in `main.tex`,
lines 1182–1205). -/
def HasFinSupp (Atom : Type u) {A : Type v} [Swap Atom A] (x : A) : Prop :=
  New2 (fun a b : Atom ↦ Swap.swap b a x = x)

/-- `x` is equivariant if every atom transposition fixes `x`
(`Equivariant` in `main.tex`, lines 1209–1230). -/
def IsEquivariant (Atom : Type u) {A : Type v} [Swap Atom A] (x : A) : Prop :=
  ∀ a b : Atom, Swap.swap b a x = x

/-- Nominal freshness `a # x`: swapping `a` with co-finitely many atoms `b` leaves `x` fixed. -/
def Fresh {Atom : Type u} {A : Type v} [Swap Atom A] (a : Atom) (x : A) : Prop :=
  New (fun b : Atom ↦ Swap.swap b a x = x)

/-- Introduction rule for `Fresh`. -/
theorem Fresh.intro {Atom : Type u} {A : Type v} [Swap Atom A]
    {a : Atom} {x : A} (s : Finset Atom) (h : ∀ b, b ∉ s → Swap.swap b a x = x) :
    Fresh a x :=
  New.intro s h

/-- Elimination rule for `Fresh`. -/
theorem Fresh.elim {Atom : Type u} {A : Type v} [Swap Atom A]
    {a : Atom} {x : A} (h : Fresh a x) :
    ∃ s : Finset Atom, ∀ b, b ∉ s → Swap.swap b a x = x :=
  h

/-- Characterization of `HasFinSupp` via `Supports`. -/
theorem hasFinSupp_iff_exists_supports {Atom : Type u} {A : Type v} [Swap Atom A] (x : A) :
    HasFinSupp Atom x ↔ ∃ s : Finset Atom, Supports s x :=
  Iff.rfl

/-- Characterization of `IsEquivariant` as admitting the empty support (`∅`), matching
`main.tex` (lines 1216–1230). -/
theorem isEquivariant_iff_supports_empty {Atom : Type u} {A : Type v} [Swap Atom A] (x : A) :
    IsEquivariant Atom x ↔ Supports (∅ : Finset Atom) x := by
  constructor
  · intro h
    exact Supports.intro fun a b _ _ ↦ h a b
  · intro h a b
    exact h.elim (Finset.notMem_empty a) (Finset.notMem_empty b)

/-- Characterization of `IsEquivariant` matching the list-based `p.proj₁ = []` definition in
`main.tex` (lines 1219–1230). -/
theorem isEquivariant_iff_exists_nil_list {Atom : Type u} {A : Type v} [Swap Atom A] (x : A) :
    IsEquivariant Atom x ↔ ∃ (xs : List Atom),
      (∀ a b, a ∉ xs → b ∉ xs → Swap.swap b a x = x) ∧ xs = [] := by
  constructor
  · intro h
    exact ⟨[], fun a b _ _ ↦ h a b, rfl⟩
  · rintro ⟨xs, hxs, rfl⟩ a b
    exact hxs a b List.not_mem_nil List.not_mem_nil

/-- A function `f : A → B` is equivariant iff swapping commutes with `f`. -/
theorem isEquivariant_fun_iff {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B] [SwapLaws Atom A] (f : A → B) :
    IsEquivariant Atom f ↔ ∀ (a b : Atom) (x : A), Swap.swap a b (f x) = f (Swap.swap a b x) := by
  constructor
  · intro hf a b x
    have h := congrFun (hf b a) (Swap.swap a b x)
    rw [swap_fun_apply, SwapLaws.swap_rev b a, swap_involutive] at h
    exact h
  · intro hf a b
    funext x
    rw [swap_fun_apply, hf b a, SwapLaws.swap_rev a b, swap_involutive]

/-- Support is upward-closed under finite-set inclusion. -/
theorem Supports.mono {Atom : Type u} {A : Type v} [Swap Atom A]
    {s t : Finset Atom} {x : A} (hst : s ⊆ t) (hs : Supports s x) : Supports t x :=
  Supports.intro fun _ _ ha hb ↦ hs.elim (fun h ↦ ha (hst h)) (fun h ↦ hb (hst h))

/-- Every atom outside a supporting set `s` of `x` is fresh for `x`. -/
theorem fresh_of_notMem_supports {Atom : Type u} {A : Type v} [Swap Atom A]
    {s : Finset Atom} {x : A} {a : Atom} (hs : Supports s x) (ha : a ∉ s) : Fresh a x :=
  ⟨s, fun _ hb ↦ hs.elim ha hb⟩

/-- Swapping two atoms both fresh for `x` fixes `x`. -/
theorem swap_eq_of_fresh {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Cslib.HasFresh Atom] [Swap Atom A] [SwapLaws Atom A]
    {a b : Atom} {x : A} (ha : Fresh a x) (hb : Fresh b x) :
    Swap.swap a b x = x := by
  by_cases hab : a = b
  · subst hab
    exact SwapLaws.swap_id a x
  · rcases ha with ⟨sa, hsa⟩
    rcases hb with ⟨sb, hsb⟩
    let c := Cslib.HasFresh.fresh (insert a (insert b (sa ∪ sb)))
    have hc : c ∉ insert a (insert b (sa ∪ sb)) := Cslib.HasFresh.fresh_notMem _
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hc
    rcases hc with ⟨_, hcb, hcsa, hcsb⟩
    have h1 : Swap.swap c a x = x := hsa c hcsa
    have h2 : Swap.swap c b x = x := hsb c hcsb
    have hsw : Equiv.swap c a b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hcb) (Ne.symm hab)
    calc
      Swap.swap a b x = Swap.swap a b (Swap.swap c a (Swap.swap c b (Swap.swap c a x))) := by
        rw [h1, h2, h1]
      _ = Swap.swap a b
            (Swap.swap (Swap.swap c a c) (Swap.swap c a b) (Swap.swap c a (Swap.swap c a x))) := by
        rw [SwapLaws.swap_swap c a c b]
      _ = Swap.swap a b (Swap.swap a b x) := by
        rw [swap_atom_eq, swap_atom_eq, Equiv.swap_apply_left, hsw, swap_involutive c a x]
      _ = x := swap_involutive a b x

/-- Equivariance of `Supports`: swapping `c` and `d` pushes a support `s` forward by `Equiv.swap`.
-/
theorem Supports.image_swap {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    {s : Finset Atom} {x : A} (hs : Supports s x) (c d : Atom) :
    Supports (s.image (Equiv.swap c d)) (Swap.swap c d x) := by
  refine Supports.intro fun a b ha hb ↦ ?_
  have ha' : Equiv.swap c d a ∉ s := fun h ↦
    ha (Finset.mem_image.mpr ⟨Equiv.swap c d a, h, Equiv.swap_apply_self c d a⟩)
  have hb' : Equiv.swap c d b ∉ s := fun h ↦
    hb (Finset.mem_image.mpr ⟨Equiv.swap c d b, h, Equiv.swap_apply_self c d b⟩)
  have h1 : Swap.swap (Equiv.swap c d b) (Equiv.swap c d a) x = x := hs.elim ha' hb'
  calc
    Swap.swap b a (Swap.swap c d x)
        = Swap.swap (Equiv.swap c d (Equiv.swap c d b))
            (Equiv.swap c d (Equiv.swap c d a)) (Swap.swap c d x) := by
          simp
    _ = Swap.swap c d (Swap.swap (Equiv.swap c d b) (Equiv.swap c d a) x) :=
          (SwapLaws.swap_swap c d _ _ x).symm
    _ = Swap.swap c d x := by rw [h1]

/-- Equivariance of `Fresh`: `swap c d a # swap c d x ↔ a # x`. -/
theorem fresh_swap_iff {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] (c d a : Atom) (x : A) :
    Fresh (Swap.swap c d a) (Swap.swap c d x) ↔ Fresh a x := by
  have hdir : ∀ (u v a' : Atom) (y : A),
      Fresh a' y → Fresh (Swap.swap u v a') (Swap.swap u v y) := by
    intro u v a' y ⟨s, hs⟩
    refine ⟨s.image (Equiv.swap u v), fun b hb ↦ ?_⟩
    have hb' : Equiv.swap u v b ∉ s := fun h ↦
      hb (Finset.mem_image.mpr ⟨Equiv.swap u v b, h, Equiv.swap_apply_self u v b⟩)
    calc
      Swap.swap b (Swap.swap u v a') (Swap.swap u v y)
          = Swap.swap (Swap.swap u v (Swap.swap u v b)) (Swap.swap u v a') (Swap.swap u v y) := by
            simp
      _ = Swap.swap u v (Swap.swap (Swap.swap u v b) a' y) :=
            (SwapLaws.swap_swap u v _ _ y).symm
      _ = Swap.swap u v y := by
            rw [swap_atom_eq, hs _ hb']
  constructor
  · intro h
    have h' := hdir c d _ _ h
    simpa [swap_involutive] using h'
  · exact hdir c d a x

/-- Support of function application: if `s` supports `f` and `t` supports `x`, then `s ∪ t`
supports `f x`. -/
theorem Supports.apply {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B] [SwapLaws Atom A]
    {s t : Finset Atom} {f : A → B} {x : A}
    (hf : Supports s f) (hx : Supports t x) : Supports (s ∪ t) (f x) := by
  refine Supports.intro fun a b ha hb ↦ ?_
  rw [Finset.mem_union] at ha hb
  push Not at ha hb
  rw [swap_apply_eq, hf.elim ha.1 hb.1, hx.elim ha.2 hb.2]

/-- Typeclass equipping a nominal type `A` with an explicit computable finite support function
`supp : A → Finset Atom` (`FinitelySupported` in
`main.tex`, line 1630). -/
class FinitelySupported (Atom : Type u) (A : Type v) [Swap Atom A] where
  /-- A finite set of atoms supporting a value of type `A`. -/
  supp : A → Finset Atom
  /-- Proof that `supp x` indeed supports `x`. -/
  supports_supp (x : A) : Supports (supp x) x

/-- Every element of a `FinitelySupported` type satisfies `HasFinSupp`. -/
theorem hasFinSupp_of_finitelySupported {Atom : Type u} {A : Type v}
    [Swap Atom A] [FinitelySupported Atom A] (x : A) : HasFinSupp Atom x :=
  ⟨FinitelySupported.supp x, FinitelySupported.supports_supp x⟩

/-- Constructive fresh-atom generator (`freshAtom : A → Atom` in
`main.tex`, lines 1239–1247), implemented via `Cslib.HasFresh` on
`FinitelySupported.supp x`. -/
@[expose]
def freshAtom (Atom : Type u) {A : Type v}
    [Cslib.HasFresh Atom] [Swap Atom A] [FinitelySupported Atom A] (x : A) : Atom :=
  Cslib.HasFresh.fresh (FinitelySupported.supp (Atom := Atom) x)

/-- `freshAtom Atom x` does not belong to `FinitelySupported.supp x`. -/
theorem freshAtom_notMem_supp {Atom : Type u} {A : Type v}
    [Cslib.HasFresh Atom] [Swap Atom A] [FinitelySupported Atom A] (x : A) :
    freshAtom Atom x ∉ FinitelySupported.supp (Atom := Atom) x :=
  Cslib.HasFresh.fresh_notMem (FinitelySupported.supp (Atom := Atom) x)

/-- `freshAtom Atom x` is nominally fresh for `x`. -/
theorem freshAtom_fresh {Atom : Type u} {A : Type v}
    [Cslib.HasFresh Atom] [Swap Atom A] [FinitelySupported Atom A] (x : A) :
    Fresh (freshAtom Atom x) x :=
  fresh_of_notMem_supports (FinitelySupported.supports_supp x) (freshAtom_notMem_supp x)

/-- `FinitelySupported` instance for `Atom` (`supp a = {a}`). -/
instance instFinitelySupportedAtom {Atom : Type u} [DecidableEq Atom] :
    FinitelySupported Atom Atom where
  supp a := {a}
  supports_supp x := Supports.intro fun a b ha hb ↦ by
    simp only [Finset.mem_singleton] at ha hb
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm ha)

@[simp]
theorem supp_atom {Atom : Type u} [DecidableEq Atom] (a : Atom) :
    FinitelySupported.supp (Atom := Atom) a = {a} :=
  rfl

/-- `FinitelySupported` instance for products (`supp (x, y) = supp x ∪ supp y`). -/
instance instFinitelySupportedProd {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B]
    [FinitelySupported Atom A] [FinitelySupported Atom B] :
    FinitelySupported Atom (A × B) where
  supp p := FinitelySupported.supp p.1 ∪ FinitelySupported.supp p.2
  supports_supp p := Supports.intro fun a b ha hb ↦ by
    rw [Finset.mem_union] at ha hb
    push Not at ha hb
    exact Prod.ext
      ((FinitelySupported.supports_supp p.1).elim ha.1 hb.1)
      ((FinitelySupported.supports_supp p.2).elim ha.2 hb.2)

@[simp]
theorem supp_prod_mk {Atom : Type u} {A : Type v} {B : Type w}
    [DecidableEq Atom] [Swap Atom A] [Swap Atom B]
    [FinitelySupported Atom A] [FinitelySupported Atom B] (x : A) (y : B) :
    FinitelySupported.supp (Atom := Atom) (x, y) =
      FinitelySupported.supp x ∪ FinitelySupported.supp y :=
  rfl

/-- `FinitelySupported` instance for `Option`. -/
instance instFinitelySupportedOption {Atom : Type u} {A : Type v}
    [Swap Atom A] [FinitelySupported Atom A] :
    FinitelySupported Atom (Option A) where
  supp
    | none => ∅
    | some x => FinitelySupported.supp x
  supports_supp o := Supports.intro fun a b ha hb ↦ by
    cases o with
    | none => rfl
    | some x => exact congrArg some ((FinitelySupported.supports_supp x).elim ha hb)

/-- `FinitelySupported` instance for `List`. -/
instance instFinitelySupportedList {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [FinitelySupported Atom A] :
    FinitelySupported Atom (List A) where
  supp xs := xs.foldr (fun x acc ↦ FinitelySupported.supp x ∪ acc) ∅
  supports_supp xs := Supports.intro fun a b ha hb ↦ by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, Finset.mem_union, not_or] at ha hb
      rw [swap_list_cons, (FinitelySupported.supports_supp x).elim ha.1 hb.1, ih ha.2 hb.2]

/-- `FinitelySupported` instance for finite sets of atoms (`supp s = s`). -/
instance instFinitelySupportedFinsetAtom {Atom : Type u} [DecidableEq Atom] :
    FinitelySupported Atom (Finset Atom) where
  supp s := s
  supports_supp s := Supports.intro fun a b ha hb ↦ by
    rw [swap_finset_eq_image]
    ext c
    simp only [Finset.mem_image, swap_atom_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hda : d ≠ a := fun h ↦ ha (h ▸ hd)
      have hdb : d ≠ b := fun h ↦ hb (h ▸ hd)
      rwa [Equiv.swap_apply_of_ne_of_ne hdb hda]
    · intro hc
      have hca : c ≠ a := fun h ↦ ha (h ▸ hc)
      have hcb : c ≠ b := fun h ↦ hb (h ▸ hc)
      exact ⟨c, hc, Equiv.swap_apply_of_ne_of_ne hcb hca⟩

@[simp]
theorem supp_finset_atom {Atom : Type u} [DecidableEq Atom] (s : Finset Atom) :
    FinitelySupported.supp (Atom := Atom) s = s :=
  rfl

/-! ## Atom Abstraction (`Abs`) and Total Concretion (`conc`) -/

/-- Atom abstraction (`Abs` in `main.tex`, lines 1256–1269 and
1437–1496): a pair of a bound atom and a body. -/
@[ext]
structure Abs (Atom : Type u) (A : Type v) where
  /-- The bound atom of the abstraction. -/
  atom : Atom
  /-- The body of the abstraction. -/
  body : A
deriving DecidableEq

/-- Explicit equivalence between `Abs Atom A` and `Atom × A`
(`main.tex`, line 1264). -/
@[expose, simps]
def absEquivProd {Atom : Type u} {A : Type v} : Abs Atom A ≃ Atom × A where
  toFun f := (f.atom, f.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total concretion on atom abstractions (`conc` in
`main.tex`, lines 1274–1294):
`conc ⟨a, x⟩ b = swap b a x`. -/
@[expose]
def conc {Atom : Type u} {A : Type v} [Swap Atom A] (f : Abs Atom A) (b : Atom) : A :=
  Swap.swap b f.atom f.body

/-- Equation lemma for `conc` on a constructor `⟨a, x⟩`. -/
@[simp]
theorem conc_mk {Atom : Type u} {A : Type v} [Swap Atom A] (a b : Atom) (x : A) :
    conc ⟨a, x⟩ b = Swap.swap b a x :=
  rfl

/-- Concreting an abstraction at its own bound atom recovers the body. -/
@[simp]
theorem conc_self {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] (f : Abs Atom A) :
    conc f f.atom = f.body :=
  SwapLaws.swap_id f.atom f.body

/-- `Swap` instance on `Abs` (`↔Abs` in `main.tex`,
lines 1304–1328). -/
instance instSwapAbs {Atom : Type u} {A : Type v} [DecidableEq Atom] [Swap Atom A] :
    Swap Atom (Abs Atom A) where
  swap a b f := ⟨Swap.swap a b f.atom, Swap.swap a b f.body⟩

@[simp]
theorem swap_abs_mk {Atom : Type u} {A : Type v} [DecidableEq Atom] [Swap Atom A]
    (a b c : Atom) (x : A) :
    Swap.swap a b (⟨c, x⟩ : Abs Atom A) = ⟨Swap.swap a b c, Swap.swap a b x⟩ :=
  rfl

/-- `SwapLaws` instance on `Abs`. -/
instance instSwapLawsAbs {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] :
    SwapLaws Atom (Abs Atom A) where
  swap_id a f := Abs.ext (SwapLaws.swap_id a f.atom) (SwapLaws.swap_id a f.body)
  swap_rev a b f := Abs.ext (SwapLaws.swap_rev a b f.atom) (SwapLaws.swap_rev a b f.body)
  swap_sym a b f := Abs.ext (SwapLaws.swap_sym a b f.atom) (SwapLaws.swap_sym a b f.body)
  swap_swap a b c d f :=
    Abs.ext (SwapLaws.swap_swap a b c d f.atom) (SwapLaws.swap_swap a b c d f.body)

/-- `FinitelySupported` instance on `Abs` (syntactic support `insert f.atom (supp f.body)`). -/
instance instFinitelySupportedAbs {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [FinitelySupported Atom A] :
    FinitelySupported Atom (Abs Atom A) where
  supp f := insert f.atom (FinitelySupported.supp f.body)
  supports_supp f := Supports.intro fun a b ha hb ↦ by
    simp only [Finset.mem_insert, not_or] at ha hb
    refine Abs.ext ?_ ?_
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb.1) (Ne.symm ha.1)
    · exact (FinitelySupported.supports_supp f.body).elim ha.2 hb.2

@[simp]
theorem supp_abs_mk {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [FinitelySupported Atom A] (c : Atom) (x : A) :
    FinitelySupported.supp (Atom := Atom) (⟨c, x⟩ : Abs Atom A) =
      insert c (FinitelySupported.supp x) :=
  rfl

/-- Equivariance of total concretion: `swap a b (conc f c) = conc (swap a b f) (swap a b c)`. -/
theorem conc_equivariant {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    (a b c : Atom) (f : Abs Atom A) :
    Swap.swap a b (conc f c) = conc (Swap.swap a b f) (Swap.swap a b c) :=
  SwapLaws.swap_swap a b c f.atom f.body

/-- Total concretion `conc` is an equivariant binary function. -/
theorem isEquivariant_conc {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A] :
    IsEquivariant Atom (conc (Atom := Atom) (A := A)) := by
  rw [isEquivariant_fun_iff]
  intro a b f
  funext c
  rw [swap_fun_apply, SwapLaws.swap_rev b a, conc_equivariant, swap_involutive]

/-- If `s` supports an abstraction `f`, then `insert b s` supports `conc f b`. -/
theorem Supports.conc {Atom : Type u} {A : Type v}
    [DecidableEq Atom] [Swap Atom A] [SwapLaws Atom A]
    {s : Finset Atom} {f : Abs Atom A} (hf : Supports s f) (b : Atom) :
    Supports (insert b s) (conc f b) := by
  refine Supports.intro fun c d hc hd ↦ ?_
  simp only [Finset.mem_insert, not_or] at hc hd
  rw [conc_equivariant, hf.elim hc.2 hd.2,
    swap_atom_eq, Equiv.swap_apply_of_ne_of_ne (Ne.symm hd.1) (Ne.symm hc.1)]

end Papers.arxiv_2603_03968

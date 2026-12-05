module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Basic.Finite.Defs
import Mathlib.Logic.Function.Basic

/-!
# Propositional Hereditary Harrop Formulae with Second-Order Atomic Quantification

Syntax, locally nameless binding operations, atom occurrences, and basic structural properties
for second-order propositional hereditary Harrop formulae over `At : Type u`. Syntactic classes
(definite, goal, and neutral formulae) live in `Papers.«arxiv-2603.13018».LPFormulaClasses`.

## Main declarations

- `Papers.«arxiv-2603.13018».LPFormula`: second-order hereditary Harrop formula syntax with
  concrete atoms, locally nameless bound predicate variables, `imp`, `and`, `or`, and `all`.
- `Papers.«arxiv-2603.13018».LPFormula.size`, `Papers.«arxiv-2603.13018».LPFormula.atoms`,
  `Papers.«arxiv-2603.13018».LPFormula.atoms_finite`:
  structural complexity and finiteness of concrete atom occurrences.
- `Papers.«arxiv-2603.13018».LPFormula.atomsSet`,
  `Papers.«arxiv-2603.13018».LPFormula.atomsSet_finite`,
  `Papers.«arxiv-2603.13018».LPFormula.exists_fresh_atom`:
  concrete atoms occurring in a program and fresh-atom existence when `[Infinite At]`.
- `Papers.«arxiv-2603.13018».LPFormula.openBVar`,
  `Papers.«arxiv-2603.13018».LPFormula.openAtom`,
  `Papers.«arxiv-2603.13018».LPFormula.map`,
  `Papers.«arxiv-2603.13018».LPFormula.substAtom`:
  variable opening, functorial atom renaming, and closed-formula atom substitution.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2,
  "Rules as clauses" & "Schematic infinity and the atomic quantifier"):
  `LPFormula`, `LPFormula.openBVar`, `LPFormula.openAtom`, `LPFormula.map`,
  `LPFormula.substAtom`, `LPFormula.exists_fresh_atom`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2603_13018

/-- Second-order propositional hereditary Harrop formulae over concrete atoms `At : Type u`,
using locally nameless De Bruijn indices `bvar n` for second-order predicate variables bound by
`all`. -/
inductive LPFormula (At : Type u) : Type u where
  /-- A concrete atomic proposition `a : At`. -/
  | atom (a : At) : LPFormula At
  /-- A bound second-order atomic variable with De Bruijn index `n`. -/
  | bvar (n : ℕ) : LPFormula At
  /-- Intuitionistic implication `φ ⊃ ψ`. -/
  | imp (φ ψ : LPFormula At) : LPFormula At
  /-- Conjunction `φ ∩ ψ`. -/
  | and (φ ψ : LPFormula At) : LPFormula At
  /-- Disjunction `φ ∪ ψ`. -/
  | or (φ ψ : LPFormula At) : LPFormula At
  /-- Second-order atomic universal quantification `∀ X, body`. -/
  | all (body : LPFormula At) : LPFormula At
  deriving DecidableEq

namespace LPFormula

section SizeAndAtoms

variable {At : Type u}

/-- Structural AST size of an `LPFormula`, invariant under opening bound variables with atoms. -/
def size : LPFormula At → ℕ
  | atom _ => 1
  | bvar _ => 1
  | imp φ ψ => φ.size + ψ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1
  | all body => body.size + 1

@[simp, grind =] lemma size_atom (a : At) : (atom a).size = 1 := rfl
@[simp, grind =] lemma size_bvar (n : ℕ) : (bvar n : LPFormula At).size = 1 := rfl
@[simp, grind =] lemma size_imp (φ ψ : LPFormula At) :
    (imp φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_and (φ ψ : LPFormula At) :
    (and φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_or (φ ψ : LPFormula At) :
    (or φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_all (body : LPFormula At) :
    (all body).size = body.size + 1 := rfl

/-- Every `LPFormula` has positive structural size. -/
theorem size_pos (φ : LPFormula At) : 0 < φ.size := by
  induction φ <;> simp

/-- Set of concrete atoms occurring in `φ : LPFormula At`. -/
def atoms : LPFormula At → Set At
  | atom a => {a}
  | bvar _ => ∅
  | imp φ ψ | and φ ψ | or φ ψ => φ.atoms ∪ ψ.atoms
  | all body => body.atoms

@[simp, grind =] lemma atoms_atom (a : At) : (atom a).atoms = {a} := rfl
@[simp, grind =] lemma atoms_bvar (n : ℕ) : (bvar n : LPFormula At).atoms = ∅ := rfl
@[simp, grind =] lemma atoms_imp (φ ψ : LPFormula At) :
    (imp φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl
@[simp, grind =] lemma atoms_and (φ ψ : LPFormula At) :
    (and φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl
@[simp, grind =] lemma atoms_or (φ ψ : LPFormula At) :
    (or φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl
@[simp, grind =] lemma atoms_all (body : LPFormula At) :
    (all body).atoms = body.atoms := rfl

/-- Only finitely many atoms occur in any formula `φ : LPFormula At`. -/
theorem atoms_finite (φ : LPFormula At) : φ.atoms.Finite := by
  induction φ with
  | atom a => exact Set.finite_singleton a
  | bvar _ => exact Set.finite_empty
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | all _ ih => exact ih

end SizeAndAtoms

section AtomsSet

variable {At : Type u}

/-- Union of all concrete atoms occurring in a program `P : Set (LPFormula At)`. -/
def atomsSet (P : Set (LPFormula At)) : Set At :=
  { a | ∃ φ ∈ P, a ∈ φ.atoms }

theorem atomsSet_def (P : Set (LPFormula At)) :
    atomsSet P = { a | ∃ φ ∈ P, a ∈ φ.atoms } := rfl

@[simp, grind =]
theorem mem_atomsSet_iff {P : Set (LPFormula At)} {a : At} :
    a ∈ atomsSet P ↔ ∃ φ ∈ P, a ∈ φ.atoms := Iff.rfl

@[simp]
theorem atomsSet_empty : atomsSet (∅ : Set (LPFormula At)) = ∅ := by
  ext a
  simp

@[simp]
theorem atomsSet_insert (D : LPFormula At) (P : Set (LPFormula At)) :
    atomsSet (insert D P) = D.atoms ∪ atomsSet P := by
  ext a
  simp only [mem_atomsSet_iff, Set.mem_insert_iff, Set.mem_union]
  constructor
  · rintro ⟨φ, rfl | hφ, ha⟩
    · exact Or.inl ha
    · exact Or.inr ⟨φ, hφ, ha⟩
  · rintro (ha | ⟨φ, hφ, ha⟩)
    · exact ⟨D, Or.inl rfl, ha⟩
    · exact ⟨φ, Or.inr hφ, ha⟩

@[simp]
theorem atomsSet_union (P Q : Set (LPFormula At)) :
    atomsSet (P ∪ Q) = atomsSet P ∪ atomsSet Q := by
  ext a
  simp only [mem_atomsSet_iff, Set.mem_union]
  constructor
  · rintro ⟨φ, hφ | hφ, ha⟩
    · exact Or.inl ⟨φ, hφ, ha⟩
    · exact Or.inr ⟨φ, hφ, ha⟩
  · rintro (⟨φ, hφ, ha⟩ | ⟨φ, hφ, ha⟩)
    · exact ⟨φ, Or.inl hφ, ha⟩
    · exact ⟨φ, Or.inr hφ, ha⟩

theorem atomsSet_mono {P Q : Set (LPFormula At)} (h : P ⊆ Q) :
    atomsSet P ⊆ atomsSet Q := by
  rintro a ⟨φ, hφ, haφ⟩
  exact ⟨φ, h hφ, haφ⟩

/-- Any finite program `P` contains only finitely many concrete atoms. -/
theorem atomsSet_finite {P : Set (LPFormula At)} (hP : P.Finite) :
    (atomsSet P).Finite := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    rw [atomsSet_empty]
    exact Set.finite_empty
  | insert hnot _ ih =>
    rw [atomsSet_insert]
    exact (LPFormula.atoms_finite _).union ih

/-- Under `[Infinite At]`, for any finite program `P` and formula `G` there exists a concrete atom
fresh in both `P` and `G`. -/
theorem exists_fresh_atom [Infinite At] {P : Set (LPFormula At)} (hP : P.Finite)
    (G : LPFormula At) : ∃ a : At, a ∉ atomsSet P ∧ a ∉ G.atoms := by
  have hfin : (atomsSet P ∪ G.atoms).Finite := (atomsSet_finite hP).union G.atoms_finite
  obtain ⟨a, ha⟩ := hfin.infinite_compl.nonempty
  exact ⟨a, fun h ↦ ha (Or.inl h), fun h ↦ ha (Or.inr h)⟩

end AtomsSet

section OpenAndMap

variable {At : Type u} {At' : Type v} {At'' : Type w}

/-- Open De Bruijn index `k` in `φ` with a formula `u` (intended to be locally closed). -/
def openBVar : LPFormula At → ℕ → LPFormula At → LPFormula At
  | atom a, _, _ => atom a
  | bvar n, k, u => if n = k then u else bvar n
  | imp φ ψ, k, u => imp (φ.openBVar k u) (ψ.openBVar k u)
  | and φ ψ, k, u => and (φ.openBVar k u) (ψ.openBVar k u)
  | or φ ψ, k, u => or (φ.openBVar k u) (ψ.openBVar k u)
  | all body, k, u => all (body.openBVar (k + 1) u)

@[simp, grind =] lemma openBVar_atom (a : At) (k : ℕ) (u : LPFormula At) :
    (atom a).openBVar k u = atom a := rfl
@[simp, grind =] lemma openBVar_bvar (n k : ℕ) (u : LPFormula At) :
    (bvar n).openBVar k u = if n = k then u else bvar n := rfl
@[simp, grind =] lemma openBVar_imp (φ ψ : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (imp φ ψ).openBVar k u = imp (φ.openBVar k u) (ψ.openBVar k u) := rfl
@[simp, grind =] lemma openBVar_and (φ ψ : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (and φ ψ).openBVar k u = and (φ.openBVar k u) (ψ.openBVar k u) := rfl
@[simp, grind =] lemma openBVar_or (φ ψ : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (or φ ψ).openBVar k u = or (φ.openBVar k u) (ψ.openBVar k u) := rfl
@[simp, grind =] lemma openBVar_all (body : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (all body).openBVar k u = all (body.openBVar (k + 1) u) := rfl

/-- Instantiate the outermost bound variable `bvar 0` in `φ` with concrete atom `a : At`. -/
def openAtom (φ : LPFormula At) (a : At) : LPFormula At :=
  φ.openBVar 0 (atom a)

theorem openAtom_def (φ : LPFormula At) (a : At) :
    φ.openAtom a = φ.openBVar 0 (atom a) := rfl

@[simp, grind =] lemma openAtom_atom (b a : At) :
    (atom b).openAtom a = atom b := rfl
@[simp, grind =] lemma openAtom_bvar_zero (a : At) :
    (bvar 0 : LPFormula At).openAtom a = atom a := rfl
@[simp, grind =] lemma openAtom_imp (φ ψ : LPFormula At) (a : At) :
    (imp φ ψ).openAtom a = imp (φ.openAtom a) (ψ.openAtom a) := rfl
@[simp, grind =] lemma openAtom_and (φ ψ : LPFormula At) (a : At) :
    (and φ ψ).openAtom a = and (φ.openAtom a) (ψ.openAtom a) := rfl
@[simp, grind =] lemma openAtom_or (φ ψ : LPFormula At) (a : At) :
    (or φ ψ).openAtom a = or (φ.openAtom a) (ψ.openAtom a) := rfl
lemma openAtom_all (body : LPFormula At) (a : At) :
    (all body).openAtom a = all (body.openBVar 1 (atom a)) := rfl

@[simp]
theorem size_openBVar_atom (φ : LPFormula At) (k : ℕ) (a : At) :
    (φ.openBVar k (atom a)).size = φ.size := by
  induction φ generalizing k with
  | atom _ => rfl
  | bvar n => by_cases h : n = k <;> simp [h]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

@[simp]
theorem size_openAtom (φ : LPFormula At) (a : At) :
    (φ.openAtom a).size = φ.size :=
  size_openBVar_atom φ 0 a

theorem atoms_openBVar_subset (φ : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (φ.openBVar k u).atoms ⊆ φ.atoms ∪ u.atoms := by
  induction φ generalizing k with
  | atom _ => simp
  | bvar n =>
    by_cases h : n = k
    · simp [h]
    · simp [h]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro x hx
    simp only [openBVar_imp, openBVar_and, openBVar_or, atoms_imp, atoms_and, atoms_or,
      Set.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases ih₁ k hx with h₁ | h₁
      · exact Or.inl (Or.inl h₁)
      · exact Or.inr h₁
    · rcases ih₂ k hx with h₂ | h₂
      · exact Or.inl (Or.inr h₂)
      · exact Or.inr h₂
  | all _ ih =>
    intro x hx
    exact ih (k + 1) hx

theorem atoms_openAtom_subset (φ : LPFormula At) (a : At) :
    (φ.openAtom a).atoms ⊆ insert a φ.atoms := by
  intro x hx
  have h := atoms_openBVar_subset φ 0 (atom a) hx
  simpa [or_comm] using h

/-- Functorial atom renaming `LPFormula At → LPFormula At'` along `f : At → At'`. -/
def map (f : At → At') : LPFormula At → LPFormula At'
  | atom a => atom (f a)
  | bvar n => bvar n
  | imp φ ψ => imp (φ.map f) (ψ.map f)
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)
  | all body => all (body.map f)

@[simp, grind =] lemma map_atom (f : At → At') (a : At) :
    (atom a).map f = atom (f a) := rfl
@[simp, grind =] lemma map_bvar (f : At → At') (n : ℕ) :
    (bvar n : LPFormula At).map f = bvar n := rfl
@[simp, grind =] lemma map_imp (f : At → At') (φ ψ : LPFormula At) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := rfl
@[simp, grind =] lemma map_and (f : At → At') (φ ψ : LPFormula At) :
    (and φ ψ).map f = and (φ.map f) (ψ.map f) := rfl
@[simp, grind =] lemma map_or (f : At → At') (φ ψ : LPFormula At) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := rfl
@[simp, grind =] lemma map_all (f : At → At') (body : LPFormula At) :
    (all body).map f = all (body.map f) := rfl

@[simp]
theorem map_id (φ : LPFormula At) : φ.map id = φ := by
  induction φ <;> simp [*]

theorem map_comp (g : At' → At'') (f : At → At') (φ : LPFormula At) :
    φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ <;> simp [*]

theorem map_congr {f g : At → At'} {φ : LPFormula At}
    (h : ∀ a ∈ φ.atoms, f a = g a) : φ.map f = φ.map g := by
  induction φ with
  | atom a => simp [h a (Set.mem_singleton a)]
  | bvar _ => rfl
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ fun a ha ↦ h a (Set.mem_union_left _ ha),
      ih₂ fun a ha ↦ h a (Set.mem_union_right _ ha)]
  | all _ ih => simp [ih h]

theorem map_id_of_eq_on {f : At → At} {φ : LPFormula At}
    (h : ∀ a ∈ φ.atoms, f a = a) : φ.map f = φ := by
  simpa using map_congr (f := f) (g := id) h

@[simp]
theorem atoms_map (f : At → At') (φ : LPFormula At) :
    (φ.map f).atoms = f '' φ.atoms := by
  induction φ with
  | atom a => simp
  | bvar _ => simp
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, Set.image_union]
  | all _ ih => simp [ih]

theorem map_openBVar (f : At → At') (φ : LPFormula At) (k : ℕ) (u : LPFormula At) :
    (φ.openBVar k u).map f = (φ.map f).openBVar k (u.map f) := by
  induction φ generalizing k with
  | atom _ => rfl
  | bvar n => by_cases h : n = k <;> simp [h]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

@[simp]
theorem map_openAtom (f : At → At') (φ : LPFormula At) (a : At) :
    (φ.openAtom a).map f = (φ.map f).openAtom (f a) :=
  map_openBVar f φ 0 (atom a)

/-- Replace every occurrence of concrete atom `x : At` in `φ` by a locally closed formula `F`. -/
noncomputable def substAtom : LPFormula At → At → LPFormula At → LPFormula At
  | atom a, x, F => by classical exact if a = x then F else atom a
  | bvar n, _, _ => bvar n
  | imp φ ψ, x, F => imp (φ.substAtom x F) (ψ.substAtom x F)
  | and φ ψ, x, F => and (φ.substAtom x F) (ψ.substAtom x F)
  | or φ ψ, x, F => or (φ.substAtom x F) (ψ.substAtom x F)
  | all body, x, F => all (body.substAtom x F)

@[simp, grind =] lemma substAtom_atom_self (x : At) (F : LPFormula At) :
    (atom x).substAtom x F = F := by
  classical
  simp [substAtom]

@[simp, grind =] lemma substAtom_atom_of_ne {x a : At} (hne : a ≠ x) (F : LPFormula At) :
    (atom a).substAtom x F = atom a := by
  classical
  simp [substAtom, hne]

@[simp, grind =] lemma substAtom_bvar (x : At) (F : LPFormula At) (n : ℕ) :
    (bvar n : LPFormula At).substAtom x F = bvar n := rfl
@[simp, grind =] lemma substAtom_imp (x : At) (F φ ψ : LPFormula At) :
    (imp φ ψ).substAtom x F = imp (φ.substAtom x F) (ψ.substAtom x F) := rfl
@[simp, grind =] lemma substAtom_and (x : At) (F φ ψ : LPFormula At) :
    (and φ ψ).substAtom x F = and (φ.substAtom x F) (ψ.substAtom x F) := rfl
@[simp, grind =] lemma substAtom_or (x : At) (F φ ψ : LPFormula At) :
    (or φ ψ).substAtom x F = or (φ.substAtom x F) (ψ.substAtom x F) := rfl
@[simp, grind =] lemma substAtom_all (x : At) (F body : LPFormula At) :
    (all body).substAtom x F = all (body.substAtom x F) := rfl

theorem substAtom_of_not_mem {x : At} {F φ : LPFormula At} (hx : x ∉ φ.atoms) :
    φ.substAtom x F = φ := by
  induction φ with
  | atom a =>
    have hne : a ≠ x := fun h ↦ hx (by simp [h])
    simp [hne]
  | bvar _ => rfl
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ fun h ↦ hx (Or.inl h), ih₂ fun h ↦ hx (Or.inr h)]
  | all _ ih => simp [ih hx]

theorem map_substAtom {At' : Type v} {f : At → At'} (hf : Function.Injective f)
    (x : At) (F φ : LPFormula At) :
    (φ.substAtom x F).map f = (φ.map f).substAtom (f x) (F.map f) := by
  induction φ with
  | atom a =>
    by_cases hax : a = x
    · subst hax
      simp
    · have hne : f a ≠ f x := fun h ↦ hax (hf h)
      simp [hax, hne]
  | bvar _ => rfl
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

theorem atoms_substAtom_subset (x : At) (F φ : LPFormula At) :
    (φ.substAtom x F).atoms ⊆ (φ.atoms \ {x}) ∪ F.atoms := by
  induction φ with
  | atom a =>
    by_cases hax : a = x
    · subst hax
      intro y hy
      simp only [substAtom_atom_self] at hy
      exact Or.inr hy
    · intro y hy
      simp only [substAtom_atom_of_ne hax, atoms_atom, Set.mem_singleton_iff] at hy
      rw [hy]
      exact Or.inl ⟨Set.mem_singleton a, hax⟩
  | bvar _ => simp
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro y hy
    simp only [substAtom_imp, substAtom_and, substAtom_or, atoms_imp, atoms_and, atoms_or,
      Set.mem_union] at hy
    rcases hy with hy | hy
    · rcases ih₁ hy with ⟨h₁, hx₁⟩ | h₁
      · exact Or.inl ⟨Or.inl h₁, hx₁⟩
      · exact Or.inr h₁
    · rcases ih₂ hy with ⟨h₂, hx₂⟩ | h₂
      · exact Or.inl ⟨Or.inr h₂, hx₂⟩
      · exact Or.inr h₂
  | all _ ih => exact ih

end OpenAndMap

end LPFormula

end Papers.arxiv_2603_13018

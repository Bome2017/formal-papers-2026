module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Ding, "Preservation and definability
   for the fluted fragment", arXiv:2607.12970, https://arxiv.org/abs/2607.12970. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank

/-!
# Fluted Fragment Syntax, Semantics, Disjoint Unions, and Rank-Bounded Bisimulations

This module formalizes the syntax and semantics of the equality-free fluted fragment
over relational first-order signatures, together with its existential-positive,
primitive-positive, and existential subfragments, disjoint unions of structures,
homomorphism preservation for existential-positive fluted formulas, and rank-bounded
fluted bisimulations and simulations.

## Main declarations

- `FlutedFormula`, `FlutedSentence`: level-indexed equality-free fluted formulas and sentences.
- `FlutedFormula.Realize`, `FlutedFormula.RealizeStruct`: fluted satisfaction on canonical
  `FirstOrder.Language.Structure` carriers.
- `FlutedFormula.toBoundedFormula`: canonical embedding into Mathlib's
  `FirstOrder.Language.BoundedFormula` preserving satisfaction and quantifier rank.
- `FlutedFormula.quantifierRank`, `FlutedFormula.maxVar`: quantifier rank and maximum variable.
- `FlutedFormula.IsPrimitivePositive`, `FlutedFormula.IsExistentialPositive`,
  `FlutedFormula.IsExistential`: subfragments of the fluted fragment.
- `DisjointUnion`, `CopyUnion`, `SumStruct`: disjoint unions of relational structures.
- `FlutedFormula.IsExistentialPositive.realize_hom`: homomorphism preservation of
  existential-positive formulas.
- `RankBisimulation`, `FlutedBisimilar`, `FlutedRankEquiv`, `bisimulation_invariance`:
  rank-bounded fluted bisimulations and invariance.
- `RankSimulation`, `FlutedSimulates`, `existential_transfer`:
  rank-bounded fluted simulations and existential transfer.

## Source correspondence

- `main.tex` (`arXiv:2607.12970`):
  - Section 2.1 (`sec:fluted-fragment`): syntax, semantics, homomorphisms, disjoint unions.
  - Definition `def:fluted-bisimulation`, Proposition `prop:bisimulation-invariance`.
  - Definition `def:fluted-simulation`, Proposition `prop:existential-transfer`.
  - Lemma `lem:ep-hom`: homomorphism preservation of existential-positive fluted formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12970

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Suffix Tuples -/

/-- The suffix of length `r` of a tuple `a : Fin m → A`, corresponding to
`(a_{m-r+1}, ..., a_m)` in 1-based indexing. -/
def suffixTuple {A : Type w} {m r : ℕ} (hr : r ≤ m) (a : Fin m → A) : Fin r → A :=
  fun i ↦ a ⟨m - r + i.1, by omega⟩

theorem suffixTuple_def {A : Type w} {m r : ℕ} (hr : r ≤ m) (a : Fin m → A) :
    suffixTuple hr a = fun i ↦ a ⟨m - r + i.1, by omega⟩ := by rfl

@[simp]
theorem suffixTuple_apply {A : Type w} {m r : ℕ} (hr : r ≤ m) (a : Fin m → A) (i : Fin r) :
    suffixTuple hr a i = a ⟨m - r + i.1, by omega⟩ := by rfl

theorem suffixTuple_comp {A : Type w} {B : Type w'} {m r : ℕ} (hr : r ≤ m)
    (f : A → B) (a : Fin m → A) :
    suffixTuple hr (f ∘ a) = f ∘ suffixTuple hr a := by
  ext i
  rfl

theorem suffixTuple_self {A : Type w} {m : ℕ} (a : Fin m → A) :
    suffixTuple (le_refl m) a = a := by
  ext ⟨i, hi⟩
  simp [suffixTuple]

theorem suffixTuple_suffixTuple {A : Type w} {m ℓ r : ℕ} (hℓ : ℓ ≤ m) (hr : r ≤ ℓ)
    (a : Fin m → A) :
    suffixTuple hr (suffixTuple hℓ a) = suffixTuple (le_trans hr hℓ) a := by
  ext ⟨i, hi⟩
  simp only [suffixTuple_apply]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem suffixTuple_snoc_one {A : Type w} {m : ℕ} (a : Fin m → A) (x : A) :
    suffixTuple (by omega : 1 ≤ m + 1) (Fin.snoc a x) = ![x] := by
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by omega
  subst hi0
  simp [suffixTuple, Fin.snoc]

theorem suffixTuple_snoc_of_pos {A : Type w} {m r : ℕ} (hr : r ≤ m)
    (a : Fin m → A) (x : A) :
    suffixTuple (Nat.succ_le_succ hr) (Fin.snoc a x) =
      Fin.snoc (suffixTuple hr a) x := by
  ext ⟨i, hi⟩
  simp only [suffixTuple_apply]
  by_cases hlt : i < r
  · have hlt' : m + 1 - (r + 1) + i < m := by omega
    have hidx : (⟨m + 1 - (r + 1) + i, by omega⟩ : Fin (m + 1)) =
        (⟨m - r + i, by omega⟩ : Fin m).castSucc := by
      apply Fin.ext; dsimp; omega
    have hidx2 : (⟨i, hi⟩ : Fin (r + 1)) = (⟨i, hlt⟩ : Fin r).castSucc := by
      apply Fin.ext; rfl
    rw [hidx, hidx2, Fin.snoc_castSucc, Fin.snoc_castSucc, suffixTuple_apply]
  · have heq : i = r := by omega
    have hidx : (⟨m + 1 - (r + 1) + i, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      apply Fin.ext; dsimp; omega
    have hidx2 : (⟨i, hi⟩ : Fin (r + 1)) = Fin.last r := by
      apply Fin.ext; dsimp; omega
    rw [hidx, hidx2, Fin.snoc_last, Fin.snoc_last]

/-! ### Fluted Fragment Syntax and Semantics -/

/-- Level-`m` equality-free fluted formulas over a first-order language `L`.
An `r`-ary relation symbol `R : L.Relations r` with `r ≤ m` represents the suffix atom
`R(x_{m-r+1}, ..., x_m)`. -/
inductive FlutedFormula (L : Language.{u, v}) : ℕ → Type v
  | top {m : ℕ} : FlutedFormula L m
  | bot {m : ℕ} : FlutedFormula L m
  | rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) : FlutedFormula L m
  | not {m : ℕ} (φ : FlutedFormula L m) : FlutedFormula L m
  | and {m : ℕ} (φ ψ : FlutedFormula L m) : FlutedFormula L m
  | or {m : ℕ} (φ ψ : FlutedFormula L m) : FlutedFormula L m
  | ex {m : ℕ} (φ : FlutedFormula L (m + 1)) : FlutedFormula L m
  | all {m : ℕ} (φ : FlutedFormula L (m + 1)) : FlutedFormula L m

/-- Level-`0` fluted formulas (fluted sentences). -/
abbrev FlutedSentence (L : Language.{u, v}) : Type v := FlutedFormula L 0

namespace FlutedFormula

variable {L : Language.{u, v}}

/-- Material implication in the fluted fragment. -/
def imp {m : ℕ} (φ ψ : FlutedFormula L m) : FlutedFormula L m :=
  .or (.not φ) ψ

/-- Material biconditional in the fluted fragment. -/
def iff {m : ℕ} (φ ψ : FlutedFormula L m) : FlutedFormula L m :=
  .and (imp φ ψ) (imp ψ φ)

/-- Finite conjunction of a list of level-`m` fluted formulas (empty conjunction is `⊤`). -/
def bigAnd {m : ℕ} : List (FlutedFormula L m) → FlutedFormula L m
  | [] => .top
  | φ :: fs => .and φ (bigAnd fs)

/-- Finite disjunction of a list of level-`m` fluted formulas (empty disjunction is `⊥`). -/
def bigOr {m : ℕ} : List (FlutedFormula L m) → FlutedFormula L m
  | [] => .bot
  | φ :: fs => .or φ (bigOr fs)

/-- Quantifier rank of a fluted formula. -/
def quantifierRank : ∀ {m : ℕ}, FlutedFormula L m → ℕ
  | _, .top => 0
  | _, .bot => 0
  | _, .rel _ _ => 0
  | _, .not φ => φ.quantifierRank
  | _, .and φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .or φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .ex φ => φ.quantifierRank + 1
  | _, .all φ => φ.quantifierRank + 1

/-- Maximum 1-based variable index occurring in any atom or quantifier of a fluted formula. -/
def maxVar : ∀ {m : ℕ}, FlutedFormula L m → ℕ
  | _, .top => 0
  | _, .bot => 0
  | m, .rel (r := r) _ _ => if r = 0 then 0 else m
  | _, .not φ => φ.maxVar
  | _, .and φ ψ => max φ.maxVar ψ.maxVar
  | _, .or φ ψ => max φ.maxVar ψ.maxVar
  | m, .ex φ => max (m + 1) φ.maxVar
  | m, .all φ => max (m + 1) φ.maxVar

@[simp] theorem quantifierRank_top {m : ℕ} :
    (FlutedFormula.top (L := L) (m := m)).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_bot {m : ℕ} :
    (FlutedFormula.bot (L := L) (m := m)).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) :
    (FlutedFormula.rel hr R).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_not {m : ℕ} (φ : FlutedFormula L m) :
    φ.not.quantifierRank = φ.quantifierRank := by rfl
@[simp] theorem quantifierRank_and {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.and ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by rfl
@[simp] theorem quantifierRank_or {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.or ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by rfl
@[simp] theorem quantifierRank_ex {m : ℕ} (φ : FlutedFormula L (m + 1)) :
    φ.ex.quantifierRank = φ.quantifierRank + 1 := by rfl
@[simp] theorem quantifierRank_all {m : ℕ} (φ : FlutedFormula L (m + 1)) :
    φ.all.quantifierRank = φ.quantifierRank + 1 := by rfl
@[simp] theorem quantifierRank_imp {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.imp ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by rfl
@[simp] theorem quantifierRank_iff {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.iff ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  simp [iff, max_comm]

@[simp] theorem maxVar_top {m : ℕ} :
    (FlutedFormula.top (L := L) (m := m)).maxVar = 0 := by rfl
@[simp] theorem maxVar_bot {m : ℕ} :
    (FlutedFormula.bot (L := L) (m := m)).maxVar = 0 := by rfl
@[simp] theorem maxVar_rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) :
    (FlutedFormula.rel hr R).maxVar = if r = 0 then 0 else m := by rfl
@[simp] theorem maxVar_not {m : ℕ} (φ : FlutedFormula L m) :
    φ.not.maxVar = φ.maxVar := by rfl
@[simp] theorem maxVar_and {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.and ψ).maxVar = max φ.maxVar ψ.maxVar := by rfl
@[simp] theorem maxVar_or {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.or ψ).maxVar = max φ.maxVar ψ.maxVar := by rfl
@[simp] theorem maxVar_ex {m : ℕ} (φ : FlutedFormula L (m + 1)) :
    φ.ex.maxVar = max (m + 1) φ.maxVar := by rfl
@[simp] theorem maxVar_all {m : ℕ} (φ : FlutedFormula L (m + 1)) :
    φ.all.maxVar = max (m + 1) φ.maxVar := by rfl
@[simp] theorem maxVar_imp {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.imp ψ).maxVar = max φ.maxVar ψ.maxVar := by rfl
@[simp] theorem maxVar_iff {m : ℕ} (φ ψ : FlutedFormula L m) :
    (φ.iff ψ).maxVar = max φ.maxVar ψ.maxVar := by
  simp [iff, max_comm]

theorem quantifierRank_bigAnd_le {m k : ℕ} {fs : List (FlutedFormula L m)}
    (h : ∀ φ ∈ fs, φ.quantifierRank ≤ k) :
    (bigAnd fs).quantifierRank ≤ k := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih =>
    simp only [bigAnd, quantifierRank_and, max_le_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ ↦ h ψ (by simp [hψ]))⟩

theorem quantifierRank_bigOr_le {m k : ℕ} {fs : List (FlutedFormula L m)}
    (h : ∀ φ ∈ fs, φ.quantifierRank ≤ k) :
    (bigOr fs).quantifierRank ≤ k := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ fs ih =>
    simp only [bigOr, quantifierRank_or, max_le_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ ↦ h ψ (by simp [hψ]))⟩

/-- Satisfaction of a level-`m` fluted formula in an `L`-structure `A` at `a : Fin m → A`. -/
def Realize {A : Type w} [L.Structure A] : ∀ {m : ℕ}, FlutedFormula L m → (Fin m → A) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .rel hr R, a => Structure.RelMap R (suffixTuple hr a)
  | _, .not φ, a => ¬ φ.Realize a
  | _, .and φ ψ, a => φ.Realize a ∧ ψ.Realize a
  | _, .or φ ψ, a => φ.Realize a ∨ ψ.Realize a
  | _, .ex φ, a => ∃ x : A, φ.Realize (Fin.snoc a x)
  | _, .all φ, a => ∀ x : A, φ.Realize (Fin.snoc a x)

section RealizeSimp

variable {A : Type w} [L.Structure A]

@[simp] theorem realize_top {m : ℕ} (a : Fin m → A) :
    (FlutedFormula.top (L := L) (m := m)).Realize a ↔ True := by rfl
@[simp] theorem realize_bot {m : ℕ} (a : Fin m → A) :
    (FlutedFormula.bot (L := L) (m := m)).Realize a ↔ False := by rfl
@[simp] theorem realize_rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) (a : Fin m → A) :
    (FlutedFormula.rel hr R).Realize a ↔ Structure.RelMap R (suffixTuple hr a) := by rfl
@[simp] theorem realize_not {m : ℕ} (φ : FlutedFormula L m) (a : Fin m → A) :
    φ.not.Realize a ↔ ¬ φ.Realize a := by rfl
@[simp] theorem realize_and {m : ℕ} (φ ψ : FlutedFormula L m) (a : Fin m → A) :
    (φ.and ψ).Realize a ↔ φ.Realize a ∧ ψ.Realize a := by rfl
@[simp] theorem realize_or {m : ℕ} (φ ψ : FlutedFormula L m) (a : Fin m → A) :
    (φ.or ψ).Realize a ↔ φ.Realize a ∨ ψ.Realize a := by rfl
@[simp] theorem realize_ex {m : ℕ} (φ : FlutedFormula L (m + 1)) (a : Fin m → A) :
    φ.ex.Realize a ↔ ∃ x : A, φ.Realize (Fin.snoc a x) := by rfl
@[simp] theorem realize_all {m : ℕ} (φ : FlutedFormula L (m + 1)) (a : Fin m → A) :
    φ.all.Realize a ↔ ∀ x : A, φ.Realize (Fin.snoc a x) := by rfl
@[simp] theorem realize_imp {m : ℕ} (φ ψ : FlutedFormula L m) (a : Fin m → A) :
    (φ.imp ψ).Realize a ↔ (φ.Realize a → ψ.Realize a) := by
  simp [imp, imp_iff_not_or]
@[simp] theorem realize_iff {m : ℕ} (φ ψ : FlutedFormula L m) (a : Fin m → A) :
    (φ.iff ψ).Realize a ↔ (φ.Realize a ↔ ψ.Realize a) := by
  simp [iff, iff_iff_implies_and_implies]

@[simp] theorem realize_bigAnd {m : ℕ} (fs : List (FlutedFormula L m)) (a : Fin m → A) :
    (bigAnd fs).Realize a ↔ ∀ φ ∈ fs, φ.Realize a := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih => simp [bigAnd, ih]

@[simp] theorem realize_bigOr {m : ℕ} (fs : List (FlutedFormula L m)) (a : Fin m → A) :
    (bigOr fs).Realize a ↔ ∃ φ ∈ fs, φ.Realize a := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ fs ih => simp [bigOr, ih]

end RealizeSimp

/-- Canonical embedding of level-`m` fluted formulas into Mathlib's
`FirstOrder.Language.BoundedFormula Empty m`. -/
def toBoundedFormula : ∀ {m : ℕ}, FlutedFormula L m → L.BoundedFormula Empty m
  | _, .top => ⊤
  | _, .bot => ⊥
  | m, .rel (r := r) hr R =>
      BoundedFormula.rel R (fun i ↦ Term.var (Sum.inr ⟨m - r + i.1, by omega⟩))
  | _, .not φ => φ.toBoundedFormula.not
  | _, .and φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .or φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .ex φ => φ.toBoundedFormula.ex
  | _, .all φ => φ.toBoundedFormula.all

/-- Satisfaction of a fluted formula agrees with Mathlib's `BoundedFormula.Realize` under the
canonical embedding `toBoundedFormula`. -/
theorem realize_toBoundedFormula {A : Type w} [L.Structure A] :
    ∀ {m : ℕ} (φ : FlutedFormula L m) (a : Fin m → A),
      φ.toBoundedFormula.Realize Empty.elim a ↔ φ.Realize a
  | _, .top, _ => by simp [toBoundedFormula]
  | _, .bot, _ => by simp [toBoundedFormula]
  | _, .rel hr R, a => by
      simp [toBoundedFormula, BoundedFormula.Realize, Term.realize, suffixTuple_def]
  | _, .not φ, a => by
      simp [toBoundedFormula, realize_toBoundedFormula φ a]
  | _, .and φ ψ, a => by
      simp [toBoundedFormula, realize_toBoundedFormula φ a, realize_toBoundedFormula ψ a]
  | _, .or φ ψ, a => by
      simp [toBoundedFormula, realize_toBoundedFormula φ a, realize_toBoundedFormula ψ a]
  | _, .ex φ, a => by
      simp [toBoundedFormula, BoundedFormula.realize_ex, realize_toBoundedFormula φ]
  | _, .all φ, a => by
      simp [toBoundedFormula, BoundedFormula.realize_all, realize_toBoundedFormula φ]

/-- The canonical embedding `toBoundedFormula` preserves quantifier rank. -/
theorem quantifierRank_toBoundedFormula :
    ∀ {m : ℕ} (φ : FlutedFormula L m),
      φ.toBoundedFormula.quantifierRank = φ.quantifierRank
  | _, .top => by simp [toBoundedFormula]
  | _, .bot => by simp [toBoundedFormula]
  | _, .rel _ _ => by simp [toBoundedFormula]
  | _, .not φ => by simp [toBoundedFormula, quantifierRank_toBoundedFormula φ]
  | _, .and φ ψ => by
      simp [toBoundedFormula, quantifierRank_toBoundedFormula φ, quantifierRank_toBoundedFormula ψ]
  | _, .or φ ψ => by
      simp [toBoundedFormula, quantifierRank_toBoundedFormula φ, quantifierRank_toBoundedFormula ψ]
  | _, .ex φ => by simp [toBoundedFormula, quantifierRank_toBoundedFormula φ]
  | _, .all φ => by simp [toBoundedFormula, quantifierRank_toBoundedFormula φ]

/-! ### Subfragments: Primitive-Positive, Existential-Positive, and Existential Fluted Formulas -/

/-- Primitive-positive fluted formulas: built from atoms and truth constants using conjunction
and existential quantification. -/
inductive IsPrimitivePositive : ∀ {m : ℕ}, FlutedFormula L m → Prop
  | top {m : ℕ} : IsPrimitivePositive (.top (m := m))
  | bot {m : ℕ} : IsPrimitivePositive (.bot (m := m))
  | rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) : IsPrimitivePositive (.rel hr R)
  | and {m : ℕ} {φ ψ : FlutedFormula L m} :
      IsPrimitivePositive φ → IsPrimitivePositive ψ → IsPrimitivePositive (.and φ ψ)
  | ex {m : ℕ} {φ : FlutedFormula L (m + 1)} :
      IsPrimitivePositive φ → IsPrimitivePositive (.ex φ)

/-- Existential-positive fluted formulas (`∃⁺FL[m](σ)`): built from atoms and truth constants
using conjunction, disjunction, and existential quantification. -/
inductive IsExistentialPositive : ∀ {m : ℕ}, FlutedFormula L m → Prop
  | top {m : ℕ} : IsExistentialPositive (.top (m := m))
  | bot {m : ℕ} : IsExistentialPositive (.bot (m := m))
  | rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) : IsExistentialPositive (.rel hr R)
  | and {m : ℕ} {φ ψ : FlutedFormula L m} :
      IsExistentialPositive φ → IsExistentialPositive ψ → IsExistentialPositive (.and φ ψ)
  | or {m : ℕ} {φ ψ : FlutedFormula L m} :
      IsExistentialPositive φ → IsExistentialPositive ψ → IsExistentialPositive (.or φ ψ)
  | ex {m : ℕ} {φ : FlutedFormula L (m + 1)} :
      IsExistentialPositive φ → IsExistentialPositive (.ex φ)

/-- Existential fluted formulas (`∃FL[m](σ)`): built in negation normal form from atoms,
negated atoms, truth constants, conjunction, disjunction, and existential quantification. -/
inductive IsExistential : ∀ {m : ℕ}, FlutedFormula L m → Prop
  | top {m : ℕ} : IsExistential (.top (m := m))
  | bot {m : ℕ} : IsExistential (.bot (m := m))
  | rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) : IsExistential (.rel hr R)
  | not_rel {m r : ℕ} (hr : r ≤ m) (R : L.Relations r) : IsExistential (.not (.rel hr R))
  | and {m : ℕ} {φ ψ : FlutedFormula L m} :
      IsExistential φ → IsExistential ψ → IsExistential (.and φ ψ)
  | or {m : ℕ} {φ ψ : FlutedFormula L m} :
      IsExistential φ → IsExistential ψ → IsExistential (.or φ ψ)
  | ex {m : ℕ} {φ : FlutedFormula L (m + 1)} :
      IsExistential φ → IsExistential (.ex φ)

theorem IsPrimitivePositive.isExistentialPositive {m : ℕ} {φ : FlutedFormula L m}
    (h : φ.IsPrimitivePositive) : φ.IsExistentialPositive := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | rel hr R => exact .rel hr R
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ex _ ih => exact .ex ih

theorem IsExistentialPositive.isExistential {m : ℕ} {φ : FlutedFormula L m}
    (h : φ.IsExistentialPositive) : φ.IsExistential := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | rel hr R => exact .rel hr R
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ex _ ih => exact .ex ih

theorem isPrimitivePositive_bigAnd {m : ℕ} {fs : List (FlutedFormula L m)}
    (h : ∀ φ ∈ fs, φ.IsPrimitivePositive) : (bigAnd fs).IsPrimitivePositive := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact .and (h φ (by simp)) (ih (fun ψ hψ ↦ h ψ (by simp [hψ])))

theorem isExistentialPositive_bigAnd {m : ℕ} {fs : List (FlutedFormula L m)}
    (h : ∀ φ ∈ fs, φ.IsExistentialPositive) : (bigAnd fs).IsExistentialPositive := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact .and (h φ (by simp)) (ih (fun ψ hψ ↦ h ψ (by simp [hψ])))

theorem isExistentialPositive_bigOr {m : ℕ} {fs : List (FlutedFormula L m)}
    (h : ∀ φ ∈ fs, φ.IsExistentialPositive) : (bigOr fs).IsExistentialPositive := by
  induction fs with
  | nil => exact .bot
  | cons φ fs ih =>
    exact .or (h φ (by simp)) (ih (fun ψ hψ ↦ h ψ (by simp [hψ])))

/-- Isomorphism invariance of fluted formulas. -/
theorem realize_equiv {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) :
    ∀ {m : ℕ} (φ : FlutedFormula L m) (a : Fin m → A),
      φ.Realize (e ∘ a) ↔ φ.Realize a
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .rel hr R, a => by
      simp only [realize_rel, suffixTuple_comp]
      exact e.map_rel R (suffixTuple hr a)
  | _, .not φ, a => not_congr (realize_equiv e φ a)
  | _, .and φ ψ, a => and_congr (realize_equiv e φ a) (realize_equiv e ψ a)
  | _, .or φ ψ, a => or_congr (realize_equiv e φ a) (realize_equiv e ψ a)
  | _, .ex φ, a => by
      simp only [realize_ex]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨e.symm y, ?_⟩
        have hcomp : e ∘ Fin.snoc a (e.symm y) = Fin.snoc (e ∘ a) y := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [← realize_equiv e φ, hcomp]
        exact hy
      · rintro ⟨x, hx⟩
        refine ⟨e x, ?_⟩
        have hcomp : e ∘ Fin.snoc a x = Fin.snoc (e ∘ a) (e x) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [← hcomp]
        exact (realize_equiv e φ _).2 hx
  | _, .all φ, a => by
      simp only [realize_all]
      constructor
      · intro h x
        have hcomp : e ∘ Fin.snoc a x = Fin.snoc (e ∘ a) (e x) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j
            simp
        exact (realize_equiv e φ _).1 (hcomp ▸ h (e x))
      · intro h y
        have hcomp : e ∘ Fin.snoc a (e.symm y) = Fin.snoc (e ∘ a) y := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [← hcomp]
        exact (realize_equiv e φ _).2 (h (e.symm y))

/-- Homomorphism preservation for existential-positive fluted formulas (`lem:ep-hom`). -/
theorem IsExistentialPositive.realize_hom {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (h : A →[L] B) :
    ∀ {m : ℕ} {η : FlutedFormula L m}, η.IsExistentialPositive →
      ∀ (a : Fin m → A), η.Realize a → η.Realize (h ∘ a)
  | _, _, .top, _, _ => trivial
  | _, _, .bot, _, hbot => hbot
  | _, _, .rel hr R, a, ha => by
      simp only [realize_rel, suffixTuple_comp]
      exact h.map_rel R (suffixTuple hr a) ha
  | _, _, .and h₁ h₂, a, ha => by
      rw [realize_and] at ha ⊢
      exact ⟨h₁.realize_hom h a ha.1, h₂.realize_hom h a ha.2⟩
  | _, _, .or h₁ h₂, a, ha => by
      rw [realize_or] at ha ⊢
      exact ha.elim (fun h' ↦ Or.inl (h₁.realize_hom h a h'))
        (fun h' ↦ Or.inr (h₂.realize_hom h a h'))
  | _, _, .ex hθ, a, ha => by
      rw [realize_ex] at ha ⊢
      obtain ⟨b, hb⟩ := ha
      refine ⟨h b, ?_⟩
      have hcomp : h ∘ Fin.snoc a b = Fin.snoc (h ∘ a) (h b) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [← hcomp]
      exact hθ.realize_hom h (Fin.snoc a b) hb

/-! ### Fluted Sentences, Equivalence, and Preservation Predicates -/

/-- Satisfaction of a fluted sentence `φ` in a structure `A`. -/
def RealizeStruct (φ : FlutedSentence L) (A : Type w) [L.Structure A] : Prop :=
  φ.Realize (A := A) Fin.elim0

theorem realizeStruct_def (φ : FlutedSentence L) (A : Type w) [L.Structure A] :
    φ.RealizeStruct A = φ.Realize (A := A) Fin.elim0 := by rfl

theorem realizeStruct_iff_toBoundedFormula (φ : FlutedSentence L) (A : Type w) [L.Structure A] :
    φ.RealizeStruct A ↔ A ⊨ (φ.toBoundedFormula : L.Sentence) := by
  have h0 : (default : Fin 0 → A) = Fin.elim0 := Subsingleton.elim _ _
  have h1 : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
  simpa [RealizeStruct, Sentence.Realize, Formula.Realize, h0, h1] using
    (FlutedFormula.realize_toBoundedFormula (A := A) φ Fin.elim0).symm

@[simp] theorem realizeStruct_top (A : Type w) [L.Structure A] :
    (FlutedFormula.top (L := L) (m := 0)).RealizeStruct A ↔ True := by rfl
@[simp] theorem realizeStruct_bot (A : Type w) [L.Structure A] :
    (FlutedFormula.bot (L := L) (m := 0)).RealizeStruct A ↔ False := by rfl
@[simp] theorem realizeStruct_not (φ : FlutedSentence L) (A : Type w) [L.Structure A] :
    φ.not.RealizeStruct A ↔ ¬ φ.RealizeStruct A := by rfl
@[simp] theorem realizeStruct_and (φ ψ : FlutedSentence L) (A : Type w) [L.Structure A] :
    (φ.and ψ).RealizeStruct A ↔ φ.RealizeStruct A ∧ ψ.RealizeStruct A := by rfl
@[simp] theorem realizeStruct_or (φ ψ : FlutedSentence L) (A : Type w) [L.Structure A] :
    (φ.or ψ).RealizeStruct A ↔ φ.RealizeStruct A ∨ ψ.RealizeStruct A := by rfl
@[simp] theorem realizeStruct_bigOr (fs : List (FlutedSentence L)) (A : Type w) [L.Structure A] :
    (FlutedFormula.bigOr fs).RealizeStruct A ↔ ∃ φ ∈ fs, φ.RealizeStruct A := by
  exact FlutedFormula.realize_bigOr fs Fin.elim0

@[simp] theorem realizeStruct_ex (φ : FlutedFormula L 1) (A : Type w) [L.Structure A] :
    φ.ex.RealizeStruct A ↔ ∃ x : A, φ.Realize ![x] := by
  have h : ∀ x : A, Fin.snoc (Fin.elim0 : Fin 0 → A) x = ![x] := by
    intro x; ext ⟨i, hi⟩; have hi0 : i = 0 := by omega
    subst hi0; simp [Fin.snoc]
  simp [RealizeStruct, h]

@[simp] theorem realizeStruct_all (φ : FlutedFormula L 1) (A : Type w) [L.Structure A] :
    φ.all.RealizeStruct A ↔ ∀ x : A, φ.Realize ![x] := by
  have h : ∀ x : A, Fin.snoc (Fin.elim0 : Fin 0 → A) x = ![x] := by
    intro x; ext ⟨i, hi⟩; have hi0 : i = 0 := by omega
    subst hi0; simp [Fin.snoc]
  simp [RealizeStruct, h]

theorem realizeStruct_equiv {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (φ : FlutedSentence L) :
    φ.RealizeStruct B ↔ φ.RealizeStruct A := by
  have h0 : e ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 := Subsingleton.elim _ _
  simpa [RealizeStruct, h0] using FlutedFormula.realize_equiv e φ Fin.elim0

/-- Semantic equivalence of fluted sentences over all non-empty `L`-structures in `Type w`. -/
def Equiv (φ ψ : FlutedSentence L) : Prop :=
  ∀ (A : Type w) [L.Structure A] [Nonempty A], φ.RealizeStruct A ↔ ψ.RealizeStruct A

theorem equiv_iff {φ ψ : FlutedSentence L} :
    Equiv.{u, v, w} φ ψ ↔
      ∀ (A : Type w) [L.Structure A] [Nonempty A], φ.RealizeStruct A ↔ ψ.RealizeStruct A := by rfl

/-- Semantic equivalence of fluted sentences over finite non-empty `L`-structures in `Type w`. -/
def FinEquiv (φ ψ : FlutedSentence L) : Prop :=
  ∀ (A : Type w) [L.Structure A] [Nonempty A] [Finite A], φ.RealizeStruct A ↔ ψ.RealizeStruct A

theorem finEquiv_iff {φ ψ : FlutedSentence L} :
    FinEquiv.{u, v, w} φ ψ ↔
      ∀ (A : Type w) [L.Structure A] [Nonempty A] [Finite A],
        φ.RealizeStruct A ↔ ψ.RealizeStruct A := by rfl

/-- Preservation of a fluted sentence under homomorphisms between all non-empty structures. -/
def PreservedUnderHom (φ : FlutedSentence L) : Prop :=
  ∀ {A B : Type w} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
    (A →[L] B) → φ.RealizeStruct A → φ.RealizeStruct B

theorem preservedUnderHom_iff {φ : FlutedSentence L} :
    PreservedUnderHom.{u, v, w} φ ↔
      ∀ {A B : Type w} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
        (A →[L] B) → φ.RealizeStruct A → φ.RealizeStruct B := by rfl

/-- Preservation of a fluted sentence under homomorphisms between finite non-empty structures. -/
def FinPreservedUnderHom (φ : FlutedSentence L) : Prop :=
  ∀ {A B : Type w} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B]
    [Finite A] [Finite B],
    (A →[L] B) → φ.RealizeStruct A → φ.RealizeStruct B

theorem finPreservedUnderHom_iff {φ : FlutedSentence L} :
    FinPreservedUnderHom.{u, v, w} φ ↔
      ∀ {A B : Type w} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B]
        [Finite A] [Finite B],
        (A →[L] B) → φ.RealizeStruct A → φ.RealizeStruct B := by rfl

/-- Preservation of a fluted sentence under extensions (induced substructures `S ⊆ B`) over
all non-empty structures. -/
def PreservedUnderExt (φ : FlutedSentence L) : Prop :=
  ∀ {B : Type w} [L.Structure B] [Nonempty B] (S : L.Substructure B) [Nonempty S],
    φ.RealizeStruct S → φ.RealizeStruct B

theorem preservedUnderExt_iff {φ : FlutedSentence L} :
    PreservedUnderExt.{u, v, w} φ ↔
      ∀ {B : Type w} [L.Structure B] [Nonempty B] (S : L.Substructure B) [Nonempty S],
        φ.RealizeStruct S → φ.RealizeStruct B := by rfl

/-- Preservation of a fluted sentence under extensions over finite non-empty structures. -/
def FinPreservedUnderExt (φ : FlutedSentence L) : Prop :=
  ∀ {B : Type w} [L.Structure B] [Nonempty B] [Finite B] (S : L.Substructure B) [Nonempty S],
    φ.RealizeStruct S → φ.RealizeStruct B

theorem finPreservedUnderExt_iff {φ : FlutedSentence L} :
    FinPreservedUnderExt.{u, v, w} φ ↔
      ∀ {B : Type w} [L.Structure B] [Nonempty B] [Finite B] (S : L.Substructure B) [Nonempty S],
        φ.RealizeStruct S → φ.RealizeStruct B := by rfl

/-- Preservation under induced substructures is equivalent to preservation under embeddings. -/
theorem preservedUnderExt_iff_embedding (φ : FlutedSentence L) :
    PreservedUnderExt.{u, v, w} φ ↔
      ∀ {A B : Type w} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
        (A ↪[L] B) → φ.RealizeStruct A → φ.RealizeStruct B := by
  constructor
  · intro hExt A B _ _ _ _ f hA
    have : Nonempty f.toHom.range := ⟨⟨f (Classical.arbitrary A), ⟨Classical.arbitrary A, rfl⟩⟩⟩
    have hRange : φ.RealizeStruct f.toHom.range :=
      (realizeStruct_equiv f.equivRange φ).2 hA
    exact hExt f.toHom.range hRange
  · intro hEmb B _ _ S _ hS
    exact hEmb S.subtype hS

/-- Every existential-positive fluted sentence is preserved under homomorphisms (`lem:ep-hom`). -/
theorem preservedUnderHom_of_isExistentialPositive {φ : FlutedSentence L}
    (hφ : φ.IsExistentialPositive) : PreservedUnderHom.{u, v, w} φ := by
  intro A B _ _ _ _ h hA
  have h0 : h ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 := Subsingleton.elim _ _
  simpa [RealizeStruct, h0] using hφ.realize_hom h Fin.elim0 hA

private lemma exists_bool_of_qr_zero_aux [IsEmpty (L.Relations 0)] :
    ∀ {m : ℕ} (φ : FlutedFormula L m), m = 0 → φ.quantifierRank = 0 →
      ∃ b : Bool, ∀ (A : Type w) [L.Structure A] (a : Fin m → A), φ.Realize a ↔ b = true
  | _, .top, _, _ => ⟨true, fun _ _ _ ↦ by simp⟩
  | _, .bot, _, _ => ⟨false, fun _ _ _ ↦ by simp⟩
  | m, .rel (r := r) hr R, hm, _ => by
      have hr0 : r = 0 := by omega
      subst hr0
      exact isEmptyElim R
  | _, .not φ, hm, hqr => by
      obtain ⟨b, hb⟩ := exists_bool_of_qr_zero_aux φ hm hqr
      exact ⟨!b, fun A _ a ↦ by simpa using not_congr (hb A a)⟩
  | _, .and φ ψ, hm, hqr => by
      simp only [quantifierRank_and, Nat.max_eq_zero_iff] at hqr
      obtain ⟨b₁, hb₁⟩ := exists_bool_of_qr_zero_aux φ hm hqr.1
      obtain ⟨b₂, hb₂⟩ := exists_bool_of_qr_zero_aux ψ hm hqr.2
      exact ⟨b₁ && b₂, fun A _ a ↦ by
        simpa [Bool.and_eq_true] using and_congr (hb₁ A a) (hb₂ A a)⟩
  | _, .or φ ψ, hm, hqr => by
      simp only [quantifierRank_or, Nat.max_eq_zero_iff] at hqr
      obtain ⟨b₁, hb₁⟩ := exists_bool_of_qr_zero_aux φ hm hqr.1
      obtain ⟨b₂, hb₂⟩ := exists_bool_of_qr_zero_aux ψ hm hqr.2
      exact ⟨b₁ || b₂, fun A _ a ↦ by
        simpa [Bool.or_eq_true] using or_congr (hb₁ A a) (hb₂ A a)⟩
  | _, .ex _, _, hqr => by simp at hqr
  | _, .all _, _, hqr => by simp at hqr

/-- Over a signature with no nullary relation symbols, every fluted sentence of quantifier rank 0
is semantically equivalent to `⊤` or `⊥`. -/
theorem exists_equiv_top_or_bot_of_qr_zero [IsEmpty (L.Relations 0)] (φ : FlutedSentence L)
    (hqr : φ.quantifierRank = 0) :
    ∃ b : Bool, ∀ (A : Type w) [L.Structure A], φ.RealizeStruct A ↔ b = true := by
  obtain ⟨b, hb⟩ := exists_bool_of_qr_zero_aux.{u, v, w} φ rfl hqr
  exact ⟨b, fun A _ ↦ hb A Fin.elim0⟩

end FlutedFormula

/-! ### Disjoint Unions of Relational Structures -/

section DisjointUnions

variable {L : Language.{u, v}} [L.IsRelational]

/-- Disjoint union `⨄_{i ∈ I} A_i` of a family of relational `L`-structures. -/
@[ext]
structure DisjointUnion {I : Type w'} (F : I → Type w) where
  /-- Component index. -/
  idx : I
  /-- Element inside component `idx`. -/
  val : F idx

instance instStructureDisjointUnion {I : Type w'} (F : I → Type w) [∀ i, L.Structure (F i)] :
    L.Structure (DisjointUnion F) where
  funMap f := isEmptyElim f
  RelMap R x :=
    ∃ (i : I) (y : Fin _ → F i), (∀ j, x j = ⟨i, y j⟩) ∧ Structure.RelMap R y

theorem disjointUnion_relMap_iff {I : Type w'} {F : I → Type w} [∀ i, L.Structure (F i)]
    {r : ℕ} (R : L.Relations r) (x : Fin r → DisjointUnion F) :
    Structure.RelMap R x ↔
      ∃ (i : I) (y : Fin r → F i), (∀ j, x j = ⟨i, y j⟩) ∧ Structure.RelMap R y := by rfl

/-- Disjoint union of `k` isomorphic copies of a relational structure `C`. -/
@[ext]
structure CopyUnion (k : ℕ) (C : Type w) where
  /-- Copy index in `Fin k`. -/
  idx : Fin k
  /-- Element of the copy. -/
  val : C

instance instFiniteCopyUnion (k : ℕ) (C : Type w) [Finite C] : Finite (CopyUnion k C) :=
  Finite.of_equiv (Fin k × C)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instNonemptyCopyUnion (k : ℕ) (C : Type w) [NeZero k] [Nonempty C] :
    Nonempty (CopyUnion k C) :=
  ⟨⟨0, Classical.arbitrary C⟩⟩

instance instStructureCopyUnion {k : ℕ} {C : Type w} [L.Structure C] :
    L.Structure (CopyUnion k C) where
  funMap f := isEmptyElim f
  RelMap R x :=
    ∃ i : Fin k, (∀ j, (x j).idx = i) ∧ Structure.RelMap R (fun j ↦ (x j).val)

@[simp]
theorem copyUnion_relMap_iff {k : ℕ} {C : Type w} [L.Structure C]
    {r : ℕ} (R : L.Relations r) (x : Fin r → CopyUnion k C) :
    Structure.RelMap R x ↔
      ∃ i : Fin k, (∀ j, (x j).idx = i) ∧ Structure.RelMap R (fun j ↦ (x j).val) := by rfl

/-- The fold homomorphism from `CopyUnion k C` to `C` projecting each copy onto `C`. -/
def CopyUnion.foldHom (k : ℕ) (C : Type w) [L.Structure C] : CopyUnion k C →[L] C where
  toFun p := p.val
  map_fun' f := isEmptyElim f
  map_rel' _R _x hx := by
    obtain ⟨_, _, hR⟩ := hx
    exact hR

@[simp]
theorem CopyUnion.foldHom_apply (k : ℕ) (C : Type w) [L.Structure C] (p : CopyUnion k C) :
    CopyUnion.foldHom (L := L) k C p = p.val := by rfl

/-- Disjoint union `A ⊎ D` of two relational structures `A` and `D`. -/
@[ext]
structure SumStruct (A : Type w) (D : Type w') where
  /-- Underlying element in `A ⊕ D`. -/
  val : A ⊕ D

/-- Left injection into `SumStruct A D`. -/
def SumStruct.inl {A : Type w} {D : Type w'} (a : A) : SumStruct A D := ⟨Sum.inl a⟩

/-- Right injection into `SumStruct A D`. -/
def SumStruct.inr {A : Type w} {D : Type w'} (d : D) : SumStruct A D := ⟨Sum.inr d⟩

@[simp] theorem SumStruct.inl_val {A : Type w} {D : Type w'} (a : A) :
    (SumStruct.inl a : SumStruct A D).val = Sum.inl a := by rfl
@[simp] theorem SumStruct.inr_val {A : Type w} {D : Type w'} (d : D) :
    (SumStruct.inr d : SumStruct A D).val = Sum.inr d := by rfl

instance instFiniteSumStruct (A : Type w) (D : Type w') [Finite A] [Finite D] :
    Finite (SumStruct A D) :=
  Finite.of_equiv (A ⊕ D)
    { toFun := fun x ↦ ⟨x⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instNonemptySumStruct (A : Type w) (D : Type w') [Nonempty A] :
    Nonempty (SumStruct A D) :=
  ⟨SumStruct.inl (Classical.arbitrary A)⟩

instance instStructureSumStruct {A : Type w} {D : Type w'} [L.Structure A] [L.Structure D] :
    L.Structure (SumStruct A D) where
  funMap f := isEmptyElim f
  RelMap R x :=
    (∃ y : Fin _ → A, (∀ j, x j = SumStruct.inl (y j)) ∧ Structure.RelMap R y) ∨
    (∃ z : Fin _ → D, (∀ j, x j = SumStruct.inr (z j)) ∧ Structure.RelMap R z)

@[simp]
theorem sumStruct_relMap_iff {A : Type w} {D : Type w'} [L.Structure A] [L.Structure D]
    {r : ℕ} (R : L.Relations r) (x : Fin r → SumStruct A D) :
    Structure.RelMap R x ↔
      (∃ y : Fin r → A, (∀ j, x j = SumStruct.inl (y j)) ∧ Structure.RelMap R y) ∨
      (∃ z : Fin r → D, (∀ j, x j = SumStruct.inr (z j)) ∧ Structure.RelMap R z) := by rfl

theorem sumStruct_relMap_inl_iff {A : Type w} {D : Type w'} [L.Structure A] [L.Structure D]
    [IsEmpty (L.Relations 0)] {r : ℕ} (R : L.Relations r) (y : Fin r → A) :
    Structure.RelMap R (fun j ↦ (SumStruct.inl (y j) : SumStruct A D)) ↔
      Structure.RelMap R y := by
  constructor
  · rintro (⟨y', hy', hR⟩ | ⟨z, hz, _⟩)
    · have hy : y' = y := by
        ext j
        have h := hy' j
        exact Sum.inl.inj (congrArg SumStruct.val h).symm
      exact hy ▸ hR
    · cases r with
      | zero => exact isEmptyElim R
      | succ r' =>
          have h := hz 0
          exact nomatch congrArg SumStruct.val h
  · intro hR
    exact Or.inl ⟨y, fun _ ↦ rfl, hR⟩

theorem sumStruct_relMap_inr_iff {A : Type w} {D : Type w'} [L.Structure A] [L.Structure D]
    [IsEmpty (L.Relations 0)] {r : ℕ} (R : L.Relations r) (z : Fin r → D) :
    Structure.RelMap R (fun j ↦ (SumStruct.inr (z j) : SumStruct A D)) ↔
      Structure.RelMap R z := by
  constructor
  · rintro (⟨y, hy, _⟩ | ⟨z', hz', hR⟩)
    · cases r with
      | zero => exact isEmptyElim R
      | succ r' =>
          have h := hy 0
          exact nomatch congrArg SumStruct.val h
    · have hz : z' = z := by
        ext j
        have h := hz' j
        exact Sum.inr.inj (congrArg SumStruct.val h).symm
      exact hz ▸ hR
  · intro hR
    exact Or.inr ⟨z, fun _ ↦ rfl, hR⟩

/-- Canonical injection homomorphism `A →[L] SumStruct A D`. -/
def SumStruct.inlHom (A : Type w) (D : Type w') [L.Structure A] [L.Structure D] :
    A →[L] SumStruct A D where
  toFun := SumStruct.inl
  map_fun' f := isEmptyElim f
  map_rel' _R y hy := Or.inl ⟨y, fun _ ↦ rfl, hy⟩

@[simp]
theorem SumStruct.inlHom_apply (A : Type w) (D : Type w') [L.Structure A] [L.Structure D]
    (a : A) : SumStruct.inlHom (L := L) A D a = SumStruct.inl a := by rfl

end DisjointUnions

/-! ### Rank-Bounded Fluted Bisimulation and Simulation -/

section ModelComparison

variable {L : Language.{u, v}}

/-- A rank-`k` fluted bisimulation between `L`-structures `A` and `B`
(`def:fluted-bisimulation`). -/
structure RankBisimulation (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) where
  /-- Sequence of relations `Z_0, ..., Z_k` on equal-length tuples. -/
  rel : Fin (k + 1) → ∀ m : ℕ, (Fin m → A) → (Fin m → B) → Prop
  /-- Top relation `Z_k` is non-empty. -/
  nonempty_top :
    ∃ (m : ℕ) (a : Fin m → A) (b : Fin m → B), rel ⟨k, Nat.lt_succ_self k⟩ m a b
  /-- Atomic harmony on suffix atoms for every related tuple pair. -/
  atomic_harmony : ∀ (j : Fin (k + 1)) (m : ℕ) (a : Fin m → A) (b : Fin m → B),
    rel j m a b → ∀ {r : ℕ} (hr : r ≤ m) (R : L.Relations r),
      Structure.RelMap R (suffixTuple hr a) ↔ Structure.RelMap R (suffixTuple hr b)
  /-- Forth condition: appending any element in `A` can be matched in `B`. -/
  forth : ∀ (j : ℕ) (hj : j < k) (m : ℕ) (a : Fin m → A) (b : Fin m → B),
    rel ⟨j + 1, Nat.succ_lt_succ hj⟩ m a b → ∀ a' : A,
      ∃ b' : B, rel ⟨j, Nat.lt_succ_of_lt hj⟩ (m + 1) (Fin.snoc a a') (Fin.snoc b b')
  /-- Back condition: appending any element in `B` can be matched in `A`. -/
  back : ∀ (j : ℕ) (hj : j < k) (m : ℕ) (a : Fin m → A) (b : Fin m → B),
    rel ⟨j + 1, Nat.succ_lt_succ hj⟩ m a b → ∀ b' : B,
      ∃ a' : A, rel ⟨j, Nat.lt_succ_of_lt hj⟩ (m + 1) (Fin.snoc a a') (Fin.snoc b b')

/-- `(A, a) ~_k^FL (B, b)`: witnessed by a rank-`k` fluted bisimulation with `(a, b) ∈ Z_k`. -/
def FlutedBisimilar {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (k : ℕ) {m : ℕ} (a : Fin m → A) (b : Fin m → B) : Prop :=
  ∃ Z : RankBisimulation L A B k, Z.rel ⟨k, Nat.lt_succ_self k⟩ m a b

theorem flutedBisimilar_iff {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    {k m : ℕ} {a : Fin m → A} {b : Fin m → B} :
    FlutedBisimilar (L := L) k a b ↔
      ∃ Z : RankBisimulation L A B k, Z.rel ⟨k, Nat.lt_succ_self k⟩ m a b := by rfl

/-- `A ≡_k^FL B`: `A` and `B` satisfy the same fluted sentences of quantifier rank at most `k`. -/
def FlutedRankEquiv (L : Language.{u, v}) (k : ℕ) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  ∀ φ : FlutedSentence L, φ.quantifierRank ≤ k → (φ.RealizeStruct A ↔ φ.RealizeStruct B)

theorem flutedRankEquiv_iff {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ} :
    FlutedRankEquiv L k A B ↔
      ∀ φ : FlutedSentence L, φ.quantifierRank ≤ k →
        (φ.RealizeStruct A ↔ φ.RealizeStruct B) := by rfl

private lemma rankBisimulation_agree {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k : ℕ} (Z : RankBisimulation L A B k) :
    ∀ (j : ℕ) (hj : j ≤ k) {m : ℕ} (θ : FlutedFormula L m),
      θ.quantifierRank ≤ j →
      ∀ (a : Fin m → A) (b : Fin m → B),
        Z.rel ⟨j, Nat.lt_succ_of_le hj⟩ m a b → (θ.Realize a ↔ θ.Realize b) := by
  intro j
  induction j with
  | zero =>
      intro hj m θ hθ a b hab
      induction θ with
      | top => exact Iff.rfl
      | bot => exact Iff.rfl
      | rel hr R => exact Z.atomic_harmony ⟨0, Nat.lt_succ_of_le hj⟩ _ a b hab hr R
      | not φ ih => exact not_congr (ih hθ a b hab)
      | and φ ψ ih₁ ih₂ =>
          exact and_congr (ih₁ (le_trans (le_max_left _ _) hθ) a b hab)
            (ih₂ (le_trans (le_max_right _ _) hθ) a b hab)
      | or φ ψ ih₁ ih₂ =>
          exact or_congr (ih₁ (le_trans (le_max_left _ _) hθ) a b hab)
            (ih₂ (le_trans (le_max_right _ _) hθ) a b hab)
      | ex φ => simp at hθ
      | all φ => simp at hθ
  | succ j ihj =>
      intro hj m θ hθ a b hab
      induction θ with
      | top => exact Iff.rfl
      | bot => exact Iff.rfl
      | rel hr R => exact Z.atomic_harmony ⟨j + 1, Nat.lt_succ_of_le hj⟩ _ a b hab hr R
      | not φ ih => exact not_congr (ih hθ a b hab)
      | and φ ψ ih₁ ih₂ =>
          exact and_congr (ih₁ (le_trans (le_max_left _ _) hθ) a b hab)
            (ih₂ (le_trans (le_max_right _ _) hθ) a b hab)
      | or φ ψ ih₁ ih₂ =>
          exact or_congr (ih₁ (le_trans (le_max_left _ _) hθ) a b hab)
            (ih₂ (le_trans (le_max_right _ _) hθ) a b hab)
      | ex φ =>
          have hqr : φ.quantifierRank ≤ j := Nat.succ_le_succ_iff.mp hθ
          have hjlt : j < k := hj
          simp only [FlutedFormula.realize_ex]
          constructor
          · rintro ⟨a', ha'⟩
            obtain ⟨b', hb'⟩ := Z.forth j hjlt _ a b hab a'
            exact ⟨b', (ihj (Nat.le_of_lt hjlt) φ hqr (Fin.snoc a a') (Fin.snoc b b') hb').1 ha'⟩
          · rintro ⟨b', hb'⟩
            obtain ⟨a', ha'⟩ := Z.back j hjlt _ a b hab b'
            exact ⟨a', (ihj (Nat.le_of_lt hjlt) φ hqr (Fin.snoc a a') (Fin.snoc b b') ha').2 hb'⟩
      | all φ =>
          have hqr : φ.quantifierRank ≤ j := Nat.succ_le_succ_iff.mp hθ
          have hjlt : j < k := hj
          simp only [FlutedFormula.realize_all]
          constructor
          · intro ha b'
            obtain ⟨a', ha'⟩ := Z.back j hjlt _ a b hab b'
            exact (ihj (Nat.le_of_lt hjlt) φ hqr (Fin.snoc a a') (Fin.snoc b b') ha').1 (ha a')
          · intro hb a'
            obtain ⟨b', hb'⟩ := Z.forth j hjlt _ a b hab a'
            exact (ihj (Nat.le_of_lt hjlt) φ hqr (Fin.snoc a a') (Fin.snoc b b') hb').2 (hb b')

/-- Bisimulation invariance (`prop:bisimulation-invariance`): rank-`k` fluted bisimilar tuples
agree on all level-`m` fluted formulas of quantifier rank at most `k`. -/
theorem bisimulation_invariance {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k m : ℕ} {a : Fin m → A} {b : Fin m → B}
    (h : FlutedBisimilar (L := L) k a b) (θ : FlutedFormula L m) (hθ : θ.quantifierRank ≤ k) :
    θ.Realize a ↔ θ.Realize b := by
  obtain ⟨Z, hZ⟩ := h
  exact rankBisimulation_agree Z k (le_refl k) θ hθ a b hZ

/-- Sentence-level consequence of `prop:bisimulation-invariance`. -/
theorem flutedRankEquiv_of_bisimilar {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k : ℕ}
    (h : FlutedBisimilar (L := L) k (A := A) (B := B) Fin.elim0 Fin.elim0) :
    FlutedRankEquiv L k A B :=
  fun φ hφ ↦ bisimulation_invariance h φ hφ

/-- A rank-`k` fluted simulation from `A` to `B` (`def:fluted-simulation`):
identical to a rank-`k` fluted bisimulation except without the back condition. -/
structure RankSimulation (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) where
  /-- Sequence of relations `Z_0, ..., Z_k` on equal-length tuples. -/
  rel : Fin (k + 1) → ∀ m : ℕ, (Fin m → A) → (Fin m → B) → Prop
  /-- Top relation `Z_k` is non-empty. -/
  nonempty_top : ∃ (m : ℕ) (a : Fin m → A) (b : Fin m → B), rel ⟨k, Nat.lt_succ_self k⟩ m a b
  /-- Atomic harmony on suffix atoms for every related tuple pair. -/
  atomic_harmony : ∀ (j : Fin (k + 1)) (m : ℕ) (a : Fin m → A) (b : Fin m → B),
    rel j m a b → ∀ {r : ℕ} (hr : r ≤ m) (R : L.Relations r),
      Structure.RelMap R (suffixTuple hr a) ↔ Structure.RelMap R (suffixTuple hr b)
  /-- Forth condition: appending any element in `A` can be matched in `B`. -/
  forth : ∀ (j : ℕ) (hj : j < k) (m : ℕ) (a : Fin m → A) (b : Fin m → B),
    rel ⟨j + 1, Nat.succ_lt_succ hj⟩ m a b → ∀ a' : A,
      ∃ b' : B, rel ⟨j, Nat.lt_succ_of_lt hj⟩ (m + 1) (Fin.snoc a a') (Fin.snoc b b')

/-- `(A, a) ≼_k^FL (B, b)`: witnessed by a rank-`k` fluted simulation with `(a, b) ∈ Z_k`. -/
def FlutedSimulates {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (k : ℕ) {m : ℕ} (a : Fin m → A) (b : Fin m → B) : Prop :=
  ∃ Z : RankSimulation L A B k, Z.rel ⟨k, Nat.lt_succ_self k⟩ m a b

theorem flutedSimulates_iff {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    {k m : ℕ} {a : Fin m → A} {b : Fin m → B} :
    FlutedSimulates (L := L) k a b ↔
      ∃ Z : RankSimulation L A B k, Z.rel ⟨k, Nat.lt_succ_self k⟩ m a b := by rfl

private lemma rankSimulation_transfer {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k : ℕ} (Z : RankSimulation L A B k) :
    ∀ (j : ℕ) (hj : j ≤ k) {m : ℕ} {ψ : FlutedFormula L m},
      ψ.IsExistential → ψ.quantifierRank ≤ j →
      ∀ (a : Fin m → A) (b : Fin m → B),
        Z.rel ⟨j, Nat.lt_succ_of_le hj⟩ m a b → ψ.Realize a → ψ.Realize b := by
  intro j
  induction j with
  | zero =>
      intro hj m ψ hEx hqr a b hab ha
      induction hEx with
      | top => exact trivial
      | bot => exact ha
      | rel hr R =>
          exact (Z.atomic_harmony ⟨0, Nat.lt_succ_of_le hj⟩ _ a b hab hr R).1 ha
      | not_rel hr R =>
          exact mt (Z.atomic_harmony ⟨0, Nat.lt_succ_of_le hj⟩ _ a b hab hr R).2 ha
      | and _ _ ih₁ ih₂ =>
          exact ⟨ih₁ (le_trans (le_max_left _ _) hqr) a b hab ha.1,
            ih₂ (le_trans (le_max_right _ _) hqr) a b hab ha.2⟩
      | or _ _ ih₁ ih₂ =>
          exact ha.elim (fun h1 ↦ Or.inl (ih₁ (le_trans (le_max_left _ _) hqr) a b hab h1))
            (fun h2 ↦ Or.inr (ih₂ (le_trans (le_max_right _ _) hqr) a b hab h2))
      | ex _ => simp at hqr
  | succ j ihj =>
      intro hj m ψ hEx hqr a b hab ha
      induction hEx with
      | top => exact trivial
      | bot => exact ha
      | rel hr R =>
          exact (Z.atomic_harmony ⟨j + 1, Nat.lt_succ_of_le hj⟩ _ a b hab hr R).1 ha
      | not_rel hr R =>
          exact mt (Z.atomic_harmony ⟨j + 1, Nat.lt_succ_of_le hj⟩ _ a b hab hr R).2 ha
      | and _ _ ih₁ ih₂ =>
          exact ⟨ih₁ (le_trans (le_max_left _ _) hqr) a b hab ha.1,
            ih₂ (le_trans (le_max_right _ _) hqr) a b hab ha.2⟩
      | or _ _ ih₁ ih₂ =>
          exact ha.elim (fun h1 ↦ Or.inl (ih₁ (le_trans (le_max_left _ _) hqr) a b hab h1))
            (fun h2 ↦ Or.inr (ih₂ (le_trans (le_max_right _ _) hqr) a b hab h2))
      | ex hη =>
          have hqr' : _ ≤ j := Nat.succ_le_succ_iff.mp hqr
          have hjlt : j < k := hj
          obtain ⟨a', ha'⟩ := ha
          obtain ⟨b', hb'⟩ := Z.forth j hjlt _ a b hab a'
          exact ⟨b', ihj (Nat.le_of_lt hjlt) hη hqr' (Fin.snoc a a') (Fin.snoc b b') hb' ha'⟩

/-- Existential transfer (`prop:existential-transfer`): rank-`k` fluted simulation preserves
all existential fluted formulas of quantifier rank at most `k`. -/
theorem existential_transfer {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k m : ℕ} {a : Fin m → A} {b : Fin m → B}
    (h : FlutedSimulates (L := L) k a b) {ψ : FlutedFormula L m}
    (hEx : ψ.IsExistential) (hqr : ψ.quantifierRank ≤ k) (ha : ψ.Realize a) :
    ψ.Realize b := by
  obtain ⟨Z, hZ⟩ := h
  exact rankSimulation_transfer Z k (le_refl k) hEx hqr a b hZ ha

/-- Sentence-level consequence of `prop:existential-transfer`. -/
theorem existential_sentence_transfer {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B]
    (h : ∀ k : ℕ, FlutedSimulates (L := L) k (A := A) (B := B) Fin.elim0 Fin.elim0)
    {ψ : FlutedSentence L} (hEx : ψ.IsExistential) (ha : ψ.RealizeStruct A) :
    ψ.RealizeStruct B :=
  existential_transfer (h ψ.quantifierRank) hEx (le_refl _) ha

end ModelComparison

end Papers.arxiv_2607_12970

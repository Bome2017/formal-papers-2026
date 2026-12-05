module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Countable

/-!
# Synchronized Regular Expressions: Syntax and Denotational Semantics

This module formalizes Sections 2, 3, and 4 (definitions) of Lukas Grätz,
*A Denotational Semantics for Synchronized Regular Expressions (extended version)*
(`arXiv:2608.18007`):

* Syntax of pure synchronized regular expressions (`PureSRegex`, Definition `def:symindex`) and
  full synchronized regular expressions (`FullSRegex`, Definition `def:itergroups`).
* Concretizations (`Concretization`, Definition `def:concdef`), their transition graphs and
  acyclicity / injectivity / fullness predicates (Definition `def:inj`).
* Denotational evaluation `Concretization.evalPure` (Definition `def:conc`) and
  `Concretization.evalFull` (Definition `def:concgroup`), including well-definedness of parent
  lookup for full injective concretizations (Section 4 Proposition), and the generated languages
  `PureSRegex.lang` and `FullSRegex.lang`.
* Universe-independence of `PureSRegex.lang`, relabeling invariance, and semantic API lemmas.
-/

public section

namespace Papers.arxiv_2608_18007

universe u v w

/-! ### Alternation Choices -/

/-- The binary choice made by a synchronized alternation operator (`\alternleft` or
`\alternright` in Definition `def:concdef`). -/
inductive Choice : Type where
  /-- Select the left branch (`\alternleft`). -/
  | left : Choice
  /-- Select the right branch (`\alternright`). -/
  | right : Choice
deriving DecidableEq, Repr, Inhabited

/-- Apply a binary choice to two values (Definition `def:concdef`). -/
@[expose] def Choice.apply {α : Type*} : Choice → α → α → α
  | .left, x, _ => x
  | .right, _, y => y

@[simp] theorem Choice.apply_left {α : Type*} (x y : α) : Choice.left.apply x y = x := rfl
@[simp] theorem Choice.apply_right {α : Type*} (x y : α) : Choice.right.apply x y = y := rfl

/-! ### Syntax of Pure Synchronized Regular Expressions (Definition `def:symindex`) -/

/-- A *pure synchronized regular expression (pure sregex)* over alphabet `Σ` and label set `L`
(Definition `def:symindex`, `main.tex:312-320`). -/
inductive PureSRegex (α : Type u) (L : Type v) : Type (max u v) where
  /-- Empty language `∅`. -/
  | empty : PureSRegex α L
  /-- Empty word `ε`. -/
  | epsilon : PureSRegex α L
  /-- Single character `a ∈ Σ`. -/
  | char (a : α) : PureSRegex α L
  /-- Concatenation `r s`. -/
  | concat (r s : PureSRegex α L) : PureSRegex α L
  /-- Labeled alternation `r ∨_l s`. -/
  | alt (l : L) (r s : PureSRegex α L) : PureSRegex α L
  /-- Labeled Kleene star `r^{*_l}`. -/
  | star (l : L) (r : PureSRegex α L) : PureSRegex α L
deriving DecidableEq, Repr

namespace PureSRegex

variable {α : Type u} {L : Type v} {L' : Type w}

/-- Syntactic AST size `|s|` (number of nodes / subexpression occurrences) of a pure sregex. -/
@[expose] def size : PureSRegex α L → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .concat r s => r.size + s.size + 1
  | .alt _ r s => r.size + s.size + 1
  | .star _ r => r.size + 1

@[simp] theorem size_empty : (.empty : PureSRegex α L).size = 1 := rfl
@[simp] theorem size_epsilon : (.epsilon : PureSRegex α L).size = 1 := rfl
@[simp] theorem size_char (a : α) : (.char a : PureSRegex α L).size = 1 := rfl
@[simp] theorem size_concat (r s : PureSRegex α L) :
    (r.concat s).size = r.size + s.size + 1 := rfl
@[simp] theorem size_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).size = r.size + s.size + 1 := rfl
@[simp] theorem size_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).size = r.size + 1 := rfl

/-- Every pure sregex has positive AST size. -/
theorem size_pos (s : PureSRegex α L) : 0 < s.size := by
  cases s <;> simp [size]

/-- Number of character leaves in a pure sregex. -/
@[expose] def charCount : PureSRegex α L → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 1
  | .concat r s => r.charCount + s.charCount
  | .alt _ r s => r.charCount + s.charCount
  | .star _ r => r.charCount

@[simp] theorem charCount_empty : (.empty : PureSRegex α L).charCount = 0 := rfl
@[simp] theorem charCount_epsilon : (.epsilon : PureSRegex α L).charCount = 0 := rfl
@[simp] theorem charCount_char (a : α) : (.char a : PureSRegex α L).charCount = 1 := rfl
@[simp] theorem charCount_concat (r s : PureSRegex α L) :
    (r.concat s).charCount = r.charCount + s.charCount := rfl
@[simp] theorem charCount_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).charCount = r.charCount + s.charCount := rfl
@[simp] theorem charCount_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).charCount = r.charCount := rfl

/-- The number of character leaves is at most the AST size. -/
theorem charCount_le_size (s : PureSRegex α L) : s.charCount ≤ s.size := by
  induction s <;> simp [charCount, size] <;> omega

/-- Number of Kleene star nodes in a pure sregex. -/
@[expose] def starCount : PureSRegex α L → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 0
  | .concat r s => r.starCount + s.starCount
  | .alt _ r s => r.starCount + s.starCount
  | .star _ r => r.starCount + 1

@[simp] theorem starCount_empty : (.empty : PureSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_epsilon : (.epsilon : PureSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_char (a : α) : (.char a : PureSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_concat (r s : PureSRegex α L) :
    (r.concat s).starCount = r.starCount + s.starCount := rfl
@[simp] theorem starCount_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).starCount = r.starCount + s.starCount := rfl
@[simp] theorem starCount_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).starCount = r.starCount + 1 := rfl

/-- The number of star nodes is strictly less than the AST size. -/
theorem starCount_le_size (s : PureSRegex α L) : s.starCount ≤ s.size := by
  induction s <;> simp [starCount, size] <;> omega

/-- List of all operator labels (with multiplicity, in pre-order) occurring in a pure sregex. -/
@[expose] def labelsList : PureSRegex α L → List L
  | .empty => []
  | .epsilon => []
  | .char _ => []
  | .concat r s => r.labelsList ++ s.labelsList
  | .alt l r s => l :: (r.labelsList ++ s.labelsList)
  | .star l r => l :: r.labelsList

@[simp] theorem labelsList_empty : (.empty : PureSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_epsilon : (.epsilon : PureSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_char (a : α) : (.char a : PureSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_concat (r s : PureSRegex α L) :
    (r.concat s).labelsList = r.labelsList ++ s.labelsList := rfl
@[simp] theorem labelsList_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).labelsList = l :: (r.labelsList ++ s.labelsList) := rfl
@[simp] theorem labelsList_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).labelsList = l :: r.labelsList := rfl

/-- List of all Kleene star labels (with multiplicity, in pre-order) occurring in a pure sregex. -/
@[expose] def starLabelsList : PureSRegex α L → List L
  | .empty => []
  | .epsilon => []
  | .char _ => []
  | .concat r s => r.starLabelsList ++ s.starLabelsList
  | .alt _ r s => r.starLabelsList ++ s.starLabelsList
  | .star l r => l :: r.starLabelsList

@[simp] theorem starLabelsList_empty : (.empty : PureSRegex α L).starLabelsList = [] := rfl
@[simp] theorem starLabelsList_epsilon : (.epsilon : PureSRegex α L).starLabelsList = [] := rfl
@[simp] theorem starLabelsList_char (a : α) : (.char a : PureSRegex α L).starLabelsList = [] := rfl
@[simp] theorem starLabelsList_concat (r s : PureSRegex α L) :
    (r.concat s).starLabelsList = r.starLabelsList ++ s.starLabelsList := rfl
@[simp] theorem starLabelsList_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).starLabelsList = r.starLabelsList ++ s.starLabelsList := rfl
@[simp] theorem starLabelsList_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).starLabelsList = l :: r.starLabelsList := rfl

/-- Every star label belongs to `labelsList`. -/
theorem mem_labelsList_of_mem_starLabelsList {s : PureSRegex α L} {l : L}
    (h : l ∈ s.starLabelsList) : l ∈ s.labelsList := by
  induction s with
  | empty | epsilon | char => simp [starLabelsList] at h
  | concat r t ihr iht =>
    simp only [starLabelsList, labelsList, List.mem_append] at h ⊢
    exact h.imp ihr iht
  | alt l' r t ihr iht =>
    simp only [starLabelsList, List.mem_append] at h
    simp only [labelsList, List.mem_cons, List.mem_append]
    exact Or.inr (h.imp ihr iht)
  | star l' r ihr =>
    simp only [starLabelsList, labelsList, List.mem_cons] at h ⊢
    exact h.imp id ihr

/-- Number of occurrences of label `l` in a pure sregex. -/
@[expose] def labelCount [DecidableEq L] (s : PureSRegex α L) (l : L) : ℕ :=
  s.labelsList.count l

/-- Number of occurrences of star label `l` in a pure sregex. -/
@[expose] def starLabelCount [DecidableEq L] (s : PureSRegex α L) (l : L) : ℕ :=
  s.starLabelsList.count l

/-- `starLabelCount` counts occurrences of `l` in `starLabelsList`. -/
theorem starLabelCount_eq_count [DecidableEq L] (s : PureSRegex α L) (l : L) :
    s.starLabelCount l = s.starLabelsList.count l := rfl

/-- `starLabelCount` is at most `labelCount`. -/
theorem starLabelCount_le_labelCount [DecidableEq L] (s : PureSRegex α L) (l : L) :
    s.starLabelCount l ≤ s.labelCount l := by
  induction s with
  | empty | epsilon | char => simp [starLabelCount, labelCount, starLabelsList, labelsList]
  | concat r t ihr iht =>
    simp only [starLabelCount, labelCount, starLabelsList, labelsList, List.count_append] at *
    omega
  | alt l' r t ihr iht =>
    simp only [starLabelCount, labelCount, starLabelsList, labelsList, List.count_cons,
      List.count_append] at *
    omega
  | star l' r ihr =>
    simp only [starLabelCount, labelCount, starLabelsList, labelsList, List.count_cons] at *
    omega

/-- Maximum number of occurrences of any single label in `s` (the constant `q` in
Theorem `thm:pumping`). -/
@[expose] def maxLabelCount [DecidableEq L] (s : PureSRegex α L) : ℕ :=
  s.labelsList.foldr (fun l acc => max (s.labelCount l) acc) 0

/-- Every label occurs at most `s.maxLabelCount` times in `s`. -/
theorem labelCount_le_maxLabelCount [DecidableEq L] (s : PureSRegex α L) (l : L) :
    s.labelCount l ≤ s.maxLabelCount := by
  by_cases hl : l ∈ s.labelsList
  · suffices ∀ (xs : List L), l ∈ xs →
        s.labelCount l ≤ xs.foldr (fun x acc => max (s.labelCount x) acc) 0 from
      this s.labelsList hl
    intro xs hxs
    induction xs with
    | nil => simp at hxs
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hxs with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)
  · simp [labelCount, List.count_eq_zero.mpr hl]

/-- Every star label occurs at most `s.maxLabelCount` times in `s`. -/
theorem starLabelCount_le_maxLabelCount [DecidableEq L] (s : PureSRegex α L) (l : L) :
    s.starLabelCount l ≤ s.maxLabelCount :=
  (s.starLabelCount_le_labelCount l).trans (s.labelCount_le_maxLabelCount l)

/-- Erase all operator labels to obtain the underlying classical `RegularExpression Σ`. -/
@[expose] def eraseLabels : PureSRegex α L → RegularExpression α
  | .empty => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .concat r s => .comp r.eraseLabels s.eraseLabels
  | .alt _ r s => .plus r.eraseLabels s.eraseLabels
  | .star _ r => .star r.eraseLabels

@[simp] theorem eraseLabels_empty : (.empty : PureSRegex α L).eraseLabels = .zero := rfl
@[simp] theorem eraseLabels_epsilon : (.epsilon : PureSRegex α L).eraseLabels = .epsilon := rfl
@[simp] theorem eraseLabels_char (a : α) :
    (.char a : PureSRegex α L).eraseLabels = .char a := rfl
@[simp] theorem eraseLabels_concat (r s : PureSRegex α L) :
    (r.concat s).eraseLabels = .comp r.eraseLabels s.eraseLabels := rfl
@[simp] theorem eraseLabels_alt (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).eraseLabels = .plus r.eraseLabels s.eraseLabels := rfl
@[simp] theorem eraseLabels_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).eraseLabels = .star r.eraseLabels := rfl

/-- Relabel all operators in a pure sregex along a map `f : L → L'`. -/
@[expose] def relabel (f : L → L') : PureSRegex α L → PureSRegex α L'
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .concat r s => .concat (r.relabel f) (s.relabel f)
  | .alt l r s => .alt (f l) (r.relabel f) (s.relabel f)
  | .star l r => .star (f l) (r.relabel f)

@[simp] theorem relabel_empty (f : L → L') : (.empty : PureSRegex α L).relabel f = .empty := rfl
@[simp] theorem relabel_epsilon (f : L → L') :
    (.epsilon : PureSRegex α L).relabel f = .epsilon := rfl
@[simp] theorem relabel_char (f : L → L') (a : α) :
    (.char a : PureSRegex α L).relabel f = .char a := rfl
@[simp] theorem relabel_concat (f : L → L') (r s : PureSRegex α L) :
    (r.concat s).relabel f = (r.relabel f).concat (s.relabel f) := rfl
@[simp] theorem relabel_alt (f : L → L') (l : L) (r s : PureSRegex α L) :
    (PureSRegex.alt l r s).relabel f = .alt (f l) (r.relabel f) (s.relabel f) := rfl
@[simp] theorem relabel_star (f : L → L') (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).relabel f = .star (f l) (r.relabel f) := rfl

/-- `labelsList` commutes with `relabel`. -/
theorem labelsList_relabel (f : L → L') (s : PureSRegex α L) :
    (s.relabel f).labelsList = s.labelsList.map f := by
  induction s with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [relabel, labelsList, ihr, iht]
  | alt l r t ihr iht => simp [relabel, labelsList, ihr, iht]
  | star l r ihr => simp [relabel, labelsList, ihr]

/-- Encode a concrete word `w : List Σ` as a concatenation of character pure sregexes. -/
@[expose] def ofWord : List α → PureSRegex α L
  | [] => .epsilon
  | a :: w => .concat (.char a) (ofWord w)

@[simp] theorem ofWord_nil : (ofWord ([] : List α) : PureSRegex α L) = .epsilon := rfl
@[simp] theorem ofWord_cons (a : α) (w : List α) :
    (ofWord (a :: w) : PureSRegex α L) = .concat (.char a) (ofWord w) := rfl

end PureSRegex

/-! ### Syntax of Full Synchronized Regular Expressions (Definition `def:itergroups`) -/

/-- A *full synchronized regular expression (full sregex)* over alphabet `Σ` and label set `L`,
extending pure sregexes with the uptransition operator `(r)_↑`
(Definition `def:itergroups`, `main.tex:652-661`). -/
inductive FullSRegex (α : Type u) (L : Type v) : Type (max u v) where
  /-- Empty language `∅`. -/
  | empty : FullSRegex α L
  /-- Empty word `ε`. -/
  | epsilon : FullSRegex α L
  /-- Single character `a ∈ Σ`. -/
  | char (a : α) : FullSRegex α L
  /-- Concatenation `r s`. -/
  | concat (r s : FullSRegex α L) : FullSRegex α L
  /-- Labeled alternation `r ∨_l s`. -/
  | alt (l : L) (r s : FullSRegex α L) : FullSRegex α L
  /-- Labeled Kleene star `r^{*_l}`. -/
  | star (l : L) (r : FullSRegex α L) : FullSRegex α L
  /-- Uptransition `(r)_↑` returning to the parent world. -/
  | up (r : FullSRegex α L) : FullSRegex α L
deriving DecidableEq, Repr

namespace FullSRegex

variable {α : Type u} {L : Type v} {L' : Type w}

/-- Canonical embedding of pure sregexes into full sregexes. -/
@[expose] def ofPure : PureSRegex α L → FullSRegex α L
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .concat r s => .concat (ofPure r) (ofPure s)
  | .alt l r s => .alt l (ofPure r) (ofPure s)
  | .star l r => .star l (ofPure r)

@[simp] theorem ofPure_empty : ofPure (.empty : PureSRegex α L) = .empty := rfl
@[simp] theorem ofPure_epsilon : ofPure (.epsilon : PureSRegex α L) = .epsilon := rfl
@[simp] theorem ofPure_char (a : α) : ofPure (.char a : PureSRegex α L) = .char a := rfl
@[simp] theorem ofPure_concat (r s : PureSRegex α L) :
    ofPure (r.concat s) = (ofPure r).concat (ofPure s) := rfl
@[simp] theorem ofPure_alt (l : L) (r s : PureSRegex α L) :
    ofPure (PureSRegex.alt l r s) = .alt l (ofPure r) (ofPure s) := rfl
@[simp] theorem ofPure_star (l : L) (r : PureSRegex α L) :
    ofPure (PureSRegex.star l r) = .star l (ofPure r) := rfl

/-- Syntactic AST size `|s|` of a full sregex. -/
@[expose] def size : FullSRegex α L → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .concat r s => r.size + s.size + 1
  | .alt _ r s => r.size + s.size + 1
  | .star _ r => r.size + 1
  | .up r => r.size + 1

@[simp] theorem size_empty : (.empty : FullSRegex α L).size = 1 := rfl
@[simp] theorem size_epsilon : (.epsilon : FullSRegex α L).size = 1 := rfl
@[simp] theorem size_char (a : α) : (.char a : FullSRegex α L).size = 1 := rfl
@[simp] theorem size_concat (r s : FullSRegex α L) :
    (r.concat s).size = r.size + s.size + 1 := rfl
@[simp] theorem size_alt (l : L) (r s : FullSRegex α L) :
    (FullSRegex.alt l r s).size = r.size + s.size + 1 := rfl
@[simp] theorem size_star (l : L) (r : FullSRegex α L) :
    (FullSRegex.star l r).size = r.size + 1 := rfl
@[simp] theorem size_up (r : FullSRegex α L) : r.up.size = r.size + 1 := rfl

/-- Every full sregex has positive AST size. -/
theorem size_pos (s : FullSRegex α L) : 0 < s.size := by
  cases s <;> simp [size]

/-- `ofPure` preserves AST size. -/
theorem size_ofPure (s : PureSRegex α L) : (ofPure s).size = s.size := by
  induction s <;> simp [*]

/-- Number of Kleene star nodes in a full sregex. -/
@[expose] def starCount : FullSRegex α L → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 0
  | .concat r s => r.starCount + s.starCount
  | .alt _ r s => r.starCount + s.starCount
  | .star _ r => r.starCount + 1
  | .up r => r.starCount

@[simp] theorem starCount_empty : (.empty : FullSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_epsilon : (.epsilon : FullSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_char (a : α) : (.char a : FullSRegex α L).starCount = 0 := rfl
@[simp] theorem starCount_concat (r s : FullSRegex α L) :
    (r.concat s).starCount = r.starCount + s.starCount := rfl
@[simp] theorem starCount_alt (l : L) (r s : FullSRegex α L) :
    (FullSRegex.alt l r s).starCount = r.starCount + s.starCount := rfl
@[simp] theorem starCount_star (l : L) (r : FullSRegex α L) :
    (FullSRegex.star l r).starCount = r.starCount + 1 := rfl
@[simp] theorem starCount_up (r : FullSRegex α L) : r.up.starCount = r.starCount := rfl

/-- The number of star nodes is at most the AST size. -/
theorem starCount_le_size (s : FullSRegex α L) : s.starCount ≤ s.size := by
  induction s <;> simp [starCount, size] <;> omega

/-- Maximum net number of uptransitions above the starting world reachable when evaluating `s`. -/
@[expose] def upDepth : FullSRegex α L → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 0
  | .concat r s => max r.upDepth s.upDepth
  | .alt _ r s => max r.upDepth s.upDepth
  | .star _ r => r.upDepth - 1
  | .up r => r.upDepth + 1

@[simp] theorem upDepth_empty : (.empty : FullSRegex α L).upDepth = 0 := rfl
@[simp] theorem upDepth_epsilon : (.epsilon : FullSRegex α L).upDepth = 0 := rfl
@[simp] theorem upDepth_char (a : α) : (.char a : FullSRegex α L).upDepth = 0 := rfl
@[simp] theorem upDepth_concat (r s : FullSRegex α L) :
    (r.concat s).upDepth = max r.upDepth s.upDepth := rfl
@[simp] theorem upDepth_alt (l : L) (r s : FullSRegex α L) :
    (FullSRegex.alt l r s).upDepth = max r.upDepth s.upDepth := rfl
@[simp] theorem upDepth_star (l : L) (r : FullSRegex α L) :
    (FullSRegex.star l r).upDepth = r.upDepth - 1 := rfl
@[simp] theorem upDepth_up (r : FullSRegex α L) : r.up.upDepth = r.upDepth + 1 := rfl

/-- `upDepth` is strictly less than the AST size. -/
theorem upDepth_lt_size (s : FullSRegex α L) : s.upDepth < s.size := by
  induction s <;> simp [upDepth, size] <;> omega

/-- `upDepth` of any pure sregex embedded as a full sregex is `0`. -/
@[simp] theorem upDepth_ofPure (s : PureSRegex α L) : (ofPure s).upDepth = 0 := by
  induction s <;> simp [*]

/-- List of all operator labels (with multiplicity) occurring in a full sregex. -/
@[expose] def labelsList : FullSRegex α L → List L
  | .empty => []
  | .epsilon => []
  | .char _ => []
  | .concat r s => r.labelsList ++ s.labelsList
  | .alt l r s => l :: (r.labelsList ++ s.labelsList)
  | .star l r => l :: r.labelsList
  | .up r => r.labelsList

@[simp] theorem labelsList_empty : (.empty : FullSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_epsilon : (.epsilon : FullSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_char (a : α) : (.char a : FullSRegex α L).labelsList = [] := rfl
@[simp] theorem labelsList_concat (r s : FullSRegex α L) :
    (r.concat s).labelsList = r.labelsList ++ s.labelsList := rfl
@[simp] theorem labelsList_alt (l : L) (r s : FullSRegex α L) :
    (FullSRegex.alt l r s).labelsList = l :: (r.labelsList ++ s.labelsList) := rfl
@[simp] theorem labelsList_star (l : L) (r : FullSRegex α L) :
    (FullSRegex.star l r).labelsList = l :: r.labelsList := rfl
@[simp] theorem labelsList_up (r : FullSRegex α L) : r.up.labelsList = r.labelsList := rfl

/-- `labelsList` of `ofPure s` agrees with `s.labelsList`. -/
@[simp] theorem labelsList_ofPure (s : PureSRegex α L) :
    (ofPure s).labelsList = s.labelsList := by
  induction s <;> simp [*]

/-- Relabel all operators in a full sregex along a map `f : L → L'`. -/
@[expose] def relabel (f : L → L') : FullSRegex α L → FullSRegex α L'
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .concat r s => .concat (r.relabel f) (s.relabel f)
  | .alt l r s => .alt (f l) (r.relabel f) (s.relabel f)
  | .star l r => .star (f l) (r.relabel f)
  | .up r => .up (r.relabel f)

/-- `labelsList` commutes with `relabel`. -/
theorem labelsList_relabel (f : L → L') (s : FullSRegex α L) :
    (s.relabel f).labelsList = s.labelsList.map f := by
  induction s with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [relabel, labelsList, ihr, iht]
  | alt l r t ihr iht => simp [relabel, labelsList, ihr, iht]
  | star l r ihr => simp [relabel, labelsList, ihr]
  | up r ihr => simp [relabel, labelsList, ihr]

/-- Predicate asserting that a full sregex contains no uptransition operators. -/
@[expose] def isPure : FullSRegex α L → Prop
  | .empty => True
  | .epsilon => True
  | .char _ => True
  | .concat r s => r.isPure ∧ s.isPure
  | .alt _ r s => r.isPure ∧ s.isPure
  | .star _ r => r.isPure
  | .up _ => False

/-- Convert a full sregex satisfying `isPure` back into a `PureSRegex`. -/
@[expose] def toPure : (s : FullSRegex α L) → s.isPure → PureSRegex α L
  | .empty, _ => .empty
  | .epsilon, _ => .epsilon
  | .char a, _ => .char a
  | .concat r s, h => .concat (r.toPure h.1) (s.toPure h.2)
  | .alt l r s, h => .alt l (r.toPure h.1) (s.toPure h.2)
  | .star l r, h => .star l (r.toPure h)
  | .up _, h => False.elim h

/-- `ofPure` is left-inverse to `toPure`. -/
theorem ofPure_toPure (s : FullSRegex α L) (h : s.isPure) :
    ofPure (s.toPure h) = s := by
  induction s with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [toPure, ihr h.1, iht h.2]
  | alt l r t ihr iht => simp [toPure, ihr h.1, iht h.2]
  | star l r ihr => simp [toPure, ihr h]
  | up _ _ => exact False.elim h

end FullSRegex

/-! ### Concretizations and Transition Graphs (Definitions `def:concdef`, `def:inj`) -/

/-- A *concretization* for sregexes over label set `L` and world type `I`
(Definition `def:concdef`, `main.tex:329-337`). -/
@[ext] structure Concretization (I : Type w) (L : Type v) where
  /-- Designated initial world `î ∈ I`. -/
  init : I
  /-- Choice function `‖∨_l‖_(i) ∈ {left, right}` for each alternation label `l` and world `i`. -/
  alt : L → I → Choice
  /-- Iteration-world sequence `‖*_l‖_(i) ∈ I*` for each star label `l` and world `i`. -/
  star : L → I → List I

namespace Concretization

variable {I : Type w} {I' : Type*} {L : Type v} {α : Type u}

/-- Directed edge relation of the concretization graph `G = (I, E)`
(Definition `def:inj`, `main.tex:388-396`): `(i, j) ∈ E` iff `j` appears in `‖*_l‖_(i)` for
some label `l ∈ L`. -/
def Edge (C : Concretization I L) (i j : I) : Prop :=
  ∃ l : L, j ∈ C.star l i

/-- Characterization of the concretization transition edge relation. -/
theorem edge_iff (C : Concretization I L) (i j : I) :
    C.Edge i j ↔ ∃ l : L, j ∈ C.star l i := Iff.rfl

/-- A concretization is *acyclic* iff its transition graph has no directed cycle
(Definition `def:inj`). -/
def IsAcyclic (C : Concretization I L) : Prop :=
  ∀ i : I, ¬ Relation.TransGen C.Edge i i

/-- Characterization of acyclicity of a concretization. -/
theorem isAcyclic_iff (C : Concretization I L) :
    C.IsAcyclic ↔ ∀ i : I, ¬ Relation.TransGen C.Edge i i := Iff.rfl

/-- A concretization is *injective* iff its transition graph relation is left-unique: every world
has at most one predecessor (Definition `def:inj`). -/
def IsInjective (C : Concretization I L) : Prop :=
  ∀ ⦃i₁ i₂ j : I⦄, C.Edge i₁ j → C.Edge i₂ j → i₁ = i₂

/-- Characterization of injectivity of a concretization. -/
theorem isInjective_iff (C : Concretization I L) :
    C.IsInjective ↔ ∀ ⦃i₁ i₂ j : I⦄, C.Edge i₁ j → C.Edge i₂ j → i₁ = i₂ := Iff.rfl

/-- A concretization is *full* iff its transition graph relation is surjective (right-total):
every world has at least one predecessor (Definition `def:inj`). -/
def IsFull (C : Concretization I L) : Prop :=
  ∀ j : I, ∃ i : I, C.Edge i j

/-- Characterization of fullness of a concretization. -/
theorem isFull_iff (C : Concretization I L) :
    C.IsFull ↔ ∀ j : I, ∃ i : I, C.Edge i j := Iff.rfl

/-- **Section 4 Proposition (`main.tex:689-694`)**: in a full, injective concretization, every
world `i` has a unique predecessor `j` with `(j, i) ∈ E`, so Definition `def:concgroup` is
well-defined. -/
theorem existsUnique_parent (C : Concretization I L) (hfull : C.IsFull) (hinj : C.IsInjective)
    (i : I) : ∃! j : I, C.Edge j i := by
  obtain ⟨j, hj⟩ := hfull i
  exact ⟨j, hj, fun j' hj' => hinj hj' hj⟩

/-- The unique parent world `j` of `i` in a full, injective concretization `C`. -/
noncomputable def parent (C : Concretization I L) (hfull : C.IsFull) (i : I) : I :=
  (hfull i).choose

/-- `C.parent hfull i` has an edge to `i`. -/
theorem edge_parent (C : Concretization I L) (hfull : C.IsFull) (i : I) :
    C.Edge (C.parent hfull i) i :=
  (hfull i).choose_spec

/-- Uniqueness characterization of `C.parent`: if `C.Edge j i` in a full injective concretization,
then `C.parent hfull i = j`. -/
theorem parent_eq_of_edge (C : Concretization I L) (hfull : C.IsFull) (hinj : C.IsInjective)
    {j i : I} (h : C.Edge j i) : C.parent hfull i = j :=
  hinj (C.edge_parent hfull i) h

/-- Replace the initial world of a concretization without changing its transition functions. -/
@[expose] def withInit (C : Concretization I L) (i : I) : Concretization I L :=
  { C with init := i }

@[simp] theorem withInit_init (C : Concretization I L) (i : I) : (C.withInit i).init = i := rfl
@[simp] theorem withInit_alt (C : Concretization I L) (i : I) : (C.withInit i).alt = C.alt := rfl
@[simp] theorem withInit_star (C : Concretization I L) (i : I) : (C.withInit i).star = C.star := rfl

@[simp] theorem edge_withInit (C : Concretization I L) (i : I) :
    (C.withInit i).Edge = C.Edge := by
  ext a b; rfl

theorem isFull_withInit {C : Concretization I L} (h : C.IsFull) (i : I) :
    (C.withInit i).IsFull := h

theorem isInjective_withInit {C : Concretization I L} (h : C.IsInjective) (i : I) :
    (C.withInit i).IsInjective := h

theorem isAcyclic_withInit {C : Concretization I L} (h : C.IsAcyclic) (i : I) :
    (C.withInit i).IsAcyclic := h

/-! ### Denotational Evaluation of Pure Sregexes (Definition `def:conc`) -/

/-- Denotational concretization `‖s‖_i` of a pure sregex `s` in world `i`
(Definition `def:conc`, `main.tex:341-359`). Returns `none` for undefined (`∅`). -/
@[expose] def evalPure (C : Concretization I L) : PureSRegex α L → I → Option (List α)
  | .empty, _ => none
  | .epsilon, _ => some []
  | .char a, _ => some [a]
  | .concat r s, i => do
      let w₁ ← C.evalPure r i
      let w₂ ← C.evalPure s i
      pure (w₁ ++ w₂)
  | .alt l r s, i =>
      match C.alt l i with
      | .left => C.evalPure r i
      | .right => C.evalPure s i
  | .star l r, i => do
      let ws ← (C.star l i).mapM (C.evalPure r)
      pure ws.flatten

/-- Concretization of `s` at the initial world `‖s‖ = ‖s‖_{î}`. -/
@[expose] def evalPureInit (C : Concretization I L) (s : PureSRegex α L) : Option (List α) :=
  C.evalPure s C.init

@[simp] theorem evalPure_empty (C : Concretization I L) (i : I) :
    C.evalPure (.empty : PureSRegex α L) i = none := rfl

@[simp] theorem evalPure_epsilon (C : Concretization I L) (i : I) :
    C.evalPure (.epsilon : PureSRegex α L) i = some [] := rfl

@[simp] theorem evalPure_char (C : Concretization I L) (a : α) (i : I) :
    C.evalPure (.char a) i = some [a] := rfl

@[simp] theorem evalPure_ofWord (C : Concretization I L) (w : List α) (i : I) :
    C.evalPure (PureSRegex.ofWord w) i = some w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [PureSRegex.ofWord, evalPure, ih]

/-- Evaluation equation of `evalPure` on concatenation. -/
theorem evalPure_concat (C : Concretization I L) (r s : PureSRegex α L) (i : I) :
    C.evalPure (r.concat s) i = (do
      let w₁ ← C.evalPure r i
      let w₂ ← C.evalPure s i
      pure (w₁ ++ w₂)) := rfl

/-- Evaluation equation of `evalPure` on Kleene star. -/
theorem evalPure_star (C : Concretization I L) (l : L) (r : PureSRegex α L) (i : I) :
    C.evalPure (.star l r) i = (do
      let ws ← (C.star l i).mapM (C.evalPure r)
      pure ws.flatten) := rfl

/-- Characterization of `evalPure` on concatenation. -/
theorem evalPure_concat_eq_some (C : Concretization I L) (r s : PureSRegex α L) (i : I)
    (w : List α) :
    C.evalPure (r.concat s) i = some w ↔
      ∃ w₁ w₂, C.evalPure r i = some w₁ ∧ C.evalPure s i = some w₂ ∧ w = w₁ ++ w₂ := by
  simp only [evalPure, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq]
  constructor
  · rintro ⟨w₁, h₁, w₂, h₂, rfl⟩
    exact ⟨w₁, w₂, h₁, h₂, rfl⟩
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    exact ⟨w₁, h₁, w₂, h₂, rfl⟩

/-- Characterization of `evalPure` on alternation. -/
theorem evalPure_alt_eq (C : Concretization I L) (l : L) (r s : PureSRegex α L) (i : I) :
    C.evalPure (.alt l r s) i = (C.alt l i).apply (C.evalPure r i) (C.evalPure s i) := by
  cases h : C.alt l i <;> simp [evalPure, h]

/-- Helper characterization of `List.mapM` for `Option`. -/
theorem list_mapM_option_eq_some {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔
      ∃ (h : xs.length = ys.length), ∀ (k : ℕ) (hk : k < xs.length),
        f xs[k] = some (ys[k]'(h ▸ hk)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨y, hy, ys', hys', hcons⟩
      have hys_eq : y :: ys' = ys := Option.some.inj hcons
      subst hys_eq
      obtain ⟨hlen, hget⟩ := (ih ys').mp hys'
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => simpa using hy
      | succ k => exact hget k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨hlen, hget⟩
      cases ys with
      | nil => simp at hlen
      | cons y ys' =>
        have hlen' : xs.length = ys'.length := Nat.succ.inj hlen
        refine ⟨y, ?_, ys', (ih ys').mpr ⟨hlen', fun k hk => ?_⟩, rfl⟩
        · simpa using hget 0 (Nat.zero_lt_succ _)
        · simpa using hget (k + 1) (Nat.succ_lt_succ hk)

/-- Characterization of `evalPure` on Kleene star. -/
theorem evalPure_star_eq_some (C : Concretization I L) (l : L) (r : PureSRegex α L) (i : I)
    (w : List α) :
    C.evalPure (.star l r) i = some w ↔
      ∃ ws : List (List α), (C.star l i).mapM (C.evalPure r) = some ws ∧ w = ws.flatten := by
  simp only [evalPure, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq]
  exact ⟨fun ⟨ws, h₁, h₂⟩ => ⟨ws, h₁, h₂.symm⟩, fun ⟨ws, h₁, h₂⟩ => ⟨ws, h₁, h₂.symm⟩⟩

/-- Homomorphism invariance of `evalPure`: any map `π : I₁ → I₂` preserving `alt` and `star` on
labels appearing in `s` preserves `evalPure`. -/
theorem evalPure_hom {I₁ : Type*} {I₂ : Type*} (C₁ : Concretization I₁ L)
    (C₂ : Concretization I₂ L) (π : I₁ → I₂) (s : PureSRegex α L)
    (halt : ∀ l ∈ s.labelsList, ∀ i, C₁.alt l i = C₂.alt l (π i))
    (hstar : ∀ l ∈ s.labelsList, ∀ i, (C₁.star l i).map π = C₂.star l (π i)) (i : I₁) :
    C₁.evalPure s i = C₂.evalPure s (π i) := by
  induction s generalizing i with
  | empty | epsilon | char => rfl
  | concat r t ihr iht =>
    have hr := ihr (fun l hl => halt l (by simp [PureSRegex.labelsList, hl]))
      (fun l hl => hstar l (by simp [PureSRegex.labelsList, hl])) i
    have ht := iht (fun l hl => halt l (by simp [PureSRegex.labelsList, hl]))
      (fun l hl => hstar l (by simp [PureSRegex.labelsList, hl])) i
    simp [evalPure, hr, ht]
  | alt l r t ihr iht =>
    have hl := halt l (by simp [PureSRegex.labelsList]) i
    have hr := ihr (fun l' hl' => halt l' (by simp [PureSRegex.labelsList, hl']))
      (fun l' hl' => hstar l' (by simp [PureSRegex.labelsList, hl'])) i
    have ht := iht (fun l' hl' => halt l' (by simp [PureSRegex.labelsList, hl']))
      (fun l' hl' => hstar l' (by simp [PureSRegex.labelsList, hl'])) i
    simp [evalPure, hl, hr, ht]
  | star l r ihr =>
    have hl := hstar l (by simp [PureSRegex.labelsList]) i
    have hr : ∀ j, C₁.evalPure r j = C₂.evalPure r (π j) := fun j =>
      ihr (fun l' hl' => halt l' (by simp [PureSRegex.labelsList, hl']))
        (fun l' hl' => hstar l' (by simp [PureSRegex.labelsList, hl'])) j
    have hmapM : ∀ js : List I₁, js.mapM (C₁.evalPure r) = (js.map π).mapM (C₂.evalPure r) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ihjs => simp [hr j, ihjs]
    simp only [evalPure, ← hl, hmapM]

/-- Agreement of `evalPure` when two concretizations agree on labels of `s`. -/
theorem evalPure_congr_labels (C₁ C₂ : Concretization I L) (s : PureSRegex α L)
    (halt : ∀ l ∈ s.labelsList, ∀ i, C₁.alt l i = C₂.alt l i)
    (hstar : ∀ l ∈ s.labelsList, ∀ i, C₁.star l i = C₂.star l i) (i : I) :
    C₁.evalPure s i = C₂.evalPure s i := by
  simpa using evalPure_hom C₁ C₂ id s halt (by simpa using hstar) i

/-! ### Denotational Evaluation of Full Sregexes (Definition `def:concgroup`) -/

/-- Denotational concretization `‖s‖_i` of a full sregex `s` in world `i` with respect to a full
(and intendedly injective) concretization `C` (Definition `def:concgroup`, `main.tex:670-684`). -/
noncomputable def evalFull (C : Concretization I L) (hfull : C.IsFull) :
    FullSRegex α L → I → Option (List α)
  | .empty, _ => none
  | .epsilon, _ => some []
  | .char a, _ => some [a]
  | .concat r s, i => do
      let w₁ ← C.evalFull hfull r i
      let w₂ ← C.evalFull hfull s i
      pure (w₁ ++ w₂)
  | .alt l r s, i =>
      match C.alt l i with
      | .left => C.evalFull hfull r i
      | .right => C.evalFull hfull s i
  | .star l r, i => do
      let ws ← (C.star l i).mapM (C.evalFull hfull r)
      pure ws.flatten
  | .up r, i => C.evalFull hfull r (C.parent hfull i)

@[simp] theorem evalFull_empty (C : Concretization I L) (hfull : C.IsFull) (i : I) :
    C.evalFull hfull (.empty : FullSRegex α L) i = none := by
  simp [evalFull]

@[simp] theorem evalFull_epsilon (C : Concretization I L) (hfull : C.IsFull) (i : I) :
    C.evalFull hfull (.epsilon : FullSRegex α L) i = some [] := by
  simp [evalFull]

@[simp] theorem evalFull_char (C : Concretization I L) (hfull : C.IsFull) (a : α) (i : I) :
    C.evalFull hfull (.char a) i = some [a] := by
  simp [evalFull]

@[simp] theorem evalFull_up (C : Concretization I L) (hfull : C.IsFull) (r : FullSRegex α L)
    (i : I) : C.evalFull hfull (.up r) i = C.evalFull hfull r (C.parent hfull i) := by
  simp [evalFull]

/-- Characterization of `evalFull` on concatenation. -/
theorem evalFull_concat_eq_some (C : Concretization I L) (hfull : C.IsFull)
    (r s : FullSRegex α L) (i : I) (w : List α) :
    C.evalFull hfull (r.concat s) i = some w ↔
      ∃ w₁ w₂, C.evalFull hfull r i = some w₁ ∧ C.evalFull hfull s i = some w₂ ∧
        w = w₁ ++ w₂ := by
  simp only [evalFull, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq]
  constructor
  · rintro ⟨w₁, h₁, w₂, h₂, rfl⟩
    exact ⟨w₁, w₂, h₁, h₂, rfl⟩
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    exact ⟨w₁, h₁, w₂, h₂, rfl⟩

/-- Characterization of `evalFull` on alternation. -/
theorem evalFull_alt_eq (C : Concretization I L) (hfull : C.IsFull) (l : L)
    (r s : FullSRegex α L) (i : I) :
    C.evalFull hfull (.alt l r s) i =
      (C.alt l i).apply (C.evalFull hfull r i) (C.evalFull hfull s i) := by
  cases h : C.alt l i <;> simp [evalFull, h]

/-- Characterization of `evalFull` on Kleene star. -/
theorem evalFull_star_eq_some (C : Concretization I L) (hfull : C.IsFull) (l : L)
    (r : FullSRegex α L) (i : I) (w : List α) :
    C.evalFull hfull (.star l r) i = some w ↔
      ∃ ws : List (List α), (C.star l i).mapM (C.evalFull hfull r) = some ws ∧
        w = ws.flatten := by
  simp only [evalFull, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq]
  exact ⟨fun ⟨ws, h₁, h₂⟩ => ⟨ws, h₁, h₂.symm⟩, fun ⟨ws, h₁, h₂⟩ => ⟨ws, h₁, h₂.symm⟩⟩

/-- `evalFull` on an embedded pure sregex coincides with `evalPure`. -/
theorem evalFull_ofPure (C : Concretization I L) (hfull : C.IsFull) (s : PureSRegex α L) (i : I) :
    C.evalFull hfull (FullSRegex.ofPure s) i = C.evalPure s i := by
  induction s generalizing i with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [FullSRegex.ofPure, evalFull, evalPure, ihr, iht]
  | alt l r t ihr iht =>
    cases h : C.alt l i <;> simp [FullSRegex.ofPure, evalFull, evalPure, h, ihr, iht]
  | star l r ihr =>
    have hmapM : ∀ js : List I, js.mapM (C.evalFull hfull (FullSRegex.ofPure r)) =
        js.mapM (C.evalPure r) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ihjs => simp [ihr j, ihjs]
    simp [FullSRegex.ofPure, evalFull, evalPure, hmapM]

/-- Homomorphism invariance of `evalFull`: any map `π : I₁ → I₂` preserving `alt`, `star` on
labels of `s`, and `parent` preserves `evalFull`. -/
theorem evalFull_hom {I₁ : Type*} {I₂ : Type*} (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull) (π : I₁ → I₂) (s : FullSRegex α L)
    (halt : ∀ l ∈ s.labelsList, ∀ i, C₁.alt l i = C₂.alt l (π i))
    (hstar : ∀ l ∈ s.labelsList, ∀ i, (C₁.star l i).map π = C₂.star l (π i))
    (hpar : ∀ i, π (C₁.parent hfull₁ i) = C₂.parent hfull₂ (π i)) (i : I₁) :
    C₁.evalFull hfull₁ s i = C₂.evalFull hfull₂ s (π i) := by
  induction s generalizing i with
  | empty | epsilon | char => rfl
  | concat r t ihr iht =>
    have hr := ihr (fun l hl => halt l (by simp [FullSRegex.labelsList, hl]))
      (fun l hl => hstar l (by simp [FullSRegex.labelsList, hl])) i
    have ht := iht (fun l hl => halt l (by simp [FullSRegex.labelsList, hl]))
      (fun l hl => hstar l (by simp [FullSRegex.labelsList, hl])) i
    simp [evalFull, hr, ht]
  | alt l r t ihr iht =>
    have hl := halt l (by simp [FullSRegex.labelsList]) i
    have hr := ihr (fun l' hl' => halt l' (by simp [FullSRegex.labelsList, hl']))
      (fun l' hl' => hstar l' (by simp [FullSRegex.labelsList, hl'])) i
    have ht := iht (fun l' hl' => halt l' (by simp [FullSRegex.labelsList, hl']))
      (fun l' hl' => hstar l' (by simp [FullSRegex.labelsList, hl'])) i
    simp [evalFull, hl, hr, ht]
  | star l r ihr =>
    have hl := hstar l (by simp [FullSRegex.labelsList]) i
    have hr : ∀ j, C₁.evalFull hfull₁ r j = C₂.evalFull hfull₂ r (π j) := fun j =>
      ihr (fun l' hl' => halt l' (by simp [FullSRegex.labelsList, hl']))
        (fun l' hl' => hstar l' (by simp [FullSRegex.labelsList, hl'])) j
    have hmapM : ∀ js : List I₁, js.mapM (C₁.evalFull hfull₁ r) =
        (js.map π).mapM (C₂.evalFull hfull₂ r) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ihjs => simp [hr j, ihjs]
    simp only [evalFull, ← hl, hmapM]
  | up r ihr =>
    simp only [evalFull, ← hpar i]
    exact ihr halt hstar (C₁.parent hfull₁ i)

/-- `evalFull` is independent of the proof `hfull` whenever `C` is injective. -/
theorem evalFull_proof_irrel (C : Concretization I L) (hfull₁ hfull₂ : C.IsFull)
    (hinj : C.IsInjective) (s : FullSRegex α L) (i : I) :
    C.evalFull hfull₁ s i = C.evalFull hfull₂ s i :=
  evalFull_hom C hfull₁ C hfull₂ id s (fun _ _ _ => rfl) (by simp)
    (fun j => (C.parent_eq_of_edge hfull₂ hinj (C.edge_parent hfull₁ j)).symm) i

/-- Pulling back a concretization along a label map `f : L → L'` commutes with `evalPure`. -/
@[expose] def pullLabels {L' : Type*} (C : Concretization I L') (f : L → L') :
    Concretization I L where
  init := C.init
  alt l := C.alt (f l)
  star l := C.star (f l)

@[simp] theorem pullLabels_init {L' : Type*} (C : Concretization I L') (f : L → L') :
    (C.pullLabels f).init = C.init := rfl
@[simp] theorem pullLabels_alt {L' : Type*} (C : Concretization I L') (f : L → L') (l : L) (i : I) :
    (C.pullLabels f).alt l i = C.alt (f l) i := rfl
@[simp] theorem pullLabels_star {L' : Type*} (C : Concretization I L') (f : L → L') (l : L)
    (i : I) : (C.pullLabels f).star l i = C.star (f l) i := rfl

/-- `evalPure` on a relabeled pure sregex equals `evalPure` on the pulled-back concretization. -/
theorem evalPure_relabel {L' : Type*} (C : Concretization I L') (f : L → L')
    (s : PureSRegex α L) (i : I) :
    C.evalPure (s.relabel f) i = (C.pullLabels f).evalPure s i := by
  induction s generalizing i with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [PureSRegex.relabel, evalPure, ihr, iht]
  | alt l r t ihr iht =>
    cases h : C.alt (f l) i <;> simp [PureSRegex.relabel, evalPure, pullLabels, h, ihr, iht]
  | star l r ihr =>
    have hmapM : ∀ js : List I, js.mapM (C.evalPure (r.relabel f)) =
        js.mapM ((C.pullLabels f).evalPure r) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ihjs => simp [ihr j, ihjs]
    simp [PureSRegex.relabel, evalPure, pullLabels, hmapM]

/-- Pulling back a full, injective concretization along a label bijection `e : L ≃ L'` preserves
the edge relation and `evalFull`. -/
theorem edge_pullLabels_equiv {L' : Type*} (C : Concretization I L') (e : L ≃ L') :
    (C.pullLabels e).Edge = C.Edge := by
  ext i j
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, hl⟩
  · rintro ⟨l', hl'⟩
    exact ⟨e.symm l', by simpa [pullLabels] using hl'⟩

/-- `evalFull` on a relabeled full sregex along a label bijection `e : L ≃ L'`. -/
theorem evalFull_relabel_equiv {L' : Type*} (C : Concretization I L') (hfull : C.IsFull)
    (hinj : C.IsInjective) (e : L ≃ L') (s : FullSRegex α L) (i : I) :
    C.evalFull hfull (s.relabel e) i =
      (C.pullLabels e).evalFull (by simpa [IsFull, edge_pullLabels_equiv] using hfull) s i := by
  have hfull' : (C.pullLabels e).IsFull := by simpa [IsFull, edge_pullLabels_equiv] using hfull
  induction s generalizing i with
  | empty | epsilon | char => simp [FullSRegex.relabel]
  | concat r t ihr iht => simp [FullSRegex.relabel, evalFull, ihr, iht]
  | alt l r t ihr iht =>
    cases h : C.alt (e l) i <;> simp [FullSRegex.relabel, evalFull, pullLabels, h, ihr, iht]
  | star l r ihr =>
    have hmapM : ∀ js : List I, js.mapM (C.evalFull hfull (r.relabel e)) =
        js.mapM ((C.pullLabels e).evalFull hfull' r) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ihjs => simp [ihr j, ihjs]
    simp [FullSRegex.relabel, evalFull, pullLabels, hmapM]
  | up r ihr =>
    have hpar : C.parent hfull i = (C.pullLabels e).parent hfull' i := by
      apply C.parent_eq_of_edge hfull hinj
      rw [← edge_pullLabels_equiv C e]
      exact (C.pullLabels e).edge_parent hfull' i
    simp [FullSRegex.relabel, evalFull, hpar, ihr]

end Concretization

/-! ### Synchronized Languages (Section 3.2 and Section 4) -/

/-- The language `L(s)` generated by a pure sregex `s` (Definition, `main.tex:440-446`). -/
def PureSRegex.lang {α : Type u} {L : Type v} (s : PureSRegex α L) : Language α :=
  { w | ∃ (I : Type) (C : Concretization I L), C.evalPure s C.init = some w }

/-- Membership characterization for `PureSRegex.lang`. -/
theorem PureSRegex.mem_lang_iff {α : Type u} {L : Type v} (s : PureSRegex α L) (w : List α) :
    w ∈ s.lang ↔ ∃ (I : Type) (C : Concretization I L), C.evalPure s C.init = some w := Iff.rfl

/-- A language `M ⊆ Σ*` is *pure synchronized* (over label set `L`) iff `M = L(s)` for some
pure sregex `s` (`main.tex:445`). -/
def IsPureSynchronized {α : Type u} (L : Type v) (M : Language α) : Prop :=
  ∃ s : PureSRegex α L, s.lang = M

/-- Characterization of pure synchronized languages. -/
theorem isPureSynchronized_iff {α : Type u} (L : Type v) (M : Language α) :
    IsPureSynchronized L M ↔ ∃ s : PureSRegex α L, s.lang = M := Iff.rfl

/-- The language `L(s)` generated by a full sregex `s` over full, injective concretizations
(Definition `def:concgroup`, `main.tex:670-684`). -/
def FullSRegex.lang {α : Type u} {L : Type v} (s : FullSRegex α L) : Language α :=
  { w | ∃ (I : Type) (C : Concretization I L) (hfull : C.IsFull),
      C.IsInjective ∧ C.evalFull hfull s C.init = some w }

/-- Membership characterization for `FullSRegex.lang`. -/
theorem FullSRegex.mem_lang_iff {α : Type u} {L : Type v} (s : FullSRegex α L) (w : List α) :
    w ∈ s.lang ↔ ∃ (I : Type) (C : Concretization I L) (hfull : C.IsFull),
      C.IsInjective ∧ C.evalFull hfull s C.init = some w := Iff.rfl

/-- A language `M ⊆ Σ*` is *full synchronized* (over label set `L`) iff `M = L(s)` for some
full sregex `s` (`main.tex:567`). -/
def IsFullSynchronized {α : Type u} (L : Type v) (M : Language α) : Prop :=
  ∃ s : FullSRegex α L, s.lang = M

/-- Characterization of full synchronized languages. -/
theorem isFullSynchronized_iff {α : Type u} (L : Type v) (M : Language α) :
    IsFullSynchronized L M ↔ ∃ s : FullSRegex α L, s.lang = M := Iff.rfl

/-! ### Universe-Independence and Basic Language Lemmas -/

section UniverseIndep

variable {α : Type u} {L : Type v}

/-- Worlds actually visited when evaluating a pure sregex `s` from world `i` in `C`. -/
private def visitedPure {I : Type w} (C : Concretization I L) :
    PureSRegex α L → I → List I
  | .empty, i => [i]
  | .epsilon, i => [i]
  | .char _, i => [i]
  | .concat r s, i => i :: (visitedPure C r i ++ visitedPure C s i)
  | .alt l r s, i =>
      i :: match C.alt l i with
      | .left => visitedPure C r i
      | .right => visitedPure C s i
  | .star l r, i => i :: (C.star l i).flatMap (visitedPure C r)

private theorem mem_visitedPure_self {I : Type w} (C : Concretization I L) (s : PureSRegex α L)
    (i : I) : i ∈ visitedPure C s i := by
  cases s <;> simp [visitedPure]

/-- Any pure concretization in an arbitrary universe `Type w` evaluating `s` to `some w` gives
membership `w ∈ s.lang` (realized over a finite world type `Fin n : Type 0`). -/
theorem evalPure_mem_lang {I : Type w} (C : Concretization I L) (s : PureSRegex α L)
    {word : List α} (h : C.evalPure s C.init = some word) : word ∈ s.lang := by
  classical
  let vs := visitedPure C s C.init
  have hlen : 0 < vs.length := List.length_pos_of_mem (mem_visitedPure_self C s C.init)
  have hidx_mem : ∀ x ∈ vs, ∃ k : Fin vs.length, vs[k] = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨k, hk⟩, rfl⟩
  let toFin (x : I) : Fin vs.length :=
    if hx : x ∈ vs then (hidx_mem x hx).choose else ⟨0, hlen⟩
  have htoFin : ∀ x ∈ vs, vs[toFin x] = x := fun x hx => by
    simp only [toFin, hx, ↓reduceDIte]
    exact (hidx_mem x hx).choose_spec
  let C' : Concretization (Fin vs.length) L :=
    { init := toFin C.init
      alt := fun l k => C.alt l vs[k]
      star := fun l k => (C.star l vs[k]).map toFin }
  have heq : ∀ (t : PureSRegex α L) (x : I),
      (∀ y ∈ visitedPure C t x, y ∈ vs) → C'.evalPure t (toFin x) = C.evalPure t x := by
    intro t
    induction t with
    | empty | epsilon | char => intro _ _; rfl
    | concat r t ihr iht =>
      intro x hsub
      have hr : C'.evalPure r (toFin x) = C.evalPure r x :=
        ihr x fun y hy => hsub y (by simp [visitedPure, hy])
      have ht : C'.evalPure t (toFin x) = C.evalPure t x :=
        iht x fun y hy => hsub y (by simp [visitedPure, hy])
      simp [Concretization.evalPure, hr, ht]
    | alt l r t ihr iht =>
      intro x hsub
      have hx : x ∈ vs := hsub x (mem_visitedPure_self C (.alt l r t) x)
      have halt : C'.alt l (toFin x) = C.alt l x := by simp [C', htoFin x hx]
      cases hch : C.alt l x
      · have hr : C'.evalPure r (toFin x) = C.evalPure r x :=
          ihr x fun y hy => hsub y (by simp [visitedPure, hch, hy])
        simp [Concretization.evalPure, halt, hch, hr]
      · have ht : C'.evalPure t (toFin x) = C.evalPure t x :=
          iht x fun y hy => hsub y (by simp [visitedPure, hch, hy])
        simp [Concretization.evalPure, halt, hch, ht]
    | star l r ihr =>
      intro x hsub
      have hx : x ∈ vs := hsub x (mem_visitedPure_self C (.star l r) x)
      have hstar : C'.star l (toFin x) = (C.star l x).map toFin := by simp [C', htoFin x hx]
      have hmapM : ((C.star l x).map toFin).mapM (C'.evalPure r) =
          (C.star l x).mapM (C.evalPure r) := by
        have hsub_all : ∀ j ∈ C.star l x, ∀ y ∈ visitedPure C r j, y ∈ vs := by
          intro j hj y hy
          exact hsub y (by
            simp only [visitedPure, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨j, hj, hy⟩)
        generalize C.star l x = js at hsub_all ⊢
        induction js with
        | nil => simp
        | cons j js ihjs =>
          have hj := ihr j (hsub_all j List.mem_cons_self)
          have hjs := ihjs (fun j' hj' => hsub_all j' (List.mem_cons_of_mem j hj'))
          simp [hj, hjs]
      simp [Concretization.evalPure, hstar, hmapM]
  exact ⟨Fin vs.length, C', by rw [heq s C.init (fun _ h => h), h]⟩

/-- Membership in `s.lang` is witnessed on `ℕ` worlds as well. -/
theorem mem_lang_iff_exists_nat (s : PureSRegex α L) (word : List α) :
    word ∈ s.lang ↔ ∃ C : Concretization ℕ L, C.evalPure s C.init = some word := by
  constructor
  · rintro ⟨I, C, hC⟩
    classical
    let vs := visitedPure C s C.init
    have hidx_mem : ∀ x ∈ vs, ∃ k : Fin vs.length, vs[k] = x := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨k, hk⟩, rfl⟩
    let toNat (x : I) : ℕ :=
      if hx : x ∈ vs then (hidx_mem x hx).choose.val else 0
    have htoNat : ∀ x ∈ vs, ∃ h : toNat x < vs.length, vs[toNat x] = x := fun x hx => by
      simp only [toNat, hx, ↓reduceDIte]
      exact ⟨(hidx_mem x hx).choose.isLt, (hidx_mem x hx).choose_spec⟩
    let C' : Concretization ℕ L :=
      { init := toNat C.init
        alt := fun l n => if h : n < vs.length then C.alt l vs[n] else .left
        star := fun l n => if h : n < vs.length then (C.star l vs[n]).map toNat else [] }
    have heq : ∀ (t : PureSRegex α L) (x : I),
        (∀ y ∈ visitedPure C t x, y ∈ vs) → C'.evalPure t (toNat x) = C.evalPure t x := by
      intro t
      induction t with
      | empty | epsilon | char => intro _ _; rfl
      | concat r t ihr iht =>
        intro x hsub
        have hr := ihr x fun y hy => hsub y (by simp [visitedPure, hy])
        have ht := iht x fun y hy => hsub y (by simp [visitedPure, hy])
        simp [Concretization.evalPure, hr, ht]
      | alt l r t ihr iht =>
        intro x hsub
        have hx := hsub x (mem_visitedPure_self C (.alt l r t) x)
        obtain ⟨hxn, hxeq⟩ := htoNat x hx
        have halt : C'.alt l (toNat x) = C.alt l x := by simp [C', hxn, hxeq]
        cases hch : C.alt l x
        · have hr := ihr x fun y hy => hsub y (by simp [visitedPure, hch, hy])
          simp [Concretization.evalPure, halt, hch, hr]
        · have ht := iht x fun y hy => hsub y (by simp [visitedPure, hch, hy])
          simp [Concretization.evalPure, halt, hch, ht]
      | star l r ihr =>
        intro x hsub
        have hx := hsub x (mem_visitedPure_self C (.star l r) x)
        obtain ⟨hxn, hxeq⟩ := htoNat x hx
        have hstar : C'.star l (toNat x) = (C.star l x).map toNat := by simp [C', hxn, hxeq]
        have hmapM : ((C.star l x).map toNat).mapM (C'.evalPure r) =
            (C.star l x).mapM (C.evalPure r) := by
          have hsub_all : ∀ j ∈ C.star l x, ∀ y ∈ visitedPure C r j, y ∈ vs := by
            intro j hj y hy
            exact hsub y (by
              simp only [visitedPure, List.mem_cons, List.mem_flatMap]
              exact Or.inr ⟨j, hj, hy⟩)
          generalize C.star l x = js at hsub_all ⊢
          induction js with
          | nil => simp
          | cons j js ihjs =>
            have hj := ihr j (hsub_all j List.mem_cons_self)
            have hjs := ihjs (fun j' hj' => hsub_all j' (List.mem_cons_of_mem j hj'))
            simp [hj, hjs]
        simp [Concretization.evalPure, hstar, hmapM]
    exact ⟨C', by rw [heq s C.init (fun _ h => h), hC]⟩
  · rintro ⟨C, hC⟩
    exact ⟨ℕ, C, hC⟩

/-- Basic language identities for pure sregex leaves. -/
@[simp] theorem PureSRegex.lang_empty : (.empty : PureSRegex α L).lang = 0 := by
  ext w
  constructor
  · rintro ⟨I, C, hC⟩
    simp [Concretization.evalPure] at hC
  · intro hw
    exact False.elim hw

@[simp] theorem PureSRegex.lang_epsilon : (.epsilon : PureSRegex α L).lang = 1 := by
  ext w
  simp only [PureSRegex.lang, Language.mem_one]
  constructor
  · rintro ⟨I, C, hC⟩
    simpa [Concretization.evalPure] using hC.symm
  · rintro rfl
    exact ⟨Unit, ⟨(), fun _ _ => .left, fun _ _ => []⟩, rfl⟩

@[simp] theorem PureSRegex.lang_char (a : α) : (.char a : PureSRegex α L).lang = {[a]} := by
  ext w
  constructor
  · rintro ⟨I, C, hC⟩
    have h : [a] = w := by simpa [Concretization.evalPure] using hC
    exact h.symm
  · intro hw
    change w = [a] at hw
    subst hw
    exact ⟨Unit, ⟨(), fun _ _ => .left, fun _ _ => []⟩, rfl⟩

/-- Relabeling a pure sregex by an injective function preserves its generated language. -/
theorem PureSRegex.lang_relabel_of_injective {L' : Type w} {f : L → L'}
    (hf : Function.Injective f) (s : PureSRegex α L) :
    (s.relabel f).lang = s.lang := by
  classical
  ext word
  constructor
  · rintro ⟨I, C, hC⟩
    refine ⟨I, C.pullLabels f, ?_⟩
    change (C.pullLabels f).evalPure s C.init = some word
    rw [← C.evalPure_relabel f s C.init]
    exact hC
  · rintro ⟨I, C, hC⟩
    let C' : Concretization I L' :=
      { init := C.init
        alt := fun l' i => if h : ∃ l, f l = l' then C.alt h.choose i else .left
        star := fun l' i => if h : ∃ l, f l = l' then C.star h.choose i else [] }
    refine ⟨I, C', ?_⟩
    change C'.evalPure (s.relabel f) C.init = some word
    rw [C'.evalPure_relabel f s C.init]
    have heq : C'.pullLabels f = C := by
      refine Concretization.ext rfl ?_ ?_
      · funext l i
        simp only [Concretization.pullLabels, C']
        have h : ∃ l₀, f l₀ = f l := ⟨l, rfl⟩
        simp only [h, ↓reduceDIte, hf h.choose_spec]
      · funext l i
        simp only [Concretization.pullLabels, C']
        have h : ∃ l₀, f l₀ = f l := ⟨l, rfl⟩
        simp only [h, ↓reduceDIte, hf h.choose_spec]
    simpa [heq] using hC

/-- Relabeling a full sregex by a bijection on labels preserves its generated language. -/
theorem FullSRegex.lang_relabel_equiv {L' : Type w} (e : L ≃ L') (s : FullSRegex α L) :
    (s.relabel e).lang = s.lang := by
  ext word
  constructor
  · rintro ⟨I, C, hfull, hinj, hC⟩
    have hfull' : (C.pullLabels e).IsFull := by
      simpa [Concretization.IsFull, C.edge_pullLabels_equiv e] using hfull
    have hinj' : (C.pullLabels e).IsInjective := by
      simpa [Concretization.IsInjective, C.edge_pullLabels_equiv e] using hinj
    refine ⟨I, C.pullLabels e, hfull', hinj', ?_⟩
    have h := C.evalFull_relabel_equiv hfull hinj e s C.init
    simpa [Concretization.pullLabels, Concretization.evalFull_proof_irrel _ _ hfull' hinj'] using
      h.symm.trans hC
  · rintro ⟨I, C, hfull, hinj, hC⟩
    let C' := C.pullLabels e.symm
    have hfull' : C'.IsFull := by
      simpa [C', Concretization.IsFull, C.edge_pullLabels_equiv e.symm] using hfull
    have hinj' : C'.IsInjective := by
      simpa [C', Concretization.IsInjective, C.edge_pullLabels_equiv e.symm] using hinj
    refine ⟨I, C', hfull', hinj', ?_⟩
    rw [C'.evalFull_relabel_equiv hfull' hinj' e s C'.init]
    have hpull_full : (C'.pullLabels e).IsFull := by
      simpa [Concretization.IsFull, C'.edge_pullLabels_equiv e] using hfull'
    have hhom : (C'.pullLabels e).evalFull hpull_full s C'.init = C.evalFull hfull s C.init := by
      apply Concretization.evalFull_hom (C'.pullLabels e) hpull_full C hfull id s
      · intro l _ i; simp [C', Concretization.pullLabels]
      · intro l _ i; simp [C', Concretization.pullLabels]
      · intro i
        symm
        apply C.parent_eq_of_edge hfull hinj
        have he := (C'.pullLabels e).edge_parent hpull_full i
        rwa [C'.edge_pullLabels_equiv e, C.edge_pullLabels_equiv e.symm] at he
    exact hhom.trans hC

end UniverseIndep


/-- Evaluation of a starred single character `a^{*_l}` always yields `a^n` where
`n = (C.star l i).length`. -/
theorem evalPure_star_char {I : Type*} {L : Type v} {α : Type u} (C : Concretization I L)
    (l : L) (a : α) (i : I) :
    C.evalPure (.star l (.char a)) i = some (List.replicate (C.star l i).length a) := by
  have hmap : ∀ js : List I,
      js.mapM (fun _ => (some [a] : Option (List α))) = some (List.replicate js.length [a]) := by
    intro js
    induction js with
    | nil => rfl
    | cons _ js ih => simp [List.mapM_cons, ih, List.replicate_succ]
  have hflat : ∀ n : ℕ, (List.replicate n [a]).flatten = List.replicate n a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  change ((C.star l i).mapM (fun _ => some [a])).bind (fun ws => some ws.flatten) = _
  rw [hmap, Option.bind_some, hflat]

end Papers.arxiv_2608_18007

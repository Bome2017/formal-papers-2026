module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volkan Yildiz, "Translation Monoids and
   Recursive Evaluation in Finite Binary Algebras", arXiv:2604.01486,
   https://arxiv.org/abs/2604.01486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.PiLex

import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions and Core API for Bracketing Evaluations and Translation Monoids

This module introduces the foundational objects for the formalization of Volkan Yildiz's
*Translation Monoids and Recursive Evaluation in Finite Binary Algebras* (`arXiv:2604.01486v1`):

1. Full binary bracketings `Bracketing n` on `BinaryTree Unit` with `n` leaves, Catalan cardinality
   `catalan (n - 1)`, term-operation evaluation `evalTree` / `evalBracketing` (bridged to
   `FreeMagma.lift`), lexicographic evaluation words `evalWord`, and the bracketing-evaluation
   array `bracketingEvalArray`.
2. Subterm occurrences `SubtermPos t`, one-hole contexts `OneHoleContext`, internal/external
   variable decomposition (`ExtVar`, `combineAssignment`), subterm evaluation words
   `subtermEvalWord`, restricted evaluation blocks `evalBlock`, and context maps `contextMap`.
3. Left and right translations `leftTranslation`, `rightTranslation`, the translation monoid
   `translationMonoid A`, realised context maps `realisedContextMaps A`, image rank `rank`,
   rank-bounded ideals `rankIdeal A r`, minimum rank `minRank A`, and minimum-rank layer
   `minRankIdeal A`.

## Main declarations

- `Bracketing`, `bracketingFinset`, `card_bracketingFinset`, `card_bracketing`.
- `evalTree`, `evalBracketing`, `toFreeMagma`, `evalTree_eq_freeMagma_lift`, `lexTuples`,
  `evalWord`, `bracketingEvalArray`, `length_evalWord`, `length_bracketingEvalArray`.
- `SubtermPos`, `OneHoleContext`, `ExtVar`, `combineAssignment`, `contextMap`, `subtermEvalWord`,
  `evalBlock`, `evalTree_combineAssignment`, `evalBlock_eq_map_subtermEvalWord`.
- `leftTranslation`, `rightTranslation`, `translationMonoid`, `realisedContextMaps`,
  `rank`, `rankIdeal`, `minRank`, `minRankIdeal`.

## Source correspondence

- `MonoidCatalan.tex` (`arXiv:2604.01486v1`):
  - Section 2: `Bracketing`, `evalBracketing`, `evalWord`, `bracketingEvalArray`,
    `leftTranslation`, `rightTranslation`, `translationMonoid`, `SubtermPos`, `contextMap`,
    `subtermEvalWord`.
  - Section 3: `realisedContextMaps`, `rank`, `rankIdeal`, `minRank`, `minRankIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01486

open scoped BinaryTree

/-! ### 1. Full Binary Bracketings, Term Operations, and Evaluation Words -/

/-- Full binary bracketings on `n` ordered variables, represented by `BinaryTree Unit` trees
with `n` leaves (i.e., `n - 1` internal binary operations for `n ≥ 1`). -/
abbrev Bracketing (n : ℕ) : Type :=
  { t : BinaryTree Unit // t.numLeaves = n }

/-- The finite set of all `BinaryTree Unit` trees with `n` leaves (`∅` for `n = 0`, and
`BinaryTree.treesOfNumNodesEq (n - 1)` for `n ≥ 1`). -/
@[expose] def bracketingFinset : ℕ → Finset (BinaryTree Unit)
  | 0 => ∅
  | n + 1 => BinaryTree.treesOfNumNodesEq n

theorem bracketingFinset_zero : bracketingFinset 0 = ∅ := rfl

theorem bracketingFinset_succ (n : ℕ) :
    bracketingFinset (n + 1) = BinaryTree.treesOfNumNodesEq n := rfl

@[simp]
theorem mem_bracketingFinset {n : ℕ} {t : BinaryTree Unit} :
    t ∈ bracketingFinset n ↔ t.numLeaves = n := by
  cases n with
  | zero =>
    simp [bracketingFinset_zero, (BinaryTree.numLeaves_pos t).ne']
  | succ k =>
    rw [bracketingFinset_succ, BinaryTree.mem_treesOfNumNodesEq,
      BinaryTree.numLeaves_eq_numNodes_succ]
    omega

/-- For `n ≥ 1`, `bracketingFinset n` has cardinality equal to the `(n - 1)`-st Catalan number. -/
theorem card_bracketingFinset {n : ℕ} (hn : 1 ≤ n) :
    (bracketingFinset n).card = catalan (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simpa [bracketingFinset_succ] using BinaryTree.treesOfNumNodesEq_card_eq_catalan k

/-- `Fintype` instance for full binary bracketings `Bracketing n`, scoped to
`Papers.arxiv_2604_01486`. -/
scoped instance instFintypeBracketing (n : ℕ) : Fintype (Bracketing n) :=
  Fintype.subtype (bracketingFinset n) fun _ ↦ mem_bracketingFinset

/-- For `n ≥ 1`, the cardinality of `Bracketing n` is `catalan (n - 1)`. -/
theorem card_bracketing {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Bracketing n) = catalan (n - 1) := by
  rw [Fintype.card_of_subtype (bracketingFinset n) fun _ ↦ mem_bracketingFinset]
  exact card_bracketingFinset hn

private lemma numLeaves_node (l r : BinaryTree Unit) :
    (l △ r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Evaluation of a binary tree `t` as a term operation on a magma `A` given values on
`Fin t.numLeaves`. -/
def evalTree {A : Type*} [Mul A] : (t : BinaryTree Unit) → (Fin t.numLeaves → A) → A
  | .nil, xs => xs ⟨0, by decide⟩
  | .node _ l r, xs =>
    evalTree l (fun i ↦ xs ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) *
      evalTree r (fun j ↦ xs ⟨l.numLeaves + j.1, by
        rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩)

@[simp]
theorem evalTree_nil {A : Type*} [Mul A] (xs : Fin BinaryTree.nil.numLeaves → A) :
    evalTree .nil xs = xs ⟨0, by decide⟩ := by
  conv_lhs => unfold evalTree

@[simp]
theorem evalTree_node {A : Type*} [Mul A] (l r : BinaryTree Unit)
    (xs : Fin (l △ r).numLeaves → A) :
    evalTree (l △ r) xs =
      evalTree l (fun i ↦ xs ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) *
        evalTree r (fun j ↦ xs ⟨l.numLeaves + j.1, by
          rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩) := by
  conv_lhs => unfold evalTree

/-- The `n`-ary term operation `t^A : (Fin n → A) → A` determined by a bracketing `t`. -/
def evalBracketing {A : Type*} [Mul A] {n : ℕ} (t : Bracketing n) (xs : Fin n → A) : A :=
  evalTree t.1 (xs ∘ Fin.cast t.2)

theorem evalBracketing_def {A : Type*} [Mul A] {n : ℕ} (t : Bracketing n) (xs : Fin n → A) :
    evalBracketing t xs = evalTree t.1 (xs ∘ Fin.cast t.2) := by
  unfold evalBracketing
  rfl

/-- Embedding a planar binary tree `t` into the free magma `FreeMagma (Fin t.numLeaves)` with
variables ordered left-to-right. -/
def toFreeMagma : (t : BinaryTree Unit) → FreeMagma (Fin t.numLeaves)
  | .nil => FreeMagma.of ⟨0, by decide⟩
  | .node _ l r =>
    FreeMagma.map (fun i : Fin l.numLeaves ↦
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) (toFreeMagma l) *
      FreeMagma.map (fun j : Fin r.numLeaves ↦
        ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩)
        (toFreeMagma r)

@[simp]
theorem toFreeMagma_nil : toFreeMagma .nil = FreeMagma.of ⟨0, by decide⟩ := by
  conv_lhs => unfold toFreeMagma

@[simp]
theorem toFreeMagma_node (l r : BinaryTree Unit) :
    toFreeMagma (l △ r) =
      FreeMagma.map (fun i : Fin l.numLeaves ↦
          ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) (toFreeMagma l) *
        FreeMagma.map (fun j : Fin r.numLeaves ↦
          ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩)
          (toFreeMagma r) := by
  conv_lhs => unfold toFreeMagma

private lemma freeMagma_lift_map {α β γ : Type*} [Mul γ] (f : α → β) (g : β → γ)
    (w : FreeMagma α) :
    FreeMagma.lift g (FreeMagma.map f w) = FreeMagma.lift (g ∘ f) w := by
  induction w with
  | ih1 x => simp
  | ih2 x y hx hy => simp [map_mul, hx, hy]

/-- Evaluating a binary tree matches lifting through the free magma `FreeMagma (Fin t.numLeaves)`.
-/
theorem evalTree_eq_freeMagma_lift {A : Type*} [Mul A] (t : BinaryTree Unit)
    (xs : Fin t.numLeaves → A) :
    evalTree t xs = FreeMagma.lift xs (toFreeMagma t) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    rw [evalTree_nil, toFreeMagma_nil, FreeMagma.lift_of]
  | ind l r ihl ihr =>
    simp only [evalTree_node, toFreeMagma_node, map_mul, freeMagma_lift_map]
    rw [ihl, ihr]
    rfl

/-- All tuples in `Fin n → A` listed in lexicographic order relative to `[LinearOrder A]`. -/
noncomputable def lexTuples (n : ℕ) (A : Type*) [Fintype A] [LinearOrder A] :
    List (Lex (Fin n → A)) :=
  (Finset.univ : Finset (Lex (Fin n → A))).sort (· ≤ ·)

theorem lexTuples_def (n : ℕ) (A : Type*) [Fintype A] [LinearOrder A] :
    lexTuples n A = (Finset.univ : Finset (Lex (Fin n → A))).sort (· ≤ ·) := by
  unfold lexTuples
  rfl

@[simp]
theorem length_lexTuples (n : ℕ) (A : Type*) [Fintype A] [LinearOrder A] :
    (lexTuples n A).length = (Fintype.card A) ^ n := by
  rw [lexTuples_def, Finset.length_sort, Finset.card_univ, Fintype.card_congr ofLex,
    Fintype.card_fun, Fintype.card_fin]

@[simp]
theorem mem_lexTuples {n : ℕ} {A : Type*} [Fintype A] [LinearOrder A] (x : Lex (Fin n → A)) :
    x ∈ lexTuples n A := by
  rw [lexTuples_def, Finset.mem_sort]
  exact Finset.mem_univ x

/-- The evaluation word `w_t` of a binary tree `t` over a finite linearly ordered magma `A`. -/
noncomputable def evalWord (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    (t : BinaryTree Unit) : List A :=
  (lexTuples t.numLeaves A).map (fun x ↦ evalTree t (ofLex x))

theorem evalWord_def (A : Type*) [Fintype A] [LinearOrder A] [Mul A] (t : BinaryTree Unit) :
    evalWord A t = (lexTuples t.numLeaves A).map (fun x ↦ evalTree t (ofLex x)) := by
  unfold evalWord
  rfl

@[simp]
theorem length_evalWord (A : Type*) [Fintype A] [LinearOrder A] [Mul A] (t : BinaryTree Unit) :
    (evalWord A t).length = (Fintype.card A) ^ t.numLeaves := by
  rw [evalWord_def, List.length_map, length_lexTuples]

/-- The `n`-th bracketing-evaluation array `E_n(A) = (w_t)_{t ∈ B_n}` indexed by `Bracketing n`.
-/
noncomputable def bracketingEvalArray {n : ℕ} (A : Type*) [Fintype A] [LinearOrder A] [Mul A] :
    Bracketing n → List A :=
  fun t ↦ (lexTuples n A).map (fun x ↦ evalBracketing t (ofLex x))

theorem bracketingEvalArray_def {n : ℕ} (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    (t : Bracketing n) :
    bracketingEvalArray A t = (lexTuples n A).map (fun x ↦ evalBracketing t (ofLex x)) := by
  unfold bracketingEvalArray
  rfl

@[simp]
theorem length_bracketingEvalArray {n : ℕ} (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    (t : Bracketing n) :
    (bracketingEvalArray A t).length = (Fintype.card A) ^ n := by
  rw [bracketingEvalArray_def, List.length_map, length_lexTuples]

private lemma map_lexTuples_cast {A : Type*} [Fintype A] [LinearOrder A]
    {m k : ℕ} (h : m = k) (g : (Fin m → A) → A) :
    (lexTuples k A).map (fun x : Lex (Fin k → A) ↦ g (ofLex x ∘ Fin.cast h)) =
      (lexTuples m A).map (fun x : Lex (Fin m → A) ↦ g (ofLex x)) := by
  subst h
  rfl

/-- `bracketingEvalArray A t` agrees with `evalWord A t.1`. -/
theorem bracketingEvalArray_eq_evalWord {n : ℕ} (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    (t : Bracketing n) :
    bracketingEvalArray A t = evalWord A t.1 := by
  rw [bracketingEvalArray_def, evalWord_def]
  simp_rw [evalBracketing_def]
  exact map_lexTuples_cast t.2 (evalTree t.1)

/-! ### 2. Subterm Occurrences, One-Hole Contexts, and Context Maps -/

/-- A subterm occurrence inside a binary tree `t`, represented as a path from the root of `t`
to the subtree node. -/
inductive SubtermPos : BinaryTree Unit → Type
  | here (t : BinaryTree Unit) : SubtermPos t
  | left {l r : BinaryTree Unit} : SubtermPos l → SubtermPos (l △ r)
  | right {l r : BinaryTree Unit} : SubtermPos r → SubtermPos (l △ r)
  deriving DecidableEq

namespace SubtermPos

/-- The subtree at occurrence `p`. -/
@[expose] def subterm : {t : BinaryTree Unit} → SubtermPos t → BinaryTree Unit
  | t, .here _ => t
  | _, .left p => p.subterm
  | _, .right p => p.subterm

@[simp] theorem subterm_here (t : BinaryTree Unit) : (here t).subterm = t := rfl
@[simp] theorem subterm_left {l r : BinaryTree Unit} (p : SubtermPos l) :
    (left (r := r) p).subterm = p.subterm := rfl
@[simp] theorem subterm_right {l r : BinaryTree Unit} (p : SubtermPos r) :
    (right (l := l) p).subterm = p.subterm := rfl

/-- The depth (distance to the root) of a subterm occurrence `p`. -/
@[expose] def depth : {t : BinaryTree Unit} → SubtermPos t → ℕ
  | _, .here _ => 0
  | _, .left p => p.depth + 1
  | _, .right p => p.depth + 1

@[simp] theorem depth_here (t : BinaryTree Unit) : (here t).depth = 0 := rfl
@[simp] theorem depth_left {l r : BinaryTree Unit} (p : SubtermPos l) :
    (left (r := r) p).depth = p.depth + 1 := rfl
@[simp] theorem depth_right {l r : BinaryTree Unit} (p : SubtermPos r) :
    (right (l := l) p).depth = p.depth + 1 := rfl

/-- Number of leaves of `t` strictly to the left of the subterm occurrence `p`. -/
@[expose] def leftOffset : {t : BinaryTree Unit} → SubtermPos t → ℕ
  | _, .here _ => 0
  | _, .left p => p.leftOffset
  | .node _ l _, .right p => l.numLeaves + p.leftOffset

@[simp] theorem leftOffset_here (t : BinaryTree Unit) : (here t).leftOffset = 0 := rfl
@[simp] theorem leftOffset_left {l r : BinaryTree Unit} (p : SubtermPos l) :
    (left (r := r) p).leftOffset = p.leftOffset := rfl
@[simp] theorem leftOffset_right {l r : BinaryTree Unit} (p : SubtermPos r) :
    (right (l := l) p).leftOffset = l.numLeaves + p.leftOffset := rfl

/-- The contiguous leaf span of `p` lies inside `[0, t.numLeaves)`. -/
theorem leftOffset_add_subterm_numLeaves_le :
    {t : BinaryTree Unit} → (p : SubtermPos t) →
      p.leftOffset + p.subterm.numLeaves ≤ t.numLeaves
  | t, .here _ => by simp
  | .node _ l r, .left p => by
    have h := leftOffset_add_subterm_numLeaves_le p
    simp only [leftOffset_left, subterm_left, numLeaves_node]
    omega
  | .node _ l r, .right p => by
    have h := leftOffset_add_subterm_numLeaves_le p
    simp only [leftOffset_right, subterm_right, numLeaves_node]
    omega

/-- Predicate testing whether leaf index `i : Fin t.numLeaves` is internal to `p`. -/
@[expose] def isInternal {t : BinaryTree Unit} (p : SubtermPos t) (i : Fin t.numLeaves) : Prop :=
  p.leftOffset ≤ i.1 ∧ i.1 < p.leftOffset + p.subterm.numLeaves

/-- Decidable instance for `SubtermPos.isInternal`. -/
instance instDecidableIsInternal {t : BinaryTree Unit} (p : SubtermPos t) (i : Fin t.numLeaves) :
    Decidable (p.isInternal i) :=
  inferInstanceAs (Decidable (p.leftOffset ≤ i.1 ∧ i.1 < p.leftOffset + p.subterm.numLeaves))

theorem isInternal_iff {t : BinaryTree Unit} (p : SubtermPos t) (i : Fin t.numLeaves) :
    p.isInternal i ↔ p.leftOffset ≤ i.1 ∧ i.1 < p.leftOffset + p.subterm.numLeaves := Iff.rfl

/-- The type of external variable indices of a subterm occurrence `p` inside `t`. -/
abbrev ExtVar {t : BinaryTree Unit} (p : SubtermPos t) : Type :=
  { i : Fin t.numLeaves // ¬ p.isInternal i }

/-- An external variable of `p : SubtermPos l` remains external in `left p : SubtermPos (l △ r)`. -/
theorem extVar_leftLift_aux {l r : BinaryTree Unit} (p : SubtermPos l)
    {i : Fin l.numLeaves} (hi : ¬ p.isInternal i) :
    ¬ (left (r := r) p).isInternal
      ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
  rw [isInternal_iff] at hi ⊢
  exact hi

/-- Every leaf of the right sibling `r` is external to `left p : SubtermPos (l △ r)`. -/
theorem extVar_rightLeaf_aux {l r : BinaryTree Unit} (p : SubtermPos l) (j : Fin r.numLeaves) :
    ¬ (left (r := r) p).isInternal
      ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩ := by
  have hle := leftOffset_add_subterm_numLeaves_le p
  rw [isInternal_iff]
  dsimp
  omega

/-- An external variable of `p : SubtermPos r` remains external in `right p : SubtermPos (l △ r)`.
-/
theorem extVar_rightLift_aux {l r : BinaryTree Unit} (p : SubtermPos r)
    {i : Fin r.numLeaves} (hi : ¬ p.isInternal i) :
    ¬ (right (l := l) p).isInternal
      ⟨l.numLeaves + i.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.isLt _⟩ := by
  rw [isInternal_iff] at hi ⊢
  dsimp
  omega

/-- Every leaf of the left sibling `l` is external to `right p : SubtermPos (l △ r)`. -/
theorem extVar_leftLeaf_aux {l r : BinaryTree Unit} (p : SubtermPos r) (j : Fin l.numLeaves) :
    ¬ (right (l := l) p).isInternal
      ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ := by
  rw [isInternal_iff]
  dsimp
  have hj := j.isLt
  omega

/-- Lift an external variable of `p : SubtermPos l` to `left p : SubtermPos (l △ r)`. -/
@[expose] def leftExt {l r : BinaryTree Unit} (p : SubtermPos l) (i : ExtVar p) :
    ExtVar (left (r := r) p) :=
  ⟨⟨i.1.1, Nat.lt_of_lt_of_le i.1.isLt (Nat.le_add_right _ _)⟩, extVar_leftLift_aux p i.2⟩

/-- Embed a leaf of the right sibling `r` as an external variable of `left p`. -/
@[expose] def rightSiblingExt {l r : BinaryTree Unit} (p : SubtermPos l) (j : Fin r.numLeaves) :
    ExtVar (left (r := r) p) :=
  ⟨⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩,
    extVar_rightLeaf_aux p j⟩

/-- Lift an external variable of `p : SubtermPos r` to `right p : SubtermPos (l △ r)`. -/
@[expose] def rightExt {l r : BinaryTree Unit} (p : SubtermPos r) (i : ExtVar p) :
    ExtVar (right (l := l) p) :=
  ⟨⟨l.numLeaves + i.1.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.1.isLt _⟩,
    extVar_rightLift_aux p i.2⟩

/-- Embed a leaf of the left sibling `l` as an external variable of `right p`. -/
@[expose] def leftSiblingExt {l r : BinaryTree Unit} (p : SubtermPos r) (j : Fin l.numLeaves) :
    ExtVar (right (l := l) p) :=
  ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩, extVar_leftLeaf_aux p j⟩

/-- Combine an external variable assignment on `p : SubtermPos l` and values on `r` into an
external variable assignment on `left p`. -/
def assignLeft {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos l)
    (a : ExtVar p → A) (b : Fin r.numLeaves → A) (i : ExtVar (left (r := r) p)) : A :=
  if h : i.1.1 < l.numLeaves then
    a ⟨⟨i.1.1, h⟩, fun hi ↦ i.2 (by rw [isInternal_iff] at hi ⊢; exact hi)⟩
  else
    b ⟨i.1.1 - l.numLeaves, by
      have hi : i.1.1 < l.numLeaves + r.numLeaves := i.1.isLt
      omega⟩

@[simp]
theorem assignLeft_leftExt {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos l)
    (a : ExtVar p → A) (b : Fin r.numLeaves → A) (k : ExtVar p) :
    assignLeft p a b (leftExt p k) = a k := by
  unfold assignLeft
  split_ifs with h
  · congr 1
  · exact False.elim (h k.1.isLt)

@[simp]
theorem assignLeft_rightSiblingExt {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos l)
    (a : ExtVar p → A) (b : Fin r.numLeaves → A) (j : Fin r.numLeaves) :
    assignLeft p a b (rightSiblingExt p j) = b j := by
  unfold assignLeft
  split_ifs with h
  · change l.numLeaves + j.1 < l.numLeaves at h
    omega
  · congr 1
    ext
    change (l.numLeaves + j.1) - l.numLeaves = j.1
    omega

/-- Combine an external variable assignment on `p : SubtermPos r` and values on `l` into an
external variable assignment on `right p`. -/
def assignRight {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos r)
    (a : ExtVar p → A) (b : Fin l.numLeaves → A) (i : ExtVar (right (l := l) p)) : A :=
  if h : i.1.1 < l.numLeaves then
    b ⟨i.1.1, h⟩
  else
    a ⟨⟨i.1.1 - l.numLeaves, by
        have hi : i.1.1 < l.numLeaves + r.numLeaves := i.1.isLt
        omega⟩,
      fun hi ↦ i.2 (by
        rw [isInternal_iff] at hi ⊢
        dsimp at hi ⊢
        omega)⟩

@[simp]
theorem assignRight_rightExt {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos r)
    (a : ExtVar p → A) (b : Fin l.numLeaves → A) (k : ExtVar p) :
    assignRight p a b (rightExt p k) = a k := by
  unfold assignRight
  split_ifs with h
  · change l.numLeaves + k.1.1 < l.numLeaves at h
    omega
  · congr 1
    ext
    change (l.numLeaves + k.1.1) - l.numLeaves = k.1.1
    omega

@[simp]
theorem assignRight_leftSiblingExt {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos r)
    (a : ExtVar p → A) (b : Fin l.numLeaves → A) (j : Fin l.numLeaves) :
    assignRight p a b (leftSiblingExt p j) = b j := by
  unfold assignRight
  split_ifs with h
  · rfl
  · exact False.elim (h j.isLt)

end SubtermPos

/-- Combine an external variable assignment `a` and an internal variable assignment `y` into a full
assignment on `Fin t.numLeaves`. -/
def combineAssignment {A : Type*} {t : BinaryTree Unit} (p : SubtermPos t)
    (a : SubtermPos.ExtVar p → A) (y : Fin p.subterm.numLeaves → A)
    (i : Fin t.numLeaves) : A :=
  if h : p.isInternal i then
    y ⟨i.1 - p.leftOffset, by
      have hi := (SubtermPos.isInternal_iff p i).mp h
      omega⟩
  else
    a ⟨i, h⟩

private lemma combineAssignment_of_isInternal {A : Type*} {t : BinaryTree Unit}
    (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) (y : Fin p.subterm.numLeaves → A)
    {i : Fin t.numLeaves} (hi : p.isInternal i) :
    combineAssignment p a y i =
      y ⟨i.1 - p.leftOffset, by have := (SubtermPos.isInternal_iff p i).mp hi; omega⟩ := by
  unfold combineAssignment
  simp [hi]

private lemma combineAssignment_of_not_isInternal {A : Type*} {t : BinaryTree Unit}
    (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) (y : Fin p.subterm.numLeaves → A)
    {i : Fin t.numLeaves} (hi : ¬ p.isInternal i) :
    combineAssignment p a y i = a ⟨i, hi⟩ := by
  unfold combineAssignment
  simp [hi]

/-- Combining an external assignment with `y` at the root occurrence `here t` recovers `y`. -/
theorem combineAssignment_here {A : Type*} (t : BinaryTree Unit)
    (a : SubtermPos.ExtVar (SubtermPos.here t) → A) (y : Fin t.numLeaves → A) :
    combineAssignment (SubtermPos.here t) a y = y := by
  funext i
  have hi : (SubtermPos.here t).isInternal i := by
    rw [SubtermPos.isInternal_iff]
    simp [i.isLt]
  rw [combineAssignment_of_isInternal (SubtermPos.here t) a y hi]
  congr 1

/-- On internal leaf indices `p.leftOffset + j`, `combineAssignment p a y` evaluates to `y j`. -/
theorem combineAssignment_internal {A : Type*} {t : BinaryTree Unit} (p : SubtermPos t)
    (a : SubtermPos.ExtVar p → A) (y : Fin p.subterm.numLeaves → A)
    (j : Fin p.subterm.numLeaves) :
    combineAssignment p a y ⟨p.leftOffset + j.1, Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt _) (SubtermPos.leftOffset_add_subterm_numLeaves_le p)⟩ = y j := by
  have hle : p.leftOffset + j.1 < t.numLeaves :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (SubtermPos.leftOffset_add_subterm_numLeaves_le p)
  have hi : p.isInternal ⟨p.leftOffset + j.1, hle⟩ := by
    rw [SubtermPos.isInternal_iff]
    dsimp
    omega
  rw [combineAssignment_of_isInternal p a y hi]
  congr 1
  ext
  dsimp
  omega

/-- On external variable indices `i : ExtVar p`, `combineAssignment p a y` evaluates to `a i`. -/
theorem combineAssignment_ext {A : Type*} {t : BinaryTree Unit} (p : SubtermPos t)
    (a : SubtermPos.ExtVar p → A) (y : Fin p.subterm.numLeaves → A) (i : SubtermPos.ExtVar p) :
    combineAssignment p a y i.1 = a i :=
  combineAssignment_of_not_isInternal p a y i.2

/-- The context map `κ_{t, u, a} : A → A` of a subterm occurrence `p` in `t` under external
assignment `a`. -/
def contextMap {A : Type*} [Mul A] {t : BinaryTree Unit} (p : SubtermPos t) :
    (SubtermPos.ExtVar p → A) → A → A :=
  match t, p with
  | _, .here _ => fun _ x ↦ x
  | .node _ _ r, .left p => fun a x ↦
    contextMap p (fun i ↦ a (SubtermPos.leftExt p i)) x *
      evalTree r (fun j ↦ a (SubtermPos.rightSiblingExt p j))
  | .node _ l _, .right p => fun a x ↦
    evalTree l (fun j ↦ a (SubtermPos.leftSiblingExt p j)) *
      contextMap p (fun i ↦ a (SubtermPos.rightExt p i)) x

@[simp]
theorem contextMap_here {A : Type*} [Mul A] (t : BinaryTree Unit)
    (a : SubtermPos.ExtVar (SubtermPos.here t) → A) (x : A) :
    contextMap (SubtermPos.here t) a x = x := by
  conv_lhs => unfold contextMap

@[simp]
theorem contextMap_left {A : Type*} [Mul A] (l r : BinaryTree Unit) (p : SubtermPos l)
    (a : SubtermPos.ExtVar (SubtermPos.left (r := r) p) → A) (x : A) :
    contextMap (SubtermPos.left (r := r) p) a x =
      contextMap p (fun i ↦ a (SubtermPos.leftExt p i)) x *
        evalTree r (fun j ↦ a (SubtermPos.rightSiblingExt p j)) := by
  conv_lhs => unfold contextMap

@[simp]
theorem contextMap_right {A : Type*} [Mul A] (l r : BinaryTree Unit) (p : SubtermPos r)
    (a : SubtermPos.ExtVar (SubtermPos.right (l := l) p) → A) (x : A) :
    contextMap (SubtermPos.right (l := l) p) a x =
      evalTree l (fun j ↦ a (SubtermPos.leftSiblingExt p j)) *
        contextMap p (fun i ↦ a (SubtermPos.rightExt p i)) x := by
  conv_lhs => unfold contextMap

private lemma combineAssignment_left_left {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos l)
    (a : SubtermPos.ExtVar (SubtermPos.left (r := r) p) → A) (y : Fin p.subterm.numLeaves → A)
    (i : Fin l.numLeaves) :
    combineAssignment (SubtermPos.left (r := r) p) a y
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      combineAssignment p (fun k ↦ a (SubtermPos.leftExt p k)) y i := by
  by_cases hi : p.isInternal i
  · have hi' : (SubtermPos.left (r := r) p).isInternal
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
      rw [SubtermPos.isInternal_iff] at hi ⊢
      exact hi
    rw [combineAssignment_of_isInternal _ a y hi',
      combineAssignment_of_isInternal p _ y hi]
    rfl
  · have hi' : ¬ (SubtermPos.left (r := r) p).isInternal
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ :=
      SubtermPos.extVar_leftLift_aux p hi
    rw [combineAssignment_of_not_isInternal _ a y hi',
      combineAssignment_of_not_isInternal p _ y hi]
    rfl

private lemma combineAssignment_left_right {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos l)
    (a : SubtermPos.ExtVar (SubtermPos.left (r := r) p) → A) (y : Fin p.subterm.numLeaves → A)
    (j : Fin r.numLeaves) :
    combineAssignment (SubtermPos.left (r := r) p) a y
        ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩ =
      a (SubtermPos.rightSiblingExt p j) := by
  have hi : ¬ (SubtermPos.left (r := r) p).isInternal
      ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩ :=
    SubtermPos.extVar_rightLeaf_aux p j
  exact combineAssignment_of_not_isInternal _ a y hi

private lemma combineAssignment_right_left {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos r)
    (a : SubtermPos.ExtVar (SubtermPos.right (l := l) p) → A) (y : Fin p.subterm.numLeaves → A)
    (j : Fin l.numLeaves) :
    combineAssignment (SubtermPos.right (l := l) p) a y
        ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
      a (SubtermPos.leftSiblingExt p j) := by
  have hi : ¬ (SubtermPos.right (l := l) p).isInternal
      ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ :=
    SubtermPos.extVar_leftLeaf_aux p j
  exact combineAssignment_of_not_isInternal _ a y hi

private lemma combineAssignment_right_right {A : Type*} {l r : BinaryTree Unit} (p : SubtermPos r)
    (a : SubtermPos.ExtVar (SubtermPos.right (l := l) p) → A) (y : Fin p.subterm.numLeaves → A)
    (i : Fin r.numLeaves) :
    combineAssignment (SubtermPos.right (l := l) p) a y
        ⟨l.numLeaves + i.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.isLt _⟩ =
      combineAssignment p (fun k ↦ a (SubtermPos.rightExt p k)) y i := by
  by_cases hi : p.isInternal i
  · have hi' : (SubtermPos.right (l := l) p).isInternal
        ⟨l.numLeaves + i.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.isLt _⟩ := by
      rw [SubtermPos.isInternal_iff] at hi ⊢
      dsimp
      omega
    rw [combineAssignment_of_isInternal _ a y hi',
      combineAssignment_of_isInternal p _ y hi]
    congr 1
    ext
    dsimp
    omega
  · have hi' : ¬ (SubtermPos.right (l := l) p).isInternal
        ⟨l.numLeaves + i.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.isLt _⟩ :=
      SubtermPos.extVar_rightLift_aux p hi
    rw [combineAssignment_of_not_isInternal _ a y hi',
      combineAssignment_of_not_isInternal p _ y hi]
    rfl

/-- Fundamental subterm factorization: evaluating `t` at `combineAssignment p a y` equals
applying the context map `contextMap p a` to `evalTree p.subterm y`. -/
theorem evalTree_combineAssignment {A : Type*} [Mul A] :
    {t : BinaryTree Unit} → (p : SubtermPos t) →
      (a : SubtermPos.ExtVar p → A) → (y : Fin p.subterm.numLeaves → A) →
      evalTree t (combineAssignment p a y) = contextMap p a (evalTree p.subterm y)
  | t, .here _, a, y => by
    simpa only [SubtermPos.subterm_here, contextMap_here] using
      congrArg (evalTree t) (combineAssignment_here t a y)
  | .node _ l r, .left p, a, y => by
    rw [evalTree_node, contextMap_left]
    have hl : (fun i : Fin l.numLeaves ↦
          combineAssignment (SubtermPos.left (r := r) p) a y
            ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
        combineAssignment p (fun k ↦ a (SubtermPos.leftExt p k)) y :=
      funext (combineAssignment_left_left p a y)
    have hr : (fun j : Fin r.numLeaves ↦
          combineAssignment (SubtermPos.left (r := r) p) a y
            ⟨l.numLeaves + j.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left j.isLt _⟩) =
        fun j ↦ a (SubtermPos.rightSiblingExt p j) :=
      funext (combineAssignment_left_right p a y)
    have ih := evalTree_combineAssignment p (fun k ↦ a (SubtermPos.leftExt p k)) y
    rw [hl, hr, ih]
    rfl
  | .node _ l r, .right p, a, y => by
    rw [evalTree_node, contextMap_right]
    have hl : (fun j : Fin l.numLeaves ↦
          combineAssignment (SubtermPos.right (l := l) p) a y
            ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        fun j ↦ a (SubtermPos.leftSiblingExt p j) :=
      funext (combineAssignment_right_left p a y)
    have hr : (fun i : Fin r.numLeaves ↦
          combineAssignment (SubtermPos.right (l := l) p) a y
            ⟨l.numLeaves + i.1, by rw [numLeaves_node]; exact Nat.add_lt_add_left i.isLt _⟩) =
        combineAssignment p (fun k ↦ a (SubtermPos.rightExt p k)) y :=
      funext (combineAssignment_right_right p a y)
    have ih := evalTree_combineAssignment p (fun k ↦ a (SubtermPos.rightExt p k)) y
    rw [hl, hr, ih]
    rfl

/-- One-hole contexts used to construct bracketing witnesses for elements of `T(A)`. -/
inductive OneHoleContext : Type
  | hole : OneHoleContext
  | leftMul (s : BinaryTree Unit) (ctx : OneHoleContext) : OneHoleContext
  | rightMul (ctx : OneHoleContext) (s : BinaryTree Unit) : OneHoleContext
  deriving DecidableEq

namespace OneHoleContext

/-- Fill the hole in a one-hole context `ctx` with a subtree `u`. -/
@[expose] def fill : OneHoleContext → BinaryTree Unit → BinaryTree Unit
  | .hole, u => u
  | .leftMul s ctx, u => s △ (ctx.fill u)
  | .rightMul ctx s, u => (ctx.fill u) △ s

@[simp] theorem fill_hole (u : BinaryTree Unit) : hole.fill u = u := rfl
@[simp] theorem fill_leftMul (s : BinaryTree Unit) (ctx : OneHoleContext) (u : BinaryTree Unit) :
    (leftMul s ctx).fill u = s △ (ctx.fill u) := rfl
@[simp] theorem fill_rightMul (ctx : OneHoleContext) (s u : BinaryTree Unit) :
    (rightMul ctx s).fill u = (ctx.fill u) △ s := rfl

/-- The depth of the hole inside `ctx`. -/
@[expose] def depth : OneHoleContext → ℕ
  | .hole => 0
  | .leftMul _ ctx => ctx.depth + 1
  | .rightMul ctx _ => ctx.depth + 1

@[simp] theorem depth_hole : hole.depth = 0 := rfl
@[simp] theorem depth_leftMul (s : BinaryTree Unit) (ctx : OneHoleContext) :
    (leftMul s ctx).depth = ctx.depth + 1 := rfl
@[simp] theorem depth_rightMul (ctx : OneHoleContext) (s : BinaryTree Unit) :
    (rightMul ctx s).depth = ctx.depth + 1 := rfl

/-- The canonical subterm occurrence of `u` inside `ctx.fill u`. -/
@[expose] def toSubtermPos :
    (ctx : OneHoleContext) → (u : BinaryTree Unit) → SubtermPos (ctx.fill u)
  | .hole, u => SubtermPos.here u
  | .leftMul s ctx, u => SubtermPos.right (l := s) (ctx.toSubtermPos u)
  | .rightMul ctx s, u => SubtermPos.left (r := s) (ctx.toSubtermPos u)

@[simp]
theorem subterm_toSubtermPos (ctx : OneHoleContext) (u : BinaryTree Unit) :
    (ctx.toSubtermPos u).subterm = u := by
  induction ctx with
  | hole => rfl
  | leftMul s ctx ih => simpa [toSubtermPos] using ih
  | rightMul ctx s ih => simpa [toSubtermPos] using ih

@[simp]
theorem depth_toSubtermPos (ctx : OneHoleContext) (u : BinaryTree Unit) :
    (ctx.toSubtermPos u).depth = ctx.depth := by
  induction ctx with
  | hole => rfl
  | leftMul s ctx ih => simpa [toSubtermPos] using ih
  | rightMul ctx s ih => simpa [toSubtermPos] using ih

end OneHoleContext

/-- The evaluation word `w_u` of a subterm occurrence `p`, obtained by relabeling its internal
variables left-to-right as `x_1, …, x_k`. -/
noncomputable def subtermEvalWord (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) : List A :=
  evalWord A p.subterm

theorem subtermEvalWord_def (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) :
    subtermEvalWord A p = evalWord A p.subterm := by
  unfold subtermEvalWord
  rfl

/-- The block of `w_t` obtained by fixing all external variables of `p` to `a` and letting the
internal variables vary over `A^k` in lexicographic order. -/
noncomputable def evalBlock (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) : List A :=
  (lexTuples p.subterm.numLeaves A).map (fun y ↦ evalTree t (combineAssignment p a (ofLex y)))

theorem evalBlock_def (A : Type*) [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) :
    evalBlock A p a =
      (lexTuples p.subterm.numLeaves A).map
        (fun y ↦ evalTree t (combineAssignment p a (ofLex y))) := by
  unfold evalBlock
  rfl

private lemma combineAssignment_strictMono {A : Type*} [LinearOrder A] {t : BinaryTree Unit}
    (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) :
    StrictMono (fun y : Lex (Fin p.subterm.numLeaves → A) ↦
      toLex (combineAssignment p a (ofLex y))) := by
  rintro y₁ y₂ ⟨k, hlt, hk⟩
  refine ⟨⟨p.leftOffset + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _)
      (SubtermPos.leftOffset_add_subterm_numLeaves_le p)⟩, fun j hj ↦ ?_, ?_⟩
  · change combineAssignment p a (ofLex y₁) j = combineAssignment p a (ofLex y₂) j
    by_cases hjInt : p.isInternal j
    · have hjLo := (SubtermPos.isInternal_iff p j).mp hjInt
      have hjLt : (⟨j.1 - p.leftOffset, by omega⟩ : Fin p.subterm.numLeaves) < k := by
        change j.1 - p.leftOffset < k.1
        have hval : j.1 < p.leftOffset + k.1 := hj
        omega
      rw [combineAssignment_of_isInternal p a (ofLex y₁) hjInt,
        combineAssignment_of_isInternal p a (ofLex y₂) hjInt]
      exact hlt _ hjLt
    · rw [combineAssignment_ext p a (ofLex y₁) ⟨j, hjInt⟩,
        combineAssignment_ext p a (ofLex y₂) ⟨j, hjInt⟩]
  · change combineAssignment p a (ofLex y₁) _ < combineAssignment p a (ofLex y₂) _
    rw [combineAssignment_internal, combineAssignment_internal]
    exact hk

/-- The sorted fiber of `A^n` obtained by fixing external variables to `a` embeds strictly
monotonically via `combineAssignment`, identifying `evalBlock A p a` with the corresponding
lexicographic slice of `evalWord A t`. -/
theorem evalBlock_eq_fiber_sort {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) :
    evalBlock A p a =
      (((Finset.univ : Finset (Lex (Fin t.numLeaves → A))).filter
          (fun x : Lex (Fin t.numLeaves → A) ↦
            ∀ i : SubtermPos.ExtVar p, ofLex x i.1 = a i)).sort (· ≤ ·)).map
        (fun x ↦ evalTree t (ofLex x)) := by
  classical
  let emb : Lex (Fin p.subterm.numLeaves → A) ↪ Lex (Fin t.numLeaves → A) :=
    ⟨fun y ↦ toLex (combineAssignment p a (ofLex y)), (combineAssignment_strictMono p a).injective⟩
  have hmap : (Finset.univ : Finset (Lex (Fin p.subterm.numLeaves → A))).map emb =
      (Finset.univ : Finset (Lex (Fin t.numLeaves → A))).filter
        (fun x : Lex (Fin t.numLeaves → A) ↦
          ∀ i : SubtermPos.ExtVar p, ofLex x i.1 = a i) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      Function.Embedding.coeFn_mk, emb]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact combineAssignment_ext p a (ofLex y) i
    · intro hx
      refine ⟨toLex (fun j ↦ ofLex x ⟨p.leftOffset + j.1, Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left j.isLt _) (SubtermPos.leftOffset_add_subterm_numLeaves_le p)⟩), ?_⟩
      apply ofLex_inj.mp
      funext i
      by_cases hi : p.isInternal i
      · have hiLo := (SubtermPos.isInternal_iff p i).mp hi
        rw [ofLex_toLex, combineAssignment_of_isInternal p a _ hi, ofLex_toLex]
        exact congrArg (ofLex x) (Fin.ext (by dsimp; omega))
      · rw [ofLex_toLex, combineAssignment_ext p a _ ⟨i, hi⟩]
        exact (hx ⟨i, hi⟩).symm
  have hsort :
      (lexTuples p.subterm.numLeaves A).map emb =
        ((Finset.univ : Finset (Lex (Fin t.numLeaves → A))).filter
          (fun x : Lex (Fin t.numLeaves → A) ↦
            ∀ i : SubtermPos.ExtVar p, ofLex x i.1 = a i)).sort (· ≤ ·) := by
    rw [lexTuples_def, ← hmap]
    exact ((combineAssignment_strictMono p a).strictMonoOn
      (s := (Finset.univ : Finset (Lex (Fin p.subterm.numLeaves → A))))).map_finsetSort emb _
  rw [evalBlock_def, ← hsort, List.map_map]
  rfl

/-- Every block of `w_t` obtained by fixing external variables to `a` equals the coordinatewise
action of `contextMap p a` on `w_u`. -/
theorem evalBlock_eq_map_subtermEvalWord {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    {t : BinaryTree Unit} (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) :
    evalBlock A p a = (subtermEvalWord A p).map (contextMap p a) := by
  rw [evalBlock_def, subtermEvalWord_def, evalWord_def, List.map_map]
  apply List.map_congr_left
  intro y _
  exact evalTree_combineAssignment p a (ofLex y)

/-! ### 3. Translation Monoid, Realised Context Maps, Rank, and Rank Ideals -/

/-- Left translation `L_a(x) = a * x` on a magma `A`. -/
def leftTranslation {A : Type*} [Mul A] (a : A) : Function.End A :=
  fun x ↦ a * x

@[simp]
theorem leftTranslation_apply {A : Type*} [Mul A] (a x : A) :
    (leftTranslation a : A → A) x = a * x := by
  unfold leftTranslation
  rfl

/-- Right translation `R_a(x) = x * a` on a magma `A`. -/
def rightTranslation {A : Type*} [Mul A] (a : A) : Function.End A :=
  fun x ↦ x * a

@[simp]
theorem rightTranslation_apply {A : Type*} [Mul A] (a x : A) :
    (rightTranslation a : A → A) x = x * a := by
  unfold rightTranslation
  rfl

/-- The translation monoid `T(A) = ⟨L_a, R_a : a ∈ A⟩ ≤ A^A` of a magma `A`. -/
def translationMonoid (A : Type*) [Mul A] : Submonoid (Function.End A) :=
  Submonoid.closure (Set.range leftTranslation ∪ Set.range rightTranslation)

theorem translationMonoid_def (A : Type*) [Mul A] :
    translationMonoid A =
      Submonoid.closure (Set.range leftTranslation ∪ Set.range rightTranslation) := by
  unfold translationMonoid
  rfl

/-- Every left translation `leftTranslation a` belongs to `translationMonoid A`. -/
theorem leftTranslation_mem_translationMonoid {A : Type*} [Mul A] (a : A) :
    leftTranslation a ∈ translationMonoid A := by
  rw [translationMonoid_def]
  exact Submonoid.subset_closure (Or.inl ⟨a, rfl⟩)

/-- Every right translation `rightTranslation a` belongs to `translationMonoid A`. -/
theorem rightTranslation_mem_translationMonoid {A : Type*} [Mul A] (a : A) :
    rightTranslation a ∈ translationMonoid A := by
  rw [translationMonoid_def]
  exact Submonoid.subset_closure (Or.inr ⟨a, rfl⟩)

@[simp]
theorem translationMonoid_mul_apply {A : Type*} [Mul A] (f g : translationMonoid A) (x : A) :
    ((f * g : translationMonoid A).1 : A → A) x = (f.1 : A → A) ((g.1 : A → A) x) := rfl

@[simp]
theorem translationMonoid_one_apply {A : Type*} [Mul A] (x : A) :
    ((1 : translationMonoid A).1 : A → A) x = x := rfl

/-- The set `C(A)` of all unary maps `A → A` realised as subterm context maps `κ_{t, u, a}`. -/
def realisedContextMaps (A : Type*) [Mul A] : Set (Function.End A) :=
  { f | ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A), f = contextMap p a }

theorem mem_realisedContextMaps_iff {A : Type*} [Mul A] {f : Function.End A} :
    f ∈ realisedContextMaps A ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
        (a : SubtermPos.ExtVar p → A), f = contextMap p a := by
  unfold realisedContextMaps
  exact Iff.rfl

/-- View an endomorphism `f : Function.End A` explicitly as a function `A → A`. -/
@[expose] def endToFun {A : Type*} (f : Function.End A) : A → A := f

theorem endToFun_apply {A : Type*} (f : Function.End A) (x : A) : endToFun f x = f x := rfl

@[simp]
theorem endToFun_one {A : Type*} : endToFun (1 : Function.End A) = id := rfl

@[simp]
theorem endToFun_mul {A : Type*} (f g : Function.End A) :
    endToFun (f * g) = endToFun f ∘ endToFun g := rfl

/-- The rank `ρ(f) = |f(A)|` of an endomorphism `f : Function.End A` on a finite type `A`. -/
noncomputable def rank {A : Type*} [Fintype A] (f : Function.End A) : ℕ := by
  classical
  exact (Finset.univ.image (endToFun f)).card

/-- The rank `rank f` equals the `Finset.image` cardinality under any `[DecidableEq A]` instance. -/
theorem rank_eq_card_image {A : Type*} [Fintype A] [DecidableEq A] (f : Function.End A) :
    rank f = (Finset.univ.image (endToFun f)).card := by
  classical
  unfold rank
  congr 1
  apply Finset.ext
  intro y
  simp

/-- The rank `rank f` equals `Nat.card (Set.range (endToFun f))`. -/
theorem rank_eq_card_range {A : Type*} [Fintype A] (f : Function.End A) :
    rank f = Nat.card (Set.range (endToFun f)) := by
  classical
  unfold rank
  have hset : Set.range (endToFun f) = ↑(Finset.univ.image (endToFun f)) := by
    ext y
    simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For `1 ≤ r ≤ |A|` (or any `r : ℕ`), the rank layer `I_r = {f ∈ T(A) : ρ(f) ≤ r}`. -/
noncomputable def rankIdeal (A : Type*) [Fintype A] [Mul A] (r : ℕ) :
    Set (translationMonoid A) :=
  { f | rank f.1 ≤ r }

@[simp]
theorem mem_rankIdeal_iff {A : Type*} [Fintype A] [Mul A] {r : ℕ}
    {f : translationMonoid A} :
    f ∈ rankIdeal A r ↔ rank f.1 ≤ r := by
  unfold rankIdeal
  exact Iff.rfl

/-- `Fintype` instance on `translationMonoid A` inherited from `Function.End A` when `A` is
finite. -/
noncomputable instance instFintypeTranslationMonoid {A : Type*} [Fintype A] [Mul A] :
    Fintype (translationMonoid A) := by
  classical
  let _ : Fintype (Function.End A) := inferInstanceAs (Fintype (A → A))
  exact Subtype.fintype (· ∈ translationMonoid A)

private noncomputable def rankFinset (A : Type*) [Fintype A] [Mul A] : Finset ℕ :=
  Finset.univ.image (fun f : translationMonoid A ↦ rank f.1)

private lemma rankFinset_nonempty (A : Type*) [Fintype A] [Mul A] :
    (rankFinset A).Nonempty :=
  ⟨rank (1 : translationMonoid A).1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩

/-- The minimum rank `r_min = min { ρ(h) : h ∈ T(A) }` achieved in `T(A)`. -/
noncomputable def minRank (A : Type*) [Fintype A] [Mul A] : ℕ :=
  (rankFinset A).min' (rankFinset_nonempty A)

/-- Every element `f ∈ T(A)` satisfies `minRank A ≤ rank f.1`. -/
theorem minRank_le {A : Type*} [Fintype A] [Mul A] (f : translationMonoid A) :
    minRank A ≤ rank f.1 := by
  unfold minRank
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)

/-- There exists an element `f ∈ T(A)` attaining `minRank A`. -/
theorem exists_rank_eq_minRank (A : Type*) [Fintype A] [Mul A] :
    ∃ f : translationMonoid A, rank f.1 = minRank A := by
  unfold minRank
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (Finset.min'_mem _ (rankFinset_nonempty A))
  exact ⟨f, hf⟩

/-- The minimum-rank layer `K(T(A)) = { f ∈ T(A) : ρ(f) = r_min }`. -/
noncomputable def minRankIdeal (A : Type*) [Fintype A] [Mul A] :
    Set (translationMonoid A) :=
  { f | rank f.1 = minRank A }

@[simp]
theorem mem_minRankIdeal_iff {A : Type*} [Fintype A] [Mul A] {f : translationMonoid A} :
    f ∈ minRankIdeal A ↔ rank f.1 = minRank A := by
  unfold minRankIdeal
  exact Iff.rfl

end Papers.arxiv_2604_01486

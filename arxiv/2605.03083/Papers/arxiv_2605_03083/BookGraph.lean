module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.SquareBook
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2605_03083.Whiskering

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Sieving Phenomenon for Independent Sets of Book Graphs

This module formalizes in Lean under standard Lean axioms the book-graph cyclic sieving results of
White (`arXiv:2605.03083v1`, Section 4, lines 801–860):

1. **Canonical book graph carrier and group action (`BookSign`, `bookGraph`)**: models the sheet
   sign $\{+1, -1\}$ via `BookSign` equipped with the trivial group action so that any group `C`
   acting on `Fin n` acts on `Option (Fin n) × BookSign` by fixing the two spine vertices
   `(none, .pos)` and `(none, .neg)` and rotating each page `(some i, s) ↦ (some (g • i), s)`
   without action diamonds when `n = 2`. Defines `bookGraph n` by comapping the canonical carrier
   `SimpleGraph.squareBookGraph n`, constructs `bookGraphIsoSquareBook n` and the coordinate
   isomorphism `bookGraphIsoFinProd n` onto `Fin (n + 1) × BookSign`, and proves
   `(bookGraph n).IsIsometricAction C`.
2. **Closed-neighborhood and spine deletion decompositions**: constructs `C`-equivariant graph
   isomorphisms identifying `SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, .pos)` and
   `SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, .neg)` (as well as the second-step
   closed neighborhood deletion inside `SimpleGraph.deleteVertex (bookGraph n) (none, .pos)`) with
   `(⊥ : SimpleGraph (Fin n))`, and identifying the two-spine vertex deletion with
   `(⊥ : SimpleGraph (Fin n)).coronaK1`.
3. **Cyclic sieving for book graphs and $q = 1$ independent-set counts**: proves Proposition 14
   (`exhibitsCSP_bookGraph`), its cyclic-rotation specialization `exhibitsCSP_bookGraph_zmod`, the
   $k = 0$ base case `exhibitsCSP_bookGraph_zero`, and the closed-form independent-set cardinality
   formulas `natCard_bookGraph_indepSetSet_eq_squareBookGraph`, `natCard_bookGraph_indepSetSet`,
   and `natCard_squareBookGraph_indepSetSet`.
4. **Worked four-page book example ($n = 4, k = 3$)**: defines `bookFourThreePoly`, proves
   `bookFourThreePoly = bookGraphCSPPoly 4 3`, evaluates it at $-1$, $i$, $-i$, and $1$, and
   derives `ExhibitsCSP ↥((bookGraph 4).indepSetSet 3) (Multiplicative (ZMod 4)) bookFourThreePoly`.

## Main declarations

* **Sheet sign and book graph carrier**: `Papers.arxiv_2605_03083.BookSign`,
  `Papers.arxiv_2605_03083.BookSign.flip`, `Papers.arxiv_2605_03083.BookSign.equivFinTwo`,
  `Papers.arxiv_2605_03083.bookGraph`, `Papers.arxiv_2605_03083.bookGraphIsoSquareBook`,
  `Papers.arxiv_2605_03083.finBookGraph`, `Papers.arxiv_2605_03083.bookGraphIsoFinProd`,
  `Papers.arxiv_2605_03083.instIsIsometricActionBookGraph`.
* **Spine deletion decompositions**:
  `Papers.arxiv_2605_03083.deleteClosedNeighborhoodBookGraphIso`,
  `Papers.arxiv_2605_03083.deleteClosedNeighborhood_bookGraph_pos_iso`,
  `Papers.arxiv_2605_03083.deleteClosedNeighborhood_bookGraph_neg_iso`,
  `Papers.arxiv_2605_03083.bookSpineNeg`,
  `Papers.arxiv_2605_03083.deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso`,
  `Papers.arxiv_2605_03083.deleteTwoSpine_bookGraph_iso`.
* **Book graph cyclic sieving and counting**:
  `Papers.arxiv_2605_03083.bookGraphCSPPoly`, `Papers.arxiv_2605_03083.exhibitsCSP_bookGraph`,
  `Papers.arxiv_2605_03083.exhibitsCSP_bookGraph_zmod`,
  `Papers.arxiv_2605_03083.exhibitsCSP_bookGraph_zero`,
  `Papers.arxiv_2605_03083.natCard_bookGraph_indepSetSet_eq_squareBookGraph`,
  `Papers.arxiv_2605_03083.natCard_bookGraph_indepSetSet`,
  `Papers.arxiv_2605_03083.natCard_squareBookGraph_indepSetSet`.
* **Four-page book example ($n = 4, k = 3$)**:
  `Papers.arxiv_2605_03083.bookFourThreePoly`,
  `Papers.arxiv_2605_03083.bookFourThreePoly_eq_bookGraphCSPPoly`,
  `Papers.arxiv_2605_03083.eval_bookFourThreePoly_neg_one`,
  `Papers.arxiv_2605_03083.eval_bookFourThreePoly_I`,
  `Papers.arxiv_2605_03083.eval_bookFourThreePoly_neg_I`,
  `Papers.arxiv_2605_03083.eval_bookFourThreePoly_one`,
  `Papers.arxiv_2605_03083.exhibitsCSP_bookGraph_four_three`.

## Source correspondence

Corresponds to `arxiv.tex`:

* Section 4, lines 801–804 and Figure `\ref{fig:book}` (lines 815–860, book graph $B_n$ and
  induced action of a freely acting group): `BookSign`, `bookGraph`, `bookGraphIsoSquareBook`,
  `finBookGraph`, `bookGraphIsoFinProd`, `instIsIsometricActionBookGraph`.
* Section 4, line 805 (isomorphisms $B_n \setminus N[(n, \pm 1)] \cong C_n^0$ and
  $B_n \setminus \{(n, 1), (n, -1)\} \cong w(C_n^0)$):
  `deleteClosedNeighborhood_bookGraph_pos_iso`, `deleteClosedNeighborhood_bookGraph_neg_iso`,
  `deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso`, `deleteTwoSpine_bookGraph_iso`.
* Section 4, lines 806–808 (Proposition 14, CSP for $\mathcal{I}_k(B_n)$):
  `bookGraphCSPPoly`, `exhibitsCSP_bookGraph`, `exhibitsCSP_bookGraph_zmod`,
  `natCard_bookGraph_indepSetSet`.
* Section 4, lines 810–813 (Example 15, $B_4$ at $k = 3$): `bookFourThreePoly`,
  `bookFourThreePoly_eq_bookGraphCSPPoly`, `eval_bookFourThreePoly_neg_one`,
  `eval_bookFourThreePoly_I`, `eval_bookFourThreePoly_neg_I`, `eval_bookFourThreePoly_one`,
  `exhibitsCSP_bookGraph_four_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Sheet Sign, Book Graph Carrier & Canonical Graph Isomorphisms -/

/-- Sign coordinate $\{+1, -1\}$ indexing the two sheets of a book graph $B_n$. -/
inductive BookSign : Type
  /-- Positive sheet sign $+1$. -/
  | pos
  /-- Negative sheet sign $-1$. -/
  | neg

/-- Decidable equality on `BookSign`. -/
instance instDecidableEqBookSign : DecidableEq BookSign
  | .pos, .pos => isTrue rfl
  | .pos, .neg => isFalse BookSign.noConfusion
  | .neg, .pos => isFalse BookSign.noConfusion
  | .neg, .neg => isTrue rfl

/-- Sign negation $j \mapsto -j$ swapping `.pos` and `.neg`. -/
def BookSign.flip : BookSign → BookSign
  | .pos => .neg
  | .neg => .pos

@[simp, grind =] lemma BookSign.flip_pos : BookSign.pos.flip = .neg := by rfl
@[simp, grind =] lemma BookSign.flip_neg : BookSign.neg.flip = .pos := by rfl
@[simp, grind =] lemma BookSign.flip_flip (s : BookSign) : s.flip.flip = s := by cases s <;> rfl

lemma BookSign.flip_ne_self (s : BookSign) : s.flip ≠ s := by cases s <;> simp

/-- Canonical bijection between `BookSign` and `Fin 2` sending `.pos ↦ 0` and `.neg ↦ 1`. -/
def BookSign.equivFinTwo : BookSign ≃ Fin 2 where
  toFun | .pos => 0 | .neg => 1
  invFun i := if i = 0 then .pos else .neg
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] lemma BookSign.equivFinTwo_pos : BookSign.equivFinTwo .pos = 0 := by rfl
@[simp, grind =] lemma BookSign.equivFinTwo_neg : BookSign.equivFinTwo .neg = 1 := by rfl
@[simp, grind =] lemma BookSign.equivFinTwo_symm_zero : BookSign.equivFinTwo.symm 0 = .pos := by rfl
@[simp, grind =] lemma BookSign.equivFinTwo_symm_one : BookSign.equivFinTwo.symm 1 = .neg := by rfl

/-- Finite enumeration of `BookSign` via `BookSign.equivFinTwo`. -/
instance instFintypeBookSign : Fintype BookSign :=
  Fintype.ofEquiv (Fin 2) BookSign.equivFinTwo.symm

@[simp]
lemma card_bookSign : Fintype.card BookSign = 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

/-- Trivial scalar multiplication of any type `C` on the sheet sign `BookSign`, ensuring that
groups acting on `Fin n` fix the sign coordinate even when `n = 2`. -/
instance instSMulBookSign (C : Type*) : SMul C BookSign where
  smul _ s := s

@[simp, grind =]
lemma smul_bookSign {C : Type*} (g : C) (s : BookSign) : g • s = s := by rfl

/-- Trivial `MulAction` of any monoid `C` on `BookSign`. -/
instance instMulActionBookSign (C : Type*) [Monoid C] : MulAction C BookSign where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Vertex equivalence between `Option (Fin n) × BookSign` and the vertex type
`Option (Fin n) × Fin 2` of `SimpleGraph.squareBookGraph n`. -/
def bookVertEquivSquareBook (n : ℕ) : Option (Fin n) × BookSign ≃ Option (Fin n) × Fin 2 :=
  (Equiv.refl (Option (Fin n))).prodCongr BookSign.equivFinTwo

@[simp, grind =]
lemma bookVertEquivSquareBook_apply (n : ℕ) (o : Option (Fin n)) (s : BookSign) :
    bookVertEquivSquareBook n (o, s) = (o, BookSign.equivFinTwo s) := by rfl

@[simp, grind =]
lemma bookVertEquivSquareBook_symm_apply (n : ℕ) (o : Option (Fin n)) (b : Fin 2) :
    (bookVertEquivSquareBook n).symm (o, b) = (o, BookSign.equivFinTwo.symm b) := by rfl

/-- The book graph $B_n$ on `Option (Fin n) × BookSign`, defined as the pullback of the canonical
carrier `SimpleGraph.squareBookGraph n` along `bookVertEquivSquareBook n`. Here `(none, s)` are the
two spine vertices $(n, \pm 1)$ and `(some i, s)` are the page vertices $(i, \pm 1)$ for
$i \in [0, n - 1]$. -/
def bookGraph (n : ℕ) : SimpleGraph (Option (Fin n) × BookSign) :=
  (SimpleGraph.squareBookGraph n).comap (bookVertEquivSquareBook n)

/-- Explicit unfolding of `bookGraph`. -/
lemma bookGraph_def (n : ℕ) :
    bookGraph n = (SimpleGraph.squareBookGraph n).comap (bookVertEquivSquareBook n) := by rfl

/-- Decidable adjacency on `bookGraph n`. -/
instance instDecidableRelBookGraphAdj (n : ℕ) : DecidableRel (bookGraph n).Adj := by
  rw [bookGraph_def]; infer_instance

/-- Canonical graph isomorphism between `bookGraph n` and `SimpleGraph.squareBookGraph n`. -/
def bookGraphIsoSquareBook (n : ℕ) : bookGraph n ≃g SimpleGraph.squareBookGraph n where
  toEquiv := bookVertEquivSquareBook n
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma bookGraphIsoSquareBook_apply (n : ℕ) (v : Option (Fin n) × BookSign) :
    bookGraphIsoSquareBook n v = bookVertEquivSquareBook n v := by rfl

@[simp, grind =]
lemma bookGraphIsoSquareBook_symm_apply (n : ℕ) (w : Option (Fin n) × Fin 2) :
    (bookGraphIsoSquareBook n).symm w = (bookVertEquivSquareBook n).symm w := by rfl

/-- General adjacency characterization in `bookGraph n`. -/
theorem bookGraph_adj {n : ℕ} {x y : Option (Fin n) × BookSign} :
    (bookGraph n).Adj x y ↔
      (x.1 ≠ y.1 ∧ (x.1 = none ∨ y.1 = none) ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  rcases x with ⟨o₁, s₁⟩; rcases y with ⟨o₂, s₂⟩
  change (SimpleGraph.squareBookGraph n).Adj (o₁, BookSign.equivFinTwo s₁)
    (o₂, BookSign.equivFinTwo s₂) ↔ _
  rw [SimpleGraph.squareBookGraph_adj]
  simp [BookSign.equivFinTwo.injective.eq_iff]

/-- Spine adjacency in `bookGraph n`: `(none, s₁) ~ (none, s₂) ↔ s₁ ≠ s₂`. -/
@[simp, grind =]
theorem bookGraph_adj_spine {n : ℕ} {s₁ s₂ : BookSign} :
    (bookGraph n).Adj (none, s₁) (none, s₂) ↔ s₁ ≠ s₂ := by
  change (SimpleGraph.squareBookGraph n).Adj (none, BookSign.equivFinTwo s₁)
    (none, BookSign.equivFinTwo s₂) ↔ _
  rw [SimpleGraph.squareBookGraph_adj_spine, ne_eq, BookSign.equivFinTwo.injective.eq_iff]

/-- Page-rung adjacency in `bookGraph n`: `(some i, s₁) ~ (some j, s₂) ↔ i = j ∧ s₁ ≠ s₂`. -/
@[simp, grind =]
theorem bookGraph_adj_page {n : ℕ} {i j : Fin n} {s₁ s₂ : BookSign} :
    (bookGraph n).Adj (some i, s₁) (some j, s₂) ↔ i = j ∧ s₁ ≠ s₂ := by
  change (SimpleGraph.squareBookGraph n).Adj (some i, BookSign.equivFinTwo s₁)
    (some j, BookSign.equivFinTwo s₂) ↔ _
  rw [SimpleGraph.squareBookGraph_adj_page, ne_eq, BookSign.equivFinTwo.injective.eq_iff]

/-- Spine-to-page adjacency in `bookGraph n`: `(none, s₁) ~ (some i, s₂) ↔ s₁ = s₂`. -/
@[simp, grind =]
theorem bookGraph_adj_side {n : ℕ} {i : Fin n} {s₁ s₂ : BookSign} :
    (bookGraph n).Adj (none, s₁) (some i, s₂) ↔ s₁ = s₂ := by
  change (SimpleGraph.squareBookGraph n).Adj (none, BookSign.equivFinTwo s₁)
    (some i, BookSign.equivFinTwo s₂) ↔ _
  rw [SimpleGraph.squareBookGraph_adj_side, BookSign.equivFinTwo.injective.eq_iff]

/-- Page-to-spine adjacency in `bookGraph n`: `(some i, s₁) ~ (none, s₂) ↔ s₁ = s₂`. -/
@[simp, grind =]
theorem bookGraph_adj_side_symm {n : ℕ} {i : Fin n} {s₁ s₂ : BookSign} :
    (bookGraph n).Adj (some i, s₁) (none, s₂) ↔ s₁ = s₂ := by
  change (SimpleGraph.squareBookGraph n).Adj (some i, BookSign.equivFinTwo s₁)
    (none, BookSign.equivFinTwo s₂) ↔ _
  rw [SimpleGraph.squareBookGraph_adj_side_symm, BookSign.equivFinTwo.injective.eq_iff]

/-- Number of vertices of `bookGraph n`. -/
theorem card_bookGraph_verts (n : ℕ) :
    Fintype.card (Option (Fin n) × BookSign) = 2 * n + 2 := by
  rw [Fintype.card_congr (bookVertEquivSquareBook n), SimpleGraph.card_squareBookGraph_verts]

/-- Vertex bijection between `Option (Fin n) × BookSign` and `[0, n] × {+1, -1}` represented as
`Fin (n + 1) × BookSign`, sending `some i ↦ i.castSucc` and `none ↦ Fin.last n`. -/
def bookVertEquivFinProd (n : ℕ) : Option (Fin n) × BookSign ≃ Fin (n + 1) × BookSign :=
  finSuccEquivLast.symm.prodCongr (Equiv.refl BookSign)

@[simp, grind =]
lemma bookVertEquivFinProd_none (n : ℕ) (s : BookSign) :
    bookVertEquivFinProd n (none, s) = (Fin.last n, s) := by simp [bookVertEquivFinProd]

@[simp, grind =]
lemma bookVertEquivFinProd_some (n : ℕ) (i : Fin n) (s : BookSign) :
    bookVertEquivFinProd n (some i, s) = (i.castSucc, s) := by simp [bookVertEquivFinProd]

/-- Coordinate model of the book graph $B_n$ directly on `Fin (n + 1) × BookSign`
($[0, n] \times \{+1, -1\}$), with spine edge `(Fin.last n, .pos) ~ (Fin.last n, .neg)`, side
edges `(i.castSucc, s) ~ (Fin.last n, s)`, and page edges `(i.castSucc, s) ~ (i.castSucc, s.flip)`.
-/
def finBookGraph (n : ℕ) : SimpleGraph (Fin (n + 1) × BookSign) :=
  (bookGraph n).comap (bookVertEquivFinProd n).symm

/-- Graph isomorphism between `bookGraph n` and the `[0, n] × {+1, -1}` coordinate model
`finBookGraph n`. -/
def bookGraphIsoFinProd (n : ℕ) : bookGraph n ≃g finBookGraph n where
  toEquiv := bookVertEquivFinProd n
  map_rel_iff' := fun {u v} ↦ by
    change (bookGraph n).Adj ((bookVertEquivFinProd n).symm (bookVertEquivFinProd n u))
      ((bookVertEquivFinProd n).symm (bookVertEquivFinProd n v)) ↔ (bookGraph n).Adj u v
    simp

@[simp]
lemma finBookGraph_adj_spine (n : ℕ) (s₁ s₂ : BookSign) :
    (finBookGraph n).Adj (Fin.last n, s₁) (Fin.last n, s₂) ↔ s₁ ≠ s₂ := by
  change (bookGraph n).Adj ((bookVertEquivFinProd n).symm _) ((bookVertEquivFinProd n).symm _) ↔ _
  simp [bookVertEquivFinProd]

@[simp]
lemma finBookGraph_adj_side (n : ℕ) (i : Fin n) (s₁ s₂ : BookSign) :
    (finBookGraph n).Adj (i.castSucc, s₁) (Fin.last n, s₂) ↔ s₁ = s₂ := by
  change (bookGraph n).Adj ((bookVertEquivFinProd n).symm _) ((bookVertEquivFinProd n).symm _) ↔ _
  simp [bookVertEquivFinProd]

@[simp]
lemma finBookGraph_adj_page (n : ℕ) (i j : Fin n) (s₁ s₂ : BookSign) :
    (finBookGraph n).Adj (i.castSucc, s₁) (j.castSucc, s₂) ↔ i = j ∧ s₁ ≠ s₂ := by
  change (bookGraph n).Adj ((bookVertEquivFinProd n).symm _) ((bookVertEquivFinProd n).symm _) ↔ _
  simp [bookVertEquivFinProd]

/-- Action of `g : C` on a spine vertex `(none, s)` of `bookGraph n`. -/
lemma smul_bookVert_none {C : Type*} [Group C] {n : ℕ} [MulAction C (Fin n)]
    (g : C) (s : BookSign) : g • ((none : Option (Fin n)), s) = (none, s) := rfl

/-- Action of `g : C` on a page vertex `(some i, s)` of `bookGraph n`. -/
lemma smul_bookVert_some {C : Type*} [Group C] {n : ℕ} [MulAction C (Fin n)]
    (g : C) (i : Fin n) (s : BookSign) :
    g • ((some i : Option (Fin n)), s) = (some (g • i), s) := rfl

/-- Both spine vertices `(none, s)` of `bookGraph n` are fixed by any group `C` acting on
`Fin n`. -/
instance instIsFixedVertexBookSpine (C : Type*) [Group C] (n : ℕ) [MulAction C (Fin n)]
    (s : BookSign) : IsFixedVertex C ((none : Option (Fin n)), s) where
  smul_eq _ := rfl

/-- Any group `C` acting on `Fin n` acts by graph automorphisms on `bookGraph n`. -/
instance instIsIsometricActionBookGraph {C : Type*} [Group C] (n : ℕ) [MulAction C (Fin n)] :
    (bookGraph n).IsIsometricAction C where
  adj_smul_iff _ {u v} := by
    rcases u with ⟨_ | i, s₁⟩ <;> rcases v with ⟨_ | j, s₂⟩ <;> simp [smul_left_cancel_iff]

/-! ### 2. Closed-Neighborhood and Spine Deletion Decompositions -/

private lemma mem_compl_closedNeighborhood_spine {n : ℕ} {s : BookSign}
    {v : Option (Fin n) × BookSign}
    (hv : v ∉ (bookGraph n).closedNeighborSet (none, s)) :
    ∃ i : Fin n, v = (some i, s.flip) := by
  rw [SimpleGraph.mem_closedNeighborSet, not_or] at hv
  rcases v with ⟨_ | i, t⟩
  · cases s <;> cases t <;> simp at hv
  · refine ⟨i, ?_⟩; cases s <;> cases t <;> simp at hv ⊢

private lemma not_mem_closedNeighborhood_spine_flip {n : ℕ} {s : BookSign} (i : Fin n) :
    (some i, s.flip) ∉ (bookGraph n).closedNeighborSet (none, s) := by
  rw [SimpleGraph.mem_closedNeighborSet]
  simp [(BookSign.flip_ne_self s).symm]

/-- Canonical graph isomorphism `SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, s) ≃g ⊥`
on `Fin n`: deleting the closed neighborhood of a spine vertex `(none, s)` leaves precisely the
opposite sheet `{(some i, s.flip) | i : Fin n}` with no edges ($C_n^0$). -/
def deleteClosedNeighborhoodBookGraphIso (n : ℕ) (s : BookSign) :
    SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, s) ≃g
      (⊥ : SimpleGraph (Fin n)) where
  toEquiv :=
    { toFun := fun v ↦
        match hv : v.1 with
        | (some i, _) => i
        | (none, _) => False.elim (by
            obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_spine v.2; rw [hv] at hi; cases hi)
      invFun := fun i ↦ ⟨(some i, s.flip), not_mem_closedNeighborhood_spine_flip i⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_spine hv
        subst hi; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {u v} ↦ by
    obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_spine u.2
    obtain ⟨j, hj⟩ := mem_compl_closedNeighborhood_spine v.2
    change False ↔ (bookGraph n).Adj u.1 v.1
    rw [hi, hj, bookGraph_adj_page]; simp

@[simp, grind =]
lemma deleteClosedNeighborhoodBookGraphIso_symm_apply (n : ℕ) (s : BookSign) (i : Fin n) :
    ((deleteClosedNeighborhoodBookGraphIso n s).symm i :
      {v : Option (Fin n) × BookSign // v ∉ (bookGraph n).closedNeighborSet (none, s)}).1 =
      (some i, s.flip) := by rfl

/-- `C`-equivariance of `deleteClosedNeighborhoodBookGraphIso n s`. -/
theorem deleteClosedNeighborhoodBookGraphIso_smul {C : Type*} [Group C] (n : ℕ)
    [MulAction C (Fin n)] (s : BookSign) (g : C)
    (v : {v : Option (Fin n) × BookSign // v ∉ (bookGraph n).closedNeighborSet (none, s)}) :
    deleteClosedNeighborhoodBookGraphIso n s (g • v) =
      g • deleteClosedNeighborhoodBookGraphIso n s v := by
  rcases v with ⟨⟨_ | i, _⟩, hv⟩
  · obtain ⟨_, hi⟩ := mem_compl_closedNeighborhood_spine hv; cases hi
  · rfl

/-- Graph isomorphism $B_n \setminus N[(n, 1)] \cong C_n^0$. -/
def deleteClosedNeighborhood_bookGraph_pos_iso (n : ℕ) :
    SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, .pos) ≃g
      (⊥ : SimpleGraph (Fin n)) :=
  deleteClosedNeighborhoodBookGraphIso n .pos

/-- `C`-equivariance of `deleteClosedNeighborhood_bookGraph_pos_iso n`. -/
theorem deleteClosedNeighborhood_bookGraph_pos_iso_smul {C : Type*} [Group C] (n : ℕ)
    [MulAction C (Fin n)] (g : C)
    (v : {v : Option (Fin n) × BookSign // v ∉ (bookGraph n).closedNeighborSet (none, .pos)}) :
    deleteClosedNeighborhood_bookGraph_pos_iso n (g • v) =
      g • deleteClosedNeighborhood_bookGraph_pos_iso n v :=
  deleteClosedNeighborhoodBookGraphIso_smul n .pos g v

/-- Graph isomorphism $B_n \setminus N[(n, -1)] \cong C_n^0$. -/
def deleteClosedNeighborhood_bookGraph_neg_iso (n : ℕ) :
    SimpleGraph.deleteClosedNeighborhood (bookGraph n) (none, .neg) ≃g
      (⊥ : SimpleGraph (Fin n)) :=
  deleteClosedNeighborhoodBookGraphIso n .neg

/-- `C`-equivariance of `deleteClosedNeighborhood_bookGraph_neg_iso n`. -/
theorem deleteClosedNeighborhood_bookGraph_neg_iso_smul {C : Type*} [Group C] (n : ℕ)
    [MulAction C (Fin n)] (g : C)
    (v : {v : Option (Fin n) × BookSign // v ∉ (bookGraph n).closedNeighborSet (none, .neg)}) :
    deleteClosedNeighborhood_bookGraph_neg_iso n (g • v) =
      g • deleteClosedNeighborhood_bookGraph_neg_iso n v :=
  deleteClosedNeighborhoodBookGraphIso_smul n .neg g v

/-- The remaining spine vertex `(none, .neg)` inside
`SimpleGraph.deleteVertex (bookGraph n) (none, .pos)`. -/
def bookSpineNeg (n : ℕ) : {v : Option (Fin n) × BookSign // v ≠ (none, .pos)} :=
  ⟨(none, .neg), by simp⟩

@[simp, grind =]
lemma bookSpineNeg_coe (n : ℕ) :
    (bookSpineNeg n : Option (Fin n) × BookSign) = (none, .neg) := by rfl

/-- `bookSpineNeg n` is fixed by any group `C` acting on `Fin n`. -/
instance instIsFixedVertexBookSpineNeg (C : Type*) [Group C] (n : ℕ) [MulAction C (Fin n)] :
    IsFixedVertex C (bookSpineNeg n) where
  smul_eq _ := Subtype.ext rfl

private lemma mem_compl_closedNeighborhood_bookSpineNeg {n : ℕ}
    {u : {v : Option (Fin n) × BookSign // v ≠ (none, .pos)}}
    (hu : u ∉
      (SimpleGraph.deleteVertex (bookGraph n) (none, .pos)).closedNeighborSet (bookSpineNeg n)) :
    ∃ i : Fin n, u.1 = (some i, .pos) := by
  rw [SimpleGraph.mem_closedNeighborSet, not_or] at hu
  rcases u with ⟨⟨_ | i, _ | _⟩, hne⟩
  · exact absurd rfl hne
  · exact absurd (Subtype.ext rfl) hu.1
  · exact ⟨i, rfl⟩
  · exact False.elim (hu.2 (by simp))

/-- Graph isomorphism identifying $(B_n \setminus \{(n, 1)\}) \setminus N[(n, -1)]$ with the
edgeless graph `(⊥ : SimpleGraph (Fin n))` on the positive sheet `{(some i, .pos) | i : Fin n}`. -/
def deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso (n : ℕ) :
    SimpleGraph.deleteClosedNeighborhood (SimpleGraph.deleteVertex (bookGraph n) (none, .pos))
        (bookSpineNeg n) ≃g
      (⊥ : SimpleGraph (Fin n)) where
  toEquiv :=
    { toFun := fun w ↦
        match hw : w.1.1 with
        | (some i, _) => i
        | (none, _) => False.elim (by
            obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_bookSpineNeg w.2
            rw [hw] at hi; cases hi)
      invFun := fun i ↦
        ⟨⟨(some i, .pos), by simp⟩, fun hmem ↦ by
          rw [SimpleGraph.mem_closedNeighborSet] at hmem
          simp [Subtype.ext_iff] at hmem⟩
      left_inv := fun ⟨⟨v, hv⟩, hw⟩ ↦ by
        obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_bookSpineNeg hw
        dsimp only at hi; subst hi; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {u v} ↦ by
    obtain ⟨i, hi⟩ := mem_compl_closedNeighborhood_bookSpineNeg u.2
    obtain ⟨j, hj⟩ := mem_compl_closedNeighborhood_bookSpineNeg v.2
    change False ↔ (bookGraph n).Adj u.1.1 v.1.1
    rw [hi, hj, bookGraph_adj_page]; simp

/-- `C`-equivariance of `deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso n`. -/
theorem deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso_smul {C : Type*} [Group C]
    (n : ℕ) [MulAction C (Fin n)] (g : C)
    (w : {u : {v : Option (Fin n) × BookSign // v ≠ (none, .pos)} //
      u ∉
        (SimpleGraph.deleteVertex (bookGraph n) (none, .pos)).closedNeighborSet
          (bookSpineNeg n)}) :
    deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso n (g • w) =
      g • deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso n w := by
  rcases w with ⟨⟨⟨_ | i, _⟩, _⟩, h2⟩
  · obtain ⟨_, hi⟩ := mem_compl_closedNeighborhood_bookSpineNeg h2; cases hi
  · rfl

private lemma exists_some_of_deleteTwoSpine {n : ℕ}
    (w : {u : {v : Option (Fin n) × BookSign // v ≠ (none, .pos)} // u ≠ bookSpineNeg n}) :
    ∃ (i : Fin n) (s : BookSign), w.1.1 = (some i, s) := by
  rcases w with ⟨⟨⟨_ | i, _ | _⟩, hpos⟩, hneg⟩
  · exact absurd rfl hpos
  · exact absurd (Subtype.ext rfl) hneg
  · exact ⟨i, .pos, rfl⟩
  · exact ⟨i, .neg, rfl⟩

/-- Graph isomorphism $B_n \setminus \{(n, 1), (n, -1)\} \cong w(C_n^0)$ identifying the two-spine
vertex deletion of `bookGraph n` with the whiskered edgeless graph
`(⊥ : SimpleGraph (Fin n)).coronaK1` by sending `(some i, .pos) ↦ Sum.inl i` and
`(some i, .neg) ↦ Sum.inr i`. -/
def deleteTwoSpine_bookGraph_iso (n : ℕ) :
    SimpleGraph.deleteVertex (SimpleGraph.deleteVertex (bookGraph n) (none, .pos))
        (bookSpineNeg n) ≃g
      (⊥ : SimpleGraph (Fin n)).coronaK1 where
  toEquiv :=
    { toFun := fun w ↦
        match hw : w.1.1 with
        | (some i, .pos) => Sum.inl i
        | (some i, .neg) => Sum.inr i
        | (none, _) => False.elim (by
            obtain ⟨_, _, hi⟩ := exists_some_of_deleteTwoSpine w; rw [hw] at hi; cases hi)
      invFun := fun
        | Sum.inl i => ⟨⟨(some i, .pos), by simp⟩, by simp [Subtype.ext_iff]⟩
        | Sum.inr i => ⟨⟨(some i, .neg), by simp⟩, by simp [Subtype.ext_iff]⟩
      left_inv := fun w ↦ by
        obtain ⟨i, s, hi⟩ := exists_some_of_deleteTwoSpine w
        rcases w with ⟨⟨v, _⟩, _⟩; dsimp only at hi; subst hi; cases s <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  map_rel_iff' := fun {u v} ↦ by
    obtain ⟨i, s₁, hi⟩ := exists_some_of_deleteTwoSpine u
    obtain ⟨j, s₂, hj⟩ := exists_some_of_deleteTwoSpine v
    rcases u with ⟨⟨u₀, _⟩, _⟩; rcases v with ⟨⟨v₀, _⟩, _⟩
    dsimp only at hi hj; subst hi hj; cases s₁ <;> cases s₂ <;> simp

/-- `C`-equivariance of `deleteTwoSpine_bookGraph_iso n`. -/
theorem deleteTwoSpine_bookGraph_iso_smul {C : Type*} [Group C] (n : ℕ) [MulAction C (Fin n)]
    (g : C)
    (w : {u : {v : Option (Fin n) × BookSign // v ≠ (none, .pos)} // u ≠ bookSpineNeg n}) :
    deleteTwoSpine_bookGraph_iso n (g • w) = g • deleteTwoSpine_bookGraph_iso n w := by
  rcases w with ⟨⟨⟨_ | i, _ | _⟩, hpos⟩, hneg⟩
  · exact absurd rfl hpos
  · exact absurd (Subtype.ext rfl) hneg
  · rfl
  · rfl

/-! ### 3. Cyclic Sieving Phenomenon for Book Graphs & Independent-Set Counts -/

/-- The cyclic sieving polynomial
$2 \binom{n}{k - 1}_X + \sum_{j = 0}^k \binom{n}{j}_X \binom{n - j}{k - j}_X$
for $k$-independent sets ($k > 0$) of the book graph $B_n$. -/
noncomputable def bookGraphCSPPoly (n k : ℕ) : Polynomial ℂ :=
  2 * QAnalogue.polyQBinom ℂ n (k - 1) +
    ∑ j ∈ Finset.range (k + 1),
      QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j)

/-- Explicit unfolding of `bookGraphCSPPoly`. -/
lemma bookGraphCSPPoly_def (n k : ℕ) :
    bookGraphCSPPoly n k =
      2 * QAnalogue.polyQBinom ℂ n (k - 1) +
        ∑ j ∈ Finset.range (k + 1),
          QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j) := by rfl

/-- Evaluation of `bookGraphCSPPoly n k` at $q = 1$. -/
theorem eval_bookGraphCSPPoly_one (n k : ℕ) :
    (bookGraphCSPPoly n k).eval 1 =
      2 * (Nat.choose n (k - 1) : ℂ) +
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose n j : ℂ) * (Nat.choose (n - j) (k - j) : ℂ) := by
  rw [bookGraphCSPPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    QAnalogue.polyQBinom_eval_one]
  congr 1
  have hm := map_sum (Polynomial.evalRingHom (1 : ℂ))
    (fun j ↦ QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j))
    (Finset.range (k + 1))
  simp only [Polynomial.coe_evalRingHom] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, QAnalogue.polyQBinom_eval_one, QAnalogue.polyQBinom_eval_one]

/-- Cyclic sieving for book graphs: if a finite cyclic group `C` acts freely on `Fin n`, then for
every positive integer `k`, the $k$-independent sets of `bookGraph n` exhibit the cyclic sieving
phenomenon with respect to `bookGraphCSPPoly n k`. -/
theorem exhibitsCSP_bookGraph {C : Type*} [Group C] [IsCyclic C] [Finite C]
    (n : ℕ) [MulAction C (Fin n)] [IsCancelSMul C (Fin n)] {k : ℕ} (hk : 0 < k) :
    ExhibitsCSP ↥((bookGraph n).indepSetSet k) C (bookGraphCSPPoly n k) := by
  have hbot : ∀ m : ℕ,
      ExhibitsCSP ↥((⊥ : SimpleGraph (Fin n)).indepSetSet m) C
        (QAnalogue.polyQBinom ℂ n m) := fun m ↦ by
    simpa [Fintype.card_fin] using exhibitsCSP_bot_of_isCancelSMul (V := Fin n) C m
  have hwhisker :
      ExhibitsCSP ↥(((⊥ : SimpleGraph (Fin n)).coronaK1).indepSetSet k) C
        (∑ j ∈ Finset.range (k + 1),
          QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) := by
    simpa [Fintype.card_fin] using
      exhibitsCSP_coronaK1 (V := Fin n) (C := C) (G := (⊥ : SimpleGraph (Fin n)))
        k (fun j ↦ QAnalogue.polyQBinom ℂ n j) (fun j _ ↦ hbot j)
  have htwoSpine :=
    (exhibitsCSP_indepSetSet_iff_of_iso (deleteTwoSpine_bookGraph_iso n)
      (deleteTwoSpine_bookGraph_iso_smul n) k _).mpr hwhisker
  have hnhdNeg :=
    (exhibitsCSP_indepSetSet_iff_of_iso
      (deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso n)
      (deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso_smul n) (k - 1) _).mpr
      (hbot (k - 1))
  have hdelPos := exhibitsCSP_of_isFixedVertex (bookSpineNeg n) hk htwoSpine hnhdNeg
  have hnhdPos :=
    (exhibitsCSP_indepSetSet_iff_of_iso (deleteClosedNeighborhood_bookGraph_pos_iso n)
      (deleteClosedNeighborhood_bookGraph_pos_iso_smul n) (k - 1) _).mpr (hbot (k - 1))
  have hsum :=
    exhibitsCSP_of_isFixedVertex ((none : Option (Fin n)), BookSign.pos) hk hdelPos hnhdPos
  have hpoly :
      ((∑ j ∈ Finset.range (k + 1),
          QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) +
          QAnalogue.polyQBinom ℂ n (k - 1)) +
        QAnalogue.polyQBinom ℂ n (k - 1) = bookGraphCSPPoly n k := by
    rw [bookGraphCSPPoly_def]; ring
  rwa [hpoly] at hsum

/-- Base case $k = 0$: the unique empty independent set of `bookGraph n` exhibits the cyclic sieving
phenomenon with respect to the constant polynomial `1`. -/
theorem exhibitsCSP_bookGraph_zero {C : Type*} [Group C] [IsCyclic C] [Finite C]
    (n : ℕ) [MulAction C (Fin n)] :
    ExhibitsCSP ↥((bookGraph n).indepSetSet 0) C 1 := by
  rw [exhibitsCSP_iff]
  intro g ω _
  have huniq : Unique (MulAction.fixedBy ↥((bookGraph n).indepSetSet 0) g) :=
    { default := ⟨⟨∅, ⟨by simp, rfl⟩⟩, Subtype.ext (by simp)⟩
      uniq := fun ⟨⟨S, hS⟩, _⟩ ↦ Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp hS.card_eq)) }
  rw [Nat.card_unique, Nat.cast_one, Polynomial.eval_one]

/-- Canonical specialization of `exhibitsCSP_bookGraph` to the cyclic group
`Multiplicative (ZMod n)` acting on `Fin n` (`[NeZero n]`) by rotation. -/
theorem exhibitsCSP_bookGraph_zmod (n : ℕ) [NeZero n] {k : ℕ} (hk : 0 < k) :
    ExhibitsCSP ↥((bookGraph n).indepSetSet k) (Multiplicative (ZMod n))
      (bookGraphCSPPoly n k) :=
  exhibitsCSP_bookGraph n hk

/-- Isomorphism invariance of independent-set counts between `bookGraph n` and the canonical carrier
`SimpleGraph.squareBookGraph n`. -/
theorem natCard_bookGraph_indepSetSet_eq_squareBookGraph (n k : ℕ) :
    Nat.card ↥((bookGraph n).indepSetSet k) =
      Nat.card ↥((SimpleGraph.squareBookGraph n).indepSetSet k) :=
  Nat.card_congr (indepSetSetEquivOfIso (bookGraphIsoSquareBook n) k)

private lemma natCard_fin_bot_indepSetSet (n m : ℕ) :
    Nat.card ↥((⊥ : SimpleGraph (Fin n)).indepSetSet m) = Nat.choose n m := by
  let e : ↥((⊥ : SimpleGraph (Fin n)).indepSetSet m) ≃
      ↥((Finset.univ : Finset (Fin n)).powersetCard m) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.card_eq⟩⟩
      invFun := fun S ↦ ⟨S.1, ⟨fun _ _ _ _ _ h ↦ h, (Finset.mem_powersetCard.mp S.2).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact closed-form count of $k$-independent sets ($k > 0$) of `bookGraph n`:
$|\mathcal{I}_k(B_n)| = 2 \binom{n}{k - 1} + \sum_{j = 0}^k \binom{n}{j} \binom{n - j}{k - j}$. -/
theorem natCard_bookGraph_indepSetSet (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Nat.card ↥((bookGraph n).indepSetSet k) =
      2 * Nat.choose n (k - 1) +
        ∑ j ∈ Finset.range (k + 1), Nat.choose n j * Nat.choose (n - j) (k - j) := by
  rw [card_indepSetSet_eq_add_delete (bookGraph n) (none, .pos) hk,
    card_indepSetSet_eq_add_delete (SimpleGraph.deleteVertex (bookGraph n) (none, .pos))
      (bookSpineNeg n) hk,
    Nat.card_congr (indepSetSetEquivOfIso (deleteTwoSpine_bookGraph_iso n) k),
    Nat.card_congr
      (indepSetSetEquivOfIso (deleteClosedNeighborhood_deleteVertex_bookGraph_neg_iso n) (k - 1)),
    Nat.card_congr
      (indepSetSetEquivOfIso (deleteClosedNeighborhood_bookGraph_pos_iso n) (k - 1)),
    card_coronaK1_fin_bot, natCard_fin_bot_indepSetSet]
  ring

/-- Closed-form count of $k$-independent sets ($k > 0$) of the canonical carrier
`SimpleGraph.squareBookGraph n`. -/
theorem natCard_squareBookGraph_indepSetSet (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Nat.card ↥((SimpleGraph.squareBookGraph n).indepSetSet k) =
      2 * Nat.choose n (k - 1) +
        ∑ j ∈ Finset.range (k + 1), Nat.choose n j * Nat.choose (n - j) (k - j) := by
  rw [← natCard_bookGraph_indepSetSet_eq_squareBookGraph, natCard_bookGraph_indepSetSet n hk]

/-! ### 4. Worked Four-Page Book Example ($n = 4, k = 3$) -/

/-- Explicit cyclic sieving polynomial for $B_4$ at $k = 3$:
$f(q) = 2 \binom{4}{2}_q + \binom{4}{0}_q \binom{4}{3}_q + \binom{4}{1}_q \binom{3}{2}_q +
\binom{4}{2}_q \binom{2}{1}_q + \binom{4}{3}_q$. -/
noncomputable def bookFourThreePoly : Polynomial ℂ :=
  2 * QAnalogue.polyQBinom ℂ 4 2 +
    QAnalogue.polyQBinom ℂ 4 0 * QAnalogue.polyQBinom ℂ 4 3 +
    QAnalogue.polyQBinom ℂ 4 1 * QAnalogue.polyQBinom ℂ 3 2 +
    QAnalogue.polyQBinom ℂ 4 2 * QAnalogue.polyQBinom ℂ 2 1 +
    QAnalogue.polyQBinom ℂ 4 3

/-- Explicit unfolding of `bookFourThreePoly`. -/
lemma bookFourThreePoly_def :
    bookFourThreePoly =
      2 * QAnalogue.polyQBinom ℂ 4 2 +
        QAnalogue.polyQBinom ℂ 4 0 * QAnalogue.polyQBinom ℂ 4 3 +
        QAnalogue.polyQBinom ℂ 4 1 * QAnalogue.polyQBinom ℂ 3 2 +
        QAnalogue.polyQBinom ℂ 4 2 * QAnalogue.polyQBinom ℂ 2 1 +
        QAnalogue.polyQBinom ℂ 4 3 := by rfl

/-- Agreement of `bookFourThreePoly` with the general formula `bookGraphCSPPoly 4 3`. -/
theorem bookFourThreePoly_eq_bookGraphCSPPoly :
    bookFourThreePoly = bookGraphCSPPoly 4 3 := by
  rw [bookFourThreePoly_def, bookGraphCSPPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    QAnalogue.polyQBinom_zero_right]
  ring

private lemma isPrimitiveRoot_neg_one_complex : IsPrimitiveRoot (-1 : ℂ) 2 :=
  IsPrimitiveRoot.neg_one 0 (by decide)

private lemma isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  rw [IsPrimitiveRoot.iff (by decide)]
  refine ⟨by norm_num [pow_succ], fun l hl0 hl4 ↦ ?_⟩
  interval_cases l
  · simp [Complex.ext_iff]
  · norm_num
  · rw [pow_three, Complex.I_mul_I]; simp [Complex.ext_iff]

private lemma isPrimitiveRoot_neg_I_four : IsPrimitiveRoot (-Complex.I) 4 := by
  simpa [Complex.inv_I] using isPrimitiveRoot_I_four.inv

/-- Evaluation of `bookFourThreePoly` at $\omega = -1$: $f(-1) = 4$. -/
theorem eval_bookFourThreePoly_neg_one : bookFourThreePoly.eval (-1) = 4 := by
  have h42 := eval_polyQBinom_primitiveRoot 2 (by decide : 0 < 2) (by decide : 2 ∣ 4)
    isPrimitiveRoot_neg_one_complex
  have h43 := eval_polyQBinom_primitiveRoot 3 (by decide : 0 < 2) (by decide : 2 ∣ 4)
    isPrimitiveRoot_neg_one_complex
  have h41 := eval_polyQBinom_primitiveRoot 1 (by decide : 0 < 2) (by decide : 2 ∣ 4)
    isPrimitiveRoot_neg_one_complex
  have h21 := eval_polyQBinom_primitiveRoot 1 (by decide : 0 < 2) (by decide : 2 ∣ 2)
    isPrimitiveRoot_neg_one_complex
  rw [bookFourThreePoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, h42, h43, h41, h21]
  norm_num [Nat.choose]

private lemma eval_bookFourThreePoly_of_primFourth {ω : ℂ} (hω : IsPrimitiveRoot ω 4) :
    bookFourThreePoly.eval ω = 0 := by
  have h42 := eval_polyQBinom_primitiveRoot 2 (by decide : 0 < 4) (by decide : 4 ∣ 4) hω
  have h43 := eval_polyQBinom_primitiveRoot 3 (by decide : 0 < 4) (by decide : 4 ∣ 4) hω
  have h41 := eval_polyQBinom_primitiveRoot 1 (by decide : 0 < 4) (by decide : 4 ∣ 4) hω
  rw [bookFourThreePoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, h42, h43, h41]
  norm_num

/-- Evaluation of `bookFourThreePoly` at $\omega = i$: $f(i) = 0$. -/
theorem eval_bookFourThreePoly_I : bookFourThreePoly.eval Complex.I = 0 :=
  eval_bookFourThreePoly_of_primFourth isPrimitiveRoot_I_four

/-- Evaluation of `bookFourThreePoly` at $\omega = -i$: $f(-i) = 0$. -/
theorem eval_bookFourThreePoly_neg_I : bookFourThreePoly.eval (-Complex.I) = 0 :=
  eval_bookFourThreePoly_of_primFourth isPrimitiveRoot_neg_I_four

/-- Evaluation of `bookFourThreePoly` at $q = 1$: $f(1) = 44$. -/
theorem eval_bookFourThreePoly_one : bookFourThreePoly.eval 1 = 44 := by
  rw [bookFourThreePoly_eq_bookGraphCSPPoly, eval_bookGraphCSPPoly_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]

/-- The $3$-independent sets of $B_4$ under the rotation action of `Multiplicative (ZMod 4)`
exhibit the cyclic sieving phenomenon with respect to `bookFourThreePoly`. -/
theorem exhibitsCSP_bookGraph_four_three :
    ExhibitsCSP ↥((bookGraph 4).indepSetSet 3) (Multiplicative (ZMod 4)) bookFourThreePoly := by
  rw [bookFourThreePoly_eq_bookGraphCSPPoly]
  exact exhibitsCSP_bookGraph_zmod 4 (by decide)

/-- The four-page book graph $B_4$ has exactly $44$ independent sets of size $3$. -/
theorem natCard_bookGraph_four_three :
    Nat.card ↥((bookGraph 4).indepSetSet 3) = 44 := by
  rw [natCard_bookGraph_indepSetSet 4 (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  decide

end Papers.arxiv_2605_03083

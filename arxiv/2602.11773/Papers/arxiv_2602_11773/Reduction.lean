module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11773.CopyGadget
public import PaperLib.Computability.Complexity.Sigma2QBF.Basic

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sigma

/-!
# Full Reduction Digraph, Completeness, and Soundness

This module formalizes Section 2 ("Clause gadget", "Reduction", "Completeness", "Soundness", and
Figure 3) of Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of Directed Clique"*
(`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Literal occurrences, copy pairs, and vertex carrier (`occLit`, `isXOcc`, `isCopyPairBool`,
   `reductionTarget`, `ReductionVertex`)**:
   packages for each `Φ : Computability.Sigma2ThreeSATInstance` the variable binary gadgets
   `xBin` (`X`-occurrences), opposite-arc pairs `yPair` (`Y`-occurrences), and internal copy-gadget
   blocks `copyInt` (`X`-occurrence pairs in strictly increasing clause order), together with
   explicit `Fintype` and `Finite` instances.
2. **Clause groups, cross-clause arcs, and reduction digraph (`inClauseGroup`, `groupsCompatible`,
   `reductionAdj`, `reductionDigraph`, `reductionDigraph_isLoopless`)**:
   wires internal binary/copy gadget arcs, bidirected `Y`-pairs, and all 8 cross-clause arcs between
   compatible literal groups in distinct clauses (`groupsCompatible Φ k₁ p₁ k₂ p₂ = true`).
3. **Completeness (`reductionDigraph_complete`)**:
   for `Φ.IsDistinctVar`, `6 < Φ.clauses.length`, and `Φ.Holds`, builds a global linear ordering
   from an existential `X`-valuation `ν` and proves `(reductionDigraph Φ).directedCliqueNum ≤
   reductionTarget Φ` by excluding binary internal vertices, copy strict-internal vertices, copy
   middle ports, and unused binary ports, and extracting a consistent satisfying `Y`-valuation `μ`.
4. **Soundness and equivalence (`reductionDigraph_sound`,
   `holds_iff_reductionDigraph_directedCliqueNum_le`)**:
   from any `(2 * Φ.clauses.length)`-clique-free backedge graph, extracts a consistent `X`-valuation
   `ν` via `binaryGadget_embedded_sound_adj` and `copyGadget_embedded_sound` and derives a
   contradiction from any satisfying `Y`-valuation `μ` by forming a `(2 * Φ.clauses.length)`-clique
   across the clauses.

## Main declarations

- `Papers.arxiv_2602_11773.occLit`
- `Papers.arxiv_2602_11773.isXOcc`
- `Papers.arxiv_2602_11773.isCopyPairBool`
- `Papers.arxiv_2602_11773.reductionTarget`
- `Papers.arxiv_2602_11773.ReductionVertex`
- `Papers.arxiv_2602_11773.inClauseGroup`
- `Papers.arxiv_2602_11773.groupsCompatible`
- `Papers.arxiv_2602_11773.reductionAdj`
- `Papers.arxiv_2602_11773.reductionDigraph`
- `Papers.arxiv_2602_11773.reductionDigraph_isLoopless`
- `Papers.arxiv_2602_11773.reductionDigraph_complete`
- `Papers.arxiv_2602_11773.reductionDigraph_sound`
- `Papers.arxiv_2602_11773.holds_iff_reductionDigraph_directedCliqueNum_le`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2,
  lines 321–416) and `figures/clause_gadget.tex`:
  - Paragraph "Clause gadget" and `\label{fig:clause_gadget}`: `occLit`, `isXOcc`,
    `inClauseGroup`, `yPair`.
  - Paragraph "Reduction": `isCopyPairBool`, `reductionTarget`, `ReductionVertex`,
    `groupsCompatible`, `reductionAdj`, `reductionDigraph`, `reductionDigraph_isLoopless`.
  - Paragraph "Completeness": `reductionDigraph_complete`.
  - Paragraph "Soundness": `reductionDigraph_sound`,
    `holds_iff_reductionDigraph_directedCliqueNum_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

open Computability

/-! ### 1. Literal Occurrences, Copy Pairs, and Vertex Carrier -/

/-- Literal at slot `p : Fin 3` of clause `k` in `Φ : Sigma2ThreeSATInstance`. -/
def occLit (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    ThreeSATLiteral (Φ.numX + Φ.numY) :=
  match p with
  | ⟨0, _⟩ => (Φ.clauses[k.1]'k.2).1
  | ⟨1, _⟩ => (Φ.clauses[k.1]'k.2).2.1
  | ⟨2, _⟩ => (Φ.clauses[k.1]'k.2).2.2

/-- Definitional unfolding of `occLit`. -/
lemma occLit_def (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    occLit Φ k p = match p with
      | ⟨0, _⟩ => (Φ.clauses[k.1]'k.2).1
      | ⟨1, _⟩ => (Φ.clauses[k.1]'k.2).2.1
      | ⟨2, _⟩ => (Φ.clauses[k.1]'k.2).2.2 := rfl

@[simp] lemma occLit_zero (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) :
    occLit Φ k 0 = (Φ.clauses[k.1]'k.2).1 := rfl
@[simp] lemma occLit_one (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) :
    occLit Φ k 1 = (Φ.clauses[k.1]'k.2).2.1 := rfl
@[simp] lemma occLit_two (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) :
    occLit Φ k 2 = (Φ.clauses[k.1]'k.2).2.2 := rfl

private lemma fin3_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  rcases p with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- Distinct-variable instances have distinct variable indices at distinct slots of a clause. -/
lemma occLit_var_ne_of_isDistinctVar {Φ : Sigma2ThreeSATInstance} (hdist : Φ.IsDistinctVar)
    (k : Fin Φ.clauses.length) {p₁ p₂ : Fin 3} (hp : p₁ ≠ p₂) :
    (occLit Φ k p₁).1 ≠ (occLit Φ k p₂).1 := by
  have hd := hdist _ (List.getElem_mem k.2)
  rw [ThreeSATClause.isDistinctVar_iff] at hd
  rcases fin3_cases p₁ with rfl | rfl | rfl <;> rcases fin3_cases p₂ with rfl | rfl | rfl <;>
    simp_all [occLit_zero, occLit_one, occLit_two, ne_comm]

/-- Boolean test checking whether slot `(k, p)` of `Φ` is an `X`-variable occurrence. -/
def isXOcc (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) : Bool :=
  decide ((occLit Φ k p).1.1 < Φ.numX)

/-- Definitional unfolding of `isXOcc`. -/
lemma isXOcc_def (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    isXOcc Φ k p = decide ((occLit Φ k p).1.1 < Φ.numX) := rfl

/-- Boolean test for an ordered pair of `X`-occurrences of the same variable across clauses
`k₁ < k₂`. -/
def isCopyPairBool (Φ : Sigma2ThreeSATInstance) (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) : Bool :=
  decide (k₁.1 < k₂.1) && isXOcc Φ k₁ p₁ && isXOcc Φ k₂ p₂ &&
    decide ((occLit Φ k₁ p₁).1 = (occLit Φ k₂ p₂).1)

/-- Definitional unfolding of `isCopyPairBool`. -/
lemma isCopyPairBool_def (Φ : Sigma2ThreeSATInstance) (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) :
    isCopyPairBool Φ k₁ p₁ k₂ p₂ =
      (decide (k₁.1 < k₂.1) && isXOcc Φ k₁ p₁ && isXOcc Φ k₂ p₂ &&
        decide ((occLit Φ k₁ p₁).1 = (occLit Φ k₂ p₂).1)) := rfl

/-- Directed clique threshold `t = 2 * c - 1` associated to `Φ`. -/
def reductionTarget (Φ : Sigma2ThreeSATInstance) : ℕ :=
  2 * Φ.clauses.length - 1

/-- Definitional unfolding of `reductionTarget`. -/
lemma reductionTarget_def (Φ : Sigma2ThreeSATInstance) :
    reductionTarget Φ = 2 * Φ.clauses.length - 1 := rfl

/-- Vertex type of the full reduction digraph `reductionDigraph Φ`: binary gadgets for
`X`-occurrences, opposite-arc pairs for `Y`-occurrences, and internal copy blocks for ordered
same-variable `X`-occurrence pairs. -/
inductive ReductionVertex (Φ : Sigma2ThreeSATInstance) : Type
  | xBin (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true)
      (v : BinaryVertex (reductionTarget Φ))
  | yPair (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = false) (b : Bool)
  | copyInt (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
      (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true) (u : CopyIntVertex (reductionTarget Φ))
  deriving DecidableEq

/-- Explicit equivalence between `ReductionVertex Φ` and a disjoint sum of finite Sigma types. -/
def reductionVertexEquivSum (Φ : Sigma2ThreeSATInstance) :
    ReductionVertex Φ ≃
      (Σ _q : {p : Fin Φ.clauses.length × Fin 3 // isXOcc Φ p.1 p.2 = true},
          BinaryVertex (reductionTarget Φ)) ⊕
        (Σ _q : {p : Fin Φ.clauses.length × Fin 3 // isXOcc Φ p.1 p.2 = false}, Bool) ⊕
        (Σ _q : {p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3) //
            isCopyPairBool Φ p.1.1 p.1.2 p.2.1 p.2.2 = true},
          CopyIntVertex (reductionTarget Φ)) where
  toFun
    | .xBin k p h v => .inl ⟨⟨(k, p), h⟩, v⟩
    | .yPair k p h b => .inr (.inl ⟨⟨(k, p), h⟩, b⟩)
    | .copyInt k₁ p₁ k₂ p₂ h u => .inr (.inr ⟨⟨((k₁, p₁), (k₂, p₂)), h⟩, u⟩)
  invFun
    | .inl ⟨⟨(k, p), h⟩, v⟩ => .xBin k p h v
    | .inr (.inl ⟨⟨(k, p), h⟩, b⟩) => .yPair k p h b
    | .inr (.inr ⟨⟨((k₁, p₁), (k₂, p₂)), h⟩, u⟩) => .copyInt k₁ p₁ k₂ p₂ h u
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨⟨⟨_, _⟩, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _⟩ <;> rfl

/-- Finite enumeration instance on `ReductionVertex Φ`. -/
instance instFintypeReductionVertex (Φ : Sigma2ThreeSATInstance) : Fintype (ReductionVertex Φ) :=
  Fintype.ofEquiv _ (reductionVertexEquivSum Φ).symm

/-- Finiteness instance on `ReductionVertex Φ`. -/
instance instFiniteReductionVertex (Φ : Sigma2ThreeSATInstance) : Finite (ReductionVertex Φ) :=
  Finite.of_fintype _

private lemma xBin_injective (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true) :
    Function.Injective (ReductionVertex.xBin k p h) := fun _ _ hab ↦ by cases hab; rfl

private lemma copyInt_injective (Φ : Sigma2ThreeSATInstance)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true) :
    Function.Injective (ReductionVertex.copyInt k₁ p₁ k₂ p₂ h) := fun _ _ hab ↦ by cases hab; rfl

/-! ### 2. Clause Groups, Cross-Clause Arcs, and the Full Reduction Digraph -/

/-- Clause-group membership for slot `(k, p)`: `{x, xT}` for positive `X`-occurrences, `{x, xF}`
for negated `X`-occurrences, and `{yPair false, yPair true}` for `Y`-occurrences. -/
def inClauseGroup (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3)
    (w : ReductionVertex Φ) : Bool :=
  match w with
  | .xBin kw pw _ v =>
    decide (kw = k ∧ pw = p) &&
      (decide (v = .x) ||
        (decide ((occLit Φ k p).2 = true) && decide (v = .xT)) ||
        (decide ((occLit Φ k p).2 = false) && decide (v = .xF)))
  | .yPair kw pw _ _ => decide (kw = k ∧ pw = p)
  | .copyInt _ _ _ _ _ _ => false

/-- Definitional unfolding of `inClauseGroup`. -/
lemma inClauseGroup_def (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3)
    (w : ReductionVertex Φ) :
    inClauseGroup Φ k p w = match w with
      | .xBin kw pw _ v =>
        decide (kw = k ∧ pw = p) &&
          (decide (v = .x) ||
            (decide ((occLit Φ k p).2 = true) && decide (v = .xT)) ||
            (decide ((occLit Φ k p).2 = false) && decide (v = .xF)))
      | .yPair kw pw _ _ => decide (kw = k ∧ pw = p)
      | .copyInt _ _ _ _ _ _ => false := rfl

@[simp] lemma inClauseGroup_copyInt (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length)
    (p : Fin 3) (k₁ p₁ k₂ p₂ h u) :
    inClauseGroup Φ k p (.copyInt k₁ p₁ k₂ p₂ h u) = false := rfl

lemma inClauseGroup_xBin_iff (Φ : Sigma2ThreeSATInstance) (k kw : Fin Φ.clauses.length)
    (p pw : Fin 3) (hw : isXOcc Φ kw pw = true) (v : BinaryVertex (reductionTarget Φ)) :
    inClauseGroup Φ k p (.xBin kw pw hw v) = true ↔
      kw = k ∧ pw = p ∧
        (v = .x ∨ ((occLit Φ k p).2 = true ∧ v = .xT) ∨
          ((occLit Φ k p).2 = false ∧ v = .xF)) := by
  simp only [inClauseGroup_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc,
    and_assoc]

lemma inClauseGroup_yPair_iff (Φ : Sigma2ThreeSATInstance) (k kw : Fin Φ.clauses.length)
    (p pw : Fin 3) (hw : isXOcc Φ kw pw = false) (b : Bool) :
    inClauseGroup Φ k p (.yPair kw pw hw b) = true ↔ kw = k ∧ pw = p := by
  simp only [inClauseGroup_def, decide_eq_true_eq]

lemma inClauseGroup_unique {Φ : Sigma2ThreeSATInstance} {k₁ k₂ : Fin Φ.clauses.length}
    {p₁ p₂ : Fin 3} {w : ReductionVertex Φ}
    (h1 : inClauseGroup Φ k₁ p₁ w = true) (h2 : inClauseGroup Φ k₂ p₂ w = true) :
    k₁ = k₂ ∧ p₁ = p₂ := by
  cases w with
  | xBin _ _ _ _ =>
    rw [inClauseGroup_xBin_iff] at h1 h2
    exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1⟩
  | yPair _ _ _ _ =>
    rw [inClauseGroup_yPair_iff] at h1 h2
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  | copyInt _ _ _ _ _ _ => simp at h1

/-- Compatibility of two literal groups `(k₁, p₁)` and `(k₂, p₂)`: they belong to distinct clauses
and either refer to distinct variables or to the same variable with matching polarity. -/
def groupsCompatible (Φ : Sigma2ThreeSATInstance) (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) : Bool :=
  decide (k₁ ≠ k₂) &&
    (decide ((occLit Φ k₁ p₁).1 ≠ (occLit Φ k₂ p₂).1) ||
      ((occLit Φ k₁ p₁).2 == (occLit Φ k₂ p₂).2))

/-- Definitional unfolding of `groupsCompatible`. -/
lemma groupsCompatible_def (Φ : Sigma2ThreeSATInstance) (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) :
    groupsCompatible Φ k₁ p₁ k₂ p₂ =
      (decide (k₁ ≠ k₂) &&
        (decide ((occLit Φ k₁ p₁).1 ≠ (occLit Φ k₂ p₂).1) ||
          ((occLit Φ k₁ p₁).2 == (occLit Φ k₂ p₂).2))) := rfl

lemma groupsCompatible_symm (Φ : Sigma2ThreeSATInstance) (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) :
    groupsCompatible Φ k₁ p₁ k₂ p₂ = groupsCompatible Φ k₂ p₂ k₁ p₁ := by
  apply Bool.eq_iff_iff.mpr
  simp only [groupsCompatible_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.imp Ne.symm Eq.symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.imp Ne.symm Eq.symm⟩⟩

/-- Auxiliary predicate: `true` iff `(u, v)` is a cross-clause arc between compatible groups
`(k₁, p₁)` and `(k₂, p₂)`. -/
def crossClauseAdj (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) : Bool :=
  (List.finRange Φ.clauses.length).any fun k₁ ↦
    (List.finRange 3).any fun p₁ ↦
      (List.finRange Φ.clauses.length).any fun k₂ ↦
        (List.finRange 3).any fun p₂ ↦
          inClauseGroup Φ k₁ p₁ u && inClauseGroup Φ k₂ p₂ v &&
            groupsCompatible Φ k₁ p₁ k₂ p₂

/-- Definitional unfolding of `crossClauseAdj`. -/
lemma crossClauseAdj_def (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) :
    crossClauseAdj Φ u v =
      (List.finRange Φ.clauses.length).any fun k₁ ↦
        (List.finRange 3).any fun p₁ ↦
          (List.finRange Φ.clauses.length).any fun k₂ ↦
            (List.finRange 3).any fun p₂ ↦
              inClauseGroup Φ k₁ p₁ u && inClauseGroup Φ k₂ p₂ v &&
                groupsCompatible Φ k₁ p₁ k₂ p₂ := rfl

lemma crossClauseAdj_eq_true_iff {Φ : Sigma2ThreeSATInstance} {u v : ReductionVertex Φ} :
    crossClauseAdj Φ u v = true ↔
      ∃ k₁ p₁ k₂ p₂,
        inClauseGroup Φ k₁ p₁ u = true ∧ inClauseGroup Φ k₂ p₂ v = true ∧
          groupsCompatible Φ k₁ p₁ k₂ p₂ = true := by
  simp only [crossClauseAdj_def, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    true_and, and_assoc]

lemma crossClauseAdj_symm {Φ : Sigma2ThreeSATInstance} {u v : ReductionVertex Φ} :
    crossClauseAdj Φ u v = crossClauseAdj Φ v u := by
  rw [Bool.eq_iff_iff, crossClauseAdj_eq_true_iff, crossClauseAdj_eq_true_iff]
  constructor <;> rintro ⟨k₁, p₁, k₂, p₂, h1, h2, hc⟩ <;>
    exact ⟨k₂, p₂, k₁, p₁, h2, h1, (groupsCompatible_symm Φ k₁ p₁ k₂ p₂) ▸ hc⟩

/-- Internal gadget adjacency (binary gadgets, `Y`-variable opposite-arc pairs, and copy gadgets)
for `ReductionVertex Φ`, excluding cross-clause arcs. -/
def gadgetAdj (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) : Bool :=
  match u, v with
  | .xBin k₁ p₁ _ a, .xBin k₂ p₂ _ b =>
    decide (k₁ = k₂ ∧ p₁ = p₂) && binaryAdj a b
  | .yPair k₁ p₁ _ b₁, .yPair k₂ p₂ _ b₂ =>
    decide (k₁ = k₂ ∧ p₁ = p₂) && (b₁ != b₂)
  | .xBin k p _ a, .copyInt k₁ p₁ k₂ p₂ _ b =>
    (decide (k = k₁ ∧ p = p₁) && copyLeftIntAdj a b) ||
      (decide (k = k₂ ∧ p = p₂) && copyRightIntAdj a b)
  | .copyInt k₁ p₁ k₂ p₂ _ a, .xBin k p _ b =>
    (decide (k = k₁ ∧ p = p₁) && copyLeftIntAdj b a) ||
      (decide (k = k₂ ∧ p = p₂) && copyRightIntAdj b a)
  | .copyInt k₁ p₁ k₂ p₂ _ a, .copyInt k₁' p₁' k₂' p₂' _ b =>
    decide (k₁ = k₁' ∧ p₁ = p₁' ∧ k₂ = k₂' ∧ p₂ = p₂') && copyIntAdj a b
  | _, _ => false

/-- Definitional unfolding of `gadgetAdj`. -/
lemma gadgetAdj_def (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) :
    gadgetAdj Φ u v = match u, v with
      | .xBin k₁ p₁ _ a, .xBin k₂ p₂ _ b =>
        decide (k₁ = k₂ ∧ p₁ = p₂) && binaryAdj a b
      | .yPair k₁ p₁ _ b₁, .yPair k₂ p₂ _ b₂ =>
        decide (k₁ = k₂ ∧ p₁ = p₂) && (b₁ != b₂)
      | .xBin k p _ a, .copyInt k₁ p₁ k₂ p₂ _ b =>
        (decide (k = k₁ ∧ p = p₁) && copyLeftIntAdj a b) ||
          (decide (k = k₂ ∧ p = p₂) && copyRightIntAdj a b)
      | .copyInt k₁ p₁ k₂ p₂ _ a, .xBin k p _ b =>
        (decide (k = k₁ ∧ p = p₁) && copyLeftIntAdj b a) ||
          (decide (k = k₂ ∧ p = p₂) && copyRightIntAdj b a)
      | .copyInt k₁ p₁ k₂ p₂ _ a, .copyInt k₁' p₁' k₂' p₂' _ b =>
        decide (k₁ = k₁' ∧ p₁ = p₁' ∧ k₂ = k₂' ∧ p₂ = p₂') && copyIntAdj a b
      | _, _ => false := rfl

/-- Boolean adjacency predicate of `reductionDigraph Φ`. -/
def reductionAdj (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) : Bool :=
  gadgetAdj Φ u v || crossClauseAdj Φ u v

/-- Definitional unfolding of `reductionAdj`. -/
lemma reductionAdj_def (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) :
    reductionAdj Φ u v = (gadgetAdj Φ u v || crossClauseAdj Φ u v) := rfl

/-- The full reduction digraph `G(Φ)` on `ReductionVertex Φ`. -/
def reductionDigraph (Φ : Sigma2ThreeSATInstance) : Digraph (ReductionVertex Φ) where
  Adj u v := reductionAdj Φ u v = true

/-- Decidability of adjacency in `reductionDigraph Φ`. -/
instance instDecidableRelReductionDigraphAdj (Φ : Sigma2ThreeSATInstance) :
    DecidableRel (reductionDigraph Φ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (reductionAdj Φ u v = true))

/-- Definitional adjacency characterization of `reductionDigraph Φ`. -/
lemma reductionDigraph_adj_def (Φ : Sigma2ThreeSATInstance) (u v : ReductionVertex Φ) :
    (reductionDigraph Φ).Adj u v = (reductionAdj Φ u v = true) := rfl

/-- `reductionDigraph Φ` is loopless for every `Φ : Sigma2ThreeSATInstance`. -/
theorem reductionDigraph_isLoopless (Φ : Sigma2ThreeSATInstance) :
    (reductionDigraph Φ).IsLoopless := by
  intro v hv
  rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true] at hv
  rcases hv with hgad | hcross
  · cases v with
    | xBin k p h a =>
      simp only [gadgetAdj_def, and_self, decide_true, Bool.true_and] at hgad
      exact binaryGadget_isLoopless (reductionTarget Φ) a
        (by rw [binaryGadget_adj_def]; exact hgad)
    | yPair k p h b =>
      simp [gadgetAdj_def] at hgad
    | copyInt k₁ p₁ k₂ p₂ h a =>
      simp only [gadgetAdj_def, and_self, decide_true, Bool.true_and] at hgad
      exact copyGadgetGraph_isLoopless (reductionTarget Φ) (.inr (.inr a))
        (by rw [copyGadgetGraph_adj_def]; exact hgad)
  · rw [crossClauseAdj_eq_true_iff] at hcross
    rcases hcross with ⟨k₁, p₁, k₂, p₂, h1, h2, hc⟩
    obtain ⟨hk, _⟩ := inClauseGroup_unique h1 h2
    simp [groupsCompatible_def, hk] at hc

/-! ### 3. Local Adjacency Lemmas Inside Gadgets -/

private lemma reductionDigraph_adj_xBin_iff (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true)
    (a b : BinaryVertex (reductionTarget Φ)) :
    (reductionDigraph Φ).Adj (.xBin k p h a) (.xBin k p h b) ↔
      (binaryGadget (reductionTarget Φ)).Adj a b := by
  rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true, binaryGadget_adj_def]
  constructor
  · rintro (hgad | hcross)
    · simpa [gadgetAdj_def] using hgad
    · rw [crossClauseAdj_eq_true_iff] at hcross
      rcases hcross with ⟨k₁, p₁, k₂, p₂, h1, h2, hc⟩
      rw [inClauseGroup_xBin_iff] at h1 h2
      have hk : k₁ = k₂ := h1.1.symm.trans h2.1
      simp [groupsCompatible_def, hk] at hc
  · intro hab
    exact .inl (by simp [gadgetAdj_def, hab])

private lemma reductionDigraph_adj_copyInt_iff (Φ : Sigma2ThreeSATInstance)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true) (a b : CopyIntVertex (reductionTarget Φ)) :
    (reductionDigraph Φ).Adj (.copyInt k₁ p₁ k₂ p₂ h a) (.copyInt k₁ p₁ k₂ p₂ h b) ↔
      (copyGadgetGraph (reductionTarget Φ)).Adj (.inr (.inr a)) (.inr (.inr b)) := by
  rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true, copyGadgetGraph_adj_def]
  simp only [gadgetAdj_def, crossClauseAdj_eq_true_iff, inClauseGroup_copyInt, false_and,
    Bool.false_eq_true, exists_false, or_false, and_self, decide_true, Bool.true_and]
  rfl

private lemma reductionDigraph_adj_xBin_copyInt_left_iff (Φ : Sigma2ThreeSATInstance)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h₁ : isXOcc Φ k₁ p₁ = true) (hc : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true)
    (a : BinaryVertex (reductionTarget Φ)) (b : CopyIntVertex (reductionTarget Φ)) :
    ((reductionDigraph Φ).Adj (.xBin k₁ p₁ h₁ a) (.copyInt k₁ p₁ k₂ p₂ hc b) ↔
        (copyGadgetGraph (reductionTarget Φ)).Adj (.inl a) (.inr (.inr b))) ∧
      ((reductionDigraph Φ).Adj (.copyInt k₁ p₁ k₂ p₂ hc b) (.xBin k₁ p₁ h₁ a) ↔
        (copyGadgetGraph (reductionTarget Φ)).Adj (.inr (.inr b)) (.inl a)) := by
  have hne : k₁ ≠ k₂ := by
    simp only [isCopyPairBool_def, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Fin.ext_iff.not.mpr (Nat.ne_of_lt hc.1.1.1)
  have hncross1 : crossClauseAdj Φ (.xBin k₁ p₁ h₁ a) (.copyInt k₁ p₁ k₂ p₂ hc b) = false := by
    simp [crossClauseAdj_def]
  have hncross2 : crossClauseAdj Φ (.copyInt k₁ p₁ k₂ p₂ hc b) (.xBin k₁ p₁ h₁ a) = false := by
    simp [crossClauseAdj_def]
  rw [reductionDigraph_adj_def, reductionDigraph_adj_def, reductionAdj_def, reductionAdj_def,
    hncross1, hncross2, Bool.or_false, Bool.or_false, copyGadgetGraph_adj_def,
    copyGadgetGraph_adj_def]
  simp only [gadgetAdj_def, hne, false_and, decide_false, Bool.false_and, Bool.or_false,
    and_self, decide_true, Bool.true_and]
  exact ⟨.rfl, .rfl⟩

private lemma reductionDigraph_adj_xBin_copyInt_right_iff (Φ : Sigma2ThreeSATInstance)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h₂ : isXOcc Φ k₂ p₂ = true) (hc : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true)
    (a : BinaryVertex (reductionTarget Φ)) (b : CopyIntVertex (reductionTarget Φ)) :
    ((reductionDigraph Φ).Adj (.xBin k₂ p₂ h₂ a) (.copyInt k₁ p₁ k₂ p₂ hc b) ↔
        (copyGadgetGraph (reductionTarget Φ)).Adj (.inr (.inl a)) (.inr (.inr b))) ∧
      ((reductionDigraph Φ).Adj (.copyInt k₁ p₁ k₂ p₂ hc b) (.xBin k₂ p₂ h₂ a) ↔
        (copyGadgetGraph (reductionTarget Φ)).Adj (.inr (.inr b)) (.inr (.inl a))) := by
  have hne : k₂ ≠ k₁ := by
    simp only [isCopyPairBool_def, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Fin.ext_iff.not.mpr (Nat.ne_of_gt hc.1.1.1)
  have hncross1 : crossClauseAdj Φ (.xBin k₂ p₂ h₂ a) (.copyInt k₁ p₁ k₂ p₂ hc b) = false := by
    simp [crossClauseAdj_def]
  have hncross2 : crossClauseAdj Φ (.copyInt k₁ p₁ k₂ p₂ hc b) (.xBin k₂ p₂ h₂ a) = false := by
    simp [crossClauseAdj_def]
  rw [reductionDigraph_adj_def, reductionDigraph_adj_def, reductionAdj_def, reductionAdj_def,
    hncross1, hncross2, Bool.or_false, Bool.or_false, copyGadgetGraph_adj_def,
    copyGadgetGraph_adj_def]
  simp only [gadgetAdj_def, hne, false_and, decide_false, Bool.false_and, Bool.false_or,
    and_self, decide_true, Bool.true_and]
  exact ⟨.rfl, .rfl⟩

private lemma crossClauseAdj_eq_false_of_not_inGroup {Φ : Sigma2ThreeSATInstance}
    (u z : ReductionVertex Φ) (hu : ∀ k p, inClauseGroup Φ k p u = false) :
    crossClauseAdj Φ u z = false ∧ crossClauseAdj Φ z u = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro hc <;>
    rw [crossClauseAdj_eq_true_iff] at hc
  · rcases hc with ⟨k₁, p₁, _, _, h1, _, _⟩
    exact Bool.noConfusion ((hu k₁ p₁).symm.trans h1)
  · rcases hc with ⟨_, _, k₂, p₂, _, h2, _⟩
    exact Bool.noConfusion ((hu k₂ p₂).symm.trans h2)

private lemma reductionDigraph_xBin_internal_closed (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true)
    {a : BinaryVertex (reductionTarget Φ)} (ha : a.IsInternal) (z : ReductionVertex Φ)
    (hz : (reductionDigraph Φ).Adj (.xBin k p h a) z ∨
      (reductionDigraph Φ).Adj z (.xBin k p h a)) :
    z ∈ Set.range (ReductionVertex.xBin k p h) := by
  have hnin : ∀ k' p', inClauseGroup Φ k' p' (.xBin k p h a) = false := fun k' p' ↦ by
    apply Bool.eq_false_iff.mpr
    intro hg
    rw [inClauseGroup_xBin_iff] at hg
    rcases hg.2.2 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ha
  have hnc := crossClauseAdj_eq_false_of_not_inGroup (.xBin k p h a) z hnin
  have hno_copy : ∀ b : CopyIntVertex (reductionTarget Φ),
      copyLeftIntAdj a b = false ∧ copyRightIntAdj a b = false := fun b ↦ by
    cases a <;> simp at ha
    all_goals cases b with
      | mid v => cases v <;> exact ⟨rfl, rfl⟩
      | a1 _ | a2 _ | a3 _ | a4 _ => exact ⟨rfl, rfl⟩
  have hgad : gadgetAdj Φ (.xBin k p h a) z = true ∨
      gadgetAdj Φ z (.xBin k p h a) = true := by
    rcases hz with h1 | h1 <;> rw [reductionDigraph_adj_def, reductionAdj_def,
      Bool.or_eq_true] at h1
    · exact .inl (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.1.symm.trans h'))
    · exact .inr (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.2.symm.trans h'))
  cases z with
  | xBin kz pz hz b =>
    rcases hgad with hgad | hgad <;>
      simp only [gadgetAdj_def, Bool.and_eq_true, decide_eq_true_eq] at hgad
    · obtain ⟨rfl, rfl⟩ := hgad.1; exact ⟨b, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hgad.1; exact ⟨b, rfl⟩
  | yPair _ _ _ _ => rcases hgad with hgad | hgad <;> simp [gadgetAdj_def] at hgad
  | copyInt k₁ p₁ k₂ p₂ hc b =>
    rcases hgad with hgad | hgad <;>
      simp [gadgetAdj_def, (hno_copy b).1, (hno_copy b).2] at hgad

private lemma reductionDigraph_copyInt_strictInternal_closed (Φ : Sigma2ThreeSATInstance)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h₁ : isXOcc Φ k₁ p₁ = true) (h₂ : isXOcc Φ k₂ p₂ = true)
    (hc : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true)
    {u : CopyIntVertex (reductionTarget Φ)} (_hu : u.IsStrictInternal) (z : ReductionVertex Φ)
    (hz : (reductionDigraph Φ).Adj (.copyInt k₁ p₁ k₂ p₂ hc u) z ∨
      (reductionDigraph Φ).Adj z (.copyInt k₁ p₁ k₂ p₂ hc u)) :
    z ∈ Set.range (ReductionVertex.xBin k₁ p₁ h₁) ∪
      Set.range (ReductionVertex.xBin k₂ p₂ h₂) ∪
      Set.range (ReductionVertex.copyInt k₁ p₁ k₂ p₂ hc) := by
  have hnc := crossClauseAdj_eq_false_of_not_inGroup (.copyInt k₁ p₁ k₂ p₂ hc u) z
    (fun _ _ ↦ inClauseGroup_copyInt ..)
  have hgad : gadgetAdj Φ (.copyInt k₁ p₁ k₂ p₂ hc u) z = true ∨
      gadgetAdj Φ z (.copyInt k₁ p₁ k₂ p₂ hc u) = true := by
    rcases hz with h1 | h1 <;> rw [reductionDigraph_adj_def, reductionAdj_def,
      Bool.or_eq_true] at h1
    · exact .inl (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.1.symm.trans h'))
    · exact .inr (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.2.symm.trans h'))
  cases z with
  | xBin kz pz hz b =>
    rcases hgad with hgad | hgad <;>
      simp only [gadgetAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgad <;>
      rcases hgad with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩
    · exact .inl (.inl ⟨b, rfl⟩)
    · exact .inl (.inr ⟨b, rfl⟩)
    · exact .inl (.inl ⟨b, rfl⟩)
    · exact .inl (.inr ⟨b, rfl⟩)
  | yPair _ _ _ _ => rcases hgad with hgad | hgad <;> simp [gadgetAdj_def] at hgad
  | copyInt k₁' p₁' k₂' p₂' hc' b =>
    rcases hgad with hgad | hgad <;>
      simp only [gadgetAdj_def, Bool.and_eq_true, decide_eq_true_eq] at hgad <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hgad.1 <;> exact .inr ⟨b, rfl⟩

/-! ### 4. Completeness (`Φ.Holds → (reductionDigraph Φ).directedCliqueNum ≤ 2c - 1`) -/

private def reductionBlock (Φ : Sigma2ThreeSATInstance) : ReductionVertex Φ → ℕ
  | .xBin k p _ _ => k.1 * 3 + p.1
  | .yPair k p _ _ => 3 * Φ.clauses.length + k.1 * 3 + p.1
  | .copyInt k₁ p₁ k₂ p₂ _ _ =>
    6 * Φ.clauses.length +
      (((k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length)) + (k₂.1 * 3 + p₂.1))

private def reductionOffset (Φ : Sigma2ThreeSATInstance) (ν : Fin Φ.numX → Bool) :
    ReductionVertex Φ → ℕ
  | .xBin k p h v =>
    binaryOrderRank (reductionTarget Φ)
      (ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩) v
  | .yPair _ _ _ b' => cond b' 1 0
  | .copyInt k₁ p₁ _ _ h u =>
    have hx₁ : (occLit Φ k₁ p₁).1.1 < Φ.numX := by
      simp only [isCopyPairBool_def, Bool.and_eq_true, isXOcc_def, decide_eq_true_eq] at h
      exact h.1.1.2
    copyIntOrderRank (reductionTarget Φ) (ν ⟨(occLit Φ k₁ p₁).1.1, hx₁⟩) u

private def reductionOrderRank (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (w : ReductionVertex Φ) : ℕ :=
  reductionBlock Φ w * (8 * (reductionTarget Φ) + 20) + reductionOffset Φ ν w

private lemma reductionOffset_lt (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length) (w : ReductionVertex Φ) :
    reductionOffset Φ ν w < 8 * (reductionTarget Φ) + 20 := by
  have ht : 3 ≤ reductionTarget Φ := by simp only [reductionTarget_def]; omega
  cases w with
  | xBin k p h v =>
    have hlt := binaryOrderRank_lt_bound (reductionTarget Φ)
      (ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩) v
    dsimp only [reductionOffset]; omega
  | yPair _ _ _ b' => cases b' <;> simp [reductionOffset]
  | copyInt k₁ p₁ k₂ p₂ h u =>
    cases u with
    | mid v =>
      have hlt := binaryOrderRank_lt_bound (reductionTarget Φ)
        (ν ⟨(occLit Φ k₁ p₁).1.1, by
          simp only [isCopyPairBool_def, Bool.and_eq_true, isXOcc_def, decide_eq_true_eq] at h
          exact h.1.1.2⟩) v
      change binaryOrderRank (reductionTarget Φ) _ v < 8 * reductionTarget Φ + 20
      omega
    | a1 i =>
      have hi := i.2
      change 4 + (reductionTarget Φ - 2) + (reductionTarget Φ - 1) +
        (reductionTarget Φ - 1) + i.1 < 8 * reductionTarget Φ + 20
      omega
    | a2 i =>
      have hi := i.2
      change 4 + (reductionTarget Φ - 2) + (reductionTarget Φ - 1) +
        (reductionTarget Φ - 1) + (reductionTarget Φ - 3) + i.1 < 8 * reductionTarget Φ + 20
      omega
    | a3 i =>
      have hi := i.2
      change 4 + (reductionTarget Φ - 2) + (reductionTarget Φ - 1) +
        (reductionTarget Φ - 1) + 2 * (reductionTarget Φ - 3) + i.1 < 8 * reductionTarget Φ + 20
      omega
    | a4 i =>
      have hi := i.2
      change 4 + (reductionTarget Φ - 2) + (reductionTarget Φ - 1) +
        (reductionTarget Φ - 1) + 3 * (reductionTarget Φ - 3) + i.1 < 8 * reductionTarget Φ + 20
      omega

private lemma mul_add_eq_iff {q₁ r₁ q₂ r₂ b : ℕ} (hr₁ : r₁ < b) (hr₂ : r₂ < b)
    (heq : q₁ * b + r₁ = q₂ * b + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hb : 0 < b := Nat.zero_lt_of_lt hr₁
  rw [Nat.mul_comm q₁ b, Nat.mul_comm q₂ b] at heq
  have hmod := congrArg (· % b) heq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  have hdiv := congrArg (· / b) heq
  rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

private lemma reductionOrderRank_injective (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length) :
    Function.Injective (reductionOrderRank Φ ν) := by
  intro u v huv
  obtain ⟨hdiv, hmod⟩ := mul_add_eq_iff (reductionOffset_lt Φ ν hc u)
    (reductionOffset_lt Φ ν hc v) huv
  cases u with
  | xBin ku pu hu au =>
    cases v with
    | xBin kv pv hv av =>
      dsimp only [reductionBlock, reductionOffset] at hdiv hmod
      have hk : ku = kv := Fin.ext (by omega)
      have hp : pu = pv := Fin.ext (by omega)
      subst hk; subst hp
      exact congrArg (ReductionVertex.xBin ku pu hu) (binaryOrderRank_injective _ _ hmod)
    | yPair _ _ _ _ | copyInt _ _ _ _ _ _ => dsimp only [reductionBlock] at hdiv; omega
  | yPair ku pu hu bu =>
    cases v with
    | yPair kv pv hv bv =>
      dsimp only [reductionBlock, reductionOffset] at hdiv hmod
      have hk : ku = kv := Fin.ext (by omega)
      have hp : pu = pv := Fin.ext (by omega)
      subst hk; subst hp
      cases bu <;> cases bv <;> simp at hmod ⊢
    | xBin _ _ _ _ | copyInt _ _ _ _ _ _ => dsimp only [reductionBlock] at hdiv; omega
  | copyInt ku₁ pu₁ ku₂ pu₂ hu au =>
    cases v with
    | copyInt kv₁ pv₁ kv₂ pv₂ hv av =>
      dsimp only [reductionBlock, reductionOffset] at hdiv hmod
      have hrem1 : (ku₁.1 * 3 + pu₁.1) * (3 * Φ.clauses.length) + (ku₂.1 * 3 + pu₂.1) =
          (kv₁.1 * 3 + pv₁.1) * (3 * Φ.clauses.length) + (kv₂.1 * 3 + pv₂.1) := by omega
      obtain ⟨hq, hr⟩ := mul_add_eq_iff (by omega : ku₂.1 * 3 + pu₂.1 < 3 * Φ.clauses.length)
        (by omega : kv₂.1 * 3 + pv₂.1 < 3 * Φ.clauses.length) hrem1
      have hk₁ : ku₁ = kv₁ := Fin.ext (by omega)
      have hp₁ : pu₁ = pv₁ := Fin.ext (by omega)
      have hk₂ : ku₂ = kv₂ := Fin.ext (by omega)
      have hp₂ : pu₂ = pv₂ := Fin.ext (by omega)
      subst hk₁; subst hp₁; subst hk₂; subst hp₂
      exact congrArg (ReductionVertex.copyInt ku₁ pu₁ ku₂ pu₂ hu)
        (copyIntOrderRank_injective _ _ hmod)
    | xBin _ _ _ _ | yPair _ _ _ _ => dsimp only [reductionBlock] at hdiv; omega

@[instance_reducible]
private def reductionOrder (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length) :
    LinearOrder (ReductionVertex Φ) :=
  linearOrderOfRank (reductionOrderRank Φ ν) (reductionOrderRank_injective Φ ν hc)

private lemma reductionOrder_lt_xBin {Φ : Sigma2ThreeSATInstance} {ν : Fin Φ.numX → Bool}
    {hc : 6 < Φ.clauses.length} (k : Fin Φ.clauses.length) (p : Fin 3)
    (h : isXOcc Φ k p = true) (a b : BinaryVertex (reductionTarget Φ)) :
    (binaryGadgetOrder (reductionTarget Φ)
        (ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩)).lt a b →
      (reductionOrder Φ ν hc).lt (.xBin k p h a) (.xBin k p h b) := by
  intro hlt
  change reductionOrderRank Φ ν (.xBin k p h a) < reductionOrderRank Φ ν (.xBin k p h b)
  dsimp only [reductionOrderRank, reductionBlock, reductionOffset]
  exact Nat.add_lt_add_left hlt _

private lemma reductionOrder_lt_copyInt {Φ : Sigma2ThreeSATInstance} {ν : Fin Φ.numX → Bool}
    {hc : 6 < Φ.clauses.length} (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3)
    (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true)
    (a b : CopyIntVertex (reductionTarget Φ)) :
    (copyIntOrder (reductionTarget Φ) (ν ⟨(occLit Φ k₁ p₁).1.1, by
        simp only [isCopyPairBool_def, Bool.and_eq_true, isXOcc_def, decide_eq_true_eq] at h
        exact h.1.1.2⟩)).lt a b →
      (reductionOrder Φ ν hc).lt (.copyInt k₁ p₁ k₂ p₂ h a) (.copyInt k₁ p₁ k₂ p₂ h b) := by
  intro hlt
  change reductionOrderRank Φ ν (.copyInt k₁ p₁ k₂ p₂ h a) <
    reductionOrderRank Φ ν (.copyInt k₁ p₁ k₂ p₂ h b)
  dsimp only [reductionOrderRank, reductionBlock, reductionOffset]
  exact Nat.add_lt_add_left hlt _

private lemma backedge_xBin_unused_port_not_mem (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length)
    {S : Finset (ReductionVertex Φ)}
    (hS : ((reductionDigraph Φ).backedgeGraph (reductionOrder Φ ν hc)).IsNClique
      (2 * Φ.clauses.length) S)
    (hnoInt : ∀ k p h (v : BinaryVertex (reductionTarget Φ)),
      v.IsInternal → ReductionVertex.xBin k p h v ∉ S)
    (hnoCopy : ∀ k₁ p₁ k₂ p₂ h u, ReductionVertex.copyInt k₁ p₁ k₂ p₂ h u ∉ S)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true) :
    (if (occLit Φ k p).2 then ReductionVertex.xBin k p h .xF
      else ReductionVertex.xBin k p h .xT) ∉ S := by
  let u₀ := if (occLit Φ k p).2 then ReductionVertex.xBin k p h .xF
    else ReductionVertex.xBin k p h .xT
  intro huS
  have hsub : S ⊆ ({ReductionVertex.xBin k p h .x, ReductionVertex.xBin k p h .xF,
      ReductionVertex.xBin k p h .xT} : Finset (ReductionVertex Φ)) := by
    intro z hz
    rcases eq_or_ne z u₀ with rfl | hne
    · cases (occLit Φ k p).2 <;> simp [u₀]
    · have hadj := hS.isClique huS hz hne.symm
      rw [Digraph.backedgeGraph_adj] at hadj
      have hG : (reductionDigraph Φ).Adj u₀ z ∨ (reductionDigraph Φ).Adj z u₀ :=
        hadj.elim (fun x ↦ .inr x.2) (fun x ↦ .inl x.2)
      have hnotIn : ∀ k' p', inClauseGroup Φ k' p' u₀ = false := fun k' p' ↦ by
        apply Bool.eq_false_iff.mpr; intro hg
        cases hpol : (occLit Φ k p).2 <;>
          simp only [u₀, hpol, Bool.false_eq_true, ↓reduceIte, inClauseGroup_xBin_iff] at hg
        · obtain ⟨rfl, rfl, hv⟩ := hg
          rcases hv with h1 | ⟨ht, _⟩ | ⟨_, h3⟩
          · cases h1
          · exact Bool.noConfusion (hpol.symm.trans ht)
          · cases h3
        · obtain ⟨rfl, rfl, hv⟩ := hg
          rcases hv with h1 | ⟨_, h2⟩ | ⟨hf, _⟩
          · cases h1
          · cases h2
          · exact Bool.noConfusion (hpol.symm.trans hf)
      have hnc := crossClauseAdj_eq_false_of_not_inGroup u₀ z hnotIn
      have hgad : gadgetAdj Φ u₀ z = true ∨ gadgetAdj Φ z u₀ = true := by
        rcases hG with h1 | h1 <;>
          rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true] at h1
        · exact .inl (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.1.symm.trans h'))
        · exact .inr (h1.resolve_right fun h' ↦ Bool.noConfusion (hnc.2.symm.trans h'))
      cases z with
      | xBin kz pz hz' v =>
        have hk : kz = k ∧ pz = p := by
          cases hpol : (occLit Φ k p).2 <;> simp only [u₀, hpol, Bool.false_eq_true,
            ↓reduceIte] at hgad <;> rcases hgad with hg | hg <;>
            simp only [gadgetAdj_def, Bool.and_eq_true, decide_eq_true_eq] at hg
          · exact ⟨hg.1.1.symm, hg.1.2.symm⟩
          · exact hg.1
          · exact ⟨hg.1.1.symm, hg.1.2.symm⟩
          · exact hg.1
        obtain ⟨rfl, rfl⟩ := hk
        have hnotInt : ¬ v.IsInternal := fun hi ↦ hnoInt kz pz hz' v hi hz
        rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal hnotInt with rfl | rfl | rfl <;>
          simp
      | yPair _ _ _ _ =>
        cases hpol : (occLit Φ k p).2 <;> rcases hgad with hg | hg <;>
          simp [u₀, hpol, gadgetAdj_def] at hg
      | copyInt k₁ p₁ k₂ p₂ hc' v => exact (hnoCopy k₁ p₁ k₂ p₂ hc' v hz).elim
  have hcard : S.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [hS.card_eq] at hcard; omega

private lemma reductionDigraph_copyInt_midPort_not_mem (Φ : Sigma2ThreeSATInstance)
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length)
    {S : Finset (ReductionVertex Φ)}
    (hS : ((reductionDigraph Φ).backedgeGraph (reductionOrder Φ ν hc)).IsNClique
      (reductionTarget Φ + 1) S)
    (hnoBinInt : ∀ k p h (v : BinaryVertex (reductionTarget Φ)),
      v.IsInternal → ReductionVertex.xBin k p h v ∉ S)
    (hnoStrict : ∀ k₁ p₁ k₂ p₂ h (u : CopyIntVertex (reductionTarget Φ)),
      u.IsStrictInternal → ReductionVertex.copyInt k₁ p₁ k₂ p₂ h u ∉ S)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true) (v : BinaryVertex (reductionTarget Φ))
    (hv : v.IsPort) :
    ReductionVertex.copyInt k₁ p₁ k₂ p₂ h (.mid v) ∉ S := by
  have ht9 : 9 ≤ reductionTarget Φ := by simp only [reductionTarget_def]; omega
  have hcp := h
  simp only [isCopyPairBool_def, Bool.and_eq_true, decide_eq_true_eq] at hcp
  refine copyInt_midPort_not_mem_clique ht9 (ReductionVertex.xBin k₁ p₁ hcp.1.1.2)
    (ReductionVertex.xBin k₂ p₂ hcp.1.2) (ReductionVertex.copyInt k₁ p₁ k₂ p₂ h) hv hS
    fun z hzS hbz ↦ ?_
  rw [Digraph.backedgeGraph_adj] at hbz
  have hG : (reductionDigraph Φ).Adj (.copyInt k₁ p₁ k₂ p₂ h (.mid v)) z ∨
      (reductionDigraph Φ).Adj z (.copyInt k₁ p₁ k₂ p₂ h (.mid v)) :=
    hbz.elim (fun x ↦ .inr x.2) (fun x ↦ .inl x.2)
  have hnc := crossClauseAdj_eq_false_of_not_inGroup
    (.copyInt k₁ p₁ k₂ p₂ h (.mid v)) z (fun _ _ ↦ inClauseGroup_copyInt ..)
  have hgad : gadgetAdj Φ (.copyInt k₁ p₁ k₂ p₂ h (.mid v)) z = true ∨
      gadgetAdj Φ z (.copyInt k₁ p₁ k₂ p₂ h (.mid v)) = true := by
    rcases hG with hG' | hG' <;>
      rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true] at hG'
    · exact .inl (hG'.resolve_right fun h' ↦ Bool.noConfusion (hnc.1.symm.trans h'))
    · exact .inr (hG'.resolve_right fun h' ↦ Bool.noConfusion (hnc.2.symm.trans h'))
  cases z with
  | xBin kz pz hz' b =>
    have hk : (kz = k₁ ∧ pz = p₁) ∨ (kz = k₂ ∧ pz = p₂) := by
      rcases hgad with hg | hg <;>
        simp only [gadgetAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
      · exact hg.imp And.left And.left
      · exact hg.imp And.left And.left
    have hnoPort : ¬ b.IsInternal := fun hb ↦ hnoBinInt kz pz hz' b hb hzS
    rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal hnoPort with rfl | rfl | rfl <;>
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | yPair _ _ _ _ => rcases hgad with hg | hg <;> simp [gadgetAdj_def] at hg
  | copyInt k₁' p₁' k₂' p₂' hc' b =>
    have hkeq : k₁ = k₁' ∧ p₁ = p₁' ∧ k₂ = k₂' ∧ p₂ = p₂' := by
      rcases hgad with hg | hg <;>
        simp only [gadgetAdj_def, Bool.and_eq_true, decide_eq_true_eq] at hg
      · exact hg.1
      · exact ⟨hg.1.1.symm, hg.1.2.1.symm, hg.1.2.2.1.symm, hg.1.2.2.2.symm⟩
    rcases hkeq with ⟨rfl, rfl, rfl, rfl⟩
    have hb_ni : ¬ b.IsStrictInternal := fun hbi ↦ hnoStrict k₁ p₁ k₂ p₂ hc' b hbi hzS
    rcases CopyIntVertex.eq_mid_port_of_not_isStrictInternal hb_ni with rfl | rfl | rfl <;> simp

private lemma reductionDigraph_no_diff_slot (Φ : Sigma2ThreeSATInstance)
    (l : LinearOrder (ReductionVertex Φ)) {S : Finset (ReductionVertex Φ)}
    (hcliq : ((reductionDigraph Φ).backedgeGraph l).IsClique (S : Set (ReductionVertex Φ)))
    {k : Fin Φ.clauses.length} {w₁ w₂ : ReductionVertex Φ} {p₁ p₂ : Fin 3}
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hp : p₁ ≠ p₂)
    (hg1 : inClauseGroup Φ k p₁ w₁ = true) (hg2 : inClauseGroup Φ k p₂ w₂ = true) : False := by
  have hne : w₁ ≠ w₂ := fun heq ↦ hp (inClauseGroup_unique hg1 (heq ▸ hg2)).2
  have hadj := hcliq hw₁ hw₂ hne
  rw [Digraph.backedgeGraph_adj] at hadj
  have hG : (reductionDigraph Φ).Adj w₁ w₂ ∨ (reductionDigraph Φ).Adj w₂ w₁ :=
    hadj.elim (fun x ↦ .inr x.2) (fun x ↦ .inl x.2)
  have hcross_no : crossClauseAdj Φ w₁ w₂ = false ∧ crossClauseAdj Φ w₂ w₁ = false := by
    constructor <;> apply Bool.eq_false_iff.mpr <;> intro hc' <;>
      rw [crossClauseAdj_eq_true_iff] at hc'
    · rcases hc' with ⟨ka, pa, kb, pb, ha', hb', hcomp⟩
      obtain ⟨rfl, _⟩ := inClauseGroup_unique hg1 ha'
      obtain ⟨rfl, _⟩ := inClauseGroup_unique hg2 hb'
      simp [groupsCompatible_def] at hcomp
    · rcases hc' with ⟨ka, pa, kb, pb, ha', hb', hcomp⟩
      obtain ⟨rfl, _⟩ := inClauseGroup_unique hg2 ha'
      obtain ⟨rfl, _⟩ := inClauseGroup_unique hg1 hb'
      simp [groupsCompatible_def] at hcomp
  have hgad : gadgetAdj Φ w₁ w₂ = true ∨ gadgetAdj Φ w₂ w₁ = true := by
    rcases hG with h1 | h1 <;>
      rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true] at h1
    · exact .inl (h1.resolve_right fun h' ↦ Bool.noConfusion (hcross_no.1.symm.trans h'))
    · exact .inr (h1.resolve_right fun h' ↦ Bool.noConfusion (hcross_no.2.symm.trans h'))
  cases w₁ with
  | copyInt _ _ _ _ _ _ => simp at hg1
  | xBin _ _ _ _ =>
    rw [inClauseGroup_xBin_iff] at hg1; obtain ⟨rfl, rfl, _⟩ := hg1
    cases w₂ with
    | copyInt _ _ _ _ _ _ => simp at hg2
    | yPair _ _ _ _ => rcases hgad with hg | hg <;> simp [gadgetAdj_def] at hg
    | xBin _ _ _ _ =>
      rw [inClauseGroup_xBin_iff] at hg2; obtain ⟨rfl, rfl, _⟩ := hg2
      rcases hgad with hg | hg <;> simp [gadgetAdj_def, hp, hp.symm] at hg
  | yPair _ _ _ _ =>
    rw [inClauseGroup_yPair_iff] at hg1; obtain ⟨rfl, rfl⟩ := hg1
    cases w₂ with
    | copyInt _ _ _ _ _ _ => simp at hg2
    | xBin _ _ _ _ => rcases hgad with hg | hg <;> simp [gadgetAdj_def] at hg
    | yPair _ _ _ _ =>
      rw [inClauseGroup_yPair_iff] at hg2; obtain ⟨rfl, rfl⟩ := hg2
      rcases hgad with hg | hg <;> simp [gadgetAdj_def, hp, hp.symm] at hg

private lemma reductionDigraph_group_card_le_two (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) :
    (Finset.univ.filter fun w : ReductionVertex Φ ↦
      inClauseGroup Φ k p w = true).card ≤ 2 := by
  classical
  by_cases hx : isXOcc Φ k p = true
  · have hsub_pair : (Finset.univ.filter fun w : ReductionVertex Φ ↦
        inClauseGroup Φ k p w = true) ⊆
        ({ReductionVertex.xBin k p hx .x,
          if (occLit Φ k p).2 then ReductionVertex.xBin k p hx .xT
          else ReductionVertex.xBin k p hx .xF} : Finset (ReductionVertex Φ)) := by
      intro w hw
      have hgw := (Finset.mem_filter.mp hw).2
      cases w with
      | copyInt _ _ _ _ _ _ => simp at hgw
      | yPair kw pw hw' b =>
        rw [inClauseGroup_yPair_iff] at hgw
        obtain ⟨rfl, rfl⟩ := hgw
        exact absurd (hx.symm.trans hw') Bool.noConfusion
      | xBin kw pw hw' v =>
        rw [inClauseGroup_xBin_iff] at hgw
        obtain ⟨rfl, rfl, hv⟩ := hgw
        cases hpol : (occLit Φ kw pw).2
        · rcases hv with rfl | ⟨ht, rfl⟩ | ⟨_, rfl⟩
          · simp
          · exact absurd (hpol.symm.trans ht) Bool.noConfusion
          · simp
        · rcases hv with rfl | ⟨_, rfl⟩ | ⟨hf, rfl⟩
          · simp
          · simp
          · exact absurd (hpol.symm.trans hf) Bool.noConfusion
    exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
  · have hxf : isXOcc Φ k p = false := Bool.eq_false_iff.mpr hx
    have hsub_pair : (Finset.univ.filter fun w : ReductionVertex Φ ↦
        inClauseGroup Φ k p w = true) ⊆
        ({ReductionVertex.yPair k p hxf false,
          ReductionVertex.yPair k p hxf true} : Finset (ReductionVertex Φ)) := by
      intro w hw
      have hgw := (Finset.mem_filter.mp hw).2
      cases w with
      | copyInt _ _ _ _ _ _ => simp at hgw
      | xBin kw pw hw' v =>
        rw [inClauseGroup_xBin_iff] at hgw
        obtain ⟨rfl, rfl, _⟩ := hgw
        exact absurd (hw'.symm.trans hxf) Bool.noConfusion
      | yPair kw pw hw' b =>
        rw [inClauseGroup_yPair_iff] at hgw
        obtain ⟨rfl, rfl⟩ := hgw
        cases b <;> simp
    exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two

private lemma reductionDigraph_xBin_noBinInt {Φ : Sigma2ThreeSATInstance}
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length)
    {S : Finset (ReductionVertex Φ)}
    (hS : ((reductionDigraph Φ).backedgeGraph (reductionOrder Φ ν hc)).IsNClique
      (reductionTarget Φ + 1) S)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true)
    (v : BinaryVertex (reductionTarget Φ)) (hv : v.IsInternal) :
    ReductionVertex.xBin k p h v ∉ S :=
  binaryGadget_internal_not_mem_clique (by simp [reductionTarget_def]; omega)
    (ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩)
    (ReductionVertex.xBin k p h) (xBin_injective Φ k p h)
    (reductionDigraph_adj_xBin_iff Φ k p h) (reductionOrder_lt_xBin k p h)
    (fun a ha z hz ↦ reductionDigraph_xBin_internal_closed Φ k p h ha z hz) hS hv

private lemma reductionDigraph_copyInt_noStrict {Φ : Sigma2ThreeSATInstance}
    (ν : Fin Φ.numX → Bool) (hc : 6 < Φ.clauses.length)
    {S : Finset (ReductionVertex Φ)}
    (hS : ((reductionDigraph Φ).backedgeGraph (reductionOrder Φ ν hc)).IsNClique
      (reductionTarget Φ + 1) S)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h : isCopyPairBool Φ k₁ p₁ k₂ p₂ = true)
    (u : CopyIntVertex (reductionTarget Φ)) (hu : u.IsStrictInternal) :
    ReductionVertex.copyInt k₁ p₁ k₂ p₂ h u ∉ S := by
  have hcp := h
  simp only [isCopyPairBool_def, Bool.and_eq_true, decide_eq_true_eq] at hcp
  have hne : k₁ ≠ k₂ := Fin.ext_iff.not.mpr (Nat.ne_of_lt hcp.1.1.1)
  have hν_eq : ν ⟨(occLit Φ k₂ p₂).1.1, by simpa [isXOcc_def] using hcp.1.2⟩ =
      ν ⟨(occLit Φ k₁ p₁).1.1, by simpa [isXOcc_def] using hcp.1.1.2⟩ :=
    congrArg ν (Fin.ext (congrArg Fin.val hcp.2).symm)
  have hord₂ : ∀ a b : BinaryVertex (reductionTarget Φ),
      (binaryGadgetOrder (reductionTarget Φ)
        (ν ⟨(occLit Φ k₁ p₁).1.1, by simpa [isXOcc_def] using hcp.1.1.2⟩)).lt a b →
      (reductionOrder Φ ν hc).lt (.xBin k₂ p₂ hcp.1.2 a) (.xBin k₂ p₂ hcp.1.2 b) :=
    fun a b hlt ↦ reductionOrder_lt_xBin k₂ p₂ hcp.1.2 a b (hν_eq ▸ hlt)
  refine copyInt_strictInternal_not_mem_clique (by simp [reductionTarget_def]; omega)
    (ν ⟨(occLit Φ k₁ p₁).1.1, by simpa [isXOcc_def] using hcp.1.1.2⟩)
    (ReductionVertex.xBin k₁ p₁ hcp.1.1.2) (ReductionVertex.xBin k₂ p₂ hcp.1.2)
    (ReductionVertex.copyInt k₁ p₁ k₂ p₂ h)
    (xBin_injective Φ k₁ p₁ hcp.1.1.2) (xBin_injective Φ k₂ p₂ hcp.1.2)
    (copyInt_injective Φ k₁ p₁ k₂ p₂ h)
    (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq; exact hne rfl)
    (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq)
    (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq)
    (reductionDigraph_adj_xBin_iff Φ k₁ p₁ hcp.1.1.2)
    (reductionDigraph_adj_xBin_iff Φ k₂ p₂ hcp.1.2)
    (reductionDigraph_adj_copyInt_iff Φ k₁ p₁ k₂ p₂ h)
    (reductionDigraph_adj_xBin_copyInt_left_iff Φ k₁ p₁ k₂ p₂ hcp.1.1.2 h)
    (reductionDigraph_adj_xBin_copyInt_right_iff Φ k₁ p₁ k₂ p₂ hcp.1.2 h)
    (reductionOrder_lt_xBin k₁ p₁ hcp.1.1.2) hord₂ (reductionOrder_lt_copyInt k₁ p₁ k₂ p₂ h)
    (fun a ha z hz ↦
      reductionDigraph_copyInt_strictInternal_closed Φ k₁ p₁ k₂ p₂ hcp.1.1.2 hcp.1.2 h ha z hz)
    hS hu

/-- **Completeness**: if `6 < Φ.clauses.length` and `Φ.Holds`, then
`(reductionDigraph Φ).directedCliqueNum ≤ 2 * Φ.clauses.length - 1`. -/
theorem reductionDigraph_complete {Φ : Sigma2ThreeSATInstance}
    (hc : 6 < Φ.clauses.length) (hHolds : Φ.Holds) :
    (reductionDigraph Φ).directedCliqueNum ≤ reductionTarget Φ := by
  classical
  obtain ⟨ν, hν⟩ := hHolds
  let l := reductionOrder Φ ν hc
  refine Digraph.directedCliqueNum_le_of_cliqueFree l ?_
  intro S hS
  have hS_eq : reductionTarget Φ + 1 = 2 * Φ.clauses.length := by rw [reductionTarget_def]; omega
  have hS2 : ((reductionDigraph Φ).backedgeGraph l).IsNClique (2 * Φ.clauses.length) S :=
    hS_eq ▸ hS
  have hnoBinInt := reductionDigraph_xBin_noBinInt ν hc hS
  have hnoStrict := reductionDigraph_copyInt_noStrict ν hc hS
  have hnoCopy : ∀ k₁ p₁ k₂ p₂ h (u : CopyIntVertex (reductionTarget Φ)),
      ReductionVertex.copyInt k₁ p₁ k₂ p₂ h u ∉ S := fun k₁ p₁ k₂ p₂ h u ↦ by
    by_cases hu_int : u.IsStrictInternal
    · exact hnoStrict k₁ p₁ k₂ p₂ h u hu_int
    · obtain rfl | rfl | rfl := CopyIntVertex.eq_mid_port_of_not_isStrictInternal hu_int <;>
        exact reductionDigraph_copyInt_midPort_not_mem Φ ν hc hS hnoBinInt hnoStrict k₁ p₁ k₂ p₂ h
          _ (by simp)
  have hmem_group : ∀ w ∈ S, ∃ (k : Fin Φ.clauses.length) (p : Fin 3),
      inClauseGroup Φ k p w = true := fun w hw ↦ by
    cases w with
    | xBin k p h v =>
      have hni : ¬ v.IsInternal := fun hi ↦ hnoBinInt k p h v hi hw
      have hnu := backedge_xBin_unused_port_not_mem Φ ν hc hS2 hnoBinInt hnoCopy k p h
      rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal hni with rfl | rfl | rfl
      · exact ⟨k, p, (inClauseGroup_xBin_iff Φ k k p p h .x).mpr ⟨rfl, rfl, .inl rfl⟩⟩
      · cases hpol : (occLit Φ k p).2
        · exact ⟨k, p, (inClauseGroup_xBin_iff Φ k k p p h .xF).mpr
            ⟨rfl, rfl, .inr (.inr ⟨hpol, rfl⟩)⟩⟩
        · exfalso; simp only [hpol, ↓reduceIte] at hnu; exact hnu hw
      · cases hpol : (occLit Φ k p).2
        · exfalso; simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hnu; exact hnu hw
        · exact ⟨k, p, (inClauseGroup_xBin_iff Φ k k p p h .xT).mpr
            ⟨rfl, rfl, .inr (.inl ⟨hpol, rfl⟩)⟩⟩
    | yPair k p h b =>
      exact ⟨k, p, (inClauseGroup_yPair_iff Φ k k p p h b).mpr ⟨rfl, rfl⟩⟩
    | copyInt k₁ p₁ k₂ p₂ h u => exact (hnoCopy k₁ p₁ k₂ p₂ h u hw).elim
  have hno_diff_p : ∀ {k : Fin Φ.clauses.length} {w₁ w₂ : ReductionVertex Φ} {p₁ p₂ : Fin 3},
      w₁ ∈ S → w₂ ∈ S → p₁ ≠ p₂ →
      inClauseGroup Φ k p₁ w₁ = true → inClauseGroup Φ k p₂ w₂ = true → False :=
    fun hw₁ hw₂ hp hg1 hg2 ↦ reductionDigraph_no_diff_slot Φ l hS.isClique hw₁ hw₂ hp hg1 hg2
  have hclause_card : ∀ k : Fin Φ.clauses.length,
      (S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true).card ≤ 2 := fun k ↦ by
    let Sk := S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true
    by_cases hneSk : Sk.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hneSk
      obtain ⟨hw₀S, p₀, hp₀⟩ := Finset.mem_filter.mp hw₀
      have hsub_p₀ : ∀ w ∈ Sk, inClauseGroup Φ k p₀ w = true := fun w hw ↦ by
        obtain ⟨hwS, p, hp⟩ := Finset.mem_filter.mp hw
        rcases eq_or_ne p p₀ with rfl | hpp₀
        · exact hp
        · exact (hno_diff_p hwS hw₀S hpp₀ hp hp₀).elim
      exact (Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hsub_p₀ w hw⟩).trans (reductionDigraph_group_card_le_two Φ k p₀)
    · change Sk.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hneSk, Finset.card_empty]
      exact Nat.zero_le 2
  have hS_split : S = (Finset.univ : Finset (Fin Φ.clauses.length)).biUnion fun k ↦
      S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hw ↦ let ⟨k, p, hp⟩ := hmem_group w hw; ⟨k, hw, p, hp⟩, fun ⟨_, hw, _⟩ ↦ hw⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin Φ.clauses.length)) fun k ↦
      S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true := fun k₁ _ k₂ _ hk₁₂ ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨_, p₁, hp₁⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, p₂, hp₂⟩ := Finset.mem_filter.mp hw2
    exact hk₁₂ (inClauseGroup_unique hp₁ hp₂).1
  have hclause_two : ∀ k : Fin Φ.clauses.length,
      (S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true).card = 2 := by
    by_contra hnot; push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot
    have hlt_sum : S.card < ∑ _k : Fin Φ.clauses.length, 2 := by
      conv_lhs => rw [hS_split, Finset.card_biUnion hdisj]
      exact Finset.sum_lt_sum (fun k _ ↦ hclause_card k)
        ⟨k₀, Finset.mem_univ _, Nat.lt_of_le_of_ne (hclause_card k₀) hk₀⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    have := hS2.card_eq; omega
  have hclause_sel : ∀ k : Fin Φ.clauses.length,
      ∃ p : Fin 3, ∀ w, inClauseGroup Φ k p w = true → w ∈ S := fun k ↦ by
    have hc2 : (S.filter fun w ↦ ∃ p : Fin 3, inClauseGroup Φ k p w = true).card = 2 :=
      hclause_two k
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hc2]; exact Nat.zero_lt_two)
    obtain ⟨hw₀S, p, hp⟩ := Finset.mem_filter.mp hw₀
    refine ⟨p, fun w hgw ↦ ?_⟩
    have hsub_all : S.filter (fun u ↦ ∃ q : Fin 3, inClauseGroup Φ k q u = true) ⊆
        Finset.univ.filter (fun u ↦ inClauseGroup Φ k p u = true) := fun u hu ↦ by
      obtain ⟨huS, q, hqu⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      by_cases hqp : q = p
      · exact hqp ▸ hqu
      · exact (hno_diff_p huS hw₀S hqp hqu hp).elim
    have hcard_grp := reductionDigraph_group_card_le_two Φ k p
    have heq_finset := Finset.eq_of_subset_of_card_le hsub_all (by omega)
    have hw_mem : w ∈ Finset.univ.filter (fun u ↦ inClauseGroup Φ k p u = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgw⟩
    rw [← heq_finset] at hw_mem
    exact (Finset.mem_filter.mp hw_mem).1
  let pk : Fin Φ.clauses.length → Fin 3 := fun k ↦ (hclause_sel k).choose
  have hpk : ∀ k w, inClauseGroup Φ k (pk k) w = true → w ∈ S := fun k ↦
    (hclause_sel k).choose_spec
  let μ : Fin Φ.numY → Bool := fun j ↦
    if hex : ∃ k : Fin Φ.clauses.length, isXOcc Φ k (pk k) = false ∧
        (occLit Φ k (pk k)).1.1 = Φ.numX + j.1
    then (occLit Φ hex.choose (pk hex.choose)).2
    else false
  refine hν ⟨μ, fun c hc_mem ↦ ?_⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hc_mem
  let k' : Fin Φ.clauses.length := ⟨k, hk_lt⟩
  let p := pk k'
  have hsat_lit : qbfAssign ν μ (occLit Φ k' p).1.1 = (occLit Φ k' p).2 := by
    by_cases hx : isXOcc Φ k' p = true
    · have hx_lt : (occLit Φ k' p).1.1 < Φ.numX := by simpa [isXOcc_def] using hx
      have hmem_x : ReductionVertex.xBin k' p hx .x ∈ S :=
        hpk k' _ ((inClauseGroup_xBin_iff Φ k' k' p p hx .x).mpr ⟨rfl, rfl, .inl rfl⟩)
      have hν_val : ν ⟨(occLit Φ k' p).1.1, hx_lt⟩ = (occLit Φ k' p).2 := by
        cases hpol : (occLit Φ k' p).2
        · have hmem_xF : ReductionVertex.xBin k' p hx .xF ∈ S :=
            hpk k' _ ((inClauseGroup_xBin_iff Φ k' k' p p hx .xF).mpr
              ⟨rfl, rfl, .inr (.inr ⟨hpol, rfl⟩)⟩)
          have hadj := hS.isClique hmem_x hmem_xF (by simp)
          rw [Digraph.backedgeGraph_adj] at hadj
          refine (binaryGadget_backedgeGraph_adj_x_xF_iff (reductionTarget Φ) _).mp ?_
          rw [Digraph.backedgeGraph_adj]
          rcases hadj with ⟨_, h21⟩ | ⟨hlt, h12⟩
          · exfalso
            have hbad := (reductionDigraph_adj_xBin_iff Φ k' p hx .xF .x).mp h21
            rw [binaryGadget_adj_def, binaryAdj_def] at hbad; exact Bool.noConfusion hbad
          · refine .inr ⟨?_, (reductionDigraph_adj_xBin_iff Φ k' p hx .x .xF).mp h12⟩
            change reductionOrderRank Φ ν (.xBin k' p hx .xF) <
              reductionOrderRank Φ ν (.xBin k' p hx .x) at hlt
            dsimp only [reductionOrderRank, reductionBlock, reductionOffset] at hlt
            exact Nat.lt_of_add_lt_add_left hlt
        · have hmem_xT : ReductionVertex.xBin k' p hx .xT ∈ S :=
            hpk k' _ ((inClauseGroup_xBin_iff Φ k' k' p p hx .xT).mpr
              ⟨rfl, rfl, .inr (.inl ⟨hpol, rfl⟩)⟩)
          have hadj := hS.isClique hmem_x hmem_xT (by simp)
          rw [Digraph.backedgeGraph_adj] at hadj
          refine (binaryGadget_backedgeGraph_adj_x_xT_iff (reductionTarget Φ) _).mp ?_
          rw [Digraph.backedgeGraph_adj]
          rcases hadj with ⟨hlt, h21⟩ | ⟨_, h12⟩
          · refine .inl ⟨?_, (reductionDigraph_adj_xBin_iff Φ k' p hx .xT .x).mp h21⟩
            change reductionOrderRank Φ ν (.xBin k' p hx .x) <
              reductionOrderRank Φ ν (.xBin k' p hx .xT) at hlt
            dsimp only [reductionOrderRank, reductionBlock, reductionOffset] at hlt
            exact Nat.lt_of_add_lt_add_left hlt
          · exfalso
            have hbad := (reductionDigraph_adj_xBin_iff Φ k' p hx .x .xT).mp h12
            rw [binaryGadget_adj_def, binaryAdj_def] at hbad; exact Bool.noConfusion hbad
      rw [qbfAssign_left ν μ ⟨(occLit Φ k' p).1.1, hx_lt⟩]
      exact hν_val
    · have hxf : isXOcc Φ k' p = false := Bool.eq_false_iff.mpr hx
      have hy_ge : Φ.numX ≤ (occLit Φ k' p).1.1 := by simpa [isXOcc_def] using hxf
      have hy_lt : (occLit Φ k' p).1.1 - Φ.numX < Φ.numY := by
        have := (occLit Φ k' p).1.2; omega
      let j : Fin Φ.numY := ⟨(occLit Φ k' p).1.1 - Φ.numX, hy_lt⟩
      have hex : ∃ k₁ : Fin Φ.clauses.length, isXOcc Φ k₁ (pk k₁) = false ∧
          (occLit Φ k₁ (pk k₁)).1.1 = Φ.numX + j.1 :=
        ⟨k', hxf, by change (occLit Φ k' p).1.1 = Φ.numX + ((occLit Φ k' p).1.1 - Φ.numX); omega⟩
      have hj_val : (occLit Φ k' p).1.1 = Φ.numX + j.1 := by
        change (occLit Φ k' p).1.1 = Φ.numX + ((occLit Φ k' p).1.1 - Φ.numX); omega
      have hμ_val : μ j = (occLit Φ k' p).2 := by
        dsimp only [μ]
        rw [dite_eq_left hex]
        set k₀ := hex.choose
        have hk₀_spec := hex.choose_spec
        by_cases hkk₀ : k₀ = k'
        · rw [hkk₀]
        · have hmem1 : ReductionVertex.yPair k' p hxf false ∈ S :=
            hpk k' _ ((inClauseGroup_yPair_iff Φ k' k' p p hxf false).mpr ⟨rfl, rfl⟩)
          have hmem2 : ReductionVertex.yPair k₀ (pk k₀) hk₀_spec.1 false ∈ S :=
            hpk k₀ _ ((inClauseGroup_yPair_iff Φ k₀ k₀ (pk k₀) (pk k₀) hk₀_spec.1 false).mpr
              ⟨rfl, rfl⟩)
          have hne12 : ReductionVertex.yPair k' p hxf false ≠
              ReductionVertex.yPair k₀ (pk k₀) hk₀_spec.1 false := fun heq ↦
            hkk₀ (inClauseGroup_unique ((inClauseGroup_yPair_iff Φ k' k' p p hxf false).mpr
              ⟨rfl, rfl⟩) (heq ▸ (inClauseGroup_yPair_iff Φ k₀ k₀ (pk k₀) (pk k₀) hk₀_spec.1
                false).mpr ⟨rfl, rfl⟩)).1.symm
          have hadj := hS.isClique hmem1 hmem2 hne12
          rw [Digraph.backedgeGraph_adj] at hadj
          have hG : (reductionDigraph Φ).Adj (.yPair k' p hxf false)
              (.yPair k₀ (pk k₀) hk₀_spec.1 false) ∨
              (reductionDigraph Φ).Adj (.yPair k₀ (pk k₀) hk₀_spec.1 false)
                (.yPair k' p hxf false) :=
            hadj.elim (fun x ↦ .inr x.2) (fun x ↦ .inl x.2)
          have hcross : crossClauseAdj Φ (.yPair k' p hxf false)
              (.yPair k₀ (pk k₀) hk₀_spec.1 false) = true := by
            rcases hG with h1 | h1 <;> rw [reductionDigraph_adj_def, reductionAdj_def,
              Bool.or_eq_true] at h1
            · exact h1.resolve_left fun hg ↦ by simp [gadgetAdj_def, Ne.symm hkk₀] at hg
            · rw [crossClauseAdj_symm]
              exact h1.resolve_left fun hg ↦ by simp [gadgetAdj_def, hkk₀] at hg
          rw [crossClauseAdj_eq_true_iff] at hcross
          rcases hcross with ⟨ka, pa, kb, pb, ha', hb', hcomp⟩
          obtain ⟨rfl, rfl⟩ := inClauseGroup_unique
            ((inClauseGroup_yPair_iff Φ k' k' p p hxf false).mpr ⟨rfl, rfl⟩) ha'
          obtain ⟨rfl, rfl⟩ := inClauseGroup_unique
            ((inClauseGroup_yPair_iff Φ k₀ k₀ (pk k₀) (pk k₀) hk₀_spec.1 false).mpr
              ⟨rfl, rfl⟩) hb'
          have hveq : (occLit Φ k₀ (pk k₀)).1 = (occLit Φ k' p).1 :=
            Fin.ext (hk₀_spec.2.trans hj_val.symm)
          simp only [groupsCompatible_def, hveq, ne_eq, not_true_eq_false, decide_false,
            Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcomp
          exact hcomp.2.symm
      rw [hj_val, qbfAssign_right]; exact hμ_val
  rw [ThreeSATClause.satisfies_iff]
  rcases fin3_cases p with hp | hp | hp
  · left; simpa [p, hp, occLit_zero] using hsat_lit
  · right; left; simpa [p, hp, occLit_one] using hsat_lit
  · right; right; simpa [p, hp, occLit_two] using hsat_lit

/-! ### 5. Soundness (`(reductionDigraph Φ).directedCliqueNum ≤ 2c - 1 → Φ.Holds`) -/

private lemma reductionDigraph_not_adj_xF_x (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true) :
    ¬ (reductionDigraph Φ).Adj (.xBin k p h .xF) (.xBin k p h .x) := by
  rw [reductionDigraph_adj_xBin_iff, binaryGadget_adj_def, binaryAdj_def]; simp

private lemma reductionDigraph_not_adj_x_xT (Φ : Sigma2ThreeSATInstance)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true) :
    ¬ (reductionDigraph Φ).Adj (.xBin k p h .x) (.xBin k p h .xT) := by
  rw [reductionDigraph_adj_xBin_iff, binaryGadget_adj_def, binaryAdj_def]; simp

/-- **Soundness**: for any `Φ : Sigma2ThreeSATInstance` with `Φ.IsDistinctVar` and
`6 < Φ.clauses.length`, `(reductionDigraph Φ).directedCliqueNum ≤ 2 * Φ.clauses.length - 1`
implies `Φ.Holds`. -/
theorem reductionDigraph_sound {Φ : Sigma2ThreeSATInstance}
    (hdist : Φ.IsDistinctVar) (hc : 6 < Φ.clauses.length)
    (hle : (reductionDigraph Φ).directedCliqueNum ≤ reductionTarget Φ) : Φ.Holds := by
  classical
  obtain ⟨l, hcf⟩ := Digraph.directedCliqueNum_le_iff.mp hle
  have ht2 : 2 ≤ reductionTarget Φ := by simp only [reductionTarget_def]; omega
  have ht3 : 3 ≤ reductionTarget Φ := by simp only [reductionTarget_def]; omega
  let ν : Fin Φ.numX → Bool := fun i ↦
    decide (∃ (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true),
      (occLit Φ k p).1.1 = i.1 ∧
        ((reductionDigraph Φ).backedgeGraph l).Adj (.xBin k p h .x) (.xBin k p h .xT))
  have hagree_lt : ∀ (ka : Fin Φ.clauses.length) (pa : Fin 3) (ha : isXOcc Φ ka pa = true)
      (kb : Fin Φ.clauses.length) (pb : Fin 3) (hb : isXOcc Φ kb pb = true),
      ka.1 < kb.1 → (occLit Φ ka pa).1 = (occLit Φ kb pb).1 →
      (((reductionDigraph Φ).backedgeGraph l).Adj (.xBin ka pa ha .x) (.xBin ka pa ha .xT) ↔
        ((reductionDigraph Φ).backedgeGraph l).Adj (.xBin kb pb hb .x) (.xBin kb pb hb .xT)) := by
    intro ka pa ha kb pb hb hlt hveq
    have hcp : isCopyPairBool Φ ka pa kb pb = true := by
      simp only [isCopyPairBool_def, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hlt, ha⟩, hb⟩, hveq⟩
    have hne : ka ≠ kb := Fin.ext_iff.not.mpr (Nat.ne_of_lt hlt)
    refine (copyGadget_embedded_sound ht3
      (ReductionVertex.xBin ka pa ha) (ReductionVertex.xBin kb pb hb)
      (ReductionVertex.copyInt ka pa kb pb hcp)
      (xBin_injective Φ ka pa ha) (xBin_injective Φ kb pb hb)
      (copyInt_injective Φ ka pa kb pb hcp)
      (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq; exact hne rfl)
      (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq)
      (by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, eq⟩; cases eq)
      (fun u v huv ↦ by
        rw [copyGadgetGraph_adj_def] at huv
        rcases u with u | u | u <;> rcases v with v | v | v
        · exact (reductionDigraph_adj_xBin_iff Φ ka pa ha u v).mpr
            (by rw [binaryGadget_adj_def]; exact huv)
        · exact (Bool.false_ne_true huv).elim
        · exact (reductionDigraph_adj_xBin_copyInt_left_iff Φ ka pa kb pb ha hcp u v).1.mpr
            (by rw [copyGadgetGraph_adj_def]; exact huv)
        · exact (Bool.false_ne_true huv).elim
        · exact (reductionDigraph_adj_xBin_iff Φ kb pb hb u v).mpr
            (by rw [binaryGadget_adj_def]; exact huv)
        · exact (reductionDigraph_adj_xBin_copyInt_right_iff Φ ka pa kb pb hb hcp u v).1.mpr
            (by rw [copyGadgetGraph_adj_def]; exact huv)
        · exact (reductionDigraph_adj_xBin_copyInt_left_iff Φ ka pa kb pb ha hcp v u).2.mpr
            (by rw [copyGadgetGraph_adj_def]; exact huv)
        · exact (reductionDigraph_adj_xBin_copyInt_right_iff Φ ka pa kb pb hb hcp v u).2.mpr
            (by rw [copyGadgetGraph_adj_def]; exact huv)
        · exact (reductionDigraph_adj_copyInt_iff Φ ka pa kb pb hcp u v).mpr
            (by rw [copyGadgetGraph_adj_def]; exact huv))
      (reductionDigraph_not_adj_xF_x Φ ka pa ha) (reductionDigraph_not_adj_x_xT Φ ka pa ha)
      (reductionDigraph_not_adj_xF_x Φ kb pb hb) (reductionDigraph_not_adj_x_xT Φ kb pb hb)
      hcf).2
  have hcopy_agree : ∀ (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (h₁ : isXOcc Φ k₁ p₁ = true)
      (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3) (h₂ : isXOcc Φ k₂ p₂ = true),
      (occLit Φ k₁ p₁).1 = (occLit Φ k₂ p₂).1 →
      (((reductionDigraph Φ).backedgeGraph l).Adj (.xBin k₁ p₁ h₁ .x) (.xBin k₁ p₁ h₁ .xT) ↔
        ((reductionDigraph Φ).backedgeGraph l).Adj (.xBin k₂ p₂ h₂ .x) (.xBin k₂ p₂ h₂ .xT)) := by
    intro k₁ p₁ h₁ k₂ p₂ h₂ hvareq
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · exact hagree_lt k₁ p₁ h₁ k₂ p₂ h₂ hlt hvareq
    · obtain rfl : k₁ = k₂ := Fin.ext heq
      obtain rfl : p₁ = p₂ := by_contra fun hne ↦ occLit_var_ne_of_isDistinctVar hdist k₁ hne hvareq
      exact .rfl
    · exact (hagree_lt k₂ p₂ h₂ k₁ p₁ h₁ hgt hvareq.symm).symm
  have hocc_T : ∀ (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true),
      ((reductionDigraph Φ).backedgeGraph l).Adj (.xBin k p h .x) (.xBin k p h .xT) ↔
        ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩ = true := by
    intro k p h
    simp only [ν, decide_eq_true_eq]
    exact ⟨fun hadj ↦ ⟨k, p, h, rfl, hadj⟩,
      fun ⟨k', p', h', hveq, hadj'⟩ ↦ (hcopy_agree k p h k' p' h' (Fin.ext hveq.symm)).mpr hadj'⟩
  have hocc_F : ∀ (k : Fin Φ.clauses.length) (p : Fin 3) (h : isXOcc Φ k p = true),
      ((reductionDigraph Φ).backedgeGraph l).Adj (.xBin k p h .x) (.xBin k p h .xF) ↔
        ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩ = false := by
    intro k p h
    have hxor := (binaryGadget_embedded_sound_adj ht2 (ReductionVertex.xBin k p h)
      (xBin_injective Φ k p h) (fun u v huv ↦ (reductionDigraph_adj_xBin_iff Φ k p h u v).mpr huv)
      (reductionDigraph_not_adj_xF_x Φ k p h) (reductionDigraph_not_adj_x_xT Φ k p h) hcf).2
    have hT := hocc_T k p h
    cases hval : ν ⟨(occLit Φ k p).1.1, by simpa [isXOcc_def] using h⟩
    · simp only [hval, Bool.false_eq_true, iff_false] at hT
      rcases hxor with ⟨hF, _⟩ | ⟨hT', _⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hF⟩
      · exact (hT hT').elim
    · simp only [hval, iff_true] at hT
      rcases hxor with ⟨_, hnT⟩ | ⟨_, hnF⟩
      · exact (hnT hT).elim
      · exact ⟨fun hF ↦ (hnF hF).elim, fun hfb ↦ Bool.noConfusion hfb⟩
  refine ⟨ν, fun ⟨μ, hμ⟩ ↦ ?_⟩
  have hclause_sat : ∀ k : Fin Φ.clauses.length, ∃ p : Fin 3,
      qbfAssign ν μ (occLit Φ k p).1.1 = (occLit Φ k p).2 := fun k ↦ by
    rcases ThreeSATClause.satisfies_iff.mp (hμ _ (List.getElem_mem k.2)) with h1 | h2 | h3
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
  let pk : Fin Φ.clauses.length → Fin 3 := fun k ↦ (hclause_sat k).choose
  have hpk : ∀ k, qbfAssign ν μ (occLit Φ k (pk k)).1.1 = (occLit Φ k (pk k)).2 :=
    fun k ↦ (hclause_sat k).choose_spec
  let v₁ (k : Fin Φ.clauses.length) : ReductionVertex Φ :=
    if h : isXOcc Φ k (pk k) = true then .xBin k (pk k) h .x
    else .yPair k (pk k) (Bool.eq_false_iff.mpr h) false
  let v₂ (k : Fin Φ.clauses.length) : ReductionVertex Φ :=
    if h : isXOcc Φ k (pk k) = true then
      if (occLit Φ k (pk k)).2 then .xBin k (pk k) h .xT else .xBin k (pk k) h .xF
    else .yPair k (pk k) (Bool.eq_false_iff.mpr h) true
  have hv₁_in : ∀ k, inClauseGroup Φ k (pk k) (v₁ k) = true := fun k ↦ by
    dsimp only [v₁]; by_cases h : isXOcc Φ k (pk k) = true
    · rw [dite_eq_left h, inClauseGroup_xBin_iff]; exact ⟨rfl, rfl, .inl rfl⟩
    · rw [dite_eq_right h, inClauseGroup_yPair_iff]; exact ⟨rfl, rfl⟩
  have hv₂_in : ∀ k, inClauseGroup Φ k (pk k) (v₂ k) = true := fun k ↦ by
    dsimp only [v₂]; by_cases h : isXOcc Φ k (pk k) = true
    · rw [dite_eq_left h]
      cases hpol : (occLit Φ k (pk k)).2 <;> simp [inClauseGroup_xBin_iff, hpol]
    · rw [dite_eq_right h, inClauseGroup_yPair_iff]; exact ⟨rfl, rfl⟩
  have hv₁₂_ne : ∀ k, v₁ k ≠ v₂ k := fun k heq ↦ by
    dsimp only [v₁, v₂] at heq; by_cases h : isXOcc Φ k (pk k) = true
    · rw [dite_eq_left h, dite_eq_left h] at heq
      cases hpol : (occLit Φ k (pk k)).2 <;> simp [hpol] at heq
    · rw [dite_eq_right h, dite_eq_right h] at heq; simp at heq
  have hv_inj : ∀ k₁ k₂, k₁ ≠ k₂ → v₁ k₁ ≠ v₁ k₂ ∧ v₂ k₁ ≠ v₂ k₂ ∧ v₁ k₁ ≠ v₂ k₂ :=
    fun k₁ k₂ hne ↦ ⟨fun eq ↦ hne (inClauseGroup_unique (hv₁_in k₁) (eq ▸ hv₁_in k₂)).1,
      fun eq ↦ hne (inClauseGroup_unique (hv₂_in k₁) (eq ▸ hv₂_in k₂)).1,
      fun eq ↦ hne (inClauseGroup_unique (hv₁_in k₁) (eq ▸ hv₂_in k₂)).1⟩
  have hv_same_adj : ∀ k, ((reductionDigraph Φ).backedgeGraph l).Adj (v₁ k) (v₂ k) := fun k ↦ by
    dsimp only [v₁, v₂]; by_cases h : isXOcc Φ k (pk k) = true
    · rw [dite_eq_left h, dite_eq_left h]
      have hx_lt : (occLit Φ k (pk k)).1.1 < Φ.numX := by simpa [isXOcc_def] using h
      have hν_eq : ν ⟨(occLit Φ k (pk k)).1.1, hx_lt⟩ = (occLit Φ k (pk k)).2 := by
        simpa [qbfAssign_left ν μ ⟨(occLit Φ k (pk k)).1.1, hx_lt⟩] using hpk k
      cases hpol : (occLit Φ k (pk k)).2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hocc_F k (pk k) h).mpr (hν_eq.trans hpol)
      · simp only [↓reduceIte]; exact (hocc_T k (pk k) h).mpr (hν_eq.trans hpol)
    · rw [dite_eq_right h, dite_eq_right h, Digraph.backedgeGraph_adj]
      rcases @lt_or_gt_of_ne (ReductionVertex Φ) l
          (.yPair k (pk k) (Bool.eq_false_iff.mpr h) false)
          (.yPair k (pk k) (Bool.eq_false_iff.mpr h) true) (by simp) with hlt | hgt
      · exact .inl ⟨hlt, by simp [reductionDigraph_adj_def, reductionAdj_def, gadgetAdj_def]⟩
      · exact .inr ⟨hgt, by simp [reductionDigraph_adj_def, reductionAdj_def, gadgetAdj_def]⟩
  have hcomp : ∀ k₁ k₂, k₁ ≠ k₂ → groupsCompatible Φ k₁ (pk k₁) k₂ (pk k₂) = true := by
    intro k₁ k₂ hne
    rw [groupsCompatible_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, beq_iff_eq]
    refine ⟨hne, ?_⟩
    by_cases hveq : (occLit Φ k₁ (pk k₁)).1 = (occLit Φ k₂ (pk k₂)).1
    · right; have h1 := hpk k₁; have h2 := hpk k₂; rw [hveq] at h1; exact h1.symm.trans h2
    · left; exact hveq
  have hcross_adj : ∀ {k₁ k₂ : Fin Φ.clauses.length} {a b : ReductionVertex Φ},
      k₁ ≠ k₂ → inClauseGroup Φ k₁ (pk k₁) a = true → inClauseGroup Φ k₂ (pk k₂) b = true →
      ((reductionDigraph Φ).backedgeGraph l).Adj a b := fun {k₁ k₂ a b} hne ha hb ↦ by
    have hab_ne : a ≠ b := fun eq ↦ hne (inClauseGroup_unique ha (eq ▸ hb)).1
    have hdir : ∀ {ka kb x y}, ka ≠ kb → inClauseGroup Φ ka (pk ka) x = true →
        inClauseGroup Φ kb (pk kb) y = true → (reductionDigraph Φ).Adj x y := by
      intro ka kb x y hkab hx hy
      rw [reductionDigraph_adj_def, reductionAdj_def, Bool.or_eq_true]
      exact .inr (crossClauseAdj_eq_true_iff.mpr ⟨ka, pk ka, kb, pk kb, hx, hy, hcomp ka kb hkab⟩)
    rw [Digraph.backedgeGraph_adj]
    rcases @lt_or_gt_of_ne (ReductionVertex Φ) l a b hab_ne with hlt | hgt
    · exact .inl ⟨hlt, hdir hne.symm hb ha⟩
    · exact .inr ⟨hgt, hdir hne ha hb⟩
  let S : Finset (ReductionVertex Φ) :=
    (Finset.univ : Finset (Fin Φ.clauses.length)).biUnion fun k ↦ {v₁ k, v₂ k}
  have hS_card : S.card = reductionTarget Φ + 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin Φ.clauses.length))
        fun k ↦ ({v₁ k, v₂ k} : Finset (ReductionVertex Φ)) := fun k₁ _ k₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h2 | h2
      · exact (hv_inj k₁ k₂ hne).1 h2
      · exact (hv_inj k₁ k₂ hne).2.2 h2
      · exact (hv_inj k₂ k₁ hne.symm).2.2 h2.symm
      · exact (hv_inj k₁ k₂ hne).2.1 h2
    rw [Finset.card_biUnion hdisj]
    have htwo : ∀ k, ({v₁ k, v₂ k} : Finset (ReductionVertex Φ)).card = 2 :=
      fun k ↦ Finset.card_pair (hv₁₂_ne k)
    simp only [htwo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      reductionTarget_def]
    omega
  have hS_cliq : ((reductionDigraph Φ).backedgeGraph l).IsClique (S : Set (ReductionVertex Φ)) := by
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ⟨k₁, rfl | rfl⟩ <;> rcases hb with ⟨k₂, rfl | rfl⟩
    · exact hcross_adj (fun h ↦ hab (congrArg v₁ h)) (hv₁_in k₁) (hv₁_in k₂)
    · by_cases hkk : k₁ = k₂
      · subst hkk; exact hv_same_adj k₁
      · exact hcross_adj hkk (hv₁_in k₁) (hv₂_in k₂)
    · by_cases hkk : k₁ = k₂
      · subst hkk; exact (hv_same_adj k₁).symm
      · exact hcross_adj hkk (hv₂_in k₁) (hv₁_in k₂)
    · exact hcross_adj (fun h ↦ hab (congrArg v₂ h)) (hv₂_in k₁) (hv₂_in k₂)
  exact hcf S ⟨hS_cliq, hS_card⟩

/-- Exact reduction equivalence: for every `Φ : Sigma2ThreeSATInstance` with `Φ.IsDistinctVar`
and `6 < Φ.clauses.length`, `Φ.Holds ↔ (reductionDigraph Φ).directedCliqueNum ≤ 2c - 1`. -/
theorem holds_iff_reductionDigraph_directedCliqueNum_le {Φ : Sigma2ThreeSATInstance}
    (hdist : Φ.IsDistinctVar) (hc : 6 < Φ.clauses.length) :
    Φ.Holds ↔ (reductionDigraph Φ).directedCliqueNum ≤ reductionTarget Φ :=
  ⟨reductionDigraph_complete hc, reductionDigraph_sound hdist hc⟩

end Papers.arxiv_2602_11773

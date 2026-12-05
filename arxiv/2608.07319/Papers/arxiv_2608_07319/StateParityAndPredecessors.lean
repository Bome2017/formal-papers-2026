module

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2608_07319.ArcStateDigraph

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# State Parity, Parity Classes, One-Step Predecessors, and Exact Indegree

This module formalizes state parity classes, component parity invariance, one-step predecessors,
and the exact indegree formula from Subsection 3.1 of Bo Chen, Jinbo Geng, and Zerui Wu,
*Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`):

1. **State parity, parity classes $V_\varepsilon$, source sets $S_\varepsilon$, and non-source sets
   $N_\varepsilon$**: coordinate sum `stateParity`, diagram-level parity
   `KnotShadow.diagramParity` characterized via second-occurrence undercrossings, parity classes
   `parityStates` and `parityFinset` of cardinality $2^{s-1}$ via an explicit single-coordinate flip
   bijection `parityFinsetEquiv`, parity invariance along directed arcs, walks, weak components, and
   strong components of $A_G$, and the source and non-source partitions
   `KnotShadow.sourceParityFinset` and `KnotShadow.nonSourceParityFinset`.
2. **One-step predecessors and exact indegree formula**: elementwise description of candidate
   predecessor selections $\mathrm{Sel}(\alpha^{ij})$, the cyclic-consecutiveness predecessor
   criterion `KnotShadow.adj_arcChangeState_iff`, uniqueness of ordered predecessor pairs $i < j$
   (`KnotShadow.existsUnique_lt_arcChangeState_of_adj`), exact indegree sum
   `KnotShadow.inDegree_arcStateDigraph_eq_sum` over `KnotShadow.predecessorIndicator`, and the
   figure-eight benchmark $\deg^-(1, 0, 0, 0) = 4$.

## Main declarations

* `Papers.arxiv_2608_07319.stateParity`, `Papers.arxiv_2608_07319.KnotShadow.diagramParity`,
  `Papers.arxiv_2608_07319.parityStates`, `Papers.arxiv_2608_07319.parityFinset`,
  `Papers.arxiv_2608_07319.parityFinsetEquiv`, `Papers.arxiv_2608_07319.card_parityFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_eq_of_adj`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_eq_of_toWCC_eq`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_eq_of_toSCC_eq`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParitySet`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParityFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.nonSourceParitySet`,
  `Papers.arxiv_2608_07319.KnotShadow.nonSourceParityFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceFinset`.
* `Papers.arxiv_2608_07319.KnotShadow.mem_selectedSet_arcChangeState_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.adj_arcChangeState_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.existsUnique_lt_arcChangeState_of_adj`,
  `Papers.arxiv_2608_07319.KnotShadow.exists_lt_arcChangeState_of_adj`,
  `Papers.arxiv_2608_07319.KnotShadow.predecessorIndicator`,
  `Papers.arxiv_2608_07319.KnotShadow.inDegree_arcStateDigraph_eq_sum`,
  `Papers.arxiv_2608_07319.KnotShadow.figureEight_adj_zero_one`,
  `Papers.arxiv_2608_07319.KnotShadow.inDegree_figureEight_one_zero_zero_zero`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 136–141 and 422–509):
  * `\label{eq:parity}` (lines 136–141 and 422–440): `stateParity`, `KnotShadow.diagramParity`,
    `KnotShadow.diagramParity_eq_card_secondVisit_under`, `parityStates`, `parityFinset`,
    `parityFinsetEquiv`, `card_parityFinset`, `KnotShadow.stateParity_eq_of_adj`,
    `KnotShadow.stateParity_eq_of_toWCC_eq`, `KnotShadow.stateParity_eq_of_toSCC_eq`,
    `KnotShadow.sourceParitySet`, `KnotShadow.sourceParityFinset`,
    `KnotShadow.nonSourceParitySet`, `KnotShadow.nonSourceParityFinset`, `KnotShadow.sourceFinset`,
    `KnotShadow.card_sourceFinset_eq_add`, `KnotShadow.card_nonSourceParityFinset`.
  * `\label{eq:candidate-set}`, `\label{eq:indegree}` (lines 457–509):
    `KnotShadow.mem_selectedSet_arcChangeState_iff`, `KnotShadow.adj_arcChangeState_iff`,
    `KnotShadow.existsUnique_lt_arcChangeState_of_adj`, `KnotShadow.predecessorIndicator`,
    `KnotShadow.inDegree_arcStateDigraph_eq_sum`, `KnotShadow.figureEight_adj_zero_one`,
    `KnotShadow.inDegree_figureEight_one_zero_zero_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private lemma pi_zmod2_add_cancel_right {s : ℕ} (α τ : Fin s → ZMod 2) : α + τ + τ = α := by
  funext i; rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

/-! ### Part 1: State Parity, Parity Classes, Source Sets, and Non-Source Sets -/

section StateParity
variable {s : ℕ}

/-- Coordinate parity $p(\alpha) = \sum_{i=0}^{s-1} \alpha_i \in \mathbb{Z}/2\mathbb{Z}$ of a binary
state $\alpha : \mathrm{Fin}\, s \to \mathbb{Z}/2\mathbb{Z}$. -/
def stateParity (α : Fin s → ZMod 2) : ZMod 2 := ∑ i : Fin s, α i
theorem stateParity_def (α : Fin s → ZMod 2) : stateParity α = ∑ i : Fin s, α i := by rfl
@[simp, grind =] theorem stateParity_zero : stateParity (0 : Fin s → ZMod 2) = 0 := by
  rw [stateParity_def]; simp
@[simp] theorem stateParity_add (α β : Fin s → ZMod 2) :
    stateParity (α + β) = stateParity α + stateParity β := by
  rw [stateParity_def, stateParity_def, stateParity_def, ← Finset.sum_add_distrib]; rfl
@[simp] theorem stateParity_single (i : Fin s) (x : ZMod 2) :
    stateParity (Pi.single i x) = x := by
  rw [stateParity_def,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    Pi.single_eq_same]

/-- Switching two distinct coordinates `i ≠ j` preserves `stateParity`. -/
@[simp] theorem stateParity_arcChangeState_of_ne (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) : stateParity (arcChangeState α i j) = stateParity α := by
  rw [stateParity_def, stateParity_def]
  have hi : i ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin s)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 : ∑ k : Fin s, arcChangeState α i j k = arcChangeState α i j i +
      (arcChangeState α i j j +
        ∑ k ∈ (Finset.univ.erase i).erase j, arcChangeState α i j k) := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  have h2 : ∑ k : Fin s, α k = α i + (α j + ∑ k ∈ (Finset.univ.erase i).erase j, α k) := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin s)).erase i).erase j, arcChangeState α i j k =
      ∑ k ∈ ((Finset.univ : Finset (Fin s)).erase i).erase j, α k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [arcChangeState_apply, hki, hkj]
  rw [h1, h2, hrest, arcChangeState_apply, arcChangeState_apply]
  simp only [↓reduceIte, hij, hij.symm, add_zero]
  have hcancel : (α i + 1) + (α j + 1) = α i + α j := by
    calc (α i + 1) + (α j + 1) = α i + α j + (1 + 1) := by abel
      _ = α i + α j := by rw [zmod2_one_add_one, add_zero]
  calc (α i + 1) + ((α j + 1) + ∑ k ∈ (Finset.univ.erase i).erase j, α k) =
        ((α i + 1) + (α j + 1)) + ∑ k ∈ (Finset.univ.erase i).erase j, α k := by abel
    _ = α i + (α j + ∑ k ∈ (Finset.univ.erase i).erase j, α k) := by rw [hcancel, add_assoc]

/-- Switching any pair of coordinates (equal or distinct) preserves `stateParity`. -/
theorem stateParity_arcChangeState (α : Fin s → ZMod 2) (i j : Fin s) :
    stateParity (arcChangeState α i j) = stateParity α := by
  by_cases hij : i = j
  · subst hij; simp
  · exact stateParity_arcChangeState_of_ne α hij

@[simp] theorem stateParity_allOnesState (s : ℕ) :
    stateParity (allOnesState s) = (s : ZMod 2) := by rw [stateParity_def]; simp

/-- Adding `allOnesState s` shifts `stateParity` by `(s : ZMod 2)`. -/
theorem stateParity_add_allOnesState (α : Fin s → ZMod 2) :
    stateParity (α + allOnesState s) = stateParity α + (s : ZMod 2) := by
  rw [stateParity_add, stateParity_allOnesState]

/-- `stateParity α` equals the residue modulo `2` of the number of coordinates with `α i = 1`. -/
theorem stateParity_eq_card_filter (α : Fin s → ZMod 2) :
    stateParity α = ((Finset.univ.filter fun i : Fin s ↦ α i = 1).card : ZMod 2) := by
  rw [stateParity_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

end StateParity

section ParityClasses

/-- The set $V_\varepsilon = \{\alpha \in (\mathbb{Z}/2\mathbb{Z})^s : p(\alpha) = \varepsilon\}$
of binary states of prescribed parity $\varepsilon$. -/
def parityStates (s : ℕ) (ε : ZMod 2) : Set (Fin s → ZMod 2) := {α | stateParity α = ε}
theorem parityStates_def (s : ℕ) (ε : ZMod 2) :
    parityStates s ε = {α | stateParity α = ε} := by rfl
@[simp, grind =] theorem mem_parityStates_iff {s : ℕ} {ε : ZMod 2} {α : Fin s → ZMod 2} :
    α ∈ parityStates s ε ↔ stateParity α = ε := by rfl
/-- Distinct parities cut out disjoint sets of binary states. -/
theorem disjoint_parityStates_of_ne {s : ℕ} {ε₁ ε₂ : ZMod 2} (hne : ε₁ ≠ ε₂) :
    Disjoint (parityStates s ε₁) (parityStates s ε₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
/-- `parityStates s 0` and `parityStates s 1` are disjoint. -/
theorem disjoint_parityStates_zero_one (s : ℕ) :
    Disjoint (parityStates s 0) (parityStates s 1) := disjoint_parityStates_of_ne (by decide)
@[simp] theorem parityStates_zero_union_one (s : ℕ) :
    parityStates s 0 ∪ parityStates s 1 = Set.univ := by
  ext α; simp only [Set.mem_union, mem_parityStates_iff, Set.mem_univ, iff_true]
  exact zmod2_eq_zero_or_one (stateParity α)

/-- Finite set $V_\varepsilon$ of binary states of parity $\varepsilon \in \mathbb{Z}/2\mathbb{Z}$.
-/
def parityFinset (s : ℕ) (ε : ZMod 2) : Finset (Fin s → ZMod 2) :=
  Finset.univ.filter fun α ↦ stateParity α = ε
theorem parityFinset_def (s : ℕ) (ε : ZMod 2) :
    parityFinset s ε = Finset.univ.filter fun α ↦ stateParity α = ε := by rfl
@[simp, grind =] theorem mem_parityFinset_iff {s : ℕ} {ε : ZMod 2} {α : Fin s → ZMod 2} :
    α ∈ parityFinset s ε ↔ stateParity α = ε := by rw [parityFinset_def, Finset.mem_filter]; simp
@[simp] theorem coe_parityFinset (s : ℕ) (ε : ZMod 2) :
    (parityFinset s ε : Set (Fin s → ZMod 2)) = parityStates s ε := by ext α; simp
/-- Distinct parities cut out disjoint finite sets of binary states. -/
theorem disjoint_parityFinset_of_ne {s : ℕ} {ε₁ ε₂ : ZMod 2} (hne : ε₁ ≠ ε₂) :
    Disjoint (parityFinset s ε₁) (parityFinset s ε₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_parityFinset_iff.mp h₁).symm.trans (mem_parityFinset_iff.mp h₂))
/-- `parityFinset s 0` and `parityFinset s 1` are disjoint. -/
theorem disjoint_parityFinset_zero_one (s : ℕ) :
    Disjoint (parityFinset s 0) (parityFinset s 1) := disjoint_parityFinset_of_ne (by decide)
@[simp] theorem parityFinset_zero_union_one (s : ℕ) :
    parityFinset s 0 ∪ parityFinset s 1 = Finset.univ := by
  ext α; simp only [Finset.mem_union, mem_parityFinset_iff, Finset.mem_univ, iff_true]
  exact zmod2_eq_zero_or_one (stateParity α)

/-- Explicit bijection between `parityFinset s 0` and `parityFinset s 1` for `0 < s`, given by
flipping the initial coordinate `⟨0, hs⟩`. -/
def parityFinsetEquiv {s : ℕ} (hs : 0 < s) : parityFinset s 0 ≃ parityFinset s 1 where
  toFun α := ⟨α.1 + Pi.single ⟨0, hs⟩ 1, by
    rw [mem_parityFinset_iff, stateParity_add, mem_parityFinset_iff.mp α.2, stateParity_single,
      zero_add]⟩
  invFun β := ⟨β.1 + Pi.single ⟨0, hs⟩ 1, by
    rw [mem_parityFinset_iff, stateParity_add, mem_parityFinset_iff.mp β.2, stateParity_single,
      zmod2_one_add_one]⟩
  left_inv α := Subtype.ext (pi_zmod2_add_cancel_right α.1 _)
  right_inv β := Subtype.ext (pi_zmod2_add_cancel_right β.1 _)
@[simp] theorem coe_parityFinsetEquiv_apply {s : ℕ} (hs : 0 < s) (α : parityFinset s 0) :
    (parityFinsetEquiv hs α : Fin s → ZMod 2) = α.1 + Pi.single ⟨0, hs⟩ 1 := by rfl
@[simp] theorem coe_parityFinsetEquiv_symm_apply {s : ℕ} (hs : 0 < s) (β : parityFinset s 1) :
    ((parityFinsetEquiv hs).symm β : Fin s → ZMod 2) = β.1 + Pi.single ⟨0, hs⟩ 1 := by rfl

/-- Whenever `0 < s`, each parity class $V_\varepsilon$ contains exactly $2^{s-1}$ states. -/
theorem card_parityFinset {s : ℕ} (hs : 0 < s) (ε : ZMod 2) :
    (parityFinset s ε).card = 2 ^ (s - 1) := by
  have heq : (parityFinset s 0).card = (parityFinset s 1).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (parityFinsetEquiv hs)
  have hsum : (parityFinset s 0).card + (parityFinset s 1).card = 2 ^ s := by
    rw [← Finset.card_union_of_disjoint (disjoint_parityFinset_zero_one s),
      parityFinset_zero_union_one, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
  rcases zmod2_eq_zero_or_one ε with rfl | rfl <;> omega

end ParityClasses

namespace KnotShadow
section ParityAndSourceSets
variable {s : ℕ}

/-- Diagram-level parity $p(D) \in \mathbb{Z}/2\mathbb{Z}$ of a knot diagram $D$ supported on $G$,
transported along `G.stateEquivDiagram`. -/
def diagramParity (G : KnotShadow s) (D : G.Diagram) : ZMod 2 :=
  stateParity (G.stateEquivDiagram.symm D)
theorem diagramParity_def (G : KnotShadow s) (D : G.Diagram) :
    G.diagramParity D = stateParity (G.stateEquivDiagram.symm D) := by rfl
@[simp, grind =] theorem diagramParity_stateEquivDiagram (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.diagramParity (G.stateEquivDiagram α) = stateParity α := by
  rw [diagramParity_def, Equiv.symm_apply_apply]

/-- The parity of a diagram $D$ on $G$ equals the residue modulo `2` of the number of crossings
whose second occurrence `G.secondOcc i` is undercrossing in `D.val`. -/
theorem diagramParity_eq_card_secondOcc_under (G : KnotShadow s) (D : G.Diagram) :
    G.diagramParity D = ((Finset.univ.filter fun i : Fin s ↦
      D.val.over (G.secondOcc i) = false).card : ZMod 2) := by
  rw [diagramParity_def, stateParity_eq_card_filter]; congr 2; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← G.diagram_stateEquivDiagram_symm D,
    G.diagram_over_secondOcc, decide_eq_false_iff_not]
  rcases zmod2_eq_zero_or_one (G.stateEquivDiagram.symm D i) with h | h <;> rw [h] <;> decide

/-- The parity of a diagram $D$ on $G$ equals the residue modulo `2` of the number of crossings
whose second visit `D.val.secondVisit i` is undercrossing in `D.val`. -/
theorem diagramParity_eq_card_secondVisit_under (G : KnotShadow s) (D : G.Diagram) :
    G.diagramParity D = ((Finset.univ.filter fun i : Fin s ↦
      D.val.over (D.val.secondVisit i) = false).card : ZMod 2) := by
  rw [G.diagramParity_eq_card_secondOcc_under D]; congr 2; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : D.val.secondVisit i = G.secondOcc i := by
    rw [← G.diagram_stateEquivDiagram_symm D, G.diagram_secondVisit]
  rw [h2]

/-- Every single arc crossing change in `G.arcStateDigraph` preserves `stateParity`. -/
theorem stateParity_eq_of_adj {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : G.arcStateDigraph.Adj α β) : stateParity α = stateParity β := by
  obtain ⟨u, v, huv, harc, rfl⟩ := (G.arcStateDigraph_adj α β).mp h
  have hw : G.word u ≠ G.word v := fun heq ↦
    huv (G.word_injOn_selectedSet α harc.left_mem harc.right_mem heq)
  exact (stateParity_arcChangeState_of_ne α hw).symm
/-- Reflexive-transitive reachability in `G.arcStateDigraph` preserves `stateParity`. -/
theorem stateParity_eq_of_reflTransGen {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : Relation.ReflTransGen G.arcStateDigraph.Adj α β) : stateParity α = stateParity β := by
  induction h with
  | refl => rfl
  | tail _ hxy ih => exact ih.trans (stateParity_eq_of_adj hxy)
/-- Positive-length reachability in `G.arcStateDigraph` preserves `stateParity`. -/
theorem stateParity_eq_of_transGen {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : Relation.TransGen G.arcStateDigraph.Adj α β) : stateParity α = stateParity β :=
  stateParity_eq_of_reflTransGen h.to_reflTransGen
/-- States in the same weakly connected component of `G.arcStateDigraph` have equal
`stateParity`. -/
theorem stateParity_eq_of_toWCC_eq {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : G.arcStateDigraph.toWCC α = G.arcStateDigraph.toWCC β) :
    stateParity α = stateParity β := by
  let H : SimpleGraph (Fin s → ZMod 2) :=
    { Adj := fun x y ↦ x ≠ y ∧ stateParity x = stateParity y
      symm := ⟨fun _ _ ⟨hne, hp⟩ ↦ ⟨hne.symm, hp.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hle : G.arcStateDigraph.toSimpleGraphInclusive ≤ H := by
    rw [Digraph.toSimpleGraphInclusive_le_iff]; intro x y hxy
    obtain ⟨hadj, hne⟩ := (G.arcStateDigraph.loopless_adj x y).mp hxy
    exact ⟨hne, stateParity_eq_of_adj hadj⟩
  obtain ⟨w⟩ := SimpleGraph.Reachable.mono hle (Digraph.toWCC_eq_iff_reachable.mp h)
  clear h; induction w with
  | nil => rfl
  | cons hxy _ ih => exact hxy.2.trans ih
/-- States in the same strongly connected component of `G.arcStateDigraph` have equal
`stateParity`. -/
theorem stateParity_eq_of_toSCC_eq {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β) :
    stateParity α = stateParity β :=
  stateParity_eq_of_toWCC_eq (Digraph.toWCC_eq_of_toSCC_eq h)

@[simp] theorem inDegree_arcStateDigraph_eq_zero_iff {G : KnotShadow s} {α : Fin s → ZMod 2} :
    G.arcStateDigraph.inDegree α = 0 ↔ G.arcStateDigraph.IsSource α :=
  Digraph.isSource_iff_inDegree_eq_zero.symm
/-- Computable decidability of `G.arcStateDigraph.IsSource`. -/
instance instDecidablePredIsSourceArcStateDigraph (G : KnotShadow s) :
    DecidablePred G.arcStateDigraph.IsSource :=
  fun α ↦ decidable_of_iff (∀ γ : Fin s → ZMod 2, ¬ G.arcStateDigraph.Adj γ α)
    Digraph.isSource_iff.symm

/-- Set $S_\varepsilon = \{\alpha \in V_\varepsilon : \deg^-(\alpha) = 0\}$ of source states of
parity $\varepsilon$ in `G.arcStateDigraph`. -/
def sourceParitySet (G : KnotShadow s) (ε : ZMod 2) : Set (Fin s → ZMod 2) :=
  {α ∈ parityStates s ε | G.arcStateDigraph.inDegree α = 0}
theorem sourceParitySet_def (G : KnotShadow s) (ε : ZMod 2) :
    G.sourceParitySet ε = {α ∈ parityStates s ε | G.arcStateDigraph.inDegree α = 0} := by rfl
@[simp, grind =] theorem mem_sourceParitySet_iff {G : KnotShadow s} {ε : ZMod 2}
    {α : Fin s → ZMod 2} :
    α ∈ G.sourceParitySet ε ↔ stateParity α = ε ∧ G.arcStateDigraph.IsSource α := by
  rw [sourceParitySet_def]
  change α ∈ parityStates s ε ∧ G.arcStateDigraph.inDegree α = 0 ↔ _
  rw [mem_parityStates_iff, G.inDegree_arcStateDigraph_eq_zero_iff]
/-- Finite set $S_\varepsilon$ of source states of parity $\varepsilon$ in `G.arcStateDigraph`. -/
noncomputable def sourceParityFinset (G : KnotShadow s) (ε : ZMod 2) : Finset (Fin s → ZMod 2) :=
  (parityFinset s ε).filter fun α ↦ G.arcStateDigraph.inDegree α = 0
theorem sourceParityFinset_def (G : KnotShadow s) (ε : ZMod 2) :
    G.sourceParityFinset ε =
      (parityFinset s ε).filter fun α ↦ G.arcStateDigraph.inDegree α = 0 := by rfl
@[simp, grind =] theorem mem_sourceParityFinset_iff {G : KnotShadow s} {ε : ZMod 2}
    {α : Fin s → ZMod 2} :
    α ∈ G.sourceParityFinset ε ↔ stateParity α = ε ∧ G.arcStateDigraph.IsSource α := by
  rw [sourceParityFinset_def, Finset.mem_filter, mem_parityFinset_iff,
    G.inDegree_arcStateDigraph_eq_zero_iff]
@[simp] theorem coe_sourceParityFinset (G : KnotShadow s) (ε : ZMod 2) :
    (G.sourceParityFinset ε : Set (Fin s → ZMod 2)) = G.sourceParitySet ε := by ext α; simp
/-- `G.sourceParityFinset ε` is contained in `parityFinset s ε`. -/
theorem sourceParityFinset_subset_parityFinset (G : KnotShadow s) (ε : ZMod 2) :
    G.sourceParityFinset ε ⊆ parityFinset s ε := by
  rw [sourceParityFinset_def]; exact Finset.filter_subset _ _
/-- Each parity source set $S_\varepsilon$ has cardinality at most $2^{s-1}$. -/
theorem card_sourceParityFinset_le (G : KnotShadow s) (ε : ZMod 2) :
    (G.sourceParityFinset ε).card ≤ 2 ^ (s - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (Finset.card_le_univ _).trans (by simp)
  · exact (Finset.card_le_card (G.sourceParityFinset_subset_parityFinset ε)).trans_eq
      (card_parityFinset hs ε)

/-- Set $N_\varepsilon = V_\varepsilon \setminus S_\varepsilon$ of non-source states of parity
$\varepsilon$ in `G.arcStateDigraph`. -/
def nonSourceParitySet (G : KnotShadow s) (ε : ZMod 2) : Set (Fin s → ZMod 2) :=
  parityStates s ε \ G.sourceParitySet ε
theorem nonSourceParitySet_def (G : KnotShadow s) (ε : ZMod 2) :
    G.nonSourceParitySet ε = parityStates s ε \ G.sourceParitySet ε := by rfl
@[simp, grind =] theorem mem_nonSourceParitySet_iff {G : KnotShadow s} {ε : ZMod 2}
    {α : Fin s → ZMod 2} :
    α ∈ G.nonSourceParitySet ε ↔ stateParity α = ε ∧ ¬ G.arcStateDigraph.IsSource α := by
  rw [nonSourceParitySet_def, Set.mem_sdiff, mem_parityStates_iff, mem_sourceParitySet_iff]; tauto
/-- Finite set $N_\varepsilon = V_\varepsilon \setminus S_\varepsilon$ of non-source states of
parity $\varepsilon$ in `G.arcStateDigraph`. -/
noncomputable def nonSourceParityFinset (G : KnotShadow s) (ε : ZMod 2) :
    Finset (Fin s → ZMod 2) :=
  parityFinset s ε \ G.sourceParityFinset ε
theorem nonSourceParityFinset_def (G : KnotShadow s) (ε : ZMod 2) :
    G.nonSourceParityFinset ε = parityFinset s ε \ G.sourceParityFinset ε := by rfl
@[simp, grind =] theorem mem_nonSourceParityFinset_iff {G : KnotShadow s} {ε : ZMod 2}
    {α : Fin s → ZMod 2} :
    α ∈ G.nonSourceParityFinset ε ↔ stateParity α = ε ∧ ¬ G.arcStateDigraph.IsSource α := by
  rw [nonSourceParityFinset_def, Finset.mem_sdiff, mem_parityFinset_iff,
    mem_sourceParityFinset_iff]; tauto
@[simp] theorem coe_nonSourceParityFinset (G : KnotShadow s) (ε : ZMod 2) :
    (G.nonSourceParityFinset ε : Set (Fin s → ZMod 2)) = G.nonSourceParitySet ε := by ext α; simp
/-- `G.sourceParityFinset ε` and `G.nonSourceParityFinset ε` are disjoint. -/
theorem disjoint_sourceParityFinset_nonSourceParityFinset (G : KnotShadow s) (ε : ZMod 2) :
    Disjoint (G.sourceParityFinset ε) (G.nonSourceParityFinset ε) := by
  rw [nonSourceParityFinset_def]; exact Finset.disjoint_sdiff
@[simp] theorem sourceParityFinset_union_nonSourceParityFinset (G : KnotShadow s) (ε : ZMod 2) :
    G.sourceParityFinset ε ∪ G.nonSourceParityFinset ε = parityFinset s ε := by
  rw [nonSourceParityFinset_def]
  exact Finset.union_sdiff_of_subset (G.sourceParityFinset_subset_parityFinset ε)

/-- Finite set of all source states (states of indegree `0`) in `G.arcStateDigraph`. -/
noncomputable def sourceFinset (G : KnotShadow s) : Finset (Fin s → ZMod 2) :=
  Finset.univ.filter fun α ↦ G.arcStateDigraph.inDegree α = 0
theorem sourceFinset_def (G : KnotShadow s) :
    G.sourceFinset = Finset.univ.filter fun α ↦ G.arcStateDigraph.inDegree α = 0 := by rfl
@[simp, grind =] theorem mem_sourceFinset_iff {G : KnotShadow s} {α : Fin s → ZMod 2} :
    α ∈ G.sourceFinset ↔ G.arcStateDigraph.IsSource α := by
  simp only [sourceFinset_def, Finset.mem_filter, Finset.mem_univ, true_and,
    G.inDegree_arcStateDigraph_eq_zero_iff]
/-- `G.sourceFinset` decomposes into `G.sourceParityFinset 0` and `G.sourceParityFinset 1`. -/
theorem sourceFinset_eq_union (G : KnotShadow s) :
    G.sourceFinset = G.sourceParityFinset 0 ∪ G.sourceParityFinset 1 := by
  ext α; simp only [mem_sourceFinset_iff, Finset.mem_union, mem_sourceParityFinset_iff]
  rcases zmod2_eq_zero_or_one (stateParity α) with h | h <;> simp [h]
/-- `G.sourceParityFinset 0` and `G.sourceParityFinset 1` are disjoint. -/
theorem disjoint_sourceParityFinset_zero_one (G : KnotShadow s) :
    Disjoint (G.sourceParityFinset 0) (G.sourceParityFinset 1) :=
  (disjoint_parityFinset_zero_one s).mono (G.sourceParityFinset_subset_parityFinset 0)
    (G.sourceParityFinset_subset_parityFinset 1)
/-- The total number of source states is $|S_0| + |S_1|$. -/
theorem card_sourceFinset_eq_add (G : KnotShadow s) :
    G.sourceFinset.card = (G.sourceParityFinset 0).card + (G.sourceParityFinset 1).card := by
  rw [G.sourceFinset_eq_union, Finset.card_union_of_disjoint G.disjoint_sourceParityFinset_zero_one]
/-- Whenever `0 < s`, the non-source set $N_\varepsilon$ has exact size
$2^{s-1} - |S_\varepsilon|$. -/
theorem card_nonSourceParityFinset (G : KnotShadow s) (hs : 0 < s) (ε : ZMod 2) :
    (G.nonSourceParityFinset ε).card = 2 ^ (s - 1) - (G.sourceParityFinset ε).card := by
  rw [nonSourceParityFinset_def,
    Finset.card_sdiff_of_subset (G.sourceParityFinset_subset_parityFinset ε),
    card_parityFinset hs ε]

end ParityAndSourceSets

/-! ### Part 2: One-Step Predecessors and Exact Indegree Formula -/

section PredecessorsAndIndegree
variable {s : ℕ}

/-- Elementwise membership formula for $\mathrm{Sel}(\alpha^{ij})$ when $i \ne j$. -/
theorem mem_selectedSet_arcChangeState_iff (G : KnotShadow s) (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) (r : Fin (2 * s)) :
    r ∈ G.selectedSet (arcChangeState α i j) ↔
      (r ∈ G.selectedSet α ∧ r ≠ G.underOcc α i ∧ r ≠ G.underOcc α j) ∨
        r = G.overOcc α i ∨ r = G.overOcc α j := by
  rw [G.selectedSet_arcChangeState α hij, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton, not_or]
/-- For `i ≠ j`, `G.overOcc α i` belongs to `G.selectedSet (arcChangeState α i j)`. -/
theorem overOcc_mem_selectedSet_arcChangeState_left (G : KnotShadow s) (α : Fin s → ZMod 2)
    {i j : Fin s} (hij : i ≠ j) : G.overOcc α i ∈ G.selectedSet (arcChangeState α i j) :=
  (G.mem_selectedSet_arcChangeState_iff α hij _).mpr (Or.inr (Or.inl rfl))
/-- For `i ≠ j`, `G.overOcc α j` belongs to `G.selectedSet (arcChangeState α i j)`. -/
theorem overOcc_mem_selectedSet_arcChangeState_right (G : KnotShadow s) (α : Fin s → ZMod 2)
    {i j : Fin s} (hij : i ≠ j) : G.overOcc α j ∈ G.selectedSet (arcChangeState α i j) :=
  (G.mem_selectedSet_arcChangeState_iff α hij _).mpr (Or.inr (Or.inr rfl))
/-- For `i ≠ j`, `G.underOcc α i` is excluded from `G.selectedSet (arcChangeState α i j)`. -/
theorem underOcc_notMem_selectedSet_arcChangeState_left (G : KnotShadow s) (α : Fin s → ZMod 2)
    {i j : Fin s} (hij : i ≠ j) : G.underOcc α i ∉ G.selectedSet (arcChangeState α i j) := by
  rw [G.mem_selectedSet_arcChangeState_iff α hij]; simp [G.underOcc_ne_overOcc_all]
/-- For `i ≠ j`, `G.underOcc α j` is excluded from `G.selectedSet (arcChangeState α i j)`. -/
theorem underOcc_notMem_selectedSet_arcChangeState_right (G : KnotShadow s) (α : Fin s → ZMod 2)
    {i j : Fin s} (hij : i ≠ j) : G.underOcc α j ∉ G.selectedSet (arcChangeState α i j) := by
  rw [G.mem_selectedSet_arcChangeState_iff α hij]; simp [G.underOcc_ne_overOcc_all]
private lemma underOcc_arcChangeState_left (G : KnotShadow s) (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) : G.underOcc (arcChangeState α i j) i = G.overOcc α i := by
  rw [arcChangeState_def, G.underOcc_add_single_of_ne _ hij, G.underOcc_add_single_self]
private lemma underOcc_arcChangeState_right (G : KnotShadow s) (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) : G.underOcc (arcChangeState α i j) j = G.overOcc α j := by
  rw [arcChangeState_comm, G.underOcc_arcChangeState_left α hij.symm]

/-- **Predecessor criterion**: for distinct crossing labels $i \ne j$, there is a directed arrow
$\alpha^{ij} \to \alpha$ in `G.arcStateDigraph` if and only if $o_i$ and $o_j$ are cyclically
consecutive in $\mathrm{Sel}(\alpha^{ij})$. -/
theorem adj_arcChangeState_iff (G : KnotShadow s) (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) :
    G.arcStateDigraph.Adj (arcChangeState α i j) α ↔
      AreCyclicallyConsecutive (G.selectedSet (arcChangeState α i j))
        (G.overOcc α i) (G.overOcc α j) := by
  set γ := arcChangeState α i j
  rw [G.arcStateDigraph_adj, areCyclicallyConsecutive_def]
  constructor
  · rintro ⟨u, v, huv, harc, hα⟩
    have hw_ne : G.word u ≠ G.word v := fun heq ↦
      huv (G.word_injOn_selectedSet γ harc.left_mem harc.right_mem heq)
    have hγ_eq : arcChangeState α (G.word u) (G.word v) = arcChangeState α i j := by
      conv_lhs => rw [hα]; exact arcChangeState_arcChangeState γ (G.word u) (G.word v)
    have hpair := (arcChangeState_eq_arcChangeState_iff hw_ne hij).mp hγ_eq
    have hu_mem : G.word u ∈ ({i, j} : Finset (Fin s)) := by rw [← hpair]; simp
    have hv_mem : G.word v ∈ ({i, j} : Finset (Fin s)) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    have hu_sel := (G.mem_selectedSet_iff γ u).mp harc.left_mem
    have hv_sel := (G.mem_selectedSet_iff γ v).mp harc.right_mem
    rcases hu_mem with hui | huj <;> rcases hv_mem with hvi | hvj
    · exact (hw_ne (hui.trans hvi.symm)).elim
    · rw [hui, G.underOcc_arcChangeState_left α hij] at hu_sel
      rw [hvj, G.underOcc_arcChangeState_right α hij] at hv_sel
      exact Or.inl (hu_sel ▸ hv_sel ▸ harc)
    · rw [huj, G.underOcc_arcChangeState_right α hij] at hu_sel
      rw [hvi, G.underOcc_arcChangeState_left α hij] at hv_sel
      exact Or.inr (hu_sel ▸ hv_sel ▸ harc)
    · exact (hw_ne (huj.trans hvj.symm)).elim
  · rintro (harc | harc)
    · refine ⟨G.overOcc α i, G.overOcc α j, (G.overOcc_injective α).ne hij, harc, ?_⟩
      rw [G.word_overOcc, G.word_overOcc, arcChangeState_arcChangeState]
    · refine ⟨G.overOcc α j, G.overOcc α i, (G.overOcc_injective α).ne hij.symm, harc, ?_⟩
      rw [G.word_overOcc, G.word_overOcc, arcChangeState_comm γ j i, arcChangeState_arcChangeState]

/-- Every one-step predecessor $\gamma \to \alpha$ in `G.arcStateDigraph` has the form
$\gamma = \alpha^{ij}$ for a unique ordered pair $i < j$ in `Fin s`. -/
theorem existsUnique_lt_arcChangeState_of_adj {G : KnotShadow s} {α γ : Fin s → ZMod 2}
    (h : G.arcStateDigraph.Adj γ α) :
    ∃! p : Fin s × Fin s, p.1 < p.2 ∧ γ = arcChangeState α p.1 p.2 := by
  obtain ⟨u, v, huv, harc, hα⟩ := (G.arcStateDigraph_adj γ α).mp h
  have hw_ne : G.word u ≠ G.word v := fun heq ↦
    huv (G.word_injOn_selectedSet γ harc.left_mem harc.right_mem heq)
  have hγ : γ = arcChangeState α (G.word u) (G.word v) := by rw [hα, arcChangeState_arcChangeState]
  rcases lt_or_gt_of_ne hw_ne with hlt | hgt
  · refine ⟨(G.word u, G.word v), ⟨hlt, hγ⟩, fun p ⟨hp_lt, hp_eq⟩ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := arcChangeState_injective_of_lt hp_lt hlt (hp_eq.symm.trans hγ)
    exact Prod.ext h1 h2
  · have hγ' : γ = arcChangeState α (G.word v) (G.word u) := hγ.trans (arcChangeState_comm α _ _)
    refine ⟨(G.word v, G.word u), ⟨hgt, hγ'⟩, fun p ⟨hp_lt, hp_eq⟩ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := arcChangeState_injective_of_lt hp_lt hgt (hp_eq.symm.trans hγ')
    exact Prod.ext h1 h2

/-- Existential form of `existsUnique_lt_arcChangeState_of_adj`: every predecessor $\gamma$ of
$\alpha$ equals $\alpha^{ij}$ for some $i < j$. -/
theorem exists_lt_arcChangeState_of_adj {G : KnotShadow s} {α γ : Fin s → ZMod 2}
    (h : G.arcStateDigraph.Adj γ α) : ∃ i j : Fin s, i < j ∧ γ = arcChangeState α i j :=
  let ⟨⟨i, j⟩, ⟨hij, hγ⟩, _⟩ := existsUnique_lt_arcChangeState_of_adj h
  ⟨i, j, hij, hγ⟩

/-- Indicator $m_{ij}(\alpha) \in \{0, 1\}$ recording whether $o_i$ and $o_j$ are cyclically
consecutive in $\mathrm{Sel}(\alpha^{ij})$. -/
noncomputable def predecessorIndicator (G : KnotShadow s) (α : Fin s → ZMod 2)
    (i j : Fin s) : ℕ :=
  if AreCyclicallyConsecutive (G.selectedSet (arcChangeState α i j))
    (G.overOcc α i) (G.overOcc α j) then 1 else 0
theorem predecessorIndicator_def (G : KnotShadow s) (α : Fin s → ZMod 2) (i j : Fin s) :
    G.predecessorIndicator α i j =
      if AreCyclicallyConsecutive (G.selectedSet (arcChangeState α i j))
        (G.overOcc α i) (G.overOcc α j) then 1 else 0 := by rfl
/-- For distinct crossings $i \ne j$, `G.predecessorIndicator α i j` is the `{0, 1}` indicator of
`G.arcStateDigraph.Adj (arcChangeState α i j) α`. -/
theorem predecessorIndicator_eq_ite_adj (G : KnotShadow s) (α : Fin s → ZMod 2) {i j : Fin s}
    (hij : i ≠ j) :
    G.predecessorIndicator α i j =
      if G.arcStateDigraph.Adj (arcChangeState α i j) α then 1 else 0 := by
  rw [predecessorIndicator_def, if_congr (G.adj_arcChangeState_iff α hij).symm rfl rfl]

/-- **Exact indegree formula**: $\deg^-(\alpha) = \sum_{0 \le i < j < s} m_{ij}(\alpha)$ in
`G.arcStateDigraph`. -/
theorem inDegree_arcStateDigraph_eq_sum (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.arcStateDigraph.inDegree α =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin s × Fin s ↦ p.1 < p.2),
        G.predecessorIndicator α p.1 p.2 := by
  rw [Digraph.inDegree_eq_card_filter]
  let P := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin s × Fin s ↦ p.1 < p.2)
  have hsum : ∑ p ∈ P, G.predecessorIndicator α p.1 p.2 =
      (P.filter fun p ↦ G.arcStateDigraph.Adj (arcChangeState α p.1 p.2) α).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun p hp ↦
      G.predecessorIndicator_eq_ite_adj α (Finset.mem_filter.mp hp).2.ne
  rw [hsum]
  refine Finset.card_bij (fun γ hγ ↦ (existsUnique_lt_arcChangeState_of_adj
      (Finset.mem_filter.mp hγ).2).choose)
    (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · have hadj := (Finset.mem_filter.mp hγ).2
    obtain ⟨hlt, hγ_eq⟩ := (existsUnique_lt_arcChangeState_of_adj hadj).choose_spec.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
        hγ_eq ▸ hadj⟩
  · have h₁ := (existsUnique_lt_arcChangeState_of_adj (Finset.mem_filter.mp hγ₁).2).choose_spec.1.2
    have h₂ := (existsUnique_lt_arcChangeState_of_adj (Finset.mem_filter.mp hγ₂).2).choose_spec.1.2
    rw [h₁, heq, ← h₂]
  · obtain ⟨hpP, hadj⟩ := Finset.mem_filter.mp hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
    refine ⟨arcChangeState α p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    exact ((existsUnique_lt_arcChangeState_of_adj hadj).choose_spec.2 p ⟨hlt, rfl⟩).symm
end PredecessorsAndIndegree

section FigureEightIndegreeBenchmark
private lemma figureEight_underOcc_one_zero_zero_zero :
    figureEight.underOcc ![1, 0, 0, 0] = ![5, 1, 2, 3] := by
  funext i; rw [underOcc_def, figureEight_firstOcc, figureEight_secondOcc]; fin_cases i <;> decide
private lemma figureEight_overOcc_one_zero_zero_zero :
    figureEight.overOcc ![1, 0, 0, 0] = ![0, 4, 7, 6] := by
  funext i; rw [overOcc_def, figureEight_firstOcc, figureEight_secondOcc]; fin_cases i <;> decide
private lemma figureEight_selectedSet_one_zero_zero_zero :
    figureEight.selectedSet ![1, 0, 0, 0] = {5, 1, 2, 3} := by
  rw [selectedSet_def, figureEight_underOcc_one_zero_zero_zero]; decide
/-- On the figure-eight shadow $W = 01231032$, switching crossings $0$ and $1$ from
$\alpha = (1, 0, 0, 0)$ yields a valid predecessor $\alpha^{01} \to \alpha$ across an arc boundary.
-/
theorem figureEight_adj_zero_one :
    figureEight.arcStateDigraph.Adj (arcChangeState ![1, 0, 0, 0] 0 1) ![1, 0, 0, 0] := by
  rw [figureEight.adj_arcChangeState_iff ![1, 0, 0, 0] (by decide),
    figureEight.selectedSet_arcChangeState ![1, 0, 0, 0] (by decide),
    figureEight_selectedSet_one_zero_zero_zero, figureEight_underOcc_one_zero_zero_zero,
    figureEight_overOcc_one_zero_zero_zero]
  decide
/-- On the figure-eight shadow $W = 01231032$, the state $\alpha = (1, 0, 0, 0)$ has exact indegree
$\deg^-(\alpha) = 4$. -/
theorem inDegree_figureEight_one_zero_zero_zero :
    figureEight.arcStateDigraph.inDegree ![1, 0, 0, 0] = 4 := by
  rw [figureEight.inDegree_arcStateDigraph_eq_sum ![1, 0, 0, 0]]
  let u : Fin 4 → Fin 8 := ![5, 1, 2, 3]
  let o : Fin 4 → Fin 8 := ![0, 4, 7, 6]
  have hind {i j : Fin 4} (hij : i < j) :
      figureEight.predecessorIndicator ![1, 0, 0, 0] i j =
        if AreCyclicallyConsecutive (({5, 1, 2, 3} \ {u i, u j}) ∪ {o i, o j}) (o i) (o j)
        then 1 else 0 := by
    rw [predecessorIndicator_def, figureEight.selectedSet_arcChangeState ![1, 0, 0, 0] hij.ne,
      figureEight_selectedSet_one_zero_zero_zero, figureEight_underOcc_one_zero_zero_zero,
      figureEight_overOcc_one_zero_zero_zero]
  have hcongr :
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
          figureEight.predecessorIndicator ![1, 0, 0, 0] p.1 p.2 =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
          if AreCyclicallyConsecutive (({5, 1, 2, 3} \ {u p.1, u p.2}) ∪ {o p.1, o p.2})
              (o p.1) (o p.2) then 1 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ hind (Finset.mem_filter.mp hp).2
  rw [hcongr]; decide
end FigureEightIndegreeBenchmark
end KnotShadow
end Papers.arxiv_2608_07319

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2609_40077.TreeHistory

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Online Matching Execution Traces and Matching Subgraphs

This module formalizes unmatched-vertex transitions, deterministic nonanticipating online matching
policies `DetOnlinePolicy`, execution traces `DecTrace`, and the induced `SimpleGraph.Subgraph`
matchings `matchingSubgraph` on `treeGraph h` from Section 2 of Gałązka and Wdowicka, *Robust and
Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

## Main declarations

* `Papers.arxiv_2609_40077.rejectUnmatched`, `Papers.arxiv_2609_40077.acceptUnmatched`:
  unmatched-vertex transition maps on `Finset (Fin t)`.
* `Papers.arxiv_2609_40077.DetOnlinePolicy`, `Papers.arxiv_2609_40077.DecTrace`,
  `Papers.arxiv_2609_40077.runTrace`, `Papers.arxiv_2609_40077.unmatchedVerts`,
  `Papers.arxiv_2609_40077.matchCard`: deterministic online policies and execution traces.
* `Papers.arxiv_2609_40077.matchingSubgraph`,
  `Papers.arxiv_2609_40077.matchingSubgraph_isMatching`,
  `Papers.arxiv_2609_40077.mem_unmatchedVerts_iff_notMem_verts`,
  `Papers.arxiv_2609_40077.card_edgeFinset_spanningCoe_matchingSubgraph`,
  `Papers.arxiv_2609_40077.two_mul_matchCard_le`: verified `SimpleGraph.Subgraph.IsMatching`
  construction, unmatched-vertex complement invariant, edge cardinality identity, and `⌊t / 2⌋`
  bound.

## Source correspondence

* `\label{sec:model}` (Section 2): `rejectUnmatched`, `acceptUnmatched`, `DetOnlinePolicy`,
  `matchingSubgraph`, `matchingSubgraph_isMatching`, `matchCard`.
* `\label{thm:learning}` (Section 6.2, pilot matching-size bound `⌊k / 2⌋`):
  `two_mul_matchCard_le`, `matchCard_le_div_two`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Unmatched vertex sets -/

/-- Unmatched vertex set at time `t + 1` after rejecting the edge at step `t → t + 1`:
all vertices in `U` remain unmatched and `Fin.last t` enters the unmatched set. -/
def rejectUnmatched {t : ℕ} (U : Finset (Fin t)) : Finset (Fin (t + 1)) :=
  insert (Fin.last t) (U.map Fin.castSuccEmb)

/-- Unmatched vertex set at time `t + 1` after accepting the edge from `Fin.last t` to `v ∈ U`:
both `Fin.last t` and `v` are matched and removed from the unmatched set. -/
def acceptUnmatched {t : ℕ} (U : Finset (Fin t)) (v : Fin t) : Finset (Fin (t + 1)) :=
  (U.erase v).map Fin.castSuccEmb

theorem rejectUnmatched_def {t : ℕ} (U : Finset (Fin t)) :
    rejectUnmatched U = insert (Fin.last t) (U.map Fin.castSuccEmb) := by
  unfold rejectUnmatched; rfl

theorem acceptUnmatched_def {t : ℕ} (U : Finset (Fin t)) (v : Fin t) :
    acceptUnmatched U v = (U.erase v).map Fin.castSuccEmb := by
  unfold acceptUnmatched; rfl

theorem notMem_map_castSuccEmb_last {t : ℕ} (U : Finset (Fin t)) :
    Fin.last t ∉ U.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro u _; exact ne_of_lt (Fin.castSucc_lt_last u)

theorem sum_rejectUnmatched {t : ℕ} (U : Finset (Fin t)) (f : Fin (t + 1) → ℝ) :
    ∑ w ∈ rejectUnmatched U, f w = f (Fin.last t) + ∑ u ∈ U, f u.castSucc := by
  rw [rejectUnmatched_def, Finset.sum_insert (notMem_map_castSuccEmb_last U), Finset.sum_map]; rfl

theorem sum_acceptUnmatched {t : ℕ} (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U)
    (f : Fin (t + 1) → ℝ) :
    ∑ w ∈ acceptUnmatched U v, f w = (∑ u ∈ U, f u.castSucc) - f v.castSucc := by
  rw [acceptUnmatched_def, Finset.sum_map]; exact Finset.sum_erase_eq_sub hv

theorem rejectUnmatched_mono {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : U₁ ⊆ U₂) :
    rejectUnmatched U₁ ⊆ rejectUnmatched U₂ :=
  Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hU)

theorem acceptUnmatched_mono {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : U₁ ⊆ U₂) (v : Fin t) :
    acceptUnmatched U₁ v ⊆ acceptUnmatched U₂ v :=
  Finset.map_subset_map.mpr (Finset.erase_subset_erase v hU)

/-! ### 2. Deterministic online policies, execution traces, and matching subgraphs -/

/-- A deterministic nonanticipating online matching policy specifying Boolean accept/reject
decisions at the seed edge (`t = 2`) and at each arrival step `t → t + 1`. -/
structure DetOnlinePolicy where
  /-- Whether to accept the initial seed edge `{0, 1}` at time `2`. -/
  seedDec : Bool
  /-- Whether to accept a feasible arrival attached to parent `v : Fin t` at state `(h, U)`. -/
  acceptDec : ∀ (t : ℕ), TreeHistory t → Finset (Fin t) → Fin t → Bool

/-- Decision trace along a tree history `h : TreeHistory t`, recording the unmatched vertex set
and the cardinality of accepted edges after executing a deterministic policy through time `t`. -/
structure DecTrace (t : ℕ) where
  /-- Unmatched vertices remaining at time `t`. -/
  unmatched : Finset (Fin t)
  /-- Number of edges accepted through time `t`. -/
  card : ℕ
  deriving DecidableEq

/-- Execute `π : DetOnlinePolicy` sequentially along a tree history `h : TreeHistory t` to produce
its decision trace `(unmatched, card)`. -/
def runTrace (π : DetOnlinePolicy) : ∀ {t : ℕ}, TreeHistory t → DecTrace t
  | 0, _ => ⟨∅, 0⟩
  | 1, _ => ⟨Finset.univ, 0⟩
  | 2, _ => if π.seedDec then ⟨∅, 1⟩ else ⟨Finset.univ, 0⟩
  | s + 3, (h, p) =>
    let tr := runTrace π h
    if p ∈ tr.unmatched ∧ π.acceptDec (s + 2) h tr.unmatched p = true then
      ⟨acceptUnmatched tr.unmatched p, tr.card + 1⟩
    else
      ⟨rejectUnmatched tr.unmatched, tr.card⟩

/-- Unmatched vertices remaining at time `t` after running `π` on `h`. -/
def unmatchedVerts (π : DetOnlinePolicy) {t : ℕ} (h : TreeHistory t) : Finset (Fin t) :=
  (runTrace π h).unmatched

/-- Number of edges matched by `π` along `h`. -/
def matchCard (π : DetOnlinePolicy) {t : ℕ} (h : TreeHistory t) : ℕ :=
  (runTrace π h).card

@[simp]
theorem runTrace_zero (π : DetOnlinePolicy) (h : TreeHistory 0) :
    runTrace π h = ⟨∅, 0⟩ := by
  unfold runTrace; rfl

@[simp]
theorem runTrace_one (π : DetOnlinePolicy) (h : TreeHistory 1) :
    runTrace π h = ⟨Finset.univ, 0⟩ := by
  unfold runTrace; rfl

theorem runTrace_init (π : DetOnlinePolicy) :
    runTrace π initHistory = if π.seedDec then ⟨∅, 1⟩ else ⟨Finset.univ, 0⟩ := by
  unfold runTrace; rfl

@[simp]
theorem runTrace_two (π : DetOnlinePolicy) (h : TreeHistory 2) :
    runTrace π h = if π.seedDec then ⟨∅, 1⟩ else ⟨Finset.univ, 0⟩ := by
  rw [treeHistory_two_eq_initHistory h, runTrace_init]

@[simp]
theorem runTrace_extendHistory (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) (p : Fin t) :
    runTrace π (extendHistory h p) =
      if p ∈ (runTrace π h).unmatched ∧
          π.acceptDec t h (runTrace π h).unmatched p = true then
        ⟨acceptUnmatched (runTrace π h).unmatched p, (runTrace π h).card + 1⟩
      else
        ⟨rejectUnmatched (runTrace π h).unmatched, (runTrace π h).card⟩ := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t <;> rfl

@[simp]
theorem unmatchedVerts_zero (π : DetOnlinePolicy) (h : TreeHistory 0) :
    unmatchedVerts π h = ∅ := by
  unfold unmatchedVerts; rw [runTrace_zero]

@[simp]
theorem unmatchedVerts_one (π : DetOnlinePolicy) (h : TreeHistory 1) :
    unmatchedVerts π h = Finset.univ := by
  unfold unmatchedVerts; rw [runTrace_one]

theorem unmatchedVerts_init (π : DetOnlinePolicy) :
    unmatchedVerts π initHistory = if π.seedDec then ∅ else Finset.univ := by
  unfold unmatchedVerts; rw [runTrace_init]; split_ifs <;> rfl

@[simp]
theorem unmatchedVerts_two (π : DetOnlinePolicy) (h : TreeHistory 2) :
    unmatchedVerts π h = if π.seedDec then ∅ else Finset.univ := by
  rw [treeHistory_two_eq_initHistory h, unmatchedVerts_init]

@[simp]
theorem matchCard_zero (π : DetOnlinePolicy) (h : TreeHistory 0) :
    matchCard π h = 0 := by
  unfold matchCard; rw [runTrace_zero]

@[simp]
theorem matchCard_one (π : DetOnlinePolicy) (h : TreeHistory 1) :
    matchCard π h = 0 := by
  unfold matchCard; rw [runTrace_one]

theorem matchCard_init (π : DetOnlinePolicy) :
    matchCard π initHistory = if π.seedDec then 1 else 0 := by
  unfold matchCard; rw [runTrace_init]; split_ifs <;> rfl

@[simp]
theorem matchCard_two (π : DetOnlinePolicy) (h : TreeHistory 2) :
    matchCard π h = if π.seedDec then 1 else 0 := by
  rw [treeHistory_two_eq_initHistory h, matchCard_init]

theorem unmatchedVerts_extendHistory (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) (p : Fin t) :
    unmatchedVerts π (extendHistory h p) =
      if p ∈ unmatchedVerts π h ∧ π.acceptDec t h (unmatchedVerts π h) p = true then
        acceptUnmatched (unmatchedVerts π h) p
      else
        rejectUnmatched (unmatchedVerts π h) := by
  unfold unmatchedVerts; rw [runTrace_extendHistory π ht h p]; split_ifs <;> rfl

theorem matchCard_extendHistory (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) (p : Fin t) :
    matchCard π (extendHistory h p) =
      matchCard π h +
        (if p ∈ unmatchedVerts π h ∧ π.acceptDec t h (unmatchedVerts π h) p = true
          then 1 else 0) := by
  unfold matchCard unmatchedVerts; rw [runTrace_extendHistory π ht h p]; split_ifs <;> rfl

/-- Graph embedding from `treeGraph h` to `extendTreeGraph (treeGraph h) p` via `Fin.castSucc`. -/
private def castSuccHom {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    G →g extendTreeGraph G p where
  toFun := Fin.castSucc
  map_rel' {_ _} hadj := (extendTreeGraph_adj_castSucc_castSucc G p _ _).mpr hadj

private lemma castSuccHom_injective {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    Function.Injective (castSuccHom G p) :=
  fun _ _ hxy ↦ Fin.castSucc_injective _ hxy

private lemma seedEdge_adj : (treeGraph initHistory).Adj 0 1 := by
  rw [treeGraph_initHistory]
  simp

private lemma extendStep_adj {s : ℕ} (h : TreeHistory (s + 2)) (p : Fin (s + 2)) :
    (extendTreeGraph (treeGraph h) p).Adj (Fin.last (s + 2)) p.castSucc :=
  (extendTreeGraph_adj_last_castSucc (treeGraph h) p p).mpr rfl

/-- Matching subgraph on `treeGraph h` constructed online by executing `π : DetOnlinePolicy` along
`h : TreeHistory t`. -/
def matchingSubgraph (π : DetOnlinePolicy) :
    ∀ {t : ℕ} (h : TreeHistory t), (treeGraph h).Subgraph
  | 0, _ => ⊥
  | 1, _ => ⊥
  | 2, _ =>
    if π.seedDec then (treeGraph initHistory).subgraphOfAdj seedEdge_adj else ⊥
  | s + 3, (h, p) =>
    let Gstep := extendTreeGraph (treeGraph h) p
    let M' : Gstep.Subgraph := (matchingSubgraph π h).map (castSuccHom (treeGraph h) p)
    if p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true then
      M' ⊔ Gstep.subgraphOfAdj (extendStep_adj h p)
    else
      M'

/-- Adjacency characterization for `matchingSubgraph π h` at `t = 2`. -/
theorem matchingSubgraph_two_adj_iff (π : DetOnlinePolicy) (h : TreeHistory 2) (u v : Fin 2) :
    (matchingSubgraph π h).Adj u v ↔ π.seedDec = true ∧ s(u, v) = s(0, 1) := by
  change (if π.seedDec then (treeGraph initHistory).subgraphOfAdj seedEdge_adj else ⊥).Adj u v ↔ _
  cases hseed : π.seedDec
  · simp
  · simp [SimpleGraph.subgraphOfAdj_adj, eq_comm]

/-- Adjacency characterization for `matchingSubgraph π (h, p)` at `t = s + 3`. -/
theorem matchingSubgraph_succ_adj_iff (π : DetOnlinePolicy) {s : ℕ}
    (h : TreeHistory (s + 2)) (p : Fin (s + 2)) (u v : Fin (s + 3)) :
    (matchingSubgraph π (t := s + 3) (h, p)).Adj u v ↔
      (∃ a b : Fin (s + 2), (matchingSubgraph π h).Adj a b ∧ a.castSucc = u ∧ b.castSucc = v) ∨
        (p ∈ (runTrace π h).unmatched ∧
          π.acceptDec (s + 2) h (runTrace π h).unmatched p = true ∧
          s(u, v) = s(Fin.last (s + 2), p.castSucc)) := by
  change (if p ∈ (runTrace π h).unmatched ∧
      π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
    then (matchingSubgraph π h).map (castSuccHom (treeGraph h) p) ⊔
      (extendTreeGraph (treeGraph h) p).subgraphOfAdj (extendStep_adj h p)
    else (matchingSubgraph π h).map (castSuccHom (treeGraph h) p)).Adj u v ↔ _
  by_cases hacc :
      p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
  · simp only [hacc, ↓reduceIte, SimpleGraph.Subgraph.sup_adj, SimpleGraph.Subgraph.map_adj,
      Relation.Map, SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff, true_and]
    constructor
    · rintro (hleft | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact Or.inl hleft
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (hleft | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact Or.inl hleft
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp only [hacc, ↓reduceIte, SimpleGraph.Subgraph.map_adj, Relation.Map]
    constructor
    · exact Or.inl
    · rintro (hleft | ⟨hp, ha, _⟩)
      · exact hleft
      · exact (hacc ⟨hp, ha⟩).elim

/-- Decidable adjacency for `matchingSubgraph π h`. -/
instance instDecidableRelMatchingSubgraphAdj (π : DetOnlinePolicy) :
    ∀ {t : ℕ} (h : TreeHistory t), DecidableRel (matchingSubgraph π h).Adj
  | 0, _ => fun _ _ ↦ inferInstanceAs (Decidable False)
  | 1, _ => fun _ _ ↦ inferInstanceAs (Decidable False)
  | 2, h => fun u v ↦
    decidable_of_iff (π.seedDec = true ∧ s(u, v) = s(0, 1))
      (matchingSubgraph_two_adj_iff π h u v).symm
  | s + 3, (h, p) => fun u v ↦
    have := instDecidableRelMatchingSubgraphAdj π h
    decidable_of_iff
      ((∃ a b : Fin (s + 2), (matchingSubgraph π h).Adj a b ∧ a.castSucc = u ∧ b.castSucc = v) ∨
        (p ∈ (runTrace π h).unmatched ∧
          π.acceptDec (s + 2) h (runTrace π h).unmatched p = true ∧
          s(u, v) = s(Fin.last (s + 2), p.castSucc)))
      (matchingSubgraph_succ_adj_iff π h p u v).symm

/-- Decidable adjacency for `(matchingSubgraph π h).spanningCoe`. -/
instance instDecidableRelMatchingSubgraphSpanningCoeAdj (π : DetOnlinePolicy) {t : ℕ}
    (h : TreeHistory t) : DecidableRel (matchingSubgraph π h).spanningCoe.Adj :=
  fun u v ↦ instDecidableRelMatchingSubgraphAdj π h u v

private lemma matchingSubgraph_invariant (π : DetOnlinePolicy) :
    ∀ {t : ℕ} (_ : 2 ≤ t) (h : TreeHistory t),
      (matchingSubgraph π h).IsMatching ∧
      (∀ u : Fin t, u ∈ (runTrace π h).unmatched ↔ u ∉ (matchingSubgraph π h).verts) ∧
      ((matchingSubgraph π h).edgeSet.ncard = (runTrace π h).card)
  | 0, ht, _ => (Nat.not_succ_le_zero 1 ht).elim
  | 1, ht, _ => (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
  | 2, _, h => by
    obtain rfl : h = initHistory := treeHistory_two_eq_initHistory h
    change
      (if π.seedDec then (treeGraph initHistory).subgraphOfAdj seedEdge_adj else ⊥).IsMatching ∧
      (∀ u : Fin 2, u ∈ (runTrace π initHistory).unmatched ↔
        u ∉ (if π.seedDec then (treeGraph initHistory).subgraphOfAdj seedEdge_adj else ⊥).verts) ∧
      ((if π.seedDec then (treeGraph initHistory).subgraphOfAdj seedEdge_adj else ⊥).edgeSet.ncard =
        (runTrace π initHistory).card)
    rw [runTrace_init]
    cases hseed : π.seedDec
    · simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.Subgraph.edgeSet_bot, Set.ncard_empty,
        SimpleGraph.Subgraph.verts_bot, Set.mem_empty_iff_false, not_false_eq_true, Finset.mem_univ,
        forall_const]
      exact ⟨fun _ hv ↦ by simp at hv, trivial, trivial⟩
    · simp only [↓reduceIte, SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton,
        SimpleGraph.subgraphOfAdj_verts]
      refine ⟨SimpleGraph.Subgraph.IsMatching.subgraphOfAdj seedEdge_adj, fun u ↦ ?_, trivial⟩
      fin_cases u <;> simp
  | s + 3, _, (h, p) => by
    have hs : 2 ≤ s + 2 := by omega
    obtain ⟨hM, hverts, hcard⟩ := matchingSubgraph_invariant π hs h
    let hp : TreeHistory (s + 3) := (h, p)
    let Gstep := extendTreeGraph (treeGraph h) p
    let M' : Gstep.Subgraph := (matchingSubgraph π h).map (castSuccHom (treeGraph h) p)
    have hM' : M'.IsMatching := hM.map (castSuccHom (treeGraph h) p) (castSuccHom_injective _ _)
    have hM'_verts : ∀ u : Fin (s + 3), u ∈ M'.verts ↔
        ∃ u' : Fin (s + 2), u'.castSucc = u ∧ u' ∈ (matchingSubgraph π h).verts := by
      intro u
      rw [SimpleGraph.Subgraph.map_verts]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, rfl, hx⟩
      · rintro ⟨x, rfl, hx⟩
        exact ⟨x, hx, rfl⟩
    have hM'_card : M'.edgeSet.ncard = (runTrace π h).card := by
      have hinj : Function.Injective (Sym2.map (castSuccHom (treeGraph h) p)) :=
        Sym2.map.injective (castSuccHom_injective _ _)
      rw [← hcard]
      dsimp [M']
      rw [SimpleGraph.Subgraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ hinj
    have hlast_notMem : Fin.last (s + 2) ∉ M'.verts := by
      intro hmem
      rcases (hM'_verts (Fin.last (s + 2))).mp hmem with ⟨u', hu', _⟩
      exact (Fin.castSucc_lt_last u').ne hu'
    change
      (if p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
        then M' ⊔ Gstep.subgraphOfAdj (extendStep_adj h p) else M').IsMatching ∧
      (∀ u : Fin (s + 3), u ∈ (runTrace π hp).unmatched ↔
        u ∉ (if p ∈ (runTrace π h).unmatched ∧
            π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
          then M' ⊔ Gstep.subgraphOfAdj (extendStep_adj h p) else M').verts) ∧
      ((if p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
        then M' ⊔ Gstep.subgraphOfAdj (extendStep_adj h p) else M').edgeSet.ncard =
        (runTrace π hp).card)
    have htr : runTrace π hp =
        if p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
        then ⟨acceptUnmatched (runTrace π h).unmatched p, (runTrace π h).card + 1⟩
        else ⟨rejectUnmatched (runTrace π h).unmatched, (runTrace π h).card⟩ := rfl
    rw [htr]
    by_cases hacc :
        p ∈ (runTrace π h).unmatched ∧ π.acceptDec (s + 2) h (runTrace π h).unmatched p = true
    · simp only [hacc.1, hacc.2, and_self, ↓reduceIte]
      have hp_notMem_M : p ∉ (matchingSubgraph π h).verts := (hverts p).mp hacc.1
      have hp_notMem_M' : p.castSucc ∉ M'.verts := by
        intro hmem
        rcases (hM'_verts p.castSucc).mp hmem with ⟨u', hu', hu'mem⟩
        exact hp_notMem_M (Fin.castSucc_injective _ hu' ▸ hu'mem)
      let Enew := Gstep.subgraphOfAdj (extendStep_adj h p)
      have hEnew : Enew.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj _
      have hdisj : Disjoint M'.support Enew.support := by
        rw [hM'.support_eq_verts, hEnew.support_eq_verts, Set.disjoint_iff]
        intro x ⟨hx1, hx2⟩
        simp only [Enew, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx2
        rcases hx2 with rfl | rfl
        · exact hlast_notMem hx1
        · exact hp_notMem_M' hx1
      have hsup : (M' ⊔ Enew).IsMatching := hM'.sup hEnew hdisj
      have hedge_notMem : s(Fin.last (s + 2), p.castSucc) ∉ M'.edgeSet := by
        intro hmem
        exact hlast_notMem (M'.edge_vert hmem)
      have hedge_card : (M' ⊔ Enew).edgeSet.ncard = (runTrace π h).card + 1 := by
        rw [SimpleGraph.Subgraph.edgeSet_sup]
        simp only [Enew, SimpleGraph.edgeSet_subgraphOfAdj]
        rw [Set.union_singleton, Set.ncard_insert_of_notMem hedge_notMem (Set.toFinite _), hM'_card]
      refine ⟨hsup, fun u ↦ ?_, hedge_card⟩
      rw [SimpleGraph.Subgraph.verts_sup]
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      rw [acceptUnmatched_def, Finset.mem_map]
      induction u using Fin.lastCases with
      | last =>
        constructor
        · rintro ⟨u', _, hu'⟩
          exact ((Fin.castSucc_lt_last u').ne hu').elim
        · rintro ⟨_, hne, _⟩
          exact (hne rfl).elim
      | cast u' =>
        simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
          Finset.mem_erase, ne_eq, hverts u']
        rw [hM'_verts u'.castSucc]
        constructor
        · rintro ⟨hne, hnot⟩
          refine ⟨fun hm ↦ ?_, fun h1 ↦ (Fin.castSucc_lt_last u').ne h1, hne⟩
          rcases hm with ⟨v', hv', hv'm⟩
          exact hnot (Fin.castSucc_injective _ hv' ▸ hv'm)
        · rintro ⟨hnot, _, hne⟩
          exact ⟨hne, fun hu' ↦ hnot ⟨u', rfl, hu'⟩⟩
    · have hnot : ¬ (p ∈ (runTrace π h).unmatched ∧
          π.acceptDec (s + 2) h (runTrace π h).unmatched p = true) := hacc
      simp only [hnot, ↓reduceIte]
      refine ⟨hM', fun u ↦ ?_, hM'_card⟩
      rw [rejectUnmatched_def, Finset.mem_insert, Finset.mem_map]
      induction u using Fin.lastCases with
      | last =>
        constructor
        · intro _; exact hlast_notMem
        · intro _; left; rfl
      | cast u' =>
        simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, hverts u']
        rw [hM'_verts u'.castSucc]
        constructor
        · rintro (hlast | hnot')
          · exact ((Fin.castSucc_lt_last u').ne hlast).elim
          · rintro ⟨v', hv', hv'm⟩
            exact hnot' (Fin.castSucc_injective _ hv' ▸ hv'm)
        · intro hnot'
          right
          exact fun hu' ↦ hnot' ⟨u', rfl, hu'⟩

/-- Every online execution of `π : DetOnlinePolicy` on a tree history `h : TreeHistory t` (`2 ≤ t`)
produces a genuine `SimpleGraph.Subgraph.IsMatching` on `treeGraph h`. -/
theorem matchingSubgraph_isMatching (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) : (matchingSubgraph π h).IsMatching :=
  (matchingSubgraph_invariant π ht h).1

/-- The unmatched vertex set `unmatchedVerts π h` is the exact complement of the matched vertex set
`(matchingSubgraph π h).verts`. -/
theorem mem_unmatchedVerts_iff_notMem_verts (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) (u : Fin t) :
    u ∈ unmatchedVerts π h ↔ u ∉ (matchingSubgraph π h).verts :=
  (matchingSubgraph_invariant π ht h).2.1 u

/-- The cardinality of the edge set `(matchingSubgraph π h).edgeSet` equals `matchCard π h`. -/
theorem ncard_edgeSet_matchingSubgraph (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) :
    (matchingSubgraph π h).edgeSet.ncard = matchCard π h :=
  (matchingSubgraph_invariant π ht h).2.2

/-- The cardinality of the edge finset `(matchingSubgraph π h).spanningCoe.edgeFinset` equals
`matchCard π h`. -/
theorem card_edgeFinset_spanningCoe_matchingSubgraph (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) :
    (matchingSubgraph π h).spanningCoe.edgeFinset.card = matchCard π h := by
  unfold matchCard
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    SimpleGraph.Subgraph.edgeSet_spanningCoe]
  exact (matchingSubgraph_invariant π ht h).2.2

private lemma two_mul_ncard_edgeSet_eq_ncard_verts {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have := Fintype.ofFinite V
  have hdeg := SimpleGraph.sum_degrees_support_eq_twice_card_edges M.spanningCoe
  have hedges : M.spanningCoe.edgeFinset.card = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
      SimpleGraph.Subgraph.edgeSet_spanningCoe]
  have hsupp : M.spanningCoe.support = M.verts := by
    rw [← hM.support_eq_verts]
    ext v
    simp [SimpleGraph.mem_support, SimpleGraph.Subgraph.mem_support]
  have hsum : ∑ v ∈ M.spanningCoe.support, M.spanningCoe.degree v = M.verts.ncard := by
    have h1 : ∀ v ∈ M.spanningCoe.support.toFinset, M.spanningCoe.degree v = 1 := by
      intro v hv
      rw [Set.mem_toFinset, hsupp] at hv
      rw [SimpleGraph.Subgraph.degree_spanningCoe]
      exact SimpleGraph.Subgraph.isMatching_iff_forall_degree.mp hM v hv
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card', hsupp]
  rw [← hedges, ← hdeg, hsum]

/-- Every online matching on `t ≥ 2` vertices has at most `⌊t / 2⌋` edges
(`2 * matchCard π h ≤ t`). -/
theorem two_mul_matchCard_le (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    2 * matchCard π h ≤ t := by
  have hinv := matchingSubgraph_invariant π ht h
  unfold matchCard
  rw [← hinv.2.2, two_mul_ncard_edgeSet_eq_ncard_verts hinv.1]
  have hle : (matchingSubgraph π h).verts.ncard ≤ (Set.univ : Set (Fin t)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  simpa using hle

theorem matchCard_le_div_two (π : DetOnlinePolicy) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    matchCard π h ≤ t / 2 := by
  have h2 := two_mul_matchCard_le π ht h
  omega

end Papers.arxiv_2609_40077

end

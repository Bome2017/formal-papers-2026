module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Sym

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic Network Creation Games on Temporal Graphs: Core Definitions

This module defines the game-theoretic and temporal-graph carriers of Section 2 (`sec:definition`)
of Bui-Xuan, Nguyen, Setbel, Tixeuil, and Yamauchi, *The Price of Universal Temporal Reachability*
(`arXiv:2603.15176`), together with their basic semantic API.

## Main definitions

- `Papers.«arxiv-2603.15176».Strategy`, `Papers.«arxiv-2603.15176».Profile`: finite sets of
  `(target, time)` pairs bought by each player and pure strategy profiles `V → Finset (V × ℕ)`.
- `Papers.«arxiv-2603.15176».TemporalGraph`, `Papers.«arxiv-2603.15176».commTemporalGraph`:
  time-labelled undirected graphs `(V, E, λ)` and the communication temporal graph `𝒢[s]` of a
  strategy profile `s`.
- `Papers.«arxiv-2603.15176».TemporalWalk`, `Papers.«arxiv-2603.15176».TemporalPath`: strictly
  increasing temporal walks and simple temporal paths (no repeated vertices).
- `Papers.«arxiv-2603.15176».temporalEDist`, `Papers.«arxiv-2603.15176».temporalDist`,
  `Papers.«arxiv-2603.15176».foremostEDist`, `Papers.«arxiv-2603.15176».fastestEDist`: shortest,
  foremost, and fastest temporal distances (`⊤` when unreachable).
- `Papers.«arxiv-2603.15176».outPlayerECost`, `Papers.«arxiv-2603.15176».inPlayerECost`,
  `Papers.«arxiv-2603.15176».socialECost`, `Papers.«arxiv-2603.15176».graphECost`, real-valued
  counterparts, `IsOutNash`, `IsInNash`, `IsSocialOptimum`, `optSocialCost`,
  `priceOfAnarchyOut`, `priceOfStabilityOut`, `priceOfAnarchyIn`, `priceOfStabilityIn`.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Strategies, Profiles, and Temporal Graphs -/

/-- A pure strategy for a player in the dynamic network creation game on vertex set `V`:
a finite subset of `V × ℕ` specifying target vertices and activation timestamps
(`main.tex:231`). -/
abbrev Strategy (V : Type*) := Finset (V × ℕ)

/-- A strategy profile assigning a pure strategy `s v : Strategy V` to each player `v : V`
(`main.tex:232`). -/
abbrev Profile (V : Type*) := V → Strategy V

/-- A temporal graph `𝒢 = (V, E, λ)` consisting of a simple undirected graph `graph` and a finite
set of natural-number time labels `labels e` on each unordered pair `e`, with empty label sets on
diagonal pairs and non-edges (`main.tex:250-256`). -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- Underlying undirected simple graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Time-label set `λ(e) ⊆ ℕ` on each unordered pair `e : Sym2 V`. -/
  labels : Sym2 V → Finset ℕ
  /-- Diagonal pairs carry no time labels. -/
  labels_diag : ∀ u : V, labels s(u, u) = ∅
  /-- Distinct vertices are adjacent in `graph` iff their pair carries a nonempty label set. -/
  adj_iff_labels_nonempty : ∀ {u v : V}, graph.Adj u v ↔ u ≠ v ∧ (labels s(u, v)).Nonempty

namespace TemporalGraph

variable {V : Type*}

/-- Two temporal graphs with identical label maps are equal. -/
theorem ext_labels {G₁ G₂ : TemporalGraph V} (h : ∀ e : Sym2 V, G₁.labels e = G₂.labels e) :
    G₁ = G₂ := by
  have hfun : G₁.labels = G₂.labels := funext h
  refine TemporalGraph.ext ?_ hfun
  ext u v
  rw [G₁.adj_iff_labels_nonempty, G₂.adj_iff_labels_nonempty, hfun]

/-- A temporal graph has *simple labelling* if every edge carries exactly one time label
(`main.tex:257`). -/
@[expose] def IsSimpleLabelling (G : TemporalGraph V) : Prop :=
  ∀ e ∈ G.graph.edgeSet, (G.labels e).card = 1

/-- Membership `t ∈ G.labels s(u, v)` implies `u ≠ v`. -/
lemma ne_of_mem_labels {G : TemporalGraph V} {u v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, v)) : u ≠ v := by
  intro h
  subst h
  rw [G.labels_diag] at ht
  exact Finset.notMem_empty t ht

/-- Membership `t ∈ G.labels s(u, v)` implies adjacency `G.graph.Adj u v`. -/
lemma adj_of_mem_labels {G : TemporalGraph V} {u v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, v)) : G.graph.Adj u v :=
  G.adj_iff_labels_nonempty.mpr ⟨ne_of_mem_labels ht, ⟨t, ht⟩⟩

/-- Every non-edge has an empty label set. -/
lemma labels_eq_empty_of_not_adj {G : TemporalGraph V} {u v : V}
    (h : ¬ G.graph.Adj u v) : G.labels s(u, v) = ∅ := by
  by_cases huv : u = v
  · subst huv; exact G.labels_diag u
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    exact h (G.adj_of_mem_labels ht)

/-- Every non-edge `e ∉ G.graph.edgeSet` has `G.labels e = ∅`. -/
lemma labels_eq_empty_of_not_mem_edgeSet {G : TemporalGraph V} {e : Sym2 V}
    (he : e ∉ G.graph.edgeSet) : G.labels e = ∅ := by
  induction e using Sym2.ind with
  | _ u v => exact G.labels_eq_empty_of_not_adj he

/-- Total number of edge-time labels `∑_{e ∈ E} |λ(e)|` in a finite temporal graph
(`main.tex:341`), summed over all `e : Sym2 V` (non-edges contribute `0`). -/
def totalLabels [Fintype V] (G : TemporalGraph V) : ℕ :=
  ∑ e : Sym2 V, (G.labels e).card

/-- `totalLabels` equals the sum over `G.graph.edgeFinset`. -/
lemma totalLabels_eq_sum_edgeFinset [Fintype V] (G : TemporalGraph V)
    [DecidableRel G.graph.Adj] :
    G.totalLabels = ∑ e ∈ G.graph.edgeFinset, (G.labels e).card := by
  unfold totalLabels
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ hne ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at hne
  rw [G.labels_eq_empty_of_not_mem_edgeSet hne, Finset.card_empty]

/-- Every edge contributes at least one time label, so `|E| ≤ totalLabels`. -/
lemma card_edgeFinset_le_totalLabels [Fintype V] (G : TemporalGraph V)
    [DecidableRel G.graph.Adj] :
    G.graph.edgeFinset.card ≤ G.totalLabels := by
  have h1 : G.graph.edgeFinset.card = ∑ _e ∈ G.graph.edgeFinset, 1 := by simp
  rw [totalLabels_eq_sum_edgeFinset, h1]
  refine Finset.sum_le_sum fun e he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v => exact Finset.card_pos.mpr (G.adj_iff_labels_nonempty.mp he).2

/-- A simple-labelled temporal graph has `totalLabels = |E|`. -/
lemma totalLabels_eq_card_edgeFinset_of_simple [Fintype V] {G : TemporalGraph V}
    (hsimple : G.IsSimpleLabelling) [DecidableRel G.graph.Adj] :
    G.totalLabels = G.graph.edgeFinset.card := by
  rw [totalLabels_eq_sum_edgeFinset]
  have hcongr : ∀ e ∈ G.graph.edgeFinset, (G.labels e).card = 1 := fun e he ↦
    hsimple e (SimpleGraph.mem_edgeFinset.mp he)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]

/-- Equality `totalLabels = |E|` characterizes simple labelling on finite temporal graphs. -/
lemma isSimpleLabelling_iff_totalLabels_eq [Fintype V] (G : TemporalGraph V)
    [DecidableRel G.graph.Adj] :
    G.IsSimpleLabelling ↔ G.totalLabels = G.graph.edgeFinset.card := by
  constructor
  · exact fun h ↦ totalLabels_eq_card_edgeFinset_of_simple h
  · intro heq e he
    rw [totalLabels_eq_sum_edgeFinset] at heq
    have hle : ∀ x ∈ G.graph.edgeFinset, 1 ≤ (G.labels x).card := by
      intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx
      induction x using Sym2.ind with
      | _ u v => exact Finset.card_pos.mpr (G.adj_iff_labels_nonempty.mp hx).2
    have hsum : ∑ _x ∈ G.graph.edgeFinset, 1 = ∑ x ∈ G.graph.edgeFinset, (G.labels x).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, heq]
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum e (SimpleGraph.mem_edgeFinset.mpr he)).symm

/-- Construct a simple-labelled temporal graph from a `SimpleGraph V` and a single label
`f : Sym2 V → ℕ` on edges. -/
def ofSimple (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) :
    TemporalGraph V where
  graph := H
  labels := fun e ↦ if e ∈ H.edgeSet then {f e} else ∅
  labels_diag := fun u ↦ by
    have : s(u, u) ∉ H.edgeSet := by simp
    simp [this]
  adj_iff_labels_nonempty := fun {u v} ↦ by
    by_cases hadj : H.Adj u v
    · have hne : u ≠ v := H.ne_of_adj hadj
      have hmem : s(u, v) ∈ H.edgeSet := hadj
      simp [hadj, hne, hmem]
    · have hmem : s(u, v) ∉ H.edgeSet := hadj
      simp [hadj, hmem]

/-- Every temporal graph constructed via `ofSimple` has simple labelling. -/
lemma isSimpleLabelling_ofSimple (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) :
    (ofSimple H f).IsSimpleLabelling := by
  intro e he
  have he' : e ∈ H.edgeSet := he
  change (if e ∈ H.edgeSet then ({f e} : Finset ℕ) else ∅).card = 1
  simp [he']

/-- Time label membership for `ofSimple`. -/
lemma mem_labels_ofSimple (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ)
    {u v : V} {t : ℕ} :
    t ∈ (ofSimple H f).labels s(u, v) ↔ H.Adj u v ∧ t = f s(u, v) := by
  change t ∈ (if s(u, v) ∈ H.edgeSet then ({f s(u, v)} : Finset ℕ) else ∅) ↔ _
  by_cases h : H.Adj u v
  · have hmem : s(u, v) ∈ H.edgeSet := h
    simp [h, hmem]
  · have hmem : s(u, v) ∉ H.edgeSet := h
    simp [h, hmem]

end TemporalGraph

section CommGraph

variable {V : Type*}

/-- Labels contributed to an unordered pair `s(u, v)` by a strategy profile `s`
(`main.tex:254`). -/
private def pairLabels [DecidableEq V] (s : Profile V) (u v : V) : Finset ℕ :=
  if u = v then ∅
  else ((s u).filter (fun p ↦ p.1 = v)).image Prod.snd ∪
    ((s v).filter (fun p ↦ p.1 = u)).image Prod.snd

private lemma pairLabels_symm [DecidableEq V] (s : Profile V) (u v : V) :
    pairLabels s u v = pairLabels s v u := by
  unfold pairLabels
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', Finset.union_comm]

private lemma mem_pairLabels_iff [DecidableEq V] (s : Profile V) {u v : V} {t : ℕ} :
    t ∈ pairLabels s u v ↔ u ≠ v ∧ ((v, t) ∈ s u ∨ (u, t) ∈ s v) := by
  unfold pairLabels
  by_cases h : u = v
  · simp [h]
  · simp only [h, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.exists,
      ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨a, b, ⟨hm, rfl⟩, rfl⟩ | ⟨a, b, ⟨hm, rfl⟩, rfl⟩)
      · exact Or.inl hm
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl ⟨v, t, ⟨hm, rfl⟩, rfl⟩
      · exact Or.inr ⟨u, t, ⟨hm, rfl⟩, rfl⟩

/-- The communication temporal graph `𝒢[s] = (V, E[s], λ[s])` induced by a strategy profile `s`
(`main.tex:250-255`). -/
def commTemporalGraph [DecidableEq V] (s : Profile V) : TemporalGraph V where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ t : ℕ, (v, t) ∈ s u ∨ (u, t) ∈ s v
      symm := ⟨fun _ _ ⟨hne, t, ht⟩ ↦ ⟨hne.symm, t, ht.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  labels := Sym2.lift ⟨pairLabels s, pairLabels_symm s⟩
  labels_diag := fun u ↦ by
    change pairLabels s u u = ∅
    simp [pairLabels]
  adj_iff_labels_nonempty := fun {u v} ↦ by
    change (u ≠ v ∧ ∃ t, (v, t) ∈ s u ∨ (u, t) ∈ s v) ↔ u ≠ v ∧ (pairLabels s u v).Nonempty
    constructor
    · rintro ⟨hne, t, ht⟩
      exact ⟨hne, t, (mem_pairLabels_iff s).mpr ⟨hne, ht⟩⟩
    · rintro ⟨hne, t, ht⟩
      exact ⟨hne, t, ((mem_pairLabels_iff s).mp ht).2⟩

/-- Membership characterization of `commTemporalGraph` time labels. -/
lemma mem_commTemporalGraph_labels [DecidableEq V] (s : Profile V) {u v : V} {t : ℕ} :
    t ∈ (commTemporalGraph s).labels s(u, v) ↔ u ≠ v ∧ ((v, t) ∈ s u ∨ (u, t) ∈ s v) :=
  mem_pairLabels_iff s

/-- Adjacency characterization of `commTemporalGraph`. -/
lemma commTemporalGraph_adj [DecidableEq V] (s : Profile V) {u v : V} :
    (commTemporalGraph s).graph.Adj u v ↔ u ≠ v ∧ ∃ t : ℕ, (v, t) ∈ s u ∨ (u, t) ∈ s v :=
  Iff.rfl

/-- A profile has *no self-loops* if no player `v` buys `(v, t)`. -/
@[expose] def Profile.NoSelfLoops (s : Profile V) : Prop :=
  ∀ v : V, ∀ t : ℕ, (v, t) ∉ s v

/-- A profile has *no double-bought edge-time labels* if no `(u, v, t)` is bought by both
endpoints (`main.tex:338`). -/
@[expose] def Profile.NoDoubleBought (s : Profile V) : Prop :=
  ∀ u v : V, ∀ t : ℕ, (v, t) ∈ s u → (u, t) ∉ s v

/-- The total number of distinct edge-time labels in `𝒢[s]` never exceeds `∑ v, |s(v)|`. -/
lemma totalLabels_commTemporalGraph_le [Fintype V] [DecidableEq V] (s : Profile V) :
    (commTemporalGraph s).totalLabels ≤ ∑ v : V, (s v).card := by
  let lhsSet : Finset (Σ e : Sym2 V, ℕ) :=
    Finset.univ.sigma fun e ↦ (commTemporalGraph s).labels e
  let rhsSet : Finset (Σ v : V, V × ℕ) := Finset.univ.sigma s
  have hlhs : lhsSet.card = (commTemporalGraph s).totalLabels := by
    simp [lhsSet, TemporalGraph.totalLabels]
  have hrhs : rhsSet.card = ∑ v : V, (s v).card := by
    simp [rhsSet]
  rw [← hlhs, ← hrhs]
  have hsub : lhsSet ⊆ rhsSet.image (fun p ↦ ⟨s(p.1, p.2.1), p.2.2⟩) := by
    intro ⟨e, t⟩ hmem
    rw [Finset.mem_sigma] at hmem
    rcases hmem with ⟨_, ht⟩
    induction e using Sym2.ind with
    | _ u v =>
      have ht' := (mem_commTemporalGraph_labels s).mp ht
      rw [Finset.mem_image]
      rcases ht'.2 with h1 | h2
      · refine ⟨⟨u, (v, t)⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ u, h1⟩
      · refine ⟨⟨v, (u, t)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          exact ⟨Finset.mem_univ v, h2⟩
        · simp [Sym2.eq_swap]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- When a profile has no self-loops and no double-bought edge-time labels,
`∑ v, |s(v)| = totalLabels (commTemporalGraph s)` (`main.tex:338-341`). -/
lemma sum_card_eq_totalLabels_commTemporalGraph [Fintype V] [DecidableEq V] {s : Profile V}
    (hloop : s.NoSelfLoops) (hdbl : s.NoDoubleBought) :
    ∑ v : V, (s v).card = (commTemporalGraph s).totalLabels := by
  let lhsSet : Finset (Σ e : Sym2 V, ℕ) :=
    Finset.univ.sigma fun e ↦ (commTemporalGraph s).labels e
  let rhsSet : Finset (Σ v : V, V × ℕ) := Finset.univ.sigma s
  have hlhs : lhsSet.card = (commTemporalGraph s).totalLabels := by
    simp [lhsSet, TemporalGraph.totalLabels]
  have hrhs : rhsSet.card = ∑ v : V, (s v).card := by
    simp [rhsSet]
  rw [← hlhs, ← hrhs]
  refine Finset.card_bij (fun p _ ↦ ⟨s(p.1, p.2.1), p.2.2⟩) ?_ ?_ ?_
  · intro ⟨u, (v, t)⟩ hmem
    rw [Finset.mem_sigma] at hmem
    have huv : u ≠ v := by
      intro h; subst h; exact hloop u t hmem.2
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_univ _, (mem_commTemporalGraph_labels s).mpr ⟨huv, Or.inl hmem.2⟩⟩
  · intro ⟨u₁, (v₁, t₁)⟩ h1 ⟨u₂, (v₂, t₂)⟩ h2 heq
    rw [Finset.mem_sigma] at h1 h2
    have hsym : s(u₁, v₁) = s(u₂, v₂) := congrArg Sigma.fst heq
    have ht : t₁ = t₂ := by
      have := congrArg Sigma.snd heq
      simpa using this
    subst ht
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h2.2 (hdbl u₁ v₁ t₁ h1.2)
  · intro ⟨e, t⟩ hmem
    rw [Finset.mem_sigma] at hmem
    rcases hmem with ⟨_, ht⟩
    induction e using Sym2.ind with
    | _ u v =>
      have ht' := (mem_commTemporalGraph_labels s).mp ht
      rcases ht'.2 with h1 | h2
      · refine ⟨⟨u, (v, t)⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ u, h1⟩
      · refine ⟨⟨v, (u, t)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          exact ⟨Finset.mem_univ v, h2⟩
        · simp [Sym2.eq_swap]

end CommGraph

/-! ### Temporal Walks, Simple Temporal Paths, and Temporal Distances -/

section TemporalPaths

variable {V : Type*}

/-- Endpoint vertex reached from `u` after traversing `steps : List (V × ℕ)`. -/
@[expose] def endVertex : V → List (V × ℕ) → V
  | u, [] => u
  | _, (w, _) :: rest => endVertex w rest

/-- Empty step list ends at the starting vertex. -/
@[simp] lemma endVertex_nil (u : V) : endVertex u [] = u := rfl

/-- Prepending a step `(w, t)` shifts the starting vertex to `w`. -/
@[simp] lemma endVertex_cons (u w : V) (t : ℕ) (rest : List (V × ℕ)) :
    endVertex u ((w, t) :: rest) = endVertex w rest := rfl

/-- Every step `(w, t)` in `steps` starting from `u` uses an active edge-time label
`t ∈ G.labels s(cur, w)`. -/
@[expose] def ValidSteps (G : TemporalGraph V) : V → List (V × ℕ) → Prop
  | _, [] => True
  | u, (w, t) :: rest => t ∈ G.labels s(u, w) ∧ ValidSteps G w rest

/-- Vertex sequence visited by `steps` starting at `u`. -/
@[expose] def walkVertices (u : V) (steps : List (V × ℕ)) : List V :=
  u :: steps.map Prod.fst

/-- Vertex sequence of an empty step list is the singleton `[u]`. -/
@[simp] lemma walkVertices_nil (u : V) : walkVertices u [] = [u] := rfl

/-- Vertex sequence of a cons step list starts with `u` followed by `walkVertices w rest`. -/
@[simp] lemma walkVertices_cons (u w : V) (t : ℕ) (rest : List (V × ℕ)) :
    walkVertices u ((w, t) :: rest) = u :: walkVertices w rest := rfl

/-- Explicit map characterization of `walkVertices`. -/
lemma walkVertices_eq_cons_map (u : V) (steps : List (V × ℕ)) :
    walkVertices u steps = u :: steps.map Prod.fst := rfl

/-- Timestamp sequence along `steps`. -/
@[expose] def walkTimes (steps : List (V × ℕ)) : List ℕ :=
  steps.map Prod.snd

/-- Timestamp sequence of an empty step list is empty. -/
@[simp] lemma walkTimes_nil : walkTimes ([] : List (V × ℕ)) = [] := rfl

/-- Timestamp sequence of a cons step list starts with `t` followed by `walkTimes rest`. -/
@[simp] lemma walkTimes_cons (w : V) (t : ℕ) (rest : List (V × ℕ)) :
    walkTimes ((w, t) :: rest) = t :: walkTimes rest := rfl

/-- Explicit map characterization of `walkTimes`. -/
lemma walkTimes_eq_map (steps : List (V × ℕ)) :
    walkTimes steps = steps.map Prod.snd := rfl

/-- A strictly increasing *temporal walk* from `u` to `v` in `G` (possibly repeating vertices). -/
@[ext]
structure TemporalWalk (G : TemporalGraph V) (u v : V) where
  /-- Sequence of `(nextVertex, timeLabel)` steps. -/
  steps : List (V × ℕ)
  /-- The walk terminates at `v`. -/
  end_eq : endVertex u steps = v
  /-- Each step uses a valid edge-time label of `G`. -/
  valid : ValidSteps G u steps
  /-- Timestamps along the walk are strictly increasing. -/
  strict_times : (walkTimes steps).Pairwise (· < ·)

/-- A strictly increasing *temporal path* from `u` to `v` in `G`: a temporal walk with no repeated
vertices (`main.tex:96, 259`). -/
@[ext]
structure TemporalPath (G : TemporalGraph V) (u v : V) extends TemporalWalk G u v where
  /-- No vertex is visited more than once. -/
  nodup_verts : (walkVertices u steps).Nodup

/-- Number of edges in a temporal walk. -/
@[expose] def TemporalWalk.length {G : TemporalGraph V} {u v : V}
    (w : TemporalWalk G u v) : ℕ := w.steps.length

/-- Number of edges in a temporal path. -/
@[expose] def TemporalPath.length {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : ℕ := p.steps.length

/-- Length of a temporal path equals the length of its step list. -/
lemma TemporalPath.length_eq_steps_length {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : p.length = p.steps.length := rfl

/-- The empty temporal path from `u` to `u` of length `0`. -/
def TemporalPath.nil (G : TemporalGraph V) (u : V) : TemporalPath G u u where
  steps := []
  end_eq := rfl
  valid := trivial
  strict_times := List.Pairwise.nil
  nodup_verts := List.nodup_singleton u

/-- A single-edge temporal path from `u` to `v` using time label `t ∈ G.labels s(u, v)`. -/
def TemporalPath.single {G : TemporalGraph V} {u v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, v)) : TemporalPath G u v where
  steps := [(v, t)]
  end_eq := rfl
  valid := ⟨ht, trivial⟩
  strict_times := List.pairwise_singleton _ _
  nodup_verts := by
    simp [walkVertices, G.ne_of_mem_labels ht]

/-- Prepend a single step `(w, t)` to a temporal walk from `w` to `v` when `t` is strictly smaller
than all timestamps in the suffix. -/
def TemporalWalk.cons {G : TemporalGraph V} {u w v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, w)) (p : TemporalWalk G w v)
    (hlt : ∀ t' ∈ walkTimes p.steps, t < t') : TemporalWalk G u v where
  steps := (w, t) :: p.steps
  end_eq := p.end_eq
  valid := ⟨ht, p.valid⟩
  strict_times := List.pairwise_cons.mpr ⟨hlt, p.strict_times⟩

/-- Prepend a single step `(w, t)` to a temporal path from `w` to `v` when `u` does not appear
in the suffix and `t` precedes all suffix timestamps. -/
def TemporalPath.cons {G : TemporalGraph V} {u w v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, w)) (p : TemporalPath G w v)
    (hlt : ∀ t' ∈ walkTimes p.steps, t < t')
    (hmem : u ∉ walkVertices w p.steps) : TemporalPath G u v where
  toTemporalWalk := p.toTemporalWalk.cons ht hlt
  nodup_verts := List.nodup_cons.mpr ⟨hmem, p.nodup_verts⟩

/-- Helper lemma: appending a single step `(v', t')` to `endVertex`. -/
lemma endVertex_append_singleton (u : V) (steps : List (V × ℕ)) (v' : V) (t' : ℕ) :
    endVertex u (steps ++ [(v', t')]) = v' := by
  induction steps generalizing u with
  | nil => rfl
  | cons hd tl ih => exact ih hd.1

/-- Helper lemma: appending a single step preserves `ValidSteps`. -/
lemma validSteps_append_singleton {G : TemporalGraph V} {u : V} {steps : List (V × ℕ)}
    {v' : V} {t' : ℕ} (hv : ValidSteps G u steps)
    (ht' : t' ∈ G.labels s(endVertex u steps, v')) :
    ValidSteps G u (steps ++ [(v', t')]) := by
  induction steps generalizing u with
  | nil => exact ⟨ht', trivial⟩
  | cons hd tl ih => exact ⟨hv.1, ih hv.2 ht'⟩

/-- Append a single step `(v', t')` to a temporal walk from `u` to `v` when `t'` is strictly
larger than all timestamps in the prefix. -/
def TemporalWalk.concat {G : TemporalGraph V} {u v v' : V} {t' : ℕ}
    (p : TemporalWalk G u v) (ht' : t' ∈ G.labels s(v, v'))
    (hgt : ∀ t ∈ walkTimes p.steps, t < t') : TemporalWalk G u v' where
  steps := p.steps ++ [(v', t')]
  end_eq := endVertex_append_singleton u p.steps v' t'
  valid := validSteps_append_singleton p.valid (p.end_eq.symm ▸ ht')
  strict_times := by
    simp only [walkTimes, List.map_append, List.map_singleton, List.pairwise_append,
      List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
    exact ⟨p.strict_times, hgt⟩

/-- Shortcutting lemma: every strictly increasing temporal walk from `u` to `v` contains a simple
temporal path from `u` to `v` of length at most `w.length` whose timestamps form a sublist of
`walkTimes w.steps`. -/
private theorem shortcut_steps {G : TemporalGraph V} :
    ∀ (n : ℕ) (u v : V) (steps : List (V × ℕ)),
      steps.length ≤ n →
      endVertex u steps = v →
      ValidSteps G u steps →
      (walkTimes steps).Pairwise (· < ·) →
      ∃ p : TemporalPath G u v,
        p.length ≤ steps.length ∧ (walkTimes p.steps).Sublist (walkTimes steps) := by
  intro n
  induction n with
  | zero =>
    intro u v steps hlen hend _ _
    cases steps with
    | nil =>
      cases hend
      exact ⟨TemporalPath.nil G u, le_rfl, List.Sublist.slnil⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v steps hlen hend hval hstrict
    cases steps with
    | nil =>
      cases hend
      exact ⟨TemporalPath.nil G u, le_rfl, List.Sublist.slnil⟩
    | cons hd tl =>
      rcases hd with ⟨w, t⟩
      simp only [walkTimes, List.map_cons, List.pairwise_cons] at hstrict
      rcases hstrict with ⟨hlt_tl, hstrict_tl⟩
      obtain ⟨p_tl, hlen_tl, hsub_tl⟩ :=
        ih w v tl (by simpa using hlen) hend hval.2 hstrict_tl
      by_cases hu : u ∈ walkVertices w p_tl.steps
      · have hdrop : ∀ (a : V) (ls : List (V × ℕ)),
            endVertex a ls = v →
            ValidSteps G a ls →
            (walkTimes ls).Pairwise (· < ·) →
            (walkVertices a ls).Nodup →
            u ∈ walkVertices a ls →
            ∃ q : TemporalPath G u v,
              q.length ≤ ls.length ∧ (walkTimes q.steps).Sublist (walkTimes ls) := by
          intro a ls
          induction ls generalizing a with
          | nil =>
            intro he _ _ _ hmem
            simp only [walkVertices, List.map_nil, List.mem_singleton] at hmem
            subst hmem
            cases he
            exact ⟨TemporalPath.nil G u, le_rfl, List.Sublist.slnil⟩
          | cons hd' tl' ih2 =>
            intro he hv hs hnd hmem
            rw [walkVertices, List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact ⟨⟨⟨hd' :: tl', he, hv, hs⟩, hnd⟩, le_rfl, List.Sublist.refl _⟩
            · simp only [walkTimes, List.map_cons, List.pairwise_cons] at hs
              rw [walkVertices, List.map_cons, List.nodup_cons] at hnd
              obtain ⟨q, hqlen, hqsub⟩ := ih2 hd'.1 he hv.2 hs.2 hnd.2 hmem'
              exact ⟨q, Nat.le_succ_of_le hqlen, hqsub.trans (List.sublist_cons_self _ _)⟩
        obtain ⟨q, hqlen, hqsub⟩ :=
          hdrop w p_tl.steps p_tl.end_eq p_tl.valid p_tl.strict_times p_tl.nodup_verts hu
        refine ⟨q, ?_, ?_⟩
        · exact (hqlen.trans hlen_tl).trans (Nat.le_succ _)
        · exact (hqsub.trans hsub_tl).trans (List.sublist_cons_self _ _)
      · refine ⟨p_tl.cons hval.1 (fun t' ht' ↦ hlt_tl t' (hsub_tl.subset ht')) hu, ?_, ?_⟩
        · exact Nat.succ_le_succ hlen_tl
        · exact List.Sublist.cons_cons t hsub_tl

/-- Convert any strictly increasing temporal walk to a simple temporal path of at most the same
length. -/
theorem TemporalWalk.exists_temporalPath {G : TemporalGraph V} {u v : V}
    (w : TemporalWalk G u v) :
    ∃ p : TemporalPath G u v,
      p.length ≤ w.length ∧ (walkTimes p.steps).Sublist (walkTimes w.steps) :=
  shortcut_steps w.steps.length u v w.steps le_rfl w.end_eq w.valid w.strict_times

private def stepsToGraphWalk {G : TemporalGraph V} {v : V} :
    ∀ (a : V) (steps : List (V × ℕ)),
      endVertex a steps = v → ValidSteps G a steps → G.graph.Walk a v
  | _, [], hend, _ => hend ▸ SimpleGraph.Walk.nil
  | _, (b, _) :: rest, hend, hval =>
      SimpleGraph.Walk.cons (G.adj_of_mem_labels hval.1) (stepsToGraphWalk b rest hend hval.2)

private lemma stepsToGraphWalk_length {G : TemporalGraph V} {v : V} :
    ∀ (a : V) (steps : List (V × ℕ)) (hend : endVertex a steps = v)
      (hval : ValidSteps G a steps),
      (stepsToGraphWalk a steps hend hval).length = steps.length
  | _, [], hend, _ => by cases hend; rfl
  | _, (b, _) :: rest, hend, hval => by
      simp [stepsToGraphWalk, stepsToGraphWalk_length b rest hend hval.2]

/-- Underlying `SimpleGraph.Walk` of a `TemporalWalk`. -/
def TemporalWalk.toGraphWalk {G : TemporalGraph V} {u v : V}
    (w : TemporalWalk G u v) : G.graph.Walk u v :=
  stepsToGraphWalk u w.steps w.end_eq w.valid

/-- The underlying graph walk has the same length as the temporal walk. -/
lemma TemporalWalk.toGraphWalk_length {G : TemporalGraph V} {u v : V}
    (w : TemporalWalk G u v) : w.toGraphWalk.length = w.length :=
  stepsToGraphWalk_length u w.steps w.end_eq w.valid

/-- Every simple temporal path on a finite vertex set has length at most `|V| - 1`. -/
lemma TemporalPath.length_lt_card [Fintype V] {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : p.length < Fintype.card V := by
  have hle : (walkVertices u p.steps).length ≤ Fintype.card V := p.nodup_verts.length_le_card
  simp only [walkVertices, List.length_cons, List.length_map] at hle
  exact Nat.lt_of_succ_le hle

/-- Shortest temporal distance `d_𝒢(u, v) ∈ ℕ∞` from `u` to `v` in `G`: the minimum number of
edges in a temporal path from `u` to `v`, or `⊤` if none exists (`main.tex:263-265`). -/
noncomputable def temporalEDist (G : TemporalGraph V) (u v : V) : ℕ∞ :=
  ⨅ (p : TemporalPath G u v), (p.length : ℕ∞)

/-- Natural-number shortest temporal distance (defined via `ENat.toNat`; always pair with
reachability / `TemporallyConnected` guards). -/
noncomputable def temporalDist (G : TemporalGraph V) (u v : V) : ℕ :=
  (temporalEDist G u v).toNat

/-- Arrival time `t_k` of a temporal path (`0` for the empty path). -/
@[expose] def TemporalPath.arrivalTime {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : ℕ :=
  (p.steps.getLast?).elim 0 Prod.snd

/-- Duration `t_k - t_1` of a temporal path (`0` for the empty path). -/
@[expose] def TemporalPath.duration {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : ℕ :=
  match p.steps.head?, p.steps.getLast? with
  | some first, some last => last.2 - first.2
  | _, _ => 0

/-- Foremost temporal distance from `u` to `v` in `G`: smallest arrival time `t_k` over all
temporal paths from `u` to `v`, or `⊤` when unreachable (`main.tex:266`). -/
noncomputable def foremostEDist (G : TemporalGraph V) (u v : V) : ℕ∞ :=
  ⨅ (p : TemporalPath G u v), (p.arrivalTime : ℕ∞)

/-- Fastest temporal distance from `u` to `v` in `G`: smallest duration `t_k - t_1` over all
temporal paths from `u` to `v`, or `⊤` when unreachable (`main.tex:267`). -/
noncomputable def fastestEDist (G : TemporalGraph V) (u v : V) : ℕ∞ :=
  ⨅ (p : TemporalPath G u v), (p.duration : ℕ∞)

/-- A temporal graph `G` is *temporally connected* if every ordered pair `(u, v)` has finite
temporal distance (`main.tex:343-344`). -/
@[expose] def TemporalGraph.TemporallyConnected (G : TemporalGraph V) : Prop :=
  ∀ u v : V, Nonempty (TemporalPath G u v)

/-- `temporalEDist G u v ≤ p.length` for any temporal path `p`. -/
lemma temporalEDist_le_length {G : TemporalGraph V} {u v : V} (p : TemporalPath G u v) :
    temporalEDist G u v ≤ p.length :=
  iInf_le (fun q : TemporalPath G u v ↦ (q.length : ℕ∞)) p

/-- Lower bound on `temporalEDist` from a uniform lower bound on all temporal paths. -/
lemma le_temporalEDist {G : TemporalGraph V} {u v : V} {c : ℕ∞}
    (h : ∀ p : TemporalPath G u v, c ≤ p.length) : c ≤ temporalEDist G u v :=
  le_iInf h

/-- `temporalEDist G u v ≤ w.length` for any temporal walk `w`. -/
lemma temporalEDist_le_walk_length {G : TemporalGraph V} {u v : V} (w : TemporalWalk G u v) :
    temporalEDist G u v ≤ w.length := by
  obtain ⟨p, hlen, _⟩ := w.exists_temporalPath
  exact (temporalEDist_le_length p).trans (Nat.cast_le.mpr hlen)

/-- `temporalEDist G u u = 0`. -/
@[simp]
lemma temporalEDist_self (G : TemporalGraph V) (u : V) : temporalEDist G u u = 0 := by
  have h := temporalEDist_le_length (TemporalPath.nil G u)
  change temporalEDist G u u ≤ (0 : ℕ∞) at h
  exact le_antisymm h zero_le

/-- `temporalDist G u u = 0`. -/
@[simp]
lemma temporalDist_self (G : TemporalGraph V) (u : V) : temporalDist G u u = 0 := by
  simp [temporalDist]

/-- `temporalEDist G u v ≠ ⊤` iff there exists a temporal path from `u` to `v`. -/
lemma temporalEDist_ne_top_iff {G : TemporalGraph V} {u v : V} :
    temporalEDist G u v ≠ ⊤ ↔ Nonempty (TemporalPath G u v) := by
  constructor
  · intro h
    by_contra hne
    have : IsEmpty (TemporalPath G u v) := not_nonempty_iff.mp hne
    exact h (by simp [temporalEDist])
  · rintro ⟨p⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (temporalEDist_le_length p)

/-- If a temporal path exists from `u` to `v`, there is one achieving `temporalEDist G u v`. -/
lemma exists_temporalPath_length_eq {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) :
    ∃ p : TemporalPath G u v, (p.length : ℕ∞) = temporalEDist G u v := by
  classical
  let S : Set ℕ := {k | ∃ p : TemporalPath G u v, p.length = k}
  have hS : S.Nonempty := by
    rcases h with ⟨p⟩
    exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.sInf_mem hS
  refine ⟨p, le_antisymm ?_ (temporalEDist_le_length p)⟩
  refine le_iInf fun q ↦ ?_
  rw [hp]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨q, rfl⟩)

/-- For reachable `(u, v)`, `temporalEDist G u v = (temporalDist G u v : ℕ∞)`. -/
lemma coe_temporalDist_of_nonempty {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) :
    (temporalDist G u v : ℕ∞) = temporalEDist G u v :=
  ENat.natCast_toNat (temporalEDist_ne_top_iff.mpr h)

/-- Lower bound: temporal shortest distance is at least static graph distance `G.graph.edist`. -/
lemma graph_edist_le_temporalEDist (G : TemporalGraph V) (u v : V) :
    G.graph.edist u v ≤ temporalEDist G u v := by
  refine le_iInf fun p ↦ ?_
  have hlen : p.toTemporalWalk.toGraphWalk.length = p.length := p.toTemporalWalk.toGraphWalk_length
  rw [← hlen]
  exact SimpleGraph.edist_le p.toTemporalWalk.toGraphWalk

/-- For adjacent vertices, `temporalEDist G u v = 1`. -/
lemma temporalEDist_eq_one_of_adj {G : TemporalGraph V} {u v : V} (hadj : G.graph.Adj u v) :
    temporalEDist G u v = 1 := by
  obtain ⟨hne, t, ht⟩ := G.adj_iff_labels_nonempty.mp hadj
  refine le_antisymm ?_ ?_
  · have h := temporalEDist_le_length (TemporalPath.single ht)
    simpa [TemporalPath.length, TemporalPath.single] using h
  · refine le_iInf fun p ↦ ?_
    cases hsteps : p.steps with
    | nil =>
      have heq := p.end_eq
      rw [hsteps] at heq
      exact absurd heq hne
    | cons hd tl =>
      simp [TemporalPath.length, hsteps]

/-- For distinct non-adjacent vertices, `2 ≤ temporalEDist G u v`. -/
lemma two_le_temporalEDist_of_not_adj {G : TemporalGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.graph.Adj u v) : 2 ≤ temporalEDist G u v := by
  refine le_iInf fun p ↦ ?_
  cases hsteps : p.steps with
  | nil =>
    have heq := p.end_eq
    rw [hsteps] at heq
    exact absurd heq hne
  | cons hd tl =>
    cases tl with
    | nil =>
      have heq := p.end_eq
      rw [hsteps] at heq
      have hval := p.valid
      rw [hsteps] at hval
      change hd.1 = v at heq
      rw [← heq] at hnadj
      exact absurd (G.adj_of_mem_labels hval.1) hnadj
    | cons hd2 tl2 =>
      simp only [TemporalPath.length, hsteps, List.length_cons]
      exact_mod_cast (by omega : 2 ≤ tl2.length + 1 + 1)

/-- Characterization of temporal distance `1`: `temporalEDist G u v = 1 ↔ G.graph.Adj u v`. -/
lemma temporalEDist_eq_one_iff {G : TemporalGraph V} {u v : V} :
    temporalEDist G u v = 1 ↔ G.graph.Adj u v := by
  constructor
  · intro h
    by_cases heq : u = v
    · subst heq; simp at h
    · by_contra hnadj
      have h2 := two_le_temporalEDist_of_not_adj heq hnadj
      rw [h] at h2
      exact absurd h2 (by decide)
  · exact temporalEDist_eq_one_of_adj

/-- For a reachable pair in a finite temporal graph, `temporalDist G u v < Fintype.card V`. -/
lemma temporalDist_lt_card [Fintype V] {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) : temporalDist G u v < Fintype.card V := by
  obtain ⟨p, hp⟩ := exists_temporalPath_length_eq h
  have h1 : temporalDist G u v = p.length := by
    unfold temporalDist
    rw [← hp]
    simp
  rw [h1]
  exact p.length_lt_card

/-- Adding time labels to a temporal graph can only decrease or preserve temporal distances. -/
lemma temporalEDist_mono {G₁ G₂ : TemporalGraph V}
    (hsub : ∀ e : Sym2 V, G₁.labels e ⊆ G₂.labels e) (u v : V) :
    temporalEDist G₂ u v ≤ temporalEDist G₁ u v := by
  refine le_iInf fun p ↦ ?_
  have hval : ∀ (a : V) (ls : List (V × ℕ)), ValidSteps G₁ a ls → ValidSteps G₂ a ls := by
    intro a ls
    induction ls generalizing a with
    | nil => intro _; trivial
    | cons hd tl ih => intro hv; exact ⟨hsub s(a, hd.1) hv.1, ih hd.1 hv.2⟩
  exact temporalEDist_le_length
    ⟨⟨p.steps, p.end_eq, hval u p.steps p.valid, p.strict_times⟩, p.nodup_verts⟩

/-- Monotonicity of `temporalEDist` when player `v` expands their strategy (`s v ⊆ a`). -/
lemma temporalEDist_update_le_of_subset [DecidableEq V] (s : Profile V) (v : V) (a : Strategy V)
    (hsub : s v ⊆ a) (x y : V) :
    temporalEDist (commTemporalGraph (Function.update s v a)) x y ≤
      temporalEDist (commTemporalGraph s) x y := by
  refine temporalEDist_mono (fun e t ht ↦ ?_) x y
  induction e using Sym2.ind with
  | _ u w =>
    rw [mem_commTemporalGraph_labels] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rcases ht.2 with h1 | h2
    · left
      by_cases huv : u = v
      · subst huv; simp [Function.update_self, hsub h1]
      · simp [Function.update_of_ne huv, h1]
    · right
      by_cases hwv : w = v
      · subst hwv; simp [Function.update_self, hsub h2]
      · simp [Function.update_of_ne hwv, h2]

/-- Temporal-path length bound `1 ≤ temporalDist` for distinct vertices. -/
lemma one_le_temporalDist_of_ne {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) (hne : u ≠ v) : 1 ≤ temporalDist G u v := by
  obtain ⟨p, hp⟩ := exists_temporalPath_length_eq h
  have h1 : temporalDist G u v = p.length := by
    unfold temporalDist; rw [← hp]; simp
  rw [h1]
  cases hsteps : p.steps with
  | nil =>
    have heq := p.end_eq; rw [hsteps] at heq; exact absurd heq hne
  | cons _ _ => simp [TemporalPath.length, hsteps]

/-- For distinct non-adjacent reachable vertices, `2 ≤ temporalDist G u v`. -/
lemma two_le_temporalDist_of_not_adj {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) (hne : u ≠ v) (hnadj : ¬ G.graph.Adj u v) :
    2 ≤ temporalDist G u v := by
  have h2 := two_le_temporalEDist_of_not_adj hne hnadj
  rw [← coe_temporalDist_of_nonempty h] at h2
  exact_mod_cast h2

/-- For adjacent vertices, `temporalDist G u v = 1`. -/
lemma temporalDist_eq_one_of_adj {G : TemporalGraph V} {u v : V} (hadj : G.graph.Adj u v) :
    temporalDist G u v = 1 := by
  simp [temporalDist, temporalEDist_eq_one_of_adj hadj]

/-- Every non-empty temporal path starting at `u` never revisits `u` in its tail steps. -/
lemma not_mem_tail_of_temporalPath {G : TemporalGraph V} {u v w : V} {t : ℕ}
    {rest : List (V × ℕ)} (p : TemporalPath G u v) (hsteps : p.steps = (w, t) :: rest) :
    u ∉ walkVertices w rest := by
  have hnd := p.nodup_verts
  rw [walkVertices, hsteps, List.map_cons, List.nodup_cons] at hnd
  exact hnd.1

/-- Every non-empty temporal path ending at `v` never visits `v` before its final step. -/
lemma not_mem_init_of_temporalPath {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) {pre : List (V × ℕ)} {last : V × ℕ}
    (hsteps : p.steps = pre ++ [last]) :
    v ∉ walkVertices u pre := by
  have heq : last.1 = v := by
    have := p.end_eq
    rw [hsteps, endVertex_append_singleton] at this
    exact this
  have hnd := p.nodup_verts
  rw [walkVertices, hsteps, List.map_append, List.map_singleton, ← List.cons_append,
    List.nodup_append] at hnd
  intro hmem
  exact hnd.2.2 v hmem v (by simp [heq]) rfl

/-- Validity of `steps` starting at `w` is unchanged when edges not touching `u` agree and
`u ∉ walkVertices w steps`. -/
lemma validSteps_congr_of_not_mem {G₁ G₂ : TemporalGraph V} {u w : V} {steps : List (V × ℕ)}
    (hu : u ∉ walkVertices w steps)
    (hagree : ∀ x y : V, x ≠ u → y ≠ u → G₁.labels s(x, y) = G₂.labels s(x, y))
    (hv : ValidSteps G₁ w steps) : ValidSteps G₂ w steps := by
  induction steps generalizing w with
  | nil => trivial
  | cons hd tl ih =>
    rw [walkVertices, List.map_cons, List.mem_cons, not_or] at hu
    refine ⟨?_, ih hu.2 hv.2⟩
    have hneq1 : w ≠ u := Ne.symm hu.1
    have hneq2 : hd.1 ≠ u := by
      intro h; exact hu.2 (by simp [h])
    rw [← hagree w hd.1 hneq1 hneq2]
    exact hv.1

/-- Re-labelling the first step `(w, t)` of a simple temporal path starting at `u` to any earlier
or equal timestamp `t' ≤ t` preserves validity when edges not touching `u` agree. -/
lemma TemporalPath.replace_first_time {G₁ G₂ : TemporalGraph V} {u v w : V} {t t' : ℕ}
    {rest : List (V × ℕ)} (p : TemporalPath G₁ u v) (hsteps : p.steps = (w, t) :: rest)
    (hle : t' ≤ t) (ht' : t' ∈ G₂.labels s(u, w))
    (hagree : ∀ x y : V, x ≠ u → y ≠ u → G₁.labels s(x, y) = G₂.labels s(x, y)) :
    ∃ q : TemporalPath G₂ u v, q.length = p.length := by
  have hu : u ∉ walkVertices w rest := not_mem_tail_of_temporalPath p hsteps
  have hval := p.valid
  rw [hsteps] at hval
  have hval2 : ValidSteps G₂ w rest := validSteps_congr_of_not_mem hu hagree hval.2
  have hst := p.strict_times
  rw [hsteps, walkTimes, List.map_cons, List.pairwise_cons] at hst
  have hst2 : (walkTimes ((w, t') :: rest)).Pairwise (· < ·) := by
    rw [walkTimes, List.map_cons, List.pairwise_cons]
    exact ⟨fun x hx ↦ lt_of_le_of_lt hle (hst.1 x hx), hst.2⟩
  have hnd2 : (walkVertices u ((w, t') :: rest)).Nodup := by
    have hnd := p.nodup_verts
    simpa [walkVertices, hsteps] using hnd
  have hend2 : endVertex u ((w, t') :: rest) = v := by
    have he := p.end_eq
    simpa [endVertex, hsteps] using he
  exact ⟨⟨⟨(w, t') :: rest, hend2, ⟨ht', hval2⟩, hst2⟩, hnd2⟩,
    by simp [TemporalPath.length, hsteps]⟩

/-- Re-labelling the last step `(v, t)` of a simple temporal path ending at `v` to any later or
equal timestamp `t' ≥ t` preserves validity when edges not touching `v` agree. -/
lemma TemporalPath.replace_last_time {G₁ G₂ : TemporalGraph V} {u v : V} {pre : List (V × ℕ)}
    {t t' : ℕ} (p : TemporalPath G₁ u v) (hsteps : p.steps = pre ++ [(v, t)])
    (hle : t ≤ t') (ht' : t' ∈ G₂.labels s(endVertex u pre, v))
    (hagree : ∀ x y : V, x ≠ v → y ≠ v → G₁.labels s(x, y) = G₂.labels s(x, y)) :
    ∃ q : TemporalPath G₂ u v, q.length = p.length := by
  have hv : v ∉ walkVertices u pre := not_mem_init_of_temporalPath p hsteps
  have hval_pre : ValidSteps G₁ u pre := by
    have hv1 := p.valid
    rw [hsteps] at hv1
    clear * - hv1
    induction pre generalizing u with
    | nil => trivial
    | cons hd tl ih => exact ⟨hv1.1, ih hv1.2⟩
  have hval2 : ValidSteps G₂ u pre := validSteps_congr_of_not_mem hv hagree hval_pre
  have hst := p.strict_times
  rw [hsteps, walkTimes, List.map_append, List.map_singleton, List.pairwise_append] at hst
  have hst2 : (walkTimes (pre ++ [(v, t')])).Pairwise (· < ·) := by
    rw [walkTimes, List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hst.1, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact lt_of_lt_of_le (hst.2.2 a ha t (List.mem_singleton_self t)) hle
  have hnd2 : (walkVertices u (pre ++ [(v, t')])).Nodup := by
    have hnd := p.nodup_verts
    simpa [walkVertices, hsteps] using hnd
  refine ⟨⟨⟨pre ++ [(v, t')], endVertex_append_singleton u pre v t',
    validSteps_append_singleton hval2 ht', hst2⟩, hnd2⟩, ?_⟩
  simp [TemporalPath.length, hsteps]

end TemporalPaths

/-! ### Costs, Nash Equilibria, Social Optima, Price of Anarchy, and Price of Stability -/

section CostsAndEquilibria

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extended individual out-reachability cost `c⁺[s](v) ∈ ℝ≥0∞` (`main.tex:239`). -/
noncomputable def outPlayerECost (α : ℝ) (s : Profile V) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * ((s v).card : ℝ≥0∞) +
    ∑ w : V, (temporalEDist (commTemporalGraph s) v w : ℝ≥0∞)

/-- Extended individual in-reachability cost `c⁻[s](v) ∈ ℝ≥0∞` (`main.tex:241`). -/
noncomputable def inPlayerECost (α : ℝ) (s : Profile V) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * ((s v).card : ℝ≥0∞) +
    ∑ u : V, (temporalEDist (commTemporalGraph s) u v : ℝ≥0∞)

/-- Extended social cost `c[s] = ∑_{v ∈ V} c⁺[s](v) ∈ ℝ≥0∞` (`main.tex:233`). -/
noncomputable def socialECost (α : ℝ) (s : Profile V) : ℝ≥0∞ :=
  ∑ v : V, outPlayerECost α s v

omit [DecidableEq V] in
/-- Extended social cost `c(𝒢) ∈ ℝ≥0∞` of a temporal graph (`main.tex:341`). -/
noncomputable def graphECost (α : ℝ) (G : TemporalGraph V) : ℝ≥0∞ :=
  ENNReal.ofReal α * (G.totalLabels : ℝ≥0∞) +
    ∑ u : V, ∑ v : V, (temporalEDist G u v : ℝ≥0∞)

/-- Real-valued individual out-reachability cost (agrees with `outPlayerECost` when reachable and
`0 ≤ α`). -/
noncomputable def outPlayerCost (α : ℝ) (s : Profile V) (v : V) : ℝ :=
  α * ((s v).card : ℝ) + ∑ w : V, (temporalDist (commTemporalGraph s) v w : ℝ)

/-- Real-valued individual in-reachability cost (agrees with `inPlayerECost` when reachable and
`0 ≤ α`). -/
noncomputable def inPlayerCost (α : ℝ) (s : Profile V) (v : V) : ℝ :=
  α * ((s v).card : ℝ) + ∑ u : V, (temporalDist (commTemporalGraph s) u v : ℝ)

/-- Real-valued social cost of a strategy profile. -/
noncomputable def socialCost (α : ℝ) (s : Profile V) : ℝ :=
  ∑ v : V, outPlayerCost α s v

omit [DecidableEq V] in
/-- Real-valued social cost `c(𝒢) = α · ∑_{e ∈ E} |λ(e)| + ∑_{u, v ∈ V} d_𝒢(u, v)` of a
temporal graph (`main.tex:341`). -/
noncomputable def graphCost (α : ℝ) (G : TemporalGraph V) : ℝ :=
  α * (G.totalLabels : ℝ) + ∑ u : V, ∑ v : V, (temporalDist G u v : ℝ)

/-- Social cost is identical whether individual costs use out-reachability `c⁺` or
in-reachability `c⁻` (`main.tex:235, 341`). -/
theorem socialECost_eq_sum_inPlayerECost (α : ℝ) (s : Profile V) :
    socialECost α s = ∑ v : V, inPlayerECost α s v := by
  unfold socialECost outPlayerECost inPlayerECost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]

/-- Real-valued social cost is identical under `outPlayerCost` and `inPlayerCost`. -/
theorem socialCost_eq_sum_inPlayerCost (α : ℝ) (s : Profile V) :
    socialCost α s = ∑ v : V, inPlayerCost α s v := by
  unfold socialCost outPlayerCost inPlayerCost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]

/-- Pure Nash equilibrium under out-reachability individual costs `c⁺` (`main.tex:271`). -/
@[expose] def IsOutNash (α : ℝ) (s : Profile V) : Prop :=
  ∀ v : V, ∀ a : Strategy V,
    outPlayerECost α s v ≤ outPlayerECost α (Function.update s v a) v

/-- Pure Nash equilibrium under in-reachability individual costs `c⁻` (`main.tex:271`). -/
@[expose] def IsInNash (α : ℝ) (s : Profile V) : Prop :=
  ∀ v : V, ∀ a : Strategy V,
    inPlayerECost α s v ≤ inPlayerECost α (Function.update s v a) v

/-- Social optimality of a strategy profile (`main.tex:270`). -/
@[expose] def IsSocialOptimum (α : ℝ) (s : Profile V) : Prop :=
  ∀ s' : Profile V, socialECost α s ≤ socialECost α s'

end CostsAndEquilibria

section GlobalCosts

/-- Optimal extended social cost `c* ∈ ℝ≥0∞` for atomic cost `α` and player set `V`. -/
noncomputable def optSocialECost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ≥0∞ :=
  ⨅ s : Profile V, socialECost α s

/-- Optimal real-valued social cost `c* ∈ ℝ` (`main.tex:327`). -/
noncomputable def optSocialCost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (optSocialECost α V).toReal

/-- Worst extended social cost among out-Nash equilibria. -/
noncomputable def worstOutNashECost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ≥0∞ :=
  ⨆ (s : Profile V) (_ : IsOutNash α s), socialECost α s

/-- Best extended social cost among out-Nash equilibria. -/
noncomputable def bestOutNashECost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ≥0∞ :=
  ⨅ (s : Profile V) (_ : IsOutNash α s), socialECost α s

/-- Worst extended social cost among in-Nash equilibria. -/
noncomputable def worstInNashECost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ≥0∞ :=
  ⨆ (s : Profile V) (_ : IsInNash α s), socialECost α s

/-- Best extended social cost among in-Nash equilibria. -/
noncomputable def bestInNashECost (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ≥0∞ :=
  ⨅ (s : Profile V) (_ : IsInNash α s), socialECost α s

/-- Price of Anarchy `PoA(α, n)` under out-reachability `c⁺` (`main.tex:322`). -/
noncomputable def priceOfAnarchyOut (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (worstOutNashECost α V).toReal / optSocialCost α V

/-- Price of Stability `PoS(α, n)` under out-reachability `c⁺` (`main.tex:323`). -/
noncomputable def priceOfStabilityOut (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (bestOutNashECost α V).toReal / optSocialCost α V

/-- Price of Anarchy `PoA(α, n)` under in-reachability `c⁻` (`main.tex:322`). -/
noncomputable def priceOfAnarchyIn (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (worstInNashECost α V).toReal / optSocialCost α V

/-- Price of Stability `PoS(α, n)` under in-reachability `c⁻` (`main.tex:323`). -/
noncomputable def priceOfStabilityIn (α : ℝ) (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (bestInNashECost α V).toReal / optSocialCost α V

end GlobalCosts

section CostLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bridge between `outPlayerECost` and `ENNReal.ofReal (outPlayerCost)`. -/
lemma outPlayerECost_eq_ofReal {α : ℝ} (hα : 0 ≤ α) {s : Profile V} {v : V}
    (hreach : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s) v w)) :
    outPlayerECost α s v = ENNReal.ofReal (outPlayerCost α s v) := by
  unfold outPlayerECost outPlayerCost
  have h1 : ENNReal.ofReal α * ((s v).card : ℝ≥0∞) =
      ENNReal.ofReal (α * ((s v).card : ℝ)) := by
    rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast]
  have h2 : ∑ w : V, (temporalEDist (commTemporalGraph s) v w : ℝ≥0∞) =
      ENNReal.ofReal (∑ w : V, (temporalDist (commTemporalGraph s) v w : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← coe_temporalDist_of_nonempty (hreach w), ENNReal.ofReal_natCast]
    simp
  rw [h1, h2, ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]

/-- Bridge between `inPlayerECost` and `ENNReal.ofReal (inPlayerCost)`. -/
lemma inPlayerECost_eq_ofReal {α : ℝ} (hα : 0 ≤ α) {s : Profile V} {v : V}
    (hreach : ∀ u : V, Nonempty (TemporalPath (commTemporalGraph s) u v)) :
    inPlayerECost α s v = ENNReal.ofReal (inPlayerCost α s v) := by
  unfold inPlayerECost inPlayerCost
  have h1 : ENNReal.ofReal α * ((s v).card : ℝ≥0∞) =
      ENNReal.ofReal (α * ((s v).card : ℝ)) := by
    rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast]
  have h2 : ∑ u : V, (temporalEDist (commTemporalGraph s) u v : ℝ≥0∞) =
      ENNReal.ofReal (∑ u : V, (temporalDist (commTemporalGraph s) u v : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← coe_temporalDist_of_nonempty (hreach u), ENNReal.ofReal_natCast]
    simp
  rw [h1, h2, ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]

/-- Real-valued `outPlayerCost` is nonnegative when `0 ≤ α`. -/
lemma outPlayerCost_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Profile V) (v : V) :
    0 ≤ outPlayerCost α s v :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Real-valued `inPlayerCost` is nonnegative when `0 ≤ α`. -/
lemma inPlayerCost_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Profile V) (v : V) :
    0 ≤ inPlayerCost α s v :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Real-valued `socialCost` is nonnegative when `0 ≤ α`. -/
lemma socialCost_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Profile V) : 0 ≤ socialCost α s :=
  Finset.sum_nonneg fun v _ ↦ outPlayerCost_nonneg hα s v

omit [DecidableEq V] in
/-- Real-valued `graphCost` is nonnegative when `0 ≤ α`. -/
lemma graphCost_nonneg {α : ℝ} (hα : 0 ≤ α) (G : TemporalGraph V) : 0 ≤ graphCost α G :=
  add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Bridge between `socialECost` and `ENNReal.ofReal (socialCost)` on temporally connected
profiles. -/
lemma socialECost_eq_ofReal {α : ℝ} (hα : 0 ≤ α) {s : Profile V}
    (hconn : (commTemporalGraph s).TemporallyConnected) :
    socialECost α s = ENNReal.ofReal (socialCost α s) := by
  unfold socialECost socialCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ outPlayerCost_nonneg hα s v)]
  exact Finset.sum_congr rfl fun v _ ↦ outPlayerECost_eq_ofReal hα (hconn v)

/-- If a profile is not temporally connected, its `socialECost` is `⊤`. -/
lemma socialECost_eq_top_of_not_temporallyConnected (α : ℝ) {s : Profile V}
    (hnc : ¬ (commTemporalGraph s).TemporallyConnected) :
    socialECost α s = ⊤ := by
  unfold TemporalGraph.TemporallyConnected at hnc
  push Not at hnc
  rcases hnc with ⟨u, v, hne⟩
  have hed : temporalEDist (commTemporalGraph s) u v = ⊤ :=
    not_ne_iff.mp (mt temporalEDist_ne_top_iff.mp (not_nonempty_iff.mpr hne))
  have hsum : ∑ w : V, (temporalEDist (commTemporalGraph s) u w : ℝ≥0∞) = ⊤ := by
    rw [ENNReal.sum_eq_top]
    exact ⟨v, Finset.mem_univ v, by simp [hed]⟩
  have hu : outPlayerECost α s u = ⊤ := by
    unfold outPlayerECost; rw [hsum, add_top]
  unfold socialECost
  rw [ENNReal.sum_eq_top]
  exact ⟨u, Finset.mem_univ u, hu⟩

/-- Profile social cost agrees with `graphCost` when there are no self-loops and no double-bought
edge-time labels (`main.tex:341`). -/
lemma socialCost_eq_graphCost {α : ℝ} {s : Profile V}
    (hloop : s.NoSelfLoops) (hdbl : s.NoDoubleBought) :
    socialCost α s = graphCost α (commTemporalGraph s) := by
  unfold socialCost outPlayerCost graphCost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : (∑ v : V, ((s v).card : ℝ)) = ((commTemporalGraph s).totalLabels : ℝ) := by
    exact_mod_cast sum_card_eq_totalLabels_commTemporalGraph hloop hdbl
  rw [hsum]

/-- Profile social cost is always at least `graphCost` when `0 ≤ α`. -/
lemma graphCost_le_socialCost {α : ℝ} (hα : 0 ≤ α) (s : Profile V) :
    graphCost α (commTemporalGraph s) ≤ socialCost α s := by
  unfold socialCost outPlayerCost graphCost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : ((commTemporalGraph s).totalLabels : ℝ) ≤ ∑ v : V, ((s v).card : ℝ) := by
    exact_mod_cast totalLabels_commTemporalGraph_le s
  gcongr

/-- Extended `outPlayerECost` is finite iff `v` can reach every vertex. -/
lemma outPlayerECost_ne_top_iff {α : ℝ} {s : Profile V} {v : V} :
    outPlayerECost α s v ≠ ⊤ ↔ ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s) v w) := by
  constructor
  · intro hne w
    unfold outPlayerECost at hne
    rw [ENNReal.add_ne_top] at hne
    have hsum := hne.2
    rw [ENNReal.sum_ne_top] at hsum
    have hw := hsum w (Finset.mem_univ w)
    exact temporalEDist_ne_top_iff.mp (by simpa using hw)
  · intro hreach
    unfold outPlayerECost
    rw [ENNReal.add_ne_top]
    refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _), ?_⟩
    rw [ENNReal.sum_ne_top]
    intro w _
    have := temporalEDist_ne_top_iff.mpr (hreach w)
    simpa using this

/-- Extended `inPlayerECost` is finite iff every vertex can reach `v`. -/
lemma inPlayerECost_ne_top_iff {α : ℝ} {s : Profile V} {v : V} :
    inPlayerECost α s v ≠ ⊤ ↔ ∀ u : V, Nonempty (TemporalPath (commTemporalGraph s) u v) := by
  constructor
  · intro hne u
    unfold inPlayerECost at hne
    rw [ENNReal.add_ne_top] at hne
    have hsum := hne.2
    rw [ENNReal.sum_ne_top] at hsum
    have hu := hsum u (Finset.mem_univ u)
    exact temporalEDist_ne_top_iff.mp (by simpa using hu)
  · intro hreach
    unfold inPlayerECost
    rw [ENNReal.add_ne_top]
    refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _), ?_⟩
    rw [ENNReal.sum_ne_top]
    intro u _
    have := temporalEDist_ne_top_iff.mpr (hreach u)
    simpa using this

/-- Formula for `outPlayerECost`. -/
lemma outPlayerECost_eq (α : ℝ) (s : Profile V) (v : V) :
    outPlayerECost α s v =
      ENNReal.ofReal α * ((s v).card : ℝ≥0∞) +
        ∑ w : V, (temporalEDist (commTemporalGraph s) v w : ℝ≥0∞) := by rfl

/-- Formula for `inPlayerECost`. -/
lemma inPlayerECost_eq (α : ℝ) (s : Profile V) (v : V) :
    inPlayerECost α s v =
      ENNReal.ofReal α * ((s v).card : ℝ≥0∞) +
        ∑ u : V, (temporalEDist (commTemporalGraph s) u v : ℝ≥0∞) := by rfl

/-- Formula for `socialECost`. -/
lemma socialECost_eq (α : ℝ) (s : Profile V) :
    socialECost α s = ∑ v : V, outPlayerECost α s v := by rfl

/-- Formula for `outPlayerCost`. -/
lemma outPlayerCost_eq (α : ℝ) (s : Profile V) (v : V) :
    outPlayerCost α s v =
      α * ((s v).card : ℝ) + ∑ w : V, (temporalDist (commTemporalGraph s) v w : ℝ) := by rfl

/-- Formula for `inPlayerCost`. -/
lemma inPlayerCost_eq (α : ℝ) (s : Profile V) (v : V) :
    inPlayerCost α s v =
      α * ((s v).card : ℝ) + ∑ u : V, (temporalDist (commTemporalGraph s) u v : ℝ) := by rfl

/-- Formula for `socialCost`. -/
lemma socialCost_eq (α : ℝ) (s : Profile V) :
    socialCost α s = ∑ v : V, outPlayerCost α s v := by rfl

omit [DecidableEq V] in
/-- Formula for `graphCost`. -/
lemma graphCost_eq (α : ℝ) (G : TemporalGraph V) :
    graphCost α G = α * (G.totalLabels : ℝ) + ∑ u : V, ∑ v : V, (temporalDist G u v : ℝ) := by rfl

/-- Upper bound on `optSocialECost` from any concrete profile `s`. -/
lemma optSocialECost_le (α : ℝ) (s : Profile V) :
    optSocialECost α V ≤ socialECost α s :=
  iInf_le (socialECost α) s

/-- Lower bound on `optSocialECost` from a uniform lower bound across all profiles. -/
lemma le_optSocialECost {α : ℝ} {c : ℝ≥0∞} (h : ∀ s : Profile V, c ≤ socialECost α s) :
    c ≤ optSocialECost α V :=
  le_iInf h

/-- Real-valued optimal social cost as `(optSocialECost α V).toReal`. -/
lemma optSocialCost_eq_toReal (α : ℝ) :
    optSocialCost α V = (optSocialECost α V).toReal := by rfl

/-- Upper bound on `bestOutNashECost` from any out-Nash equilibrium. -/
lemma bestOutNashECost_le {α : ℝ} {s : Profile V} (hs : IsOutNash α s) :
    bestOutNashECost α V ≤ socialECost α s :=
  iInf₂_le s hs

/-- Lower bound on `bestOutNashECost` from a uniform lower bound across out-Nash equilibria. -/
lemma le_bestOutNashECost {α : ℝ} {c : ℝ≥0∞}
    (h : ∀ s : Profile V, IsOutNash α s → c ≤ socialECost α s) :
    c ≤ bestOutNashECost α V :=
  le_iInf₂ h

/-- Lower bound on `worstOutNashECost` from any out-Nash equilibrium. -/
lemma le_worstOutNashECost {α : ℝ} {s : Profile V} (hs : IsOutNash α s) :
    socialECost α s ≤ worstOutNashECost α V :=
  le_iSup₂ (f := fun s _ ↦ socialECost α s) s hs

/-- Upper bound on `worstOutNashECost` from a uniform upper bound across out-Nash equilibria. -/
lemma worstOutNashECost_le {α : ℝ} {c : ℝ≥0∞}
    (h : ∀ s : Profile V, IsOutNash α s → socialECost α s ≤ c) :
    worstOutNashECost α V ≤ c :=
  iSup₂_le h

/-- Upper bound on `bestInNashECost` from any in-Nash equilibrium. -/
lemma bestInNashECost_le {α : ℝ} {s : Profile V} (hs : IsInNash α s) :
    bestInNashECost α V ≤ socialECost α s :=
  iInf₂_le s hs

/-- Lower bound on `bestInNashECost` from a uniform lower bound across in-Nash equilibria. -/
lemma le_bestInNashECost {α : ℝ} {c : ℝ≥0∞}
    (h : ∀ s : Profile V, IsInNash α s → c ≤ socialECost α s) :
    c ≤ bestInNashECost α V :=
  le_iInf₂ h

/-- Lower bound on `worstInNashECost` from any in-Nash equilibrium. -/
lemma le_worstInNashECost {α : ℝ} {s : Profile V} (hs : IsInNash α s) :
    socialECost α s ≤ worstInNashECost α V :=
  le_iSup₂ (f := fun s _ ↦ socialECost α s) s hs

/-- Upper bound on `worstInNashECost` from a uniform upper bound across in-Nash equilibria. -/
lemma worstInNashECost_le {α : ℝ} {c : ℝ≥0∞}
    (h : ∀ s : Profile V, IsInNash α s → socialECost α s ≤ c) :
    worstInNashECost α V ≤ c :=
  iSup₂_le h

/-- Formula for `priceOfAnarchyOut`. -/
lemma priceOfAnarchyOut_eq (α : ℝ) :
    priceOfAnarchyOut α V = (worstOutNashECost α V).toReal / optSocialCost α V := by rfl

/-- Formula for `priceOfStabilityOut`. -/
lemma priceOfStabilityOut_eq (α : ℝ) :
    priceOfStabilityOut α V = (bestOutNashECost α V).toReal / optSocialCost α V := by rfl

/-- Formula for `priceOfAnarchyIn`. -/
lemma priceOfAnarchyIn_eq (α : ℝ) :
    priceOfAnarchyIn α V = (worstInNashECost α V).toReal / optSocialCost α V := by rfl

/-- Formula for `priceOfStabilityIn`. -/
lemma priceOfStabilityIn_eq (α : ℝ) :
    priceOfStabilityIn α V = (bestInNashECost α V).toReal / optSocialCost α V := by rfl

end CostLemmas

end Papers.arxiv_2603_15176

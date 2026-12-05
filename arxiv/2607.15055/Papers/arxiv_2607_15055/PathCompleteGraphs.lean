module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léa Ninite, Adrien Banse, Guillaume O.
   Berger, Raphaël M. Jungers, "Robust Optimal Control of Arbitrarily Switched Systems: A
   Path-Complete Framework", arXiv:2607.15055, https://arxiv.org/abs/2607.15055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PathComplete
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod


/-!
# Path-Complete Digraphs, Reachability Graphs, Observer Graphs, and De Bruijn Graphs

Formalization of Section 3.2 (Definitions 3–5, Remarks 1–2, Figures 2–4) and Appendix C
(primal and dual De Bruijn graphs, Figure 8) of Ninite–Banse–Berger–Jungers (2026), built on
the canonical carriers in `PaperLib.Combinatorics.Digraph.PathComplete` under standard Lean
axioms:

1. **Edge-set bridge**: `digraphOfEdgeFinset` and `edgeFinsetOfDigraph` relating finite edge
   sets `E : Finset (S × S × Mode)` to `G : Mode → Digraph S`, with round-trip identities and
   completeness, cocompleteness, and reachability characterizations.
2. **Definitions 3–5 and Remarks 1–2**: `Fin M`-indexed path-completeness
   (`pathComplete_iff_fin`), completeness and cocompleteness characterizations and implications
   (`complete_iff`, `cocomplete_iff`, `isPathComplete_of_isComplete`,
   `isPathComplete_of_isCocomplete`), reachability-graph characterizations and sufficiency
   (`reachabilityGraph_iff`, `admitting_reachabilityGraph_isPathComplete`,
   `isPathComplete_iff_exists_reachabilityGraph`), and the observer graph and unique sink SCC
   $O^\star(\mathcal{G})$ (`observerGraph_isReachabilityGraph`,
   `observerSinkGraph_isReachabilityGraph`, `observerSinkGraph_properties`).
3. **Figures 2, 3, and 4**: exact 1-to-1 concrete digraphs `fig2aGraph`, `fig2bGraph`,
   `fig3Graph`, `fig4H1Graph`, and `fig4H2Graph`, verifying non-completeness of `fig2aGraph`,
   non-path-completeness of `fig2bGraph`, path-completeness without completeness or cocompleteness
   of `fig3Graph`, reachability of `fig4H1Graph` and `fig4H2Graph`, and exact identification of
   `observerGraph fig3Graph` with `fig4H2Graph` and `observerSinkGraph fig3Graph` with
   `fig4H1Graph`.
4. **Appendix C and Figure 8**: primal and dual De Bruijn graphs (`Fin.cons` / `Fin.snoc`
   characterizations `primalDeBruijnGraph_succ_adj_iff`, `dualDeBruijnGraph_succ_adj_iff`,
   `dualDeBruijnGraph_succ_adj_iff_snoc`, edge-reversal duality `dualDeBruijnGraph_eq_reverse`,
   completeness `primalDeBruijnGraph_isComplete`, cocompleteness `dualDeBruijnGraph_isCocomplete`,
   and path-completeness `primalDeBruijnGraph_isPathComplete`,
   `dualDeBruijnGraph_isPathComplete`), exact edge counts `M * M ^ ℓ`, and concrete verification
   of Figure 8 (`ℓ = 1, 2, 3`, `M = 2`).
-/

public section

namespace Papers.arxiv_2607_15055

section EdgeFinsetBridge

/-- Construct a `Mode`-labeled digraph on `S` from a finite set of edges `(α, β, i) ∈ E`. -/
def digraphOfEdgeFinset {S Mode : Type*} (E : Finset (S × S × Mode)) : Mode → Digraph S :=
  fun i ↦ ⟨fun α β ↦ (α, β, i) ∈ E⟩

lemma digraphOfEdgeFinset_def {S Mode : Type*} (E : Finset (S × S × Mode)) :
    digraphOfEdgeFinset E = fun i ↦ ⟨fun α β ↦ (α, β, i) ∈ E⟩ := by rfl

@[simp, grind =] theorem digraphOfEdgeFinset_adj {S Mode : Type*} (E : Finset (S × S × Mode))
    (i : Mode) (α β : S) : (digraphOfEdgeFinset E i).Adj α β ↔ (α, β, i) ∈ E := by rfl

/-- Decidable adjacency instance for `digraphOfEdgeFinset E i`. -/
instance instDecidableRelDigraphOfEdgeFinset {S Mode : Type*} [DecidableEq S] [DecidableEq Mode]
    (E : Finset (S × S × Mode)) (i : Mode) : DecidableRel (digraphOfEdgeFinset E i).Adj :=
  fun α β ↦ inferInstanceAs (Decidable ((α, β, i) ∈ E))

/-- Extract the finite set of labeled edges `(α, β, i)` of a labeled digraph `G` over finite
types `S` and `Mode`. -/
def edgeFinsetOfDigraph {S Mode : Type*} [Fintype S] [Fintype Mode] (G : Mode → Digraph S)
    [∀ i, DecidableRel (G i).Adj] : Finset (S × S × Mode) :=
  Finset.univ.filter fun e : S × S × Mode ↦ (G e.2.2).Adj e.1 e.2.1

lemma edgeFinsetOfDigraph_def {S Mode : Type*} [Fintype S] [Fintype Mode] (G : Mode → Digraph S)
    [∀ i, DecidableRel (G i).Adj] :
    edgeFinsetOfDigraph G =
      Finset.univ.filter fun e : S × S × Mode ↦ (G e.2.2).Adj e.1 e.2.1 := by rfl

@[simp, grind =] theorem mem_edgeFinsetOfDigraph {S Mode : Type*} [Fintype S] [Fintype Mode]
    (G : Mode → Digraph S) [∀ i, DecidableRel (G i).Adj] (α β : S) (i : Mode) :
    (α, β, i) ∈ edgeFinsetOfDigraph G ↔ (G i).Adj α β := by
  simp [edgeFinsetOfDigraph]

@[simp] theorem digraphOfEdgeFinset_edgeFinsetOfDigraph {S Mode : Type*} [Fintype S]
    [Fintype Mode] (G : Mode → Digraph S) [∀ i, DecidableRel (G i).Adj] :
    digraphOfEdgeFinset (edgeFinsetOfDigraph G) = G := by
  funext i; ext α β; simp

@[simp] theorem edgeFinsetOfDigraph_digraphOfEdgeFinset {S Mode : Type*} [Fintype S]
    [Fintype Mode] [DecidableEq S] [DecidableEq Mode] (E : Finset (S × S × Mode)) :
    edgeFinsetOfDigraph (digraphOfEdgeFinset E) = E := by
  ext ⟨α, β, i⟩; simp

theorem isComplete_digraphOfEdgeFinset_iff {S Mode : Type*} (E : Finset (S × S × Mode)) :
    Digraph.IsComplete (digraphOfEdgeFinset E) ↔
      ∀ α : S, ∀ i : Mode, ∃ β : S, (α, β, i) ∈ E := .rfl

theorem isCocomplete_digraphOfEdgeFinset_iff {S Mode : Type*} (E : Finset (S × S × Mode)) :
    Digraph.IsCocomplete (digraphOfEdgeFinset E) ↔
      ∀ β : S, ∀ i : Mode, ∃ α : S, (α, β, i) ∈ E := .rfl

theorem isReachabilityGraph_digraphOfEdgeFinset_iff {S Mode : Type*}
    (E : Finset (S × S × Mode)) (nodes : Finset (Finset S))
    (EH : Finset (↥nodes × ↥nodes × Mode)) :
    Digraph.IsReachabilityGraph (digraphOfEdgeFinset E) nodes (digraphOfEdgeFinset EH) ↔
      nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧
        Digraph.IsComplete (digraphOfEdgeFinset EH) ∧
        ∀ (A B : ↥nodes) (i : Mode), (A, B, i) ∈ EH → ∀ β ∈ B.1, ∃ α ∈ A.1, (α, β, i) ∈ E :=
  .rfl

end EdgeFinsetBridge

section DefinitionsAndRemarks

/-- Definition 3 (Path-complete graph): `Fin M`-indexed sequence characterization of
`Digraph.IsPathComplete G`. -/
theorem pathComplete_iff_fin {S : Type*} {M : ℕ} (G : Fin M → Digraph S) :
    Digraph.IsPathComplete G ↔ ∀ (ℓ : ℕ), 0 < ℓ → ∀ σ : Fin ℓ → Fin M,
      ∃ α : Fin (ℓ + 1) → S, ∀ k : Fin ℓ, (G (σ k)).Adj (α k.castSucc) (α k.succ) :=
  Digraph.isPathComplete_iff_fin G

/-- Definition 4 (Complete graph) for `G : Fin M → Digraph S`. -/
theorem complete_iff {S : Type*} {M : ℕ} (G : Fin M → Digraph S) :
    Digraph.IsComplete G ↔ ∀ α : S, ∀ i : Fin M, ∃ β : S, (G i).Adj α β :=
  Digraph.isComplete_iff G

/-- Definition 4 (Co-complete graph) for `G : Fin M → Digraph S`. -/
theorem cocomplete_iff {S : Type*} {M : ℕ} (G : Fin M → Digraph S) :
    Digraph.IsCocomplete G ↔ ∀ β : S, ∀ i : Fin M, ∃ α : S, (G i).Adj α β :=
  Digraph.isCocomplete_iff G

/-- Every complete labeled digraph on a nonempty state space is path-complete. -/
theorem isPathComplete_of_isComplete {S : Type*} [Nonempty S] {M : ℕ} {G : Fin M → Digraph S}
    (hG : Digraph.IsComplete G) : Digraph.IsPathComplete G :=
  hG.isPathComplete

/-- Every co-complete labeled digraph on a nonempty state space is path-complete. -/
theorem isPathComplete_of_isCocomplete {S : Type*} [Nonempty S] {M : ℕ} {G : Fin M → Digraph S}
    (hG : Digraph.IsCocomplete G) : Digraph.IsPathComplete G :=
  hG.isPathComplete

/-- Definition 5 (Reachability graph) for `G : Fin M → Digraph S`. -/
theorem reachabilityGraph_iff {S : Type*} {M : ℕ} (G : Fin M → Digraph S)
    (nodes : Finset (Finset S)) (H : Fin M → Digraph ↥nodes) :
    Digraph.IsReachabilityGraph G nodes H ↔
      nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧ Digraph.IsComplete H ∧
        ∀ (A B : ↥nodes) (i : Fin M), (H i).Adj A B → ∀ β ∈ B.1, ∃ α ∈ A.1, (G i).Adj α β :=
  Digraph.isReachabilityGraph_iff G nodes H

/-- Remark 1: any labeled digraph admitting a reachability graph `(nodes, H)` is path-complete. -/
theorem admitting_reachabilityGraph_isPathComplete {S : Type*} {M : ℕ} {G : Fin M → Digraph S}
    {nodes : Finset (Finset S)} {H : Fin M → Digraph ↥nodes}
    (hH : Digraph.IsReachabilityGraph G nodes H) : Digraph.IsPathComplete G :=
  hH.isPathComplete

/-- On a finite state space with nonempty mode set (`[NeZero M]`), `G` is path-complete if and
only if it admits a reachability graph. -/
theorem isPathComplete_iff_exists_reachabilityGraph {S : Type*} {M : ℕ} [NeZero M] [Finite S]
    (G : Fin M → Digraph S) :
    Digraph.IsPathComplete G ↔
      ∃ (nodes : Finset (Finset S)) (H : Fin M → Digraph ↥nodes),
        Digraph.IsReachabilityGraph G nodes H :=
  Digraph.isPathComplete_iff_exists_isReachabilityGraph G

/-- When `G` is path-complete on a finite state space with `0 < M`, the full observer graph
`(Digraph.observerNodes G, Digraph.observerGraph G)` is a reachability graph for `G`, and is
complete and deterministic. -/
theorem observerGraph_isReachabilityGraph {S : Type*} {M : ℕ} [NeZero M] [Fintype S]
    {G : Fin M → Digraph S} (hG : Digraph.IsPathComplete G) :
    Digraph.IsReachabilityGraph G (Digraph.observerNodes G) (Digraph.observerGraph G) ∧
      Digraph.IsComplete (Digraph.observerGraph G) ∧
      ∀ (A B₁ B₂ : ↥(Digraph.observerNodes G)) (i : Fin M),
        (Digraph.observerGraph G i).Adj A B₁ → (Digraph.observerGraph G i).Adj A B₂ → B₁ = B₂ :=
  ⟨hG.isReachabilityGraph_observer, Digraph.observerGraph_isComplete G,
    Digraph.observerGraph_deterministic G⟩

/-- Remark 2: when `0 < M` (`[NeZero M]`), `S` is finite, and `G` is path-complete, the unique
sink SCC `(Digraph.observerSinkNodes G, Digraph.observerSinkGraph G)` ($O^\star(\mathcal{G})$)
is a reachability graph for `G`. -/
theorem observerSinkGraph_isReachabilityGraph {S : Type*} {M : ℕ} [NeZero M] [Fintype S]
    {G : Fin M → Digraph S} (hG : Digraph.IsPathComplete G) :
    Digraph.IsReachabilityGraph G (Digraph.observerSinkNodes G) (Digraph.observerSinkGraph G) :=
  hG.isReachabilityGraph_observerSink

/-- Remark 2 (structural properties of $O^\star(\mathcal{G})$): `observerSinkGraph G` is
strongly connected, deterministic, complete, and uniquely determined as the unique nonempty
closed strongly connected subset of `observerNodes G`. -/
theorem observerSinkGraph_properties {S : Type*} [Fintype S] {M : ℕ} (G : Fin M → Digraph S) :
    (∀ A B : ↥(Digraph.observerSinkNodes G),
        Relation.ReflTransGen (Digraph.unlabeled (Digraph.observerSinkGraph G)).Adj A B) ∧
      (∀ (A B₁ B₂ : ↥(Digraph.observerSinkNodes G)) (i : Fin M),
        (Digraph.observerSinkGraph G i).Adj A B₁ →
          (Digraph.observerSinkGraph G i).Adj A B₂ → B₁ = B₂) ∧
      Digraph.IsComplete (Digraph.observerSinkGraph G) ∧
      (∀ K : Finset (Finset S), K.Nonempty → K ⊆ Digraph.observerNodes G →
        (∀ C ∈ K, ∀ i : Fin M, Digraph.stepReachable G C i ∈ K) →
        (∀ C₁ ∈ K, ∀ C₂ ∈ K, ∃ w : List (Fin M), Digraph.wordReachable G C₁ w = C₂) →
        K = Digraph.observerSinkNodes G) :=
  ⟨Digraph.observerSinkGraph_isStronglyConnected G, Digraph.observerSinkGraph_deterministic G,
    Digraph.observerSinkGraph_isComplete G, fun _ ↦ Digraph.eq_observerSinkNodes_of_isSinkSCC⟩

end DefinitionsAndRemarks

section ConcreteFigures

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, _⟩
  exacts [.inl rfl, .inr rfl, by omega]

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | _, _⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), by omega]

private lemma stepReachable_eq_of_iff {M S : Type*} [Fintype S] {G : M → Digraph S}
    {A B : Finset S} {i : M} (h : ∀ β, (∃ α ∈ A, (G i).Adj α β) ↔ β ∈ B) :
    Digraph.stepReachable G A i = B := by
  ext β; rw [Digraph.mem_stepReachable_iff]; exact h β

/-! ### Figure 2(a): Path-complete and co-complete, but not complete -/

/-- Edge set of Figure 2(a) (`\label{fig:pc-graph}`), identifying `α = 0`, `β = 1`, mode `1 = 0`,
mode `2 = 1`. -/
def fig2aEdgeFinset : Finset (Fin 2 × Fin 2 × Fin 2) :=
  {(0, 0, 0), (1, 1, 1), (0, 1, 0), (1, 0, 1)}

lemma fig2aEdgeFinset_def :
    fig2aEdgeFinset = ({(0, 0, 0), (1, 1, 1), (0, 1, 0), (1, 0, 1)} :
      Finset (Fin 2 × Fin 2 × Fin 2)) := by rfl

/-- Labeled digraph of Figure 2(a). -/
def fig2aGraph : Fin 2 → Digraph (Fin 2) := digraphOfEdgeFinset fig2aEdgeFinset

lemma fig2aGraph_def : fig2aGraph = digraphOfEdgeFinset fig2aEdgeFinset := by rfl

@[simp, grind =] theorem fig2aGraph_adj (i α β : Fin 2) :
    (fig2aGraph i).Adj α β ↔ (α, β, i) ∈ fig2aEdgeFinset := by rfl

/-- Decidable adjacency instance for `fig2aGraph`. -/
instance instDecidableRelFig2aGraph (i : Fin 2) : DecidableRel (fig2aGraph i).Adj :=
  fun α β ↦ inferInstanceAs (Decidable ((α, β, i) ∈ fig2aEdgeFinset))

/-- `fig2aGraph` coincides with `Digraph.witnessCocompleteGraph`. -/
theorem fig2aGraph_eq_witnessCocompleteGraph : fig2aGraph = Digraph.witnessCocompleteGraph := by
  funext i; ext α β
  rw [fig2aGraph_adj, Digraph.witnessCocompleteGraph_adj]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;>
    rcases fin2_cases β with rfl | rfl <;> decide

/-- Figure 2(a) is co-complete, not complete, and path-complete. -/
theorem fig2aGraph_properties :
    Digraph.IsCocomplete fig2aGraph ∧ ¬ Digraph.IsComplete fig2aGraph ∧
      Digraph.IsPathComplete fig2aGraph := by
  rw [fig2aGraph_eq_witnessCocompleteGraph]
  exact Digraph.witnessCocompleteGraph_properties

/-! ### Figure 2(b): Not path-complete (cannot generate `[1, 1]`, i.e. `22`) -/

/-- Edge set of Figure 2(b) (`\label{fig:nonpc-graph}`), removing `(1, 1, 1)` (`β →_2 β`). -/
def fig2bEdgeFinset : Finset (Fin 2 × Fin 2 × Fin 2) :=
  {(0, 0, 0), (0, 1, 0), (1, 0, 1)}

lemma fig2bEdgeFinset_def :
    fig2bEdgeFinset = ({(0, 0, 0), (0, 1, 0), (1, 0, 1)} :
      Finset (Fin 2 × Fin 2 × Fin 2)) := by rfl

/-- Labeled digraph of Figure 2(b). -/
def fig2bGraph : Fin 2 → Digraph (Fin 2) := digraphOfEdgeFinset fig2bEdgeFinset

lemma fig2bGraph_def : fig2bGraph = digraphOfEdgeFinset fig2bEdgeFinset := by rfl

@[simp, grind =] theorem fig2bGraph_adj (i α β : Fin 2) :
    (fig2bGraph i).Adj α β ↔ (α, β, i) ∈ fig2bEdgeFinset := by rfl

/-- Decidable adjacency instance for `fig2bGraph`. -/
instance instDecidableRelFig2bGraph (i : Fin 2) : DecidableRel (fig2bGraph i).Adj :=
  fun α β ↦ inferInstanceAs (Decidable ((α, β, i) ∈ fig2bEdgeFinset))

/-- `fig2bGraph` coincides with `Digraph.witnessMissingEdgeGraph`. -/
theorem fig2bGraph_eq_witnessMissingEdgeGraph : fig2bGraph = Digraph.witnessMissingEdgeGraph := by
  funext i; ext α β
  rw [fig2bGraph_adj, Digraph.witnessMissingEdgeGraph_adj]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;>
    rcases fin2_cases β with rfl | rfl <;> decide

/-- Figure 2(b) cannot generate the mode sequence `[1, 1]` (`22` in 1-based mode labels). -/
theorem fig2bGraph_no_walk_11 :
    ¬ ∃ v : List (Fin 2), Digraph.IsLabeledWalk fig2bGraph [1, 1] v := by
  rw [fig2bGraph_eq_witnessMissingEdgeGraph]
  exact Digraph.witnessMissingEdgeGraph_sharpness.1

/-- Figure 2(b) is not path-complete. -/
theorem fig2bGraph_not_isPathComplete : ¬ Digraph.IsPathComplete fig2bGraph := by
  rw [fig2bGraph_eq_witnessMissingEdgeGraph]
  exact Digraph.witnessMissingEdgeGraph_sharpness.2.1

/-! ### Figure 3: Path-complete, neither complete nor co-complete -/

/-- Edge set of Figure 3 (`\label{fig:pathcomplete_graph}`) on `{α=0, β=1, γ=2, δ=3}` and
modes `{1=0, 2=1}`. -/
def fig3EdgeFinset : Finset (Fin 4 × Fin 4 × Fin 2) :=
  {(3, 3, 1), (0, 1, 0), (1, 0, 0), (1, 2, 0), (2, 3, 0), (3, 2, 1), (3, 0, 1), (1, 3, 0)}

lemma fig3EdgeFinset_def :
    fig3EdgeFinset = ({(3, 3, 1), (0, 1, 0), (1, 0, 0), (1, 2, 0),
      (2, 3, 0), (3, 2, 1), (3, 0, 1), (1, 3, 0)} : Finset (Fin 4 × Fin 4 × Fin 2)) := by rfl

/-- Labeled digraph of Figure 3. -/
def fig3Graph : Fin 2 → Digraph (Fin 4) := digraphOfEdgeFinset fig3EdgeFinset

lemma fig3Graph_def : fig3Graph = digraphOfEdgeFinset fig3EdgeFinset := by rfl

@[simp, grind =] theorem fig3Graph_adj (i : Fin 2) (α β : Fin 4) :
    (fig3Graph i).Adj α β ↔ (α, β, i) ∈ fig3EdgeFinset := by rfl

/-- Decidable adjacency instance for `fig3Graph`. -/
instance instDecidableRelFig3Graph (i : Fin 2) : DecidableRel (fig3Graph i).Adj :=
  fun α β ↦ inferInstanceAs (Decidable ((α, β, i) ∈ fig3EdgeFinset))

/-- `fig3Graph` is not complete: node `δ = 3` has no outgoing arc labeled `0` (`1`). -/
theorem fig3Graph_not_isComplete : ¬ Digraph.IsComplete fig3Graph := by
  intro h; obtain ⟨β, hβ⟩ := h 3 0
  rcases fin4_cases β with rfl | rfl | rfl | rfl <;> revert hβ <;> decide

/-- `fig3Graph` is not co-complete: node `β = 1` has no incoming arc labeled `1` (`2`). -/
theorem fig3Graph_not_isCocomplete : ¬ Digraph.IsCocomplete fig3Graph := by
  intro h; obtain ⟨α, hα⟩ := h 1 1
  rcases fin4_cases α with rfl | rfl | rfl | rfl <;> revert hα <;> decide

private lemma fig3Graph_step_0123_0 :
    Digraph.stepReachable fig3Graph {0, 1, 2, 3} 0 = {0, 1, 2, 3} :=
  stepReachable_eq_of_iff (by decide)

private lemma fig3Graph_step_0123_1 :
    Digraph.stepReachable fig3Graph {0, 1, 2, 3} 1 = {0, 2, 3} :=
  stepReachable_eq_of_iff (by decide)

private lemma fig3Graph_step_023_0 :
    Digraph.stepReachable fig3Graph {0, 2, 3} 0 = {1, 3} :=
  stepReachable_eq_of_iff (by decide)

private lemma fig3Graph_step_023_1 :
    Digraph.stepReachable fig3Graph {0, 2, 3} 1 = {0, 2, 3} :=
  stepReachable_eq_of_iff (by decide)

private lemma fig3Graph_step_13_0 :
    Digraph.stepReachable fig3Graph {1, 3} 0 = {0, 2, 3} :=
  stepReachable_eq_of_iff (by decide)

private lemma fig3Graph_step_13_1 :
    Digraph.stepReachable fig3Graph {1, 3} 1 = {0, 2, 3} :=
  stepReachable_eq_of_iff (by decide)

/-! ### Figure 4: Two reachability graphs `H₁` and `H₂` for Figure 3, and Remark 2 -/

/-- Node set `{{α, γ, δ}, {β, δ}}` of the reachability graph $\mathcal{H}_1$ in Figure 4. -/
def fig4H1Nodes : Finset (Finset (Fin 4)) := {{0, 2, 3}, {1, 3}}

lemma fig4H1Nodes_def : fig4H1Nodes = ({{0, 2, 3}, {1, 3}} : Finset (Finset (Fin 4))) := by rfl

theorem mem_fig4H1Nodes_023 : ({0, 2, 3} : Finset (Fin 4)) ∈ fig4H1Nodes := by decide
theorem mem_fig4H1Nodes_13 : ({1, 3} : Finset (Fin 4)) ∈ fig4H1Nodes := by decide

/-- Edge set of $\mathcal{H}_1$ in Figure 4 (`\label{fig:reachability_graph_examples}`). -/
def fig4H1EdgeFinset : Finset (↥fig4H1Nodes × ↥fig4H1Nodes × Fin 2) :=
  let b : ↥fig4H1Nodes := ⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩
  let c : ↥fig4H1Nodes := ⟨{1, 3}, mem_fig4H1Nodes_13⟩
  {(b, b, 1), (b, c, 0), (c, b, 1), (c, b, 0)}

lemma fig4H1EdgeFinset_def :
    fig4H1EdgeFinset =
      ({(⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩, ⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩, 1),
        (⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩, ⟨{1, 3}, mem_fig4H1Nodes_13⟩, 0),
        (⟨{1, 3}, mem_fig4H1Nodes_13⟩, ⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩, 1),
        (⟨{1, 3}, mem_fig4H1Nodes_13⟩, ⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩, 0)} :
        Finset (↥fig4H1Nodes × ↥fig4H1Nodes × Fin 2)) := by rfl

/-- Labeled digraph $\mathcal{H}_1$ in Figure 4. -/
def fig4H1Graph : Fin 2 → Digraph ↥fig4H1Nodes := digraphOfEdgeFinset fig4H1EdgeFinset

lemma fig4H1Graph_def : fig4H1Graph = digraphOfEdgeFinset fig4H1EdgeFinset := by rfl

@[simp, grind =] theorem fig4H1Graph_adj (i : Fin 2) (A B : ↥fig4H1Nodes) :
    (fig4H1Graph i).Adj A B ↔ (A, B, i) ∈ fig4H1EdgeFinset := by rfl

/-- Decidable adjacency instance for `fig4H1Graph`. -/
instance instDecidableRelFig4H1Graph (i : Fin 2) : DecidableRel (fig4H1Graph i).Adj :=
  fun A B ↦ inferInstanceAs (Decidable ((A, B, i) ∈ fig4H1EdgeFinset))

private lemma fig4H1Graph_adj_iff_step (i : Fin 2) (A B : ↥fig4H1Nodes) :
    (fig4H1Graph i).Adj A B ↔ B.1 = Digraph.stepReachable fig3Graph A.1 i := by
  rcases A with ⟨A, hA⟩; rcases B with ⟨B, hB⟩
  have hA' : A = {0, 2, 3} ∨ A = {1, 3} := by
    simpa [fig4H1Nodes] using hA
  have hB' : B = {0, 2, 3} ∨ B = {1, 3} := by
    simpa [fig4H1Nodes] using hB
  rcases fin2_cases i with rfl | rfl <;> rcases hA' with rfl | rfl <;>
    rcases hB' with rfl | rfl <;>
    simp only [fig4H1Graph_adj, fig4H1EdgeFinset, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Subtype.mk.injEq, fig3Graph_step_023_0, fig3Graph_step_023_1,
      fig3Graph_step_13_0, fig3Graph_step_13_1] <;>
    decide

/-- Figure 4's $\mathcal{H}_1$ is a reachability graph for `fig3Graph`. -/
theorem fig4H1_isReachabilityGraph :
    Digraph.IsReachabilityGraph fig3Graph fig4H1Nodes fig4H1Graph := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro A i; rcases A with ⟨A, hA⟩; rcases fin2_cases i with rfl | rfl <;>
      rcases (by simpa [fig4H1Nodes] using hA : A = {0, 2, 3} ∨ A = {1, 3}) with rfl | rfl
    · exact ⟨⟨{1, 3}, mem_fig4H1Nodes_13⟩,
        by rw [fig4H1Graph_adj_iff_step, fig3Graph_step_023_0]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩,
        by rw [fig4H1Graph_adj_iff_step, fig3Graph_step_13_0]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩,
        by rw [fig4H1Graph_adj_iff_step, fig3Graph_step_023_1]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩,
        by rw [fig4H1Graph_adj_iff_step, fig3Graph_step_13_1]⟩
  · intro A B i hAB β hβ
    rw [fig4H1Graph_adj_iff_step] at hAB
    rw [hAB, Digraph.mem_stepReachable_iff] at hβ
    exact hβ

/-- Node set `{{α, β, γ, δ}, {α, γ, δ}, {β, δ}}` of $\mathcal{H}_2$ in Figure 4. -/
def fig4H2Nodes : Finset (Finset (Fin 4)) := {{0, 1, 2, 3}, {0, 2, 3}, {1, 3}}

lemma fig4H2Nodes_def :
    fig4H2Nodes = ({{0, 1, 2, 3}, {0, 2, 3}, {1, 3}} : Finset (Finset (Fin 4))) := by rfl

theorem mem_fig4H2Nodes_0123 : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ fig4H2Nodes := by decide
theorem mem_fig4H2Nodes_023 : ({0, 2, 3} : Finset (Fin 4)) ∈ fig4H2Nodes := by decide
theorem mem_fig4H2Nodes_13 : ({1, 3} : Finset (Fin 4)) ∈ fig4H2Nodes := by decide

/-- Edge set of $\mathcal{H}_2$ in Figure 4 (`\label{fig:reachability_graph_examples}`). -/
def fig4H2EdgeFinset : Finset (↥fig4H2Nodes × ↥fig4H2Nodes × Fin 2) :=
  let v1 : ↥fig4H2Nodes := ⟨{0, 1, 2, 3}, mem_fig4H2Nodes_0123⟩
  let v2 : ↥fig4H2Nodes := ⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩
  let v3 : ↥fig4H2Nodes := ⟨{1, 3}, mem_fig4H2Nodes_13⟩
  {(v1, v1, 0), (v2, v2, 1), (v1, v2, 1), (v3, v2, 0), (v2, v3, 0), (v3, v2, 1)}

lemma fig4H2EdgeFinset_def :
    fig4H2EdgeFinset =
      ({(⟨{0, 1, 2, 3}, mem_fig4H2Nodes_0123⟩, ⟨{0, 1, 2, 3}, mem_fig4H2Nodes_0123⟩, 0),
        (⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, ⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, 1),
        (⟨{0, 1, 2, 3}, mem_fig4H2Nodes_0123⟩, ⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, 1),
        (⟨{1, 3}, mem_fig4H2Nodes_13⟩, ⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, 0),
        (⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, ⟨{1, 3}, mem_fig4H2Nodes_13⟩, 0),
        (⟨{1, 3}, mem_fig4H2Nodes_13⟩, ⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩, 1)} :
        Finset (↥fig4H2Nodes × ↥fig4H2Nodes × Fin 2)) := by rfl

/-- Labeled digraph $\mathcal{H}_2$ in Figure 4. -/
def fig4H2Graph : Fin 2 → Digraph ↥fig4H2Nodes := digraphOfEdgeFinset fig4H2EdgeFinset

lemma fig4H2Graph_def : fig4H2Graph = digraphOfEdgeFinset fig4H2EdgeFinset := by rfl

@[simp, grind =] theorem fig4H2Graph_adj (i : Fin 2) (A B : ↥fig4H2Nodes) :
    (fig4H2Graph i).Adj A B ↔ (A, B, i) ∈ fig4H2EdgeFinset := by rfl

/-- Decidable adjacency instance for `fig4H2Graph`. -/
instance instDecidableRelFig4H2Graph (i : Fin 2) : DecidableRel (fig4H2Graph i).Adj :=
  fun A B ↦ inferInstanceAs (Decidable ((A, B, i) ∈ fig4H2EdgeFinset))

private lemma fig4H2Graph_adj_iff_step (i : Fin 2) (A B : ↥fig4H2Nodes) :
    (fig4H2Graph i).Adj A B ↔ B.1 = Digraph.stepReachable fig3Graph A.1 i := by
  rcases A with ⟨A, hA⟩; rcases B with ⟨B, hB⟩
  have hA' : A = {0, 1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {1, 3} := by
    simpa [fig4H2Nodes] using hA
  have hB' : B = {0, 1, 2, 3} ∨ B = {0, 2, 3} ∨ B = {1, 3} := by
    simpa [fig4H2Nodes] using hB
  rcases fin2_cases i with rfl | rfl <;>
    rcases hA' with rfl | rfl | rfl <;>
    rcases hB' with rfl | rfl | rfl <;>
    simp only [fig4H2Graph_adj, fig4H2EdgeFinset, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Subtype.mk.injEq, fig3Graph_step_0123_0, fig3Graph_step_0123_1,
      fig3Graph_step_023_0, fig3Graph_step_023_1, fig3Graph_step_13_0, fig3Graph_step_13_1] <;>
    decide

/-- Figure 4's $\mathcal{H}_2$ is a reachability graph for `fig3Graph`. -/
theorem fig4H2_isReachabilityGraph :
    Digraph.IsReachabilityGraph fig3Graph fig4H2Nodes fig4H2Graph := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro A i; rcases A with ⟨A, hA⟩
    have hA' : A = {0, 1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {1, 3} := by
      simpa [fig4H2Nodes] using hA
    rcases fin2_cases i with rfl | rfl <;> rcases hA' with rfl | rfl | rfl
    · exact ⟨⟨{0, 1, 2, 3}, mem_fig4H2Nodes_0123⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_0123_0]⟩
    · exact ⟨⟨{1, 3}, mem_fig4H2Nodes_13⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_023_0]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_13_0]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_0123_1]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_023_1]⟩
    · exact ⟨⟨{0, 2, 3}, mem_fig4H2Nodes_023⟩,
        by rw [fig4H2Graph_adj_iff_step, fig3Graph_step_13_1]⟩
  · intro A B i hAB β hβ
    rw [fig4H2Graph_adj_iff_step] at hAB
    rw [hAB, Digraph.mem_stepReachable_iff] at hβ
    exact hβ

/-- `fig3Graph` is path-complete (by Remark 1 applied to $\mathcal{H}_1$). -/
theorem fig3Graph_isPathComplete : Digraph.IsPathComplete fig3Graph :=
  fig4H1_isReachabilityGraph.isPathComplete

/-- Figure 3 is path-complete, yet neither complete nor co-complete. -/
theorem fig3Graph_properties :
    Digraph.IsPathComplete fig3Graph ∧ ¬ Digraph.IsComplete fig3Graph ∧
      ¬ Digraph.IsCocomplete fig3Graph :=
  ⟨fig3Graph_isPathComplete, fig3Graph_not_isComplete, fig3Graph_not_isCocomplete⟩

private lemma fig3Graph_step_mem_fig4H2Nodes {A : Finset (Fin 4)} (hA : A ∈ fig4H2Nodes)
    (i : Fin 2) : Digraph.stepReachable fig3Graph A i ∈ fig4H2Nodes := by
  have hA' : A = {0, 1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {1, 3} := by
    simpa [fig4H2Nodes] using hA
  rcases fin2_cases i with rfl | rfl <;> rcases hA' with rfl | rfl | rfl
  · rw [fig3Graph_step_0123_0]; exact mem_fig4H2Nodes_0123
  · rw [fig3Graph_step_023_0]; exact mem_fig4H2Nodes_13
  · rw [fig3Graph_step_13_0]; exact mem_fig4H2Nodes_023
  · rw [fig3Graph_step_0123_1]; exact mem_fig4H2Nodes_023
  · rw [fig3Graph_step_023_1]; exact mem_fig4H2Nodes_023
  · rw [fig3Graph_step_13_1]; exact mem_fig4H2Nodes_023

private lemma fig3Graph_word_mem_fig4H2Nodes {A : Finset (Fin 4)} (hA : A ∈ fig4H2Nodes)
    (w : List (Fin 2)) : Digraph.wordReachable fig3Graph A w ∈ fig4H2Nodes := by
  induction w generalizing A with
  | nil => simpa using hA
  | cons i w ih => exact ih (fig3Graph_step_mem_fig4H2Nodes hA i)

private lemma fig3Graph_step_mem_fig4H1Nodes {A : Finset (Fin 4)} (hA : A ∈ fig4H1Nodes)
    (i : Fin 2) : Digraph.stepReachable fig3Graph A i ∈ fig4H1Nodes := by
  have hA' : A = {0, 2, 3} ∨ A = {1, 3} := by
    simpa [fig4H1Nodes] using hA
  rcases fin2_cases i with rfl | rfl <;> rcases hA' with rfl | rfl
  · rw [fig3Graph_step_023_0]; exact mem_fig4H1Nodes_13
  · rw [fig3Graph_step_13_0]; exact mem_fig4H1Nodes_023
  · rw [fig3Graph_step_023_1]; exact mem_fig4H1Nodes_023
  · rw [fig3Graph_step_13_1]; exact mem_fig4H1Nodes_023

private lemma fig3Graph_word_mem_fig4H1Nodes {A : Finset (Fin 4)} (hA : A ∈ fig4H1Nodes)
    (w : List (Fin 2)) : Digraph.wordReachable fig3Graph A w ∈ fig4H1Nodes := by
  induction w generalizing A with
  | nil => simpa using hA
  | cons i w ih => exact ih (fig3Graph_step_mem_fig4H1Nodes hA i)

private lemma univ_fin4_eq : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

/-- Remark 2 on Figure 4: the observer node set of `fig3Graph` equals `fig4H2Nodes`. -/
theorem fig3Graph_observerNodes_eq : Digraph.observerNodes fig3Graph = fig4H2Nodes := by
  ext A; rw [Digraph.mem_observerNodes_iff]; constructor
  · rintro ⟨w, rfl⟩
    rw [univ_fin4_eq]
    exact fig3Graph_word_mem_fig4H2Nodes mem_fig4H2Nodes_0123 w
  · intro hA
    have hA' : A = {0, 1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {1, 3} := by
      simpa [fig4H2Nodes] using hA
    rcases hA' with rfl | rfl | rfl
    · exact ⟨[], by simp [univ_fin4_eq]⟩
    · exact ⟨[1], by simp [univ_fin4_eq, fig3Graph_step_0123_1]⟩
    · exact ⟨[1, 0], by simp [univ_fin4_eq, fig3Graph_step_0123_1, fig3Graph_step_023_0]⟩

/-- Remark 2 on Figure 4: the observer graph of `fig3Graph` matches `fig4H2Graph`
edge-for-edge. -/
theorem fig3Graph_observerGraph_adj_iff (i : Fin 2)
    (A B : ↥(Digraph.observerNodes fig3Graph)) :
    (Digraph.observerGraph fig3Graph i).Adj A B ↔
      (fig4H2Graph i).Adj ⟨A.1, fig3Graph_observerNodes_eq ▸ A.2⟩
        ⟨B.1, fig3Graph_observerNodes_eq ▸ B.2⟩ := by
  rw [Digraph.observerGraph_adj, fig4H2Graph_adj_iff_step]

/-- Remark 2 on Figure 4: the sink SCC $O^\star(\mathcal{G})$ of `fig3Graph` equals
`fig4H1Nodes`. -/
theorem fig3Graph_observerSinkNodes_eq : Digraph.observerSinkNodes fig3Graph = fig4H1Nodes := by
  symm; apply Digraph.eq_observerSinkNodes_of_isSinkSCC
  · exact ⟨{0, 2, 3}, mem_fig4H1Nodes_023⟩
  · rw [fig3Graph_observerNodes_eq]; decide
  · exact fun _ hC i ↦ fig3Graph_step_mem_fig4H1Nodes hC i
  · intro C₁ hC₁ C₂ hC₂
    have hC₁' : C₁ = {0, 2, 3} ∨ C₁ = {1, 3} := by
      simpa [fig4H1Nodes] using hC₁
    have hC₂' : C₂ = {0, 2, 3} ∨ C₂ = {1, 3} := by
      simpa [fig4H1Nodes] using hC₂
    rcases hC₁' with rfl | rfl <;> rcases hC₂' with rfl | rfl
    · exact ⟨[], rfl⟩
    · exact ⟨[0], by simp [fig3Graph_step_023_0]⟩
    · exact ⟨[0], by simp [fig3Graph_step_13_0]⟩
    · exact ⟨[], rfl⟩

/-- Remark 2 on Figure 4: $O^\star(\mathcal{G})$ for `fig3Graph` matches `fig4H1Graph`
edge-for-edge. -/
theorem fig3Graph_observerSinkGraph_adj_iff (i : Fin 2)
    (A B : ↥(Digraph.observerSinkNodes fig3Graph)) :
    (Digraph.observerSinkGraph fig3Graph i).Adj A B ↔
      (fig4H1Graph i).Adj ⟨A.1, fig3Graph_observerSinkNodes_eq ▸ A.2⟩
        ⟨B.1, fig3Graph_observerSinkNodes_eq ▸ B.2⟩ := by
  rw [Digraph.observerSinkGraph_adj, fig4H1Graph_adj_iff_step]

end ConcreteFigures

section DeBruijnGraphs

namespace DeBruijnInstances

/-- Decidable adjacency instance for `Digraph.primalDeBruijnGraph`. -/
scoped instance instDecidableRelPrimalDeBruijnGraph {Mode : Type*} [DecidableEq Mode]
    (ℓ : ℕ) (i : Mode) : DecidableRel (Digraph.primalDeBruijnGraph Mode ℓ i).Adj :=
  fun α β ↦ by
    rw [Digraph.primalDeBruijnGraph_adj, Digraph.primalDeBruijnAdj_iff]
    exact inferInstance

/-- Decidable adjacency instance for `Digraph.dualDeBruijnGraph`. -/
scoped instance instDecidableRelDualDeBruijnGraph {Mode : Type*} [DecidableEq Mode]
    (ℓ : ℕ) (i : Mode) : DecidableRel (Digraph.dualDeBruijnGraph Mode ℓ i).Adj :=
  fun α β ↦ by
    rw [Digraph.dualDeBruijnGraph_adj]
    infer_instance

end DeBruijnInstances

open scoped DeBruijnInstances

/-- Appendix C: primal De Bruijn adjacency on `Fin (k + 1) → Fin M` iff `β = Fin.cons i
(Fin.init α)`. -/
theorem primalDeBruijnGraph_succ_adj_iff (M k : ℕ) (i : Fin M) (α β : Fin (k + 1) → Fin M) :
    (Digraph.primalDeBruijnGraph (Fin M) (k + 1) i).Adj α β ↔ β = Fin.cons i (Fin.init α) :=
  Digraph.primalDeBruijnGraph_succ_adj_iff (Fin M) k i α β

/-- Appendix C: dual De Bruijn adjacency on `Fin (k + 1) → Fin M` iff `α = Fin.cons i
(Fin.init β)`. -/
theorem dualDeBruijnGraph_succ_adj_iff (M k : ℕ) (i : Fin M) (α β : Fin (k + 1) → Fin M) :
    (Digraph.dualDeBruijnGraph (Fin M) (k + 1) i).Adj α β ↔ α = Fin.cons i (Fin.init β) :=
  Digraph.dualDeBruijnGraph_succ_adj_iff (Fin M) k i α β

/-- Appendix C: shift-and-append (`Fin.snoc` / `Fin.tail`) dual De Bruijn characterization. -/
theorem dualDeBruijnGraph_succ_adj_iff_snoc (M k : ℕ) (i : Fin M) (α β : Fin (k + 1) → Fin M) :
    (Digraph.dualDeBruijnGraph (Fin M) (k + 1) i).Adj α β ↔
      α 0 = i ∧ ∃ j : Fin M, β = Fin.snoc (Fin.tail α) j :=
  Digraph.dualDeBruijnGraph_succ_adj_iff_snoc (Fin M) k i α β

/-- Appendix C (edge reversal): the dual De Bruijn graph is the edge reversal of the primal
De Bruijn graph for every mode `i : Fin M`. -/
theorem dualDeBruijnGraph_eq_reverse (M ℓ : ℕ) (i : Fin M) :
    Digraph.dualDeBruijnGraph (Fin M) ℓ i = (Digraph.primalDeBruijnGraph (Fin M) ℓ i).reverse :=
  rfl

/-- Primal De Bruijn graphs are complete. -/
theorem primalDeBruijnGraph_isComplete (M ℓ : ℕ) :
    Digraph.IsComplete (Digraph.primalDeBruijnGraph (Fin M) ℓ) :=
  Digraph.isComplete_primalDeBruijnGraph (Fin M) ℓ

/-- Dual De Bruijn graphs are co-complete. -/
theorem dualDeBruijnGraph_isCocomplete (M ℓ : ℕ) :
    Digraph.IsCocomplete (Digraph.dualDeBruijnGraph (Fin M) ℓ) :=
  Digraph.isCocomplete_dualDeBruijnGraph (Fin M) ℓ

/-- Primal De Bruijn graphs are path-complete when `0 < M` (`[NeZero M]`). -/
theorem primalDeBruijnGraph_isPathComplete (M ℓ : ℕ) [NeZero M] :
    Digraph.IsPathComplete (Digraph.primalDeBruijnGraph (Fin M) ℓ) :=
  Digraph.isPathComplete_primalDeBruijnGraph (Fin M) ℓ

/-- Dual De Bruijn graphs are path-complete when `0 < M` (`[NeZero M]`). -/
theorem dualDeBruijnGraph_isPathComplete (M ℓ : ℕ) [NeZero M] :
    Digraph.IsPathComplete (Digraph.dualDeBruijnGraph (Fin M) ℓ) :=
  Digraph.isPathComplete_dualDeBruijnGraph (Fin M) ℓ

private lemma card_edgeFinsetOfDigraph_primalDeBruijnGraph_succ (M k : ℕ) :
    (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin M) (k + 1))).card =
      M * M ^ (k + 1) := by
  let f : (Fin (k + 1) → Fin M) × Fin M →
      (Fin (k + 1) → Fin M) × (Fin (k + 1) → Fin M) × Fin M :=
    fun p ↦ (p.1, Fin.cons p.2 (Fin.init p.1), p.2)
  have hfinj : Function.Injective f := by
    rintro ⟨α₁, i₁⟩ ⟨α₂, i₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  have himg : edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin M) (k + 1)) =
      Finset.univ.image f := by
    ext ⟨α, β, i⟩
    simp only [mem_edgeFinsetOfDigraph, primalDeBruijnGraph_succ_adj_iff, Finset.mem_image,
      Finset.mem_univ, true_and, f, Prod.exists, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨α, i, rfl, h.symm, rfl⟩
    · rintro ⟨α', i', rfl, hβ, rfl⟩; exact hβ.symm
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_comm _ _

/-- Edge count of the primal De Bruijn graph of order `ℓ` over `Fin M` is `M * M ^ ℓ`. -/
theorem card_edgeFinsetOfDigraph_primalDeBruijnGraph (M ℓ : ℕ) :
    (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin M) ℓ)).card = M * M ^ ℓ := by
  cases ℓ with
  | zero =>
    have huniv : edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin M) 0) = Finset.univ := by
      ext ⟨α, β, i⟩
      simp only [mem_edgeFinsetOfDigraph, Digraph.primalDeBruijnGraph_adj,
        Digraph.primalDeBruijnAdj_iff, Finset.mem_univ, iff_true]
      intro r; exact r.elim0
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    simp
  | succ k => exact card_edgeFinsetOfDigraph_primalDeBruijnGraph_succ M k

/-- Edge count of the dual De Bruijn graph of order `ℓ` over `Fin M` is `M * M ^ ℓ`. -/
theorem card_edgeFinsetOfDigraph_dualDeBruijnGraph (M ℓ : ℕ) :
    (edgeFinsetOfDigraph (Digraph.dualDeBruijnGraph (Fin M) ℓ)).card = M * M ^ ℓ := by
  let swap : (Fin ℓ → Fin M) × (Fin ℓ → Fin M) × Fin M →
      (Fin ℓ → Fin M) × (Fin ℓ → Fin M) × Fin M :=
    fun e ↦ (e.2.1, e.1, e.2.2)
  have hinj : Function.Injective swap := by
    rintro ⟨a₁, b₁, i₁⟩ ⟨a₂, b₂, i₂⟩ h
    simp only [swap, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  have himg : edgeFinsetOfDigraph (Digraph.dualDeBruijnGraph (Fin M) ℓ) =
      (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin M) ℓ)).image swap := by
    ext ⟨α, β, i⟩
    simp only [mem_edgeFinsetOfDigraph, Digraph.dualDeBruijnGraph_adj, Finset.mem_image, swap,
      Prod.exists, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨β, α, i, h, rfl, rfl, rfl⟩
    · rintro ⟨a, b, j, hab, rfl, rfl, rfl⟩; exact hab
  rw [himg, Finset.card_image_of_injective _ hinj,
    card_edgeFinsetOfDigraph_primalDeBruijnGraph M ℓ]

/-- Figure 8 (`fig:db_examples`, `M = 2`): edge counts for orders `ℓ = 1, 2, 3` equal
`2 * 2^1 = 4`, `2 * 2^2 = 8`, and `2 * 2^3 = 16`. -/
theorem fig8_primalDeBruijn_edge_cards :
    (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin 2) 1)).card = 4 ∧
      (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin 2) 2)).card = 8 ∧
      (edgeFinsetOfDigraph (Digraph.primalDeBruijnGraph (Fin 2) 3)).card = 16 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [card_edgeFinsetOfDigraph_primalDeBruijnGraph]

/-- Figure 8 (`ℓ = 1`, `M = 2`): exact verification of all `4` transitions (`0 = 1`, `1 = 2`). -/
theorem fig8_order1_transitions :
    (Digraph.primalDeBruijnGraph (Fin 2) 1 0).Adj ![0] ![0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 1 0).Adj ![1] ![0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 1 1).Adj ![0] ![1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 1 1).Adj ![1] ![1] := by
  simp only [primalDeBruijnGraph_succ_adj_iff]
  decide

/-- Figure 8 (`ℓ = 2`, `M = 2`): exact verification of all `8` transitions from the TikZ
diagram (`0 = 1`, `1 = 2`, displayed tuple labels). -/
theorem fig8_order2_transitions :
    (Digraph.primalDeBruijnGraph (Fin 2) 2 0).Adj ![0, 0] ![0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 0).Adj ![1, 0] ![0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 0).Adj ![0, 1] ![0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 0).Adj ![1, 1] ![0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 1).Adj ![0, 0] ![1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 1).Adj ![1, 0] ![1, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 1).Adj ![0, 1] ![1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 2 1).Adj ![1, 1] ![1, 1] := by
  simp only [primalDeBruijnGraph_succ_adj_iff]
  decide

/-- Figure 8 (`ℓ = 3`, `M = 2`): exact verification of all `16` transitions from the TikZ
diagram (`0 = 1`, `1 = 2`, displayed tuple labels). -/
theorem fig8_order3_transitions :
    ((Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![0, 0, 0] ![0, 0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![1, 0, 0] ![0, 1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![0, 1, 0] ![0, 0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![1, 1, 0] ![0, 1, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![0, 0, 1] ![0, 0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![1, 0, 1] ![0, 1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![0, 1, 1] ![0, 0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 0).Adj ![1, 1, 1] ![0, 1, 1]) ∧
    ((Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![0, 0, 0] ![1, 0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![1, 0, 0] ![1, 1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![0, 1, 0] ![1, 0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![1, 1, 0] ![1, 1, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![0, 0, 1] ![1, 0, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![1, 0, 1] ![1, 1, 0] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![0, 1, 1] ![1, 0, 1] ∧
      (Digraph.primalDeBruijnGraph (Fin 2) 3 1).Adj ![1, 1, 1] ![1, 1, 1]) := by
  simp only [primalDeBruijnGraph_succ_adj_iff]
  decide

end DeBruijnGraphs

end Papers.arxiv_2607_15055

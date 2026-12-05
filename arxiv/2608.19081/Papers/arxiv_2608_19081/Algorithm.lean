module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.MainPhase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Space-Efficient Hierholzer for Undirected Graphs: Headline Theorems and Witnesses

This module assembles the end-to-end read-only, append-only Word-RAM algorithms and proves every
headline result of `main.tex` under standard Lean axioms:

- `forest_lemma` (`main.tex` Section 2, Lemma): given any `n ≥ 1` and read-only multigraph `G`
  with no isolated vertices, `forestLemmaMachine n` finds a forest `F ⊆ G` in `O(m)` time and
  `O(n)` words of working memory such that `G - F` is even.
- `hierholzerTourMachine`, `main_theorem` (`main.tex` Section 1, Main Theorem; proved in Section 3):
  there exist universal constants `C_time, C_space` such that for every `n ≥ 2` and every read-only
  unsorted undirected Eulerian multigraph `G : AdjArrayGraph n` (without edge identifiers, allowing
  parallel edges and self-loops), `hierholzerTourMachine` outputs an Eulerian tour of `G`
  sequentially on its append-only output stream in `≤ C_time * G.numEdges` steps and
  `≤ C_space * n` words of working memory, lifting to a canonical `PaperLib`
  `Graph.Walk.IsEulerianCircuit`.
- `hierholzerOpenWalkMachine`, `eulerian_walk_extension` (`main.tex` Section 4, Conclusion):
  linear-time, `O(n)`-word extension to open Eulerian walks between the two odd-degree vertices
  `src ≠ dst`, lifting to a canonical `PaperLib` `Graph.Walk.IsEulerianTrail`.
- Unconditional non-degenerate witnesses: `figureOneGraph` (`main.tex` Figure 1, 4 vertices, 15
  parallel edges, unsorted adjacency arrays), `loopedFigureOneGraph` (4 vertices, 16 edges with
  parallel edges and a self-loop), and `openWalkWitnessGraph` (4 vertices, 6 edges, odd degrees at
  `0` and `3`).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. End-to-End Streaming Machines and Headline Theorems -/

section HeadlineTheorems

/-- **Space-Efficient Hierholzer Machine (`main.tex` Sections 1 & 3)**: standalone read-only,
append-only Word-RAM streaming machine (`ReadOnlyStreamMachine n`) composing the Section 3.1
Setup Phase (`setupPhaseMachine`) and the Section 3.3 Batched Virtual-Edge Main Phase
(`mainPhaseMachine`). -/
@[expose]
def hierholzerTourMachine {n : ℕ} (v0 : Fin n) : ReadOnlyStreamMachine n :=
  (setupPhaseMachine v0).comp (mainPhaseMachine n)

/-- **Space-Efficient Open Eulerian Walk Machine (`main.tex` Section 4)**: read-only, append-only
Word-RAM streaming machine composing `openSetupPhaseMachine` and `mainPhaseMachine`. -/
@[expose]
def hierholzerOpenWalkMachine {n : ℕ} (v0 : Fin n) : StepMachine n (Fin n × Fin n) Unit :=
  (openSetupPhaseMachine v0).comp (mainPhaseMachine n)

/-- **Forest Lemma (`main.tex` Section 2, Lemma)**: there exist universal constants `C_time` and
`C_space` such that for every `n ≥ 1` and every read-only undirected multigraph `G` with `n`
vertices, `m = G.numEdges` edges, and no isolated vertices, `forestLemmaMachine n` finds a forest
`F ⊆ G` (`IsForestEdges F` and `(edgesToAdjArray F).toGraph.IsForest`) in at most `C_time * m`
steps and `C_space * n` words of working memory such that `G - F` is even. -/
theorem forest_lemma :
    ∃ (C_time C_space : ℕ),
      ∀ (n : ℕ) (_ : 1 ≤ n) (G : AdjArrayGraph n),
        G.NoIsolated →
        ∃ sf : (forestLemmaMachine n).State,
          (forestLemmaMachine n).ExecutesWithin G (fun _ ↦ [])
            (C_time * G.numEdges) (C_space * n) sf [] ∧
          let F := (forestLemmaMachine n).result sf
          IsForestEdges F ∧
          (edgesToAdjArray F).toGraph.IsForest ∧
          (∀ u v : Fin n, edgeCount F u v ≤ G.mult u v) ∧
          (∀ v : Fin n, Even (G.degree v - edgeListDegree F v)) := by
  refine ⟨20, 18, fun n hn G hnoIso ↦ ?_⟩
  obtain ⟨sf, hexec, hF, hFgraph, hle, heven⟩ := forest_lemma_machine G
  have hnLe2m : n ≤ 2 * G.numEdges := by
    have hsum : n ≤ ∑ v : Fin n, G.degree v := by
      calc
        n = ∑ _ : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ ↦ G.noIsolated_iff.mp hnoIso v
    have hhs := G.sum_degree_eq_two_mul_numEdges
    omega
  have hmPos : 1 ≤ G.numEdges := by omega
  refine ⟨sf, hexec.mono (by omega) (by omega), hF, hFgraph, hle, heven⟩

/-- **Main Theorem (`main.tex` Section 1, Main Theorem; proved in Section 3)**: there exist
universal constants `C_time` and `C_space` such that for every `n ≥ 2` and every undirected
Eulerian multigraph `G : AdjArrayGraph n` with `n` vertices and `m = G.numEdges` edges
represented by read-only, unsorted adjacency arrays without edge identifiers,
`hierholzerTourMachine` outputs an Eulerian tour of `G` sequentially on its append-only output
stream in at most `C_time * m` time using at most `C_space * n` words of working memory, lifting
to a canonical `PaperLib` Eulerian circuit `p : G.toGraph.Walk u u` (`p.IsEulerianCircuit`). -/
theorem main_theorem :
    ∃ (C_time C_space : ℕ),
      ∀ (n : ℕ) (hn : 2 ≤ n) (G : AdjArrayGraph n),
        G.IsEulerianMultigraph →
        let M := hierholzerTourMachine (⟨0, by omega⟩ : Fin n)
        ∃ (sf : M.State) (tour : List (Fin n × Fin n)),
          M.ExecutesWithin G () (C_time * G.numEdges) (C_space * n) sf tour ∧
          IsEulerianTourStream G tour ∧
          ∃ (u : Fin n) (p : G.toGraph.Walk u u), p.IsEulerianCircuit ∧ p.length = tour.length := by
  refine ⟨460, 100, fun n hn G heuler ↦ ?_⟩
  let v0 : Fin n := ⟨0, by omega⟩
  obtain ⟨sfS, hexecS, hSetupInv⟩ := setupPhaseMachine_executesWithin v0 G heuler
  let setupOut := (setupPhaseMachine v0).result sfS
  let startV := setupOut.1.1 v0
  obtain ⟨sfM, tour, hexecM, hwalk, hcnt⟩ :=
    mainPhaseMachine_executesWithin G setupOut startV hSetupInv
  have hcomp := hexecS.comp hexecM
  have hnLeM : n ≤ G.numEdges := by
    obtain ⟨_, hnoIso, _, hGev⟩ := G.isEulerianMultigraph_iff.mp heuler
    exact G.le_numEdges_of_even_noIsolated (G.isEven_toGraph_iff.mp hGev)
      (G.noIsolated_iff.mp hnoIso)
  have htour : IsEulerianTourStream G tour :=
    (isEulerianTourStream_iff G tour).mpr ⟨startV, hwalk, hcnt⟩
  refine ⟨.inr sfM, tour, ?_, htour, htour.exists_toGraph_circuit⟩
  rw [List.nil_append] at hcomp
  exact hcomp.mono (by omega) (by omega)

/-- **Section 4 Extension to Open Eulerian Walks (`main.tex` Section 4, Conclusion)**: there exist
universal constants `C_time` and `C_space` such that for every `n ≥ 2`, every connected read-only
multigraph `G : AdjArrayGraph n`, and distinct vertices `src ≠ dst` that are the exact odd-degree
vertices of `G`, `hierholzerOpenWalkMachine` outputs an open Eulerian walk from `src` to `dst`
sequentially on its append-only output stream in at most `C_time * G.numEdges` time using at most
`C_space * n` words of working memory, lifting to a canonical `PaperLib` Eulerian trail
`p : G.toGraph.Walk src dst` (`p.IsEulerianTrail`). -/
theorem eulerian_walk_extension :
    ∃ (C_time C_space : ℕ),
      ∀ (n : ℕ) (hn : 2 ≤ n) (G : AdjArrayGraph n) (src dst : Fin n),
        G.toGraph.Connected → src ≠ dst →
        (∀ v : Fin n, Odd (G.degree v) ↔ v = src ∨ v = dst) →
        let M := hierholzerOpenWalkMachine (⟨0, by omega⟩ : Fin n)
        ∃ (sf : M.State) (walk : List (Fin n × Fin n)),
          M.ExecutesWithin G (src, dst) (C_time * G.numEdges) (C_space * n) sf walk ∧
          IsEulerianWalkStream G src dst walk ∧
          ∃ p : G.toGraph.Walk src dst, p.IsEulerianTrail ∧ p.length = walk.length := by
  refine ⟨685, 105, fun n hn G src dst hconn hne hodd ↦ ?_⟩
  let v0 : Fin n := ⟨0, by omega⟩
  obtain ⟨sfS, hexecS, hSetupInv, hord0⟩ :=
    openSetupPhaseMachine_executesWithin v0 G hn hconn hne hodd
  let setupOut := (openSetupPhaseMachine v0).result sfS
  obtain ⟨sfM, walk, hexecM, hwalk, hcnt⟩ :=
    mainPhaseMachine_executesWithin G setupOut dst hSetupInv
  have hcomp := hexecS.comp hexecM
  -- Every vertex in a connected graph with `2 ≤ n` has `degree v ≥ 1`, so `n ≤ 2 * G.numEdges`.
  have hnoIso : G.NoIsolated := G.noIsolated_iff.mpr fun v ↦ by
    have hexOther : ∃ w : Fin n, w ≠ v := by
      by_cases hv0 : v = v0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val (h.trans hv0); simp only [v0] at this; omega⟩
      · exact ⟨v0, Ne.symm hv0⟩
    obtain ⟨w, hwv⟩ := hexOther
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.reachable (x := v) (y := w) trivial trivial)
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ u _ e hlink _ =>
      rw [AdjArrayGraph.isLink_toGraph] at hlink
      have hpos : 0 < G.mult v u := Nat.zero_lt_of_lt hlink.2
      rw [G.degree_eq_sum_mult_add_self]
      have hle : G.mult v u ≤ ∑ x : Fin n, G.mult v x :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      omega
  have hnLe2m : n ≤ 2 * G.numEdges := by
    have hsum : n ≤ ∑ v : Fin n, G.degree v := by
      calc
        n = ∑ _ : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ ↦ G.noIsolated_iff.mp hnoIso v
    have hhs := G.sum_degree_eq_two_mul_numEdges
    omega
  have hmPos : 1 ≤ G.numEdges := by omega
  have hwalkSrc : IsValidWalk walk src dst := hord0 ▸ hwalk
  have hstream : IsEulerianWalkStream G src dst walk :=
    (isEulerianWalkStream_iff G src dst walk).mpr ⟨hwalkSrc, hcnt⟩
  refine ⟨.inr sfM, walk, ?_, hstream, hstream.exists_toGraph_walk⟩
  rw [List.nil_append] at hcomp
  exact hcomp.mono (by omega) (by omega)

end HeadlineTheorems

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Concrete 4-vertex, 15-edge undirected Eulerian multigraph from `main.tex` Figure 1 (unsorted
adjacency arrays, parallel edges of multiplicities 2 and 3, degrees 6, 8, 8, 8). -/
def figureOneGraph : AdjArrayGraph 4 where
  adj
    | ⟨0, _⟩ => #[3, 1, 2, 1, 3, 2]
    | ⟨1, _⟩ => #[2, 0, 3, 2, 3, 0, 2, 3]
    | ⟨2, _⟩ => #[1, 3, 0, 3, 1, 0, 3, 1]
    | ⟨3, _⟩ => #[2, 1, 0, 1, 2, 0, 1, 2]
  symm := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- `figureOneGraph` unconditionally satisfies `IsEulerianMultigraph` (joint non-vacuity witness for
`main_theorem` and `forest_lemma`, matching `main.tex` Figure 1). -/
theorem figureOneGraph_isEulerianMultigraph : figureOneGraph.IsEulerianMultigraph := by
  rw [AdjArrayGraph.isEulerianMultigraph_iff]
  have hdeg : ∀ v : Fin 4, figureOneGraph.degree v = if v = 0 then 6 else 8 := by
    intro v
    fin_cases v <;> rw [AdjArrayGraph.degree_eq, AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq] <;>
      decide
  have hnoIso : figureOneGraph.NoIsolated := figureOneGraph.noIsolated_iff.mpr fun v ↦ by
    rw [hdeg v]; split_ifs <;> omega
  have hconn : figureOneGraph.toGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have h0r : ∀ x : Fin 4, figureOneGraph.toGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Graph.Reachable.refl (G := figureOneGraph.toGraph) (x := 0) trivial
      · exact ((AdjArrayGraph.isLink_toGraph figureOneGraph (s(0, 1), 0) 0 1).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
      · exact ((AdjArrayGraph.isLink_toGraph figureOneGraph (s(0, 2), 0) 0 2).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
      · exact ((AdjArrayGraph.isLink_toGraph figureOneGraph (s(0, 3), 0) 0 3).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
    exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0r x).symm.trans (h0r y)⟩
  have heven : figureOneGraph.toGraph.IsEven := by
    rw [AdjArrayGraph.isEven_toGraph_iff]
    intro v
    rw [hdeg v]
    split_ifs
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  exact ⟨by omega, hnoIso, hconn, heven⟩

/-- Augmented 4-vertex, 16-edge Eulerian multigraph adding a self-loop at vertex `0` to
`figureOneGraph`, exercising both parallel edges and self-loops in unsorted adjacency arrays. -/
def loopedFigureOneGraph : AdjArrayGraph 4 where
  adj
    | ⟨0, _⟩ => #[0, 3, 1, 2, 1, 3, 2]
    | ⟨1, _⟩ => #[2, 0, 3, 2, 3, 0, 2, 3]
    | ⟨2, _⟩ => #[1, 3, 0, 3, 1, 0, 3, 1]
    | ⟨3, _⟩ => #[2, 1, 0, 1, 2, 0, 1, 2]
  symm := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- `loopedFigureOneGraph` unconditionally satisfies `IsEulerianMultigraph` with both parallel
edges and a self-loop (`mult 0 0 = 1`, `numEdges = 16`). -/
theorem loopedFigureOneGraph_isEulerianMultigraph :
    loopedFigureOneGraph.IsEulerianMultigraph ∧ loopedFigureOneGraph.mult 0 0 = 1 := by
  have hdeg : ∀ v : Fin 4, loopedFigureOneGraph.degree v = 8 := by
    intro v
    fin_cases v <;> rw [AdjArrayGraph.degree_eq, AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq] <;>
      decide
  have hnoIso : loopedFigureOneGraph.NoIsolated :=
    loopedFigureOneGraph.noIsolated_iff.mpr fun v ↦ by rw [hdeg v]; omega
  have hconn : loopedFigureOneGraph.toGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have h0r : ∀ x : Fin 4, loopedFigureOneGraph.toGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Graph.Reachable.refl (G := loopedFigureOneGraph.toGraph) (x := 0) trivial
      · exact ((AdjArrayGraph.isLink_toGraph loopedFigureOneGraph (s(0, 1), 0) 0 1).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
      · exact ((AdjArrayGraph.isLink_toGraph loopedFigureOneGraph (s(0, 2), 0) 0 2).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
      · exact ((AdjArrayGraph.isLink_toGraph loopedFigureOneGraph (s(0, 3), 0) 0 3).mpr
          ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
    exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0r x).symm.trans (h0r y)⟩
  have heven : loopedFigureOneGraph.toGraph.IsEven := by
    rw [AdjArrayGraph.isEven_toGraph_iff]
    intro v
    rw [hdeg v]
    exact ⟨4, rfl⟩
  exact ⟨loopedFigureOneGraph.isEulerianMultigraph_iff.mpr ⟨by omega, hnoIso, hconn, heven⟩,
    by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩

/-- Concrete 4-vertex, 6-edge connected multigraph with unsorted adjacency arrays and exact
odd-degree vertices `0` (degree `3`) and `3` (degree `1`), witnessing `eulerian_walk_extension`
and `forest_lemma`. -/
def openWalkWitnessGraph : AdjArrayGraph 4 where
  adj
    | ⟨0, _⟩ => #[1, 2, 1]
    | ⟨1, _⟩ => #[2, 0, 2, 0]
    | ⟨2, _⟩ => #[1, 3, 0, 1]
    | ⟨3, _⟩ => #[2]
  symm := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- `openWalkWitnessGraph` unconditionally satisfies all joint hypotheses of
`eulerian_walk_extension` (`src = 0 ≠ 3 = dst`) and `forest_lemma`. -/
theorem openWalkWitnessGraph_spec :
    openWalkWitnessGraph.NoIsolated ∧
    openWalkWitnessGraph.toGraph.Connected ∧
    ((0 : Fin 4) ≠ 3) ∧
    (∀ v : Fin 4, Odd (openWalkWitnessGraph.degree v) ↔ v = 0 ∨ v = 3) := by
  have hdeg : ∀ v : Fin 4, openWalkWitnessGraph.degree v =
      if v = 0 then 3 else if v = 3 then 1 else 4 := by
    intro v
    fin_cases v <;> rw [AdjArrayGraph.degree_eq, AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq] <;>
      decide
  have hnoIso : openWalkWitnessGraph.NoIsolated :=
    openWalkWitnessGraph.noIsolated_iff.mpr fun v ↦ by rw [hdeg v]; split_ifs <;> omega
  have hconn : openWalkWitnessGraph.toGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have h01 : openWalkWitnessGraph.toGraph.Reachable 0 1 :=
      ((AdjArrayGraph.isLink_toGraph openWalkWitnessGraph (s(0, 1), 0) 0 1).mpr
        ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
    have h02 : openWalkWitnessGraph.toGraph.Reachable 0 2 :=
      ((AdjArrayGraph.isLink_toGraph openWalkWitnessGraph (s(0, 2), 0) 0 2).mpr
        ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
    have h23 : openWalkWitnessGraph.toGraph.Reachable 2 3 :=
      ((AdjArrayGraph.isLink_toGraph openWalkWitnessGraph (s(2, 3), 0) 2 3).mpr
        ⟨rfl, by rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]; decide⟩).reachable
    have h0r : ∀ x : Fin 4, openWalkWitnessGraph.toGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Graph.Reachable.refl (G := openWalkWitnessGraph.toGraph) (x := 0) trivial
      · exact h01
      · exact h02
      · exact h02.trans h23
    exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0r x).symm.trans (h0r y)⟩
  refine ⟨hnoIso, hconn, by decide, fun v ↦ ?_⟩
  rw [hdeg v]
  split_ifs with h0 h3
  · subst h0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, rfl⟩⟩
  · subst h3; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨0, rfl⟩⟩
  · exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ (h.elim h0 h3).elim⟩

end Witnesses

end Papers.arxiv_2608_19081

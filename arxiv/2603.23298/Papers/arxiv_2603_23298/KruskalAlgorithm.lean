module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for cubic Schrödinger equation molecule reduction",
   arXiv:2603.23298, https://arxiv.org/abs/2603.23298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23298.TreesAndMolecules
public import Papers.arxiv_2603_23298.AcyclicSteps
public import PaperLib.Combinatorics.Graph.Kruskal

/-!
# Deng–Hani Reduction Algorithm, Spanning Tree Construction, and Kruskal Equivalence

Formalization of Section 3.2, Theorem `\ref{main_theorem}`, and the Section 1 Prim/Kruskal
5-vertex benchmark (`Figures 1 & 2`) of *Kruskal-style algorithm for cubic Schrödinger equation
molecule reduction* (`arXiv:2603.23298v1`) inside `namespace Papers.arxiv_2603_23298`:
* **Section 3.2 (Priority ordering & two-phase algorithm)**: `StepKind.priorityRank`,
  `StepKind.priorityRank_le_eight`, `Phase1Trace`, `Phase2Trace`, and
  `IsDengHaniAlgorithmTrace`.
* **Section 3.2 (Augmented execution & Theorem `\ref{main_theorem}`)**:
  `initialAcyclicGraph`, `AugmentedReductionTrace`, `exists_augmentedReductionTrace`,
  `exists_augmentedReductionTrace_scanSafeEdges`, `dengHani_builds_spanningTree`,
  `dengHani_builds_spanningTree_kruskal`, `TreeCouple.IsIrregular.isNontrivial`, and
  `kruskal_spanningTree_of_irregular_couple`.
* **Section 1 (`Figures 1 & 2`)**: `fiveVertexBenchmarkGraph`, `fiveVertexBenchmarkWeight`,
  and `fiveVertexBenchmarkGraph_kruskal_mst`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23298

open Set Graph
open scoped BigOperators Graph

/-! ### 1. Priority / Dynamic Weight Ordering and Two-Phase Reduction Algorithm -/

namespace StepKind

/-- Priority tier assigned to each reduction step kind in Section 3.2 (`Algorithme_kruskal_NLS.tex`,
lines 2101–2147): Phase 1 (`DA`) has rank `0`, and Phase 2 loop steps `1`–`8` have ranks `1`–`8`
(with triple-bond cleanup `TB1`/`TB2` at `2`/`3`). -/
def priorityRank : StepKind → ℕ
  | .daZero | .daDegFour => 0
  | .br => 1
  | .threeSThreeOne | .threeSThreeTwoG | .threeSThreeThreeG | .threeSThreeFourG
  | .threeSThreeFiveG | .tbOne => 2
  | .threeDThreeOne | .threeDThreeTwoG | .threeDThreeThreeG | .threeDThreeFourG
  | .threeDThreeFiveG | .threeDThreeSixG | .tbTwo => 3
  | .threeDFourG => 4
  | .threeSTwoG => 5
  | .threeROne | .threeRTwoG => 6
  | .twoRTwoG | .twoRThree | .twoRFour | .twoRFive => 7
  | .twoROne => 8

/-- Unfolding characterization of `StepKind.priorityRank`. -/
theorem priorityRank_def (k : StepKind) : k.priorityRank = match k with
  | .daZero | .daDegFour => 0
  | .br => 1
  | .threeSThreeOne | .threeSThreeTwoG | .threeSThreeThreeG | .threeSThreeFourG
  | .threeSThreeFiveG | .tbOne => 2
  | .threeDThreeOne | .threeDThreeTwoG | .threeDThreeThreeG | .threeDThreeFourG
  | .threeDThreeFiveG | .threeDThreeSixG | .tbTwo => 3
  | .threeDFourG => 4
  | .threeSTwoG => 5
  | .threeROne | .threeRTwoG => 6
  | .twoRTwoG | .twoRThree | .twoRFour | .twoRFive => 7
  | .twoROne => 8 := (rfl)

/-- Every reduction step kind has priority rank at most `8`. -/
theorem priorityRank_le_eight (k : StepKind) : k.priorityRank ≤ 8 := by
  cases k <;> decide

/-- A step belongs to Phase 1 (elimination of degenerate atoms) iff its priority rank is `0`. -/
def isPhaseOne (k : StepKind) : Prop := k.priorityRank = 0

theorem isPhaseOne_def (k : StepKind) : k.isPhaseOne ↔ k.priorityRank = 0 := Iff.rfl

@[simp, grind =] theorem isPhaseOne_iff (k : StepKind) :
    k.isPhaseOne ↔ k = .daZero ∨ k = .daDegFour := by
  cases k <;> simp [isPhaseOne, priorityRank]

/-- A step belongs to Phase 2 (main loop) iff its priority rank lies in `{1, ..., 8}`. -/
def isPhaseTwo (k : StepKind) : Prop := 1 ≤ k.priorityRank

theorem isPhaseTwo_def (k : StepKind) : k.isPhaseTwo ↔ 1 ≤ k.priorityRank := Iff.rfl

@[simp, grind =] theorem isPhaseTwo_iff (k : StepKind) : k.isPhaseTwo ↔ ¬ k.isPhaseOne := by
  cases k <;> simp [isPhaseTwo, isPhaseOne, priorityRank]

end StepKind

/-- Phase 1 reduction trace eliminating degenerate atoms using `(DA)` steps (`priorityRank = 0`). -/
inductive Phase1Trace {α β : Type*} (S₀ : Set α) : Molecule α β → Molecule α β → Type _
  | nil (M : Molecule α β) : Phase1Trace S₀ M M
  | cons {k : StepKind} {M₁ M₂ M₃ : Molecule α β} :
      k.isPhaseOne → ReductionStep S₀ k M₁ M₂ → Phase1Trace S₀ M₂ M₃ → Phase1Trace S₀ M₁ M₃

/-- Convert a Phase 1 reduction trace into a general `ReductionTrace`. -/
def Phase1Trace.toReductionTrace {α β : Type*} {S₀ : Set α} {M₀ M₁ : Molecule α β} :
    Phase1Trace S₀ M₀ M₁ → ReductionTrace S₀ M₀ M₁
  | .nil M => .nil M
  | .cons _ hStep rest => .cons hStep rest.toReductionTrace

/-- Phase 2 main-loop reduction trace executing priority steps `1`–`8` (`1 ≤ priorityRank`). -/
inductive Phase2Trace {α β : Type*} (S₀ : Set α) : Molecule α β → Molecule α β → Type _
  | nil (M : Molecule α β) : Phase2Trace S₀ M M
  | cons {k : StepKind} {M₁ M₂ M₃ : Molecule α β} :
      k.isPhaseTwo → ReductionStep S₀ k M₁ M₂ → Phase2Trace S₀ M₂ M₃ → Phase2Trace S₀ M₁ M₃

/-- Convert a Phase 2 reduction trace into a general `ReductionTrace`. -/
def Phase2Trace.toReductionTrace {α β : Type*} {S₀ : Set α} {M₁ M₂ : Molecule α β} :
    Phase2Trace S₀ M₁ M₂ → ReductionTrace S₀ M₁ M₂
  | .nil M => .nil M
  | .cons _ hStep rest => .cons hStep rest.toReductionTrace

/-- Concatenate two `ReductionTrace` segments. -/
def ReductionTrace.append {α β : Type*} {S₀ : Set α} {M₀ M₁ M₂ : Molecule α β} :
    ReductionTrace S₀ M₀ M₁ → ReductionTrace S₀ M₁ M₂ → ReductionTrace S₀ M₀ M₂
  | .nil _, tr₂ => tr₂
  | .cons hStep rest, tr₂ => .cons hStep (rest.append tr₂)

/-- Complete two-phase execution of the Deng–Hani reduction algorithm (`Section 3.2`, lines
2096–2147) starting from molecule `M₀` with degenerate atom set `S₀` and terminating at an
edgeless molecule `M_final` (`E(M_final.graph) = ∅`). -/
structure IsDengHaniAlgorithmTrace {α β : Type*} (S₀ : Set α) (M₀ M_final : Molecule α β) where
  /-- Molecule obtained at the end of Phase 1. -/
  afterPhaseOne : Molecule α β
  /-- Phase 1 trace of `(DA)` steps eliminating degenerate atoms. -/
  phase1 : Phase1Trace S₀ M₀ afterPhaseOne
  /-- At the end of Phase 1, all degenerate atoms in `S₀` have degree `0`. -/
  degenEliminated : ∀ v ∈ S₀, v ∈ V(afterPhaseOne.graph) → afterPhaseOne.graph.degree v = 0
  /-- Phase 2 main-loop trace reducing `afterPhaseOne` to `M_final`. -/
  phase2 : Phase2Trace S₀ afterPhaseOne M_final
  /-- Termination condition: `M_final` contains only isolated atoms. -/
  terminated : E(M_final.graph) = ∅

/-- Forget phase annotations to obtain the underlying `ReductionTrace`. -/
def IsDengHaniAlgorithmTrace.toReductionTrace {α β : Type*} {S₀ : Set α}
    {M₀ M_final : Molecule α β} (run : IsDengHaniAlgorithmTrace S₀ M₀ M_final) :
    ReductionTrace S₀ M₀ M_final :=
  run.phase1.toReductionTrace.append run.phase2.toReductionTrace

/-! ### 2. Augmented Acyclic Execution Trace and Reachability Invariant -/

/-- Freshness condition for synthetic bonds along a `ReductionTrace`: any bond added in `3S3-3G`
or `3D3-3G` is a fresh label outside `E(M₀.graph)`. -/
def ReductionTrace.FreshSyntheticBonds {α β : Type*} {S₀ : Set α} (M₀ : Molecule α β) :
    {M₁ M₂ : Molecule α β} → ReductionTrace S₀ M₁ M₂ → Prop
  | _, _, .nil _ => True
  | M₁, _, .cons (M₂ := M₂) _ rest =>
      Disjoint (M₁.addedBonds M₂) E(M₀.graph) ∧ rest.FreshSyntheticBonds M₀

/-- Initial edgeless graph on the atom set `V(M₀.graph)` at the start of the algorithm. -/
def initialAcyclicGraph {α β : Type*} (M₀ : Molecule α β) : Graph α β :=
  Graph.noEdge V(M₀.graph) β

theorem initialAcyclicGraph_def {α β : Type*} (M₀ : Molecule α β) :
    initialAcyclicGraph M₀ = Graph.noEdge V(M₀.graph) β := (rfl)

@[simp, grind =] theorem vertexSet_initialAcyclicGraph {α β : Type*} (M₀ : Molecule α β) :
    V(initialAcyclicGraph M₀) = V(M₀.graph) :=
  Graph.vertexSet_noEdge V(M₀.graph) β

@[simp, grind =] theorem edgeSet_initialAcyclicGraph {α β : Type*} (M₀ : Molecule α β) :
    E(initialAcyclicGraph M₀) = ∅ :=
  Graph.edgeSet_noEdge V(M₀.graph) β

theorem isForest_initialAcyclicGraph {α β : Type*} (M₀ : Molecule α β) :
    (initialAcyclicGraph M₀).IsForest :=
  Graph.isForest_noEdge V(M₀.graph)

theorem initialAcyclicGraph_le {α β : Type*} (M₀ : Molecule α β) :
    initialAcyclicGraph M₀ ≤ M₀.graph :=
  ⟨by simp, fun _ _ _ h ↦ by simp [initialAcyclicGraph] at h⟩

/-- Augmented reduction trace pairing each `ReductionStep S₀ k M₁ M₂` with a maximum-cardinality
cycle-free batch `ΔE ⊆ M₁.removedBonds M₂` (`Proposition \ref{acyclic_steps}`) extending `G₁` to
`G₂ = hComp.unionRestrict ΔE`. -/
inductive AugmentedReductionTrace {α β : Type*} (S₀ : Set α) :
    Molecule α β → Molecule α β → Graph α β → Graph α β → Type _
  | nil (M : Molecule α β) (G : Graph α β) : AugmentedReductionTrace S₀ M M G G
  | cons {k : StepKind} {M₁ M₂ M₃ : Molecule α β} {G₁ G₃ : Graph α β}
      (hStep : ReductionStep S₀ k M₁ M₂)
      (hdisj : Disjoint E(G₁) E(M₁.graph))
      (ΔE : Set β)
      (hΔE : ΔE ⊆ M₁.removedBonds M₂)
      (hMax : ∀ S' ⊆ M₁.removedBonds M₂,
        ((hStep.compatible_removedBonds hdisj).unionRestrict S').IsForest → S'.ncard ≤ ΔE.ncard)
      (rest : AugmentedReductionTrace S₀ M₂ M₃
        ((hStep.compatible_removedBonds hdisj).unionRestrict ΔE) G₃) :
      AugmentedReductionTrace S₀ M₁ M₃ G₁ G₃

/-- Extract the underlying `ReductionTrace` from an `AugmentedReductionTrace`. -/
def AugmentedReductionTrace.toReductionTrace {α β : Type*} {S₀ : Set α}
    {M₀ M_final : Molecule α β} {G₀ G_final : Graph α β} :
    AugmentedReductionTrace S₀ M₀ M_final G₀ G_final → ReductionTrace S₀ M₀ M_final
  | .nil M _ => .nil M
  | .cons hStep _ _ _ _ rest => .cons hStep rest.toReductionTrace

private lemma isLink_iff_of_addDirectedBond_isolateVerts {α β : Type*} {G₁ G₂ : Graph α β}
    {U : Set α} {u w : α} {eNew e : β} (heNew : eNew ∉ E(G₁))
    (hEq : G₂ = addDirectedBond (isolateVerts G₁ U) u w eNew)
    (he₁ : e ∈ E(G₁)) (he₂ : e ∈ E(G₂)) {x y : α} :
    G₁.IsLink e x y ↔ G₂.IsLink e x y := by
  have he_ne : e ≠ eNew := fun h_eq ↦ heNew (h_eq ▸ he₁)
  have he_iso : e ∈ E(isolateVerts G₁ U) := by
    rw [hEq, edgeSet_addDirectedBond, mem_insert_iff] at he₂
    exact he₂.resolve_left he_ne
  rw [hEq, addDirectedBond_isLink]
  refine ⟨fun h₁ ↦ Or.inl ?_, fun h₂ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := (isolateVerts G₁ U).exists_isLink_of_mem_edgeSet he_iso
    rcases h₁.eq_and_eq_or_eq_and_eq ((isolateVerts_le G₁ U).isLink_mono hab) with h | h
    · rw [h.1, h.2]; exact hab
    · rw [h.1, h.2]; exact hab.symm
  · rcases h₂ with h_iso | ⟨rfl, _, _⟩
    · exact (isolateVerts_le G₁ U).isLink_mono h_iso
    · exact absurd rfl he_ne

namespace ReductionStep

/-- Every surviving edge `e ∈ E(M₁.graph) ∩ E(M₂.graph)` has identical endpoints in `M₁.graph`
and `M₂.graph`. -/
theorem isLink_iff_of_mem_inter {α β : Type*} {S : Set α} {k : StepKind} {M₁ M₂ : Molecule α β}
    (h : ReductionStep S k M₁ M₂) {e : β} (he₁ : e ∈ E(M₁.graph)) (he₂ : e ∈ E(M₂.graph))
    {x y : α} : M₁.graph.IsLink e x y ↔ M₂.graph.IsLink e x y := by
  by_cases hk1 : k = .threeSThreeThreeG
  · subst hk1; generalize hk : StepKind.threeSThreeThreeG = k at h
    cases h with
    | threeSThreeThreeG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heNew hEq _ _ =>
      exact isLink_iff_of_addDirectedBond_isolateVerts heNew hEq he₁ he₂
    | _ => cases hk
  · by_cases hk2 : k = .threeDThreeThreeG
    · subst hk2; generalize hk : StepKind.threeDThreeThreeG = k at h
      cases h with
      | threeDThreeThreeG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heNew hEq _ _ =>
        exact isLink_iff_of_addDirectedBond_isolateVerts heNew hEq he₁ he₂
      | _ => cases hk
    · have hle : M₂.graph ≤ M₁.graph := h.graph_le_of_ne hk1 hk2
      refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ hle.isLink_mono h₂⟩
      obtain ⟨a, b, hab⟩ := M₂.graph.exists_isLink_of_mem_edgeSet he₂
      rcases h₁.eq_and_eq_or_eq_and_eq (hle.isLink_mono hab) with h | h
      · rw [h.1, h.2]; exact hab
      · rw [h.1, h.2]; exact hab.symm

end ReductionStep

private structure TraceStateInv {α β : Type*} (M₀ M : Molecule α β) (G : Graph α β) : Prop where
  vertexSet_eq : V(G) = V(M₀.graph)
  molecule_vertexSet_eq : V(M.graph) = V(M₀.graph)
  isForest : G.IsForest
  le_initial : G ≤ M₀.graph
  disjoint_edgeSet : Disjoint E(G) E(M.graph)
  synthetic_reachable : ∀ e u w, M.graph.IsLink e u w → e ∉ E(M₀.graph) → G.Reachable u w
  common_isLink_iff : ∀ e u w, e ∈ E(M.graph) → e ∈ E(M₀.graph) →
    (M.graph.IsLink e u w ↔ M₀.graph.IsLink e u w)
  union_reachable : ∀ u w, M₀.graph.Reachable u w →
    ∃ (hGM : Graph.Compatible G M.graph), hGM.union.Reachable u w

private lemma traceStateInv_init {α β : Type*} (M₀ : Molecule α β) :
    TraceStateInv M₀ M₀ (initialAcyclicGraph M₀) where
  vertexSet_eq := vertexSet_initialAcyclicGraph M₀
  molecule_vertexSet_eq := rfl
  isForest := isForest_initialAcyclicGraph M₀
  le_initial := initialAcyclicGraph_le M₀
  disjoint_edgeSet := by simp
  synthetic_reachable _ _ _ h hnot := absurd h.edge_mem hnot
  common_isLink_iff _ _ _ _ _ := Iff.rfl
  union_reachable u w hr := by
    have hGM : Graph.Compatible (initialAcyclicGraph M₀) M₀.graph := fun e he _ ↦ by simp at he
    refine ⟨hGM, ?_⟩
    have hunion : hGM.union = M₀.graph := by
      refine Graph.ext (by simp) fun e x y ↦ ?_
      simp [Graph.Compatible.union_isLink, initialAcyclicGraph]
    rwa [hunion]

private lemma unionRestrict_scanSafeEdges_eq_initial {α β : Type*} {S₀ : Set α} {k : StepKind}
    {M₀ M₁ M₂ : Molecule α β} {G₁ : Graph α β} (inv : TraceStateInv M₀ M₁ G₁)
    (hStep : ReductionStep S₀ k M₁ M₂)
    {L : List β} (hL : ∀ e, e ∈ L ↔ e ∈ M₁.removedBonds M₂) :
    let hComp := hStep.compatible_removedBonds inv.disjoint_edgeSet
    hComp.union.scanSafeEdges E(G₁) L = M₀.graph.scanSafeEdges E(G₁) L := by
  intro hComp
  suffices hgen : ∀ (L' : List β), (∀ e ∈ L', e ∈ M₁.removedBonds M₂) →
      ∀ (I : Set β), E(G₁) ⊆ I → I ⊆ E(G₁) ∪ (M₁.removedBonds M₂ ∩ E(M₀.graph)) →
        hComp.union.scanSafeEdges I L' = M₀.graph.scanSafeEdges I L' from
    hgen L (fun e he ↦ (hL e).mp he) E(G₁) Subset.rfl Set.subset_union_left
  intro L'
  induction L' with
  | nil => intro _ I _ _; simp
  | cons e L' ih =>
    intro hL' I hGI hI_sub
    classical
    have hIM₀ : I ⊆ E(M₀.graph) := hI_sub.trans
      (Set.union_subset inv.le_initial.edgeSet_mono Set.inter_subset_right)
    rw [Graph.scanSafeEdges_cons, Graph.scanSafeEdges_cons]
    have he_rem : e ∈ M₁.removedBonds M₂ := hL' e List.mem_cons_self
    have hL'_tail : ∀ f ∈ L', f ∈ M₁.removedBonds M₂ :=
      fun f hf ↦ hL' f (List.mem_cons_of_mem e hf)
    by_cases heM₀ : e ∈ E(M₀.graph)
    · have heU : e ∈ E(hComp.union) := by
        rw [hComp.edgeSet_union, Graph.edgeSet_restrict,
          Set.inter_eq_right.mpr hStep.removedBonds_subset]
        exact Or.inr he_rem
      have h_eq_res : hComp.union.restrict (insert e I) = M₀.graph.restrict (insert e I) := by
        refine Graph.ext ?_ ?_
        · rw [Graph.vertexSet_restrict, Graph.vertexSet_restrict, hComp.vertexSet_union,
            Graph.vertexSet_restrict, inv.vertexSet_eq, inv.molecule_vertexSet_eq, Set.union_self]
        · intro f x y
          rw [Graph.restrict_isLink, Graph.restrict_isLink]
          refine ⟨fun ⟨hfI, hfU⟩ ↦ ⟨hfI, ?_⟩, fun ⟨hfI, hfM₀⟩ ↦ ⟨hfI, ?_⟩⟩
          · rw [hComp.union_isLink, Graph.restrict_isLink] at hfU
            rcases hfU with hfG₁ | ⟨_, hfM₁⟩
            · exact inv.le_initial.isLink_mono hfG₁
            · exact (inv.common_isLink_iff f x y hfM₁.edge_mem
                (insert_subset heM₀ hIM₀ hfI)).mp hfM₁
          · rw [hComp.union_isLink, Graph.restrict_isLink]
            rcases mem_insert_iff.mp hfI with rfl | hfI'
            · exact Or.inr ⟨he_rem, (inv.common_isLink_iff f x y he_rem.1 heM₀).mpr hfM₀⟩
            · rcases hI_sub hfI' with hfG₁ | ⟨hf_rem, hfM₀_mem⟩
              · obtain ⟨a, b, hab⟩ := G₁.exists_isLink_of_mem_edgeSet hfG₁
                rcases hfM₀.eq_and_eq_or_eq_and_eq (inv.le_initial.isLink_mono hab) with h | h
                · rw [h.1, h.2]; exact Or.inl hab
                · rw [h.1, h.2]; exact Or.inl hab.symm
              · exact Or.inr ⟨hf_rem, (inv.common_isLink_iff f x y hf_rem.1 hfM₀_mem).mpr hfM₀⟩
      have hcond : (e ∈ E(hComp.union) ∧ (hComp.union.restrict (insert e I)).IsForest) ↔
          (e ∈ E(M₀.graph) ∧ (M₀.graph.restrict (insert e I)).IsForest) := by
        rw [h_eq_res]; exact ⟨fun h ↦ ⟨heM₀, h.2⟩, fun h ↦ ⟨heU, h.2⟩⟩
      by_cases hc : e ∈ E(M₀.graph) ∧ (M₀.graph.restrict (insert e I)).IsForest
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
        exact ih hL'_tail (insert e I) (hGI.trans (subset_insert e I))
          (insert_subset (Or.inr ⟨he_rem, heM₀⟩) hI_sub)
      · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
        exact ih hL'_tail I hGI hI_sub
    · obtain ⟨u, w, huw⟩ := M₁.graph.exists_isLink_of_mem_edgeSet he_rem.1
      have hG₁_le : G₁ ≤ hComp.union.restrict I := by
        refine ⟨?_, fun f a b hf ↦ ?_⟩
        · rw [Graph.vertexSet_restrict, hComp.vertexSet_union, Graph.vertexSet_restrict,
            inv.vertexSet_eq, inv.molecule_vertexSet_eq, Set.union_self]
        · rw [Graph.restrict_isLink, hComp.union_isLink]
          exact ⟨hGI hf.edge_mem, Or.inl hf⟩
      have heU_link : hComp.union.IsLink e u w := by
        rw [hComp.union_isLink, Graph.restrict_isLink]; exact Or.inr ⟨he_rem, huw⟩
      have hnot_U : ¬ (e ∈ E(hComp.union) ∧ (hComp.union.restrict (insert e I)).IsForest) :=
        fun h ↦ Graph.not_isForest_restrict_insert_of_reachable heU_link
          (fun heI ↦ heM₀ (hIM₀ heI))
          ((inv.synthetic_reachable e u w huw heM₀).mono hG₁_le) h.2
      rw [ite_eq_right hnot_U, ite_eq_right (fun h ↦ heM₀ h.1)]
      exact ih hL'_tail I hGI hI_sub

private lemma traceStateInv_step {α β : Type*} {S₀ : Set α} {k : StepKind}
    {M₀ M₁ M₂ : Molecule α β} {G₁ : Graph α β} (inv : TraceStateInv M₀ M₁ G₁)
    (hStep : ReductionStep S₀ k M₁ M₂) (hFresh : Disjoint (M₁.addedBonds M₂) E(M₀.graph))
    {ΔE : Set β} (hΔE : ΔE ⊆ M₁.removedBonds M₂)
    (hF₂ : ((hStep.compatible_removedBonds inv.disjoint_edgeSet).unionRestrict ΔE).IsForest)
    (hreach₂ : ((hStep.compatible_removedBonds inv.disjoint_edgeSet).unionRestrict ΔE).Reachable =
      (hStep.compatible_removedBonds inv.disjoint_edgeSet).union.Reachable) :
    TraceStateInv M₀ M₂
      ((hStep.compatible_removedBonds inv.disjoint_edgeSet).unionRestrict ΔE) := by
  let hComp := hStep.compatible_removedBonds inv.disjoint_edgeSet
  let G₂ := hComp.unionRestrict ΔE
  have hV₂ : V(G₂) = V(M₀.graph) := by
    rw [vertexSet_unionRestrict_removedBonds hComp
      (by rw [inv.vertexSet_eq, inv.molecule_vertexSet_eq]) ΔE, inv.vertexSet_eq]
  have hVM₂ : V(M₂.graph) = V(M₀.graph) := hStep.vertexSet_eq.trans inv.molecule_vertexSet_eq
  have hG₁_le_G₂ : G₁ ≤ G₂ := hComp.le_unionRestrict_left ΔE
  have hG₂_le_M₀ : G₂ ≤ M₀.graph := by
    refine ⟨by rw [hV₂], fun e x y he ↦ ?_⟩
    rw [hComp.unionRestrict_isLink, Graph.restrict_isLink] at he
    rcases he with heG₁ | ⟨heΔ, he_rem, heM₁⟩
    · exact inv.le_initial.isLink_mono heG₁
    · have heM₀ : e ∈ E(M₀.graph) := by
        by_contra he_notM₀
        have hG₁_le_del : G₁ ≤ hComp.union.restrict (E(G₁) ∪ (ΔE \ {e})) := by
          refine ⟨?_, fun f a b hf ↦ ?_⟩
          · rw [Graph.vertexSet_restrict, hComp.vertexSet_union, Graph.vertexSet_restrict,
              inv.vertexSet_eq, inv.molecule_vertexSet_eq, Set.union_self]
          · rw [Graph.restrict_isLink, hComp.union_isLink]
            exact ⟨Or.inl hf.edge_mem, Or.inl hf⟩
        have he_ins : E(G₁) ∪ ΔE = insert e (E(G₁) ∪ (ΔE \ {e})) := by
          ext f; simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
          constructor
          · rintro (hfG₁ | hfΔ)
            · exact Or.inr (Or.inl hfG₁)
            · by_cases hfe : f = e
              · exact Or.inl hfe
              · exact Or.inr (Or.inr ⟨hfΔ, hfe⟩)
          · rintro (rfl | hfG₁ | ⟨hfΔ, _⟩)
            · exact Or.inr heΔ
            · exact Or.inl hfG₁
            · exact Or.inr hfΔ
        have heU : hComp.union.IsLink e x y := by
          rw [hComp.union_isLink, Graph.restrict_isLink]; exact Or.inr ⟨he_rem, heM₁⟩
        have hF_res : (hComp.union.restrict (insert e (E(G₁) ∪ (ΔE \ {e})))).IsForest := by
          rw [← he_ins, ← hComp.unionRestrict_eq_union_restrict]; exact hF₂
        exact Graph.not_isForest_restrict_insert_of_reachable heU
          (by simp [Set.disjoint_right.mp inv.disjoint_edgeSet heM₁.edge_mem])
          ((inv.synthetic_reachable e x y heM₁ he_notM₀).mono hG₁_le_del) hF_res
      exact (inv.common_isLink_iff e x y heM₁.edge_mem heM₀).mp heM₁
  have hdisj₂ : Disjoint E(G₂) E(M₂.graph) := by
    rw [Set.disjoint_left]; intro e heG₂ heM₂
    rw [hComp.edgeSet_unionRestrict, Graph.edgeSet_restrict,
      Set.inter_eq_right.mpr hStep.removedBonds_subset, Set.inter_eq_right.mpr hΔE] at heG₂
    rcases heG₂ with heG₁ | heΔ
    · exact Set.disjoint_left.mp hFresh ⟨heM₂, Set.disjoint_left.mp inv.disjoint_edgeSet heG₁⟩
        (inv.le_initial.edgeSet_mono heG₁)
    · exact (hΔE heΔ).2 heM₂
  have hsynth₂ : ∀ e u w, M₂.graph.IsLink e u w → e ∉ E(M₀.graph) → G₂.Reachable u w := by
    intro e u w heM₂ he_notM₀
    by_cases heM₁ : e ∈ E(M₁.graph)
    · exact (inv.synthetic_reachable e u w
        ((hStep.isLink_iff_of_mem_inter heM₁ heM₂.edge_mem).mpr heM₂) he_notM₀).mono hG₁_le_G₂
    · have he_add : e ∈ M₁.addedBonds M₂ := ⟨heM₂.edge_mem, heM₁⟩
      by_cases hk1 : k = .threeSThreeThreeG
      · subst hk1
        obtain ⟨_, _, _, _, _, _, eNew, _, _, _, _, _, hadd_eq, hlinkNew, hr₃₅, _⟩ :=
          acyclic_step_threeSThreeThreeG_synthetic_redundant hStep inv.isForest
            (by rw [inv.vertexSet_eq, inv.molecule_vertexSet_eq]) inv.disjoint_edgeSet hreach₂
        have he_eq : e = eNew := by simpa [hadd_eq] using he_add
        subst he_eq
        rcases hlinkNew.eq_and_eq_or_eq_and_eq heM₂ with h | h
        · rw [← h.1, ← h.2]; exact hr₃₅
        · rw [← h.1, ← h.2]; exact hr₃₅.symm
      · by_cases hk2 : k = .threeDThreeThreeG
        · subst hk2
          obtain ⟨_, _, _, _, _, _, eNew, _, _, _, _, _, hadd_eq, hlinkNew, hr₄₃, _⟩ :=
            acyclic_step_threeDThreeThreeG_synthetic_redundant hStep inv.isForest
              (by rw [inv.vertexSet_eq, inv.molecule_vertexSet_eq]) inv.disjoint_edgeSet hreach₂
          have he_eq : e = eNew := by simpa [hadd_eq] using he_add
          subst he_eq
          rcases hlinkNew.eq_and_eq_or_eq_and_eq heM₂ with h | h
          · rw [← h.1, ← h.2]; exact hr₄₃
          · rw [← h.1, ← h.2]; exact hr₄₃.symm
        · have hemp := hStep.addedBonds_eq_empty_of_ne hk1 hk2; rw [hemp] at he_add; cases he_add
  have hcommon₂ : ∀ e u w, e ∈ E(M₂.graph) → e ∈ E(M₀.graph) →
      (M₂.graph.IsLink e u w ↔ M₀.graph.IsLink e u w) := by
    intro e u w heM₂ heM₀
    have heM₁ : e ∈ E(M₁.graph) := by
      by_contra he_notM₁; exact Set.disjoint_left.mp hFresh ⟨heM₂, he_notM₁⟩ heM₀
    exact (hStep.isLink_iff_of_mem_inter heM₁ heM₂).symm.trans
      (inv.common_isLink_iff e u w heM₁ heM₀)
  have hunion₂ : ∀ u w, M₀.graph.Reachable u w →
      ∃ (hGM : Graph.Compatible G₂ M₂.graph), hGM.union.Reachable u w := by
    have hGM₂ : Graph.Compatible G₂ M₂.graph :=
      fun e heG₂ heM₂ ↦ absurd heM₂ (Set.disjoint_left.mp hdisj₂ heG₂)
    have htransfer : ∀ {hGM₁ : Graph.Compatible G₁ M₁.graph} {a b : α},
        hGM₁.union.Walk a b → a ∈ V(hGM₁.union) → hGM₂.union.Reachable a b := by
      intro hGM₁ a b p
      induction p with
      | nil =>
        intro hx
        refine Graph.Reachable.refl ?_
        rw [hGM₂.vertexSet_union, hV₂, hVM₂, Set.union_self]
        rw [hGM₁.vertexSet_union, inv.vertexSet_eq, inv.molecule_vertexSet_eq,
          Set.union_self] at hx
        exact hx
      | cons e hlink p' ih =>
        intro _
        refine Graph.Reachable.trans ?_ (ih hlink.right_mem)
        rw [hGM₁.union_isLink] at hlink
        rcases hlink with hG₁_link | hM₁_link
        · exact (hGM₂.union_isLink.mpr (Or.inl (hG₁_le_G₂.isLink_mono hG₁_link))).reachable
        · by_cases heM₂ : e ∈ E(M₂.graph)
          · exact (hGM₂.union_isLink.mpr (Or.inr
              ((hStep.isLink_iff_of_mem_inter hM₁_link.edge_mem heM₂).mp hM₁_link))).reachable
          · have hU_link := hComp.union_isLink.mpr
              (Or.inr ⟨⟨hM₁_link.edge_mem, heM₂⟩, hM₁_link⟩)
            have hrG₂ := hU_link.reachable
            rw [← hreach₂] at hrG₂
            exact hrG₂.mono hGM₂.left_le_union
    intro u w hrM₀
    obtain ⟨hGM₁, hr₁⟩ := inv.union_reachable u w hrM₀
    obtain ⟨hu, ⟨p⟩⟩ := Graph.reachable_def.mp hr₁
    exact ⟨hGM₂, htransfer p hu⟩
  exact ⟨hV₂, hVM₂, hF₂, hG₂_le_M₀, hdisj₂, hsynth₂, hcommon₂, hunion₂⟩

private theorem exists_augmentedReductionTrace_aux {α β : Type*} {S₀ : Set α}
    {M₀ M₁ M_final : Molecule α β} {G₁ : Graph α β} (inv : TraceStateInv M₀ M₁ G₁)
    (tr : ReductionTrace S₀ M₁ M_final) (hFresh : tr.FreshSyntheticBonds M₀) :
    ∃ (G_final : Graph α β) (L : List β),
      Nonempty (AugmentedReductionTrace S₀ M₁ M_final G₁ G_final) ∧
      G_final.IsForest ∧ G_final ≤ M₀.graph ∧ V(G_final) = V(M₀.graph) ∧
      E(G_final) = M₀.graph.scanSafeEdges E(G₁) L ∧
      (E(M_final.graph) = ∅ → G_final.IsSpanningForest M₀.graph) := by
  induction tr generalizing G₁ with
  | nil M =>
    refine ⟨G₁, [], ⟨AugmentedReductionTrace.nil M G₁⟩, inv.isForest, inv.le_initial,
      inv.vertexSet_eq, by simp, fun hemp ↦ ?_⟩
    rw [Graph.isSpanningForest_def]
    refine ⟨⟨inv.le_initial, inv.vertexSet_eq⟩, inv.isForest,
      fun u w ↦ ⟨fun hr ↦ hr.mono inv.le_initial, fun hr ↦ ?_⟩⟩
    obtain ⟨hGM, hrU⟩ := inv.union_reachable u w hr
    have hunion : hGM.union = G₁ := by
      refine Graph.ext ?_ ?_
      · rw [hGM.vertexSet_union, inv.vertexSet_eq, inv.molecule_vertexSet_eq, Set.union_self]
      · intro e x y; rw [hGM.union_isLink]
        exact ⟨fun h ↦ h.elim id fun hM ↦ absurd (hemp ▸ hM.edge_mem) (Set.notMem_empty e),
          Or.inl⟩
    rwa [hunion] at hrU
  | @cons k M₁ M₂ M₃ hStep rest ih =>
    obtain ⟨hFreshStep, hFreshRest⟩ := hFresh
    obtain ⟨L_step, hL_step, hΔE_sub, hF₂, hreach₂, hmax₂⟩ :=
      acyclic_step_scanSafeEdges_exists hStep inv.isForest
        (by rw [inv.vertexSet_eq, inv.molecule_vertexSet_eq])
        (inv.disjoint_edgeSet.mono_right hStep.removedBonds_subset)
    let hComp := hStep.compatible_removedBonds inv.disjoint_edgeSet
    let ΔE := hComp.union.scanSafeEdges E(G₁) L_step \ E(G₁)
    let G₂ := hComp.unionRestrict ΔE
    have hE_G₂ : E(G₂) = M₀.graph.scanSafeEdges E(G₁) L_step := by
      have hG₂_edges : E(G₂) = E(G₁) ∪ ΔE := by
        rw [hComp.edgeSet_unionRestrict, Graph.edgeSet_restrict,
          Set.inter_eq_right.mpr hStep.removedBonds_subset, Set.inter_eq_right.mpr hΔE_sub]
      rw [hG₂_edges, Set.union_sdiff_cancel (hComp.union.subset_scanSafeEdges E(G₁) L_step),
        unionRestrict_scanSafeEdges_eq_initial inv hStep hL_step]
    obtain ⟨G_final, L_rest, ⟨aug_rest⟩, hF_fin, hle_fin, hV_fin, hscan_fin, hSF_fin⟩ :=
      ih (traceStateInv_step inv hStep hFreshStep hΔE_sub hF₂ hreach₂) hFreshRest
    exact ⟨G_final, L_step ++ L_rest,
      ⟨AugmentedReductionTrace.cons hStep inv.disjoint_edgeSet ΔE hΔE_sub hmax₂ aug_rest⟩,
      hF_fin, hle_fin, hV_fin, by rw [Graph.scanSafeEdges_append, ← hE_G₂, hscan_fin], hSF_fin⟩

/-- **Constructive Augmented Reduction Theorem**: for any reduction trace
`tr : ReductionTrace S₀ M₀ M_final` with fresh synthetic bonds, starting from
`G₀ = initialAcyclicGraph M₀` (`V(G₀) = V(M₀.graph)`, `E(G₀) = ∅`), there exist `G_final`,
an `AugmentedReductionTrace S₀ M₀ M_final G₀ G_final`, and a batch-ordered list `L` of removed
bonds such that:
1. `G_final.IsForest`,
2. `G_final ≤ M₀.graph` and `V(G_final) = V(M₀.graph)` (synthetic bonds from `3S3-3G`/`3D3-3G`
   are never selected),
3. `E(G_final) = M₀.graph.scanSafeEdges ∅ L`,
4. Whenever `E(M_final.graph) = ∅`, `G_final.IsSpanningForest M₀.graph` (and in particular
   `∀ u w, G_final.Reachable u w ↔ M₀.graph.Reachable u w`). -/
theorem exists_augmentedReductionTrace_scanSafeEdges {α β : Type*} {S₀ : Set α}
    {M₀ M_final : Molecule α β} (tr : ReductionTrace S₀ M₀ M_final)
    (hFresh : tr.FreshSyntheticBonds M₀) :
    ∃ (G_final : Graph α β) (L : List β),
      Nonempty (AugmentedReductionTrace S₀ M₀ M_final (initialAcyclicGraph M₀) G_final) ∧
      G_final.IsForest ∧ G_final ≤ M₀.graph ∧ V(G_final) = V(M₀.graph) ∧
      E(G_final) = M₀.graph.scanSafeEdges ∅ L ∧
      (E(M_final.graph) = ∅ → G_final.IsSpanningForest M₀.graph) := by
  simpa using exists_augmentedReductionTrace_aux (traceStateInv_init M₀) tr hFresh

/-- Existence of an `AugmentedReductionTrace` preserving acyclicity, subgraph inclusion in `M₀`,
and reachability upon termination (`E(M_final.graph) = ∅`). -/
theorem exists_augmentedReductionTrace {α β : Type*} {S₀ : Set α}
    {M₀ M_final : Molecule α β} (tr : ReductionTrace S₀ M₀ M_final)
    (hFresh : tr.FreshSyntheticBonds M₀) :
    ∃ G_final : Graph α β,
      Nonempty (AugmentedReductionTrace S₀ M₀ M_final (initialAcyclicGraph M₀) G_final) ∧
      G_final.IsForest ∧ G_final ≤ M₀.graph ∧
      (E(M_final.graph) = ∅ → ∀ u w, G_final.Reachable u w ↔ M₀.graph.Reachable u w) := by
  obtain ⟨G_final, _, haug, hF, hle, _, _, hSF⟩ :=
    exists_augmentedReductionTrace_scanSafeEdges tr hFresh
  exact ⟨G_final, haug, hF, hle, fun hemp u w ↦ (hSF hemp).reachable_iff⟩

/-! ### 3. Theorem `\ref{main_theorem}`: Deng–Hani Reduction Builds a Kruskal Spanning Tree -/

/-- **Theorem `\ref{main_theorem}` (Two-Phase Algorithm Form)** (`Algorithme_kruskal_NLS.tex`,
lines 911–913 & 2149): for any connected molecule `M₀` (`M₀.graph.Connected`), any complete
two-phase Deng–Hani execution `run : IsDengHaniAlgorithmTrace S₀ M₀ M_final` (with fresh synthetic
bonds) constructs via `AugmentedReductionTrace` a spanning tree `G_final` of `M₀.graph`
(`G_final.IsSpanningTree M₀.graph`) satisfying `E(G_final).ncard + 1 = V(M₀.graph).ncard`. -/
theorem dengHani_builds_spanningTree {α β : Type*} {S₀ : Set α} {M₀ M_final : Molecule α β}
    (hConn : M₀.graph.Connected) (run : IsDengHaniAlgorithmTrace S₀ M₀ M_final)
    (hFresh : run.toReductionTrace.FreshSyntheticBonds M₀) :
    ∃ G_final : Graph α β,
      Nonempty (AugmentedReductionTrace S₀ M₀ M_final (initialAcyclicGraph M₀) G_final) ∧
      G_final.IsSpanningTree M₀.graph ∧
      E(G_final).ncard + 1 = V(M₀.graph).ncard := by
  obtain ⟨G_final, _, haug, _, _, _, _, hSF⟩ :=
    exists_augmentedReductionTrace_scanSafeEdges run.toReductionTrace hFresh
  have hST : G_final.IsSpanningTree M₀.graph :=
    Graph.isSpanningTree_iff_isSpanningForest_and_connected.mpr ⟨hSF run.terminated, hConn⟩
  have hV_fin : Finite V(G_final) := by
    rw [hST.vertexSet_eq]; exact M₀.vertexSet_finite.to_subtype
  have hcard := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hST.vertexSet_eq] at hcard
  exact ⟨G_final, haug, hST, hcard.symm⟩

/-- **Theorem `\ref{main_theorem}` (Kruskal Safe-Edge & Greedy Equivalence Form)**: for any
connected molecule `M₀` and any reduction trace `tr : ReductionTrace S₀ M₀ M_final` reducing `M₀`
to isolated atoms (`E(M_final.graph) = ∅`) with fresh synthetic bonds:
1. The augmented execution produces a spanning tree `G_final` of `M₀.graph` with
   `E(G_final).ncard + 1 = V(M₀.graph).ncard`,
2. `E(G_final) = M₀.graph.scanSafeEdges ∅ L` for the batch-ordered edge list `L` of step removals,
3. For any edge ordering `σ : Fin n ≃ E(M₀.graph)` whose list `List.ofFn (fun i ↦ (σ i).1)`
   equals `L`, `E(G_final) = Subtype.val '' (M₀.graph.kruskalFinset σ : Set E(M₀.graph))`, and
   for any monotone weight function `w : β → ℝ` along `σ`, `M₀.graph.kruskalFinset σ` achieves
   minimum spanning tree weight on `M₀.graph`. -/
theorem dengHani_builds_spanningTree_kruskal {α β : Type*} {S₀ : Set α}
    {M₀ M_final : Molecule α β} (hConn : M₀.graph.Connected)
    (tr : ReductionTrace S₀ M₀ M_final) (hFresh : tr.FreshSyntheticBonds M₀)
    (hemp : E(M_final.graph) = ∅) :
    ∃ (G_final : Graph α β) (L : List β),
      Nonempty (AugmentedReductionTrace S₀ M₀ M_final (initialAcyclicGraph M₀) G_final) ∧
      G_final.IsSpanningTree M₀.graph ∧
      E(G_final).ncard + 1 = V(M₀.graph).ncard ∧
      E(G_final) = M₀.graph.scanSafeEdges ∅ L ∧
      ∀ {n : ℕ} (σ : Fin n ≃ E(M₀.graph)),
        List.ofFn (fun i : Fin n ↦ (σ i).1) = L →
        E(G_final) = Subtype.val '' (M₀.graph.kruskalFinset σ : Set E(M₀.graph)) ∧
        ∀ (w : β → ℝ), Monotone (fun i : Fin n ↦ w (σ i).1) →
          ∀ T : Finset E(M₀.graph),
            (M₀.graph.restrict (Subtype.val '' (T : Set E(M₀.graph)))).IsSpanningTree M₀.graph →
            ∑ e ∈ M₀.graph.kruskalFinset σ, w e.1 ≤ ∑ e ∈ T, w e.1 := by
  obtain ⟨G_final, L, haug, _, _, _, hscan, hSF⟩ :=
    exists_augmentedReductionTrace_scanSafeEdges tr hFresh
  have hST : G_final.IsSpanningTree M₀.graph :=
    Graph.isSpanningTree_iff_isSpanningForest_and_connected.mpr ⟨hSF hemp, hConn⟩
  have hV_fin : Finite V(G_final) := by
    rw [hST.vertexSet_eq]; exact M₀.vertexSet_finite.to_subtype
  have hcard := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hST.vertexSet_eq] at hcard
  refine ⟨G_final, L, haug, hST, hcard.symm, hscan, fun σ hσ ↦ ?_⟩
  refine ⟨?_, fun w hwσ T hT ↦ hConn.sum_kruskalFinset_le_sum_of_isSpanningTree hwσ hT⟩
  rw [hscan, ← hσ, M₀.graph.scanSafeEdges_empty_ofFn_eq_image_kruskalFinset σ]

/-- Every irregular tree couple `Q` (`Q.IsIrregular`) has at least one atom (`Q.IsNontrivial`),
since the unique zero-atom couple is `(leaf, leaf, swap)`, which is regular. -/
theorem TreeCouple.IsIrregular.isNontrivial {Q : TreeCouple} (hIrr : Q.IsIrregular) :
    Q.IsNontrivial := by
  by_contra hnot
  have hpos : Q.posTree = .leaf := by
    cases hT : Q.posTree with
    | leaf => rfl
    | branch _ _ _ => exact absurd ⟨.inl ⟨[], by simp [hT]⟩⟩ hnot
  have hneg : Q.negTree = .leaf := by
    cases hT : Q.negTree with
    | leaf => rfl
    | branch _ _ _ => exact absurd ⟨.inr ⟨[], by simp [hT]⟩⟩ hnot
  exact hIrr (TreeCouple.IsRegular.trivial Q hpos hneg)

/-- **Theorem `\ref{main_theorem}` (Irregular Couple Specialization)**
(`Algorithme_kruskal_NLS.tex`, line 911): for any irregular tree couple `Q`
(`hIrr : Q.IsIrregular`), its associated molecule `M₀ = Q.molecule hIrr.isNontrivial` is
connected, and any complete Deng–Hani reduction trace reducing `M₀` to isolated atoms constructs a
spanning tree `G_final` of `Q.moleculeGraph` in a Kruskal manner. -/
theorem kruskal_spanningTree_of_irregular_couple {Q : TreeCouple} (hIrr : Q.IsIrregular)
    {S₀ : Set (CoupleAtom Q)} {M_final : Molecule (CoupleAtom Q) (CoupleBond Q)}
    (tr : ReductionTrace S₀ (Q.molecule hIrr.isNontrivial) M_final)
    (hFresh : tr.FreshSyntheticBonds (Q.molecule hIrr.isNontrivial))
    (hemp : E(M_final.graph) = ∅) :
    ∃ (G_final : Graph (CoupleAtom Q) (CoupleBond Q)) (L : List (CoupleBond Q)),
      Nonempty (AugmentedReductionTrace S₀ (Q.molecule hIrr.isNontrivial) M_final
        (initialAcyclicGraph (Q.molecule hIrr.isNontrivial)) G_final) ∧
      G_final.IsSpanningTree Q.moleculeGraph ∧
      E(G_final).ncard + 1 = V(Q.moleculeGraph).ncard ∧
      E(G_final) = Q.moleculeGraph.scanSafeEdges ∅ L := by
  obtain ⟨G_final, L, haug, hST, hcard, hscan, _⟩ :=
    dengHani_builds_spanningTree_kruskal
      (Q.connected_moleculeGraph hIrr.isNontrivial) tr hFresh hemp
  exact ⟨G_final, L, haug, hST, hcard, hscan⟩

/-! ### 4. Section 1 Prim vs Kruskal 5-Vertex Benchmark (Figures 1 & 2) -/

private theorem not_reachable_restrict_of_cut5 {G : Graph (Fin 5) (Fin 7)} {B : Set (Fin 7)}
    {S : Set (Fin 5)} {u v : Fin 5} (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ e ∈ B, ∀ x ∈ S, ∀ y, G.IsLink e x y → y ∈ S) :
    ¬ (G.restrict B).Reachable u v := fun hr ↦ by
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  have hmem : ∀ {a b : Fin 5}, (G.restrict B).Walk a b → a ∈ S → b ∈ S := fun w ha ↦ by
    induction w with
    | nil => exact ha
    | cons e he _ ih => exact ih (hcut e he.1 _ ha _ he.2)
  exact hv (hmem p hu)

/-- The 5-vertex weighted multigraph on `{A=0, B=1, C=2, D=3, E=4}` from Section 1 (`Figures 1 & 2`,
lines 932–1189), with edges ordered by nondecreasing weight:
`0: CE (1)`, `1: AB (2)`, `2: BC (3)`, `3: BE (4)`, `4: BD (5)`, `5: AD (6)`, `6: DE (7)`. -/
def fiveVertexBenchmarkGraph : Graph (Fin 5) (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2)
    | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 3 => (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1)
    | 4 => (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
    | 5 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
    | 6 => (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
  isLink_symm e _ := ⟨by fin_cases e <;> decide⟩
  eq_or_eq_of_isLink_of_isLink e := by fin_cases e <;> decide
  edge_mem_iff_exists_isLink e := by fin_cases e <;> decide
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Edge weights `(1, 2, 3, 4, 5, 6, 7)` on `fiveVertexBenchmarkGraph` (`Figures 1 & 2`). -/
def fiveVertexBenchmarkWeight : Fin 7 → ℝ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7

/-- `fiveVertexBenchmarkGraph` is connected. -/
theorem fiveVertexBenchmarkGraph_connected : fiveVertexBenchmarkGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : fiveVertexBenchmarkGraph.IsLink 1 0 1 := by simp [fiveVertexBenchmarkGraph]
  have h12 : fiveVertexBenchmarkGraph.IsLink 2 1 2 := by simp [fiveVertexBenchmarkGraph]
  have h13 : fiveVertexBenchmarkGraph.IsLink 4 1 3 := by simp [fiveVertexBenchmarkGraph]
  have h24 : fiveVertexBenchmarkGraph.IsLink 0 2 4 := by simp [fiveVertexBenchmarkGraph]
  have hr0 : ∀ z : Fin 5, fiveVertexBenchmarkGraph.Reachable 0 z := fun z ↦ by
    fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact (h01.reachable.trans h12.reachable).trans h24.reachable
  exact (hr0 x).symm.trans (hr0 y)

/-- Canonical index equivalence `Fin m ≃ E(G)` when `E(G) = Set.univ`. -/
def benchEdgeEquiv {α : Type*} {m : ℕ} (G : Graph α (Fin m)) (hE : E(G) = Set.univ) :
    Fin m ≃ E(G) := ⟨fun i ↦ ⟨i, hE ▸ Set.mem_univ i⟩, fun e ↦ e.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem benchEdgeEquiv_val {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (hE : E(G) = Set.univ) (i : Fin m) : (benchEdgeEquiv G hE i).1 = i := rfl

/-- **Section 1 Kruskal 5-Vertex Benchmark** (`Figure 2`, lines 1065–1189): running Kruskal's
algorithm on `fiveVertexBenchmarkGraph` selects `{CE, AB, BC, BD}` (`{σ 0, σ 1, σ 2, σ 4}`)
through a disconnected intermediate forest at Step 2 (`{CE, AB}`), producing a minimum-weight
spanning tree of total weight `1 + 2 + 3 + 5 = 11`. -/
theorem fiveVertexBenchmarkGraph_kruskal_mst :
    let G := fiveVertexBenchmarkGraph
    let σ : Fin 7 ≃ E(G) := benchEdgeEquiv G rfl
    let w := fiveVertexBenchmarkWeight
    let F₂ := G.restrict (Subtype.val '' (G.kruskalChain σ 2 : Set E(G)))
    Monotone (fun i : Fin 7 ↦ w (σ i).1) ∧
      G.kruskalChain σ 1 = {σ 0} ∧
      G.kruskalChain σ 2 = {σ 0, σ 1} ∧
      ¬ F₂.Connected ∧
      G.kruskalChain σ 3 = {σ 0, σ 1, σ 2} ∧
      G.kruskalChain σ 4 = {σ 0, σ 1, σ 2} ∧
      G.kruskalChain σ 5 = {σ 0, σ 1, σ 2, σ 4} ∧
      G.kruskalFinset σ = {σ 0, σ 1, σ 2, σ 4} ∧
      (G.restrict (Subtype.val '' (G.kruskalFinset σ : Set E(G)))).IsSpanningTree G ∧
      ∑ e ∈ G.kruskalFinset σ, w e.1 = 11 ∧
      ∀ T : Finset E(G), (G.restrict (Subtype.val '' (T : Set E(G)))).IsSpanningTree G →
        11 ≤ ∑ e ∈ T, w e.1 := by
  dsimp only
  let G := fiveVertexBenchmarkGraph
  let σ : Fin 7 ≃ E(G) := benchEdgeEquiv G rfl
  let w := fiveVertexBenchmarkWeight
  have hlink0 : G.IsLink 0 2 4 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink1 : G.IsLink 1 0 1 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink2 : G.IsLink 2 1 2 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink3 : G.IsLink 3 1 4 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink4 : G.IsLink 4 1 3 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink5 : G.IsLink 5 0 3 := by simp [G, fiveVertexBenchmarkGraph]
  have hlink6 : G.IsLink 6 3 4 := by simp [G, fiveVertexBenchmarkGraph]
  have hmono : Monotone (fun i : Fin 7 ↦ w (σ i).1) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [w, fiveVertexBenchmarkWeight, σ, benchEdgeEquiv] <;> norm_num
  have hnr0 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (0 : Fin 7).castSucc :
      Set E(G)))).Reachable 2 4 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 0 : Set E(G)))).Reachable 2 4
    rw [G.kruskalChain_zero σ, Finset.coe_empty, image_empty]
    exact not_reachable_restrict_of_cut5 (S := {2}) rfl (by decide) fun _ h ↦ h.elim
  have hc1 : G.kruskalChain σ 1 = {σ 0} := by
    simpa [G.kruskalChain_zero σ] using G.kruskalChain_succ_of_not_reachable (i := 0) hlink0 hnr0
  have hnr1 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (1 : Fin 7).castSucc :
      Set E(G)))).Reachable 0 1 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 1 : Set E(G)))).Reachable 0 1; rw [hc1]
    refine not_reachable_restrict_of_cut5 (S := {0}) rfl (by decide) fun e he x hx _ hxy ↦ ?_
    obtain rfl : e = 0 := by simpa [σ, benchEdgeEquiv] using he
    obtain rfl : x = 0 := hx
    simp [G, fiveVertexBenchmarkGraph] at hxy
  have hc2 : G.kruskalChain σ 2 = {σ 0, σ 1} := by
    have h := G.kruskalChain_succ_of_not_reachable (i := 1) hlink1 hnr1
    change G.kruskalChain σ 2 = insert (σ 1) (G.kruskalChain σ 1) at h
    rw [h, hc1]; ext x; simp [or_comm]
  let F₂ := G.restrict (Subtype.val '' (G.kruskalChain σ 2 : Set E(G)))
  have hnr2 : ¬ F₂.Reachable 1 2 := by
    dsimp only [F₂]; rw [hc2]
    refine not_reachable_restrict_of_cut5 (S := {0, 1}) (by simp) (by decide)
      fun e he x hx _ hxy ↦ ?_
    have he01 : e = 0 ∨ e = 1 := by simpa [σ, benchEdgeEquiv] using he
    rcases he01 with rfl | rfl <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hx <;>
      rcases hx with rfl | rfl <;>
      simp [G, fiveVertexBenchmarkGraph] at hxy ⊢ <;> omega
  have hF₂_nconn : ¬ F₂.Connected := fun hc ↦ hnr2 (hc.reachable trivial trivial)
  have hc3 : G.kruskalChain σ 3 = {σ 0, σ 1, σ 2} := by
    have h := G.kruskalChain_succ_of_not_reachable (i := 2) hlink2 hnr2
    change G.kruskalChain σ 3 = insert (σ 2) (G.kruskalChain σ 2) at h
    rw [h, hc2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hr3 : (G.restrict (Subtype.val '' (G.kruskalChain σ (3 : Fin 7).castSucc :
      Set E(G)))).Reachable 1 4 := by
    change (G.restrict (Subtype.val '' (G.kruskalChain σ 3 : Set E(G)))).Reachable 1 4; rw [hc3]
    have h12' : (G.restrict (Subtype.val '' (({σ 0, σ 1, σ 2} : Finset E(G)) :
        Set E(G)))).IsLink 2 1 2 := ⟨by simp [σ, benchEdgeEquiv], hlink2⟩
    have h24' : (G.restrict (Subtype.val '' (({σ 0, σ 1, σ 2} : Finset E(G)) :
        Set E(G)))).IsLink 0 2 4 := ⟨by simp [σ, benchEdgeEquiv], hlink0⟩
    exact h12'.reachable.trans h24'.reachable
  have hc4 : G.kruskalChain σ 4 = {σ 0, σ 1, σ 2} :=
    (G.kruskalChain_succ_of_reachable (i := 3) hlink3 hr3).trans hc3
  have hnr4 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (4 : Fin 7).castSucc :
      Set E(G)))).Reachable 1 3 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 4 : Set E(G)))).Reachable 1 3; rw [hc4]
    refine not_reachable_restrict_of_cut5 (S := {0, 1, 2, 4}) (by simp) (by decide)
      fun e he x hx _ hxy ↦ ?_
    have he012 : e = 0 ∨ e = 1 ∨ e = 2 := by simpa [σ, benchEdgeEquiv] using he
    rcases he012 with rfl | rfl | rfl <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl <;>
      simp [G, fiveVertexBenchmarkGraph] at hxy ⊢ <;> omega
  have hc5 : G.kruskalChain σ 5 = {σ 0, σ 1, σ 2, σ 4} := by
    have h := G.kruskalChain_succ_of_not_reachable (i := 4) hlink4 hnr4
    change G.kruskalChain σ 5 = insert (σ 4) (G.kruskalChain σ 4) at h
    rw [h, hc4]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hST5 : (G.restrict (Subtype.val '' (G.kruskalChain σ 5 : Set E(G)))).IsSpanningTree G := by
    rw [Graph.isSpanningTree_def]
    refine ⟨G.restrict_isSpanningSubgraph _,
      Graph.isTree_iff_isForest_and_ncard_vertexSet_eq.mpr
        ⟨G.isForest_restrict_kruskalChain σ 5, ?_⟩⟩
    have hV : V(G.restrict (Subtype.val '' (G.kruskalChain σ 5 : Set E(G)))).ncard = 5 := by
      rw [Graph.vertexSet_restrict]; change (Set.univ : Set (Fin 5)).ncard = 5; simp
    have hE : E(G.restrict (Subtype.val '' (G.kruskalChain σ 5 : Set E(G)))).ncard = 4 := by
      rw [Graph.edgeSet_restrict, inter_eq_right.mpr (Subtype.coe_image_subset E(G) _),
        ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset, hc5]; decide
    omega
  have hr5_03 : (G.restrict (Subtype.val '' (G.kruskalChain σ (5 : Fin 7).castSucc :
      Set E(G)))).Reachable 0 3 := hST5.isTree.connected.reachable trivial trivial
  have hc6 : G.kruskalChain σ 6 = {σ 0, σ 1, σ 2, σ 4} :=
    (G.kruskalChain_succ_of_reachable (i := 5) hlink5 hr5_03).trans hc5
  have hST6 : (G.restrict (Subtype.val '' (G.kruskalChain σ 6 : Set E(G)))).IsSpanningTree G := by
    rw [hc6, ← hc5]; exact hST5
  have hr6_34 : (G.restrict (Subtype.val '' (G.kruskalChain σ (6 : Fin 7).castSucc :
      Set E(G)))).Reachable 3 4 := hST6.isTree.connected.reachable trivial trivial
  have hfin : G.kruskalFinset σ = {σ 0, σ 1, σ 2, σ 4} := by
    rw [Graph.kruskalFinset_def]
    exact (G.kruskalChain_succ_of_reachable (i := 6) hlink6 hr6_34).trans hc6
  have hsum : ∑ e ∈ G.kruskalFinset σ, w e.1 = 11 := by
    rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp [w, fiveVertexBenchmarkWeight, σ, benchEdgeEquiv]; norm_num
  exact ⟨hmono, hc1, hc2, hF₂_nconn, hc3, hc4, hc5, hfin,
    fiveVertexBenchmarkGraph_connected.isSpanningTree_restrict_kruskalFinset σ, hsum,
    fun T hT ↦ hsum ▸ fiveVertexBenchmarkGraph_connected.sum_kruskalFinset_le_sum_of_isSpanningTree
      hmono hT⟩

end arxiv_2603_23298
end Papers

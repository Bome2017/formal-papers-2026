module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian C. Moore, Fernando Paredes Garcia,
   "Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries",
   arXiv:2606.09593, https://arxiv.org/abs/2606.09593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $O(|V|)$ Trustless Off-Chain Reconstruction of a Parent-Hash DAG

This module formalizes Section 3.3 and **Proposition 2** (`prop:reconstruct`, `main.tex:738-829`)
of Moore and Paredes Garcia (`arXiv:2606.09593`, `main.tex`):

* The `Appended` event log model `AppendedEvent` and chronological contract validity predicate
  `ValidEventLog` (`main.tex:762-782`).
* The on-chain `PhdagRegistry` state transition and the single-pass off-chain reconstruction
  algorithm `reconstructLog` (`main.tex:784-799`), orienting edges parent $\to$ child.
* Exact state recovery (`reconstruct_exact_recovery`), strict DAG acyclicity via Mathlib's
  `Digraph` and Cslib's `Relation.Acyclic` (`reconstruct_acyclic`), edge bound $|E| \le |V|$
  (`reconstruct_card_edges_le`), linear time complexity $T(|V|) \le C_{\mathrm{loop}} |V|$
  (`reconstruct_time_le`, `reconstruct_time_costIsBigO`), and linear space complexity
  $S(|V|) = 2|V| + |E| \le 3|V|$ (`reconstruct_space_le`, `reconstruct_space_costIsBigO`).
* Unconditional non-degenerate 4-node branching DAG witness (`reconstruct_nonvacuity_witness`).
-/

public section

open Filter

namespace Papers.arxiv_2606_09593

/-- An `Appended` event emitted by a PHDAG contract (`main.tex:766-771`):
$L_j = \langle \kappa_j, \mu_j, \kappa_{\mathrm{par},j} \rangle$, where `parent = 0` is the root
sentinel $\emptyset$. -/
@[ext]
structure AppendedEvent (K M : Type*) where
  /-- Unique node identifier $\kappa_j$. -/
  arId : K
  /-- Manifest commitment $\mu_j$. -/
  manifest : M
  /-- Parent identifier $\kappa_{\mathrm{par},j}$, or `0` for a root node. -/
  parent : K
  deriving DecidableEq, Repr

/-- Chronological validity of a suffix of `Appended` events relative to the set `seen` of
already-registered identifiers: each event registers a fresh nonzero identifier whose parent is
either the root sentinel `0` or already in `seen` (`main.tex:779-782`). -/
inductive ValidEventLogFrom {K M : Type*} [DecidableEq K] [Zero K] :
    Finset K → List (AppendedEvent K M) → Prop where
  /-- The empty log is valid from any registered set. -/
  | nil (seen : Finset K) : ValidEventLogFrom seen []
  /-- Appending a fresh nonzero identifier with sentinel or previously-registered parent. -/
  | cons {seen : Finset K} {ev : AppendedEvent K M} {rest : List (AppendedEvent K M)}
      (hne : ev.arId ≠ 0)
      (hfresh : ev.arId ∉ seen)
      (hpar : ev.parent = 0 ∨ ev.parent ∈ seen)
      (hrest : ValidEventLogFrom (insert ev.arId seen) rest) :
      ValidEventLogFrom seen (ev :: rest)

/-- A valid chronologically ordered PHDAG event log starting from contract deployment
(`seen = ∅`, `main.tex:772-782`). -/
def ValidEventLog {K M : Type*} [DecidableEq K] [Zero K] (log : List (AppendedEvent K M)) : Prop :=
  ValidEventLogFrom ∅ log

/-- Logical on-chain state of a PHDAG registry: registered vertex set, manifest map, and parent
pointer map (`main.tex:368-379`). -/
structure PhdagRegistry (K M : Type*) where
  /-- Set of registered node identifiers $V$. -/
  nodes : Finset K
  /-- Mapping `manifests[κ]`. -/
  manifests : K → Option M
  /-- Mapping `parents[κ]` (`none` for roots or unregistered keys). -/
  parents : K → Option K

/-- Empty PHDAG registry at contract deployment. -/
def PhdagRegistry.empty (K M : Type*) : PhdagRegistry K M where
  nodes := ∅
  manifests := fun _ => none
  parents := fun _ => none

/-- Update the logical on-chain registry state upon processing one valid `AppendedEvent`. -/
def PhdagRegistry.applyEvent {K M : Type*} [DecidableEq K] [Zero K]
    (R : PhdagRegistry K M) (ev : AppendedEvent K M) : PhdagRegistry K M where
  nodes := insert ev.arId R.nodes
  manifests := Function.update R.manifests ev.arId (some ev.manifest)
  parents := Function.update R.parents ev.arId (if ev.parent = 0 then none else some ev.parent)

/-- Logical on-chain registry state obtained after a chronological sequence of `Appended` events. -/
def PhdagRegistry.ofLog {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) : PhdagRegistry K M :=
  log.foldl PhdagRegistry.applyEvent (PhdagRegistry.empty K M)

/-- Output of the single-pass off-chain reconstruction algorithm (`main.tex:784-799`):
vertex set $V$, hash map $\mathcal{M}$ (with finite key domain `manifestKeys`), and directed
parent $\to$ child edge set $E$. -/
structure ReconstructedGraph (K M : Type*) where
  /-- Reconstructed vertex set $V$. -/
  vertices : Finset K
  /-- Reconstructed finite key domain of the manifest map $\mathcal{M}$. -/
  manifestKeys : Finset K
  /-- Reconstructed manifest lookup table $\mathcal{M}$. -/
  manifests : K → Option M
  /-- Reconstructed directed edge set $E$ oriented parent $\to$ child. -/
  edges : Finset (K × K)

/-- Empty initial state of the reconstruction algorithm (`main.tex:785-787`). -/
def ReconstructedGraph.empty (K M : Type*) : ReconstructedGraph K M where
  vertices := ∅
  manifestKeys := ∅
  manifests := fun _ => none
  edges := ∅

/-- Single loop iteration of the reconstruction algorithm (`main.tex:790-796`):
inserts `ev.arId` into $V$, stores `ev.manifest` in $\mathcal{M}[\kappa_j]$, and if
`ev.parent ≠ 0` inserts the directed edge `(ev.parent, ev.arId)` into $E$. -/
def reconstructStep {K M : Type*} [DecidableEq K] [Zero K]
    (G : ReconstructedGraph K M) (ev : AppendedEvent K M) : ReconstructedGraph K M where
  vertices := insert ev.arId G.vertices
  manifestKeys := insert ev.arId G.manifestKeys
  manifests := Function.update G.manifests ev.arId (some ev.manifest)
  edges := if ev.parent = 0 then G.edges else insert (ev.parent, ev.arId) G.edges

/-- Complete single-pass off-chain reconstruction algorithm over an event log $\mathcal{S}$
(`main.tex:789-797`). -/
def reconstructLog {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) : ReconstructedGraph K M :=
  log.foldl reconstructStep (ReconstructedGraph.empty K M)

/-- The Mathlib `Digraph` induced by a `ReconstructedGraph` (parent $\to$ child adjacency). -/
def ReconstructedGraph.toDigraph {K M : Type*} (G : ReconstructedGraph K M) : Digraph K where
  Adj u v := (u, v) ∈ G.edges

/-- Adjacency in `G.toDigraph` is membership in `G.edges`. -/
@[simp]
theorem ReconstructedGraph.toDigraph_adj {K M : Type*} (G : ReconstructedGraph K M) (u v : K) :
    G.toDigraph.Adj u v ↔ (u, v) ∈ G.edges := by rfl

/-- The empty reconstructed graph has no edges. -/
@[simp]
theorem ReconstructedGraph.empty_edges (K M : Type*) :
    (ReconstructedGraph.empty K M).edges = ∅ := by rfl

/-- Reconstructing the empty event log yields the empty graph. -/
@[simp]
theorem reconstructLog_nil {K M : Type*} [DecidableEq K] [Zero K] :
    reconstructLog ([] : List (AppendedEvent K M)) = ReconstructedGraph.empty K M := by rfl

/-- Reconstructing `log ++ [ev]` applies one `reconstructStep` to `reconstructLog log`. -/
@[simp]
theorem reconstructLog_concat {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (ev : AppendedEvent K M) :
    reconstructLog (log ++ [ev]) = reconstructStep (reconstructLog log) ev := by
  simp [reconstructLog]

/-- Edge update rule for `reconstructStep`. -/
@[simp]
theorem reconstructStep_edges {K M : Type*} [DecidableEq K] [Zero K]
    (G : ReconstructedGraph K M) (ev : AppendedEvent K M) :
    (reconstructStep G ev).edges =
      if ev.parent = 0 then G.edges else insert (ev.parent, ev.arId) G.edges := by rfl

/-! ### Exact State Recovery and Structural Properties -/

private theorem foldl_reconstructStep_aux {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (R : PhdagRegistry K M) (G : ReconstructedGraph K M)
    (hvalid : ValidEventLogFrom R.nodes log)
    (hV : G.vertices = R.nodes)
    (hK : G.manifestKeys = R.nodes)
    (hM : G.manifests = R.manifests)
    (hE : ∀ u v, (u, v) ∈ G.edges ↔ v ∈ R.nodes ∧ R.parents v = some u) :
    let R' := log.foldl PhdagRegistry.applyEvent R
    let G' := log.foldl reconstructStep G
    G'.vertices = R'.nodes ∧
    G'.manifestKeys = R'.nodes ∧
    G'.manifests = R'.manifests ∧
    (∀ u v, (u, v) ∈ G'.edges ↔ v ∈ R'.nodes ∧ R'.parents v = some u) ∧
    R'.nodes.card = R.nodes.card + log.length := by
  induction log generalizing R G with
  | nil =>
      refine ⟨hV, hK, hM, hE, by simp⟩
  | cons ev rest ih =>
      cases hvalid with
      | cons hne hfresh hpar hrest =>
          have hV' : (reconstructStep G ev).vertices = (R.applyEvent ev).nodes := by
            simp [reconstructStep, PhdagRegistry.applyEvent, hV]
          have hK' : (reconstructStep G ev).manifestKeys = (R.applyEvent ev).nodes := by
            simp [reconstructStep, PhdagRegistry.applyEvent, hK]
          have hM' : (reconstructStep G ev).manifests = (R.applyEvent ev).manifests := by
            simp [reconstructStep, PhdagRegistry.applyEvent, hM]
          have hE' : ∀ u v, (u, v) ∈ (reconstructStep G ev).edges ↔
              v ∈ (R.applyEvent ev).nodes ∧ (R.applyEvent ev).parents v = some u := by
            intro u v
            simp only [reconstructStep, PhdagRegistry.applyEvent, Finset.mem_insert,
              Function.update_apply]
            by_cases hveq : v = ev.arId
            · subst hveq
              by_cases hpeq : ev.parent = 0
              · simp only [hpeq, ↓reduceIte, true_or, true_and, reduceCtorEq, iff_false]
                intro huv
                exact hfresh ((hE u ev.arId).mp huv).1
              · simp only [hpeq, ↓reduceIte, Finset.mem_insert, Prod.mk.injEq, and_true, true_or,
                  true_and, Option.some.injEq]
                constructor
                · rintro (h | huv)
                  · exact h.symm
                  · exact (hfresh ((hE u ev.arId).mp huv).1).elim
                · intro hu
                  exact Or.inl hu.symm
            · by_cases hpeq : ev.parent = 0
              · simp only [hpeq, ↓reduceIte, hveq, false_or]
                exact hE u v
              · simp only [hpeq, ↓reduceIte, Finset.mem_insert, Prod.mk.injEq, hveq, and_false,
                  false_or]
                exact hE u v
          have hrec := ih (R.applyEvent ev) (reconstructStep G ev) hrest hV' hK' hM' hE'
          rcases hrec with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, h2, h3, h4, ?_⟩
          simp only [List.foldl_cons, List.length_cons]
          have hcard : (R.applyEvent ev).nodes.card = R.nodes.card + 1 := by
            simp [PhdagRegistry.applyEvent, Finset.card_insert_of_notMem hfresh]
          omega

/-- **Proposition 2 (Exact state recovery & cardinality `m = |V|`, `prop:reconstruct`,
`main.tex:779-799`)**: running `reconstructLog` on any valid event log recovers the exact vertex
set, manifest map, manifest key domain, and parent $\to$ child edge set of the on-chain registry,
with $|V| = |\mathcal{S}|$. -/
theorem reconstruct_exact_recovery {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (hvalid : ValidEventLog log) :
    let R := PhdagRegistry.ofLog log
    let G := reconstructLog log
    G.vertices = R.nodes ∧
    G.manifestKeys = R.nodes ∧
    G.manifests = R.manifests ∧
    (∀ u v, (u, v) ∈ G.edges ↔ v ∈ R.nodes ∧ R.parents v = some u) ∧
    G.vertices.card = log.length := by
  have h := foldl_reconstructStep_aux log (PhdagRegistry.empty K M) (ReconstructedGraph.empty K M)
    hvalid rfl rfl rfl (by intro u v; simp [ReconstructedGraph.empty, PhdagRegistry.empty])
  rcases h with ⟨hV, hK, hM, hE, hcard⟩
  refine ⟨hV, hK, hM, hE, ?_⟩
  simp only [reconstructLog] at hV hcard ⊢
  rw [hV, hcard]
  simp [PhdagRegistry.empty]

/-- Every vertex appearing as an endpoint of an edge in `reconstructLog` is registered, and its
parent was registered strictly earlier. -/
private theorem foldl_reconstructStep_rank {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (seen : Finset K) (G : ReconstructedGraph K M)
    (hvalid : ValidEventLogFrom seen log)
    (base : ℕ) (rank : K → ℕ)
    (hseen : ∀ x ∈ seen, rank x < base)
    (hGsub : ∀ u v, (u, v) ∈ G.edges → u ∈ seen ∧ v ∈ seen)
    (hGord : ∀ u v, (u, v) ∈ G.edges → rank u < rank v) :
    ∃ rank' : K → ℕ,
      ∀ u v, (u, v) ∈ (log.foldl reconstructStep G).edges → rank' u < rank' v := by
  induction log generalizing seen G base rank with
  | nil =>
      exact ⟨rank, hGord⟩
  | cons ev rest ih =>
      cases hvalid with
      | cons hne hfresh hpar hrest =>
          let rank₁ : K → ℕ := Function.update rank ev.arId base
          have hagree : ∀ x ∈ seen, rank₁ x = rank x := by
            intro x hx
            have hne' : x ≠ ev.arId := fun h => hfresh (h ▸ hx)
            simp [rank₁, Function.update_of_ne hne']
          have hseen₁ : ∀ x ∈ insert ev.arId seen, rank₁ x < base + 1 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · simp [rank₁]
            · rw [hagree x hx]
              exact Nat.lt_succ_of_lt (hseen x hx)
          have hGsub₁ : ∀ u v, (u, v) ∈ (reconstructStep G ev).edges →
              u ∈ insert ev.arId seen ∧ v ∈ insert ev.arId seen := by
            intro u v huv
            simp only [reconstructStep] at huv
            split_ifs at huv with hpeq
            · have ⟨hu, hv⟩ := hGsub u v huv
              exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
            · rcases Finset.mem_insert.mp huv with heq | huv
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                have hp : ev.parent ∈ seen := hpar.resolve_left hpeq
                exact ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_self _ _⟩
              · have ⟨hu, hv⟩ := hGsub u v huv
                exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
          have hGord₁ : ∀ u v, (u, v) ∈ (reconstructStep G ev).edges → rank₁ u < rank₁ v := by
            intro u v huv
            simp only [reconstructStep] at huv
            split_ifs at huv with hpeq
            · have ⟨hu, hv⟩ := hGsub u v huv
              rw [hagree u hu, hagree v hv]
              exact hGord u v huv
            · rcases Finset.mem_insert.mp huv with heq | huv
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                have hp : ev.parent ∈ seen := hpar.resolve_left hpeq
                rw [hagree ev.parent hp]
                simpa [rank₁] using hseen ev.parent hp
              · have ⟨hu, hv⟩ := hGsub u v huv
                rw [hagree u hu, hagree v hv]
                exact hGord u v huv
          exact ih (insert ev.arId seen) (reconstructStep G ev) hrest (base + 1) rank₁
            hseen₁ hGsub₁ hGord₁

/-- **Proposition 2 (Acyclicity of the reconstructed DAG, `prop:reconstruct`, `main.tex:750-755`)**:
the directed parent $\to$ child graph reconstructed from any valid PHDAG event log is acyclic
(`Cslib`'s `Relation.Acyclic`, i.e., contains no directed cycle). -/
theorem reconstruct_acyclic {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (hvalid : ValidEventLog log) :
    Relation.Acyclic (reconstructLog log).toDigraph.Adj := by
  obtain ⟨rank, hrank⟩ := foldl_reconstructStep_rank log ∅ (ReconstructedGraph.empty K M) hvalid 0
    (fun _ => 0) (by simp) (by simp [ReconstructedGraph.empty]) (by simp [ReconstructedGraph.empty])
  have htrans : ∀ {u v : K},
      Relation.TransGen (reconstructLog log).toDigraph.Adj u v → rank u < rank v := by
    intro u v h
    induction h with
    | single huv => exact hrank _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hrank _ _ hbc)
  exact ⟨fun v hcyc => lt_irrefl (rank v) (htrans hcyc)⟩

/-- **Proposition 2 (Edge-count bound $|E| \le |V|$, `prop:reconstruct`, `main.tex:814-816`)**:
since every node has at most one parent reference, the reconstructed edge set has cardinality at
most the number of vertices. -/
theorem reconstruct_card_edges_le {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (hvalid : ValidEventLog log) :
    (reconstructLog log).edges.card ≤ (reconstructLog log).vertices.card := by
  obtain ⟨hV, _, _, hE, _⟩ := reconstruct_exact_recovery log hvalid
  have himg : (reconstructLog log).edges.image Prod.snd ⊆ (reconstructLog log).vertices := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨u, v'⟩, huv, rfl⟩
    rw [hV]
    exact ((hE u v').mp huv).1
  have hinj : Set.InjOn Prod.snd ((reconstructLog log).edges : Set (K × K)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
    dsimp only at hv
    subst hv
    have hp₁ := ((hE u₁ v₁).mp h₁).2
    have hp₂ := ((hE u₂ v₁).mp h₂).2
    rw [hp₁] at hp₂
    exact Prod.ext (Option.some.inj hp₂) rfl
  calc
    (reconstructLog log).edges.card
        = ((reconstructLog log).edges.image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
    _ ≤ (reconstructLog log).vertices.card := Finset.card_le_card himg

/-! ### Time and Space Complexity of Reconstruction (`main.tex:801-822`) -/

/-- Constant per-operation time cost parameters for the off-chain reconstruction loop
(`main.tex:801-810`): RPC fetch cost per event plus per-iteration costs $c_V, c_M, c_E$. -/
@[ext]
structure ReconstructCostParams where
  /-- Per-event JSON-RPC transfer overhead. -/
  rpcPerEvent : ℕ
  /-- Vertex insertion cost $c_V$. -/
  vertexInsert : ℕ
  /-- Amortized hash-map insertion cost $c_M$. -/
  mapInsert : ℕ
  /-- Conditional parent check and edge insertion cost $c_E$. -/
  edgeInsert : ℕ
  deriving DecidableEq, Repr

/-- Exact step-by-step time cost $T(\mathcal{S})$ of fetching and executing `reconstructLog` on
event log $\mathcal{S}$ (`main.tex:801-810`). -/
def reconstructTime {K M : Type*} [DecidableEq K] [Zero K]
    (cfg : ReconstructCostParams) (log : List (AppendedEvent K M)) : ℕ :=
  (log.map fun ev =>
    cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert +
      if ev.parent = 0 then 0 else cfg.edgeInsert).sum

/-- Total memory footprint $S(\mathcal{S}) = |V| + |\mathrm{dom}(\mathcal{M})| + |E|$ of the
reconstructed graph and manifest map (`main.tex:812-819`). -/
def reconstructSpace {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) : ℕ :=
  let G := reconstructLog log
  G.vertices.card + G.manifestKeys.card + G.edges.card

private theorem reconstructTime_le_length {K M : Type*} [DecidableEq K] [Zero K]
    (cfg : ReconstructCostParams) (log : List (AppendedEvent K M)) :
    reconstructTime cfg log ≤
      (cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert + cfg.edgeInsert) * log.length := by
  unfold reconstructTime
  induction log with
  | nil => simp
  | cons ev rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hstep : cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert +
          (if ev.parent = 0 then 0 else cfg.edgeInsert) ≤
          cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert + cfg.edgeInsert := by
        split_ifs <;> omega
      linarith

/-- **Proposition 2 (Linear time bound, `prop:reconstruct`, `main.tex:801-810`)**:
$T(\mathcal{S}) \le (c_{\mathrm{RPC}} + c_V + c_M + c_E) \cdot |V|$. -/
theorem reconstruct_time_le {K M : Type*} [DecidableEq K] [Zero K]
    (cfg : ReconstructCostParams) (log : List (AppendedEvent K M))
    (hvalid : ValidEventLog log) :
    reconstructTime cfg log ≤
      (cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert + cfg.edgeInsert) *
        (reconstructLog log).vertices.card := by
  rw [(reconstruct_exact_recovery log hvalid).2.2.2.2]
  exact reconstructTime_le_length cfg log

/-- **Proposition 2 (Exact space formula and linear bound, `prop:reconstruct`,
`main.tex:812-819`)**: $S(|V|) = |V| + |V| + |E| \le 3 |V|$. -/
theorem reconstruct_space_le {K M : Type*} [DecidableEq K] [Zero K]
    (log : List (AppendedEvent K M)) (hvalid : ValidEventLog log) :
    reconstructSpace log =
      2 * (reconstructLog log).vertices.card + (reconstructLog log).edges.card ∧
    reconstructSpace log ≤ 3 * (reconstructLog log).vertices.card := by
  obtain ⟨hV, hK, _, _, _⟩ := reconstruct_exact_recovery log hvalid
  have hE : (reconstructLog log).edges.card ≤ (reconstructLog log).vertices.card :=
    reconstruct_card_edges_le log hvalid
  have hmk : (reconstructLog log).manifestKeys.card = (reconstructLog log).vertices.card := by
    rw [hK, hV]
  unfold reconstructSpace
  dsimp only
  rw [hmk]
  constructor <;> omega

/-- Bundled valid event log used for `Cslib.CostIsBigO` complexity statements. -/
abbrev ValidLog (K M : Type*) [DecidableEq K] [Zero K] : Type _ :=
  { log : List (AppendedEvent K M) // ValidEventLog log }

/-- **Proposition 2 ($O(|V|)$ time complexity via `Cslib.CostIsBigO`, `prop:reconstruct`,
`main.tex:752`, `809`)**. -/
theorem reconstruct_time_costIsBigO {K M : Type*} [DecidableEq K] [Zero K]
    (cfg : ReconstructCostParams) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun w : ValidLog K M => (reconstructLog w.val).vertices.card)
      (fun w : ValidLog K M => reconstructTime cfg w.val) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0
    (cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert + cfg.edgeInsert) ?_
  intro w
  simpa using reconstruct_time_le cfg w.val w.property

/-- **Proposition 2 ($O(|V|)$ space complexity via `Cslib.CostIsBigO`, `prop:reconstruct`,
`main.tex:752`, `818`)**. -/
theorem reconstruct_space_costIsBigO {K M : Type*} [DecidableEq K] [Zero K] :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun w : ValidLog K M => (reconstructLog w.val).vertices.card)
      (fun w : ValidLog K M => reconstructSpace w.val) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 3 ?_
  intro w
  simpa using (reconstruct_space_le w.val w.property).2

/-- **Proposition 2 ($O(|V|)$ Trustless Reconstruction — combined headline statement,
`prop:reconstruct`, `main.tex:746-822`)**:
for any valid PHDAG event log, `reconstructLog` recovers the exact on-chain vertices, manifests,
and parent $\to$ child edges, yields an acyclic `Digraph`, satisfies $|E| \le |V|$, runs in
time $O(|V|)$, and uses space $S(|V|) \le 3 |V| = O(|V|)$. -/
theorem prop_reconstruct {K M : Type*} [DecidableEq K] [Zero K]
    (cfg : ReconstructCostParams) (log : List (AppendedEvent K M)) (hvalid : ValidEventLog log) :
    let R := PhdagRegistry.ofLog log
    let G := reconstructLog log
    G.vertices = R.nodes ∧
    G.manifests = R.manifests ∧
    (∀ u v, (u, v) ∈ G.edges ↔ v ∈ R.nodes ∧ R.parents v = some u) ∧
    Relation.Acyclic G.toDigraph.Adj ∧
    G.edges.card ≤ G.vertices.card ∧
    reconstructTime cfg log ≤
      (cfg.rpcPerEvent + cfg.vertexInsert + cfg.mapInsert + cfg.edgeInsert) * G.vertices.card ∧
    reconstructSpace log ≤ 3 * G.vertices.card := by
  obtain ⟨hV, _, hM, hE, _⟩ := reconstruct_exact_recovery log hvalid
  exact ⟨hV, hM, hE, reconstruct_acyclic log hvalid, reconstruct_card_edges_le log hvalid,
    reconstruct_time_le cfg log hvalid, (reconstruct_space_le log hvalid).2⟩

/-- Unconditional non-degenerate 4-node branching DAG witness for Proposition 2:
root `1`, two children `2` and `3` of `1`, and grandchild `4` of `2`, establishing joint
satisfiability of `ValidEventLog` with `|V| = 4`, `|E| = 3`, acyclicity, and space `11 ≤ 12`. -/
theorem reconstruct_nonvacuity_witness :
    ∃ log : List (AppendedEvent ℕ ℕ),
      ValidEventLog log ∧
      (reconstructLog log).vertices.card = 4 ∧
      (reconstructLog log).edges.card = 3 ∧
      (1, 2) ∈ (reconstructLog log).edges ∧
      (1, 3) ∈ (reconstructLog log).edges ∧
      (2, 4) ∈ (reconstructLog log).edges ∧
      Relation.Acyclic (reconstructLog log).toDigraph.Adj ∧
      reconstructSpace log = 11 := by
  let log : List (AppendedEvent ℕ ℕ) :=
    [ ⟨1, 101, 0⟩, ⟨2, 102, 1⟩, ⟨3, 103, 1⟩, ⟨4, 104, 2⟩ ]
  have hvalid : ValidEventLog log := by
    refine ValidEventLogFrom.cons (by decide) (by decide) (Or.inl rfl) ?_
    refine ValidEventLogFrom.cons (by decide) (by decide) (Or.inr (by decide)) ?_
    refine ValidEventLogFrom.cons (by decide) (by decide) (Or.inr (by decide)) ?_
    refine ValidEventLogFrom.cons (by decide) (by decide) (Or.inr (by decide)) ?_
    exact ValidEventLogFrom.nil _
  refine ⟨log, hvalid, ?_, ?_, ?_, ?_, ?_, reconstruct_acyclic log hvalid, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Papers.arxiv_2606_09593

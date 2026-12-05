module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Formal Model for Malicious Online Bipartite Matching with Recourse

This module formalizes Section 2 (`sec:preliminaries`) of Baligács, Bosek, Putra, Sokołowski,
and Zych-Pawlewicz (`arXiv:2608.22524`): bipartite client-server graphs, matchings, alternating
and augmenting paths, the Malicious Online Bipartite Matching with Recourse problem, and the
Shortest Augmenting Path (`SAP`) algorithm together with its optimality in the malicious model.

## Main definitions

- `BipartiteGraph`: a bipartite graph on server set `S` and client set `C`, with coercion
  `toSimpleGraph` to `SimpleGraph (S ⊕ C)` and client restriction `restrictClients`.
- `IsMatching`, `IsMaxMatching`, `IsPerfectMatching`: bipartite matchings and maximality.
- `IsAugmentingPath`, `augmentAlongPath`: simple alternating paths from an unmatched client
  to an unmatched server, and symmetric-difference augmentation.
- `MaliciousInstance`, `ValidExecution`, `MaliciousAlgorithm`: the malicious online bipartite
  matching with recourse model and total recourse objective.
- `sapAlgorithm`: the Shortest Augmenting Path (`SAP`) algorithm.

## Main results

- `exists_isAugmentingPath_of_card_lt`: Berge-style characterization for a single client
  arrival, extracting an augmenting path inside the symmetric difference `M ⊕ M'`.
- `sapAlgorithm_optimal`: `SAP` minimizes step and total recourse among all valid executions
  (and hence all algorithms) on every instance of malicious online bipartite matching.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset

/-! ### Bipartite graphs and matchings -/

/-- A bipartite graph with server side `S`, client side `C`, and adjacency predicate `adj`. -/
@[ext]
structure BipartiteGraph (S C : Type*) where
  /-- Adjacency relation between a server `s : S` and a client `c : C`. -/
  adj : S → C → Prop

/-- View a bipartite graph on `(S, C)` as a `SimpleGraph` on the disjoint union `S ⊕ C`. -/
def BipartiteGraph.toSimpleGraph {S C : Type*} (B : BipartiteGraph S C) :
    SimpleGraph (S ⊕ C) where
  Adj u v := match u, v with
    | .inl s, .inr c => B.adj s c
    | .inr c, .inl s => B.adj s c
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp]
theorem BipartiteGraph.toSimpleGraph_adj_inl_inr {S C : Type*} (B : BipartiteGraph S C)
    (s : S) (c : C) : B.toSimpleGraph.Adj (.inl s) (.inr c) ↔ B.adj s c :=
  Iff.rfl

@[simp]
theorem BipartiteGraph.toSimpleGraph_adj_inr_inl {S C : Type*} (B : BipartiteGraph S C)
    (c : C) (s : S) : B.toSimpleGraph.Adj (.inr c) (.inl s) ↔ B.adj s c :=
  Iff.rfl

@[simp]
theorem BipartiteGraph.toSimpleGraph_adj_inl_inl {S C : Type*} (B : BipartiteGraph S C)
    (s₁ s₂ : S) : ¬ B.toSimpleGraph.Adj (.inl s₁) (.inl s₂) :=
  id

@[simp]
theorem BipartiteGraph.toSimpleGraph_adj_inr_inr {S C : Type*} (B : BipartiteGraph S C)
    (c₁ c₂ : C) : ¬ B.toSimpleGraph.Adj (.inr c₁) (.inr c₂) :=
  id

/-- Restrict a bipartite graph `B` to edges incident to clients in `A ⊆ C`. -/
def BipartiteGraph.restrictClients {S C : Type*} (B : BipartiteGraph S C) (A : Set C) :
    BipartiteGraph S C where
  adj s c := c ∈ A ∧ B.adj s c

@[simp]
theorem BipartiteGraph.restrictClients_adj {S C : Type*} (B : BipartiteGraph S C)
    (A : Set C) (s : S) (c : C) :
    (B.restrictClients A).adj s c ↔ c ∈ A ∧ B.adj s c :=
  Iff.rfl

theorem BipartiteGraph.restrictClients_restrictClients {S C : Type*} (B : BipartiteGraph S C)
    (A₁ A₂ : Set C) :
    (B.restrictClients A₁).restrictClients A₂ = B.restrictClients (A₂ ∩ A₁) := by
  ext s c
  simp only [restrictClients_adj, Set.mem_inter_iff, and_assoc]

/-- The finite set of servers matched by `M`. -/
def matchedServers {S C : Type*} [DecidableEq S] (M : Finset (S × C)) : Finset S :=
  M.image Prod.fst

/-- The finite set of clients matched by `M`. -/
def matchedClients {S C : Type*} [DecidableEq C] (M : Finset (S × C)) : Finset C :=
  M.image Prod.snd

theorem mem_matchedServers {S C : Type*} [DecidableEq S] {M : Finset (S × C)} {s : S} :
    s ∈ matchedServers M ↔ ∃ c, (s, c) ∈ M := by
  simp [matchedServers]

theorem mem_matchedClients {S C : Type*} [DecidableEq C] {M : Finset (S × C)} {c : C} :
    c ∈ matchedClients M ↔ ∃ s, (s, c) ∈ M := by
  simp [matchedClients]

@[simp]
theorem matchedServers_empty {S C : Type*} [DecidableEq S] :
    matchedServers (∅ : Finset (S × C)) = ∅ := by
  simp [matchedServers]

@[simp]
theorem matchedClients_empty {S C : Type*} [DecidableEq C] :
    matchedClients (∅ : Finset (S × C)) = ∅ := by
  simp [matchedClients]

/-- `M` is a matching in the bipartite graph `B`: every pair is an edge of `B`, and no two
distinct pairs share a server or a client. -/
def IsMatching {S C : Type*} (B : BipartiteGraph S C) (M : Finset (S × C)) : Prop :=
  (∀ e ∈ M, B.adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)

theorem IsMatching.mk {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hadj : ∀ e ∈ M, B.adj e.1 e.2)
    (hsrv : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2)
    (hcli : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1) : IsMatching B M :=
  ⟨hadj, hsrv, hcli⟩

theorem IsMatching.empty {S C : Type*} (B : BipartiteGraph S C) : IsMatching B ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem IsMatching.adj_of_mem {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {s : S} {c : C} (h : (s, c) ∈ M) : B.adj s c :=
  hM.1 (s, c) h

theorem IsMatching.adj_of_mem_pair {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {e : S × C} (h : e ∈ M) : B.adj e.1 e.2 :=
  hM.1 e h

theorem IsMatching.eq_right_of_fst_eq {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {e₁ e₂ : S × C} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (hfst : e₁.1 = e₂.1) :
    e₁.2 = e₂.2 :=
  hM.2.1 e₁ h₁ e₂ h₂ hfst

theorem IsMatching.eq_left_of_snd_eq {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {e₁ e₂ : S × C} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (hsnd : e₁.2 = e₂.2) :
    e₁.1 = e₂.1 :=
  hM.2.2 e₁ h₁ e₂ h₂ hsnd

theorem IsMatching.eq_right {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {s : S} {c₁ c₂ : C} (h₁ : (s, c₁) ∈ M) (h₂ : (s, c₂) ∈ M) :
    c₁ = c₂ :=
  hM.2.1 (s, c₁) h₁ (s, c₂) h₂ rfl

theorem IsMatching.eq_left {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) {s₁ s₂ : S} {c : C} (h₁ : (s₁, c) ∈ M) (h₂ : (s₂, c) ∈ M) :
    s₁ = s₂ :=
  hM.2.2 (s₁, c) h₁ (s₂, c) h₂ rfl

theorem IsMatching.mono {S C : Type*} {B₁ B₂ : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B₁ M) (hB : ∀ s c, B₁.adj s c → B₂.adj s c) : IsMatching B₂ M :=
  ⟨fun e he ↦ hB e.1 e.2 (hM.1 e he), hM.2.1, hM.2.2⟩

theorem IsMatching.subset {S C : Type*} {B : BipartiteGraph S C} {M₁ M₂ : Finset (S × C)}
    (hM₂ : IsMatching B M₂) (hsub : M₁ ⊆ M₂) : IsMatching B M₁ :=
  ⟨fun e he ↦ hM₂.1 e (hsub he),
   fun e₁ h₁ e₂ h₂ ↦ hM₂.2.1 e₁ (hsub h₁) e₂ (hsub h₂),
   fun e₁ h₁ e₂ h₂ ↦ hM₂.2.2 e₁ (hsub h₁) e₂ (hsub h₂)⟩

theorem IsMatching.card_matchedServers {S C : Type*} [DecidableEq S]
    {B : BipartiteGraph S C} {M : Finset (S × C)} (hM : IsMatching B M) :
    (matchedServers M).card = M.card := by
  apply Finset.card_image_of_injOn
  intro e₁ h₁ e₂ h₂ hfst
  exact Prod.ext hfst (hM.2.1 e₁ h₁ e₂ h₂ hfst)

theorem IsMatching.card_matchedClients {S C : Type*} [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} (hM : IsMatching B M) :
    (matchedClients M).card = M.card := by
  apply Finset.card_image_of_injOn
  intro e₁ h₁ e₂ h₂ hsnd
  exact Prod.ext (hM.2.2 e₁ h₁ e₂ h₂ hsnd) hsnd

theorem IsMatching.card_le_card_servers {S C : Type*} [Fintype S]
    {B : BipartiteGraph S C} {M : Finset (S × C)} (hM : IsMatching B M) :
    M.card ≤ Fintype.card S := by
  classical
  rw [← hM.card_matchedServers]
  exact Finset.card_le_univ _

theorem IsMatching.card_le_card_clients {S C : Type*} [Fintype C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} (hM : IsMatching B M) :
    M.card ≤ Fintype.card C := by
  classical
  rw [← hM.card_matchedClients]
  exact Finset.card_le_univ _

/-- `M` is a maximum-cardinality matching in `B`. -/
def IsMaxMatching {S C : Type*} (B : BipartiteGraph S C) (M : Finset (S × C)) : Prop :=
  IsMatching B M ∧ ∀ M', IsMatching B M' → M'.card ≤ M.card

theorem IsMaxMatching.mk {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) (hmax : ∀ M', IsMatching B M' → M'.card ≤ M.card) :
    IsMaxMatching B M :=
  ⟨hM, hmax⟩

theorem IsMaxMatching.isMatching {S C : Type*} {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMaxMatching B M) : IsMatching B M :=
  hM.1

theorem IsMaxMatching.card_le {S C : Type*} {B : BipartiteGraph S C} {M M' : Finset (S × C)}
    (hM : IsMaxMatching B M) (hM' : IsMatching B M') : M'.card ≤ M.card :=
  hM.2 M' hM'

/-- `M` is a perfect matching in `B`: a matching covering all servers and all clients. -/
def IsPerfectMatching {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (B : BipartiteGraph S C) (M : Finset (S × C)) : Prop :=
  IsMatching B M ∧ matchedServers M = Finset.univ ∧ matchedClients M = Finset.univ

theorem IsPerfectMatching.mk {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsMatching B M) (hS : matchedServers M = Finset.univ)
    (hC : matchedClients M = Finset.univ) : IsPerfectMatching B M :=
  ⟨hM, hS, hC⟩

theorem IsPerfectMatching.isMatching {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsPerfectMatching B M) : IsMatching B M :=
  hM.1

theorem IsPerfectMatching.matchedServers_eq {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsPerfectMatching B M) : matchedServers M = Finset.univ :=
  hM.2.1

theorem IsPerfectMatching.matchedClients_eq {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B : BipartiteGraph S C} {M : Finset (S × C)}
    (hM : IsPerfectMatching B M) : matchedClients M = Finset.univ :=
  hM.2.2

theorem IsMatching.isMaxMatching_of_card_eq_clients {S C : Type*} [DecidableEq C]
    {B : BipartiteGraph S C} {A : Finset C} {M : Finset (S × C)}
    (hM : IsMatching (B.restrictClients (A : Set C)) M)
    (hcov : ∀ c ∈ A, c ∈ matchedClients M) :
    IsMaxMatching (B.restrictClients (A : Set C)) M := by
  refine ⟨hM, fun M' hM' ↦ ?_⟩
  rw [← hM.card_matchedClients, ← hM'.card_matchedClients]
  apply Finset.card_le_card
  intro c hc
  rcases mem_matchedClients.mp hc with ⟨s, hs⟩
  exact hcov c (hM'.adj_of_mem hs).1

theorem exists_isMaxMatching {S C : Type*} [Finite S] [Finite C]
    (B : BipartiteGraph S C) : ∃ M : Finset (S × C), IsMaxMatching B M := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype C := Fintype.ofFinite C
  let s : Finset (Finset (S × C)) := Finset.univ.filter (IsMatching B)
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsMatching.empty B⟩⟩
  obtain ⟨M, hMs, hmax⟩ := Finset.exists_max_image s Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hMs).2, fun M' hM' ↦ ?_⟩
  exact hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)

theorem IsMaxMatching.card_le_succ_insert {S C : Type*}
    {B : BipartiteGraph S C} {A : Set C} {c : C} {M M' : Finset (S × C)}
    (hM : IsMaxMatching (B.restrictClients A) M)
    (hM' : IsMatching (B.restrictClients (insert c A)) M') :
    M'.card ≤ M.card + 1 := by
  classical
  let M_c := M'.filter (fun e ↦ e.2 = c)
  let M_rest := M'.filter (fun e ↦ e.2 ≠ c)
  have hdisj : Disjoint M_rest M_c :=
    Finset.disjoint_filter.mpr (fun _ _ hne heq ↦ hne heq)
  have hunion : M_rest ∪ M_c = M' := by
    ext e
    simp only [M_rest, M_c, mem_union, mem_filter]
    tauto
  have hrest_match : IsMatching (B.restrictClients A) M_rest := by
    refine ⟨fun e he ↦ ?_,
      fun e₁ h₁ e₂ h₂ ↦ hM'.2.1 e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1,
      fun e₁ h₁ e₂ h₂ ↦ hM'.2.2 e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1⟩
    rcases mem_filter.mp he with ⟨heM', hne⟩
    rcases hM'.1 e heM' with ⟨hmem, hadj⟩
    exact ⟨(Set.mem_insert_iff.mp hmem).resolve_left hne, hadj⟩
  have hrest_le : M_rest.card ≤ M.card := hM.2 M_rest hrest_match
  have hc_le : M_c.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rcases mem_filter.mp h₁ with ⟨h₁M', h₁c⟩
    rcases mem_filter.mp h₂ with ⟨h₂M', h₂c⟩
    have hsnd : e₁.2 = e₂.2 := h₁c.trans h₂c.symm
    exact Prod.ext (hM'.2.2 e₁ h₁M' e₂ h₂M' hsnd) hsnd
  have hcard : M'.card = M_rest.card + M_c.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

theorem IsPerfectMatching.isMaxMatching_restrict_covers {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B : BipartiteGraph S C} {P : Finset (S × C)}
    (hP : IsPerfectMatching B P) (A : Finset C) {M : Finset (S × C)}
    (hM : IsMaxMatching (B.restrictClients (A : Set C)) M) :
    matchedClients M = A ∧ M.card = A.card := by
  let PA : Finset (S × C) := P.filter (fun e ↦ e.2 ∈ A)
  have hPA_match : IsMatching (B.restrictClients (A : Set C)) PA := by
    refine ⟨fun e he ↦ ?_,
      fun e₁ h₁ e₂ h₂ ↦ hP.1.2.1 e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1,
      fun e₁ h₁ e₂ h₂ ↦ hP.1.2.2 e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1⟩
    rcases mem_filter.mp he with ⟨heP, heA⟩
    exact ⟨heA, hP.1.1 e heP⟩
  have hPA_clients : matchedClients PA = A := by
    ext c
    simp only [mem_matchedClients, PA, mem_filter]
    constructor
    · rintro ⟨s, _, hcA⟩; exact hcA
    · intro hcA
      have hc : c ∈ matchedClients P := by rw [hP.2.2]; exact mem_univ c
      rcases mem_matchedClients.mp hc with ⟨s, hs⟩
      exact ⟨s, hs, hcA⟩
  have hsub : matchedClients M ⊆ A := by
    intro c hc
    rcases mem_matchedClients.mp hc with ⟨s, hs⟩
    exact (hM.1.adj_of_mem hs).1
  have hcard_ge : A.card ≤ (matchedClients M).card := by
    rw [hM.1.card_matchedClients, ← hPA_clients, hPA_match.card_matchedClients]
    exact hM.2 PA hPA_match
  have heq : matchedClients M = A := Finset.eq_of_subset_of_card_le hsub hcard_ge
  exact ⟨heq, by rw [← hM.1.card_matchedClients, heq]⟩

/-! ### Augmenting paths and symmetric-difference augmentation -/

/-- The matching edges traversed between consecutive non-matching edges of an alternating path. -/
def matchingEdges {S C : Type*} (p : List (S × C)) : List (S × C) :=
  p.zipWith (fun a b ↦ (a.1, b.2)) p.tail

/-- The set of all edges (both non-matching and matching) of an augmenting path `p`. -/
def pathEdges {S C : Type*} [DecidableEq S] [DecidableEq C] (p : List (S × C)) :
    Finset (S × C) :=
  p.toFinset ∪ (matchingEdges p).toFinset

/-- The number of edges in an augmenting path represented by its `p.length` non-matching edges. -/
def pathEdgeLength {S C : Type*} (p : List (S × C)) : ℕ :=
  2 * p.length - 1

theorem pathEdgeLength_eq {S C : Type*} (p : List (S × C)) :
    pathEdgeLength p = 2 * p.length - 1 := by
  simp [pathEdgeLength]

/-- Augment matching `M` by taking the symmetric difference with all edges of path `p`. -/
def augmentAlongPath {S C : Type*} [DecidableEq S] [DecidableEq C]
    (M : Finset (S × C)) (p : List (S × C)) : Finset (S × C) :=
  symmDiff M (pathEdges p)

/-- A simple augmenting path in `B` with respect to matching `M`, starting at client `c₀`
and ending at an unmatched server. It is represented by its nonempty list of non-matching
edges `[(s₀, c₀), (s₁, c₁), ..., (s_k, c_k)]` linked by matching edges `(s_j, c_{j+1}) ∈ M`. -/
structure IsAugmentingPath {S C : Type*} [DecidableEq S] [DecidableEq C]
    (B : BipartiteGraph S C) (M : Finset (S × C)) (c₀ : C) (p : List (S × C)) : Prop where
  /-- The path contains at least one non-matching edge. -/
  ne_nil : p ≠ []
  /-- The path begins at client `c₀`. -/
  head_client : (p.head ne_nil).2 = c₀
  /-- The starting client `c₀` is unmatched in `M`. -/
  head_unmatched : c₀ ∉ matchedClients M
  /-- The ending server is unmatched in `M`. -/
  last_unmatched : (p.getLast ne_nil).1 ∉ matchedServers M
  /-- Every non-matching step is an edge of `B`. -/
  adj : ∀ e ∈ p, B.adj e.1 e.2
  /-- Consecutive non-matching edges are linked by an edge of `M`. -/
  chain : p.IsChain (fun a b ↦ (a.1, b.2) ∈ M)
  /-- All visited servers are distinct. -/
  nodup_servers : (p.map Prod.fst).Nodup
  /-- All visited clients are distinct. -/
  nodup_clients : (p.map Prod.snd).Nodup

private theorem length_matchingEdges {S C : Type*} (p : List (S × C)) :
    (matchingEdges p).length = p.length - 1 := by
  cases p with
  | nil => simp [matchingEdges]
  | cons a t => simp [matchingEdges]

private theorem mem_matchingEdges_iff {S C : Type*} {p : List (S × C)} {e : S × C} :
    e ∈ matchingEdges p ↔
      ∃ i : ℕ, ∃ h : i + 1 < p.length,
        e = ((p[i]'(Nat.lt_of_succ_lt h)).1, (p[i + 1]'h).2) := by
  cases p with
  | nil => simp [matchingEdges]
  | cons a t =>
    rw [matchingEdges, List.tail_cons, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [List.length_zipWith, List.length_cons, Nat.min_eq_right (Nat.le_succ _)] at hi
      have h' : i + 1 < (a :: t).length := Nat.succ_lt_succ hi
      refine ⟨i, h', ?_⟩
      simp [List.getElem_zipWith]
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
      refine ⟨i, ?_, ?_⟩
      · simp [hi']
      · simp [List.getElem_zipWith]

private theorem map_fst_matchingEdges {S C : Type*} (p : List (S × C)) :
    (matchingEdges p).map Prod.fst = p.dropLast.map Prod.fst := by
  cases p with
  | nil => simp [matchingEdges]
  | cons a t =>
    induction t generalizing a with
    | nil => simp [matchingEdges]
    | cons b t' ih =>
      simp only [matchingEdges, List.tail_cons, List.zipWith_cons_cons, List.map_cons,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t')]
      exact congrArg (a.1 :: ·) (ih b)

private theorem map_snd_matchingEdges {S C : Type*} (p : List (S × C)) :
    (matchingEdges p).map Prod.snd = p.tail.map Prod.snd := by
  cases p with
  | nil => simp [matchingEdges]
  | cons a t =>
    induction t generalizing a with
    | nil => simp [matchingEdges]
    | cons b t' ih =>
      simp only [matchingEdges, List.tail_cons, List.zipWith_cons_cons, List.map_cons]
      exact congrArg (b.2 :: ·) (ih b)

private theorem matchingEdges_subset_M {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hp : IsAugmentingPath B M c₀ p) :
    ∀ e ∈ matchingEdges p, e ∈ M := by
  intro e he
  rw [mem_matchingEdges_iff] at he
  rcases he with ⟨i, hi, rfl⟩
  exact List.isChain_iff_getElem.mp hp.chain i hi

private theorem matchingEdges_nodup {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hp : IsAugmentingPath B M c₀ p) :
    (matchingEdges p).Nodup := by
  have hsub : (p.dropLast.map Prod.fst).Nodup :=
    hp.nodup_servers.sublist ((List.dropLast_prefix p).sublist.map Prod.fst)
  rw [← map_fst_matchingEdges p] at hsub
  exact List.Nodup.of_map Prod.fst hsub

private theorem nodup_getElem_eq {α : Type*} {l : List α} (hl : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hl
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hinj heq
  exact congrArg Fin.val hfin

private theorem path_disjoint_M {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    ∀ e ∈ p, e ∉ M := by
  intro e he heM
  rw [List.mem_iff_getElem] at he
  rcases he with ⟨i, hi, rfl⟩
  cases i with
  | zero =>
    have hhead : p[0] = p.head hp.ne_nil := (List.head_eq_getElem hp.ne_nil).symm
    have hc : (p[0]'hi).2 = c₀ := by rw [hhead, hp.head_client]
    apply hp.head_unmatched
    exact mem_matchedClients.mpr ⟨(p[0]'hi).1, hc ▸ heM⟩
  | succ j =>
    have hj : j + 1 < p.length := hi
    have hprev : ((p[j]'(Nat.lt_of_succ_lt hj)).1, (p[j + 1]'hj).2) ∈ M :=
      List.isChain_iff_getElem.mp hp.chain j hj
    have hseq : (p[j]'(Nat.lt_of_succ_lt hj)).1 = (p[j + 1]'hj).1 :=
      hM.eq_left hprev heM
    have hidx : j = j + 1 := nodup_getElem_eq hp.nodup_servers
      (by simp [Nat.lt_of_succ_lt hj]) (by simp [hj]) (by simpa using hseq)
    omega

private theorem path_nodup {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hp : IsAugmentingPath B M c₀ p) : p.Nodup :=
  List.Nodup.of_map Prod.fst hp.nodup_servers

theorem IsAugmentingPath.card_pathEdges {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    (pathEdges p).card = pathEdgeLength p := by
  have hdisj : Disjoint p.toFinset (matchingEdges p).toFinset := by
    rw [Finset.disjoint_left]
    intro e hep hem
    exact path_disjoint_M hM hp e (List.mem_toFinset.mp hep)
      (matchingEdges_subset_M hp e (List.mem_toFinset.mp hem))
  rw [pathEdges, Finset.card_union_of_disjoint hdisj,
    List.toFinset_card_of_nodup (path_nodup hp),
    List.toFinset_card_of_nodup (matchingEdges_nodup hp),
    length_matchingEdges, pathEdgeLength]
  have hpos : 1 ≤ p.length := List.length_pos_iff.mpr hp.ne_nil
  omega

theorem IsAugmentingPath.augment_eq_sdiff_union {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    augmentAlongPath M p = (M \ (matchingEdges p).toFinset) ∪ p.toFinset := by
  ext e
  simp only [augmentAlongPath, pathEdges, Finset.mem_symmDiff, Finset.mem_union,
    Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro (⟨heM, hnot⟩ | ⟨heP, hnotM⟩)
    · left; exact ⟨heM, fun hm ↦ hnot (Or.inr hm)⟩
    · rcases heP with hep | hem
      · right; exact hep
      · exact (hnotM (matchingEdges_subset_M hp e hem)).elim
  · rintro (⟨heM, hnotm⟩ | hep)
    · left; refine ⟨heM, ?_⟩
      rintro (hep | hem)
      · exact path_disjoint_M hM hp e hep heM
      · exact hnotm hem
    · right
      exact ⟨Or.inl hep, path_disjoint_M hM hp e hep⟩

theorem IsAugmentingPath.symmDiff_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    (M : Finset (S × C)) (p : List (S × C)) :
    symmDiff M (augmentAlongPath M p) = pathEdges p := by
  simp [augmentAlongPath]

theorem IsAugmentingPath.card_symmDiff_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    (symmDiff M (augmentAlongPath M p)).card = pathEdgeLength p := by
  rw [symmDiff_augment, hp.card_pathEdges hM]

private theorem mem_matchingEdges_fst_iff {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) {s : S} {c : C} (he : (s, c) ∈ M) :
    (s, c) ∈ matchingEdges p ↔ s ∈ p.map Prod.fst := by
  constructor
  · intro hm
    rw [mem_matchingEdges_iff] at hm
    rcases hm with ⟨i, hi, heq⟩
    simp only [Prod.mk.injEq] at heq
    rw [heq.1]
    exact List.mem_map.mpr ⟨p[i]'(Nat.lt_of_succ_lt hi), List.getElem_mem _, rfl⟩
  · intro hs
    rcases List.mem_map.mp hs with ⟨e, hep, rfl⟩
    rw [List.mem_iff_getElem] at hep
    rcases hep with ⟨i, hi, rfl⟩
    by_cases hlast : i + 1 < p.length
    · have hm : ((p[i]'hi).1, (p[i + 1]'hlast).2) ∈ M :=
        List.isChain_iff_getElem.mp hp.chain i hlast
      have hceq : c = (p[i + 1]'hlast).2 := hM.eq_right he hm
      rw [hceq]
      exact mem_matchingEdges_iff.mpr ⟨i, hlast, rfl⟩
    · have hi_last : i = p.length - 1 := by omega
      have hget : p[i]'hi = p.getLast hp.ne_nil := by
        rw [List.getLast_eq_getElem]
        congr 1
      exfalso
      apply hp.last_unmatched
      rw [← hget]
      exact mem_matchedServers.mpr ⟨c, he⟩

private theorem mem_matchingEdges_snd_iff {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) {s : S} {c : C} (he : (s, c) ∈ M) :
    (s, c) ∈ matchingEdges p ↔ c ∈ p.map Prod.snd := by
  constructor
  · intro hm
    rw [mem_matchingEdges_iff] at hm
    rcases hm with ⟨i, hi, heq⟩
    simp only [Prod.mk.injEq] at heq
    rw [heq.2]
    exact List.mem_map.mpr ⟨p[i + 1]'hi, List.getElem_mem _, rfl⟩
  · intro hc
    rcases List.mem_map.mp hc with ⟨e, hep, rfl⟩
    rw [List.mem_iff_getElem] at hep
    rcases hep with ⟨i, hi, rfl⟩
    cases i with
    | zero =>
      exfalso
      apply hp.head_unmatched
      have h0 : (p[0]'hi).2 = c₀ := by
        rw [← List.head_eq_getElem hp.ne_nil, hp.head_client]
      rw [← h0]
      exact mem_matchedClients.mpr ⟨s, he⟩
    | succ j =>
      have hm : ((p[j]'(Nat.lt_of_succ_lt hi)).1, (p[j + 1]'hi).2) ∈ M :=
        List.isChain_iff_getElem.mp hp.chain j hi
      have hseq : s = (p[j]'(Nat.lt_of_succ_lt hi)).1 := hM.eq_left he hm
      rw [hseq]
      exact mem_matchingEdges_iff.mpr ⟨j, hi, rfl⟩

theorem IsAugmentingPath.isMatching_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    IsMatching B (augmentAlongPath M p) := by
  rw [hp.augment_eq_sdiff_union hM]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h1 | h2
    · exact hM.1 e (mem_sdiff.mp h1).1
    · exact hp.adj e (List.mem_toFinset.mp h2)
  · intro e₁ h₁ e₂ h₂ hfst
    rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
    · exact hM.2.1 e₁ (mem_sdiff.mp h1).1 e₂ (mem_sdiff.mp h2).1 hfst
    · exfalso
      rcases mem_sdiff.mp h1 with ⟨h1M, h1not⟩
      have h1in : e₁.1 ∈ p.map Prod.fst := by
        rw [hfst]; exact List.mem_map.mpr ⟨e₂, List.mem_toFinset.mp h2, rfl⟩
      exact h1not (List.mem_toFinset.mpr ((mem_matchingEdges_fst_iff hM hp h1M).mpr h1in))
    · exfalso
      rcases mem_sdiff.mp h2 with ⟨h2M, h2not⟩
      have h2in : e₂.1 ∈ p.map Prod.fst := by
        rw [← hfst]; exact List.mem_map.mpr ⟨e₁, List.mem_toFinset.mp h1, rfl⟩
      exact h2not (List.mem_toFinset.mpr ((mem_matchingEdges_fst_iff hM hp h2M).mpr h2in))
    · have hp1 := List.mem_toFinset.mp h1
      have hp2 := List.mem_toFinset.mp h2
      rw [List.mem_iff_getElem] at hp1 hp2
      rcases hp1 with ⟨i, hi, rfl⟩
      rcases hp2 with ⟨j, hj, rfl⟩
      have hij : i = j := nodup_getElem_eq hp.nodup_servers
        (by simp [hi]) (by simp [hj]) (by simpa using hfst)
      subst hij; rfl
  · intro e₁ h₁ e₂ h₂ hsnd
    rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
    · exact hM.2.2 e₁ (mem_sdiff.mp h1).1 e₂ (mem_sdiff.mp h2).1 hsnd
    · exfalso
      rcases mem_sdiff.mp h1 with ⟨h1M, h1not⟩
      have h1in : e₁.2 ∈ p.map Prod.snd := by
        rw [hsnd]; exact List.mem_map.mpr ⟨e₂, List.mem_toFinset.mp h2, rfl⟩
      exact h1not (List.mem_toFinset.mpr ((mem_matchingEdges_snd_iff hM hp h1M).mpr h1in))
    · exfalso
      rcases mem_sdiff.mp h2 with ⟨h2M, h2not⟩
      have h2in : e₂.2 ∈ p.map Prod.snd := by
        rw [← hsnd]; exact List.mem_map.mpr ⟨e₁, List.mem_toFinset.mp h1, rfl⟩
      exact h2not (List.mem_toFinset.mpr ((mem_matchingEdges_snd_iff hM hp h2M).mpr h2in))
    · have hp1 := List.mem_toFinset.mp h1
      have hp2 := List.mem_toFinset.mp h2
      rw [List.mem_iff_getElem] at hp1 hp2
      rcases hp1 with ⟨i, hi, rfl⟩
      rcases hp2 with ⟨j, hj, rfl⟩
      have hij : i = j := nodup_getElem_eq hp.nodup_clients
        (by simp [hi]) (by simp [hj]) (by simpa using hsnd)
      subst hij; rfl

theorem IsAugmentingPath.card_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    (augmentAlongPath M p).card = M.card + 1 := by
  rw [hp.augment_eq_sdiff_union hM]
  have hsub : (matchingEdges p).toFinset ⊆ M := fun e he ↦
    matchingEdges_subset_M hp e (List.mem_toFinset.mp he)
  have hdisj : Disjoint (M \ (matchingEdges p).toFinset) p.toFinset := by
    rw [Finset.disjoint_left]
    intro e heM hep
    exact path_disjoint_M hM hp e (List.mem_toFinset.mp hep) (mem_sdiff.mp heM).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub,
    List.toFinset_card_of_nodup (matchingEdges_nodup hp),
    List.toFinset_card_of_nodup (path_nodup hp), length_matchingEdges]
  have hle : p.length - 1 ≤ M.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (matchingEdges_nodup hp), length_matchingEdges] at this
  have hpos : 1 ≤ p.length := List.length_pos_iff.mpr hp.ne_nil
  omega

theorem IsAugmentingPath.matchedServers_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    matchedServers (augmentAlongPath M p) =
      insert (p.getLast hp.ne_nil).1 (matchedServers M) := by
  ext s
  rw [hp.augment_eq_sdiff_union hM, mem_matchedServers, mem_insert, mem_matchedServers]
  constructor
  · rintro ⟨c, hc⟩
    rcases mem_union.mp hc with h1 | h2
    · right; exact ⟨c, (mem_sdiff.mp h1).1⟩
    · have hep := List.mem_toFinset.mp h2
      rw [List.mem_iff_getElem] at hep
      rcases hep with ⟨i, hi, heq⟩
      by_cases hlast : i + 1 < p.length
      · right
        have hm := List.isChain_iff_getElem.mp hp.chain i hlast
        exact ⟨(p[i + 1]'hlast).2, by simpa [heq] using hm⟩
      · left
        have hi_last : i = p.length - 1 := by omega
        rw [List.getLast_eq_getElem]
        have : (p[i]'hi).1 = s := by simpa using congrArg Prod.fst heq
        simpa [hi_last] using this.symm
  · rintro (rfl | ⟨c, hcM⟩)
    · exact ⟨(p.getLast hp.ne_nil).2, mem_union.mpr (Or.inr
        (List.mem_toFinset.mpr (List.getLast_mem hp.ne_nil)))⟩
    · by_cases hs : s ∈ p.map Prod.fst
      · rcases List.mem_map.mp hs with ⟨e, hep, rfl⟩
        exact ⟨e.2, mem_union.mpr (Or.inr (List.mem_toFinset.mpr hep))⟩
      · refine ⟨c, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hcM, ?_⟩))⟩
        intro hm
        exact hs ((mem_matchingEdges_fst_iff hM hp hcM).mp (List.mem_toFinset.mp hm))

theorem IsAugmentingPath.matchedClients_augment {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M : Finset (S × C)} {c₀ : C} {p : List (S × C)}
    (hM : IsMatching B M) (hp : IsAugmentingPath B M c₀ p) :
    matchedClients (augmentAlongPath M p) = insert c₀ (matchedClients M) := by
  ext c
  rw [hp.augment_eq_sdiff_union hM, mem_matchedClients, mem_insert, mem_matchedClients]
  constructor
  · rintro ⟨s, hs⟩
    rcases mem_union.mp hs with h1 | h2
    · right; exact ⟨s, (mem_sdiff.mp h1).1⟩
    · have hep := List.mem_toFinset.mp h2
      rw [List.mem_iff_getElem] at hep
      rcases hep with ⟨i, hi, heq⟩
      cases i with
      | zero =>
        left
        have h0 : (p[0]'hi).2 = c₀ := by
          rw [← List.head_eq_getElem hp.ne_nil, hp.head_client]
        rw [← h0, heq]
      | succ j =>
        right
        have hm := List.isChain_iff_getElem.mp hp.chain j hi
        exact ⟨(p[j]'(Nat.lt_of_succ_lt hi)).1, by simpa [heq] using hm⟩
  · rintro (rfl | ⟨s, hsM⟩)
    · refine ⟨(p.head hp.ne_nil).1, mem_union.mpr (Or.inr (List.mem_toFinset.mpr ?_))⟩
      have hmem : p.head hp.ne_nil ∈ p := List.head_mem hp.ne_nil
      have heq : ((p.head hp.ne_nil).1, c) = p.head hp.ne_nil :=
        Prod.ext rfl hp.head_client.symm
      rw [heq]
      exact hmem
    · by_cases hc : c ∈ p.map Prod.snd
      · rcases List.mem_map.mp hc with ⟨e, hep, rfl⟩
        exact ⟨e.1, mem_union.mpr (Or.inr (List.mem_toFinset.mpr hep))⟩
      · refine ⟨s, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hsM, ?_⟩))⟩
        intro hm
        exact hc ((mem_matchingEdges_snd_iff hM hp hsM).mp (List.mem_toFinset.mp hm))

/-! ### Symmetric-difference path tracing (Berge lemma for single arrivals) -/

/-- Flipping `M'` along an even-length alternating path `p` (starting with an `M'`-edge at `c₀`
and ending with an `M`-edge at a client `c ∉ matchedClients M'`) produces an equal-size matching
`M''` avoiding `c₀`. -/
private theorem flip_even_alternating_path {S C : Type*} [DecidableEq C]
    {B : BipartiteGraph S C} {M M' : Finset (S × C)}
    (hM : IsMatching B M) (hM' : IsMatching B M')
    {c₀ c : C} (hc₀_notM : c₀ ∉ matchedClients M) (hcNotM' : c ∉ matchedClients M')
    {p : List (S × C)} (hp_ne : p ≠ [])
    (hpM' : ∀ e ∈ p, e ∈ M' ∧ e ∉ M)
    (hp_nodS : (p.map Prod.fst).Nodup) (hp_nodC : (p.map Prod.snd).Nodup)
    (hhead : (p.head hp_ne).2 = c₀)
    (hchain : p.IsChain (fun x y ↦ (x.1, y.2) ∈ M))
    (hlastM : ((p.getLast hp_ne).1, c) ∈ M) (hlastNotM' : ((p.getLast hp_ne).1, c) ∉ M') :
    ∃ M'' : Finset (S × C),
      IsMatching B M'' ∧
      M''.card = M'.card ∧
      c₀ ∉ matchedClients M'' ∧
      matchedClients M'' ⊆ matchedClients M' ∪ matchedClients M := by
  classical
  let mEdges : List (S × C) := matchingEdges p ++ [((p.getLast hp_ne).1, c)]
  have hmEdges_sub : ∀ e ∈ mEdges, e ∈ M ∧ e ∉ M' := by
    intro e he
    simp only [mEdges, List.mem_append, List.mem_singleton] at he
    rcases he with hm | rfl
    · rw [mem_matchingEdges_iff] at hm
      rcases hm with ⟨i, hi, rfl⟩
      have heM := List.isChain_iff_getElem.mp hchain i hi
      refine ⟨heM, fun heM' ↦ ?_⟩
      have hpiM' := (hpM' _ (List.getElem_mem (Nat.lt_of_succ_lt hi))).1
      have hceq := hM'.eq_right hpiM' heM'
      have hidx : i = i + 1 := nodup_getElem_eq hp_nodC
        (by simp [Nat.lt_of_succ_lt hi]) (by simp [hi]) (by simpa using hceq)
      omega
    · exact ⟨hlastM, hlastNotM'⟩
  have hfst_mEdges : mEdges.map Prod.fst = p.map Prod.fst := by
    have hp_split : p = p.dropLast ++ [p.getLast hp_ne] :=
      (List.dropLast_append_getLast hp_ne).symm
    simp only [mEdges, List.map_append, List.map_singleton, map_fst_matchingEdges]
    conv_rhs => rw [hp_split, List.map_append, List.map_singleton]
  have hsnd_mEdges : mEdges.map Prod.snd = (p.tail.map Prod.snd) ++ [c] := by
    simp [mEdges, map_snd_matchingEdges]
  have hmEdges_nodup : mEdges.Nodup := by
    have h := hp_nodS
    rw [← hfst_mEdges] at h
    exact List.Nodup.of_map Prod.fst h
  let M'' := (M' \ p.toFinset) ∪ mEdges.toFinset
  refine ⟨M'', ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with h1 | h2
      · exact hM'.1 e (mem_sdiff.mp h1).1
      · exact hM.1 e (hmEdges_sub e (List.mem_toFinset.mp h2)).1
    · intro e₁ h₁ e₂ h₂ hfst
      rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
      · exact hM'.2.1 e₁ (mem_sdiff.mp h1).1 e₂ (mem_sdiff.mp h2).1 hfst
      · exfalso
        rcases mem_sdiff.mp h1 with ⟨h1M', h1notp⟩
        have h1fst : e₁.1 ∈ p.map Prod.fst := by
          rw [hfst, ← hfst_mEdges]
          exact List.mem_map.mpr ⟨e₂, List.mem_toFinset.mp h2, rfl⟩
        rcases List.mem_map.mp h1fst with ⟨e', he'p, he'fst⟩
        have he'M' : e' ∈ M' := (hpM' e' he'p).1
        have heq : e₁ = e' := Prod.ext he'fst.symm (hM'.2.1 e₁ h1M' e' he'M' he'fst.symm)
        exact h1notp (List.mem_toFinset.mpr (heq ▸ he'p))
      · exfalso
        rcases mem_sdiff.mp h2 with ⟨h2M', h2notp⟩
        have h2fst : e₂.1 ∈ p.map Prod.fst := by
          rw [← hfst, ← hfst_mEdges]
          exact List.mem_map.mpr ⟨e₁, List.mem_toFinset.mp h1, rfl⟩
        rcases List.mem_map.mp h2fst with ⟨e', he'p, he'fst⟩
        have he'M' : e' ∈ M' := (hpM' e' he'p).1
        have heq : e₂ = e' := Prod.ext he'fst.symm (hM'.2.1 e₂ h2M' e' he'M' he'fst.symm)
        exact h2notp (List.mem_toFinset.mpr (heq ▸ he'p))
      · exact hM.2.1 e₁ (hmEdges_sub e₁ (List.mem_toFinset.mp h1)).1
          e₂ (hmEdges_sub e₂ (List.mem_toFinset.mp h2)).1 hfst
    · intro e₁ h₁ e₂ h₂ hsnd
      rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
      · exact hM'.2.2 e₁ (mem_sdiff.mp h1).1 e₂ (mem_sdiff.mp h2).1 hsnd
      · exfalso
        rcases mem_sdiff.mp h1 with ⟨h1M', h1notp⟩
        have h1snd : e₁.2 ∈ mEdges.map Prod.snd := by
          rw [hsnd]; exact List.mem_map.mpr ⟨e₂, List.mem_toFinset.mp h2, rfl⟩
        rw [hsnd_mEdges, List.mem_append, List.mem_singleton] at h1snd
        rcases h1snd with ht | hc1
        · have hmem : e₁.2 ∈ p.map Prod.snd :=
            (List.tail_sublist p |>.map Prod.snd).subset ht
          rcases List.mem_map.mp hmem with ⟨e', he'p, he'snd⟩
          have he'M' : e' ∈ M' := (hpM' e' he'p).1
          have heq : e₁ = e' := Prod.ext (hM'.2.2 e₁ h1M' e' he'M' he'snd.symm) he'snd.symm
          exact h1notp (List.mem_toFinset.mpr (heq ▸ he'p))
        · exact hcNotM' (mem_matchedClients.mpr ⟨e₁.1, hc1 ▸ h1M'⟩)
      · exfalso
        rcases mem_sdiff.mp h2 with ⟨h2M', h2notp⟩
        have h2snd : e₂.2 ∈ mEdges.map Prod.snd := by
          rw [← hsnd]; exact List.mem_map.mpr ⟨e₁, List.mem_toFinset.mp h1, rfl⟩
        rw [hsnd_mEdges, List.mem_append, List.mem_singleton] at h2snd
        rcases h2snd with ht | hc2
        · have hmem : e₂.2 ∈ p.map Prod.snd :=
            (List.tail_sublist p |>.map Prod.snd).subset ht
          rcases List.mem_map.mp hmem with ⟨e', he'p, he'snd⟩
          have he'M' : e' ∈ M' := (hpM' e' he'p).1
          have heq : e₂ = e' := Prod.ext (hM'.2.2 e₂ h2M' e' he'M' he'snd.symm) he'snd.symm
          exact h2notp (List.mem_toFinset.mpr (heq ▸ he'p))
        · exact hcNotM' (mem_matchedClients.mpr ⟨e₂.1, hc2 ▸ h2M'⟩)
      · exact hM.2.2 e₁ (hmEdges_sub e₁ (List.mem_toFinset.mp h1)).1
          e₂ (hmEdges_sub e₂ (List.mem_toFinset.mp h2)).1 hsnd
  · have hp_sub : p.toFinset ⊆ M' := fun e he ↦ (hpM' e (List.mem_toFinset.mp he)).1
    have hdisj : Disjoint (M' \ p.toFinset) mEdges.toFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (hmEdges_sub e (List.mem_toFinset.mp he2)).2 (mem_sdiff.mp he1).1
    have hp_nodup : p.Nodup := List.Nodup.of_map Prod.fst hp_nodS
    have hlen : mEdges.length = p.length := by
      simp only [mEdges, List.length_append, List.length_singleton, length_matchingEdges]
      have : 1 ≤ p.length := List.length_pos_iff.mpr hp_ne
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hp_sub,
      List.toFinset_card_of_nodup hp_nodup, List.toFinset_card_of_nodup hmEdges_nodup, hlen]
    have hle : p.length ≤ M'.card := by
      have := Finset.card_le_card hp_sub
      rwa [List.toFinset_card_of_nodup hp_nodup] at this
    omega
  · intro hc₀in
    rcases mem_matchedClients.mp hc₀in with ⟨s, hs⟩
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_sdiff.mp h1 with ⟨hsM', hsnotp⟩
      have hhead_mem : p.head hp_ne ∈ p := List.head_mem hp_ne
      have hhead_M' : p.head hp_ne ∈ M' := (hpM' _ hhead_mem).1
      have heq : (s, c₀) = p.head hp_ne :=
        Prod.ext (hM'.2.2 (s, c₀) hsM' (p.head hp_ne) hhead_M' hhead.symm) hhead.symm
      exact hsnotp (List.mem_toFinset.mpr (heq ▸ hhead_mem))
    · exact hc₀_notM (mem_matchedClients.mpr ⟨s, (hmEdges_sub _ (List.mem_toFinset.mp h2)).1⟩)
  · intro x hx
    rcases mem_matchedClients.mp hx with ⟨s, hs⟩
    rcases mem_union.mp hs with h1 | h2
    · exact mem_union_left _ (mem_matchedClients.mpr ⟨s, (mem_sdiff.mp h1).1⟩)
    · exact mem_union_right _
        (mem_matchedClients.mpr ⟨s, (hmEdges_sub _ (List.mem_toFinset.mp h2)).1⟩)

/-- Result of tracing the unique alternating path in `M ⊕ M'` starting from a client
`c₀ ∈ matchedClients M' \ matchedClients M`. Either it terminates at an unmatched server of `M`
(yielding an augmenting path from `c₀` inside `M ⊕ M'`), or it terminates at a client unmatched in
`M'` (yielding an equal-size matching `M''` avoiding `c₀`). -/
private theorem trace_alternating_from_client {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {M M' : Finset (S × C)}
    (hM : IsMatching B M) (hM' : IsMatching B M')
    {c₀ : C} (hc₀_M' : c₀ ∈ matchedClients M') (hc₀_notM : c₀ ∉ matchedClients M) :
    (∃ p : List (S × C),
        IsAugmentingPath B M c₀ p ∧
        pathEdges p ⊆ symmDiff M M' ∧
        ∀ e ∈ p, e.2 = c₀ ∨ e.2 ∈ matchedClients M) ∨
    (∃ M'' : Finset (S × C),
        IsMatching B M'' ∧
        M''.card = M'.card ∧
        c₀ ∉ matchedClients M'' ∧
        matchedClients M'' ⊆ matchedClients M' ∪ matchedClients M) := by
  -- Trace with forward path `p` of `M' \ M` edges and current client `c`.
  suffices h : ∀ (fuel : ℕ) (p : List (S × C)) (c : C),
      M'.card - p.length ≤ fuel →
      (∀ e ∈ p, e ∈ M' ∧ e ∉ M) →
      (p.map Prod.fst).Nodup →
      (p.map Prod.snd).Nodup →
      c ∉ p.map Prod.snd →
      (∀ e ∈ p, e.2 = c₀ ∨ e.2 ∈ matchedClients M) →
      (∀ hp_ne : p ≠ [],
        ((p.getLast hp_ne).1, c) ∈ M ∧ ((p.getLast hp_ne).1, c) ∉ M' ∧
        (p.head hp_ne).2 = c₀ ∧ p.IsChain (fun x y ↦ (x.1, y.2) ∈ M)) →
      (p = [] → c = c₀) →
      (∃ q : List (S × C),
          IsAugmentingPath B M c₀ q ∧
          pathEdges q ⊆ symmDiff M M' ∧
          ∀ e ∈ q, e.2 = c₀ ∨ e.2 ∈ matchedClients M) ∨
      (∃ M'' : Finset (S × C),
          IsMatching B M'' ∧
          M''.card = M'.card ∧
          c₀ ∉ matchedClients M'' ∧
          matchedClients M'' ⊆ matchedClients M' ∪ matchedClients M) by
    exact h M'.card [] c₀ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun hne ↦ (hne rfl).elim) (fun _ ↦ rfl)
  intro fuel
  induction fuel with
  | zero =>
    intro p c hfuel hpM' hnodS hnodC hcNot hpC hinv hnil
    have hp_nodup : p.Nodup := List.Nodup.of_map Prod.fst hnodS
    have hsubM' : p.toFinset ⊆ M' := fun e he ↦ (hpM' e (List.mem_toFinset.mp he)).1
    have hcard_eq : p.toFinset.card = M'.card := by
      have h1 : p.toFinset.card ≤ M'.card := Finset.card_le_card hsubM'
      rw [List.toFinset_card_of_nodup hp_nodup] at h1 ⊢
      omega
    have heqM' : p.toFinset = M' := Finset.eq_of_subset_of_card_le hsubM' (by omega)
    have hcNotM' : c ∉ matchedClients M' := by
      intro hcM'
      rcases mem_matchedClients.mp hcM' with ⟨s, hs⟩
      rw [← heqM', List.mem_toFinset] at hs
      exact hcNot (List.mem_map.mpr ⟨(s, c), hs, rfl⟩)
    by_cases hp_eq : p = []
    · exact (hcNotM' ((hnil hp_eq) ▸ hc₀_M')).elim
    · rcases hinv hp_eq with ⟨hlastM, hlastNotM', hhead, hchain⟩
      exact Or.inr (flip_even_alternating_path hM hM' hc₀_notM hcNotM' hp_eq
        hpM' hnodS hnodC hhead hchain hlastM hlastNotM')
  | succ k ih =>
    intro p c hfuel hpM' hnodS hnodC hcNot hpC hinv hnil
    by_cases hcM' : c ∈ matchedClients M'
    · rcases mem_matchedClients.mp hcM' with ⟨s, hsM'⟩
      have hsNot : s ∉ p.map Prod.fst := by
        intro hsin
        rcases List.mem_map.mp hsin with ⟨e, hep, hes⟩
        have hceq : e.2 = c := hM'.2.1 e (hpM' e hep).1 (s, c) hsM' hes
        exact hcNot (List.mem_map.mpr ⟨e, hep, hceq⟩)
      have hscNotM : (s, c) ∉ M := by
        intro hscM
        by_cases hp_eq : p = []
        · exact hc₀_notM (mem_matchedClients.mpr ⟨s, (hnil hp_eq) ▸ hscM⟩)
        · have hlastM := (hinv hp_eq).1
          have hseq : (p.getLast hp_eq).1 = s := hM.eq_left hlastM hscM
          exact hsNot (List.mem_map.mpr ⟨p.getLast hp_eq, List.getLast_mem hp_eq, hseq⟩)
      let q := p ++ [(s, c)]
      have hq_ne : q ≠ [] := by simp [q]
      have hqM' : ∀ e ∈ q, e ∈ M' ∧ e ∉ M := by
        intro e he
        simp only [q, List.mem_append, List.mem_singleton] at he
        rcases he with hep | rfl
        · exact hpM' e hep
        · exact ⟨hsM', hscNotM⟩
      have hq_nodS : (q.map Prod.fst).Nodup := by
        simp only [q, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton]
        refine ⟨hnodS, trivial, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hsNot hx
      have hq_nodC : (q.map Prod.snd).Nodup := by
        simp only [q, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton]
        refine ⟨hnodC, trivial, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hcNot hx
      have hcC : c = c₀ ∨ c ∈ matchedClients M := by
        by_cases hp_eq : p = []
        · left; exact hnil hp_eq
        · right; exact mem_matchedClients.mpr ⟨(p.getLast hp_eq).1, (hinv hp_eq).1⟩
      have hqC : ∀ e ∈ q, e.2 = c₀ ∨ e.2 ∈ matchedClients M := by
        intro e he
        simp only [q, List.mem_append, List.mem_singleton] at he
        rcases he with hep | rfl
        · exact hpC e hep
        · exact hcC
      have hq_head : (q.head hq_ne).2 = c₀ := by
        by_cases hp_eq : p = []
        · simp [q, hp_eq, hnil hp_eq]
        · have hhd : q.head hq_ne = p.head hp_eq := List.head_append_of_ne_nil hp_eq
          rw [hhd]
          exact (hinv hp_eq).2.2.1
      have hq_last : q.getLast hq_ne = (s, c) := List.getLast_append_singleton p
      have hq_chain : q.IsChain (fun x y ↦ (x.1, y.2) ∈ M) := by
        by_cases hp_eq : p = []
        · simp [q, hp_eq]
        · rw [List.isChain_append]
          refine ⟨(hinv hp_eq).2.2.2, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          simp only [List.getLast?_eq_some_getLast hp_eq, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy
          exact (hinv hp_eq).1
      by_cases hsM : s ∈ matchedServers M
      · rcases mem_matchedServers.mp hsM with ⟨c_next, hc_nextM⟩
        have hc_next_ne : c_next ≠ c := fun h ↦ hscNotM (h ▸ hc_nextM)
        have hc_next_notM' : (s, c_next) ∉ M' := fun h ↦ hc_next_ne (hM'.eq_right h hsM')
        have hc_next_not : c_next ∉ q.map Prod.snd := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨e, heq, rfl⟩
          rw [List.mem_iff_getElem] at heq
          rcases heq with ⟨i, hi, rfl⟩
          cases i with
          | zero =>
            have h0 : (q[0]'hi).2 = c₀ := by
              rw [← List.head_eq_getElem hq_ne, hq_head]
            exact hc₀_notM (mem_matchedClients.mpr ⟨s, h0 ▸ hc_nextM⟩)
          | succ j =>
            have hprev := List.isChain_iff_getElem.mp hq_chain j hi
            have hseq : s = (q[j]'(Nat.lt_of_succ_lt hi)).1 := hM.eq_left hc_nextM hprev
            have hlt : j < p.length := by
              have hqlen : q.length = p.length + 1 := by simp [q]
              omega
            have hqj : q[j]'(Nat.lt_of_succ_lt hi) = p[j]'hlt := List.getElem_append_left hlt
            rw [hqj] at hseq
            exact hsNot (List.mem_map.mpr ⟨p[j]'hlt, List.getElem_mem hlt, hseq.symm⟩)
        have hfuel' : M'.card - q.length ≤ k := by
          have hsub : q.toFinset ⊆ M' := fun e he ↦ (hqM' e (List.mem_toFinset.mp he)).1
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hq_nodS)] at hcard
          have hqlen : q.length = p.length + 1 := by simp [q]
          omega
        exact ih q c_next hfuel' hqM' hq_nodS hq_nodC hc_next_not hqC
          (fun _ ↦ ⟨hq_last ▸ hc_nextM, hq_last ▸ hc_next_notM', hq_head, hq_chain⟩)
          (fun h ↦ (hq_ne h).elim)
      · left
        have hq_aug : IsAugmentingPath B M c₀ q :=
          { ne_nil := hq_ne
            head_client := hq_head
            head_unmatched := hc₀_notM
            last_unmatched := by rw [hq_last]; exact hsM
            adj := fun e he ↦ hM'.1 e (hqM' e he).1
            chain := hq_chain
            nodup_servers := hq_nodS
            nodup_clients := hq_nodC }
        refine ⟨q, hq_aug, ?_, hqC⟩
        intro e he
        rw [pathEdges, mem_union, List.mem_toFinset, List.mem_toFinset] at he
        rw [Finset.mem_symmDiff]
        rcases he with hep | hem
        · exact Or.inr (hqM' e hep)
        · left
          rw [mem_matchingEdges_iff] at hem
          rcases hem with ⟨i, hi, rfl⟩
          have heM := List.isChain_iff_getElem.mp hq_chain i hi
          refine ⟨heM, fun heM' ↦ ?_⟩
          have hceq := hM'.eq_right (hqM' _ (List.getElem_mem (Nat.lt_of_succ_lt hi))).1 heM'
          have hidx : i = i + 1 := nodup_getElem_eq hq_nodC
            (by simp [Nat.lt_of_succ_lt hi]) (by simp [hi]) (by simpa using hceq)
          omega
    · by_cases hp_eq : p = []
      · exact (hcM' ((hnil hp_eq) ▸ hc₀_M')).elim
      · rcases hinv hp_eq with ⟨hlastM, hlastNotM', hhead, hchain⟩
        exact Or.inr (flip_even_alternating_path hM hM' hc₀_notM hcM' hp_eq
          hpM' hnodS hnodC hhead hchain hlastM hlastNotM')

/-- **Berge's Lemma for single-client arrivals**: if `M` is a maximum matching of
`B_prev = B.restrictClients {c | c ≠ c₀}` and `M'` is a strictly larger matching of `B`,
then `M ⊕ M'` contains an augmenting path in `B` with respect to `M` starting at `c₀`. -/
theorem exists_isAugmentingPath_of_card_lt {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B : BipartiteGraph S C} {c₀ : C} {M M' : Finset (S × C)}
    (hM : IsMaxMatching (B.restrictClients {c | c ≠ c₀}) M)
    (hM' : IsMatching B M') (hcard : M.card < M'.card) :
    ∃ p : List (S × C), IsAugmentingPath B M c₀ p ∧ pathEdges p ⊆ symmDiff M M' := by
  have hM_B : IsMatching B M := hM.1.mono (fun _ _ h ↦ h.2)
  have hc₀_notM : c₀ ∉ matchedClients M := by
    intro hmem
    rcases mem_matchedClients.mp hmem with ⟨s, hs⟩
    exact (hM.1.adj_of_mem hs).1 rfl
  have hc₀_M' : c₀ ∈ matchedClients M' := by
    by_contra hnot
    have hM'_prev : IsMatching (B.restrictClients {c | c ≠ c₀}) M' :=
      ⟨fun e he ↦ ⟨fun hceq ↦ hnot (mem_matchedClients.mpr ⟨e.1, hceq ▸ he⟩), hM'.1 e he⟩,
       hM'.2.1, hM'.2.2⟩
    have := hM.2 M' hM'_prev
    omega
  rcases trace_alternating_from_client hM_B hM' hc₀_M' hc₀_notM with
    ⟨p, hp, hsub, _⟩ | ⟨M'', hM''_B, hM''_card, hc₀_notM'', _⟩
  · exact ⟨p, hp, hsub⟩
  · exfalso
    have hM''_prev : IsMatching (B.restrictClients {c | c ≠ c₀}) M'' :=
      ⟨fun e he ↦ ⟨fun hceq ↦ hc₀_notM'' (mem_matchedClients.mpr ⟨e.1, hceq ▸ he⟩), hM''_B.1 e he⟩,
       hM''_B.2.1, hM''_B.2.2⟩
    have := hM.2 M'' hM''_prev
    omega

/-- If `B` has a perfect matching `P` and `M` is a matching in `B` not covering client `c₀`,
then there exists an augmenting path in `B` with respect to `M` starting at `c₀` whose visited
clients other than `c₀` are all already matched in `M`. -/
theorem exists_isAugmentingPath_of_isPerfectMatching {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B : BipartiteGraph S C} {P M : Finset (S × C)}
    (hP : IsPerfectMatching B P) (hM : IsMatching B M)
    {c₀ : C} (hc₀ : c₀ ∉ matchedClients M) :
    ∃ p : List (S × C),
      IsAugmentingPath B M c₀ p ∧ ∀ e ∈ p, e.2 = c₀ ∨ e.2 ∈ matchedClients M := by
  have hc₀_P : c₀ ∈ matchedClients P := by rw [hP.2.2]; exact mem_univ c₀
  rcases trace_alternating_from_client hM hP.1 hc₀_P hc₀ with
    ⟨p, hp, _, hclients⟩ | ⟨M'', hM'', hcard, hc₀_notM'', _⟩
  · exact ⟨p, hp, hclients⟩
  · exfalso
    have hcard_P : P.card = Fintype.card C := by
      rw [← hP.1.card_matchedClients, hP.2.2, Finset.card_univ]
    have hsub : matchedClients M'' ⊆ Finset.univ.erase c₀ := by
      intro c hc
      exact mem_erase.mpr ⟨fun h ↦ hc₀_notM'' (h ▸ hc), mem_univ c⟩
    have hle := Finset.card_le_card hsub
    rw [hM''.card_matchedClients, hcard, hcard_P, Finset.card_erase_of_mem (mem_univ c₀),
      Finset.card_univ] at hle
    have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega

/-! ### Malicious Online Bipartite Matching with Recourse and SAP -/

/-- The set of the first `t` clients revealed under presentation order `order`. -/
def revealedClients {C : Type*} [Fintype C] (order : Fin (Fintype.card C) ≃ C) (t : ℕ) :
    Set C :=
  {c | (order.symm c).val < t}

theorem mem_revealedClients {C : Type*} [Fintype C] (order : Fin (Fintype.card C) ≃ C)
    (t : ℕ) (c : C) : c ∈ revealedClients order t ↔ (order.symm c).val < t := by
  simp [revealedClients]

theorem revealedClients_zero {C : Type*} [Fintype C] (order : Fin (Fintype.card C) ≃ C) :
    revealedClients order 0 = ∅ := by
  ext c
  simp [revealedClients]

theorem revealedClients_succ {C : Type*} [Fintype C] (order : Fin (Fintype.card C) ≃ C)
    (t : Fin (Fintype.card C)) :
    revealedClients order (t.val + 1) = insert (order t) (revealedClients order t.val) := by
  ext c
  simp only [revealedClients, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff]
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · right; exact hlt
    · left
      have : order.symm c = t := Fin.ext heq
      exact (Equiv.symm_apply_eq order).mp this
  · rintro (rfl | hlt)
    · simp
    · exact Nat.le_of_lt hlt

theorem revealedClients_eq_remove_last {C : Type*} [Fintype C]
    (order : Fin (Fintype.card C) ≃ C) (t : Fin (Fintype.card C)) :
    revealedClients order t.val = {c | c ≠ order t} ∩ revealedClients order (t.val + 1) := by
  rw [revealedClients_succ]
  ext c
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · intro hc
    refine ⟨?_, Or.inr hc⟩
    intro heq
    subst heq
    simp [revealedClients] at hc
  · rintro ⟨hne, rfl | hc⟩
    · exact (hne rfl).elim
    · exact hc

/-- The prefix graph `B_t = B[C_t ⊔ S]` after the first `t` clients have been revealed. -/
def prefixGraph {S C : Type*} [Fintype C] (B : BipartiteGraph S C)
    (order : Fin (Fintype.card C) ≃ C) (t : ℕ) : BipartiteGraph S C :=
  B.restrictClients (revealedClients order t)

theorem prefixGraph_eq_restrictClients {S C : Type*} [Fintype C] (B : BipartiteGraph S C)
    (order : Fin (Fintype.card C) ≃ C) (t : ℕ) :
    prefixGraph B order t = B.restrictClients (revealedClients order t) := by
  simp [prefixGraph]

theorem prefixGraph_prev_eq_restrict {S C : Type*} [Fintype C] (B : BipartiteGraph S C)
    (order : Fin (Fintype.card C) ≃ C) (t : Fin (Fintype.card C)) :
    (prefixGraph B order (t.val + 1)).restrictClients {c | c ≠ order t} =
      prefixGraph B order t.val := by
  rw [prefixGraph, prefixGraph, BipartiteGraph.restrictClients_restrictClients,
    ← revealedClients_eq_remove_last]

/-- An instance of Malicious Online Bipartite Matching with Recourse (`\obm`):
a bipartite graph `graph`, a presentation order `order` of the clients, and for each arrival
step `t`, an adversarially presented maximum matching `presented t` of the previous prefix
graph `B_t`. -/
structure MaliciousInstance (S C : Type*) [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] where
  /-- The underlying bipartite client-server graph `B = ⟨S, C, E_B⟩`. -/
  graph : BipartiteGraph S C
  /-- Presentation order `c_1, ..., c_n` of the clients. -/
  order : Fin (Fintype.card C) ≃ C
  /-- At step `t`, the adversary's presented matching `M'_{t-1}` of `B_{t-1}`. -/
  presented : Fin (Fintype.card C) → Finset (S × C)
  /-- Each presented matching `M'_{t-1}` is a maximum-cardinality matching of `B_{t-1}`. -/
  presented_isMax : ∀ t : Fin (Fintype.card C),
    IsMaxMatching (prefixGraph graph order t.val) (presented t)

/-- A valid execution on a malicious instance `inst`: a choice of maximum matching `M_t`
of `B_t` at every arrival step `t`. -/
structure ValidExecution {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C) where
  /-- The matching `M_t` computed by the algorithm after the arrival of client `order t`. -/
  chosen : Fin (Fintype.card C) → Finset (S × C)
  /-- Each chosen matching `M_t` is a maximum-cardinality matching of `B_t`. -/
  chosen_isMax : ∀ t : Fin (Fintype.card C),
    IsMaxMatching (prefixGraph inst.graph inst.order (t.val + 1)) (chosen t)

/-- The recourse paid at arrival step `t`: `|M'_{t-1} ⊕ M_t|`. -/
def MaliciousInstance.stepRecourse {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) (t : Fin (Fintype.card C)) : ℕ :=
  (symmDiff (inst.presented t) (exec.chosen t)).card

theorem MaliciousInstance.stepRecourse_eq {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) (t : Fin (Fintype.card C)) :
    inst.stepRecourse exec t = (symmDiff (inst.presented t) (exec.chosen t)).card := by
  simp [MaliciousInstance.stepRecourse]

/-- The total recourse budget incurred over all client arrivals: `∑_t |M'_{t-1} ⊕ M_t|`. -/
def MaliciousInstance.totalRecourse {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) : ℕ :=
  ∑ t : Fin (Fintype.card C), inst.stepRecourse exec t

theorem MaliciousInstance.totalRecourse_eq {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) :
    inst.totalRecourse exec = ∑ t : Fin (Fintype.card C), inst.stepRecourse exec t := by
  simp [MaliciousInstance.totalRecourse]

/-- An online algorithm for Malicious Online Bipartite Matching with Recourse.
At each step, seeing only the current revealed graph `B_t`, the newly arrived client `c_t`,
and the presented maximum matching `M` of `B_{t-1}`, it computes a maximum matching of `B_t`. -/
structure MaliciousAlgorithm (S C : Type*) [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] where
  /-- Step transition computing `M_t` from `B_t`, `c_t`, and `M'_{t-1}`. -/
  step : (B_t : BipartiteGraph S C) → (c_t : C) → (M : Finset (S × C)) →
    IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M → Finset (S × C)
  /-- The output matching is always a maximum-cardinality matching of `B_t`. -/
  step_isMax : ∀ B_t c_t M hM, IsMaxMatching B_t (step B_t c_t M hM)

/-- Run a `MaliciousAlgorithm` on a `MaliciousInstance`, producing a `ValidExecution`. -/
def MaliciousAlgorithm.run {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (alg : MaliciousAlgorithm S C)
    (inst : MaliciousInstance S C) : ValidExecution inst where
  chosen t :=
    alg.step (prefixGraph inst.graph inst.order (t.val + 1)) (inst.order t) (inst.presented t)
      (by rw [prefixGraph_prev_eq_restrict]; exact inst.presented_isMax t)
  chosen_isMax t := alg.step_isMax _ _ _ _

/-- Given `B_t`, `c_t`, and a maximum matching `M` of `B_{t-1}` that is not maximum in `B_t`,
there exists an augmenting path in `B_t` with respect to `M` starting at `c_t`. -/
theorem exists_isAugmentingPath_of_not_isMax {S C : Type*} [Finite S] [Finite C]
    [DecidableEq S] [DecidableEq C] {B_t : BipartiteGraph S C} {c_t : C} {M : Finset (S × C)}
    (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M)
    (hnot : ¬ IsMaxMatching B_t M) :
    ∃ p : List (S × C), IsAugmentingPath B_t M c_t p := by
  have hM_B : IsMatching B_t M := hM.1.mono (fun _ _ h ↦ h.2)
  obtain ⟨M', hM'_max⟩ := exists_isMaxMatching B_t
  have hlt : M.card < M'.card := by
    by_contra hle
    exact hnot ⟨hM_B, fun M'' hM'' ↦ le_trans (hM'_max.2 M'' hM'') (Nat.le_of_not_lt hle)⟩
  obtain ⟨p, hp, _⟩ := exists_isAugmentingPath_of_card_lt hM hM'_max.1 hlt
  exact ⟨p, hp⟩

/-- The Shortest Augmenting Path (`SAP`) step: if `M` is already maximum in `B_t`, keep `M`;
otherwise augment `M` along a shortest augmenting path from `c_t`. -/
noncomputable def sapStep {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (B_t : BipartiteGraph S C) (c_t : C)
    (M : Finset (S × C)) (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M) :
    Finset (S × C) := by
  classical
  exact if hmax : IsMaxMatching B_t M then M
  else
    have hex : ∃ k : ℕ, ∃ p : List (S × C), IsAugmentingPath B_t M c_t p ∧ p.length = k := by
      obtain ⟨p, hp⟩ := exists_isAugmentingPath_of_not_isMax hM hmax
      exact ⟨p.length, p, hp, rfl⟩
    augmentAlongPath M (Nat.find_spec hex).choose

theorem sapStep_isMax {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (B_t : BipartiteGraph S C) (c_t : C)
    (M : Finset (S × C)) (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M) :
    IsMaxMatching B_t (sapStep B_t c_t M hM) := by
  classical
  unfold sapStep
  split_ifs with hmax
  · exact hmax
  · have hex : ∃ k : ℕ, ∃ p : List (S × C), IsAugmentingPath B_t M c_t p ∧ p.length = k := by
      obtain ⟨p, hp⟩ := exists_isAugmentingPath_of_not_isMax hM hmax
      exact ⟨p.length, p, hp, rfl⟩
    set p := (Nat.find_spec hex).choose
    have hp : IsAugmentingPath B_t M c_t p := (Nat.find_spec hex).choose_spec.1
    have hM_B : IsMatching B_t M := hM.1.mono (fun _ _ h ↦ h.2)
    refine ⟨hp.isMatching_augment hM_B, fun M' hM' ↦ ?_⟩
    rw [hp.card_augment hM_B]
    have hB_eq : B_t = B_t.restrictClients (insert c_t {c | c ≠ c_t}) := by
      ext s c
      simp only [BipartiteGraph.restrictClients_adj, Set.mem_insert_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨by tauto, h⟩, fun h ↦ h.2⟩
    rw [hB_eq] at hM'
    exact hM.card_le_succ_insert hM'

/-- The Shortest Augmenting Path (`SAP`) algorithm. -/
noncomputable def sapAlgorithm {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] : MaliciousAlgorithm S C where
  step := sapStep
  step_isMax := sapStep_isMax

theorem sapAlgorithm_stepRecourse_eq {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (t : Fin (Fintype.card C)) :
    inst.stepRecourse (sapAlgorithm.run inst) t =
      (symmDiff (inst.presented t)
        (sapStep (prefixGraph inst.graph inst.order (t.val + 1)) (inst.order t) (inst.presented t)
          (by rw [prefixGraph_prev_eq_restrict]; exact inst.presented_isMax t))).card := by
  simp [MaliciousInstance.stepRecourse, MaliciousAlgorithm.run, sapAlgorithm]

/-- `SAP` achieves minimum step recourse among all maximum matchings of `B_t`. -/
theorem sapStep_recourse_le {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B_t : BipartiteGraph S C} {c_t : C}
    {M M' : Finset (S × C)}
    (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M)
    (hM' : IsMaxMatching B_t M') :
    (symmDiff M (sapStep B_t c_t M hM)).card ≤ (symmDiff M M').card := by
  classical
  unfold sapStep
  split_ifs with hmax
  · simp
  · have hex : ∃ k : ℕ, ∃ p : List (S × C), IsAugmentingPath B_t M c_t p ∧ p.length = k := by
      obtain ⟨p, hp⟩ := exists_isAugmentingPath_of_not_isMax hM hmax
      exact ⟨p.length, p, hp, rfl⟩
    set p := (Nat.find_spec hex).choose
    have hp : IsAugmentingPath B_t M c_t p := (Nat.find_spec hex).choose_spec.1
    have hplen : p.length = Nat.find hex := (Nat.find_spec hex).choose_spec.2
    have hM_B : IsMatching B_t M := hM.1.mono (fun _ _ h ↦ h.2)
    have hlt : M.card < M'.card := by
      by_contra hle
      exact hmax ⟨hM_B, fun M'' hM'' ↦ le_trans (hM'.2 M'' hM'') (Nat.le_of_not_lt hle)⟩
    obtain ⟨q, hq, hqsub⟩ := exists_isAugmentingPath_of_card_lt hM hM'.1 hlt
    have hmin : p.length ≤ q.length := by
      rw [hplen]
      exact Nat.find_min' hex ⟨q, hq, rfl⟩
    calc
      (symmDiff M (augmentAlongPath M p)).card
          = pathEdgeLength p := hp.card_symmDiff_augment hM_B
      _ ≤ pathEdgeLength q := by
        simp only [pathEdgeLength]
        omega
      _ = (pathEdges q).card := (hq.card_pathEdges hM_B).symm
      _ ≤ (symmDiff M M').card := Finset.card_le_card hqsub

/-- **Optimality of `SAP` in the malicious model**: on every instance `inst` and every
valid execution `exec`, `SAP` incurs no greater step recourse (and hence no greater total
recourse) than `exec`. -/
theorem sapAlgorithm_stepRecourse_le {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) (t : Fin (Fintype.card C)) :
    inst.stepRecourse (sapAlgorithm.run inst) t ≤ inst.stepRecourse exec t :=
  sapStep_recourse_le
    (by rw [prefixGraph_prev_eq_restrict]; exact inst.presented_isMax t)
    (exec.chosen_isMax t)

/-- **Total-recourse optimality of `SAP`**: on every instance of malicious online bipartite
matching, `SAP` minimizes the total recourse budget over all valid executions. -/
theorem sapAlgorithm_optimal {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (inst : MaliciousInstance S C)
    (exec : ValidExecution inst) :
    inst.totalRecourse (sapAlgorithm.run inst) ≤ inst.totalRecourse exec :=
  Finset.sum_le_sum fun t _ ↦ sapAlgorithm_stepRecourse_le inst exec t

/-- Upper bound on the step recourse of `SAP` from any augmenting path. -/
theorem sapStep_recourse_le_of_isAugmentingPath {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B_t : BipartiteGraph S C} {c_t : C}
    {M : Finset (S × C)} {p : List (S × C)}
    (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M)
    (hp : IsAugmentingPath B_t M c_t p) :
    (symmDiff M (sapStep B_t c_t M hM)).card ≤ pathEdgeLength p := by
  have hM_B : IsMatching B_t M := hM.1.mono (fun _ _ h ↦ h.2)
  have hM'_max : IsMaxMatching B_t (augmentAlongPath M p) := by
    refine ⟨hp.isMatching_augment hM_B, fun M' hM' ↦ ?_⟩
    rw [hp.card_augment hM_B]
    have hB_eq : B_t = B_t.restrictClients (insert c_t {c | c ≠ c_t}) := by
      ext s c
      simp only [BipartiteGraph.restrictClients_adj, Set.mem_insert_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨by tauto, h⟩, fun h ↦ h.2⟩
    rw [hB_eq] at hM'
    exact hM.card_le_succ_insert hM'
  calc
    (symmDiff M (sapStep B_t c_t M hM)).card
        ≤ (symmDiff M (augmentAlongPath M p)).card := sapStep_recourse_le hM hM'_max
    _ = pathEdgeLength p := hp.card_symmDiff_augment hM_B

/-- Whenever `M` is not already maximum in `B_t`, the step recourse of `SAP` equals the edge
length of some augmenting path in `B_t` with respect to `M` starting at `c_t`. -/
theorem exists_isAugmentingPath_of_sapStep {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C] {B_t : BipartiteGraph S C} {c_t : C}
    {M : Finset (S × C)} (hM : IsMaxMatching (B_t.restrictClients {c | c ≠ c_t}) M)
    (hnot : ¬ IsMaxMatching B_t M) :
    ∃ p : List (S × C),
      IsAugmentingPath B_t M c_t p ∧
      (symmDiff M (sapStep B_t c_t M hM)).card = pathEdgeLength p := by
  classical
  have hM_B : IsMatching B_t M := hM.1.mono (fun _ _ h ↦ h.2)
  unfold sapStep
  rw [dite_eq_right (fun h ↦ (hnot h).elim)]
  have hex : ∃ k : ℕ, ∃ p : List (S × C), IsAugmentingPath B_t M c_t p ∧ p.length = k := by
    obtain ⟨p, hp⟩ := exists_isAugmentingPath_of_not_isMax hM hnot
    exact ⟨p.length, p, hp, rfl⟩
  exact ⟨(Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec.1,
    (Nat.find_spec hex).choose_spec.1.card_symmDiff_augment hM_B⟩

end Papers.arxiv_2608_22524

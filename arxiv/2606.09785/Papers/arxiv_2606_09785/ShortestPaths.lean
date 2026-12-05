module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2606_09785.Algorithms

/-!
# Shortest Paths via Biclique Covers (Section 3.4)

Formalization of Section 3.4 of Cardinal–McCarty–Yuditsky (`main.tex:843-863`):
- `AuxVertex`, `bicliqueDigraphAdj`: the bipartite auxiliary digraph `D` encoding a biclique cover
  `ℬ` of size `s` with two hub vertices `(i, false)` (`α_i`) and `(i, true)` (`β_i`) per biclique.
- `bicliqueDigraph_edge_count`: `D` has exactly `2 * bicliqueCoverSize ℬ` directed edges.
- `bicliqueDigraph_edist_eq_two_mul`: for every biclique cover `ℬ`, distances between original
  vertices in `D` are exactly twice their distances in `G`.
- **Lemma `lem:sssp`** (`bfsFromBicliqueCoverTimeM`, `bfsFromBicliqueCover_timeM_spec`):
  explicit `TimeM ℕ` breadth-first search running in at most `2 * bicliqueCoverSize ℬ + 1` ticks
  and returning exact distances `G.edist r` together with a valid BFS parent tree on `G`.
- **Section 3.4 APSP Theorem** (`fastAPSPAlg`, `fastAPSP_timeM`): randomized algorithm running in
  time `O(n ^ 2 * (log n) ^ 2)` that computes exact all-pairs shortest-path distances `G.edist`
  with failure probability at most `1 / n` on every `n`-vertex graph (`n ≥ 2`) with linear
  neighborhood complexity.
-/

namespace Papers.arxiv_2606_09785

public section

section ShortestPaths

open Cslib.Algorithms.Lean

/-! ### 1. Auxiliary Bipartite Digraph `D` and Distance Doubling -/

/-- Vertices of the auxiliary bipartite digraph `D` for a biclique cover of length `m`:
original vertices `Sum.inl v` plus two hub vertices `Sum.inr (i, false)` (`α_i`) and
`Sum.inr (i, true)` (`β_i`) per biclique `i : Fin m` (`main.tex:853`). -/
abbrev AuxVertex (V : Type*) (m : ℕ) := V ⊕ (Fin m × Bool)

/-- Directed adjacency of the auxiliary bipartite digraph `D` associated to a list of bicliques
`ℬ`: for each biclique `B_i = (A_i, B_i)`, edges run `A_i → (i, false) → B_i` and
`B_i → (i, true) → A_i` (`main.tex:853`). -/
@[expose]
def bicliqueDigraphAdj {V : Type*} {G : SimpleGraph V} (ℬ : List (Biclique G)) :
    AuxVertex V ℬ.length → AuxVertex V ℬ.length → Prop
  | Sum.inl u, Sum.inr (i, false) => u ∈ ℬ[i].left
  | Sum.inr (i, false), Sum.inl v => v ∈ ℬ[i].right
  | Sum.inl v, Sum.inr (i, true) => v ∈ ℬ[i].right
  | Sum.inr (i, true), Sum.inl u => u ∈ ℬ[i].left
  | _, _ => False

instance instDecidableBicliqueDigraphAdj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (ℬ : List (Biclique G)) : DecidableRel (bicliqueDigraphAdj ℬ) := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => exact isFalse id
    | inr h =>
      rcases h with ⟨i, b⟩
      cases b <;> dsimp only [bicliqueDigraphAdj] <;> infer_instance
  | inr h =>
    rcases h with ⟨i, b⟩
    cases y with
    | inl v => cases b <;> dsimp only [bicliqueDigraphAdj] <;> infer_instance
    | inr _ => exact isFalse (by cases b <;> exact id)

private lemma biclique_size_eq_add {V : Type*} {G : SimpleGraph V} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  classical
  rw [← B.card_vertices]
  have hEq : B.vertices = B.left ∪ B.right := by ext v; simp
  rw [hEq, Finset.card_union_of_disjoint B.disjoint]

private lemma sum_biclique_size_fin {V : Type*} {G : SimpleGraph V} (ℬ : List (Biclique G)) :
    (∑ i : Fin ℬ.length, (ℬ[i].left.card + ℬ[i].right.card)) = bicliqueCoverSize ℬ := by
  induction ℬ with
  | nil => simp
  | cons B rest ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, bicliqueCoverSize_cons, biclique_size_eq_add]
    simpa using ih

/-- The sum of out-degrees of all original vertices in `D` equals `bicliqueCoverSize ℬ`. -/
private lemma sum_outdeg_orig {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ℬ : List (Biclique G)) :
    (∑ u : V, (Finset.univ.filter fun h : Fin ℬ.length × Bool ↦
        bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)).card) = bicliqueCoverSize ℬ := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin ℬ.length,
      (∑ b : Bool, ∑ u : V, if bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr (i, b)) then 1 else 0) =
      ℬ[i].left.card + ℬ[i].right.card := fun i ↦ by
    rw [Fintype.sum_bool]
    have hT : (∑ u : V, if bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr (i, true)) then 1 else 0) =
        ℬ[i].right.card := by
      simp only [bicliqueDigraphAdj]
      rw [← Finset.card_filter]
      congr 1; ext u; simp
    have hF : (∑ u : V, if bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr (i, false)) then 1 else 0) =
        ℬ[i].left.card := by
      simp only [bicliqueDigraphAdj]
      rw [← Finset.card_filter]
      congr 1; ext u; simp
    rw [hT, hF, Nat.add_comm]
  simp_rw [hterm]
  exact sum_biclique_size_fin ℬ

/-- The sum of out-degrees of all hub vertices in `D` equals `bicliqueCoverSize ℬ`. -/
private lemma sum_outdeg_hub {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ℬ : List (Biclique G)) :
    (∑ h : Fin ℬ.length × Bool, (Finset.univ.filter fun v : V ↦
        bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)).card) = bicliqueCoverSize ℬ := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : Fin ℬ.length,
      (∑ b : Bool, (Finset.univ.filter fun v : V ↦
          bicliqueDigraphAdj ℬ (Sum.inr (i, b)) (Sum.inl v)).card) =
      ℬ[i].left.card + ℬ[i].right.card := fun i ↦ by
    rw [Fintype.sum_bool]
    have hT : (Finset.univ.filter fun v : V ↦
        bicliqueDigraphAdj ℬ (Sum.inr (i, true)) (Sum.inl v)).card = ℬ[i].left.card := by
      congr 1; ext v; rw [Finset.mem_filter]; simp [bicliqueDigraphAdj]
    have hF : (Finset.univ.filter fun v : V ↦
        bicliqueDigraphAdj ℬ (Sum.inr (i, false)) (Sum.inl v)).card = ℬ[i].right.card := by
      congr 1; ext v; rw [Finset.mem_filter]; simp [bicliqueDigraphAdj]
    rw [hT, hF]
  simp_rw [hterm]
  exact sum_biclique_size_fin ℬ

/-- Exact directed edge count of the auxiliary digraph `D` (`main.tex:853`):
`D` has exactly `2 * bicliqueCoverSize ℬ` directed edges. -/
theorem bicliqueDigraph_edge_count {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ℬ : List (Biclique G)) :
    (∑ x : AuxVertex V ℬ.length,
      (Finset.univ.filter fun y : AuxVertex V ℬ.length ↦ bicliqueDigraphAdj ℬ x y).card) =
    2 * bicliqueCoverSize ℬ := by
  rw [Fintype.sum_sum_type]
  have h1' : ∀ u : V,
      (Finset.univ.filter fun y : AuxVertex V ℬ.length ↦
        bicliqueDigraphAdj ℬ (Sum.inl u) y).card =
      (Finset.univ.filter fun h : Fin ℬ.length × Bool ↦
        bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)).card := fun u ↦ by
    refine (Finset.card_bij (fun h _ ↦ (Sum.inr h : AuxVertex V ℬ.length)) ?_ ?_ ?_).symm
    · intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
    · intro h₁ _ h₂ _ hEq; exact Sum.inr.inj hEq
    · intro y hy
      cases y with
      | inl _ => exact False.elim (Finset.mem_filter.mp hy).2
      | inr h =>
        exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
  have h2' : ∀ h : Fin ℬ.length × Bool,
      (Finset.univ.filter fun y : AuxVertex V ℬ.length ↦
        bicliqueDigraphAdj ℬ (Sum.inr h) y).card =
      (Finset.univ.filter fun v : V ↦
        bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)).card := fun h ↦ by
    refine (Finset.card_bij (fun v _ ↦ (Sum.inl v : AuxVertex V ℬ.length)) ?_ ?_ ?_).symm
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ hEq; exact Sum.inl.inj hEq
    · intro y hy
      cases y with
      | inl v =>
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
      | inr _ =>
        rcases h with ⟨i, b⟩
        exact False.elim (by cases b <;> exact (Finset.mem_filter.mp hy).2)
  simp_rw [h1', h2']
  rw [sum_outdeg_orig, sum_outdeg_hub, two_mul]

/-- A directed walk in a digraph `(α, R)` from `a` to `b`. -/
inductive DigraphWalk {α : Type*} (R : α → α → Prop) : α → α → Type _
  | nil {a : α} : DigraphWalk R a a
  | cons {a b c : α} (h : R a b) (w : DigraphWalk R b c) : DigraphWalk R a c

/-- Length of a directed walk. -/
def DigraphWalk.length {α : Type*} {R : α → α → Prop} : ∀ {a b : α}, DigraphWalk R a b → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ w => w.length + 1

/-- Extended shortest-path distance in a digraph `(α, R)` (`⊤` if unreachable). -/
noncomputable def digraphEdist {α : Type*} (R : α → α → Prop) (a b : α) : ℕ∞ :=
  ⨅ w : DigraphWalk R a b, (w.length : ℕ∞)

/-- Two-step paths in `D` between original vertices coincide with edges of `G` when `ℬ` covers
all edges of `G`. -/
theorem bicliqueDigraph_twoStep_iff_adj {V : Type*} {G : SimpleGraph V} {ℬ : List (Biclique G)}
    (hcov : IsBicliqueCover ℬ) (u v : V) :
    (∃ w : AuxVertex V ℬ.length,
      bicliqueDigraphAdj ℬ (Sum.inl u) w ∧ bicliqueDigraphAdj ℬ w (Sum.inl v)) ↔ G.Adj u v := by
  constructor
  · rintro ⟨w, h1, h2⟩
    cases w with
    | inl _ => exact False.elim h1
    | inr h =>
      rcases h with ⟨i, b⟩
      cases b
      · exact ℬ[i].adj u h1 v h2
      · exact (ℬ[i].adj v h2 u h1).symm
  · intro huv
    obtain ⟨B, hBmem, hBcov⟩ := (isBicliqueCover_iff ℬ).mp hcov huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hBmem
    rcases (ℬ[i].coversEdge_iff u v).mp hBcov with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨Sum.inr (⟨i, hi⟩, false), hu, hv⟩
    · exact ⟨Sum.inr (⟨i, hi⟩, true), hu, hv⟩

/-- Exact distance doubling in the auxiliary digraph `D` (`main.tex:853`):
for every biclique cover `ℬ` of `G` and all `u, v : V`,
`digraphEdist (bicliqueDigraphAdj ℬ) (Sum.inl u) (Sum.inl v) = 2 * G.edist u v`. -/
theorem bicliqueDigraph_edist_eq_two_mul {V : Type*} {G : SimpleGraph V} {ℬ : List (Biclique G)}
    (hcov : IsBicliqueCover ℬ) (u v : V) :
    digraphEdist (bicliqueDigraphAdj ℬ) (Sum.inl u) (Sum.inl v) = 2 * G.edist u v := by
  have hlift : ∀ {x y : V} (p : G.Walk x y),
      ∃ w : DigraphWalk (bicliqueDigraphAdj ℬ) (Sum.inl x) (Sum.inl y),
        w.length = 2 * p.length := by
    intro x y p
    induction p with
    | nil => exact ⟨.nil, rfl⟩
    | @cons a b c hab p ih =>
      obtain ⟨h, h1, h2⟩ := (bicliqueDigraph_twoStep_iff_adj hcov a b).mpr hab
      obtain ⟨w, hw⟩ := ih
      exact ⟨.cons h1 (.cons h2 w), by simp [DigraphWalk.length, hw]; omega⟩
  have hproj : ∀ (k : ℕ) {x y : V}
      (w : DigraphWalk (bicliqueDigraphAdj ℬ) (Sum.inl x) (Sum.inl y)),
      w.length = k → ∃ p : G.Walk x y, 2 * p.length = w.length := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y w hk
      cases w with
      | nil => exact ⟨.nil, rfl⟩
      | @cons _ z _ h1 rest =>
        cases z with
        | inl _ => exact False.elim h1
        | inr hub =>
          cases rest with
          | @cons _ z' _ h2 rest' =>
            cases z' with
            | inr _ =>
              rcases hub with ⟨i, b⟩
              exact False.elim (by cases b <;> exact h2)
            | inl x' =>
              have hadj : G.Adj x x' :=
                (bicliqueDigraph_twoStep_iff_adj hcov x x').mp ⟨Sum.inr hub, h1, h2⟩
              have hlt : rest'.length < k := by simp [DigraphWalk.length] at hk; omega
              obtain ⟨p', hp'⟩ := ih rest'.length hlt rest' rfl
              exact ⟨.cons hadj p', by simp [DigraphWalk.length]; omega⟩
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, digraphEdist]
    by_cases hreach : G.Reachable u v
    · rw [← SimpleGraph.edist_eq_sInf]
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      rw [← hreach.coe_dist_eq_edist, ← hp]
      obtain ⟨w, hw⟩ := hlift p
      calc (⨅ w' : DigraphWalk (bicliqueDigraphAdj ℬ) (Sum.inl u) (Sum.inl v),
              (w'.length : ℕ∞))
          ≤ (w.length : ℕ∞) := iInf_le _ w
        _ = 2 * (p.length : ℕ∞) := by rw [hw]; push_cast; rfl
    · rw [← SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_top_of_not_reachable hreach,
        ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
      exact le_top
  · rw [digraphEdist]
    refine le_iInf fun w ↦ ?_
    obtain ⟨p, hp⟩ := hproj w.length w rfl
    have hle : G.edist u v ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
    calc 2 * G.edist u v ≤ 2 * (p.length : ℕ∞) := by gcongr
      _ = ((2 * p.length : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (w.length : ℕ∞) := by rw [hp]

/-! ### 2. Explicit `O(s)`-Time BFS Algorithm (`lem:sssp`) -/

/-- Output of breadth-first search from a root vertex `r`: exact extended distances and a BFS
parent pointer map. -/
@[ext]
structure BFSResult (n : ℕ) where
  /-- Shortest-path distance from the root (`⊤` if unreachable). -/
  dist : Fin n → ℕ∞
  /-- Parent pointer in the BFS tree (`none` for the root and unreachable vertices). -/
  parent : Fin n → Option (Fin n)

/-- Specification of a valid breadth-first search tree rooted at `r` in `G` (`main.tex:850`). -/
def IsBFSTree {V : Type*} (G : SimpleGraph V) (r : V) (dist : V → ℕ∞)
    (parent : V → Option V) : Prop :=
  (∀ v : V, dist v = G.edist r v) ∧
  parent r = none ∧
  (∀ v : V, v ≠ r → ((parent v).isSome ↔ G.Reachable r v)) ∧
  (∀ (v p : V), parent v = some p → G.Adj p v ∧ G.edist r v = G.edist r p + 1)

/-- Out-neighbor list of `Sum.inl u` in `D` (hubs `(i, false)` with `u ∈ B_i.left` and
`(i, true)` with `u ∈ B_i.right`). -/
private def vertexHubsList {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (u : Fin n) : List (Fin ℬ.length × Bool) :=
  (List.finRange ℬ.length).flatMap fun i ↦
    (if u ∈ ℬ[i].left then [(i, false)] else []) ++
    (if u ∈ ℬ[i].right then [(i, true)] else [])

private lemma mem_vertexHubsList {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (u : Fin n) (h : Fin ℬ.length × Bool) :
    h ∈ vertexHubsList ℬ u ↔ bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h) := by
  rcases h with ⟨i, b⟩
  simp only [vertexHubsList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
  cases b
  · constructor
    · rintro ⟨j, hj⟩
      rcases hj with hL | hR
      · split_ifs at hL with hu
        · simp only [List.mem_singleton, Prod.mk.injEq, and_true] at hL
          subst hL; exact hu
        · simp at hL
      · split_ifs at hR with hu <;> simp at hR
    · intro hu
      refine ⟨i, Or.inl ?_⟩
      simp [bicliqueDigraphAdj] at hu
      simp [hu]
  · constructor
    · rintro ⟨j, hj⟩
      rcases hj with hL | hR
      · split_ifs at hL with hu <;> simp at hL
      · split_ifs at hR with hu
        · simp only [List.mem_singleton, Prod.mk.injEq, and_true] at hR
          subst hR; exact hu
        · simp at hR
    · intro hu
      refine ⟨i, Or.inr ?_⟩
      simp [bicliqueDigraphAdj] at hu
      simp [hu]

private lemma vertexHubsList_nodup {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (u : Fin n) : (vertexHubsList ℬ u).Nodup := by
  rw [vertexHubsList, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · by_cases hL : u ∈ ℬ[i.1].left <;> by_cases hR : u ∈ ℬ[i.1].right <;> simp [hL, hR]
  · refine (List.nodup_finRange ℬ.length).imp_of_mem fun {i j} _ _ hij x hx₁ hx₂ ↦ ?_
    have hi : x.1 = i := by
      rcases List.mem_append.mp hx₁ with h | h <;> split_ifs at h
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
      · exact False.elim (List.not_mem_nil h)
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
      · exact False.elim (List.not_mem_nil h)
    have hj : x.1 = j := by
      rcases List.mem_append.mp hx₂ with h | h <;> split_ifs at h
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
      · exact False.elim (List.not_mem_nil h)
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
      · exact False.elim (List.not_mem_nil h)
    exact hij (hi.symm.trans hj)

private lemma vertexHubsList_length {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (u : Fin n) :
    (vertexHubsList ℬ u).length =
      (Finset.univ.filter fun h : Fin ℬ.length × Bool ↦
        bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)).card := by
  rw [← List.toFinset_card_of_nodup (vertexHubsList_nodup ℬ u)]
  congr 1
  ext h
  simp [mem_vertexHubsList]

/-- Out-neighbor list of a hub `Sum.inr h` in `D`. -/
private def hubOutList {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (h : Fin ℬ.length × Bool) : List (Fin n) :=
  if h.2 then ℬ[h.1].left.sort (· ≤ ·) else ℬ[h.1].right.sort (· ≤ ·)

private lemma mem_hubOutList {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (h : Fin ℬ.length × Bool) (v : Fin n) :
    v ∈ hubOutList ℬ h ↔ bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v) := by
  rcases h with ⟨i, b⟩
  cases b <;> simp [hubOutList, bicliqueDigraphAdj]

private lemma hubOutList_length {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (h : Fin ℬ.length × Bool) :
    (hubOutList ℬ h).length =
      (Finset.univ.filter fun v : Fin n ↦
        bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)).card := by
  rcases h with ⟨i, b⟩
  cases b <;> simp only [hubOutList, Bool.false_eq_true, ↓reduceIte, Finset.length_sort]
  · congr 1; ext v; rw [Finset.mem_filter]; simp [bicliqueDigraphAdj]
  · congr 1; ext v; rw [Finset.mem_filter]; simp [bicliqueDigraphAdj]

/-- Half-step 1 (inner loop): scan the outgoing hubs of a single frontier vertex `u`. -/
private def scanVertexHubsTimeM {n m : ℕ} (u : Fin n) (hubs : List (Fin m × Bool))
    (usedHubs : Finset (Fin m × Bool)) (accHubs : List (Fin m × Bool))
    (wit : Fin m × Bool → Fin n) :
    TimeM ℕ (Finset (Fin m × Bool) × List (Fin m × Bool) × (Fin m × Bool → Fin n)) :=
  match hubs with
  | [] => pure (usedHubs, accHubs, wit)
  | h :: rest => do
      TimeM.tick 1
      if h ∈ usedHubs then
        scanVertexHubsTimeM u rest usedHubs accHubs wit
      else
        scanVertexHubsTimeM u rest (insert h usedHubs) (h :: accHubs) (Function.update wit h u)

private lemma scanVertexHubsTimeM_time {n m : ℕ} (u : Fin n) (hubs : List (Fin m × Bool))
    (usedHubs : Finset (Fin m × Bool)) (accHubs : List (Fin m × Bool))
    (wit : Fin m × Bool → Fin n) :
    (scanVertexHubsTimeM u hubs usedHubs accHubs wit).time = hubs.length := by
  induction hubs generalizing usedHubs accHubs wit with
  | nil => simp [scanVertexHubsTimeM]
  | cons h rest ih =>
    simp only [scanVertexHubsTimeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private lemma scanVertexHubsTimeM_spec {n m : ℕ} {G : SimpleGraph (Fin n)} {ℬ : List (Biclique G)}
    (_hm : m = ℬ.length) (u : Fin n) (hubs : List (Fin m × Bool))
    (usedHubs : Finset (Fin m × Bool)) (accHubs : List (Fin m × Bool))
    (wit : Fin m × Bool → Fin n)
    (hnd : accHubs.Nodup) (hsub : ∀ h ∈ accHubs, h ∈ usedHubs)
    (hwit_inv : ∀ h ∈ accHubs, ∃ w, wit h = w) :
    let res := (scanVertexHubsTimeM u hubs usedHubs accHubs wit).ret
    res.2.1.Nodup ∧
    (∀ h, h ∈ res.1 ↔ h ∈ usedHubs ∨ h ∈ hubs) ∧
    (∀ h, h ∈ res.2.1 ↔ h ∈ accHubs ∨ (h ∈ hubs ∧ h ∉ usedHubs)) ∧
    (∀ h ∈ res.2.1, (h ∈ accHubs ∧ res.2.2 h = wit h) ∨
      (h ∉ accHubs ∧ h ∈ hubs ∧ res.2.2 h = u)) := by
  induction hubs generalizing usedHubs accHubs wit with
  | nil =>
    refine ⟨hnd, fun h ↦ by simp [scanVertexHubsTimeM], fun h ↦ by simp [scanVertexHubsTimeM],
      fun h hh ↦ Or.inl ⟨hh, rfl⟩⟩
  | cons x rest ih =>
    simp only [scanVertexHubsTimeM, TimeM.ret_bind]
    by_cases hx : x ∈ usedHubs
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih usedHubs accHubs wit hnd hsub hwit_inv
      refine ⟨h1, fun h ↦ ?_, fun h ↦ ?_, fun h hh ↦ ?_⟩
      · rw [h2 h]; simp only [List.mem_cons]
        constructor
        · rintro (hu | hr)
          · exact Or.inl hu
          · exact Or.inr (Or.inr hr)
        · rintro (hu | (rfl | hr))
          · exact Or.inl hu
          · exact Or.inl hx
          · exact Or.inr hr
      · rw [h3 h]; simp only [List.mem_cons]
        constructor
        · rintro (ha | ⟨hr, hnu⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hnu⟩
        · rintro (ha | ⟨rfl | hr, hnu⟩)
          · exact Or.inl ha
          · exact absurd hx hnu
          · exact Or.inr ⟨hr, hnu⟩
      · rcases h4 h hh with ⟨ha, hw⟩ | ⟨hna, hr, hw⟩
        · exact Or.inl ⟨ha, hw⟩
        · exact Or.inr ⟨hna, List.mem_cons_of_mem _ hr, hw⟩
    · simp only [hx, ↓reduceIte]
      have hx_not_acc : x ∉ accHubs := fun h ↦ hx (hsub x h)
      have hnd' : (x :: accHubs).Nodup := List.nodup_cons.mpr ⟨hx_not_acc, hnd⟩
      have hsub' : ∀ h ∈ x :: accHubs, h ∈ insert x usedHubs := fun h hh ↦ by
        rcases List.mem_cons.mp hh with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub h ha)
      have hwit' : ∀ h ∈ x :: accHubs, ∃ w, Function.update wit x u h = w := fun h _ ↦ ⟨_, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih (insert x usedHubs) (x :: accHubs) (Function.update wit x u) hnd' hsub' hwit'
      refine ⟨h1, fun h ↦ ?_, fun h ↦ ?_, fun h hh ↦ ?_⟩
      · rw [h2 h]; simp only [Finset.mem_insert, List.mem_cons]; tauto
      · rw [h3 h]; simp only [List.mem_cons, Finset.mem_insert, not_or]
        constructor
        · rintro ((rfl | ha) | ⟨hr, hnx, hnu⟩)
          · exact Or.inr ⟨Or.inl rfl, hx⟩
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hnu⟩
        · rintro (ha | ⟨rfl | hr, hnu⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · by_cases hEq : h = x
            · subst hEq; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, hEq, hnu⟩
      · rcases h4 h hh with ⟨ha, hw⟩ | ⟨hna, hr, hw⟩
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inr ⟨hx_not_acc, List.mem_cons_self, by rw [hw, Function.update_self]⟩
          · have hne : h ≠ x := fun hEq ↦ hx_not_acc (hEq ▸ ha')
            exact Or.inl ⟨ha', by rw [hw, Function.update_of_ne hne]⟩
        · have hna' : h ∉ accHubs := fun h' ↦ hna (List.mem_cons_of_mem _ h')
          exact Or.inr ⟨hna', List.mem_cons_of_mem _ hr, hw⟩

/-- Half-step 1: expand all vertices in `frontier` to newly discovered biclique hubs. -/
private def expandFrontierTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (frontier : List (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
    (accHubs : List (Fin ℬ.length × Bool)) (wit : Fin ℬ.length × Bool → Fin n) :
    TimeM ℕ (Finset (Fin ℬ.length × Bool) × List (Fin ℬ.length × Bool) ×
      (Fin ℬ.length × Bool → Fin n)) :=
  match frontier with
  | [] => pure (usedHubs, accHubs, wit)
  | u :: rest => do
      let (usedHubs', accHubs', wit') ←
        scanVertexHubsTimeM u (vertexHubsList ℬ u) usedHubs accHubs wit
      expandFrontierTimeM ℬ rest usedHubs' accHubs' wit'

private lemma expandFrontierTimeM_time {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (frontier : List (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
    (accHubs : List (Fin ℬ.length × Bool)) (wit : Fin ℬ.length × Bool → Fin n) :
    (expandFrontierTimeM ℬ frontier usedHubs accHubs wit).time =
      (frontier.map fun u ↦ (vertexHubsList ℬ u).length).sum := by
  induction frontier generalizing usedHubs accHubs wit with
  | nil => simp [expandFrontierTimeM]
  | cons u rest ih =>
    simp only [expandFrontierTimeM, TimeM.time_bind, scanVertexHubsTimeM_time, ih, List.map_cons,
      List.sum_cons]

private lemma expandFrontierTimeM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (frontier : List (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
    (wit₀ : Fin ℬ.length × Bool → Fin n) :
    let res := (expandFrontierTimeM ℬ frontier usedHubs [] wit₀).ret
    res.2.1.Nodup ∧
    (∀ h, h ∈ res.1 ↔ h ∈ usedHubs ∨
      ∃ u ∈ frontier, bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)) ∧
    (∀ h, h ∈ res.2.1 ↔ h ∉ usedHubs ∧
      ∃ u ∈ frontier, bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)) ∧
    (∀ h ∈ res.2.1, res.2.2 h ∈ frontier ∧
      bicliqueDigraphAdj ℬ (Sum.inl (res.2.2 h)) (Sum.inr h)) := by
  have hgen : ∀ (F : List (Fin n)) (U : Finset (Fin ℬ.length × Bool))
      (A : List (Fin ℬ.length × Bool)) (W : Fin ℬ.length × Bool → Fin n),
      A.Nodup → (∀ h ∈ A, h ∈ U) →
      (let res := (expandFrontierTimeM ℬ F U A W).ret
       res.2.1.Nodup ∧
       (∀ h, h ∈ res.1 ↔ h ∈ U ∨ ∃ u ∈ F, bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)) ∧
       (∀ h, h ∈ res.2.1 ↔ h ∈ A ∨ (h ∉ U ∧
         ∃ u ∈ F, bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h))) ∧
       (∀ h ∈ res.2.1, (h ∈ A ∧ res.2.2 h = W h) ∨
         (h ∉ A ∧ res.2.2 h ∈ F ∧ bicliqueDigraphAdj ℬ (Sum.inl (res.2.2 h)) (Sum.inr h)))) := by
    intro F
    induction F with
    | nil =>
      intro U A W hnd hsub
      refine ⟨hnd, fun h ↦ by simp [expandFrontierTimeM], fun h ↦ by simp [expandFrontierTimeM],
        fun h hh ↦ Or.inl ⟨hh, rfl⟩⟩
    | cons u rest ih =>
      intro U A W hnd hsub
      simp only [expandFrontierTimeM, TimeM.ret_bind]
      obtain ⟨hnd1, hU1, hA1, hW1⟩ :=
        scanVertexHubsTimeM_spec (ℬ := ℬ) rfl u (vertexHubsList ℬ u) U A W hnd hsub
          (fun _ _ ↦ ⟨_, rfl⟩)
      set r1 := (scanVertexHubsTimeM u (vertexHubsList ℬ u) U A W).ret
      have hsub1 : ∀ h ∈ r1.2.1, h ∈ r1.1 := fun h hh ↦ by
        rw [hU1]; rcases (hA1 h).mp hh with ha | ⟨hr, _⟩
        · exact Or.inl (hsub h ha)
        · exact Or.inr hr
      obtain ⟨hnd2, hU2, hA2, hW2⟩ := ih r1.1 r1.2.1 r1.2.2 hnd1 hsub1
      refine ⟨hnd2, fun h ↦ ?_, fun h ↦ ?_, fun h hh ↦ ?_⟩
      · rw [hU2 h, hU1 h, mem_vertexHubsList]
        simp only [List.mem_cons, exists_eq_or_imp]; tauto
      · rw [hA2 h, hA1 h, hU1 h, mem_vertexHubsList]
        simp only [List.mem_cons, exists_eq_or_imp, not_or]
        constructor
        · rintro ((ha | ⟨hu, hnU⟩) | ⟨⟨hnU, _⟩, hex⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨hnU, Or.inl hu⟩
          · exact Or.inr ⟨hnU, Or.inr hex⟩
        · rintro (ha | ⟨hnU, hu | hex⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨hu, hnU⟩)
          · by_cases hu : bicliqueDigraphAdj ℬ (Sum.inl u) (Sum.inr h)
            · exact Or.inl (Or.inr ⟨hu, hnU⟩)
            · exact Or.inr ⟨⟨hnU, hu⟩, hex⟩
      · rcases hW2 h hh with ⟨hA', hEq⟩ | ⟨hnA', hmem, hadj⟩
        · rcases hW1 h hA' with ⟨hA0, hEq0⟩ | ⟨hnA0, hmem0, hEq0⟩
          · exact Or.inl ⟨hA0, hEq.trans hEq0⟩
          · exact Or.inr ⟨hnA0, by rw [hEq, hEq0]; exact List.mem_cons_self,
              by rw [hEq, hEq0]; exact (mem_vertexHubsList ℬ u h).mp hmem0⟩
        · have hnA0 : h ∉ A := fun h0 ↦ hnA' ((hA1 h).mpr (Or.inl h0))
          exact Or.inr ⟨hnA0, List.mem_cons_of_mem _ hmem, hadj⟩
  obtain ⟨h1, h2, h3, h4⟩ := hgen frontier usedHubs [] wit₀ List.nodup_nil (fun _ h ↦ nomatch h)
  refine ⟨h1, h2, fun h ↦ by simpa using h3 h, fun h hh ↦ ?_⟩
  rcases h4 h hh with ⟨h0, _⟩ | ⟨_, hmem, hadj⟩
  · exact nomatch h0
  · exact ⟨hmem, hadj⟩

/-- Half-step 2 (inner loop): scan the outgoing original vertices of a single hub `h`. -/
private def scanHubOutTimeM {n : ℕ} (p : Fin n) (depth : ℕ) (outs : List (Fin n))
    (visited : Finset (Fin n)) (accFront : List (Fin n)) (dist : Fin n → ℕ∞)
    (parent : Fin n → Option (Fin n)) :
    TimeM ℕ (Finset (Fin n) × List (Fin n) × (Fin n → ℕ∞) × (Fin n → Option (Fin n))) :=
  match outs with
  | [] => pure (visited, accFront, dist, parent)
  | v :: rest => do
      TimeM.tick 1
      if v ∈ visited then
        scanHubOutTimeM p depth rest visited accFront dist parent
      else
        scanHubOutTimeM p depth rest (insert v visited) (v :: accFront)
          (Function.update dist v ((depth + 1 : ℕ) : ℕ∞))
          (Function.update parent v (some p))

private lemma scanHubOutTimeM_time {n : ℕ} (p : Fin n) (depth : ℕ) (outs : List (Fin n))
    (visited : Finset (Fin n)) (accFront : List (Fin n)) (dist : Fin n → ℕ∞)
    (parent : Fin n → Option (Fin n)) :
    (scanHubOutTimeM p depth outs visited accFront dist parent).time = outs.length := by
  induction outs generalizing visited accFront dist parent with
  | nil => simp [scanHubOutTimeM]
  | cons v rest ih =>
    simp only [scanHubOutTimeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private lemma scanHubOutTimeM_spec {n : ℕ} (p : Fin n) (depth : ℕ) (outs : List (Fin n))
    (visited : Finset (Fin n)) (accFront : List (Fin n)) (dist : Fin n → ℕ∞)
    (parent : Fin n → Option (Fin n))
    (hnd : accFront.Nodup) (hsub : ∀ v ∈ accFront, v ∈ visited) :
    let res := (scanHubOutTimeM p depth outs visited accFront dist parent).ret
    res.2.1.Nodup ∧
    (∀ v, v ∈ res.1 ↔ v ∈ visited ∨ v ∈ outs) ∧
    (∀ v, v ∈ res.2.1 ↔ v ∈ accFront ∨ (v ∈ outs ∧ v ∉ visited)) ∧
    (∀ v, (v ∉ outs ∨ v ∈ visited) → res.2.2.1 v = dist v ∧ res.2.2.2 v = parent v) ∧
    (∀ v, v ∈ outs → v ∉ visited →
      res.2.2.1 v = ((depth + 1 : ℕ) : ℕ∞) ∧ res.2.2.2 v = some p) := by
  induction outs generalizing visited accFront dist parent with
  | nil =>
    refine ⟨hnd, fun v ↦ by simp [scanHubOutTimeM], fun v ↦ by simp [scanHubOutTimeM],
      fun v _ ↦ ⟨rfl, rfl⟩, fun _ h ↦ nomatch h⟩
  | cons x rest ih =>
    simp only [scanHubOutTimeM, TimeM.ret_bind]
    by_cases hx : x ∈ visited
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih visited accFront dist parent hnd hsub
      refine ⟨h1, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hvo hnv ↦ ?_⟩
      · rw [h2 v]; simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | (rfl | h))
          · exact Or.inl h
          · exact Or.inl hx
          · exact Or.inr h
      · rw [h3 v]; simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨hr, hnv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hr, hnv⟩
        · rintro (h | ⟨rfl | hr, hnv⟩)
          · exact Or.inl h
          · exact absurd hx hnv
          · exact Or.inr ⟨hr, hnv⟩
      · refine h4 v ?_
        rcases hv with hno | hv
        · exact Or.inl fun hr ↦ hno (List.mem_cons_of_mem _ hr)
        · exact Or.inr hv
      · rcases List.mem_cons.mp hvo with rfl | hr
        · exact absurd hx hnv
        · exact h5 v hr hnv
    · simp only [hx, ↓reduceIte]
      have hx_not_acc : x ∉ accFront := fun h ↦ hx (hsub x h)
      have hnd' : (x :: accFront).Nodup := List.nodup_cons.mpr ⟨hx_not_acc, hnd⟩
      have hsub' : ∀ v ∈ x :: accFront, v ∈ insert x visited := fun v hv ↦ by
        rcases List.mem_cons.mp hv with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub v ha)
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        ih (insert x visited) (x :: accFront)
          (Function.update dist x ((depth + 1 : ℕ) : ℕ∞))
          (Function.update parent x (some p)) hnd' hsub'
      refine ⟨h1, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hvo hnv ↦ ?_⟩
      · rw [h2 v]; simp only [Finset.mem_insert, List.mem_cons]; tauto
      · rw [h3 v]; simp only [List.mem_cons, Finset.mem_insert, not_or]
        constructor
        · rintro ((rfl | ha) | ⟨hr, hnx, hnv⟩)
          · exact Or.inr ⟨Or.inl rfl, hx⟩
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hnv⟩
        · rintro (ha | ⟨rfl | hr, hnv⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · by_cases hEq : v = x
            · subst hEq; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, hEq, hnv⟩
      · have hv_ne : v ≠ x := fun hEq ↦ by
          subst hEq; rcases hv with hno | hv
          · exact hno List.mem_cons_self
          · exact hx hv
        have hkeep : v ∉ rest ∨ v ∈ insert x visited := by
          rcases hv with hno | hv
          · exact Or.inl fun hr ↦ hno (List.mem_cons_of_mem _ hr)
          · exact Or.inr (Finset.mem_insert_of_mem hv)
        obtain ⟨hd, hp⟩ := h4 v hkeep
        rw [hd, hp, Function.update_of_ne hv_ne, Function.update_of_ne hv_ne]
        exact ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp hvo with rfl | hr
        · obtain ⟨hd, hp⟩ := h4 v (Or.inr (Finset.mem_insert_self _ _))
          rw [hd, hp, Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
        · by_cases hEq : v = x
          · subst hEq
            obtain ⟨hd, hp⟩ := h4 v (Or.inr (Finset.mem_insert_self _ _))
            rw [hd, hp, Function.update_self, Function.update_self]
            exact ⟨rfl, rfl⟩
          · exact h5 v hr (by simp [hEq, hnv])

/-- Half-step 2: expand all newly discovered hubs to the next BFS frontier in `G`. -/
private def expandHubsTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (hubs : List (Fin ℬ.length × Bool)) (wit : Fin ℬ.length × Bool → Fin n) (depth : ℕ)
    (visited : Finset (Fin n)) (accFront : List (Fin n)) (dist : Fin n → ℕ∞)
    (parent : Fin n → Option (Fin n)) :
    TimeM ℕ (Finset (Fin n) × List (Fin n) × (Fin n → ℕ∞) × (Fin n → Option (Fin n))) :=
  match hubs with
  | [] => pure (visited, accFront, dist, parent)
  | h :: rest => do
      let (visited', accFront', dist', parent') ←
        scanHubOutTimeM (wit h) depth (hubOutList ℬ h) visited accFront dist parent
      expandHubsTimeM ℬ rest wit depth visited' accFront' dist' parent'

private lemma expandHubsTimeM_time {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (hubs : List (Fin ℬ.length × Bool)) (wit : Fin ℬ.length × Bool → Fin n) (depth : ℕ)
    (visited : Finset (Fin n)) (accFront : List (Fin n)) (dist : Fin n → ℕ∞)
    (parent : Fin n → Option (Fin n)) :
    (expandHubsTimeM ℬ hubs wit depth visited accFront dist parent).time =
      (hubs.map fun h ↦ (hubOutList ℬ h).length).sum := by
  induction hubs generalizing visited accFront dist parent with
  | nil => simp [expandHubsTimeM]
  | cons h rest ih =>
    simp only [expandHubsTimeM, TimeM.time_bind, scanHubOutTimeM_time, ih, List.map_cons,
      List.sum_cons]

private lemma expandHubsTimeM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (hubs : List (Fin ℬ.length × Bool)) (wit : Fin ℬ.length × Bool → Fin n) (depth : ℕ)
    (visited : Finset (Fin n)) (dist : Fin n → ℕ∞) (parent : Fin n → Option (Fin n)) :
    let res := (expandHubsTimeM ℬ hubs wit depth visited [] dist parent).ret
    res.2.1.Nodup ∧
    (∀ v, v ∈ res.1 ↔ v ∈ visited ∨
      ∃ h ∈ hubs, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) ∧
    (∀ v, v ∈ res.2.1 ↔ v ∉ visited ∧
      ∃ h ∈ hubs, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) ∧
    (∀ v, v ∉ res.2.1 → res.2.2.1 v = dist v ∧ res.2.2.2 v = parent v) ∧
    (∀ v ∈ res.2.1, res.2.2.1 v = ((depth + 1 : ℕ) : ℕ∞) ∧
      ∃ h ∈ hubs, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v) ∧ res.2.2.2 v = some (wit h)) := by
  have hgen : ∀ (H : List (Fin ℬ.length × Bool)) (V : Finset (Fin n)) (A : List (Fin n))
      (D : Fin n → ℕ∞) (P : Fin n → Option (Fin n)),
      A.Nodup → (∀ v ∈ A, v ∈ V) →
      (let res := (expandHubsTimeM ℬ H wit depth V A D P).ret
       res.2.1.Nodup ∧
       (∀ v, v ∈ res.1 ↔ v ∈ V ∨ ∃ h ∈ H, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) ∧
       (∀ v, v ∈ res.2.1 ↔ v ∈ A ∨ (v ∉ V ∧
         ∃ h ∈ H, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v))) ∧
       (∀ v, v ∈ V ∨ (∀ h ∈ H, ¬ bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) →
         res.2.2.1 v = D v ∧ res.2.2.2 v = P v) ∧
       (∀ v, v ∉ V → (∃ h ∈ H, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) →
         res.2.2.1 v = ((depth + 1 : ℕ) : ℕ∞) ∧
         ∃ h ∈ H, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v) ∧ res.2.2.2 v = some (wit h))) := by
    intro H
    induction H with
    | nil =>
      intro V A D P hnd hsub
      refine ⟨hnd, fun v ↦ by simp [expandHubsTimeM], fun v ↦ by simp [expandHubsTimeM],
        fun v _ ↦ ⟨rfl, rfl⟩, fun _ _ ⟨_, h, _⟩ ↦ nomatch h⟩
    | cons h rest ih =>
      intro V A D P hnd hsub
      simp only [expandHubsTimeM, TimeM.ret_bind]
      obtain ⟨hnd1, hV1, hA1, hkeep1, hnew1⟩ :=
        scanHubOutTimeM_spec (wit h) depth (hubOutList ℬ h) V A D P hnd hsub
      set r1 := (scanHubOutTimeM (wit h) depth (hubOutList ℬ h) V A D P).ret
      have hsub1 : ∀ v ∈ r1.2.1, v ∈ r1.1 := fun v hv ↦ by
        rw [hV1]; rcases (hA1 v).mp hv with ha | ⟨hr, _⟩
        · exact Or.inl (hsub v ha)
        · exact Or.inr hr
      obtain ⟨hnd2, hV2, hA2, hkeep2, hnew2⟩ := ih r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hnd1 hsub1
      refine ⟨hnd2, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hnv hex ↦ ?_⟩
      · rw [hV2 v, hV1 v, mem_hubOutList]
        simp only [List.mem_cons, exists_eq_or_imp]; tauto
      · rw [hA2 v, hA1 v, hV1 v, mem_hubOutList]
        simp only [List.mem_cons, exists_eq_or_imp, not_or]
        constructor
        · rintro ((ha | ⟨hh, hnV⟩) | ⟨⟨hnV, _⟩, hex⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨hnV, Or.inl hh⟩
          · exact Or.inr ⟨hnV, Or.inr hex⟩
        · rintro (ha | ⟨hnV, hh | hex⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨hh, hnV⟩)
          · by_cases hh : bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)
            · exact Or.inl (Or.inr ⟨hh, hnV⟩)
            · exact Or.inr ⟨⟨hnV, hh⟩, hex⟩
      · rcases hv with hvV | hno
        · obtain ⟨hd2, hp2⟩ := hkeep2 v (Or.inl ((hV1 v).mpr (Or.inl hvV)))
          obtain ⟨hd1, hp1⟩ := hkeep1 v (Or.inr hvV)
          exact ⟨hd2.trans hd1, hp2.trans hp1⟩
        · have hnh : v ∉ hubOutList ℬ h := fun hm ↦
            hno h List.mem_cons_self ((mem_hubOutList ℬ h v).mp hm)
          obtain ⟨hd2, hp2⟩ := hkeep2 v (Or.inr fun h' hh' ↦ hno h' (List.mem_cons_of_mem _ hh'))
          obtain ⟨hd1, hp1⟩ := hkeep1 v (Or.inl hnh)
          exact ⟨hd2.trans hd1, hp2.trans hp1⟩
      · by_cases hh : bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)
        · have hv_in : v ∈ r1.1 := (hV1 v).mpr (Or.inr ((mem_hubOutList ℬ h v).mpr hh))
          obtain ⟨hd2, hp2⟩ := hkeep2 v (Or.inl hv_in)
          obtain ⟨hd1, hp1⟩ := hnew1 v ((mem_hubOutList ℬ h v).mpr hh) hnv
          exact ⟨hd2.trans hd1, h, List.mem_cons_self, hh, hp2.trans hp1⟩
        · have hnv1 : v ∉ r1.1 := by
            rw [hV1 v, mem_hubOutList]; push Not; exact ⟨hnv, hh⟩
          have hex' : ∃ h' ∈ rest, bicliqueDigraphAdj ℬ (Sum.inr h') (Sum.inl v) := by
            obtain ⟨h', hh', hadj⟩ := hex
            rcases List.mem_cons.mp hh' with rfl | hr
            · exact absurd hadj hh
            · exact ⟨h', hr, hadj⟩
          obtain ⟨hd2, h', hh', hadj, hp2⟩ := hnew2 v hnv1 hex'
          exact ⟨hd2, h', List.mem_cons_of_mem _ hh', hadj, hp2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    hgen hubs visited [] dist parent List.nodup_nil (fun _ h ↦ nomatch h)
  refine ⟨h1, h2, fun v ↦ by simpa using h3 v, fun v hnv ↦ ?_, fun v hv ↦ ?_⟩
  · have hnv' : ¬ (v ∉ visited ∧ ∃ h ∈ hubs, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v)) := by
      simpa using (h3 v).not.mp hnv
    refine h4 v ?_
    by_cases hv : v ∈ visited
    · exact Or.inl hv
    · exact Or.inr fun h hh hadj ↦ hnv' ⟨hv, h, hh, hadj⟩
  · have ⟨hnv, hex⟩ : v ∉ visited ∧ ∃ h ∈ hubs, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v) := by
      simpa using (h3 v).mp hv
    exact h5 v hnv hex

/-- Level-by-level BFS loop over the auxiliary digraph `D`. -/
private def bfsLoopTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G)) (r : Fin n)
    (fuel depth : ℕ) (visited : Finset (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
    (frontier : List (Fin n)) (dist : Fin n → ℕ∞) (parent : Fin n → Option (Fin n)) :
    TimeM ℕ (BFSResult n) :=
  match fuel with
  | 0 => pure ⟨dist, parent⟩
  | fuel + 1 =>
    if frontier.isEmpty then
      pure ⟨dist, parent⟩
    else do
      let (usedHubs', newHubs, wit) ← expandFrontierTimeM ℬ frontier usedHubs [] (fun _ ↦ r)
      let (visited', nextFrontier, dist', parent') ←
        expandHubsTimeM ℬ newHubs wit depth visited [] dist parent
      bfsLoopTimeM ℬ r fuel (depth + 1) visited' usedHubs' nextFrontier dist' parent'

/-- **Lemma `lem:sssp` algorithm** (`main.tex:848-854`):
computes the breadth-first search tree and exact distances from root `r : Fin n` given a biclique
cover `ℬ` of `G`, in at most `2 * bicliqueCoverSize ℬ + 1` ticks. -/
def bfsFromBicliqueCoverTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (r : Fin n) : TimeM ℕ (BFSResult n) := do
  TimeM.tick 1
  bfsLoopTimeM ℬ r n 0 {r} ∅ [r] (fun v ↦ if v = r then 0 else ⊤) (fun _ ↦ none)

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma bfsLoopTimeM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (r : Fin n) (fuel : ℕ) :
    ∀ (depth : ℕ) (visited : Finset (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
      (frontier : List (Fin n)) (dist : Fin n → ℕ∞) (parent : Fin n → Option (Fin n)),
      frontier.Nodup → (∀ u ∈ frontier, u ∈ visited) →
      (bfsLoopTimeM ℬ r fuel depth visited usedHubs frontier dist parent).time ≤
        (∑ u ∈ (Finset.univ \ visited) ∪ frontier.toFinset, (vertexHubsList ℬ u).length) +
        (∑ h ∈ Finset.univ \ usedHubs, (hubOutList ℬ h).length) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _
    simp [bfsLoopTimeM]
  | succ fuel ih =>
    intro depth visited usedHubs frontier dist parent hnd hsub
    simp only [bfsLoopTimeM]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, expandFrontierTimeM_time, expandHubsTimeM_time]
      obtain ⟨hndH, hU', hHmem, _⟩ := expandFrontierTimeM_spec ℬ frontier usedHubs (fun _ ↦ r)
      set r1 := (expandFrontierTimeM ℬ frontier usedHubs [] (fun _ ↦ r)).ret
      obtain ⟨hndF', hV', hF'mem, _, _⟩ :=
        expandHubsTimeM_spec ℬ r1.2.1 r1.2.2 depth visited dist parent
      set r2 := (expandHubsTimeM ℬ r1.2.1 r1.2.2 depth visited [] dist parent).ret
      have hsub' : ∀ v ∈ r2.2.1, v ∈ r2.1 := fun v hv ↦ by
        rw [hV' v]; exact Or.inr ((hF'mem v).mp hv).2
      have hrec := ih (depth + 1) r2.1 r1.1 r2.2.1 r2.2.2.1 r2.2.2.2 hndF' hsub'
      have hF_sum : (frontier.map fun u ↦ (vertexHubsList ℬ u).length).sum =
          ∑ u ∈ frontier.toFinset, (vertexHubsList ℬ u).length :=
        list_map_sum_eq_toFinset_sum hnd _
      have hH_sum : (r1.2.1.map fun h ↦ (hubOutList ℬ h).length).sum =
          ∑ h ∈ r1.2.1.toFinset, (hubOutList ℬ h).length :=
        list_map_sum_eq_toFinset_sum hndH _
      have hV_disj : Disjoint frontier.toFinset ((Finset.univ \ r2.1) ∪ r2.2.1.toFinset) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huV : u ∈ visited := hsub u (List.mem_toFinset.mp hu1)
        rcases Finset.mem_union.mp hu2 with hnot | hnext
        · exact (Finset.mem_sdiff.mp hnot).2 ((hV' u).mpr (Or.inl huV))
        · exact ((hF'mem u).mp (List.mem_toFinset.mp hnext)).1 huV
      have hV_sub : frontier.toFinset ∪ ((Finset.univ \ r2.1) ∪ r2.2.1.toFinset) ⊆
          (Finset.univ \ visited) ∪ frontier.toFinset := by
        intro u hu
        rcases Finset.mem_union.mp hu with hF | hR
        · exact Finset.mem_union_right _ hF
        · rcases Finset.mem_union.mp hR with hnot | hnext
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv ↦ ?_⟩)
            exact (Finset.mem_sdiff.mp hnot).2 ((hV' u).mpr (Or.inl hv))
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, ((hF'mem u).mp (List.mem_toFinset.mp hnext)).1⟩)
      have hV_bound :
          (∑ u ∈ frontier.toFinset, (vertexHubsList ℬ u).length) +
          (∑ u ∈ (Finset.univ \ r2.1) ∪ r2.2.1.toFinset, (vertexHubsList ℬ u).length) ≤
          ∑ u ∈ (Finset.univ \ visited) ∪ frontier.toFinset, (vertexHubsList ℬ u).length := by
        rw [← Finset.sum_union hV_disj]
        exact Finset.sum_le_sum_of_subset hV_sub
      have hH_disj : Disjoint r1.2.1.toFinset (Finset.univ \ r1.1) := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        exact (Finset.mem_sdiff.mp h2).2
          ((hU' h).mpr (Or.inr ((hHmem h).mp (List.mem_toFinset.mp h1)).2))
      have hH_sub : r1.2.1.toFinset ∪ (Finset.univ \ r1.1) ⊆ Finset.univ \ usedHubs := by
        intro h hh
        rcases Finset.mem_union.mp hh with h1 | h2
        · exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, ((hHmem h).mp (List.mem_toFinset.mp h1)).1⟩
        · exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun hU ↦ (Finset.mem_sdiff.mp h2).2 ((hU' h).mpr (Or.inl hU))⟩
      have hH_bound :
          (∑ h ∈ r1.2.1.toFinset, (hubOutList ℬ h).length) +
          (∑ h ∈ Finset.univ \ r1.1, (hubOutList ℬ h).length) ≤
          ∑ h ∈ Finset.univ \ usedHubs, (hubOutList ℬ h).length := by
        rw [← Finset.sum_union hH_disj]
        exact Finset.sum_le_sum_of_subset hH_sub
      change (frontier.map fun u ↦ (vertexHubsList ℬ u).length).sum +
          ((r1.2.1.map fun h ↦ (hubOutList ℬ h).length).sum +
            (bfsLoopTimeM ℬ r fuel (depth + 1) r2.1 r1.1 r2.2.1 r2.2.2.1 r2.2.2.2).time) ≤ _
      rw [hF_sum, hH_sum]
      omega

private lemma exists_vertex_edist_eq {V : Type*} {G : SimpleGraph V} {r v : V}
    {d : ℕ} (hreach : G.Reachable r v) (hgt : (d : ℕ∞) < G.edist r v) :
    ∃ w : V, G.edist r w = (d : ℕ∞) := by
  have hgen : ∀ (m : ℕ) (x : V), G.Reachable r x → G.dist r x = m → d ≤ m →
      ∃ w : V, G.edist r w = (d : ℕ∞) := by
    intro m
    induction m with
    | zero =>
      intro x hrx hdist hd0
      have hd : d = 0 := by omega
      subst hd
      exact ⟨r, by simp⟩
    | succ m ih =>
      intro x hrx hdist hdm
      rcases eq_or_lt_of_le hdm with rfl | hlt
      · exact ⟨x, by rw [← hrx.coe_dist_eq_edist, hdist]⟩
      · obtain ⟨p, hp⟩ := hrx.exists_walk_length_eq_dist
        rw [hdist] at hp
        -- Reverse `p` to peel off the last edge `y — x` with `G.dist r y = m`!
        let pr := p.reverse
        have hpr_len : pr.length = m + 1 := by simp [pr, hp]
        cases hpr : pr with
        | nil => simp [hpr] at hpr_len
        | @cons _ y _ hxy q =>
          have hry : G.Reachable r y := ⟨q.reverse⟩
          have hq_len : q.length = m := by simp [hpr] at hpr_len; omega
          have hdy_le : G.dist r y ≤ m := by
            have := G.dist_le q.reverse
            simpa [hq_len] using this
          have hdy_ge : m ≤ G.dist r y := by
            have htri := hry.dist_triangle_left x
            have h1 : G.dist y x ≤ 1 := by
              rw [G.dist_eq_one_iff_adj.mpr hxy.symm]
            omega
          exact ih y hry (le_antisymm hdy_le hdy_ge) (by omega)
  have hdist_gt : d < G.dist r v := by
    rw [← hreach.coe_dist_eq_edist] at hgt
    exact_mod_cast hgt
  exact hgen (G.dist r v) v hreach rfl (le_of_lt hdist_gt)

private lemma exists_pred_edist_eq {V : Type*} {G : SimpleGraph V} {r v : V} {d : ℕ}
    (h : G.edist r v = ((d + 1 : ℕ) : ℕ∞)) :
    ∃ u : V, G.edist r u = (d : ℕ∞) ∧ G.Adj u v := by
  have hreach : G.Reachable r v :=
    SimpleGraph.reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top _)
  have hdist : G.dist r v = d + 1 := by
    rw [← hreach.coe_dist_eq_edist] at h
    exact_mod_cast h
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [hdist] at hp
  cases hpr : p.reverse with
  | nil =>
    have : p.reverse.length = d + 1 := by simpa using hp
    simp [hpr] at this
  | @cons _ u _ hvu q =>
    have hru : G.Reachable r u := ⟨q.reverse⟩
    have hq_len : q.length = d := by
      have : p.reverse.length = d + 1 := by simpa using hp
      simp [hpr] at this; omega
    have hdu_le : G.dist r u ≤ d := by
      have := G.dist_le q.reverse; simpa [hq_len] using this
    have hdu_ge : d ≤ G.dist r u := by
      have htri := hru.dist_triangle_left v
      have h1 : G.dist u v = 1 := G.dist_eq_one_iff_adj.mpr hvu.symm
      omega
    exact ⟨u, by rw [← hru.coe_dist_eq_edist, le_antisymm hdu_le hdu_ge], hvu.symm⟩

private lemma edist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {r u v : V}
    (hadj : G.Adj u v) : G.edist r v ≤ G.edist r u + 1 := by
  calc G.edist r v ≤ G.edist r u + G.edist u v := SimpleGraph.edist_triangle
    _ = G.edist r u + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]

private lemma bfsLoopTimeM_spec {n : ℕ} {G : SimpleGraph (Fin n)} {ℬ : List (Biclique G)}
    (hcov : IsBicliqueCover ℬ) (r : Fin n) (fuel : ℕ) :
    ∀ (depth : ℕ) (visited : Finset (Fin n)) (usedHubs : Finset (Fin ℬ.length × Bool))
      (frontier : List (Fin n)) (dist : Fin n → ℕ∞) (parent : Fin n → Option (Fin n)),
      n - visited.card ≤ fuel →
      (∀ v, v ∈ visited ↔ G.edist r v ≤ (depth : ℕ∞)) →
      (∀ v, v ∈ frontier ↔ G.edist r v = (depth : ℕ∞)) →
      (∀ v ∈ visited, dist v = G.edist r v) →
      (∀ v ∉ visited, dist v = ⊤) →
      parent r = none →
      (∀ v ∈ visited, v ≠ r → ∃ p, parent v = some p ∧ G.Adj p v ∧
        G.edist r v = G.edist r p + 1) →
      (∀ v ∉ visited, parent v = none) →
      (∀ h ∈ usedHubs, ∀ v, bicliqueDigraphAdj ℬ (Sum.inr h) (Sum.inl v) → v ∈ visited) →
      let res := (bfsLoopTimeM ℬ r fuel depth visited usedHubs frontier dist parent).ret
      IsBFSTree G r res.dist res.parent := by
  induction fuel with
  | zero =>
    intro depth visited usedHubs frontier dist parent hfuel hvis _ hdistV _ hpr hparV _ _
    have hcard : visited.card = n := by
      have hle : visited.card ≤ n := by simpa using Finset.card_le_univ visited
      omega
    have hall : ∀ v : Fin n, v ∈ visited := fun v ↦ by
      have hEq : visited = Finset.univ := Finset.eq_univ_of_card visited (by simpa using hcard)
      rw [hEq]; exact Finset.mem_univ v
    simp only [bfsLoopTimeM, TimeM.ret_pure]
    refine ⟨fun v ↦ hdistV v (hall v), hpr, ?_, ?_⟩
    · intro v hvr
      obtain ⟨p, hp, _, _⟩ := hparV v (hall v) hvr
      have hreach : G.Reachable r v :=
        SimpleGraph.reachable_of_edist_ne_top (by
          have hle := (hvis v).mp (hall v)
          exact ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top depth)))
      simp [hp, hreach]
    · intro v p hp
      by_cases hvr : v = r
      · subst hvr; rw [hpr] at hp; exact nomatch hp
      · obtain ⟨p', hp', hadj, hed⟩ := hparV v (hall v) hvr
        rw [hp'] at hp
        have hEq : p' = p := Option.some.inj hp
        subst hEq; exact ⟨hadj, hed⟩
  | succ fuel ih =>
    intro depth visited usedHubs frontier dist parent hfuel hvis hfront hdistV hdistN
      hpr hparV hparN hused
    simp only [bfsLoopTimeM]
    by_cases hemp : frontier.isEmpty
    · simp only [hemp, ↓reduceIte, TimeM.ret_pure]
      have hfnil : frontier = [] := List.isEmpty_iff.mp hemp
      have hno_layer : ∀ w : Fin n, G.edist r w ≠ (depth : ℕ∞) := fun w hw ↦ by
        have := (hfront w).mpr hw
        simp [hfnil] at this
      have hvis_iff_reach : ∀ v : Fin n, v ∈ visited ↔ G.Reachable r v := fun v ↦ by
        rw [hvis v]
        constructor
        · intro hle
          exact SimpleGraph.reachable_of_edist_ne_top
            (ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top depth)))
        · intro hreach
          by_contra hgt
          push Not at hgt
          obtain ⟨w, hw⟩ := exists_vertex_edist_eq hreach hgt
          exact hno_layer w hw
      refine ⟨fun v ↦ ?_, hpr, ?_, ?_⟩
      · by_cases hv : v ∈ visited
        · exact hdistV v hv
        · rw [hdistN v hv, SimpleGraph.edist_eq_top_of_not_reachable
            (fun hr ↦ hv ((hvis_iff_reach v).mpr hr))]
      · intro v hvr
        rw [← hvis_iff_reach v]
        constructor
        · intro hsome
          by_contra hnv
          rw [hparN v hnv] at hsome; simp at hsome
        · intro hv
          obtain ⟨p, hp, _, _⟩ := hparV v hv hvr
          simp [hp]
      · intro v p hp
        by_cases hv : v ∈ visited
        · by_cases hvr : v = r
          · subst hvr; rw [hpr] at hp; exact nomatch hp
          · obtain ⟨p', hp', hadj, hed⟩ := hparV v hv hvr
            rw [hp'] at hp
            have hEq : p' = p := Option.some.inj hp
            subst hEq; exact ⟨hadj, hed⟩
        · rw [hparN v hv] at hp; exact nomatch hp
    · have hempF : frontier.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempF, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      obtain ⟨_, hU', hHmem, hHwit⟩ := expandFrontierTimeM_spec ℬ frontier usedHubs (fun _ ↦ r)
      set r1 := (expandFrontierTimeM ℬ frontier usedHubs [] (fun _ ↦ r)).ret
      obtain ⟨hndF', hV', hF'mem, hkeep, hnew⟩ :=
        expandHubsTimeM_spec ℬ r1.2.1 r1.2.2 depth visited dist parent
      set r2 := (expandHubsTimeM ℬ r1.2.1 r1.2.2 depth visited [] dist parent).ret
      -- Key characterization: `v ∈ r2.2.1 ↔ G.edist r v = depth + 1`!
      have hnext_iff : ∀ v : Fin n, v ∈ r2.2.1 ↔ G.edist r v = ((depth + 1 : ℕ) : ℕ∞) := fun v ↦ by
        rw [hF'mem v]
        constructor
        · rintro ⟨hnv, h, hh_mem, hhv⟩
          obtain ⟨huF, huh⟩ := hHwit h hh_mem
          have hadj : G.Adj (r1.2.2 h) v :=
            (bicliqueDigraph_twoStep_iff_adj hcov (r1.2.2 h) v).mp ⟨Sum.inr h, huh, hhv⟩
          have hed_u : G.edist r (r1.2.2 h) = (depth : ℕ∞) := (hfront (r1.2.2 h)).mp huF
          have hle : G.edist r v ≤ ((depth + 1 : ℕ) : ℕ∞) := by
            have := edist_le_add_one_of_adj (r := r) hadj
            rw [hed_u] at this
            simpa using this
          have hgt : (depth : ℕ∞) < G.edist r v := by
            by_contra hle'
            push Not at hle'
            exact hnv ((hvis v).mpr hle')
          have hge : ((depth + 1 : ℕ) : ℕ∞) ≤ G.edist r v := by
            cases hed : G.edist r v with
            | top => exact le_top
            | coe k =>
              rw [hed] at hgt
              have hk : depth < k := by exact_mod_cast hgt
              exact_mod_cast (show depth + 1 ≤ k by omega)
          exact le_antisymm hle hge
        · intro hed
          have hnv : v ∉ visited := fun hv ↦ by
            have hle := (hvis v).mp hv
            rw [hed] at hle
            have : depth + 1 ≤ depth := by exact_mod_cast hle
            omega
          obtain ⟨u, hdu, huv⟩ := exists_pred_edist_eq hed
          have huF : u ∈ frontier := (hfront u).mpr hdu
          obtain ⟨w, h1, h2⟩ := (bicliqueDigraph_twoStep_iff_adj hcov u v).mpr huv
          cases w with
          | inl _ => exact False.elim h1
          | inr h =>
            have hnot_used : h ∉ usedHubs := fun hU ↦ hnv (hused h hU v h2)
            have hh_mem : h ∈ r1.2.1 := (hHmem h).mpr ⟨hnot_used, u, huF, h1⟩
            exact ⟨hnv, h, hh_mem, h2⟩
      have hvis'_iff : ∀ v : Fin n, v ∈ r2.1 ↔ G.edist r v ≤ ((depth + 1 : ℕ) : ℕ∞) := fun v ↦ by
        rw [hV' v]
        constructor
        · rintro (hv | ⟨h, hh_mem, hhv⟩)
          · exact ((hvis v).mp hv).trans (by exact_mod_cast Nat.le_succ depth)
          · by_cases hv : v ∈ visited
            · exact ((hvis v).mp hv).trans (by exact_mod_cast Nat.le_succ depth)
            · have hvF' : v ∈ r2.2.1 := (hF'mem v).mpr ⟨hv, h, hh_mem, hhv⟩
              exact le_of_eq ((hnext_iff v).mp hvF')
        · intro hle
          by_cases hle' : G.edist r v ≤ (depth : ℕ∞)
          · exact Or.inl ((hvis v).mpr hle')
          · push Not at hle'
            have hed : G.edist r v = ((depth + 1 : ℕ) : ℕ∞) := by
              cases hval : G.edist r v with
              | top => rw [hval] at hle; exact absurd hle (not_le.mpr (ENat.natCast_lt_top _))
              | coe k =>
                rw [hval] at hle hle'
                have h1 : k ≤ depth + 1 := by exact_mod_cast hle
                have h2 : depth < k := by exact_mod_cast hle'
                exact_mod_cast (show k = depth + 1 by omega)
            exact Or.inr ((hF'mem v).mp ((hnext_iff v).mpr hed)).2
      -- Fuel check: either `r2.2.1 = []` (in which case we handle empty next frontier directly if
      -- `fuel = 0` or recurse cleanly!), or `r2.1.card > visited.card`!
      by_cases hemp' : r2.2.1 = []
      · -- If `nextFrontier` is empty, `r2` ALREADY gives `IsBFSTree` regardless of `fuel`!
        have hno_layer : ∀ w : Fin n, G.edist r w ≠ ((depth + 1 : ℕ) : ℕ∞) := fun w hw ↦ by
          have := (hnext_iff w).mpr hw
          simp [hemp'] at this
        have hsub_vis : ∀ v : Fin n, v ∈ r2.1 ↔ v ∈ visited := fun v ↦ by
          rw [hV' v]
          constructor
          · rintro (hv | ⟨h, hh, hhv⟩)
            · exact hv
            · by_contra hnv
              have := (hF'mem v).mpr ⟨hnv, h, hh, hhv⟩
              simp [hemp'] at this
          · exact Or.inl
        have hres_eq : (bfsLoopTimeM ℬ r fuel (depth + 1) r2.1 r1.1 r2.2.1 r2.2.2.1 r2.2.2.2).ret =
            ⟨r2.2.2.1, r2.2.2.2⟩ := by
          cases fuel with
          | zero => rfl
          | succ _ => simp [bfsLoopTimeM, hemp']
        rw [hres_eq]
        have hvis_iff_reach : ∀ v : Fin n, v ∈ visited ↔ G.Reachable r v := fun v ↦ by
          rw [← hsub_vis v, hvis'_iff v]
          constructor
          · intro hle
            exact SimpleGraph.reachable_of_edist_ne_top
              (ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top _)))
          · intro hreach
            by_contra hgt
            push Not at hgt
            obtain ⟨w, hw⟩ := exists_vertex_edist_eq hreach hgt
            exact hno_layer w hw
        have hkeep_all : ∀ v, r2.2.2.1 v = dist v ∧ r2.2.2.2 v = parent v := fun v ↦
          hkeep v (by simp [hemp'])
        dsimp only
        refine ⟨fun v ↦ ?_, ?_, ?_, ?_⟩
        · rw [(hkeep_all v).1]
          by_cases hv : v ∈ visited
          · exact hdistV v hv
          · rw [hdistN v hv, SimpleGraph.edist_eq_top_of_not_reachable
              (fun hr ↦ hv ((hvis_iff_reach v).mpr hr))]
        · rw [(hkeep_all r).2, hpr]
        · intro v hvr
          rw [(hkeep_all v).2, ← hvis_iff_reach v]
          constructor
          · intro hsome
            by_contra hnv
            rw [hparN v hnv] at hsome; simp at hsome
          · intro hv
            obtain ⟨p, hp, _, _⟩ := hparV v hv hvr
            simp [hp]
        · intro v p hp
          rw [(hkeep_all v).2] at hp
          by_cases hv : v ∈ visited
          · by_cases hvr : v = r
            · subst hvr; rw [hpr] at hp; exact nomatch hp
            · obtain ⟨p', hp', hadj, hed⟩ := hparV v hv hvr
              rw [hp'] at hp
              have hEq : p' = p := Option.some.inj hp
              subst hEq; exact ⟨hadj, hed⟩
          · rw [hparN v hv] at hp; exact nomatch hp
      · -- `r2.2.1 ≠ []`, so `visited` strictly grows: `n - r2.1.card ≤ fuel`!
        obtain ⟨v₀, rest₀, hv₀_eq⟩ := List.exists_cons_of_ne_nil hemp'
        have hv₀_mem : v₀ ∈ r2.2.1 := by rw [hv₀_eq]; exact List.mem_cons_self
        have hv₀_not : v₀ ∉ visited := ((hF'mem v₀).mp hv₀_mem).1
        have hv₀_in : v₀ ∈ r2.1 := (hV' v₀).mpr (Or.inr ((hF'mem v₀).mp hv₀_mem).2)
        have hcard_lt : visited.card < r2.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ (hV' x).mpr (Or.inl hx), fun hEq ↦ hv₀_not (hEq ▸ hv₀_in)⟩)
        refine ih (depth + 1) r2.1 r1.1 r2.2.1 r2.2.2.1 r2.2.2.2 (by omega) hvis'_iff hnext_iff
          ?_ ?_ ?_ ?_ ?_ ?_
        · intro v hv
          by_cases hvF' : v ∈ r2.2.1
          · rw [(hnew v hvF').1, (hnext_iff v).mp hvF']
          · have hvV : v ∈ visited := by
              rcases (hV' v).mp hv with h | hex
              · exact h
              · by_contra hnv; exact hvF' ((hF'mem v).mpr ⟨hnv, hex⟩)
            rw [(hkeep v hvF').1, hdistV v hvV]
        · intro v hnv
          have hvF' : v ∉ r2.2.1 := fun hf ↦ hnv ((hV' v).mpr (Or.inr ((hF'mem v).mp hf).2))
          have hnv0 : v ∉ visited := fun hv ↦ hnv ((hV' v).mpr (Or.inl hv))
          rw [(hkeep v hvF').1, hdistN v hnv0]
        · have hr_not : r ∉ r2.2.1 := fun hf ↦ by
            have := (hnext_iff r).mp hf
            rw [SimpleGraph.edist_self] at this
            have : (0 : ℕ) = depth + 1 := by exact_mod_cast this
            omega
          rw [(hkeep r hr_not).2, hpr]
        · intro v hv hvr
          by_cases hvF' : v ∈ r2.2.1
          · obtain ⟨_, h, hh_mem, hhv, hp_eq⟩ := hnew v hvF'
            obtain ⟨huF, huh⟩ := hHwit h hh_mem
            have hadj : G.Adj (r1.2.2 h) v :=
              (bicliqueDigraph_twoStep_iff_adj hcov (r1.2.2 h) v).mp ⟨Sum.inr h, huh, hhv⟩
            have hdu : G.edist r (r1.2.2 h) = (depth : ℕ∞) := (hfront (r1.2.2 h)).mp huF
            have hdv : G.edist r v = ((depth + 1 : ℕ) : ℕ∞) := (hnext_iff v).mp hvF'
            refine ⟨r1.2.2 h, hp_eq, hadj, ?_⟩
            rw [hdv, hdu]; push_cast; rfl
          · have hvV : v ∈ visited := by
              rcases (hV' v).mp hv with h | hex
              · exact h
              · by_contra hnv; exact hvF' ((hF'mem v).mpr ⟨hnv, hex⟩)
            obtain ⟨p, hp, hadj, hed⟩ := hparV v hvV hvr
            exact ⟨p, (hkeep v hvF').2.trans hp, hadj, hed⟩
        · intro v hnv
          have hvF' : v ∉ r2.2.1 := fun hf ↦ hnv ((hV' v).mpr (Or.inr ((hF'mem v).mp hf).2))
          have hnv0 : v ∉ visited := fun hv ↦ hnv ((hV' v).mpr (Or.inl hv))
          rw [(hkeep v hvF').2, hparN v hnv0]
        · intro h hh v hhv
          rcases (hU' h).mp hh with hU | hex
          · exact (hV' v).mpr (Or.inl (hused h hU v hhv))
          · by_cases hU : h ∈ usedHubs
            · exact (hV' v).mpr (Or.inl (hused h hU v hhv))
            · have hh_mem : h ∈ r1.2.1 := (hHmem h).mpr ⟨hU, hex⟩
              exact (hV' v).mpr (Or.inr ⟨h, hh_mem, hhv⟩)

/-- **Lemma `lem:sssp`** (`[FM95]`, `main.tex:848-851`):
given any biclique cover `ℬ` of `G` of size `s = bicliqueCoverSize ℬ` and any root `r : Fin n`,
`bfsFromBicliqueCoverTimeM ℬ r` runs in time at most `2 * s + 1` and returns exact shortest-path
distances `G.edist r` together with a valid BFS tree of `G` rooted at `r`. -/
theorem bfsFromBicliqueCover_timeM_spec {n : ℕ} {G : SimpleGraph (Fin n)} {ℬ : List (Biclique G)}
    (hcov : IsBicliqueCover ℬ) (r : Fin n) :
    (bfsFromBicliqueCoverTimeM ℬ r).time ≤ 2 * bicliqueCoverSize ℬ + 1 ∧
    IsBFSTree G r (bfsFromBicliqueCoverTimeM ℬ r).ret.dist
      (bfsFromBicliqueCoverTimeM ℬ r).ret.parent := by
  constructor
  · simp only [bfsFromBicliqueCoverTimeM, TimeM.time_bind, TimeM.time_tick]
    have hle := bfsLoopTimeM_time_le ℬ r n 0 {r} ∅ [r]
      (fun v ↦ if v = r then 0 else ⊤) (fun _ ↦ none) (List.nodup_singleton r)
      (fun u hu ↦ by simp only [List.mem_singleton] at hu; subst hu; simp)
    have hunion : (Finset.univ \ ({r} : Finset (Fin n))) ∪ ([r] : List (Fin n)).toFinset =
        Finset.univ := by
      ext u; by_cases h : u = r <;> simp [h]
    have hsdiff : (Finset.univ : Finset (Fin ℬ.length × Bool)) \ ∅ = Finset.univ :=
      Finset.sdiff_empty
    rw [hunion, hsdiff] at hle
    simp_rw [vertexHubsList_length, hubOutList_length] at hle
    rw [sum_outdeg_orig, sum_outdeg_hub] at hle
    omega
  · simp only [bfsFromBicliqueCoverTimeM, TimeM.ret_bind]
    refine bfsLoopTimeM_spec hcov r n 0 {r} ∅ [r]
      (fun v ↦ if v = r then 0 else ⊤) (fun _ ↦ none) (by simp)
      (fun v ↦ by
        simp only [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
          SimpleGraph.edist_eq_zero_iff]
        exact eq_comm)
      (fun v ↦ by
        simp only [List.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
        exact eq_comm)
      (fun v hv ↦ by simp only [Finset.mem_singleton] at hv; subst hv; simp)
      (fun v hv ↦ by simp only [Finset.mem_singleton] at hv; simp [hv])
      rfl
      (fun v hv hvr ↦ by simp only [Finset.mem_singleton] at hv; exact absurd hv hvr)
      (fun _ _ ↦ rfl)
      (fun _ h ↦ nomatch h)

/-! ### 3. Section 3.4 All-Pairs Shortest Paths Theorem -/

private def bicliqueAPSPLoop {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (roots : List (Fin n)) (acc : Fin n → Fin n → ℕ∞) : TimeM ℕ (Fin n → Fin n → ℕ∞) :=
  match roots with
  | [] => pure acc
  | r :: rest => do
      let res ← bfsFromBicliqueCoverTimeM ℬ r
      bicliqueAPSPLoop ℬ rest (Function.update acc r res.dist)

/-- Compute all-pairs shortest-path distances `G.edist` from a biclique cover `ℬ` by running
`bfsFromBicliqueCoverTimeM` from every vertex `r : Fin n` (`main.tex:856-860`). -/
def bicliqueAPSPTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G)) :
    TimeM ℕ (Fin n → Fin n → ℕ∞) :=
  bicliqueAPSPLoop ℬ (List.finRange n) (fun _ _ ↦ ⊤)

/-- Time and correctness specification for `bicliqueAPSPTimeM`. -/
theorem bicliqueAPSPTimeM_spec {n : ℕ} {G : SimpleGraph (Fin n)} {ℬ : List (Biclique G)}
    (hcov : IsBicliqueCover ℬ) :
    (bicliqueAPSPTimeM ℬ).time ≤ n * (2 * bicliqueCoverSize ℬ + 1) ∧
    (bicliqueAPSPTimeM ℬ).ret = fun u v ↦ G.edist u v := by
  have hloop : ∀ (roots : List (Fin n)) (acc : Fin n → Fin n → ℕ∞),
      (bicliqueAPSPLoop ℬ roots acc).time ≤ roots.length * (2 * bicliqueCoverSize ℬ + 1) ∧
      ∀ u v : Fin n, (bicliqueAPSPLoop ℬ roots acc).ret u v =
        if u ∈ roots then G.edist u v else acc u v := by
    intro roots
    induction roots with
    | nil => intro acc; exact ⟨by simp [bicliqueAPSPLoop], fun u v ↦ by simp [bicliqueAPSPLoop]⟩
    | cons r rest ih =>
      intro acc
      have hbfs := bfsFromBicliqueCover_timeM_spec hcov r
      obtain ⟨ht_rest, hr_rest⟩ :=
        ih (Function.update acc r (bfsFromBicliqueCoverTimeM ℬ r).ret.dist)
      constructor
      · simp only [bicliqueAPSPLoop, TimeM.time_bind, List.length_cons, Nat.add_mul, one_mul]
        omega
      · intro u v
        simp only [bicliqueAPSPLoop, TimeM.ret_bind, hr_rest]
        by_cases hur : u ∈ rest
        · simp [hur]
        · by_cases hEq : u = r
          · subst hEq
            simp only [hur, ↓reduceIte, List.mem_cons, true_or, Function.update_self]
            exact hbfs.2.1 v
          · simp [hur, hEq]
  obtain ⟨ht, hret⟩ := hloop (List.finRange n) (fun _ _ ↦ ⊤)
  rw [List.length_finRange] at ht
  refine ⟨ht, ?_⟩
  funext u v
  simpa [bicliqueAPSPTimeM, List.mem_finRange] using hret u v

/-- Randomized all-pairs shortest-paths algorithm (`main.tex:856-860`): computes a biclique
decomposition via `bicliqueDecompAlg G` and runs `bicliqueAPSPTimeM` on it. -/
noncomputable def fastAPSPAlg {n : ℕ} (G : SimpleGraph (Fin n)) :
    PMF (TimeM ℕ (Fin n → Fin n → ℕ∞)) :=
  (bicliqueDecompAlg G).map fun m ↦ m >>= fun ℬ ↦ bicliqueAPSPTimeM ℬ

private lemma pmf_map_toOuterMeasure_le {α β : Type*} (p : PMF α) (f : α → β)
    (S : Set β) (T : Set α) (h : ∀ a ∈ p.support, a ∉ T → f a ∉ S) :
    (p.map f).toOuterMeasure S ≤ p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have hrew : ∀ b : β, Set.indicator S (p.map f) b =
      ∑' a, if b = f a then Set.indicator (f ⁻¹' S) p a else 0 := fun b ↦ by
    rw [Set.indicator_apply, PMF.map_apply]
    split_ifs with hb
    · refine tsum_congr fun a ↦ ?_
      split_ifs with heq
      · subst heq; exact (Set.indicator_of_mem (show a ∈ f ⁻¹' S from hb) p).symm
      · rfl
    · symm
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      split_ifs with heq
      · subst heq; exact Set.indicator_of_notMem (show a ∉ f ⁻¹' S from hb) p
      · rfl
  simp_rw [hrew]
  rw [tsum_comm]
  simp_rw [tsum_ite_eq]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases hT : a ∈ T
    · rw [Set.indicator_of_mem hT]; exact Set.indicator_le_self _ _ _
    · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' S from h a ha hT)]; exact zero_le
  · have hz : p a = 0 := not_not.mp ((PMF.mem_support_iff p a).not.mp ha)
    simp only [Set.indicator, hz]; split_ifs <;> exact le_rfl

/-- **Section 3.4 APSP Theorem** (`main.tex:858-860`):
for any `c > 0`, there exists `C > 0` such that on every `n`-vertex graph `G` (`n ≥ 2`) with
linear neighborhood complexity `η_G(m) ≤ c * m`, the randomized algorithm `fastAPSPAlg G`
computes exact all-pairs shortest-path distances `G.edist` in time at most
`C * n ^ 2 * (log n) ^ 2` with failure probability at most `1 / n`. -/
theorem fastAPSP_timeM {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      HasLinearNeighborhoodComplexity G c →
      (fastAPSPAlg G).toOuterMeasure
        {m | ¬ (m.ret = (fun u v ↦ G.edist u v) ∧
          (m.time : ℝ) ≤ C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)} ≤
        ENNReal.ofReal (1 / (n : ℝ)) := by
  obtain ⟨C_time, C_size, hCt, hCs, hmain⟩ := main_bicliqueDecomp_linear_timeM hc
  let C : ℝ := 2 * C_time + 2 * C_size + 4
  refine ⟨C, by positivity, fun {n} hn G hlin ↦ ?_⟩
  obtain ⟨htime, hprob⟩ := hmain hn G hlin
  refine (pmf_map_toOuterMeasure_le (bicliqueDecompAlg G)
      (fun m ↦ m >>= fun ℬ ↦ bicliqueAPSPTimeM ℬ) _ _ fun m₀ hsupp hgood ↦ ?_).trans hprob
  simp only [Set.mem_ofPred_eq, not_not] at hgood ⊢
  obtain ⟨hapsp_t, hapsp_r⟩ := bicliqueAPSPTimeM_spec hgood.1.isBicliqueCover
  refine ⟨by simpa [TimeM.ret_bind] using hapsp_r, ?_⟩
  have ht0 := htime m₀ hsupp
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hlog_sq : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have ht_f : (((m₀ >>= fun ℬ ↦ bicliqueAPSPTimeM ℬ).time : ℕ) : ℝ) ≤ (m₀.time : ℝ) +
      (n : ℝ) * (2 * (bicliqueCoverSize m₀.ret : ℝ) + 1) := by
    have hnat : (m₀ >>= fun ℬ ↦ bicliqueAPSPTimeM ℬ).time ≤
        m₀.time + n * (2 * bicliqueCoverSize m₀.ret + 1) := by
      simp only [TimeM.time_bind]; omega
    exact_mod_cast hnat
  have hstep1 : (m₀.time : ℝ) ≤ 2 * C_time * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have : C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        2 * C_time * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    exact ht0.trans this
  have hstep2 : 2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ) ≤
      2 * C_size * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgood.2 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep3 : (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hC_eq : C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 =
      2 * C_time * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 +
      2 * C_size * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 +
      4 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by simp only [C]; ring
  linarith

end ShortestPaths

end

end Papers.arxiv_2606_09785

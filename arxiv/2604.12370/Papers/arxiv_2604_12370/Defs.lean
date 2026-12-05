module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.Digraph.Basic

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Order.Lattice.Nat

/-!
# Directed Graph Distances, BFS Spanning Trees, and BFS Orderings

Core definitions and structural theorems from Section 1 (`sec:bfs`) and Section 1.1
(`subsec:bfs-algorithm`) of Gregory Morse and Tamás Kozsik, *Fully Dynamic Breadth First Search
and Spanning Trees in Directed Graphs* (`arXiv:2604.12370`).

## Main definitions

* `Papers.arxiv_2604_12370.HasWalkLen`: directed walks of exact length `k` in a `Digraph V`.
* `Papers.arxiv_2604_12370.dist`: shortest-path distance in `ℕ∞` from a root `r` in a
  `Digraph V`.
* `Papers.arxiv_2604_12370.addEdge` / `delEdge`: single-edge insertion and deletion on
  `Digraph V`.
* `Papers.arxiv_2604_12370.IsBFSTree`: breadth-first spanning tree (BFST) rooted at `r` on the
  reachable set of `G`, reusing `Digraph.IsOutArborescence` and `Digraph.induce`.
* `Papers.arxiv_2604_12370.IsBFSOrdering`: the Corneil--Krueger BFS vertex ordering condition.

## Main results

* `Papers.arxiv_2604_12370.IsBFSTree.dist_eq` and `IsBFSTree.of_dist_eq`: equivalence between
  the local BFST parent-optimality condition and preservation of exact shortest-path distances.
* `Papers.arxiv_2604_12370.exists_isBFSTree`: existence of a BFST for every digraph and root.
* `Papers.arxiv_2604_12370.exists_two_distinct_isBFSTree`: non-uniqueness of BFSTs.
* `Papers.arxiv_2604_12370.dist_addEdge_le`, `dist_le_delEdge`, and no-op preservation lemmas
  for edge insertion and deletion (`subsec:bfs-algorithm`).
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section WalksAndDist

variable {V : Type u}

/-- `HasWalkLen G u k v` holds when there is a directed walk in `G` from `u` to `v` of exact
length `k`. -/
inductive HasWalkLen (G : Digraph V) (u : V) : ℕ → V → Prop
  | zero : HasWalkLen G u 0 u
  | succ {k : ℕ} {v w : V} : HasWalkLen G u k v → G.Adj v w → HasWalkLen G u (k + 1) w

/-- Two directed walks concatenate by adding lengths. -/
theorem HasWalkLen.trans {G : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : HasWalkLen G u k₁ v) (h₂ : HasWalkLen G v k₂ w) :
    HasWalkLen G u (k₁ + k₂) w := by
  induction h₂ with
  | zero => exact h₁
  | succ _ hadj ih => exact .succ ih hadj

/-- A walk of length `k` in a subgraph is a walk of length `k` in the supergraph. -/
theorem HasWalkLen.mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {k : ℕ} {u v : V}
    (h : HasWalkLen G₁ u k v) : HasWalkLen G₂ u k v := by
  induction h with
  | zero => exact .zero
  | succ _ hadj ih => exact .succ ih (hle hadj)

/-- Existence of a directed walk of some length is equivalent to `Relation.ReflTransGen G.Adj`. -/
theorem reflTransGen_iff_exists_hasWalkLen {G : Digraph V} {u v : V} :
    Relation.ReflTransGen G.Adj u v ↔ ∃ k, HasWalkLen G u k v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero⟩
    | tail _ hadj ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, .succ hk hadj⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero => exact .refl
    | succ _ hadj ih => exact .tail ih hadj

/-- A walk of length `0` stays at its start vertex. -/
@[simp]
theorem hasWalkLen_zero_iff {G : Digraph V} {u v : V} :
    HasWalkLen G u 0 v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .zero

/-- A walk of length `k + 1` decomposes into a walk of length `k` followed by a single edge. -/
theorem hasWalkLen_succ_iff {G : Digraph V} {k : ℕ} {u w : V} :
    HasWalkLen G u (k + 1) w ↔ ∃ v, HasWalkLen G u k v ∧ G.Adj v w := by
  constructor
  · intro h
    cases h with
    | succ hp hadj => exact ⟨_, hp, hadj⟩
  · rintro ⟨v, hp, hadj⟩
    exact .succ hp hadj

/-- Shortest-path distance from `r` to `v` in a directed graph `G`, valued in `ℕ∞` (`⊤` when
`v` is unreachable from `r`). -/
noncomputable def dist (G : Digraph V) (r v : V) : ℕ∞ :=
  sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | HasWalkLen G r k v})

/-- Distance from a vertex to itself is `0`. -/
@[simp]
theorem dist_self (G : Digraph V) (r : V) : dist G r r = 0 := by
  unfold dist
  apply le_antisymm
  · exact sInf_le ⟨0, .zero, rfl⟩
  · exact bot_le

/-- If there is a walk of length `k` from `r` to `v`, then `dist G r v ≤ k`. -/
theorem dist_le_of_hasWalkLen {G : Digraph V} {k : ℕ} {r v : V}
    (h : HasWalkLen G r k v) : dist G r v ≤ k :=
  sInf_le ⟨k, h, rfl⟩

/-- If every directed walk from `r` to `v` has length at least `d`, then `d ≤ dist G r v`. -/
theorem le_dist_of_forall_hasWalkLen {G : Digraph V} {r v : V} {d : ℕ∞}
    (h : ∀ k : ℕ, HasWalkLen G r k v → d ≤ k) : d ≤ dist G r v := by
  unfold dist
  apply le_sInf
  rintro x ⟨k, hk, rfl⟩
  exact h k hk

/-- `dist G r v` is finite if and only if `v` is reachable from `r`. -/
theorem dist_ne_top_iff {G : Digraph V} {r v : V} :
    dist G r v ≠ ⊤ ↔ Relation.ReflTransGen G.Adj r v := by
  rw [reflTransGen_iff_exists_hasWalkLen]
  constructor
  · intro hne
    by_contra hno
    apply hne
    unfold dist
    have hempty : {k : ℕ | HasWalkLen G r k v} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk
      exact hno ⟨k, hk⟩
    simp [hempty]
  · rintro ⟨k, hk⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) (dist_le_of_hasWalkLen hk)

/-- `dist G r v = ⊤` if and only if `v` is unreachable from `r`. -/
theorem dist_eq_top_iff {G : Digraph V} {r v : V} :
    dist G r v = ⊤ ↔ ¬ Relation.ReflTransGen G.Adj r v := by
  simpa using dist_ne_top_iff.not

/-- If `dist G r v = k` (finite), then there is a directed walk of exact length `k` from `r` to
`v`. -/
theorem hasWalkLen_of_dist_eq {G : Digraph V} {r v : V} {k : ℕ}
    (h : dist G r v = k) : HasWalkLen G r k v := by
  classical
  have hne : ({m : ℕ | HasWalkLen G r m v}).Nonempty := by
    have hreach : Relation.ReflTransGen G.Adj r v := dist_ne_top_iff.mp (by simp [h])
    exact reflTransGen_iff_exists_hasWalkLen.mp hreach
  let m := Nat.find hne
  have hm : HasWalkLen G r m v := Nat.find_spec hne
  have hdist_eq : dist G r v = m := by
    apply le_antisymm
    · exact dist_le_of_hasWalkLen hm
    · apply le_sInf
      rintro x ⟨n, hn, rfl⟩
      exact Nat.cast_le.mpr (Nat.find_min' hne hn)
  have hmk : m = k := Nat.cast_injective (hdist_eq.symm.trans h)
  simpa [hmk] using hm

/-- Characterization of exact finite shortest-path distance. -/
theorem dist_eq_coe_iff {G : Digraph V} {r v : V} {k : ℕ} :
    dist G r v = k ↔ HasWalkLen G r k v ∧ ∀ m < k, ¬ HasWalkLen G r m v := by
  constructor
  · intro h
    refine ⟨hasWalkLen_of_dist_eq h, fun m hm hwalk ↦ ?_⟩
    have hle : (k : ℕ∞) ≤ m := h ▸ dist_le_of_hasWalkLen hwalk
    have hle' : k ≤ m := Nat.cast_le.mp hle
    omega
  · rintro ⟨hk, hmin⟩
    apply le_antisymm
    · exact dist_le_of_hasWalkLen hk
    · apply le_sInf
      rintro x ⟨m, hm, rfl⟩
      by_contra hlt
      have hlt' : m < k := Nat.cast_lt.mp (lt_of_not_ge hlt)
      exact hmin m hlt' hm

/-- `dist G r v = 0` if and only if `v = r`. -/
@[simp]
theorem dist_eq_zero_iff {G : Digraph V} {r v : V} : dist G r v = 0 ↔ v = r := by
  constructor
  · intro h
    have hw : HasWalkLen G r 0 v := hasWalkLen_of_dist_eq (by simpa using h)
    exact (hasWalkLen_zero_iff.mp hw).symm
  · rintro rfl
    exact dist_self G v

/-- Triangle inequality along a single directed edge: `dist G r v ≤ dist G r u + 1`. -/
theorem dist_le_dist_add_one {G : Digraph V} {r u v : V} (hadj : G.Adj u v) :
    dist G r v ≤ dist G r u + 1 := by
  cases h : dist G r u with
  | top => simp
  | coe k =>
    have hw : HasWalkLen G r k u := hasWalkLen_of_dist_eq h
    have hw' : HasWalkLen G r (k + 1) v := .succ hw hadj
    exact dist_le_of_hasWalkLen hw'

/-- Every vertex at finite positive distance `k + 1` has an in-neighbor at distance `k`. -/
theorem exists_pred_of_dist_eq_succ {G : Digraph V} {r v : V} {k : ℕ}
    (h : dist G r v = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ u : V, G.Adj u v ∧ dist G r u = k := by
  have hw := hasWalkLen_of_dist_eq h
  rcases hasWalkLen_succ_iff.mp hw with ⟨u, hwu, hadj⟩
  refine ⟨u, hadj, ?_⟩
  apply le_antisymm
  · exact dist_le_of_hasWalkLen hwu
  · have htri : ((k + 1 : ℕ) : ℕ∞) ≤ dist G r u + 1 := h ▸ dist_le_dist_add_one hadj
    cases hu : dist G r u with
    | top => exact le_top
    | coe m =>
      rw [hu] at htri
      have htri' : (k + 1 : ℕ) ≤ m + 1 :=
        Nat.cast_le.mp (show ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) by simpa using htri)
      exact Nat.cast_le.mpr (by omega)

/-- Shortest-path distance is antitone in the digraph (more edges can only shorten paths). -/
@[gcongr]
theorem dist_anti {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) (r v : V) :
    dist G₂ r v ≤ dist G₁ r v := by
  cases h : dist G₁ r v with
  | top => exact le_top
  | coe k => exact dist_le_of_hasWalkLen ((hasWalkLen_of_dist_eq h).mono hle)

/-- Single-edge insertion into a directed graph. -/
def addEdge (G : Digraph V) (x y : V) : Digraph V where
  Adj u v := G.Adj u v ∨ (u = x ∧ v = y)

/-- Characterization of adjacency after inserting edge `(x, y)`. -/
@[simp]
theorem addEdge_adj {G : Digraph V} {x y u v : V} :
    (addEdge G x y).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) :=
  Iff.rfl

/-- Inserting an edge yields a supergraph. -/
theorem le_addEdge (G : Digraph V) (x y : V) : G ≤ addEdge G x y :=
  fun _ _ h ↦ Or.inl h

/-- Single-edge deletion from a directed graph. -/
def delEdge (G : Digraph V) (x y : V) : Digraph V where
  Adj u v := G.Adj u v ∧ ¬ (u = x ∧ v = y)

/-- Characterization of adjacency after deleting edge `(x, y)`. -/
@[simp]
theorem delEdge_adj {G : Digraph V} {x y u v : V} :
    (delEdge G x y).Adj u v ↔ G.Adj u v ∧ ¬ (u = x ∧ v = y) :=
  Iff.rfl

/-- Deleting an edge yields a subgraph. -/
theorem delEdge_le (G : Digraph V) (x y : V) : delEdge G x y ≤ G :=
  fun _ _ h ↦ h.1

/-- Edge insertion never increases shortest-path distances (`main.tex` §1.1). -/
theorem dist_addEdge_le (G : Digraph V) (r x y v : V) :
    dist (addEdge G x y) r v ≤ dist G r v :=
  dist_anti (le_addEdge G x y) r v

/-- Edge deletion never decreases shortest-path distances (`main.tex` §1.1). -/
theorem dist_le_delEdge (G : Digraph V) (r x y v : V) :
    dist G r v ≤ dist (delEdge G x y) r v :=
  dist_anti (delEdge_le G x y) r v

/-- Inserting an edge `(x, y)` from an unreachable source `x` does not change reachability or
shortest-path distances from `r` (`main.tex` §1.2, Alg. 1 line 1). -/
theorem dist_addEdge_eq_of_unreachable {G : Digraph V} {r x y : V}
    (hx : ¬ Relation.ReflTransGen G.Adj r x) (v : V) :
    dist (addEdge G x y) r v = dist G r v := by
  apply le_antisymm (dist_addEdge_le G r x y v)
  cases h : dist (addEdge G x y) r v with
  | top => exact le_top
  | coe k =>
    have hw : HasWalkLen (addEdge G x y) r k v := hasWalkLen_of_dist_eq h
    have hwG : ∀ {m : ℕ} {w : V}, HasWalkLen (addEdge G x y) r m w → HasWalkLen G r m w := by
      intro m w hwalk
      induction hwalk with
      | zero => exact .zero
      | succ _ hadj ih =>
        rcases hadj with hG | ⟨rfl, rfl⟩
        · exact .succ ih hG
        · exact (hx (reflTransGen_iff_exists_hasWalkLen.mpr ⟨_, ih⟩)).elim
    exact dist_le_of_hasWalkLen (hwG hw)

/-- Inserting an edge `(x, y)` that does not strictly shorten the distance to `y`
(`dist G r y ≤ dist G r x + 1`) leaves all shortest-path distances unchanged
(`main.tex` §1.1–1.2). -/
theorem dist_addEdge_eq_of_le {G : Digraph V} {r x y : V}
    (hle : dist G r y ≤ dist G r x + 1) (v : V) :
    dist (addEdge G x y) r v = dist G r v := by
  apply le_antisymm (dist_addEdge_le G r x y v)
  cases h : dist (addEdge G x y) r v with
  | top => exact le_top
  | coe k =>
    have hw : HasWalkLen (addEdge G x y) r k v := hasWalkLen_of_dist_eq h
    suffices ∀ {m : ℕ} {w : V}, HasWalkLen (addEdge G x y) r m w → dist G r w ≤ m from
      this hw
    intro m w hwalk
    induction hwalk with
    | zero => simp
    | @succ m' u' w' _ hadj ih =>
      rcases hadj with hG | ⟨hux, hwy⟩
      · calc dist G r w' ≤ dist G r u' + 1 := dist_le_dist_add_one hG
          _ ≤ (m' : ℕ∞) + 1 := by gcongr
          _ = ((m' + 1 : ℕ) : ℕ∞) := by simp
      · subst hux; subst hwy
        calc dist G r w' ≤ dist G r u' + 1 := hle
          _ ≤ (m' : ℕ∞) + 1 := by gcongr
          _ = ((m' + 1 : ℕ) : ℕ∞) := by simp

end WalksAndDist

section BFSTreeAndOrdering

variable {V : Type u}

/-- The reachable vertex set from `r` in `G`. -/
def reachableSet (G : Digraph V) (r : V) : Set V :=
  {v : V | Relation.ReflTransGen G.Adj r v}

/-- Membership in `reachableSet G r`. -/
@[simp]
theorem mem_reachableSet {G : Digraph V} {r v : V} :
    v ∈ reachableSet G r ↔ Relation.ReflTransGen G.Adj r v :=
  Iff.rfl

/-- The root `r` always belongs to `reachableSet G r`. -/
theorem self_mem_reachableSet (G : Digraph V) (r : V) : r ∈ reachableSet G r :=
  Relation.ReflTransGen.refl

/-- `IsBFSTree G T r` states that `T` is a breadth-first spanning tree (BFST) of `G` rooted at
`r` (`main.tex` §1, lines 102–123):
1. `T ≤ G`;
2. `T` has no arcs outside the reachable vertex set of `G` from `r`;
3. `T` induced on `reachableSet G r` is an out-arborescence rooted at `r`;
4. Local BFST optimality: for every tree edge `(x, y)` of `T` and every reachable `x'` with
   `G.Adj x' y`, `dist T r x ≤ dist T r x'`. -/
structure IsBFSTree (G T : Digraph V) (r : V) : Prop where
  le_graph : T ≤ G
  edge_reachable : ∀ ⦃u v : V⦄, T.Adj u v → Relation.ReflTransGen G.Adj r u
  isOutArborescence :
    (T.induce (reachableSet G r)).IsOutArborescence ⟨r, self_mem_reachableSet G r⟩
  parent_optimal :
    ∀ ⦃x y x' : V⦄, T.Adj x y → Relation.ReflTransGen G.Adj r x' → G.Adj x' y →
      dist T r x ≤ dist T r x'

/-- Reachability in a BFST coincides with reachability in `G`. -/
theorem IsBFSTree.reachable_iff {G T : Digraph V} {r : V} (hT : IsBFSTree G T r) (v : V) :
    Relation.ReflTransGen T.Adj r v ↔ Relation.ReflTransGen G.Adj r v := by
  constructor
  · intro hv
    induction hv with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (hT.le_graph hstep)
  · intro hv
    have hreach : Relation.ReflTransGen (T.induce (reachableSet G r)).Adj
        ⟨r, self_mem_reachableSet G r⟩ ⟨v, hv⟩ :=
      (Digraph.isOutArborescence_iff.mp hT.isOutArborescence).2.2 ⟨v, hv⟩
    have hlift : ∀ {a b : reachableSet G r},
        Relation.ReflTransGen (T.induce (reachableSet G r)).Adj a b →
        Relation.ReflTransGen T.Adj a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih => exact .tail ih (Digraph.induce_adj.mp hstep)
    exact hlift hreach

/-- In a BFST, the root has no incoming tree edge. -/
theorem IsBFSTree.not_adj_root {G T : Digraph V} {r : V} (hT : IsBFSTree G T r) (u : V) :
    ¬ T.Adj u r := by
  intro hadj
  have hu : u ∈ reachableSet G r := hT.edge_reachable hadj
  have hno := (Digraph.isOutArborescence_iff.mp hT.isOutArborescence).1 ⟨u, hu⟩
  exact hno (Digraph.induce_adj.mpr hadj)

/-- Every reachable non-root vertex has a unique tree parent in a BFST. -/
theorem IsBFSTree.existsUnique_parent {G T : Digraph V} {r : V} (hT : IsBFSTree G T r)
    {v : V} (hv : Relation.ReflTransGen G.Adj r v) (hne : v ≠ r) :
    ∃! u : V, T.Adj u v := by
  have hne' : (⟨v, hv⟩ : reachableSet G r) ≠ ⟨r, self_mem_reachableSet G r⟩ := by
    intro heq
    exact hne (congrArg Subtype.val heq)
  rcases (Digraph.isOutArborescence_iff.mp hT.isOutArborescence).2.1 ⟨v, hv⟩ hne' with
    ⟨⟨u, hu⟩, hadj, huniq⟩
  refine ⟨u, Digraph.induce_adj.mp hadj, fun u' hadj' ↦ ?_⟩
  have hu' : u' ∈ reachableSet G r := hT.edge_reachable hadj'
  exact congrArg Subtype.val (huniq ⟨u', hu'⟩ (Digraph.induce_adj.mpr hadj'))

/-- Recursive depth identity along every tree edge of a BFST (`main.tex` §1, lines 111–118):
`dist T r y = dist T r x + 1` for every `(x, y) ∈ P`. -/
theorem IsBFSTree.dist_tree_edge {G T : Digraph V} {r : V} (hT : IsBFSTree G T r)
    {x y : V} (hxy : T.Adj x y) : dist T r y = dist T r x + 1 := by
  apply le_antisymm (dist_le_dist_add_one hxy)
  have hyG : Relation.ReflTransGen G.Adj r y := .tail (hT.edge_reachable hxy) (hT.le_graph hxy)
  have hy_reach : Relation.ReflTransGen T.Adj r y := (hT.reachable_iff y).mpr hyG
  have hy_ne_top : dist T r y ≠ ⊤ := dist_ne_top_iff.mpr hy_reach
  cases hy : dist T r y with
  | top => exact (hy_ne_top hy).elim
  | coe k =>
    cases k with
    | zero =>
      have hyr : y = r := dist_eq_zero_iff.mp hy
      exact (hT.not_adj_root x (hyr ▸ hxy)).elim
    | succ m =>
      rcases exists_pred_of_dist_eq_succ hy with ⟨u, huy, hdu⟩
      have hyne : y ≠ r := fun heq ↦ hT.not_adj_root x (heq ▸ hxy)
      rcases hT.existsUnique_parent hyG hyne with ⟨p, _, huniq⟩
      have hux : u = x := (huniq u huy).trans (huniq x hxy).symm
      rw [← hux, hdu]
      exact le_rfl

/-- Fundamental equivalence (`main.tex` §1, lines 111–123): in any BFST, tree distance equals
shortest-path distance in `G`. -/
theorem IsBFSTree.dist_eq {G T : Digraph V} {r : V} (hT : IsBFSTree G T r) (v : V) :
    dist T r v = dist G r v := by
  apply le_antisymm _ (dist_anti hT.le_graph r v)
  cases h : dist G r v with
  | top => exact le_top
  | coe k =>
    have hw : HasWalkLen G r k v := hasWalkLen_of_dist_eq h
    suffices ∀ {m : ℕ} {w : V}, HasWalkLen G r m w → dist T r w ≤ m from this hw
    intro m w hwalk
    induction hwalk with
    | zero => simp
    | @succ k u w hprev hadj ih =>
      by_cases hwr : w = r
      · subst hwr
        simp
      · have huG : Relation.ReflTransGen G.Adj r u :=
          reflTransGen_iff_exists_hasWalkLen.mpr ⟨k, hprev⟩
        have hwG : Relation.ReflTransGen G.Adj r w := .tail huG hadj
        rcases hT.existsUnique_parent hwG hwr with ⟨p, hpw, _⟩
        have hopt : dist T r p ≤ dist T r u := hT.parent_optimal hpw huG hadj
        calc dist T r w = dist T r p + 1 := hT.dist_tree_edge hpw
          _ ≤ dist T r u + 1 := by gcongr
          _ ≤ (k : ℕ∞) + 1 := by gcongr
          _ = ((k + 1 : ℕ) : ℕ∞) := by simp

/-- Converse characterization: an out-arborescence subgraph on `reachableSet G r` preserving all
distances from `r` is a BFST. -/
theorem IsBFSTree.of_dist_eq {G T : Digraph V} {r : V}
    (hle : T ≤ G)
    (hreach : ∀ ⦃u v : V⦄, T.Adj u v → Relation.ReflTransGen G.Adj r u)
    (harb : (T.induce (reachableSet G r)).IsOutArborescence ⟨r, self_mem_reachableSet G r⟩)
    (hdist : ∀ v, dist T r v = dist G r v) : IsBFSTree G T r := by
  refine ⟨hle, hreach, harb, ?_⟩
  intro x y x' hxy hx' hadj
  have hT_dist_edge : dist T r y = dist T r x + 1 := by
    apply le_antisymm (dist_le_dist_add_one hxy)
    have hyG : Relation.ReflTransGen G.Adj r y := .tail (hreach hxy) (hle hxy)
    have hyT : Relation.ReflTransGen T.Adj r y := by
      rw [← dist_ne_top_iff, hdist y, dist_ne_top_iff]
      exact hyG
    have hy_ne_top : dist T r y ≠ ⊤ := dist_ne_top_iff.mpr hyT
    cases hy : dist T r y with
    | top => exact (hy_ne_top hy).elim
    | coe k =>
      cases k with
      | zero =>
        have hyr : y = r := dist_eq_zero_iff.mp hy
        have hno := (Digraph.isOutArborescence_iff.mp harb).1 ⟨x, hreach hxy⟩
        exact (hno (Digraph.induce_adj.mpr (hyr ▸ hxy))).elim
      | succ m =>
        rcases exists_pred_of_dist_eq_succ hy with ⟨u, huy, hdu⟩
        have hne' : (⟨y, hyG⟩ : reachableSet G r) ≠ ⟨r, self_mem_reachableSet G r⟩ := by
          intro heq
          have hyr : y = r := congrArg Subtype.val heq
          have hno := (Digraph.isOutArborescence_iff.mp harb).1 ⟨x, hreach hxy⟩
          exact hno (Digraph.induce_adj.mpr (hyr ▸ hxy))
        rcases (Digraph.isOutArborescence_iff.mp harb).2.1 ⟨y, hyG⟩ hne' with ⟨p, _, huniq⟩
        have h1 := huniq ⟨u, hreach huy⟩ (Digraph.induce_adj.mpr huy)
        have h2 := huniq ⟨x, hreach hxy⟩ (Digraph.induce_adj.mpr hxy)
        have hux : u = x := congrArg Subtype.val (h1.trans h2.symm)
        rw [← hux, hdu]
        exact le_rfl
  have htri : dist G r y ≤ dist G r x' + 1 := dist_le_dist_add_one hadj
  rw [← hdist y, ← hdist x', hT_dist_edge] at htri
  have hx'_fin : dist T r x' ≠ ⊤ := by
    rw [hdist x']
    exact dist_ne_top_iff.mpr hx'
  cases hx'v : dist T r x' with
  | top => exact (hx'_fin hx'v).elim
  | coe m =>
    cases hxv : dist T r x with
    | top =>
      rw [hxv, hx'v] at htri
      simp at htri
    | coe k =>
      rw [hxv, hx'v] at htri
      have hkm : k + 1 ≤ m + 1 :=
        Nat.cast_le.mp (show ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) by simpa using htri)
      exact Nat.cast_le.mpr (by omega)

/-- Absence of forward jump edges in a BFS tree (`main.tex` §1, lines 145–148): every graph edge
`(u, v)` satisfies `dist T r v ≤ dist T r u + 1`. -/
theorem IsBFSTree.no_forward_jump {G T : Digraph V} {r : V} (hT : IsBFSTree G T r)
    {u v : V} (hadj : G.Adj u v) : dist T r v ≤ dist T r u + 1 := by
  rw [hT.dist_eq v, hT.dist_eq u]
  exact dist_le_dist_add_one hadj

private theorem isOutArborescence_induce_of_set_eq {T : Digraph V} {S₁ S₂ : Set V}
    {r : V} {hr₁ : r ∈ S₁} {hr₂ : r ∈ S₂} (hS : S₁ = S₂)
    (h : (T.induce S₁).IsOutArborescence ⟨r, hr₁⟩) :
    (T.induce S₂).IsOutArborescence ⟨r, hr₂⟩ := by
  subst hS
  exact h

/-- Deleting a non-tree edge `(x, y)` preserves any BFST (`main.tex` §1.1–1.2, Alg. 2 line 2). -/
theorem IsBFSTree.delEdge_of_not_adj {G T : Digraph V} {r x y : V}
    (hT : IsBFSTree G T r) (hnot : ¬ T.Adj x y) :
    IsBFSTree (delEdge G x y) T r := by
  have hle' : T ≤ delEdge G x y := by
    intro u v huv
    refine ⟨hT.le_graph huv, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hnot huv
  have hdist : ∀ v, dist T r v = dist (delEdge G x y) r v := by
    intro v
    apply le_antisymm _ (dist_anti hle' r v)
    calc dist T r v = dist G r v := hT.dist_eq v
      _ ≤ dist (delEdge G x y) r v := dist_le_delEdge G r x y v
  have hreach_iff : ∀ v, Relation.ReflTransGen (delEdge G x y).Adj r v ↔
      Relation.ReflTransGen G.Adj r v := by
    intro v
    rw [← dist_ne_top_iff, ← dist_ne_top_iff, ← hdist v, hT.dist_eq v]
  have hreachSet : reachableSet G r = reachableSet (delEdge G x y) r := by
    ext v
    exact (hreach_iff v).symm
  exact IsBFSTree.of_dist_eq hle' (fun u v huv ↦ (hreach_iff u).mpr (hT.edge_reachable huv))
    (isOutArborescence_induce_of_set_eq hreachSet hT.isOutArborescence) hdist

/-- Inserting an edge `(x, y)` that does not strictly shorten `dist G r y` preserves any BFST
(`main.tex` §1.1). -/
theorem IsBFSTree.addEdge_of_le {G T : Digraph V} {r x y : V}
    (hT : IsBFSTree G T r) (hle : dist G r y ≤ dist G r x + 1) :
    IsBFSTree (addEdge G x y) T r := by
  have hdist : ∀ v, dist T r v = dist (addEdge G x y) r v := by
    intro v
    rw [dist_addEdge_eq_of_le hle v, hT.dist_eq v]
  have hreach_iff : ∀ v, Relation.ReflTransGen (addEdge G x y).Adj r v ↔
      Relation.ReflTransGen G.Adj r v := by
    intro v
    rw [← dist_ne_top_iff, ← dist_ne_top_iff, dist_addEdge_eq_of_le hle v]
  have hreachSet : reachableSet G r = reachableSet (addEdge G x y) r := by
    ext v
    exact (hreach_iff v).symm
  exact IsBFSTree.of_dist_eq (hT.le_graph.trans (le_addEdge G x y))
    (fun u v huv ↦ (hreach_iff u).mpr (hT.edge_reachable huv))
    (isOutArborescence_induce_of_set_eq hreachSet hT.isOutArborescence) hdist

/-- Existence of a BFS spanning tree for every directed graph `G` and root `r` (`main.tex` §1,
lines 102–105). -/
theorem exists_isBFSTree (G : Digraph V) (r : V) : ∃ T : Digraph V, IsBFSTree G T r := by
  classical
  have hpar : ∀ v : V, Relation.ReflTransGen G.Adj r v → v ≠ r →
      ∃ u : V, G.Adj u v ∧ dist G r u + 1 = dist G r v := by
    intro v hv hne
    have hfin : dist G r v ≠ ⊤ := dist_ne_top_iff.mpr hv
    cases hd : dist G r v with
    | top => exact (hfin hd).elim
    | coe k =>
      cases k with
      | zero => exact (hne (dist_eq_zero_iff.mp hd)).elim
      | succ m =>
        rcases exists_pred_of_dist_eq_succ hd with ⟨u, hadj, hdu⟩
        exact ⟨u, hadj, by simp [hdu]⟩
  let parent : V → Option V := fun v ↦
    if h : Relation.ReflTransGen G.Adj r v ∧ v ≠ r then
      some (Classical.choose (hpar v h.1 h.2))
    else none
  let T : Digraph V := { Adj := fun u v ↦ parent v = some u }
  have hT_le : T ≤ G := by
    intro u v huv
    change parent v = some u at huv
    by_cases h : Relation.ReflTransGen G.Adj r v ∧ v ≠ r
    · have hu : Classical.choose (hpar v h.1 h.2) = u := by
        simpa [parent, h] using huv
      subst hu
      exact (Classical.choose_spec (hpar v h.1 h.2)).1
    · simp [parent, h] at huv
  have hT_dist_step : ∀ ⦃u v : V⦄, T.Adj u v → dist G r u + 1 = dist G r v := by
    intro u v huv
    change parent v = some u at huv
    by_cases h : Relation.ReflTransGen G.Adj r v ∧ v ≠ r
    · have hu : Classical.choose (hpar v h.1 h.2) = u := by
        simpa [parent, h] using huv
      subst hu
      exact (Classical.choose_spec (hpar v h.1 h.2)).2
    · simp [parent, h] at huv
  have hT_reach_u : ∀ ⦃u v : V⦄, T.Adj u v → Relation.ReflTransGen G.Adj r u := by
    intro u v huv
    have hd : dist G r u + 1 = dist G r v := hT_dist_step huv
    have hv : Relation.ReflTransGen G.Adj r v := by
      change parent v = some u at huv
      by_cases h : Relation.ReflTransGen G.Adj r v ∧ v ≠ r
      · exact h.1
      · simp [parent, h] at huv
    have hfin : dist G r v ≠ ⊤ := dist_ne_top_iff.mpr hv
    rw [← dist_ne_top_iff]
    intro htop
    rw [htop] at hd
    simp at hd
    exact hfin hd.symm
  have hwalk_T : ∀ (k : ℕ) (v : V), dist G r v = k → HasWalkLen T r k v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvr : v = r := dist_eq_zero_iff.mp hv
      subst hvr
      exact .zero
    | succ m ih =>
      intro v hv
      have hv_reach : Relation.ReflTransGen G.Adj r v :=
        dist_ne_top_iff.mp (by simp [hv])
      have hv_ne : v ≠ r := by
        intro heq
        rw [heq, dist_self] at hv
        have h0 : ((0 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by simpa using hv
        exact absurd (Nat.cast_injective h0) (by omega)
      let u := Classical.choose (hpar v hv_reach hv_ne)
      have hu_spec := Classical.choose_spec (hpar v hv_reach hv_ne)
      have huv_T : T.Adj u v := by
        change parent v = some u
        simp [parent, hv_reach, hv_ne, u]
      have hdu : dist G r u = m := by
        have h1 : dist G r u + 1 = ((m + 1 : ℕ) : ℕ∞) := hu_spec.2.trans hv
        cases hu : dist G r u with
        | top =>
          rw [hu] at h1
          have htop : (⊤ : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by simpa using h1
          exact (ENat.natCast_ne_top (m + 1) htop.symm).elim
        | coe d =>
          rw [hu] at h1
          have hdm : d + 1 = m + 1 :=
            Nat.cast_injective (show ((d + 1 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) by simpa using h1)
          exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) (by omega)
      exact .succ (ih u hdu) huv_T
  have hdist_eq : ∀ v, dist T r v = dist G r v := by
    intro v
    apply le_antisymm _ (dist_anti hT_le r v)
    cases h : dist G r v with
    | top => exact le_top
    | coe k => exact dist_le_of_hasWalkLen (hwalk_T k v h)
  have harb : (T.induce (reachableSet G r)).IsOutArborescence ⟨r, self_mem_reachableSet G r⟩ := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨u, _⟩ hadj
      have h1 : parent r = some u := Digraph.induce_adj.mp hadj
      simp [parent] at h1
    · intro ⟨v, hv⟩ hne
      have hv_reach : Relation.ReflTransGen G.Adj r v := hv
      have hvne : v ≠ r := fun h ↦ hne (Subtype.ext h)
      let u := Classical.choose (hpar v hv_reach hvne)
      have huv_T : T.Adj u v := by
        change parent v = some u
        simp [parent, hv_reach, hvne, u]
      refine ⟨⟨u, hT_reach_u huv_T⟩, Digraph.induce_adj.mpr huv_T, ?_⟩
      intro ⟨u', _⟩ hadj'
      have h1 : parent v = some u' := Digraph.induce_adj.mp hadj'
      have h2 : parent v = some u := huv_T
      exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    · intro ⟨v, hv⟩
      have hfin : dist G r v ≠ ⊤ := dist_ne_top_iff.mpr hv
      cases hk : dist G r v with
      | top => exact (hfin hk).elim
      | coe k =>
        have hwalk : HasWalkLen T r k v := hwalk_T k v hk
        suffices ∀ {m : ℕ} {w : V} (hw : HasWalkLen T r m w),
            Relation.ReflTransGen (T.induce (reachableSet G r)).Adj
              ⟨r, self_mem_reachableSet G r⟩
              ⟨w, reflTransGen_iff_exists_hasWalkLen.mpr ⟨m, hw.mono hT_le⟩⟩ from
          this hwalk
        intro m w hw
        induction hw with
        | zero => exact .refl
        | succ _ hadj ih => exact .tail ih (Digraph.induce_adj.mpr hadj)
  exact ⟨T, IsBFSTree.of_dist_eq hT_le hT_reach_u harb hdist_eq⟩

/-- Non-uniqueness of BFS spanning trees (`main.tex` §1, lines 122–123): on a 4-vertex diamond
`0 → 1, 0 → 2, 1 → 3, 2 → 3`, there exist two distinct BFSTs rooted at `0`. -/
theorem exists_two_distinct_isBFSTree :
    ∃ (G T₁ T₂ : Digraph (Fin 4)) (r : Fin 4),
      IsBFSTree G T₁ r ∧ IsBFSTree G T₂ r ∧ T₁ ≠ T₂ := by
  let G : Digraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) }
  let T₁ : Digraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) }
  let T₂ : Digraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) }
  have hreachG : ∀ v : Fin 4, Relation.ReflTransGen G.Adj 0 v := by
    intro v
    fin_cases v
    · exact .refl
    · exact .single (by simp [G])
    · exact .single (by simp [G])
    · exact .tail (.single (by simp [G] : G.Adj 0 1)) (by simp [G])
  have hdG : ∀ v : Fin 4, dist G 0 v = match v with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 := by
    intro v
    fin_cases v
    · simp
    · rw [show (match (1 : Fin 4) with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2) = ((1 : ℕ) : ℕ∞)
        from rfl, dist_eq_coe_iff]
      refine ⟨.succ .zero (by simp [G]), fun m hm hw ↦ ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact absurd (hasWalkLen_zero_iff.mp hw) (by decide)
    · rw [show (match (2 : Fin 4) with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2) = ((1 : ℕ) : ℕ∞)
        from rfl, dist_eq_coe_iff]
      refine ⟨.succ .zero (by simp [G]), fun m hm hw ↦ ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact absurd (hasWalkLen_zero_iff.mp hw) (by decide)
    · rw [show (match (3 : Fin 4) with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2) = ((2 : ℕ) : ℕ∞)
        from rfl, dist_eq_coe_iff]
      refine ⟨.succ (.succ .zero (by simp [G] : G.Adj 0 1)) (by simp [G]), fun m hm hw ↦ ?_⟩
      match m with
      | 0 => exact absurd (hasWalkLen_zero_iff.mp hw) (by decide)
      | 1 =>
        rcases hasWalkLen_succ_iff.mp hw with ⟨u, hu, hadj⟩
        have hu0 : 0 = u := hasWalkLen_zero_iff.mp hu
        subst hu0
        simp [G] at hadj
      | m + 2 => omega
  have hT₁_le : T₁ ≤ G := by intro u v h; simp only [T₁, G] at h ⊢; tauto
  have hT₂_le : T₂ ≤ G := by intro u v h; simp only [T₂, G] at h ⊢; tauto
  have hT₁_dist : ∀ v : Fin 4, dist T₁ 0 v = dist G 0 v := by
    intro v
    apply le_antisymm _ (dist_anti hT₁_le 0 v)
    rw [hdG v]
    fin_cases v
    · simp
    · exact dist_le_of_hasWalkLen (.succ .zero (by simp [T₁]))
    · exact dist_le_of_hasWalkLen (.succ .zero (by simp [T₁]))
    · exact dist_le_of_hasWalkLen (.succ (.succ .zero (by simp [T₁] : T₁.Adj 0 1))
        (by simp [T₁]))
  have hT₂_dist : ∀ v : Fin 4, dist T₂ 0 v = dist G 0 v := by
    intro v
    apply le_antisymm _ (dist_anti hT₂_le 0 v)
    rw [hdG v]
    fin_cases v
    · simp
    · exact dist_le_of_hasWalkLen (.succ .zero (by simp [T₂]))
    · exact dist_le_of_hasWalkLen (.succ .zero (by simp [T₂]))
    · exact dist_le_of_hasWalkLen (.succ (.succ .zero (by simp [T₂] : T₂.Adj 0 2))
        (by simp [T₂]))
  have hT₁_arb :
      (T₁.induce (reachableSet G 0)).IsOutArborescence ⟨0, self_mem_reachableSet G 0⟩ := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, _⟩ h; have h' := Digraph.induce_adj.mp h; simp [T₁] at h'
    · rintro ⟨v, _⟩ hne
      have hvne : v ≠ 0 := fun h ↦ hne (Subtype.ext h)
      fin_cases v
      · exact (hvne rfl).elim
      · refine ⟨⟨0, self_mem_reachableSet G 0⟩, Digraph.induce_adj.mpr (by simp [T₁]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu0 : u = 0 := by simpa [T₁] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu0
      · refine ⟨⟨0, self_mem_reachableSet G 0⟩, Digraph.induce_adj.mpr (by simp [T₁]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu0 : u = 0 := by simpa [T₁] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu0
      · refine ⟨⟨1, hreachG 1⟩, Digraph.induce_adj.mpr (by simp [T₁]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu1 : u = 1 := by simpa [T₁] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu1
    · rintro ⟨v, hv⟩
      fin_cases v
      · exact .refl
      · exact .single (Digraph.induce_adj.mpr (by simp [T₁]))
      · exact .single (Digraph.induce_adj.mpr (by simp [T₁]))
      · have h01 : (T₁.induce (reachableSet G 0)).Adj ⟨0, self_mem_reachableSet G 0⟩
            ⟨1, hreachG 1⟩ := Digraph.induce_adj.mpr (by simp [T₁])
        have h13 : (T₁.induce (reachableSet G 0)).Adj ⟨1, hreachG 1⟩ ⟨3, hv⟩ :=
          Digraph.induce_adj.mpr (by simp [T₁])
        exact .tail (.single h01) h13
  have hT₂_arb :
      (T₂.induce (reachableSet G 0)).IsOutArborescence ⟨0, self_mem_reachableSet G 0⟩ := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, _⟩ h; have h' := Digraph.induce_adj.mp h; simp [T₂] at h'
    · rintro ⟨v, _⟩ hne
      have hvne : v ≠ 0 := fun h ↦ hne (Subtype.ext h)
      fin_cases v
      · exact (hvne rfl).elim
      · refine ⟨⟨0, self_mem_reachableSet G 0⟩, Digraph.induce_adj.mpr (by simp [T₂]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu0 : u = 0 := by simpa [T₂] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu0
      · refine ⟨⟨0, self_mem_reachableSet G 0⟩, Digraph.induce_adj.mpr (by simp [T₂]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu0 : u = 0 := by simpa [T₂] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu0
      · refine ⟨⟨2, hreachG 2⟩, Digraph.induce_adj.mpr (by simp [T₂]), ?_⟩
        rintro ⟨u, _⟩ hu
        have hu2 : u = 2 := by simpa [T₂] using Digraph.induce_adj.mp hu
        exact Subtype.ext hu2
    · rintro ⟨v, hv⟩
      fin_cases v
      · exact .refl
      · exact .single (Digraph.induce_adj.mpr (by simp [T₂]))
      · exact .single (Digraph.induce_adj.mpr (by simp [T₂]))
      · have h02 : (T₂.induce (reachableSet G 0)).Adj ⟨0, self_mem_reachableSet G 0⟩
            ⟨2, hreachG 2⟩ := Digraph.induce_adj.mpr (by simp [T₂])
        have h23 : (T₂.induce (reachableSet G 0)).Adj ⟨2, hreachG 2⟩ ⟨3, hv⟩ :=
          Digraph.induce_adj.mpr (by simp [T₂])
        exact .tail (.single h02) h23
  refine ⟨G, T₁, T₂, 0,
    IsBFSTree.of_dist_eq hT₁_le (fun u _ _ ↦ hreachG u) hT₁_arb hT₁_dist,
    IsBFSTree.of_dist_eq hT₂_le (fun u _ _ ↦ hreachG u) hT₂_arb hT₂_dist, ?_⟩
  intro heq
  have h13 : T₁.Adj 1 3 := by simp [T₁]
  rw [heq] at h13
  simp [T₂] at h13

/-- A list `σ` of distinct vertices is a BFS ordering of a directed graph `G` (`main.tex` §1,
"BFS ordering", lines 125–133): for all `i < j < k`, whenever `(σ[i], σ[k]) ∈ E` and
`(σ[i], σ[j]) ∉ E`, there exists `q < i` such that `(σ[q], σ[j]) ∈ E`. -/
structure IsBFSOrdering (G : Digraph V) (σ : List V) : Prop where
  /-- The ordering visits each vertex at most once. -/
  nodup : σ.Nodup
  /-- Corneil--Krueger BFS ordering property. -/
  bfs_cond :
    ∀ (i j k : ℕ) (hi : i < σ.length) (hj : j < σ.length) (hk : k < σ.length),
      i < j → j < k → G.Adj σ[i] σ[k] → ¬ G.Adj σ[i] σ[j] →
      ∃ (q : ℕ) (hq : q < i), G.Adj σ[q] σ[j]

/-- Every singleton list `[r]` is a BFS ordering of any digraph. -/
theorem isBFSOrdering_singleton (G : Digraph V) (r : V) : IsBFSOrdering G [r] := by
  refine ⟨List.nodup_singleton r, ?_⟩
  intro i j k hi hj hk hij hjk
  simp at hi hj hk
  omega

/-- A faithful adjacency-list representation of a finite directed graph `G` storing duplicate-free
outgoing (`adjSucc`) and incoming (`adjPred`) neighbor lists. -/
structure AdjLists (G : Digraph V) where
  /-- Outgoing neighbor list of each vertex. -/
  adjSucc : V → List V
  /-- Incoming neighbor list of each vertex. -/
  adjPred : V → List V
  /-- Outgoing lists have no duplicate entries. -/
  nodup_succ : ∀ u, (adjSucc u).Nodup
  /-- Incoming lists have no duplicate entries. -/
  nodup_pred : ∀ v, (adjPred v).Nodup
  /-- Membership in `adjSucc u` matches `G.Adj u`. -/
  mem_succ_iff : ∀ u v, v ∈ adjSucc u ↔ G.Adj u v
  /-- Membership in `adjPred v` matches `G.Adj · v`. -/
  mem_pred_iff : ∀ u v, u ∈ adjPred v ↔ G.Adj u v

/-- Canonical adjacency lists for any decidable finite digraph. -/
noncomputable def AdjLists.ofFintype [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] : AdjLists G where
  adjSucc u := (Finset.univ.filter fun v ↦ G.Adj u v).toList
  adjPred v := (Finset.univ.filter fun u ↦ G.Adj u v).toList
  nodup_succ _ := Finset.nodup_toList _
  nodup_pred _ := Finset.nodup_toList _
  mem_succ_iff u v := by simp
  mem_pred_iff u v := by simp

/-- Adjacency-list update corresponding to inserting directed edge `(x, y)`. -/
def AdjLists.insertEdge [DecidableEq V] {G : Digraph V} (A : AdjLists G) (x y : V) :
    AdjLists (addEdge G x y) where
  adjSucc u := if u = x ∧ y ∉ A.adjSucc x then A.adjSucc x ++ [y] else A.adjSucc u
  adjPred v := if v = y ∧ x ∉ A.adjPred y then A.adjPred y ++ [x] else A.adjPred v
  nodup_succ u := by
    split_ifs with h
    · exact List.nodup_append.mpr ⟨A.nodup_succ x, List.nodup_singleton y,
        fun a ha b hb hab ↦ h.2 (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩
    · exact A.nodup_succ u
  nodup_pred v := by
    split_ifs with h
    · exact List.nodup_append.mpr ⟨A.nodup_pred y, List.nodup_singleton x,
        fun a ha b hb hab ↦ h.2 (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩
    · exact A.nodup_pred v
  mem_succ_iff u v := by
    split_ifs with h
    · rcases h with ⟨rfl, hnot⟩
      simp [A.mem_succ_iff]
    · simp only [not_and_or, not_not] at h
      rcases h with hne | hmem
      · simp [A.mem_succ_iff, hne]
      · by_cases hux : u = x
        · subst hux
          simp only [addEdge_adj, true_and, A.mem_succ_iff]
          exact ⟨Or.inl, fun hor ↦ hor.elim id (fun hvy ↦ hvy ▸ (A.mem_succ_iff u y).mp hmem)⟩
        · simp [A.mem_succ_iff, hux]
  mem_pred_iff u v := by
    split_ifs with h
    · rcases h with ⟨rfl, hnot⟩
      simp [A.mem_pred_iff]
    · simp only [not_and_or, not_not] at h
      rcases h with hne | hmem
      · simp [A.mem_pred_iff, hne]
      · by_cases hvy : v = y
        · subst hvy
          simp only [addEdge_adj, and_true, A.mem_pred_iff]
          exact ⟨Or.inl, fun hor ↦ hor.elim id (fun hux ↦ hux ▸ (A.mem_pred_iff x v).mp hmem)⟩
        · simp [A.mem_pred_iff, hvy]

/-- Adjacency-list update corresponding to deleting directed edge `(x, y)`. -/
def AdjLists.deleteEdge [DecidableEq V] {G : Digraph V} (A : AdjLists G) (x y : V) :
    AdjLists (delEdge G x y) where
  adjSucc u := if u = x then (A.adjSucc x).erase y else A.adjSucc u
  adjPred v := if v = y then (A.adjPred y).erase x else A.adjPred v
  nodup_succ u := by
    split_ifs with h
    · exact (A.nodup_succ x).erase y
    · exact A.nodup_succ u
  nodup_pred v := by
    split_ifs with h
    · exact (A.nodup_pred y).erase x
    · exact A.nodup_pred v
  mem_succ_iff u v := by
    split_ifs with h
    · subst h
      rw [(A.nodup_succ u).mem_erase_iff, A.mem_succ_iff]
      simp [and_comm]
    · simp [A.mem_succ_iff, h]
  mem_pred_iff u v := by
    split_ifs with h
    · subst h
      rw [(A.nodup_pred v).mem_erase_iff, A.mem_pred_iff]
      simp [and_comm]
    · simp [A.mem_pred_iff, h]

end BFSTreeAndOrdering

end Papers.arxiv_2604_12370

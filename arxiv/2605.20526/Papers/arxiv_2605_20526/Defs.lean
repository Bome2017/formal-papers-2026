module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Broadcast domination definitions and metric facts

Core definitions and elementary metric lemmas for Kleitos Papadopoulos,
*An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`),
Sections 1–3.

## Main definitions

* `closedBall`, `openNeighborhood`: closed graph balls `B_G(v, p)` and open set neighborhoods
  `N_G(S)`.
* `IsBroadcast`, `activeVertices`, `IsDominatingBroadcast`, `broadcastCost`: legal broadcasts
  `f : V → {0, ..., diam(G)}`, active vertices `V_f`, dominating broadcasts, and total cost.
* `IsEfficientBroadcast`, `dominationGraph`, `IsPathGraph`, `IsCycleGraph`,
  `IsPathEfficientBroadcast`: efficient broadcasts and path/cycle domination graphs `G_f`.
* `broadcastDominationNumber`, `pathBroadcastDominationNumber`, `IsOptimalBroadcast`,
  `IsOptimalPathBroadcast`: optimal broadcast domination numbers `γ_b(G)` and `γ_path(G)`.

## Main results

* `ball_intersection_iff` (`lem:intersection`): `B(a, p) ∩ B(b, q)` is nonempty iff
  `dist(a, b) ≤ p + q`.
* `disjoint_ball_adj_iff_dist_eq` (`lem:tight`): for disjoint balls `B(a, p)` and `B(b, q)`,
  an edge joins them iff `dist(a, b) = p + q + 1`.
* `broadcastDominationNumber_le_radius`, `pathBroadcastDominationNumber_le_radius`: radial
  upper bounds and attainment of optimal broadcasts on connected graphs with at least two vertices.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph

section MetricBasics

variable {V : Type*} (G : SimpleGraph V)

/-- The closed ball `B_G(v, p) = {x ∈ V : edist_G(v, x) ≤ p}` around `v` of radius `p`.
Using `edist` avoids the totalized `dist = 0` value on disconnected graphs. -/
def closedBall (v : V) (p : ℕ) : Set V :=
  {x : V | G.edist v x ≤ p}

/-- Open neighborhood `N_G(S) = {x ∈ V \ S : ∃ y ∈ S, G.Adj x y}` of a vertex set `S`. -/
def openNeighborhood (S : Set V) : Set V :=
  {x : V | x ∉ S ∧ ∃ y ∈ S, G.Adj x y}

/-- Membership in `closedBall G v p` in terms of extended graph distance. -/
theorem mem_closedBall_iff {v x : V} {p : ℕ} :
    x ∈ closedBall G v p ↔ G.edist v x ≤ p :=
  Iff.rfl

/-- Membership in `closedBall G v p` in terms of reachability and `SimpleGraph.dist`. -/
theorem mem_closedBall_iff_reachable_dist {v x : V} {p : ℕ} :
    x ∈ closedBall G v p ↔ G.Reachable v x ∧ G.dist v x ≤ p := by
  rw [mem_closedBall_iff]
  constructor
  · intro h
    have hne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top p) h
    have hr : G.Reachable v x := edist_ne_top_iff_reachable.mp hne
    rw [← hr.coe_dist_eq_edist] at h
    exact ⟨hr, Nat.cast_le.mp h⟩
  · rintro ⟨hr, hd⟩
    rw [← hr.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hd

/-- On a connected graph, `x ∈ closedBall G v p` iff `G.dist v x ≤ p`. -/
theorem mem_closedBall_iff_dist {G : SimpleGraph V} (hG : G.Connected) {v x : V} {p : ℕ} :
    x ∈ closedBall G v p ↔ G.dist v x ≤ p := by
  rw [mem_closedBall_iff_reachable_dist]
  exact and_iff_right (hG v x)

/-- Every vertex lies in its own closed ball of any radius `p`. -/
@[simp] theorem mem_closedBall_self (v : V) (p : ℕ) : v ∈ closedBall G v p := by
  rw [mem_closedBall_iff, edist_self]
  exact zero_le

/-- Closed balls are symmetric in center and point. -/
theorem mem_closedBall_comm {v x : V} {p : ℕ} :
    x ∈ closedBall G v p ↔ v ∈ closedBall G x p := by
  simp only [mem_closedBall_iff, edist_comm]

/-- Closed balls are monotone in the radius. -/
@[gcongr] theorem closedBall_mono {v : V} {p q : ℕ} (hpq : p ≤ q) :
    closedBall G v p ⊆ closedBall G v q := fun _ hx =>
  (mem_closedBall_iff G).mpr (le_trans hx (Nat.cast_le.mpr hpq))

/-- Membership in the open neighborhood `openNeighborhood G S`. -/
theorem mem_openNeighborhood_iff {S : Set V} {x : V} :
    x ∈ openNeighborhood G S ↔ x ∉ S ∧ ∃ y ∈ S, G.Adj x y :=
  Iff.rfl

/-- Helper: splitting a walk `w` at index `k ≤ w.length` yields a prefix walk of length `k`
and a suffix walk of length `w.length - k`. -/
private lemma walk_split_at {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    ∀ k ≤ w.length,
      (∃ w₁ : G.Walk a (w.getVert k), w₁.length = k) ∧
      (∃ w₂ : G.Walk (w.getVert k) b, w₂.length = w.length - k) := by
  induction w with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | @cons u v c hadj tail ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨⟨.nil, rfl⟩, ⟨.cons hadj tail, rfl⟩⟩
    | succ k' =>
      have hk' : k' ≤ tail.length := by simpa using hk
      obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := ih k' hk'
      refine ⟨⟨.cons hadj w₁, ?_⟩, ⟨w₂, ?_⟩⟩
      · simp [hw₁]
      · simpa [Walk.getVert_cons_succ, Walk.length_cons] using hw₂

/-- Helper: on a walk `w` from `a` to `b`, for any `k ≤ w.length`, the `k`-th vertex satisfies
`G.edist a (w.getVert k) ≤ k` and `G.edist (w.getVert k) b ≤ ↑(w.length - k)`. -/
private lemma walk_getVert_dist_bounds {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (k : ℕ) (hk : k ≤ w.length) :
    G.edist a (w.getVert k) ≤ k ∧ G.edist (w.getVert k) b ≤ ((w.length - k : ℕ) : ℕ∞) := by
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := walk_split_at w k hk
  have h1 := SimpleGraph.edist_le w₁
  have h2 := SimpleGraph.edist_le w₂
  rw [hw₁] at h1
  rw [hw₂] at h2
  exact ⟨h1, h2⟩

/-- Helper: adjacent vertices along a walk `w` at indices `k` and `k + 1`. -/
private lemma walk_adj_getVert_succ {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    ∀ k < w.length, G.Adj (w.getVert k) (w.getVert (k + 1)) := by
  induction w with
  | nil =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero _)
  | @cons u v c hadj tail ih =>
    intro k hk
    cases k with
    | zero =>
      simpa [Walk.getVert_zero] using hadj
    | succ k' =>
      exact ih k' (by simpa using hk)

/-- Helper: every vertex along a walk of length `≤ p` from `v` lies in `closedBall G v p`. -/
private lemma walk_mem_closedBall_of_length_le {G : SimpleGraph V} {v x : V} {p : ℕ}
    (w : G.Walk v x) (hw : w.length ≤ p) :
    ∀ k ≤ w.length, w.getVert k ∈ closedBall G v p := by
  intro k hk
  rw [mem_closedBall_iff]
  exact le_trans (walk_getVert_dist_bounds w k hk).1 (Nat.cast_le.mpr (le_trans hk hw))

/-- Every vertex in `closedBall G v p` is connected to `v` inside the induced subgraph on
`closedBall G v p`, so `G.induce (closedBall G v p)` is connected. -/
theorem connected_induce_closedBall (v : V) (p : ℕ) :
    (G.induce (closedBall G v p)).Connected := by
  have hmem : v ∈ closedBall G v p := mem_closedBall_self G v p
  have hreach_all : ∀ y : closedBall G v p,
      (G.induce (closedBall G v p)).Reachable ⟨v, hmem⟩ y := by
    rintro ⟨x, hx⟩
    obtain ⟨hr, hd⟩ := (mem_closedBall_iff_reachable_dist G).mp hx
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hlen : w.length ≤ p := hw.symm ▸ hd
    have hreach : ∀ k (hk : k ≤ w.length),
        (G.induce (closedBall G v p)).Reachable ⟨v, hmem⟩
          ⟨w.getVert k, walk_mem_closedBall_of_length_le w hlen k hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (⟨w.getVert 0, walk_mem_closedBall_of_length_le w hlen 0 (Nat.zero_le _)⟩ :
            closedBall G v p) = ⟨v, hmem⟩ := Subtype.ext (Walk.getVert_zero w)
        rw [h0]
      | succ k' ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hadj : (G.induce (closedBall G v p)).Adj
            ⟨w.getVert k', walk_mem_closedBall_of_length_le w hlen k' (Nat.le_of_succ_le hk)⟩
            ⟨w.getVert (k' + 1), walk_mem_closedBall_of_length_le w hlen (k' + 1) hk⟩ :=
          walk_adj_getVert_succ w k' hk
        exact hprev.trans hadj.reachable
    have hend := hreach w.length le_rfl
    have hlast : (⟨w.getVert w.length, walk_mem_closedBall_of_length_le w hlen w.length le_rfl⟩ :
        closedBall G v p) = ⟨x, hx⟩ := Subtype.ext (Walk.getVert_length w)
    rwa [hlast] at hend
  exact
    { preconnected := fun x y => (hreach_all x).symm.trans (hreach_all y)
      nonempty := ⟨⟨v, hmem⟩⟩ }

/-- **Lemma 3.1 (`lem:intersection`)**: On a connected graph, two closed balls `B(a, p)` and
`B(b, q)` intersect iff `dist(a, b) ≤ p + q`. -/
theorem ball_intersection_iff {G : SimpleGraph V} (hG : G.Connected) (a b : V) (p q : ℕ) :
    (closedBall G a p ∩ closedBall G b q).Nonempty ↔ G.dist a b ≤ p + q := by
  constructor
  · rintro ⟨z, hza, hzb⟩
    rw [mem_closedBall_iff_dist hG] at hza hzb
    have hzbc : G.dist z b ≤ q := by rwa [dist_comm]
    calc
      G.dist a b ≤ G.dist a z + G.dist z b := hG.dist_triangle
      _ ≤ p + q := Nat.add_le_add hza hzbc
  · intro hle
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
    let k := min p w.length
    have hk : k ≤ w.length := min_le_right p w.length
    obtain ⟨h1, h2⟩ := walk_getVert_dist_bounds w k hk
    refine ⟨w.getVert k, ?_, ?_⟩
    · rw [mem_closedBall_iff]
      exact le_trans h1 (Nat.cast_le.mpr (min_le_left p w.length))
    · rw [mem_closedBall_iff, edist_comm]
      have hsub : w.length - k ≤ q := by
        dsimp only [k]
        omega
      exact le_trans h2 (Nat.cast_le.mpr hsub)

/-- **Lemma 3.2 (`lem:tight`)**: Let `X = B(a, p)` and `Y = B(b, q)` be disjoint closed balls
in a connected graph `G`. There is an edge between `X` and `Y` iff `dist(a, b) = p + q + 1`. -/
theorem disjoint_ball_adj_iff_dist_eq {G : SimpleGraph V} (hG : G.Connected) {a b : V} {p q : ℕ}
    (hdisj : Disjoint (closedBall G a p) (closedBall G b q)) :
    (∃ x ∈ closedBall G a p, ∃ y ∈ closedBall G b q, G.Adj x y) ↔ G.dist a b = p + q + 1 := by
  have hgt : p + q < G.dist a b := by
    by_contra hle
    push Not at hle
    obtain ⟨z, hza, hzb⟩ := (ball_intersection_iff hG a b p q).mpr hle
    exact Set.disjoint_left.mp hdisj hza hzb
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [mem_closedBall_iff_dist hG] at hx hy
    have hyb : G.dist y b ≤ q := by rwa [dist_comm]
    have hle : G.dist a b ≤ p + q + 1 := by
      calc
        G.dist a b ≤ G.dist a x + G.dist x b := hG.dist_triangle
        _ ≤ G.dist a x + (G.dist x y + G.dist y b) :=
            Nat.add_le_add_left hG.dist_triangle _
        _ = G.dist a x + (1 + G.dist y b) := by
            rw [dist_eq_one_iff_adj.mpr hxy]
        _ ≤ p + (1 + q) := Nat.add_le_add hx (Nat.add_le_add_left hyb 1)
        _ = p + q + 1 := by omega
    omega
  · intro heq
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
    have hlt : p < w.length := by omega
    have hle1 : p ≤ w.length := Nat.le_of_lt hlt
    have hle2 : p + 1 ≤ w.length := hlt
    obtain ⟨ha, _⟩ := walk_getVert_dist_bounds w p hle1
    obtain ⟨_, hb⟩ := walk_getVert_dist_bounds w (p + 1) hle2
    refine ⟨w.getVert p, ?_, w.getVert (p + 1), ?_, walk_adj_getVert_succ w p hlt⟩
    · exact ha
    · rw [mem_closedBall_iff, edist_comm]
      have hsub : w.length - (p + 1) = q := by omega
      rwa [hsub] at hb

/-- Converse of Lemma 3.2 without pre-assuming disjointness: if `dist(a, b) = p + q + 1`, then
`B(a, p)` and `B(b, q)` are disjoint and joined by an edge. -/
theorem disjoint_and_adj_of_dist_eq {G : SimpleGraph V} (hG : G.Connected) {a b : V} {p q : ℕ}
    (heq : G.dist a b = p + q + 1) :
    Disjoint (closedBall G a p) (closedBall G b q) ∧
      ∃ x ∈ closedBall G a p, ∃ y ∈ closedBall G b q, G.Adj x y := by
  have hdisj : Disjoint (closedBall G a p) (closedBall G b q) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      ball_intersection_iff hG]
    omega
  exact ⟨hdisj, (disjoint_ball_adj_iff_dist_eq hG hdisj).mpr heq⟩

/-- Characterization of the open neighborhood of a closed ball: on a connected graph,
`z ∈ N(B(v, p))` iff `dist(v, z) = p + 1`. -/
theorem mem_openNeighborhood_closedBall_iff {G : SimpleGraph V} (hG : G.Connected)
    {v z : V} {p : ℕ} :
    z ∈ openNeighborhood G (closedBall G v p) ↔ G.dist v z = p + 1 := by
  rw [mem_openNeighborhood_iff, mem_closedBall_iff_dist hG]
  constructor
  · rintro ⟨hnot, y, hy, hzy⟩
    rw [mem_closedBall_iff_dist hG] at hy
    have hle : G.dist v z ≤ p + 1 := by
      calc
        G.dist v z ≤ G.dist v y + G.dist y z := hG.dist_triangle
        _ = G.dist v y + 1 := by rw [dist_eq_one_iff_adj.mpr hzy.symm]
        _ ≤ p + 1 := Nat.add_le_add_right hy 1
    omega
  · intro heq
    refine ⟨by omega, ?_⟩
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v z
    have hlt : p < w.length := by omega
    have hle : p ≤ w.length := Nat.le_of_lt hlt
    obtain ⟨hy, _⟩ := walk_getVert_dist_bounds w p hle
    have hadj : G.Adj (w.getVert p) (w.getVert (p + 1)) := walk_adj_getVert_succ w p hlt
    have hlast : w.getVert (p + 1) = z := by
      have : p + 1 = w.length := by omega
      rw [this, Walk.getVert_length]
    rw [hlast] at hadj
    exact ⟨w.getVert p, hy, hadj.symm⟩

end MetricBasics

section BroadcastDefs

variable {V : Type*}

/-- A legal broadcast assigns every vertex a power in `{0, 1, ..., diam(G)}`. -/
def IsBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ v : V, f v ≤ G.diam

/-- Characterization of `IsBroadcast`. -/
theorem isBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsBroadcast G f ↔ ∀ v : V, f v ≤ G.diam :=
  Iff.rfl

/-- The set `V_f = {v ∈ V : f(v) > 0}` of active (broadcasting) vertices. -/
def activeVertices (f : V → ℕ) : Set V :=
  {v : V | 0 < f v}

/-- Membership in `activeVertices f`. -/
theorem mem_activeVertices_iff {f : V → ℕ} {v : V} :
    v ∈ activeVertices f ↔ 0 < f v :=
  Iff.rfl

/-- A dominating broadcast is a legal broadcast such that every vertex belongs to the closed ball
of some active broadcasting vertex. -/
structure IsDominatingBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop where
  /-- Every vertex receives a legal power `≤ diam(G)`. -/
  le_diam : ∀ v : V, f v ≤ G.diam
  /-- Every vertex lies in `B_G(v, f(v))` for some active vertex `v` (`f(v) > 0`). -/
  dominates : ∀ x : V, ∃ v : V, 0 < f v ∧ x ∈ closedBall G v (f v)

/-- A dominating broadcast is a legal broadcast. -/
theorem IsDominatingBroadcast.isBroadcast {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDominatingBroadcast G f) : IsBroadcast G f :=
  hf.le_diam

/-- The total cost `cost(f) = ∑ᶠ v, f(v)` of a broadcast (equals `∑ v, f(v)` on finite types). -/
noncomputable def broadcastCost (f : V → ℕ) : ℕ :=
  ∑ᶠ v : V, f v

/-- On a `Fintype`, `broadcastCost f = ∑ v : V, f v`. -/
theorem broadcastCost_eq_sum [Fintype V] (f : V → ℕ) :
    broadcastCost f = ∑ v : V, f v :=
  finsum_eq_sum_of_fintype f

/-- Every vertex value is bounded by `broadcastCost f` on a finite type. -/
theorem apply_le_broadcastCost [Finite V] (f : V → ℕ) (v : V) :
    f v ≤ broadcastCost f := by
  have := Fintype.ofFinite V
  rw [broadcastCost_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

/-- An efficient broadcast is a dominating broadcast whose active balls are pairwise disjoint. -/
structure IsEfficientBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop where
  /-- The broadcast is dominating. -/
  isDominating : IsDominatingBroadcast G f
  /-- Distinct active vertices have disjoint closed broadcast balls. -/
  pairwise_disjoint : ∀ u v : V, 0 < f u → 0 < f v → u ≠ v →
    Disjoint (closedBall G u (f u)) (closedBall G v (f v))

/-- The domination graph `G_f` of a broadcast `f`: vertices are active vertices `{v // 0 < f v}`,
and distinct active vertices `u, v` are adjacent iff there is an edge of `G` between
`B_G(u, f(u))` and `B_G(v, f(v))`. -/
def dominationGraph (G : SimpleGraph V) (f : V → ℕ) : SimpleGraph {v : V // 0 < f v} where
  Adj u v := u ≠ v ∧
    ∃ x ∈ closedBall G u.1 (f u.1), ∃ y ∈ closedBall G v.1 (f v.1), G.Adj x y
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := h
    exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ hu => hu.1 rfl⟩

/-- Adjacency characterization for `dominationGraph G f`. -/
theorem dominationGraph_adj_iff {G : SimpleGraph V} {f : V → ℕ} {u v : {w : V // 0 < f w}} :
    (dominationGraph G f).Adj u v ↔
      u ≠ v ∧ ∃ x ∈ closedBall G u.1 (f u.1), ∃ y ∈ closedBall G v.1 (f v.1), G.Adj x y :=
  Iff.rfl

/-- A graph `H` is a path graph iff it is isomorphic to `SimpleGraph.pathGraph k` for some `k ≥ 1`.
In particular, a one-vertex graph is a one-vertex path `pathGraph 1`. -/
def IsPathGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (H ≃g SimpleGraph.pathGraph k)

/-- Characterization of `IsPathGraph`. -/
theorem isPathGraph_iff {W : Type*} {H : SimpleGraph W} :
    IsPathGraph H ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (H ≃g SimpleGraph.pathGraph k) :=
  Iff.rfl

/-- A graph `H` is a cycle graph iff it is isomorphic to `SimpleGraph.cycleGraph k` for some
`k ≥ 3`. -/
def IsCycleGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ Nonempty (H ≃g SimpleGraph.cycleGraph k)

/-- Characterization of `IsCycleGraph`. -/
theorem isCycleGraph_iff {W : Type*} {H : SimpleGraph W} :
    IsCycleGraph H ↔ ∃ k : ℕ, 3 ≤ k ∧ Nonempty (H ≃g SimpleGraph.cycleGraph k) :=
  Iff.rfl

/-- An efficient dominating broadcast whose domination graph `G_f` is a path. -/
structure IsPathEfficientBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop where
  /-- The broadcast is efficient and dominating. -/
  isEfficient : IsEfficientBroadcast G f
  /-- Its domination graph `G_f` is a path graph. -/
  isPath : IsPathGraph (dominationGraph G f)

/-- The optimal broadcast domination number `γ_b(G)`, with the convention `γ_b(K_1) = 0` for
graphs on at most one vertex. -/
noncomputable def broadcastDominationNumber (G : SimpleGraph V) : ℕ :=
  if Nat.card V ≤ 1 then 0
  else sInf {c : ℕ | ∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = c}

/-- The minimum cost `γ_path(G)` of an efficient dominating broadcast whose domination graph
is a path, with the convention `γ_path(K_1) = 0` for graphs on at most one vertex. -/
noncomputable def pathBroadcastDominationNumber (G : SimpleGraph V) : ℕ :=
  if Nat.card V ≤ 1 then 0
  else sInf {c : ℕ | ∃ f : V → ℕ, IsPathEfficientBroadcast G f ∧ broadcastCost f = c}

/-- A broadcast is optimal for `G` iff it is dominating and achieves cost `γ_b(G)`. -/
structure IsOptimalBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop where
  /-- The broadcast is dominating. -/
  isDominating : IsDominatingBroadcast G f
  /-- Its cost achieves `γ_b(G)`. -/
  cost_eq : broadcastCost f = broadcastDominationNumber G

/-- A broadcast is an optimal path broadcast for `G` iff it is efficient, has a path domination
graph, and achieves cost `γ_path(G)`. -/
structure IsOptimalPathBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop where
  /-- The broadcast is efficient and path-shaped. -/
  isPathEfficient : IsPathEfficientBroadcast G f
  /-- Its cost achieves `γ_path(G)`. -/
  cost_eq : broadcastCost f = pathBroadcastDominationNumber G

/-- The integer eccentricity `ecc_G(v)` of a vertex `v`, obtained as `(G.eccent v).toNat`. -/
noncomputable def graphEccent (G : SimpleGraph V) (v : V) : ℕ :=
  (G.eccent v).toNat

/-- The integer radius `rad(G)` of a graph, obtained as `G.radius.toNat`. -/
noncomputable def graphRadius (G : SimpleGraph V) : ℕ :=
  G.radius.toNat

/-- The radial broadcast placing power `p` at a single vertex `c` and `0` elsewhere. -/
def singleBroadcast [DecidableEq V] (c : V) (p : ℕ) : V → ℕ :=
  fun v => if v = c then p else 0

/-- Evaluation of `singleBroadcast c p` at `c`. -/
@[simp] theorem singleBroadcast_self [DecidableEq V] (c : V) (p : ℕ) :
    singleBroadcast c p c = p := by
  simp [singleBroadcast]

/-- Evaluation of `singleBroadcast c p` at `v ≠ c`. -/
@[simp] theorem singleBroadcast_of_ne [DecidableEq V] {c v : V} (h : v ≠ c) (p : ℕ) :
    singleBroadcast c p v = 0 := by
  simp [singleBroadcast, h]

/-- The cost of `singleBroadcast c p` is `p`. -/
@[simp] theorem broadcastCost_singleBroadcast [Finite V] [DecidableEq V] (c : V) (p : ℕ) :
    broadcastCost (singleBroadcast c p) = p := by
  have := Fintype.ofFinite V
  rw [broadcastCost_eq_sum]
  simp [singleBroadcast]

/-- On a graph with at most one vertex, `γ_b(G) = 0`. -/
theorem broadcastDominationNumber_of_card_le_one (G : SimpleGraph V)
    (h : Nat.card V ≤ 1) : broadcastDominationNumber G = 0 := by
  simp [broadcastDominationNumber, h]

/-- On a graph with at most one vertex, `γ_path(G) = 0`. -/
theorem pathBroadcastDominationNumber_of_card_le_one (G : SimpleGraph V)
    (h : Nat.card V ≤ 1) : pathBroadcastDominationNumber G = 0 := by
  simp [pathBroadcastDominationNumber, h]

/-- On a finite connected graph, `G.eccent v ≠ ⊤`. -/
theorem eccent_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hG
  exact ne_top_of_le_ne_top hed SimpleGraph.eccent_le_ediam

/-- On a finite connected graph, `(graphEccent G v : ℕ∞) = G.eccent v`. -/
theorem coe_graphEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (graphEccent G v : ℕ∞) = G.eccent v :=
  ENat.natCast_toNat (eccent_ne_top_of_connected hG v)

/-- On a finite connected graph, `(graphRadius G : ℕ∞) = G.radius`. -/
theorem coe_graphRadius [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    (graphRadius G : ℕ∞) = G.radius := by
  have : Nonempty V := hG.nonempty
  exact ENat.natCast_toNat ((SimpleGraph.radius_ne_top_iff).mpr hG)

/-- On a finite connected graph, `G.dist v x ≤ graphEccent G v` for all `v, x`. -/
theorem dist_le_graphEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v x : V) :
    G.dist v x ≤ graphEccent G v := by
  have h1 : G.edist v x ≤ G.eccent v := SimpleGraph.edist_le_eccent
  rw [← (hG v x).coe_dist_eq_edist, ← coe_graphEccent hG v] at h1
  exact Nat.cast_le.mp h1

/-- On a finite connected graph, `graphEccent G v ≤ G.diam`. -/
theorem graphEccent_le_diam [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    graphEccent G v ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hG
  have h1 : (graphEccent G v : ℕ∞) ≤ (G.diam : ℕ∞) := by
    rw [coe_graphEccent hG v, SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed]
    exact SimpleGraph.eccent_le_ediam
  exact Nat.cast_le.mp h1

/-- On a finite connected graph, `graphRadius G ≤ graphEccent G v`. -/
theorem graphRadius_le_graphEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    graphRadius G ≤ graphEccent G v := by
  have h1 : (graphRadius G : ℕ∞) ≤ (graphEccent G v : ℕ∞) := by
    rw [coe_graphRadius hG, coe_graphEccent hG v]
    exact SimpleGraph.radius_le_eccent
  exact Nat.cast_le.mp h1

/-- On a finite connected graph, `graphRadius G ≤ G.diam`. -/
theorem graphRadius_le_diam [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    graphRadius G ≤ G.diam := by
  obtain ⟨c⟩ := hG.nonempty
  exact (graphRadius_le_graphEccent hG c).trans (graphEccent_le_diam hG c)

/-- On a finite connected graph with at least two vertices, `1 ≤ graphRadius G`. -/
theorem one_le_graphRadius [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ graphRadius G := by
  have hne : G.radius ≠ 0 := SimpleGraph.radius_ne_zero_of_nontrivial
  have hcoe : (graphRadius G : ℕ∞) ≠ 0 := by rwa [coe_graphRadius hG]
  have h0 : graphRadius G ≠ 0 := by
    intro h
    apply hcoe
    simp [h]
  omega

/-- On a finite connected graph with at least two vertices, `1 ≤ graphEccent G v`. -/
theorem one_le_graphEccent [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : 1 ≤ graphEccent G v :=
  (one_le_graphRadius hG).trans (graphRadius_le_graphEccent hG v)

/-- On a finite connected graph with at least two vertices, `1 ≤ G.diam`. -/
theorem one_le_diam [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ G.diam :=
  (one_le_graphRadius hG).trans (graphRadius_le_diam hG)

/-- On a finite connected graph, `G.dist u v < Fintype.card V`. -/
theorem dist_lt_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u v
  rw [← hlen]
  have hnodup := hp.support_nodup
  have hcard : p.support.length ≤ Fintype.card V := hnodup.length_le_card
  rw [Walk.length_support] at hcard
  omega

/-- On a finite connected graph with `n` vertices, `G.diam < n`. -/
theorem diam_lt_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.diam < Fintype.card V := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
  rw [← huv]
  exact dist_lt_card hG u v

/-- On a finite connected graph, `graphRadius G < Fintype.card V`. -/
theorem graphRadius_lt_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    graphRadius G < Fintype.card V :=
  lt_of_le_of_lt (graphRadius_le_diam hG) (diam_lt_card hG)

/-- There exists a center vertex `c` with `graphEccent G c = graphRadius G`. -/
theorem exists_center_graphEccent_eq_radius [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ c : V, graphEccent G c = graphRadius G := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc⟩ := SimpleGraph.exists_eccent_eq_radius (G := G)
  refine ⟨c, ?_⟩
  have h1 : (graphEccent G c : ℕ∞) = (graphRadius G : ℕ∞) := by
    rw [coe_graphEccent hG c, coe_graphRadius hG, hc]
  exact Nat.cast_injective h1

/-- Any single broadcast of power `p` with `1 ≤ p ≤ G.diam` covering all of `V` is a
path-efficient dominating broadcast (its domination graph is the 1-vertex path `pathGraph 1`). -/
theorem isPathEfficientBroadcast_singleBroadcast [DecidableEq V] {G : SimpleGraph V}
    {c : V} {p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ G.diam) (hcov : ∀ x : V, x ∈ closedBall G c p) :
    IsPathEfficientBroadcast G (singleBroadcast c p) := by
  have hdom : IsDominatingBroadcast G (singleBroadcast c p) := by
    refine ⟨fun v => ?_, fun x => ⟨c, ?_, ?_⟩⟩
    · by_cases hv : v = c
      · simp [singleBroadcast, hv, hpd]
      · simp [singleBroadcast, hv]
    · simp [singleBroadcast]; omega
    · simpa [singleBroadcast] using hcov x
  have heff : IsEfficientBroadcast G (singleBroadcast c p) := by
    refine ⟨hdom, fun u v hu hv huv => ?_⟩
    have huc : u = c := by
      by_contra h
      simp [singleBroadcast, h] at hu
    have hvc : v = c := by
      by_contra h
      simp [singleBroadcast, h] at hv
    exact absurd (huc.trans hvc.symm) huv
  refine ⟨heff, 1, le_rfl, ⟨?_⟩⟩
  refine
    { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ => ⟨c, by simp [singleBroadcast]; omega⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        by_contra hne
        have hvc : v ≠ c := fun h => hne h.symm
        simp [singleBroadcast, hvc] at hv
      right_inv := fun i => Fin.ext (by omega)
      map_rel_iff' := fun {a b} => by
        have hab : a = b := by
          apply Subtype.ext
          have ha : a.1 = c := by
            by_contra h
            have := a.2
            simp [singleBroadcast, h] at this
          have hb : b.1 = c := by
            by_contra h
            have := b.2
            simp [singleBroadcast, h] at this
          exact ha.trans hb.symm
        subst hab
        simp }

/-- On a connected graph with at least two vertices, a radial broadcast at a center `c` is a
path-efficient dominating broadcast of cost `graphRadius G`. -/
theorem exists_radial_pathEfficientBroadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ f : V → ℕ, IsPathEfficientBroadcast G f ∧ broadcastCost f = graphRadius G := by
  classical
  obtain ⟨c, hc⟩ := exists_center_graphEccent_eq_radius hG
  refine ⟨singleBroadcast c (graphRadius G), ?_, broadcastCost_singleBroadcast c _⟩
  refine isPathEfficientBroadcast_singleBroadcast (one_le_graphRadius hG) (graphRadius_le_diam hG)
    (fun x => ?_)
  rw [mem_closedBall_iff_dist hG, ← hc]
  exact dist_le_graphEccent hG c x

private lemma not_natCard_le_one [Finite V] [Nontrivial V] : ¬ Nat.card V ≤ 1 := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have := Fintype.one_lt_card (α := V)
  omega

/-- On a connected graph with at least two vertices, `γ_b(G) ≤ γ_path(G)`. -/
theorem broadcastDominationNumber_le_path [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    broadcastDominationNumber G ≤ pathBroadcastDominationNumber G := by
  have hcard : ¬ Nat.card V ≤ 1 := not_natCard_le_one
  simp only [broadcastDominationNumber, pathBroadcastDominationNumber, hcard, ↓reduceIte]
  obtain ⟨f, hf, _⟩ := exists_radial_pathEfficientBroadcast hG
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨broadcastCost f, f, hf, rfl⟩ ?_
  rintro c ⟨g, hg, rfl⟩
  exact ⟨g, hg.isEfficient.isDominating, rfl⟩

/-- Every dominating broadcast on a graph with at least two vertices has cost at least `γ_b(G)`. -/
theorem broadcastDominationNumber_le_cost [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsDominatingBroadcast G f) :
    broadcastDominationNumber G ≤ broadcastCost f := by
  have hcard : ¬ Nat.card V ≤ 1 := not_natCard_le_one
  simp only [broadcastDominationNumber, hcard, ↓reduceIte]
  exact Nat.sInf_le ⟨f, hf, rfl⟩

/-- Every path-efficient dominating broadcast on a graph with at least two vertices has cost at
least `γ_path(G)`. -/
theorem pathBroadcastDominationNumber_le_cost [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsPathEfficientBroadcast G f) :
    pathBroadcastDominationNumber G ≤ broadcastCost f := by
  have hcard : ¬ Nat.card V ≤ 1 := not_natCard_le_one
  simp only [pathBroadcastDominationNumber, hcard, ↓reduceIte]
  exact Nat.sInf_le ⟨f, hf, rfl⟩

/-- On a connected graph with at least two vertices, `γ_path(G) ≤ rad(G)`. -/
theorem pathBroadcastDominationNumber_le_radius [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    pathBroadcastDominationNumber G ≤ graphRadius G := by
  obtain ⟨f, hf, hcost⟩ := exists_radial_pathEfficientBroadcast hG
  exact hcost ▸ pathBroadcastDominationNumber_le_cost hf

/-- On a connected graph with at least two vertices, `γ_b(G) ≤ rad(G)`. -/
theorem broadcastDominationNumber_le_radius [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    broadcastDominationNumber G ≤ graphRadius G :=
  (broadcastDominationNumber_le_path hG).trans (pathBroadcastDominationNumber_le_radius hG)

/-- Every connected graph with at least two vertices has an optimal dominating broadcast. -/
theorem exists_optimalBroadcast [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ f : V → ℕ, IsOptimalBroadcast G f := by
  have hcard : ¬ Nat.card V ≤ 1 := not_natCard_le_one
  obtain ⟨f₀, hf₀, _⟩ := exists_radial_pathEfficientBroadcast hG
  have hne : {c : ℕ | ∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = c}.Nonempty :=
    ⟨broadcastCost f₀, f₀, hf₀.isEfficient.isDominating, rfl⟩
  obtain ⟨f, hf, hcost⟩ := Nat.sInf_mem hne
  refine ⟨f, hf, ?_⟩
  simpa [broadcastDominationNumber, hcard] using hcost

/-- Every connected graph with at least two vertices has an optimal path-efficient broadcast. -/
theorem exists_optimalPathBroadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ f : V → ℕ, IsOptimalPathBroadcast G f := by
  have hcard : ¬ Nat.card V ≤ 1 := not_natCard_le_one
  obtain ⟨f₀, hf₀, _⟩ := exists_radial_pathEfficientBroadcast hG
  have hne : {c : ℕ | ∃ f : V → ℕ, IsPathEfficientBroadcast G f ∧ broadcastCost f = c}.Nonempty :=
    ⟨broadcastCost f₀, f₀, hf₀, rfl⟩
  obtain ⟨f, hf, hcost⟩ := Nat.sInf_mem hne
  refine ⟨f, hf, ?_⟩
  simpa [pathBroadcastDominationNumber, hcard] using hcost

/-- Every vertex power of an optimal broadcast is at most `rad(G)`. -/
theorem le_graphRadius_of_isOptimalBroadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsOptimalBroadcast G f) (v : V) :
    f v ≤ graphRadius G := by
  calc
    f v ≤ broadcastCost f := apply_le_broadcastCost f v
    _ = broadcastDominationNumber G := hf.cost_eq
    _ ≤ graphRadius G := broadcastDominationNumber_le_radius hG

/-- Every vertex power of an optimal path broadcast is at most `rad(G)`. -/
theorem le_graphRadius_of_isOptimalPathBroadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsOptimalPathBroadcast G f) (v : V) :
    f v ≤ graphRadius G := by
  calc
    f v ≤ broadcastCost f := apply_le_broadcastCost f v
    _ = pathBroadcastDominationNumber G := hf.cost_eq
    _ ≤ graphRadius G := pathBroadcastDominationNumber_le_radius hG

end BroadcastDefs

end Papers.arxiv_2605_20526

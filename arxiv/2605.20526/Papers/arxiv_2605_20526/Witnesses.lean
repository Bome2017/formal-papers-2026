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

public import Papers.arxiv_2605_20526.WordRAM.GeneralAlgo
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Concrete non-degenerate witnesses on `P_6`

Provides unconditional, intended-domain non-vacuity witnesses for all core structures and main
theorems of `arXiv:2605.20526` on the six-vertex path graph `P_6 = SimpleGraph.pathGraph 6`
(`rad(P_6) = 3`, `γ_b(P_6) = γ_path(P_6) = 2 < 3`):

* `pathGraph6_connected`, `pathGraph6_dist`, `pathGraph6_graphRadius`, `pathGraph6_diam`:
  exact metric invariants of `P_6`.
* `pathGraph6Broadcast`, `pathGraph6_isOptimalPathBroadcast`, `pathGraph6_isOptimalBroadcast`,
  `pathGraph6_broadcastDominationNumber`, `pathGraph6_pathBroadcastDominationNumber`:
  strictly non-radial two-ball optimal broadcast (`f(1) = f(4) = 1`, cost `2 < rad(P_6) = 3`).
* `pathGraph6State1`, `pathGraph6State2`, `pathGraph6_stateDigraph_adj`,
  `pathGraph6_isSourceToSinkPath`: concrete oriented states, directed arc in `D(P_6)`, and
  minimum-weight source-to-sink path.
* `pathGraph6_wordRAM_witness`: concrete joint instantiation of both main Word-RAM theorems
  (`exists_fastPathBroadcast_program` and `exists_fastOptimalBroadcast_program`) on `P_6` at word
  width `w = 16`, confirming exact halt output `2`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.WordRAM

section Path6Witness

/-- The six-vertex path graph `P_6` (`0 - 1 - 2 - 3 - 4 - 5`). -/
abbrev pathGraph6 : SimpleGraph (Fin 6) := SimpleGraph.pathGraph 6

/-- Connectivity of `SimpleGraph.pathGraph n` for `1 ≤ n`. -/
private theorem pathGraph_connected (n : ℕ) (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).Connected := by
  have hreach0 : ∀ (k : ℕ) (hk : k < n),
      (SimpleGraph.pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k' ih =>
      intro hk
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨k', by omega⟩ ⟨k' + 1, hk⟩ := by
        rw [SimpleGraph.pathGraph_adj]; left; rfl
      exact (ih (by omega)).trans hadj.reachable
  exact
    { preconnected := fun u v => (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)
      nonempty := ⟨⟨0, by omega⟩⟩ }

/-- `P_6` is connected. -/
theorem pathGraph6_connected : pathGraph6.Connected :=
  pathGraph_connected 6 (by omega)

/-- Upper bound `dist i j ≤ |i - j|` on `pathGraph 6`. -/
private theorem pathGraph6_dist_le (i j : Fin 6) :
    pathGraph6.dist i j ≤ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have hwalk : ∀ (a b : Fin 6), a.1 ≤ b.1 → pathGraph6.dist a b ≤ b.1 - a.1 := by
    intro a b hab
    have hrec : ∀ d (a : Fin 6) (h : a.1 + d < 6),
        pathGraph6.dist a ⟨a.1 + d, h⟩ ≤ d := by
      intro d; induction d with
      | zero => intro a _; simp
      | succ d' ih =>
        intro a h
        have hadj : pathGraph6.Adj ⟨a.1 + d', by omega⟩ ⟨a.1 + d' + 1, h⟩ := by
          rw [SimpleGraph.pathGraph_adj]; left; rfl
        calc pathGraph6.dist a ⟨a.1 + (d' + 1), h⟩
            ≤ pathGraph6.dist a ⟨a.1 + d', by omega⟩ +
                pathGraph6.dist ⟨a.1 + d', by omega⟩ ⟨a.1 + (d' + 1), h⟩ :=
              pathGraph6_connected.dist_triangle
          _ ≤ d' + 1 := by
              have h1 := ih a (by omega)
              have h2 : pathGraph6.dist ⟨a.1 + d', by omega⟩ ⟨a.1 + (d' + 1), h⟩ = 1 :=
                dist_eq_one_iff_adj.mpr (by simpa [Nat.add_assoc] using hadj)
              omega
    have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin 6) = b := Fin.ext (by dsimp only; omega)
    simpa [heq] using hrec (b.1 - a.1) a (by omega)
  by_cases h : i.1 ≤ j.1
  · have h1 := hwalk i j h
    have h2 : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 := by omega
    omega
  · have h1 := hwalk j i (by omega)
    rw [SimpleGraph.dist_comm] at h1
    have h2 : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
    omega

/-- Lower bound `|i - j| ≤ w.length` for every walk `w` on `P_6`. -/
private theorem pathGraph6_natAbs_le_walk_length {i j : Fin 6} (w : pathGraph6.Walk i j) :
    Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj tail ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

/-- Exact distance on `P_6`: `dist i j = |i - j|`. -/
theorem pathGraph6_dist (i j : Fin 6) :
    pathGraph6.dist i j = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  refine le_antisymm (pathGraph6_dist_le i j) ?_
  obtain ⟨w, hw⟩ := pathGraph6_connected.exists_walk_length_eq_dist i j
  rw [← hw]
  exact pathGraph6_natAbs_le_walk_length w

/-- Exact eccentricity on `P_6`: `ecc(v) = max v (5 - v)`. -/
theorem pathGraph6_eccent (v : Fin 6) : graphEccent pathGraph6 v = max v.1 (5 - v.1) := by
  refine le_antisymm ?_ ?_
  · have h1 : (graphEccent pathGraph6 v : ℕ∞) ≤ (max v.1 (5 - v.1) : ℕ∞) := by
      rw [coe_graphEccent pathGraph6_connected v, SimpleGraph.eccent]
      refine iSup_le fun u => ?_
      rw [← (pathGraph6_connected v u).coe_dist_eq_edist, pathGraph6_dist]
      refine Nat.cast_le.mpr ?_
      simp only [Nat.max_def]; split_ifs <;> omega
    exact Nat.cast_le.mp h1
  · have h0 : v.1 ≤ graphEccent pathGraph6 v := by
      have h := dist_le_graphEccent pathGraph6_connected v ⟨0, by decide⟩
      rw [pathGraph6_dist] at h
      dsimp only at h; omega
    have h5 : 5 - v.1 ≤ graphEccent pathGraph6 v := by
      have h := dist_le_graphEccent pathGraph6_connected v ⟨5, by decide⟩
      rw [pathGraph6_dist] at h
      dsimp only at h; omega
    omega

/-- `rad(P_6) = 3`. -/
theorem pathGraph6_graphRadius : graphRadius pathGraph6 = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := graphRadius_le_graphEccent pathGraph6_connected ⟨2, by decide⟩
    rw [pathGraph6_eccent] at hle
    simp only [Nat.max_def] at hle; split_ifs at hle <;> omega
  · obtain ⟨c, hc⟩ := exists_center_graphEccent_eq_radius pathGraph6_connected
    rw [← hc, pathGraph6_eccent]
    simp only [Nat.max_def]; split_ifs <;> omega

/-- `diam(P_6) = 5`. -/
theorem pathGraph6_diam : pathGraph6.diam = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := pathGraph6)
    rw [← huv, pathGraph6_dist]; omega
  · have h05 := SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp pathGraph6_connected)
      (u := (⟨0, by decide⟩ : Fin 6)) (v := ⟨5, by decide⟩)
    rw [pathGraph6_dist] at h05
    dsimp only at h05; omega

/-- Non-radial two-ball optimal broadcast on `P_6`: `f(1) = 1`, `f(4) = 1`, `0` elsewhere. -/
def pathGraph6Broadcast : Fin 6 → ℕ :=
  fun v => if v.1 = 1 ∨ v.1 = 4 then 1 else 0

/-- `cost(pathGraph6Broadcast) = 2`. -/
theorem broadcastCost_pathGraph6Broadcast : broadcastCost pathGraph6Broadcast = 2 := by
  rw [broadcastCost_eq_sum]
  decide

/-- `pathGraph6Broadcast` is a path-efficient dominating broadcast of `P_6`. -/
theorem pathGraph6_isPathEfficientBroadcast :
    IsPathEfficientBroadcast pathGraph6 pathGraph6Broadcast := by
  have hdom : IsDominatingBroadcast pathGraph6 pathGraph6Broadcast := by
    refine ⟨fun v => ?_, fun x => ?_⟩
    · rw [pathGraph6_diam]; dsimp only [pathGraph6Broadcast]; split_ifs <;> omega
    · by_cases hx : x.1 ≤ 2
      · refine ⟨⟨1, by decide⟩, by decide, ?_⟩
        rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
        dsimp only [pathGraph6Broadcast]; simp only [true_or, ↓reduceIte]; omega
      · refine ⟨⟨4, by decide⟩, by decide, ?_⟩
        rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
        dsimp only [pathGraph6Broadcast]; simp only [or_true, ↓reduceIte]; omega
  have heff : IsEfficientBroadcast pathGraph6 pathGraph6Broadcast := by
    refine ⟨hdom, fun u v hu hv huv => ?_⟩
    rw [Set.disjoint_left]
    intro z hzu hzv
    rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist] at hzu hzv
    dsimp only [pathGraph6Broadcast] at hu hv hzu hzv
    split_ifs at hu <;> split_ifs at hv <;> simp_all; omega
  refine ⟨heff, isPathGraph_iff.mpr ⟨2, by omega, ⟨?_⟩⟩⟩
  refine
    { toFun := fun u => if u.1.1 = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      invFun := fun i =>
        if i.1 = 0 then ⟨⟨1, by decide⟩, by decide⟩ else ⟨⟨4, by decide⟩, by decide⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext; apply Fin.ext
        dsimp only [pathGraph6Broadcast] at hu ⊢
        split_ifs at hu ⊢ <;> simp_all
      right_inv := fun i => by
        apply Fin.ext; fin_cases i <;> decide
      map_rel_iff' := fun {a b} => by
        have ha : a.1.1 = 1 ∨ a.1.1 = 4 := by
          have := a.2; dsimp only [pathGraph6Broadcast] at this; split_ifs at this <;> omega
        have hb : b.1.1 = 1 ∨ b.1.1 = 4 := by
          have := b.2; dsimp only [pathGraph6Broadcast] at this; split_ifs at this <;> omega
        rw [SimpleGraph.pathGraph_adj, dominationGraph_adj_iff]
        constructor
        · intro hadj
          rcases ha with ha1 | ha4 <;> rcases hb with hb1 | hb4
          · simp [ha1, hb1] at hadj
          · refine ⟨fun h => by have := congrArg (fun z => z.1.1) h; omega,
              ⟨2, by decide⟩, ?_, ⟨3, by decide⟩, ?_,
              by rw [SimpleGraph.pathGraph_adj]; left; rfl⟩
            · rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
              dsimp only [pathGraph6Broadcast]; simp [ha1]
            · rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
              dsimp only [pathGraph6Broadcast]; simp [hb4]
          · refine ⟨fun h => by have := congrArg (fun z => z.1.1) h; omega,
              ⟨3, by decide⟩, ?_, ⟨2, by decide⟩, ?_,
              by rw [SimpleGraph.pathGraph_adj]; right; rfl⟩
            · rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
              dsimp only [pathGraph6Broadcast]; simp [ha4]
            · rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
              dsimp only [pathGraph6Broadcast]; simp [hb1]
          · simp [ha4, hb4] at hadj
        · rintro ⟨hne, _, _, _, _, _⟩
          have hnev : a.1.1 ≠ b.1.1 := fun h => hne (Subtype.ext (Fin.ext h))
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2] at hnev ⊢ }

/-- Lower bound: every dominating broadcast of `P_6` has cost at least `2`. -/
private theorem two_le_broadcastCost_of_pathGraph6 {f : Fin 6 → ℕ}
    (hf : IsDominatingBroadcast pathGraph6 f) : 2 ≤ broadcastCost f := by
  by_contra hlt
  have hle1 : broadcastCost f ≤ 1 := by omega
  obtain ⟨a, ha_pos, ha0⟩ := hf.dominates ⟨0, by decide⟩
  obtain ⟨b, hb_pos, hb5⟩ := hf.dominates ⟨5, by decide⟩
  have hfa_le : f a ≤ 1 := (apply_le_broadcastCost f a).trans hle1
  have hfb_le : f b ≤ 1 := (apply_le_broadcastCost f b).trans hle1
  have hab : a = b := by
    by_contra hne
    rw [broadcastCost_eq_sum] at hle1
    have h2 : f a + f b ≤ ∑ v : Fin 6, f v := by
      have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := f) hsub
      rwa [Finset.sum_pair hne] at this
    omega
  subst hab
  rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist] at ha0 hb5
  dsimp only at ha0 hb5
  omega

/-- `γ_b(P_6) = 2`. -/
theorem pathGraph6_broadcastDominationNumber : broadcastDominationNumber pathGraph6 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (broadcastDominationNumber_le_cost
      pathGraph6_isPathEfficientBroadcast.isEfficient.isDominating).trans
      broadcastCost_pathGraph6Broadcast.le
  · obtain ⟨f, hf⟩ := exists_optimalBroadcast pathGraph6_connected
    rw [← hf.cost_eq]
    exact two_le_broadcastCost_of_pathGraph6 hf.isDominating

/-- `γ_path(P_6) = 2` (strictly below `rad(P_6) = 3`). -/
theorem pathGraph6_pathBroadcastDominationNumber :
    pathBroadcastDominationNumber pathGraph6 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (pathBroadcastDominationNumber_le_cost pathGraph6_isPathEfficientBroadcast).trans
      broadcastCost_pathGraph6Broadcast.le
  · rw [← pathGraph6_broadcastDominationNumber]
    exact broadcastDominationNumber_le_path pathGraph6_connected

/-- `pathGraph6Broadcast` is optimal for both `γ_b(P_6)` and `γ_path(P_6)`. -/
theorem pathGraph6_isOptimalBroadcast : IsOptimalBroadcast pathGraph6 pathGraph6Broadcast :=
  ⟨pathGraph6_isPathEfficientBroadcast.isEfficient.isDominating,
   broadcastCost_pathGraph6Broadcast.trans pathGraph6_broadcastDominationNumber.symm⟩

theorem pathGraph6_isOptimalPathBroadcast :
    IsOptimalPathBroadcast pathGraph6 pathGraph6Broadcast :=
  ⟨pathGraph6_isPathEfficientBroadcast,
   broadcastCost_pathGraph6Broadcast.trans pathGraph6_pathBroadcastDominationNumber.symm⟩

/-- Concrete source oriented state `σ₁ = ((1, 1), ∅, {3, 4, 5})` on `P_6`. -/
noncomputable def pathGraph6State1 : OrientedState pathGraph6 where
  center := ⟨1, by decide⟩
  radius := 1
  leftSide := ∅
  rightSide := {v : Fin 6 | 3 ≤ v.1}
  radius_pos := le_rfl
  radius_le_graphRadius := by rw [pathGraph6_graphRadius]; omega
  disjoint_left_ball := Set.disjoint_left.mpr fun _ h => h.elim
  disjoint_right_ball := Set.disjoint_left.mpr fun v hv hball => by
    rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist] at hball
    dsimp only at hball
    change 3 ≤ v.1 at hv; omega
  disjoint_left_right := Set.disjoint_left.mpr fun _ h => h.elim
  union_eq_compl := by
    ext v
    simp only [Set.empty_union, Set.mem_compl_iff, mem_closedBall_iff_dist pathGraph6_connected,
      pathGraph6_dist, Set.mem_ofPred_eq]
    omega
  connected_left := fun ⟨_, h⟩ => h.elim
  connected_right := fun _ =>
    { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
        let p3 : {v : Fin 6 | 3 ≤ v.1} := ⟨⟨3, by decide⟩, by change 3 ≤ 3; omega⟩
        let p4 : {v : Fin 6 | 3 ≤ v.1} := ⟨⟨4, by decide⟩, by change 3 ≤ 4; omega⟩
        let p5 : {v : Fin 6 | 3 ≤ v.1} := ⟨⟨5, by decide⟩, by change 3 ≤ 5; omega⟩
        have h34 : (pathGraph6.induce {v : Fin 6 | 3 ≤ v.1}).Adj p3 p4 := by
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]; left; rfl
        have h45 : (pathGraph6.induce {v : Fin 6 | 3 ≤ v.1}).Adj p4 p5 := by
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]; left; rfl
        have hr : ∀ z : {v : Fin 6 | 3 ≤ v.1},
            (pathGraph6.induce {v : Fin 6 | 3 ≤ v.1}).Reachable p3 z := by
          rintro ⟨z, hz⟩; change 3 ≤ z.1 at hz
          fin_cases z
          · dsimp only at hz; omega
          · dsimp only at hz; omega
          · dsimp only at hz; omega
          · exact Reachable.rfl
          · exact h34.reachable
          · exact h34.reachable.trans h45.reachable
        exact (hr ⟨u, hu⟩).symm.trans (hr ⟨v, hv⟩)
      nonempty := ⟨⟨⟨3, by decide⟩, by change 3 ≤ 3; omega⟩⟩ }
  no_adj_left_right := fun _ hx => hx.elim

/-- Concrete sink oriented state `σ₂ = ((4, 1), {0, 1, 2}, ∅)` on `P_6`. -/
noncomputable def pathGraph6State2 : OrientedState pathGraph6 where
  center := ⟨4, by decide⟩
  radius := 1
  leftSide := {v : Fin 6 | v.1 ≤ 2}
  rightSide := ∅
  radius_pos := le_rfl
  radius_le_graphRadius := by rw [pathGraph6_graphRadius]; omega
  disjoint_left_ball := Set.disjoint_left.mpr fun v hv hball => by
    rw [mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist] at hball
    dsimp only at hball
    change v.1 ≤ 2 at hv; omega
  disjoint_right_ball := Set.disjoint_left.mpr fun _ h => h.elim
  disjoint_left_right := Set.disjoint_right.mpr fun _ h => h.elim
  union_eq_compl := by
    ext v
    simp only [Set.union_empty, Set.mem_compl_iff, mem_closedBall_iff_dist pathGraph6_connected,
      pathGraph6_dist, Set.mem_ofPred_eq]
    omega
  connected_left := fun _ =>
    { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
        let p0 : {v : Fin 6 | v.1 ≤ 2} := ⟨⟨0, by decide⟩, by change 0 ≤ 2; omega⟩
        let p1 : {v : Fin 6 | v.1 ≤ 2} := ⟨⟨1, by decide⟩, by change 1 ≤ 2; omega⟩
        let p2 : {v : Fin 6 | v.1 ≤ 2} := ⟨⟨2, by decide⟩, by change 2 ≤ 2; omega⟩
        have h01 : (pathGraph6.induce {v : Fin 6 | v.1 ≤ 2}).Adj p0 p1 := by
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]; left; rfl
        have h12 : (pathGraph6.induce {v : Fin 6 | v.1 ≤ 2}).Adj p1 p2 := by
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]; left; rfl
        have hr : ∀ z : {v : Fin 6 | v.1 ≤ 2},
            (pathGraph6.induce {v : Fin 6 | v.1 ≤ 2}).Reachable p0 z := by
          rintro ⟨z, hz⟩; change z.1 ≤ 2 at hz
          fin_cases z
          · exact Reachable.rfl
          · exact h01.reachable
          · exact h01.reachable.trans h12.reachable
          · dsimp only at hz; omega
          · dsimp only at hz; omega
          · dsimp only at hz; omega
        exact (hr ⟨u, hu⟩).symm.trans (hr ⟨v, hv⟩)
      nonempty := ⟨⟨⟨0, by decide⟩, by change 0 ≤ 2; omega⟩⟩ }
  connected_right := fun ⟨_, h⟩ => h.elim
  no_adj_left_right := fun _ _ _ hy => hy.elim

/-- Concrete directed arc `σ₁ → σ₂` in `stateDigraph P_6` forming a weight-`2` source-to-sink
path. -/
theorem pathGraph6_stateDigraph_adj :
    (stateDigraph pathGraph6).Adj pathGraph6State1 pathGraph6State2 := by
  rw [stateDigraph_adj_iff]
  refine ⟨⟨⟨⟨3, by decide⟩, by change 3 ≤ 3; omega⟩, ⟨⟨0, by decide⟩, by change 0 ≤ 2; omega⟩⟩, ?_,
    ⟨by change 3 ≤ 4; omega, by change 1 ≤ 2; omega⟩, ?_, ?_⟩
  · change pathGraph6.dist ⟨1, by decide⟩ ⟨4, by decide⟩ = 1 + 1 + 1
    rw [pathGraph6_dist]; decide
  · intro z hz
    rw [OrientedState.mem_rightFrontier_iff, mem_openNeighborhood_iff] at hz
    obtain ⟨⟨_, y, hy, hzy⟩, hzr⟩ := hz
    rw [OrientedState.mem_ball_iff, mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
    rw [OrientedState.mem_ball_iff, mem_closedBall_iff_dist pathGraph6_connected,
      pathGraph6_dist] at hy
    rw [SimpleGraph.pathGraph_adj] at hzy
    change 3 ≤ z.1 at hzr
    change Int.natAbs ((1 : ℤ) - (y.1 : ℤ)) ≤ 1 at hy
    change Int.natAbs ((4 : ℤ) - (z.1 : ℤ)) ≤ 1
    omega
  · intro z hz
    rw [OrientedState.mem_leftFrontier_iff, mem_openNeighborhood_iff] at hz
    obtain ⟨⟨_, y, hy, hzy⟩, hzl⟩ := hz
    rw [OrientedState.mem_ball_iff, mem_closedBall_iff_dist pathGraph6_connected, pathGraph6_dist]
    rw [OrientedState.mem_ball_iff, mem_closedBall_iff_dist pathGraph6_connected,
      pathGraph6_dist] at hy
    rw [SimpleGraph.pathGraph_adj] at hzy
    change z.1 ≤ 2 at hzl
    change Int.natAbs ((4 : ℤ) - (y.1 : ℤ)) ≤ 1 at hy
    change Int.natAbs ((1 : ℤ) - (z.1 : ℤ)) ≤ 1
    omega

/-- `[σ₁, σ₂]` is a source-to-sink path of weight `2` in `D(P_6)`. -/
theorem pathGraph6_isSourceToSinkPath :
    IsSourceToSinkPath pathGraph6 [pathGraph6State1, pathGraph6State2] ∧
      statePathWeight [pathGraph6State1, pathGraph6State2] = 2 := by
  refine ⟨⟨by simp, List.isChain_cons_cons.mpr ⟨pathGraph6_stateDigraph_adj,
    List.isChain_singleton _⟩, (OrientedState.isSource_iff _).mpr rfl,
    (OrientedState.isSink_iff _).mpr rfl⟩, ?_⟩
  change statePathWeight ([pathGraph6State1] ++ [pathGraph6State2]) = 2
  rw [statePathWeight_append, statePathWeight_singleton, statePathWeight_singleton]
  rfl

/-- Concrete witness for `IsCycleGraph` on `cycleGraph 3`. -/
theorem cycleGraph3_isCycleGraph : IsCycleGraph (SimpleGraph.cycleGraph 3) :=
  isCycleGraph_iff.mpr ⟨3, le_rfl, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Concrete joint instantiation of BOTH main Word-RAM theorems
(`exists_fastPathBroadcast_program` and `exists_fastOptimalBroadcast_program`) on `P_6` at
word width `w = 16`, confirming exact output `2` and optimal broadcasts in memory. -/
theorem pathGraph6_wordRAM_witness :
    (∃ (r C_time C_space pc : ℕ) (code : Code .standard r) (prog : Program .standard r)
        (frontier out : Fin r) (y : Data r) (steps : ℕ),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecBounded 16 (y.regs frontier) code (Data.init (encodeGraph pathGraph6)) y steps ∧
      Runs 16 prog (State.init (encodeGraph pathGraph6)) ⟨pc, y⟩ steps ∧
      step 16 prog ⟨pc, y⟩ = .halt 2 ∧
      y.regs out = 2 ∧
      y.regs frontier ≤ C_space * 7 ^ 3 ∧
      steps + 1 ≤ C_time * 7 ^ 3 ∧
      IsOptimalPathBroadcast pathGraph6 (fun v : Fin 6 => y.mem (pathOutAddr 6 v.1))) ∧
    (∃ (r C_time C_space pc : ℕ) (code : Code .standard r) (prog : Program .standard r)
        (frontier out : Fin r) (y : Data r) (steps : ℕ),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecBounded 16 (y.regs frontier) code (Data.init (encodeGraph pathGraph6)) y steps ∧
      Runs 16 prog (State.init (encodeGraph pathGraph6)) ⟨pc, y⟩ steps ∧
      step 16 prog ⟨pc, y⟩ = .halt 2 ∧
      y.regs out = 2 ∧
      y.regs frontier ≤ C_space * 7 ^ 3 ∧
      steps + 1 ≤ C_time * 7 ^ 5 ∧
      IsOptimalBroadcast pathGraph6 (fun v : Fin 6 => y.mem (generalOutAddr 6 v.1))) := by
  constructor
  · obtain ⟨r, Ct, Cs, pc, code, prog, fr, out, hnw, hrf, hrun⟩ := exists_fastPathBroadcast_program
    have hfit : Fits 16 (pathWorkspace 6 + 16) := by decide
    obtain ⟨y, steps, res, heb, hr, hhalt, hout, _, hsp, htm, _, h2⟩ :=
      hrun 6 16 pathGraph6 (by omega) pathGraph6_connected hfit
    obtain ⟨hres, hopt⟩ := h2 (by omega)
    rw [pathGraph6_pathBroadcastDominationNumber] at hres
    subst hres
    exact ⟨r, Ct, Cs, pc, code, prog, fr, out, y, steps, hnw, hrf, heb, hr, hhalt, hout, hsp, htm,
      hopt⟩
  · obtain ⟨r, Ct, Cs, pc, code, prog, fr, out, hnw, hrf, hrun⟩ :=
      exists_fastOptimalBroadcast_program
    have hfit : Fits 16 (generalWorkspace 6 + 16) := by decide
    obtain ⟨y, steps, res, heb, hr, hhalt, hout, _, hsp, htm, _, h2⟩ :=
      hrun 6 16 pathGraph6 (by omega) pathGraph6_connected hfit
    obtain ⟨hres, hopt⟩ := h2 (by omega)
    rw [pathGraph6_broadcastDominationNumber] at hres
    subst hres
    exact ⟨r, Ct, Cs, pc, code, prog, fr, out, y, steps, hnw, hrf, heb, hr, hhalt, hout, hsp, htm,
      hopt⟩

end Path6Witness

end Papers.arxiv_2605_20526

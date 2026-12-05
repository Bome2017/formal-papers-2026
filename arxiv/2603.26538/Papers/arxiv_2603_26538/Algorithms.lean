module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2603_26538.Syncpoints
public import Papers.arxiv_2603_26538.VertexPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Cluster Finding Algorithms (Algorithms 2–4) and Theorem 1 (`thm:complexity`)

This module formalizes Section 4 (`sec:clustfind`, Algorithms 2–4 `alg:findallminclust`,
`alg:clustercheck`, `alg:closedcheck`, and Theorem 1 `thm:complexity`, `main.tex:398-718`) of
Ulrich Vogl and Markus Siegle, *Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`).

All algorithms are implemented in `Cslib.Algorithms.Lean.TimeM ℕ`, charging explicit elementary
operations matching the proof of Theorem 1:
* Precomputation (`precomputeReachTimed`): `O(n²)` under the paper's topological-sweep
  set-operation model (`main.tex:672-680`).
* `ClosedCheck` (`closedCheckTimed`, Algorithm 4): `O(n²)` elementary vertex-membership ops
  (`main.tex:500-521, 703-706`).
* `ClusterCheck` (`clusterCheckTimed`, Algorithm 3): `O(k · n²)` elementary ops across at most
  `2k` forward-backward reachability steps and `k` calls to `ClosedCheck`
  (`main.tex:459-498, 692-707`).
* `FindAllMinClusters` (`findAllMinClustersTimed`, Algorithm 2): calls Algorithm 5
  (`computeAllVertexPathsTimed`) on `G^M`, processes relevant MSP-paths in order of increasing
  length with amortized superpath deletion (`≤ 2^N` total deletions), yielding overall runtime
  `O(k · n² · 2^N)` (`main.tex:417-446, 655-718`).

## Main results

* `Papers.arxiv_2603_26538.StDAG.closedCheckTimed_sound` and `closedCheckTimed_complete`:
  soundness and completeness of Algorithm 4 (`ClosedCheck`), plus `closedCheckTimed_time_le`.
* `Papers.arxiv_2603_26538.StDAG.clusterCheckTimed_sound` and `clusterCheckTimed_time_le`:
  soundness and `O(k · n²)` time bound of Algorithm 3 (`ClusterCheck`).
* `Papers.arxiv_2603_26538.StDAG.findAllMinClustersTimed_sound`: every subgraph emitted by
  Algorithm 2 (`FindAllMinClusters`) is a cluster of `G`.
* `Papers.arxiv_2603_26538.StDAG.theorem_complexity` and `theorem_complexity_bigO`:
  Theorem 1 (`thm:complexity`, `main.tex:655-665`), proving the `O(k · n² · 2^N)` runtime
  bound for every nontrivial non-redundant st-DAG.
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean

namespace StDAG

variable {V : Type*} [Fintype V]

/-! ### Forward and backward reachability sets (`FwReach`, `BwReach`) -/

/-- Forward reachability set `FwReach(u)` of a single vertex `u`. -/
noncomputable def fwReach (G : StDAG V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ G.Reaches u v)

/-- Membership in `fwReach`. -/
@[simp]
theorem mem_fwReach (G : StDAG V) (u v : V) : v ∈ G.fwReach u ↔ G.Reaches u v := by
  classical
  simp [fwReach]

/-- Backward reachability set `BwReach(v)` of a single vertex `v`. -/
noncomputable def bwReach (G : StDAG V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u : V ↦ G.Reaches u v)

/-- Membership in `bwReach`. -/
@[simp]
theorem mem_bwReach (G : StDAG V) (u v : V) : u ∈ G.bwReach v ↔ G.Reaches u v := by
  classical
  simp [bwReach]

/-- Forward reachability set `FwReach(S) = ⋃_{u ∈ S} FwReach(u)` of a vertex set `S`. -/
noncomputable def fwReachSet (G : StDAG V) (S : Finset V) : Finset V := by
  classical
  exact S.biUnion G.fwReach

/-- Membership in `fwReachSet`. -/
@[simp]
theorem mem_fwReachSet (G : StDAG V) (S : Finset V) (v : V) :
    v ∈ G.fwReachSet S ↔ ∃ u ∈ S, G.Reaches u v := by
  classical
  simp [fwReachSet]

/-- Backward reachability set `BwReach(S) = ⋃_{v ∈ S} BwReach(v)` of a vertex set `S`. -/
noncomputable def bwReachSet (G : StDAG V) (S : Finset V) : Finset V := by
  classical
  exact S.biUnion G.bwReach

/-- Membership in `bwReachSet`. -/
@[simp]
theorem mem_bwReachSet (G : StDAG V) (S : Finset V) (u : V) :
    u ∈ G.bwReachSet S ↔ ∃ v ∈ S, G.Reaches u v := by
  classical
  simp [bwReachSet]

/-- Precomputed reachability/neighborhood tables for `G` (`main.tex:672-679`), charged at
`n + m` for topological sort, `n²` for `Pred`/`Succ`, and `2 * (n + m)` for reverse/forward
topological sweeps of `FwReach`/`BwReach` (under the paper's `O(1)` symbolic set-union cost
model, `main.tex:675-680`). -/
noncomputable def precomputeReachTimed (G : StDAG V) : TimeM ℕ PUnit :=
  let n := Fintype.card V
  let m := G.edgeFinset.card
  TimeM.tick ((n + m) + n * n + 2 * (n + m))

/-- Precomputation cost is bounded by `7 * n²` for every st-DAG (`O(n²)`). -/
theorem precomputeReachTimed_time_le (G : StDAG V) :
    (G.precomputeReachTimed).time ≤ 7 * (Fintype.card V) ^ 2 := by
  have hm : G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
    calc G.edgeFinset.card ≤ Fintype.card (V × V) := Finset.card_le_univ _
      _ = Fintype.card V * Fintype.card V := Fintype.card_prod V V
      _ = (Fintype.card V) ^ 2 := (sq _).symm
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 G.nonempty_verts
  have hn_sq : Fintype.card V ≤ (Fintype.card V) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  simp only [precomputeReachTimed, TimeM.time_tick]
  have hsq : Fintype.card V * Fintype.card V = (Fintype.card V) ^ 2 := (sq _).symm
  omega

/-! ### Algorithm 4 (`ClosedCheck`, `alg:closedcheck`, `main.tex:500-521`) -/

/-- The candidate vertex set `FwReach(Xset) ∩ BwReach(Yset)` inspected by `ClosedCheck`
(line 2 of Algorithm 4). -/
noncomputable def betweenVerts (G : StDAG V) (Xset Yset : Finset V) : Finset V := by
  classical
  exact G.fwReachSet Xset ∩ G.bwReachSet Yset

/-- Membership in `betweenVerts`. -/
@[simp]
theorem mem_betweenVerts (G : StDAG V) (Xset Yset : Finset V) (v : V) :
    v ∈ G.betweenVerts Xset Yset ↔
      (∃ x ∈ Xset, G.Reaches x v) ∧ (∃ y ∈ Yset, G.Reaches v y) := by
  classical
  simp [betweenVerts]

/-- **Algorithm 4 (`ClosedCheck`, `alg:closedcheck`, `main.tex:500-521`)** in `TimeM ℕ`:
computes `VertexSet := FwReach(Xset) ∩ BwReach(Yset)` and verifies it is nonempty,
no vertex in `VertexSet \ Xset` has a predecessor outside `VertexSet`, and no vertex in
`VertexSet \ Yset` has a successor outside `VertexSet`. -/
noncomputable def closedCheckTimed (G : StDAG V) (Xset Yset : Finset V) : TimeM ℕ Bool := by
  classical
  exact
    let vertexSet := G.betweenVerts Xset Yset
    let n := Fintype.card V
    let buildOps := (Xset.card + Yset.card) * n + n
    if vertexSet = ∅ then
      ⟨false, buildOps + 1⟩
    else
      let nonEntries := vertexSet \ Xset
      let predOps := nonEntries.card + ∑ v ∈ nonEntries, (G.predSet v).card
      if ∀ v ∈ nonEntries, G.predSet v ⊆ vertexSet then
        let nonExits := vertexSet \ Yset
        let succOps := nonExits.card + ∑ v ∈ nonExits, (G.succSet v).card
        ⟨decide (∀ v ∈ nonExits, G.succSet v ⊆ vertexSet), buildOps + 1 + predOps + succOps⟩
      else
        ⟨false, buildOps + 1 + predOps⟩

/-- Exact Boolean specification of `closedCheckTimed`. -/
theorem closedCheckTimed_ret_eq_true_iff (G : StDAG V) (Xset Yset : Finset V) :
    (G.closedCheckTimed Xset Yset).ret = true ↔
      (G.betweenVerts Xset Yset).Nonempty ∧
      (∀ v ∈ G.betweenVerts Xset Yset, v ∉ Xset → G.predSet v ⊆ G.betweenVerts Xset Yset) ∧
      (∀ v ∈ G.betweenVerts Xset Yset, v ∉ Yset → G.succSet v ⊆ G.betweenVerts Xset Yset) := by
  classical
  unfold closedCheckTimed
  dsimp only
  split_ifs with hemp hE
  · simp [hemp]
  · simp only [decide_eq_true_eq, Finset.mem_sdiff, and_imp]
    have hne : (G.betweenVerts Xset Yset).Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
    constructor
    · intro hX
      exact ⟨hne, fun v hv hnx ↦ hE v (Finset.mem_sdiff.2 ⟨hv, hnx⟩), hX⟩
    · rintro ⟨_, _, hX⟩
      exact hX
  · simp only [false_iff, not_and]
    intro _ hE' _
    exact hE fun v hv ↦ hE' v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2

/-- **Runtime bound of Algorithm 4 (`ClosedCheck`, `main.tex:701-706`)**:
Every call to `closedCheckTimed` performs at most `8 * n²` elementary operations (`O(n²)`). -/
theorem closedCheckTimed_time_le (G : StDAG V) (Xset Yset : Finset V) :
    (G.closedCheckTimed Xset Yset).time ≤ 8 * (Fintype.card V) ^ 2 := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 G.nonempty_verts
  have hn_sq : Fintype.card V ≤ (Fintype.card V) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hXle : Xset.card ≤ Fintype.card V := Finset.card_le_univ Xset
  have hYle : Yset.card ≤ Fintype.card V := Finset.card_le_univ Yset
  have hbuild : (Xset.card + Yset.card) * Fintype.card V + Fintype.card V ≤
      3 * (Fintype.card V) ^ 2 := by
    have h1 : (Xset.card + Yset.card) * Fintype.card V ≤
        (Fintype.card V + Fintype.card V) * Fintype.card V :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (Fintype.card V + Fintype.card V) * Fintype.card V = 2 * (Fintype.card V) ^ 2 := by
      ring
    omega
  have hsum_pred : ∀ S : Finset V,
      S.card + ∑ v ∈ S, (G.predSet v).card ≤ 2 * (Fintype.card V) ^ 2 := by
    intro S
    have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hsum : ∑ v ∈ S, (G.predSet v).card ≤ S.card * Fintype.card V := by
      calc ∑ v ∈ S, (G.predSet v).card ≤ ∑ _v ∈ S, Fintype.card V :=
            Finset.sum_le_sum fun v _ ↦ Finset.card_le_univ _
        _ = S.card * Fintype.card V := by simp
    have hmul : S.card * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right _ hS
    have hsq : Fintype.card V * Fintype.card V = (Fintype.card V) ^ 2 := (sq _).symm
    omega
  have hsum_succ : ∀ S : Finset V,
      S.card + ∑ v ∈ S, (G.succSet v).card ≤ 2 * (Fintype.card V) ^ 2 := by
    intro S
    have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hsum : ∑ v ∈ S, (G.succSet v).card ≤ S.card * Fintype.card V := by
      calc ∑ v ∈ S, (G.succSet v).card ≤ ∑ _v ∈ S, Fintype.card V :=
            Finset.sum_le_sum fun v _ ↦ Finset.card_le_univ _
        _ = S.card * Fintype.card V := by simp
    have hmul : S.card * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right _ hS
    have hsq : Fintype.card V * Fintype.card V = (Fintype.card V) ^ 2 := (sq _).symm
    omega
  unfold closedCheckTimed
  dsimp only
  split_ifs
  · dsimp only
    omega
  · dsimp only
    have hp := hsum_pred (G.betweenVerts Xset Yset \ Xset)
    have hs := hsum_succ (G.betweenVerts Xset Yset \ Yset)
    omega
  · dsimp only
    have hp := hsum_pred (G.betweenVerts Xset Yset \ Xset)
    omega

/-- **Soundness of Algorithm 4 (`ClosedCheck`)**:
If `Xset` is a set of in-twins, `Yset` is a set of out-twins, `Disjoint Xset Yset`, every
vertex of `Xset` reaches `Yset` and every vertex of `Yset` is reached from `Xset`, and
`closedCheckTimed G Xset Yset` returns `true`, then `betweenVerts Xset Yset` is a cluster
with exact entry set `Xset` and exact exit set `Yset`. -/
theorem closedCheckTimed_sound (G : StDAG V) {Xset Yset : Finset V}
    (hXin : G.IsInTwins Xset) (hYout : G.IsOutTwins Yset) (hdisj : Disjoint Xset Yset)
    (hXY : ∀ x ∈ Xset, ∃ y ∈ Yset, G.Reaches x y)
    (hYX : ∀ y ∈ Yset, ∃ x ∈ Xset, G.Reaches x y)
    (hok : (G.closedCheckTimed Xset Yset).ret = true) :
    G.entrySet (G.betweenVerts Xset Yset) = Xset ∧
    G.exitSet (G.betweenVerts Xset Yset) = Yset ∧
    G.IsCluster (G.betweenVerts Xset Yset) := by
  set V' := G.betweenVerts Xset Yset
  rcases (G.closedCheckTimed_ret_eq_true_iff Xset Yset).1 hok with ⟨_, hpred, hsucc⟩
  have hXsub : Xset ⊆ V' := fun x hx ↦
    (G.mem_betweenVerts Xset Yset x).2 ⟨⟨x, hx, .refl⟩, hXY x hx⟩
  have hYsub : Yset ⊆ V' := fun y hy ↦
    (G.mem_betweenVerts Xset Yset y).2 ⟨hYX y hy, ⟨y, hy, .refl⟩⟩
  have hs_not_X : G.s ∉ Xset := by
    intro hs
    rcases Finset.exists_mem_ne (by have := hXin.two_le_card; omega : 1 < Xset.card) G.s with
      ⟨a, ha, hne⟩
    have hp := hXin.predSet_eq a ha G.s hs
    rw [G.predSet_source, G.predSet_eq_empty_iff] at hp
    exact hne hp
  have ht_not_Y : G.t ∉ Yset := by
    intro ht
    rcases Finset.exists_mem_ne (by have := hYout.two_le_card; omega : 1 < Yset.card) G.t with
      ⟨b, hb, hne⟩
    have hs := hYout.succSet_eq b hb G.t ht
    rw [G.succSet_target, G.succSet_eq_empty_iff] at hs
    exact hne hs
  have hAeq : G.entrySet V' = Xset := by
    ext v
    rw [G.mem_entrySet]
    constructor
    · rintro ⟨hvV, ⟨u, huV, huv⟩ | rfl⟩
      · by_contra hvX
        exact huV (hpred v hvV hvX ((G.mem_predSet u v).2 huv))
      · rcases ((G.mem_betweenVerts Xset Yset G.s).1 hvV).1 with ⟨x, hxX, hxs⟩
        rcases Relation.ReflTransGen.cases_tail hxs with rfl | ⟨w, _, hws⟩
        · exact absurd hxX hs_not_X
        · exact absurd hws (G.not_adj_source w)
    · intro hvX
      refine ⟨hXsub hvX, Or.inl ?_⟩
      have hvs : v ≠ G.s := fun heq ↦ hs_not_X (heq ▸ hvX)
      rcases G.exists_pred_of_ne_source hvs with ⟨u, huv⟩
      refine ⟨u, ?_, huv⟩
      intro huV
      rcases ((G.mem_betweenVerts Xset Yset u).1 huV).1 with ⟨x, hxX, hxu⟩
      have hux : G.Adj u x := by
        rw [← G.mem_predSet, hXin.predSet_eq x hxX v hvX, G.mem_predSet]
        exact huv
      exact G.acyclic.irrefl x (Relation.TransGen.tail' hxu hux)
  have hBeq : G.exitSet V' = Yset := by
    ext v
    rw [G.mem_exitSet]
    constructor
    · rintro ⟨hvV, ⟨w, hwV, hvw⟩ | rfl⟩
      · by_contra hvY
        exact hwV (hsucc v hvV hvY ((G.mem_succSet v w).2 hvw))
      · rcases ((G.mem_betweenVerts Xset Yset G.t).1 hvV).2 with ⟨y, hyY, hty⟩
        rcases Relation.ReflTransGen.cases_head hty with rfl | ⟨w, htw, _⟩
        · exact absurd hyY ht_not_Y
        · exact absurd htw (G.not_adj_target w)
    · intro hvY
      refine ⟨hYsub hvY, Or.inl ?_⟩
      have hvt : v ≠ G.t := fun heq ↦ ht_not_Y (heq ▸ hvY)
      rcases G.exists_succ_of_ne_target hvt with ⟨w, hvw⟩
      refine ⟨w, ?_, hvw⟩
      intro hwV
      rcases ((G.mem_betweenVerts Xset Yset w).1 hwV).2 with ⟨y, hyY, hwy⟩
      have hyw : G.Adj y w := by
        rw [← G.mem_succSet, hYout.succSet_eq y hyY v hvY, G.mem_succSet]
        exact hvw
      exact G.acyclic.irrefl y (Relation.TransGen.head' hyw hwy)
  refine ⟨hAeq, hBeq, ⟨?_, ?_, ?_⟩⟩
  · rw [hAeq, hBeq]; exact hdisj
  · rw [hAeq]; exact hXin
  · rw [hBeq]; exact hYout

/-- **Completeness of Algorithm 4 (`ClosedCheck`)**:
In any non-redundant st-DAG, every cluster `V'` with entry set `A` and exit set `B` satisfies
`V' = FwReach(A) ∩ BwReach(B)` and passes `closedCheckTimed G A B`. -/
theorem closedCheckTimed_complete (G : StDAG V) (hnr : G.IsNonRedundant) {V' : Finset V}
    (hC : G.IsCluster V') :
    V' = G.betweenVerts (G.entrySet V') (G.exitSet V') ∧
    (G.closedCheckTimed (G.entrySet V') (G.exitSet V')).ret = true := by
  set A := G.entrySet V'
  set B := G.exitSet V'
  have hVeq : V' = G.betweenVerts A B := by
    ext w
    rw [G.mem_betweenVerts]
    constructor
    · intro hw
      exact ⟨G.exists_entry_reaches V' hw, G.exists_exit_reaches V' hw⟩
    · rintro ⟨⟨a, ha, haw⟩, ⟨b, hb, hwb⟩⟩
      by_contra hwV
      have hex_enter : ∀ x : V, x ∉ V' → G.Reaches x b → ∃ a' ∈ A, G.StrictReaches x a' := by
        intro x hxV hxb
        refine G.wellFounded_strictReaches_rev.induction
          (C := fun z ↦ z ∉ V' → G.Reaches z b → ∃ a' ∈ A, G.StrictReaches z a')
          x (fun z ih hzV hzb ↦ ?_) hxV hxb
        rcases Relation.ReflTransGen.cases_head hzb with rfl | ⟨y, hzy, hyb⟩
        · exact absurd (G.exitSet_subset V' hb) hzV
        · by_cases hyV : y ∈ V'
          · exact ⟨y, (G.mem_entrySet V' y).2 ⟨hyV, Or.inl ⟨z, hzV, hzy⟩⟩, .single hzy⟩
          · rcases ih y (.single hzy) hyV hyb with ⟨a', ha', hya'⟩
            exact ⟨a', ha', Relation.TransGen.head hzy hya'⟩
      rcases hex_enter w hwV hwb with ⟨a', ha', hwa'⟩
      have haa' : G.StrictReaches a a' := Relation.TransGen.trans_right haw hwa'
      have ha's : a' ≠ G.s := fun heq ↦ hC.source_notMem (heq ▸ G.entrySet_subset V' ha')
      rcases G.exists_pred_of_ne_source ha's with ⟨p, hpa'⟩
      have hpa : G.Adj p a := by
        rw [← G.mem_predSet, hC.entry_inTwins.predSet_eq a ha a' ha', G.mem_predSet]
        exact hpa'
      exact (G.isNonRedundant_iff.1 hnr) (p, a')
        ((G.isRedundantEdge_iff_exists_mid p a').2 ⟨hpa', a, hpa, haa'⟩)
  refine ⟨hVeq, (G.closedCheckTimed_ret_eq_true_iff A B).2 ⟨?_, ?_, ?_⟩⟩
  · rw [← hVeq]
    have h4 := hC.four_le_card
    exact Finset.card_pos.1 (by omega)
  · intro v hv hvA u hu
    rw [← hVeq] at hv ⊢
    by_contra huV
    exact hvA ((G.mem_entrySet V' v).2 ⟨hv, Or.inl ⟨u, huV, (G.mem_predSet u v).1 hu⟩⟩)
  · intro v hv hvB w hw
    rw [← hVeq] at hv ⊢
    by_contra hwV
    exact hvB ((G.mem_exitSet V' v).2 ⟨hv, Or.inl ⟨w, hwV, (G.mem_succSet v w).1 hw⟩⟩)

/-! ### Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, `main.tex:459-498`) -/

/-- Forward bipartite reachability step from `Xset` into `PY`. -/
noncomputable def fwdStep (G : StDAG V) (PY Xset : Finset V) : Finset V := by
  classical
  exact PY.filter (fun y ↦ ∃ x ∈ Xset, G.Reaches x y)

/-- Backward bipartite reachability step from `Yset` into `SX`. -/
noncomputable def bwdStep (G : StDAG V) (SX Yset : Finset V) : Finset V := by
  classical
  exact SX.filter (fun x ↦ ∃ y ∈ Yset, G.Reaches x y)

/-- Membership in `fwdStep`. -/
@[simp]
theorem mem_fwdStep (G : StDAG V) (PY Xset : Finset V) (y : V) :
    y ∈ G.fwdStep PY Xset ↔ y ∈ PY ∧ ∃ x ∈ Xset, G.Reaches x y := by
  classical
  simp [fwdStep]

/-- Membership in `bwdStep`. -/
@[simp]
theorem mem_bwdStep (G : StDAG V) (SX Yset : Finset V) (x : V) :
    x ∈ G.bwdStep SX Yset ↔ x ∈ SX ∧ ∃ y ∈ Yset, G.Reaches x y := by
  classical
  simp [bwdStep]

/-- Inner forward-backward reachability fixed-point loop of Algorithm 3 (`alg:clustercheck`,
lines 10–23) in `TimeM ℕ`. -/
noncomputable def fbReachLoop (G : StDAG V) (SX PY : Finset V) :
    ℕ → Finset V → Finset V → TimeM ℕ (Finset V × Finset V)
  | 0, Xset, Yset => pure (Xset, Yset)
  | fuel + 1, Xset, Yset => by
    classical
    exact
      let Ynew := G.fwdStep PY Xset
      let fwdOps := Xset.card * PY.card + PY.card
      let Xnew := if Ynew = ∅ then Xset else G.bwdStep SX Ynew
      let bwdOps := if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card
      let stepOps := fwdOps + bwdOps + 1
      if Xnew = Xset ∧ Ynew = Yset then
        ⟨(Xnew, Ynew), stepOps⟩
      else do
        TimeM.tick stepOps
        G.fbReachLoop SX PY fuel Xnew Ynew

/-- Bipartite reachability closure predicate on a subset `C ⊆ SX`. -/
private def IsBipClosed (G : StDAG V) (SX PY C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ y ∈ PY, G.Reaches u y → ∀ v ∈ SX, G.Reaches v y → v ∈ C

/-- Exact invariant and step-count bound for `fbReachLoop`:
starting from `(Xset, Yset)` (either singleton `Xset` with `Yset = ∅`, or a mid-iteration state
with `Yset ⊆ fwdStep PY Xset` and `Xset = bwdStep SX Yset`), `fbReachLoop` converges to a closed
bipartite component disjoint from `Covered`, taking at most `(Xfin.card - Xset.card + bonus)`
steps where `bonus = 1` if `Yset = fwdStep PY Xset` and `bonus = 2` otherwise. -/
private theorem fbReachLoop_spec (G : StDAG V) {SX PY Covered : Finset V} {k : ℕ}
    (hSXk : SX.card ≤ k) (hPYk : PY.card ≤ k)
    (hCov : G.IsBipClosed SX PY Covered) :
    ∀ (fuel : ℕ) (Xset Yset : Finset V) (bonus : ℕ),
      1 ≤ bonus →
      (Yset ≠ G.fwdStep PY Xset → 2 ≤ bonus) →
      Xset ⊆ SX →
      Disjoint Xset Covered →
      ((Yset = ∅ ∧ Xset.card = 1) ∨
        (Yset ⊆ G.fwdStep PY Xset ∧ Xset = G.bwdStep SX Yset)) →
      SX.card - Xset.card + bonus ≤ fuel →
      let r := G.fbReachLoop SX PY fuel Xset Yset
      Xset ⊆ r.ret.1 ∧
      r.ret.1 ⊆ SX ∧
      Disjoint r.ret.1 Covered ∧
      G.IsBipClosed SX PY r.ret.1 ∧
      (r.ret.2 = ∅ ∨
        (r.ret.2 ⊆ PY ∧
          (∀ x ∈ r.ret.1, ∃ y ∈ r.ret.2, G.Reaches x y) ∧
          (∀ y ∈ r.ret.2, ∃ x ∈ r.ret.1, G.Reaches x y))) ∧
      r.time ≤ (r.ret.1.card - Xset.card + bonus) * (2 * k ^ 2 + 2 * k + 1) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ hb _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro Xset Yset bonus hb1 hb2 hXsub hXdisj hstate hfuel
    set Ynew := G.fwdStep PY Xset
    set Xnew := if Ynew = ∅ then Xset else G.bwdStep SX Ynew
    set C := 2 * k ^ 2 + 2 * k + 1
    have hstep_cost : (Xset.card * PY.card + PY.card) +
        (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1 ≤ C := by
      have hXc : Xset.card ≤ k := le_trans (Finset.card_le_card hXsub) hSXk
      have hYc : Ynew.card ≤ k :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hPYk
      have h1 : Xset.card * PY.card ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hXc hPYk
      have h2 : Ynew.card * SX.card ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hYc hSXk
      split_ifs <;> omega
    by_cases hYemp : Ynew = ∅
    · have hYset_emp : Yset = ∅ := by
        rcases hstate with ⟨rfl, _⟩ | ⟨hYsub, _⟩
        · rfl
        · exact Finset.subset_empty.1 (hYemp ▸ hYsub)
      have hclosed_X : G.IsBipClosed SX PY Xset := by
        intro u hu y hy huy _ _
        exfalso
        have : y ∈ Ynew := (G.mem_fwdStep PY Xset y).2 ⟨hy, u, hu, huy⟩
        rw [hYemp] at this
        exact Finset.notMem_empty y this
      have hloop_eq : G.fbReachLoop SX PY (fuel + 1) Xset Yset =
          ⟨(Xset, ∅), (Xset.card * PY.card + PY.card) + 0 + 1⟩ := by
        unfold fbReachLoop
        dsimp only
        have hY' : G.fwdStep PY Xset = ∅ := hYemp
        simp [hY', hYset_emp]
      rw [hloop_eq]
      refine ⟨Finset.Subset.rfl, hXsub, hXdisj, hclosed_X, Or.inl rfl, ?_⟩
      dsimp only
      have hstep' : Xset.card * PY.card + PY.card + 0 + 1 ≤ C := by
        simpa [hYemp] using hstep_cost
      exact le_trans hstep' (Nat.le_mul_of_pos_left C (by omega))
    · have hXnew_def : Xnew = G.bwdStep SX Ynew := by simp [Xnew, hYemp]
      have hXnew_sub : Xnew ⊆ SX := by rw [hXnew_def]; exact Finset.filter_subset _ _
      have hX_sub_Xnew : Xset ⊆ Xnew := by
        intro x hx
        rw [hXnew_def, G.mem_bwdStep]
        refine ⟨hXsub hx, ?_⟩
        rcases hstate with ⟨_, hcard1⟩ | ⟨hYsub, hXeq⟩
        · rcases Finset.nonempty_iff_ne_empty.2 hYemp with ⟨y, hy⟩
          rcases ((G.mem_fwdStep PY Xset y).1 hy).2 with ⟨x₀, hx₀, hx₀y⟩
          rcases Finset.card_eq_one.1 hcard1 with ⟨z, hz⟩
          have hx_eq : x = x₀ := by
            have h1 := Finset.mem_singleton.1 (hz ▸ hx)
            have h2 := Finset.mem_singleton.1 (hz ▸ hx₀)
            exact h1.trans h2.symm
          exact ⟨y, hy, hx_eq ▸ hx₀y⟩
        · rw [hXeq, G.mem_bwdStep] at hx
          rcases hx.2 with ⟨y, hy, hxy⟩
          exact ⟨y, hYsub hy, hxy⟩
      have hXnew_disj : Disjoint Xnew Covered := by
        rw [Finset.disjoint_left]
        intro v hv hvCov
        rw [hXnew_def, G.mem_bwdStep] at hv
        rcases hv.2 with ⟨y, hyY, hvy⟩
        rcases (G.mem_fwdStep PY Xset y).1 hyY with ⟨hyPY, u, huX, huy⟩
        have huCov : u ∈ Covered := hCov v hvCov y hyPY hvy u (hXsub huX) huy
        exact Finset.disjoint_left.1 hXdisj huX huCov
      by_cases hstab : Xnew = Xset ∧ Ynew = Yset
      · have hloop_eq : G.fbReachLoop SX PY (fuel + 1) Xset Yset =
            ⟨(Xnew, Ynew),
              (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1⟩ := by
          conv_lhs => unfold fbReachLoop
          dsimp only
          change (if Xnew = Xset ∧ Ynew = Yset then
            (⟨(Xnew, Ynew), (Xset.card * PY.card + PY.card) +
              (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1⟩ :
              TimeM ℕ (Finset V × Finset V))
          else _) = _
          have hYset_ne : Yset ≠ ∅ := hstab.2 ▸ hYemp
          simp [hstab, hYset_ne]
        have hstep' :
            (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1 ≤ C := by
          simpa [hYemp] using hstep_cost
        have hclosed_Xnew : G.IsBipClosed SX PY Xnew := by
          intro u hu y hy huy v hv hvy
          have hyY : y ∈ Ynew := (G.mem_fwdStep PY Xset y).2 ⟨hy, u, hstab.1 ▸ hu, huy⟩
          rw [hXnew_def, G.mem_bwdStep]
          exact ⟨hv, y, hyY, hvy⟩
        rw [hloop_eq]
        refine ⟨hX_sub_Xnew, hXnew_sub, hXnew_disj, hclosed_Xnew, Or.inr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact Finset.filter_subset _ _
        · intro x hx
          rw [hXnew_def, G.mem_bwdStep] at hx
          exact hx.2
        · intro y hy
          rcases ((G.mem_fwdStep PY Xset y).1 hy).2 with ⟨x, hx, hxy⟩
          exact ⟨x, hX_sub_Xnew hx, hxy⟩
        · dsimp only
          exact le_trans hstep' (Nat.le_mul_of_pos_left C (by omega))
      · have hYne : Yset ≠ Ynew := by
          intro heq
          apply hstab
          refine ⟨?_, heq.symm⟩
          rcases hstate with ⟨hY0, _⟩ | ⟨_, hXeq⟩
          · exact absurd (heq.symm.trans hY0) hYemp
          · rw [hXnew_def, ← heq, ← hXeq]
        have hb2' : 2 ≤ bonus := hb2 hYne
        have hYnew_sub_fwd : Ynew ⊆ G.fwdStep PY Xnew := by
          intro y hy
          rcases (G.mem_fwdStep PY Xset y).1 hy with ⟨hyPY, x, hx, hxy⟩
          exact (G.mem_fwdStep PY Xnew y).2 ⟨hyPY, x, hX_sub_Xnew hx, hxy⟩
        have hloop_eq : G.fbReachLoop SX PY (fuel + 1) Xset Yset =
            (do
              TimeM.tick ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1)
              G.fbReachLoop SX PY fuel Xnew Ynew) := by
          conv_lhs => unfold fbReachLoop
          dsimp only
          change (if Xnew = Xset ∧ Ynew = Yset then _
            else do
              TimeM.tick ((Xset.card * PY.card + PY.card) +
                (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1)
              G.fbReachLoop SX PY fuel Xnew Ynew) = _
          simp [hstab, hYemp]
        have hstep' :
            (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1 ≤ C := by
          simpa [hYemp] using hstep_cost
        by_cases hXeq : Xnew = Xset
        · -- `Xnew = Xset`, so `Ynew = fwdStep PY Xnew`, hence `bonus' = 1` suffices!
          have hYeq_new : Ynew = G.fwdStep PY Xnew := by rw [hXeq]
          have hrec := ih Xnew Ynew 1 le_rfl (fun h ↦ absurd hYeq_new h) hXnew_sub hXnew_disj
            (Or.inr ⟨hYnew_sub_fwd, hXnew_def⟩) (by rw [hXeq]; omega)
          rw [hloop_eq]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          refine ⟨Finset.Subset.trans hX_sub_Xnew hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          have hrt := hrec.2.2.2.2.2
          have hcard_eq : (G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xnew.card =
              (G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card := by rw [hXeq]
          rw [hcard_eq] at hrt
          have hsteps : 1 + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + 1) ≤
              (G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus := by omega
          calc ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1) +
                (G.fbReachLoop SX PY fuel Xnew Ynew).time
              ≤ 1 * C + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + 1) * C := by
                rw [one_mul]; exact Nat.add_le_add hstep' hrt
            _ = (1 + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + 1)) * C :=
                (Nat.add_mul _ _ _).symm
            _ ≤ ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus) * C :=
                Nat.mul_le_mul_right C hsteps
        · -- `Xset ⊂ Xnew`, so `Xnew.card ≥ Xset.card + 1`, hence `bonus' = 2` fits!
          have hlt : Xset.card < Xnew.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hX_sub_Xnew, Ne.symm hXeq⟩)
          have hXnew_le_SX : Xnew.card ≤ SX.card := Finset.card_le_card hXnew_sub
          have hrec := ih Xnew Ynew 2 (by omega) (fun _ ↦ le_rfl) hXnew_sub hXnew_disj
            (Or.inr ⟨hYnew_sub_fwd, hXnew_def⟩) (by omega)
          rw [hloop_eq]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          refine ⟨Finset.Subset.trans hX_sub_Xnew hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          have hrt := hrec.2.2.2.2.2
          have hcard2 : Xnew.card ≤ (G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card :=
            Finset.card_le_card hrec.1
          have hsteps : 1 + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xnew.card + 2) ≤
              (G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus := by omega
          calc ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1) +
                (G.fbReachLoop SX PY fuel Xnew Ynew).time
              ≤ 1 * C + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xnew.card + 2) * C := by
                rw [one_mul]; exact Nat.add_le_add hstep' hrt
            _ = (1 + ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xnew.card + 2)) * C :=
                (Nat.add_mul _ _ _).symm
            _ ≤ ((G.fbReachLoop SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus) * C :=
                Nat.mul_le_mul_right C hsteps

/-- Single closed-check step for a candidate component `(Xset, Yset)`. -/
noncomputable def checkComponentTimed (G : StDAG V) (Xset Yset : Finset V) :
    TimeM ℕ (List (Finset V)) :=
  if 2 ≤ Xset.card ∧ 2 ≤ Yset.card then
    let res := G.closedCheckTimed Xset Yset
    ⟨if res.ret = true then [G.betweenVerts Xset Yset] else [], res.time⟩
  else pure []

/-- Time bound for `checkComponentTimed`. -/
private theorem checkComponentTimed_time_le (G : StDAG V) (Xset Yset : Finset V) :
    (G.checkComponentTimed Xset Yset).time ≤ 8 * (Fintype.card V) ^ 2 := by
  unfold checkComponentTimed
  split_ifs with h2
  · exact G.closedCheckTimed_time_le Xset Yset
  · simp

/-- Outer while-loop of Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, lines 5–30) in
`TimeM ℕ`, returning the list of discovered cluster vertex sets. -/
noncomputable def clusterCheckLoop (G : StDAG V) (SX PY : Finset V) :
    ℕ → Finset V → TimeM ℕ (List (Finset V))
  | 0, _ => pure []
  | fuel + 1, covered => by
    classical
    exact
      if h : (SX \ covered).Nonempty then do
        let xy ← G.fbReachLoop SX PY (SX.card + 2) {h.choose} ∅
        let foundHere ← G.checkComponentTimed xy.1 xy.2
        let rest ← G.clusterCheckLoop SX PY fuel (covered ∪ xy.1)
        pure (foundHere ++ rest)
      else pure []

/-- **Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, `main.tex:459-498`)** in `TimeM ℕ`:
partitions `S_X` and `P_Y` into mutually reachable components and returns all closed clusters
between MSPs `X` and `Y`. -/
noncomputable def clusterCheckTimed (G : StDAG V) (X Y : Finset (V × V)) :
    TimeM ℕ (List (Finset V)) :=
  G.clusterCheckLoop (endVerts X) (startVerts Y) (endVerts X).card ∅

/-- Combined soundness and runtime invariant for `clusterCheckLoop`. -/
private theorem clusterCheckLoop_time_and_sound (G : StDAG V) {SX PY : Finset V} {k : ℕ}
    (hSXk : SX.card ≤ k) (hPYk : PY.card ≤ k) :
    ∀ (fuel : ℕ) (covered : Finset V),
      covered ⊆ SX →
      G.IsBipClosed SX PY covered →
      SX.card - covered.card ≤ fuel →
      let r := G.clusterCheckLoop SX PY fuel covered
      ((∀ u ∈ SX, ∀ v ∈ SX, G.predSet u = G.predSet v) →
       (∀ u ∈ PY, ∀ v ∈ PY, G.succSet u = G.succSet v) →
       Disjoint SX PY →
       ∀ V' ∈ r.ret, G.IsCluster V') ∧
      r.time ≤ (SX.card - covered.card) *
        (2 * (2 * k ^ 2 + 2 * k + 1) + 8 * (Fintype.card V) ^ 2) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro covered _ _ hfuel
    have heq : SX.card - covered.card = 0 := by omega
    simp [clusterCheckLoop, heq]
  | succ fuel ih =>
    intro covered hcov hclosed hfuel
    unfold clusterCheckLoop
    dsimp only
    split_ifs with hne
    · set x := hne.choose
      have hx_mem : x ∈ SX \ covered := hne.choose_spec
      have hxSX : x ∈ SX := (Finset.mem_sdiff.1 hx_mem).1
      have hxNotCov : x ∉ covered := (Finset.mem_sdiff.1 hx_mem).2
      have hfb := fbReachLoop_spec G hSXk hPYk hclosed (SX.card + 2) {x} ∅ 2 (by omega)
        (fun _ ↦ le_rfl) (Finset.singleton_subset_iff.2 hxSX)
        (Finset.disjoint_singleton_left.2 hxNotCov)
        (Or.inl ⟨rfl, Finset.card_singleton x⟩) (by omega)
      set xy := (G.fbReachLoop SX PY (SX.card + 2) {x} ∅).ret
      set Xset := xy.1
      set Yset := xy.2
      have hx_in_X : x ∈ Xset := hfb.1 (Finset.mem_singleton_self x)
      have hXpos : 1 ≤ Xset.card := Finset.card_pos.2 ⟨x, hx_in_X⟩
      have hcov'_sub : covered ∪ Xset ⊆ SX := Finset.union_subset hcov hfb.2.1
      have hcov'_card : (covered ∪ Xset).card = covered.card + Xset.card :=
        Finset.card_union_of_disjoint hfb.2.2.1.symm
      have hcov'_closed : G.IsBipClosed SX PY (covered ∪ Xset) := by
        intro u hu y hy huy v hv hvy
        rcases Finset.mem_union.1 hu with huC | huX
        · exact Finset.mem_union_left _ (hclosed u huC y hy huy v hv hvy)
        · exact Finset.mem_union_right _ (hfb.2.2.2.1 u huX y hy huy v hv hvy)
      have hrec := ih (covered ∪ Xset) hcov'_sub hcov'_closed (by omega)
      set C := 2 * k ^ 2 + 2 * k + 1
      set n := Fintype.card V
      have hfb_time : (G.fbReachLoop SX PY (SX.card + 2) {x} ∅).time ≤ (Xset.card + 1) * C := by
        have h := hfb.2.2.2.2.2
        rw [Finset.card_singleton] at h
        have hcard : (G.fbReachLoop SX PY (SX.card + 2) {x} ∅).ret.1.card - 1 + 2 =
            Xset.card + 1 := by
          change Xset.card - 1 + 2 = Xset.card + 1
          omega
        rw [hcard] at h
        exact h
      have hX_le_rem : Xset.card ≤ SX.card - covered.card := by
        have := Finset.card_le_card hcov'_sub; omega
      constructor
      · intro hSXin hPYout hdisj V' hV'
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at hV'
        rcases hV' with hhere | hrest
        · unfold checkComponentTimed at hhere
          split_ifs at hhere with h2
          · dsimp only at hhere
            split_ifs at hhere with hok
            · simp only [List.mem_singleton] at hhere
              rcases hfb.2.2.2.2.1 with hY0 | ⟨hYsub, hXY, hYX⟩
              · rw [hY0] at h2; simp at h2
              · have hXin : G.IsInTwins Xset :=
                  ⟨h2.1, fun a ha b hb ↦ hSXin a (hfb.2.1 ha) b (hfb.2.1 hb)⟩
                have hYout : G.IsOutTwins Yset :=
                  ⟨h2.2, fun a ha b hb ↦ hPYout a (hYsub ha) b (hYsub hb)⟩
                have hXYdisj : Disjoint Xset Yset := Disjoint.mono hfb.2.1 hYsub hdisj
                exact hhere ▸ (G.closedCheckTimed_sound hXin hYout hXYdisj hXY hYX hok).2.2
            · simp at hhere
          · simp at hhere
        · exact hrec.1 hSXin hPYout hdisj V' hrest
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have hcc_time : (G.checkComponentTimed Xset Yset).time ≤ 8 * n ^ 2 :=
          G.checkComponentTimed_time_le Xset Yset
        have hlocal : (Xset.card + 1) * C + 8 * n ^ 2 ≤ Xset.card * (2 * C + 8 * n ^ 2) := by
          have h1 : Xset.card + 1 ≤ 2 * Xset.card := by omega
          have h2 : (Xset.card + 1) * C ≤ (2 * Xset.card) * C := Nat.mul_le_mul_right C h1
          have h3 : 8 * n ^ 2 ≤ Xset.card * (8 * n ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
          calc (Xset.card + 1) * C + 8 * n ^ 2
              ≤ (2 * Xset.card) * C + Xset.card * (8 * n ^ 2) := Nat.add_le_add h2 h3
            _ = Xset.card * (2 * C + 8 * n ^ 2) := by ring
        have hrem_split :
            Xset.card + (SX.card - (covered ∪ Xset).card) = SX.card - covered.card := by
          omega
        have hrt := hrec.2
        calc (G.fbReachLoop SX PY (SX.card + 2) {x} ∅).time +
              ((G.checkComponentTimed Xset Yset).time +
                (G.clusterCheckLoop SX PY fuel (covered ∪ Xset)).time)
            ≤ ((Xset.card + 1) * C + 8 * n ^ 2) +
              (SX.card - (covered ∪ Xset).card) * (2 * C + 8 * n ^ 2) := by omega
          _ ≤ Xset.card * (2 * C + 8 * n ^ 2) +
              (SX.card - (covered ∪ Xset).card) * (2 * C + 8 * n ^ 2) :=
              Nat.add_le_add_right hlocal _
          _ = (Xset.card + (SX.card - (covered ∪ Xset).card)) * (2 * C + 8 * n ^ 2) :=
              (Nat.add_mul _ _ _).symm
          _ = (SX.card - covered.card) * (2 * C + 8 * n ^ 2) := by rw [hrem_split]
    · simp only [TimeM.ret_pure, TimeM.time_pure]
      exact ⟨fun _ _ _ _ h ↦ by simp at h, Nat.zero_le _⟩

/-- **Soundness of Algorithm 3 (`ClusterCheck`)**:
For MSPs `X` (FSP/FHSP) and `Y` (FSP/BHSP) with `Disjoint S_X P_Y`, every vertex set emitted
by `clusterCheckTimed G X Y` is a genuine cluster of `G`. -/
theorem clusterCheckTimed_sound (G : StDAG V) {X Y : Finset (V × V)}
    (hXA : G.SyncCondA X) (hYB : G.SyncCondB Y)
    (hdisj : Disjoint (endVerts X) (startVerts Y)) :
    ∀ V' ∈ (G.clusterCheckTimed X Y).ret, G.IsCluster V' := by
  have hSXin : ∀ u ∈ endVerts X, ∀ v ∈ endVerts X, G.predSet u = G.predSet v :=
    fun u hu v hv ↦ by rw [hXA.predSet_eq u hu, hXA.predSet_eq v hv]
  have hPYout : ∀ u ∈ startVerts Y, ∀ v ∈ startVerts Y, G.succSet u = G.succSet v :=
    fun u hu v hv ↦ by rw [hYB.succSet_eq u hu, hYB.succSet_eq v hv]
  have hspec := clusterCheckLoop_time_and_sound G
    (k := max (endVerts X).card (startVerts Y).card)
    (le_max_left _ _) (le_max_right _ _)
    (endVerts X).card ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h) (by simp)
  exact hspec.1 hSXin hPYout hdisj

/-- **Runtime bound of Algorithm 3 (`ClusterCheck`, `main.tex:692-707`)**:
For any MSPs `X, Y ∈ V^M`, `(G.clusterCheckTimed X Y).time ≤ 18 * k * n²` (`O(k · n²)`). -/
theorem clusterCheckTimed_time_le (G : StDAG V) {X Y : Finset (V × V)}
    (hX : G.IsMSP X) (hY : G.IsMSP Y) :
    (G.clusterCheckTimed X Y).time ≤ 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
  set k := G.maxSyncpointWidth
  set n := Fintype.card V
  have hSXk : (endVerts X).card ≤ k := G.card_endVerts_le_maxSyncpointWidth hX
  have hPYk : (startVerts Y).card ≤ k := G.card_startVerts_le_maxSyncpointWidth hY
  have hk_le_n : k ≤ n := G.maxSyncpointWidth_le_card
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 G.nonempty_verts
  have hspec := clusterCheckLoop_time_and_sound G hSXk hPYk
    (endVerts X).card ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h) (by simp)
  have h1 := hspec.2
  simp only [Finset.card_empty, Nat.sub_zero] at h1
  have hk2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk_le_n 2
  have hk_sq : k ≤ n ^ 2 := le_trans hk_le_n (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
  have h1_sq : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
  have hinner : 2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2 ≤ 18 * n ^ 2 := by omega
  calc (G.clusterCheckTimed X Y).time
      ≤ (endVerts X).card * (2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2) := h1
    _ ≤ k * (18 * n ^ 2) := Nat.mul_le_mul hSXk hinner
    _ = 18 * k * n ^ 2 := by ring

/-! ### Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`) & Theorem 1 (`thm:complexity`) -/

/-- Relevance filter for MSP vertex-paths (`main.tex:421-423, 1098`):
length `≥ 2`, starting at an FSP or FHSP (`SyncCondA`), ending at an FSP or BHSP (`SyncCondB`). -/
def IsRelevantMSPPath (G : StDAG V) (p : List G.MSP) : Prop :=
  ∃ hne : p ≠ [],
    2 ≤ p.length ∧
    G.SyncCondA (p.head hne).1 ∧
    G.SyncCondB (p.getLast hne).1

/-- Bucket-sort a list of paths in increasing order of length across `0 .. maxLen`
(matching `main.tex:425-427, 1099`). -/
def sortByLengthUpTo {α : Type*} (maxLen : ℕ) (ps : List (List α)) : List (List α) :=
  (List.range (maxLen + 1)).flatMap (fun len ↦ ps.filter (fun p ↦ p.length == len))

/-- `sortByLengthUpTo` preserves membership (for paths of length `≤ maxLen`) and exact length. -/
private theorem sortByLengthUpTo_spec {α : Type*} (maxLen : ℕ) (ps : List (List α))
    (hbound : ∀ p ∈ ps, p.length ≤ maxLen) :
    (∀ p, p ∈ sortByLengthUpTo maxLen ps ↔ p ∈ ps) ∧
    (sortByLengthUpTo maxLen ps).length = ps.length := by
  constructor
  · intro p
    simp only [sortByLengthUpTo, List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      exact ⟨p.length, Nat.lt_succ_of_le (hbound p hp), hp, rfl⟩
  · induction ps with
    | nil => simp [sortByLengthUpTo]
    | cons a rest ih =>
      have hba : a.length ≤ maxLen := hbound a List.mem_cons_self
      have hbr : ∀ p ∈ rest, p.length ≤ maxLen := fun p hp ↦ hbound p (List.mem_cons_of_mem a hp)
      have hih := ih hbr
      simp only [sortByLengthUpTo, List.length_flatMap, List.length_cons] at hih ⊢
      have hmap : ((List.range (maxLen + 1)).map
          (fun len ↦ ((a :: rest).filter (fun p ↦ p.length == len)).length)).sum =
          ((List.range (maxLen + 1)).map
            (fun len ↦ (if a.length = len then 1 else 0) +
              (rest.filter (fun p ↦ p.length == len)).length)).sum := by
        congr 1
        refine List.map_congr_left fun len _ ↦ ?_
        simp only [List.filter_cons, beq_iff_eq]
        split_ifs <;> simp [Nat.add_comm]
      rw [hmap]
      have hsplit : ∀ (ls : List ℕ),
          (ls.map (fun len ↦ (if a.length = len then 1 else 0) +
            (rest.filter (fun p ↦ p.length == len)).length)).sum =
          (ls.map (fun len ↦ if a.length = len then 1 else 0)).sum +
          (ls.map (fun len ↦ (rest.filter (fun p ↦ p.length == len)).length)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihx => simp [ihx]; omega
      rw [hsplit, hih]
      have hone : ((List.range (maxLen + 1)).map (fun len ↦ if a.length = len then 1 else 0)).sum =
          1 := by
        rw [← List.sum_toFinset _ List.nodup_range]
        have hmem : a.length ∈ (List.range (maxLen + 1)).toFinset := by
          simp [Nat.lt_succ_of_le hba]
        rw [Finset.sum_ite_eq _ a.length (fun _ ↦ 1)]
        simp [hmem]
      omega

/-- Guarded single-pair cluster check used inside Algorithm 2 (line 13 of `alg:findallminclust`). -/
noncomputable def checkMSPPairTimed (G : StDAG V) (X Y : G.MSP) : TimeM ℕ (List (Finset V)) := by
  classical
  exact
    if 2 ≤ (endVerts X.1).card ∧ 2 ≤ (startVerts Y.1).card ∧
        Disjoint (endVerts X.1) (startVerts Y.1) then
      G.clusterCheckTimed X.1 Y.1
    else pure []

/-- Main loop of Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`, lines 7–19) in
`TimeM ℕ`, processing relevant MSP-paths in order of increasing length with amortized
superpath deletion (`List.IsInfix`, `main.tex:526`). -/
noncomputable def findAllMinClustersLoop (G : StDAG V) (allRel : Finset (List G.MSP)) :
    List (List G.MSP) → Finset (List G.MSP) → TimeM ℕ (List (Finset V))
  | [], _ => pure []
  | p :: ps, deleted => by
    classical
    exact
      if p ∈ deleted then do
        TimeM.tick 1
        G.findAllMinClustersLoop allRel ps deleted
      else if hne : p ≠ [] then do
        TimeM.tick 1
        let foundClusters ← G.checkMSPPairTimed (p.head hne) (p.getLast hne)
        let newDeleted :=
          if foundClusters.isEmpty then ∅
          else (allRel \ deleted).filter (fun q ↦ p.IsInfix q)
        TimeM.tick newDeleted.card
        let rest ← G.findAllMinClustersLoop allRel ps (deleted ∪ newDeleted)
        pure (foundClusters ++ rest)
      else
        G.findAllMinClustersLoop allRel ps deleted

/-- **Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`, `main.tex:417-446`)** in
`TimeM ℕ`:
1. Precomputes topological order and reachability tables (`O(n²)`).
2. Runs Algorithm 5 (`computeAllVertexPathsTimed`) on the MSP-DAG `G^M` (`O(N · 2^N)`).
3. Filters relevant MSP-paths (FSP/FHSP start to FSP/BHSP end, edge-length `≥ 1`),
   bucket-sorted by increasing length.
4. Sweeps all relevant MSP-paths calling `ClusterCheck` (`Algorithm 3`) and deleting
   superpaths of successful paths. -/
noncomputable def findAllMinClustersTimed (G : StDAG V) : TimeM ℕ (List (Finset V)) := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  exact do
    G.precomputeReachTimed
    let _ ← computeAllVertexPathsTimed G.mspDigraph
    let nontrivial := allNontrivialVertexPaths G.mspDigraph
    let relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
    TimeM.tick (nontrivial.length + relevant.length)
    let ordered := sortByLengthUpTo (Fintype.card G.MSP) relevant
    G.findAllMinClustersLoop relevant.toFinset ordered ∅

/-- Soundness and amortized time bound for `findAllMinClustersLoop`. -/
private theorem findAllMinClustersLoop_spec (G : StDAG V) (allRel : Finset (List G.MSP)) :
    ∀ (ps : List (List G.MSP)) (deleted : Finset (List G.MSP)),
      deleted ⊆ allRel →
      (∀ p ∈ ps, G.IsRelevantMSPPath p) →
      let r := G.findAllMinClustersLoop allRel ps deleted
      (∀ V' ∈ r.ret, G.IsCluster V') ∧
      r.time ≤ ps.length * (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) +
        (allRel.card - deleted.card) := by
  classical
  intro ps
  induction ps with
  | nil =>
    intro deleted _ _
    simp [findAllMinClustersLoop]
  | cons p ps ih =>
    intro deleted hdel_sub hps_rel
    have hp_rel : G.IsRelevantMSPPath p := hps_rel p List.mem_cons_self
    have hps_tail : ∀ q ∈ ps, G.IsRelevantMSPPath q := fun q hq ↦
      hps_rel q (List.mem_cons_of_mem p hq)
    unfold findAllMinClustersLoop
    dsimp only
    split_ifs with hpd hne
    · have hrec := ih deleted hdel_sub hps_tail
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      refine ⟨hrec.1, ?_⟩
      have hrt := hrec.2
      have hmul : (ps.length + 1) * (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) =
          (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) +
          ps.length * (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) := by ring
      omega
    · rcases hp_rel with ⟨hne', _, hXA, hYB⟩
      set X := p.head hne
      set Y := p.getLast hne
      set fc := (G.checkMSPPairTimed X Y).ret
      set nd : Finset (List G.MSP) :=
        if fc.isEmpty then ∅ else (allRel \ deleted).filter (fun q ↦ p.IsInfix q)
      have hnd_sub : nd ⊆ allRel \ deleted := by
        intro q hq
        dsimp [nd] at hq
        split_ifs at hq
        · exact absurd hq (Finset.notMem_empty q)
        · exact (Finset.mem_filter.1 hq).1
      have hnd_disj : Disjoint deleted nd := by
        rw [Finset.disjoint_left]
        intro q hqd hqn
        exact (Finset.mem_sdiff.1 (hnd_sub hqn)).2 hqd
      have hdel'_sub : deleted ∪ nd ⊆ allRel :=
        Finset.union_subset hdel_sub (Finset.Subset.trans hnd_sub Finset.sdiff_subset)
      have hdel'_card : (deleted ∪ nd).card = deleted.card + nd.card :=
        Finset.card_union_of_disjoint hnd_disj
      have hdel'_le : deleted.card + nd.card ≤ allRel.card :=
        hdel'_card ▸ Finset.card_le_card hdel'_sub
      have hrec := ih (deleted ∪ nd) hdel'_sub hps_tail
      have hfc_sound : ∀ V' ∈ fc, G.IsCluster V' := by
        intro V' hV'
        dsimp [fc] at hV'
        unfold checkMSPPairTimed at hV'
        split_ifs at hV' with hcond
        · exact G.clusterCheckTimed_sound hXA hYB hcond.2.2 V' hV'
        · simp at hV'
      have hfc_time :
          (G.checkMSPPairTimed X Y).time ≤ 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
        unfold checkMSPPairTimed
        split_ifs
        · exact G.clusterCheckTimed_time_le X.2 Y.2
        · simp
      constructor
      · intro V' hV'
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at hV'
        rcases hV' with h1 | h2
        · exact hfc_sound V' h1
        · exact hrec.1 V' h2
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
        change 1 + ((G.checkMSPPairTimed X Y).time +
          (nd.card + (G.findAllMinClustersLoop allRel ps (deleted ∪ nd)).time)) ≤ _
        have hrt := hrec.2
        rw [hdel'_card] at hrt
        have hmul : (ps.length + 1) * (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) =
            (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) +
            ps.length * (1 + 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2) := by ring
        omega
    · rcases hp_rel with ⟨hne', _, _, _⟩
      exact absurd hne' hne

/-- **Soundness of Algorithm 2 (`FindAllMinClusters`)**:
Every vertex set emitted by `findAllMinClustersTimed G` induces a genuine cluster of `G`. -/
theorem findAllMinClustersTimed_sound (G : StDAG V) :
    ∀ V' ∈ (G.findAllMinClustersTimed).ret, G.IsCluster V' := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  set nontrivial := allNontrivialVertexPaths G.mspDigraph
  set relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
  have hbound : ∀ p ∈ relevant, p.length ≤ Fintype.card G.MSP := by
    intro p hp
    have hp_nt : p ∈ nontrivial := (List.mem_filter.1 hp).1
    have hp_vp : StDAG.IsVertexPath G.mspDigraph p :=
      ((mem_allNontrivialVertexPaths_iff G.mspDigraph G.mspDigraph_acyclic p).1 hp_nt).1
    have htopo := isTopologicalOrder_dagTopoOrder G.mspDigraph G.mspDigraph_acyclic
    have hnd := nodup_of_isVertexPath htopo hp_vp
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  have hord := sortByLengthUpTo_spec (Fintype.card G.MSP) relevant hbound
  have hrel_ord : ∀ p ∈ sortByLengthUpTo (Fintype.card G.MSP) relevant, G.IsRelevantMSPPath p := by
    intro p hp
    have hpr : p ∈ relevant := (hord.1 p).1 hp
    exact of_decide_eq_true (List.mem_filter.1 hpr).2
  have hloop := G.findAllMinClustersLoop_spec relevant.toFinset
    (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅ (Finset.empty_subset _) hrel_ord
  intro V' hV'
  unfold findAllMinClustersTimed at hV'
  simp only [TimeM.ret_bind] at hV'
  exact hloop.1 V' hV'

/-- **Theorem 1 (`thm:complexity`, `main.tex:655-665`)**:
Given a nontrivial non-redundant st-DAG `G = (V, E)` and its associated MSP-DAG `G^M`,
with `n = |V|`, `N = |V^M|`, and
`k = max { max_{X ∈ V^M} |S_X|, max_{Y ∈ V^M} |P_Y| }`,
the overall runtime of Algorithm 2 (`FindAllMinClusters`) satisfies
`(G.findAllMinClustersTimed).time ≤ 30 * k * n² * 2^N`. -/
theorem theorem_complexity (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    (G.findAllMinClustersTimed).time ≤
      30 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 * 2 ^ G.mspCount := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  set n := Fintype.card V
  set N := G.mspCount
  set k := G.maxSyncpointWidth
  have hcardMSP : Fintype.card G.MSP = N := G.card_msp_eq_mspCount
  have hNk : 1 ≤ k ∧ N < k * n ^ 2 := G.mspCount_lt_width_mul_sq hnr hst
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 G.nonempty_verts
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
  have hkn2_pos : 1 ≤ k * n ^ 2 := by
    have : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos hNk.1 this
  set nontrivial := allNontrivialVertexPaths G.mspDigraph
  set relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
  have hnt_le : nontrivial.length ≤ 2 ^ N := by
    have h := length_allNontrivialVertexPaths_le G.mspDigraph G.mspDigraph_acyclic
    rw [hcardMSP] at h
    exact le_trans h (Nat.sub_le _ _)
  have hrel_le_nt : relevant.length ≤ nontrivial.length := List.length_filter_le _ _
  have hrel_le : relevant.length ≤ 2 ^ N := le_trans hrel_le_nt hnt_le
  have hrel_card_le : relevant.toFinset.card ≤ 2 ^ N :=
    le_trans (List.toFinset_card_le relevant) hrel_le
  have hbound : ∀ p ∈ relevant, p.length ≤ Fintype.card G.MSP := by
    intro p hp
    have hp_nt : p ∈ nontrivial := (List.mem_filter.1 hp).1
    have hp_vp : StDAG.IsVertexPath G.mspDigraph p :=
      ((mem_allNontrivialVertexPaths_iff G.mspDigraph G.mspDigraph_acyclic p).1 hp_nt).1
    have htopo := isTopologicalOrder_dagTopoOrder G.mspDigraph G.mspDigraph_acyclic
    have hnd := nodup_of_isVertexPath htopo hp_vp
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  have hord := sortByLengthUpTo_spec (Fintype.card G.MSP) relevant hbound
  have hrel_ord : ∀ p ∈ sortByLengthUpTo (Fintype.card G.MSP) relevant, G.IsRelevantMSPPath p := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.1 ((hord.1 p).1 hp)).2
  have hloop := G.findAllMinClustersLoop_spec relevant.toFinset
    (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅ (Finset.empty_subset _) hrel_ord
  have hpre : G.precomputeReachTimed.time ≤ 7 * n ^ 2 := G.precomputeReachTimed_time_le
  have hvpaths : (computeAllVertexPathsTimed G.mspDigraph).time ≤ 2 * N * 2 ^ N := by
    have h := computeAllVertexPathsTimed_time_le_two_mul G.mspDigraph G.mspDigraph_acyclic
    rw [hcardMSP] at h
    exact h
  have htime_eq : (G.findAllMinClustersTimed).time =
      G.precomputeReachTimed.time +
      (computeAllVertexPathsTimed G.mspDigraph).time +
      (nontrivial.length + relevant.length) +
      (G.findAllMinClustersLoop relevant.toFinset
        (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅).time := by
    unfold findAllMinClustersTimed
    simp only [TimeM.time_bind, TimeM.time_tick, nontrivial, relevant]
    omega
  rw [htime_eq]
  have ht1 : G.precomputeReachTimed.time ≤ 7 * k * n ^ 2 * 2 ^ N := by
    have ha : 7 * n ^ 2 ≤ 7 * k * n ^ 2 := by
      have : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hNk.1
      linarith
    have hb : 7 * k * n ^ 2 ≤ 7 * k * n ^ 2 * 2 ^ N := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans hpre (le_trans ha hb)
  have ht2 : (computeAllVertexPathsTimed G.mspDigraph).time ≤ 2 * k * n ^ 2 * 2 ^ N := by
    have ha : 2 * N ≤ 2 * (k * n ^ 2) := by omega
    have hb : (2 * N) * 2 ^ N ≤ (2 * (k * n ^ 2)) * 2 ^ N := Nat.mul_le_mul_right _ ha
    calc (computeAllVertexPathsTimed G.mspDigraph).time
        ≤ 2 * N * 2 ^ N := hvpaths
      _ ≤ 2 * (k * n ^ 2) * 2 ^ N := hb
      _ = 2 * k * n ^ 2 * 2 ^ N := by ring
  have ht3 : nontrivial.length + relevant.length ≤ 2 * k * n ^ 2 * 2 ^ N := by
    have ha : nontrivial.length + relevant.length ≤ 2 * 2 ^ N := by omega
    have hb : 2 * 2 ^ N ≤ 2 * (k * n ^ 2) * 2 ^ N := by
      have : 2 ≤ 2 * (k * n ^ 2) := by omega
      exact Nat.mul_le_mul_right _ this
    calc nontrivial.length + relevant.length
        ≤ 2 * 2 ^ N := ha
      _ ≤ 2 * (k * n ^ 2) * 2 ^ N := hb
      _ = 2 * k * n ^ 2 * 2 ^ N := by ring
  have ht4 : (G.findAllMinClustersLoop relevant.toFinset
      (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅).time ≤
      19 * k * n ^ 2 * 2 ^ N := by
    have hlt := hloop.2
    rw [hord.2, Finset.card_empty, Nat.sub_zero] at hlt
    have hmul : relevant.length * (1 + 18 * k * n ^ 2) ≤ 2 ^ N * (1 + 18 * k * n ^ 2) :=
      Nat.mul_le_mul_right _ hrel_le
    have hcomb : 2 ^ N * (1 + 18 * k * n ^ 2) + 2 ^ N = (2 + 18 * k * n ^ 2) * 2 ^ N := by ring
    have hle19 : 2 + 18 * k * n ^ 2 ≤ 19 * k * n ^ 2 := by
      have hn2 : 2 ≤ n := by
        have : ({G.s, G.t} : Finset V).card ≤ n := Finset.card_le_univ _
        rw [Finset.card_pair hst] at this
        exact this
      have h4 : 4 ≤ n ^ 2 := by nlinarith
      have hmul' : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hNk.1
      nlinarith
    calc (G.findAllMinClustersLoop relevant.toFinset
            (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅).time
        ≤ relevant.length * (1 + 18 * k * n ^ 2) + relevant.toFinset.card := hlt
      _ ≤ 2 ^ N * (1 + 18 * k * n ^ 2) + 2 ^ N := Nat.add_le_add hmul hrel_card_le
      _ = (2 + 18 * k * n ^ 2) * 2 ^ N := hcomb
      _ ≤ (19 * k * n ^ 2) * 2 ^ N := Nat.mul_le_mul_right _ hle19
      _ = 19 * k * n ^ 2 * 2 ^ N := by ring
  calc G.precomputeReachTimed.time +
        (computeAllVertexPathsTimed G.mspDigraph).time +
        (nontrivial.length + relevant.length) +
        (G.findAllMinClustersLoop relevant.toFinset
          (sortByLengthUpTo (Fintype.card G.MSP) relevant) ∅).time
      ≤ 7 * k * n ^ 2 * 2 ^ N + 2 * k * n ^ 2 * 2 ^ N +
        2 * k * n ^ 2 * 2 ^ N + 19 * k * n ^ 2 * 2 ^ N := by omega
    _ = 30 * k * n ^ 2 * 2 ^ N := by ring

/-- **Theorem 1 (Big-O form, `thm:complexity`, `main.tex:655-665`)**:
There exists a universal constant `C` such that for every finite nontrivial non-redundant
st-DAG `G`, Algorithm 2 (`FindAllMinClusters`) terminates in at most
`C * k * n² * 2^N` operations. -/
theorem theorem_complexity_bigO.{u} :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : StDAG V),
      G.IsNonRedundant → G.s ≠ G.t →
      (G.findAllMinClustersTimed).time ≤
        C * G.maxSyncpointWidth * (Fintype.card V) ^ 2 * 2 ^ G.mspCount :=
  ⟨30, fun G hnr hst ↦ G.theorem_complexity hnr hst⟩

end StDAG

end Papers.arxiv_2603_26538

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Hodge, Melissa Barrientos Triñanes,
   "City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall", arXiv:2604.08374v1,
   https://arxiv.org/abs/2604.08374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Papers.arxiv_2604_08374.HyperLogLog

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HyperBall Algorithm: Distance-Sum Identity, Ball Invariant, Convergence, and Complexity

This module formalizes the mathematical foundations and algorithmic invariants of HyperBall
(Algorithm 1, `alg:hyperball`, Equations (1)–(3)) from Sections 2.3, 3.3, and 4.3 of Hodge and
Barrientos Triñanes, *City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall*
(`arXiv:2604.08374v1`, `main.tex:95-106, 217-237, 362-466, 785-798`).

## Main definitions

- `Papers.arxiv_2604_08374.sumDist`: total shortest-path distance `∑ u, G.dist v u` from vertex
  `v` (agreeing with `∑_{u ≠ v} d(v, u)` over `v`'s connected component).
- `Papers.arxiv_2604_08374.maxComponentDiam`: maximum finite distance over all reachable vertex
  pairs (equal to `G.diam` when `G` is connected).
- `Papers.arxiv_2604_08374.hyperballStep` and `Papers.arxiv_2604_08374.hyperballState`:
  level-synchronous register-wise max-union propagation (`eq:hll-union`, `main.tex:387-392`).
- `Papers.arxiv_2604_08374.hyperballSumD`, `Papers.arxiv_2604_08374.ConvergedAt`,
  `Papers.arxiv_2604_08374.hyperballRunSteps`, and `Papers.arxiv_2604_08374.hyperballRunSumD`:
  Algorithm 1 distance accumulation (`eq:sumD`, `main.tex:401-404`) and convergence-stopping loop
  (`main.tex:448-463`).
- `Papers.arxiv_2604_08374.hyperballIterWork` and `Papers.arxiv_2604_08374.allPairsBfsWork`:
  operation-count models comparing HyperBall `O(D · |E| · 2 ^ p)` against exact all-pairs BFS
  `O(N · |E|)` (`main.tex:43-44, 98-99, 232-234, 369-371`).

## Main results

- `Papers.arxiv_2604_08374.sum_dist_closedBallFinset_eq_hyperball_sum` and
  `Papers.arxiv_2604_08374.sumDist_eq_hyperball_sum`: Equation (1) (`eq:hbidentity`,
  `main.tex:224-228`), both depth-limited and global (with `Connected` specialization to `G.diam`).
- `Papers.arxiv_2604_08374.hyperballState_eq_sup_closedBallFinset`: core HyperBall invariant —
  after `t` iterations of Equation (2), node `v`'s register array equals the HLL sketch of the
  exact `t`-hop closed ball `G.closedBallFinset v t`.
- `Papers.arxiv_2604_08374.hyperballState_eq_of_ge_maxComponentDiam` and
  `Papers.arxiv_2604_08374.card_activeBallSteps_eq_min`: all balls and registers reach their
  fixed point after `maxComponentDiam G` steps, and the number of steps up to depth limit `d` on
  which at least one ball grows is exactly `min d (maxComponentDiam G)`.
- `Papers.arxiv_2604_08374.hyperballRunSteps_hll_le` and
  `Papers.arxiv_2604_08374.hyperballRunSteps_exact_eq`: under Algorithm 1's literal stopping
  test `max_v (c_t[v] - c_{t-1}[v]) ≤ 0.5`, propagation terminates in at most
  `min d (maxComponentDiam G + 1)` iterations for every deterministic HLL estimator, and in
  exactly `min d (maxComponentDiam G + 1)` iterations under exact cardinalities (with
  `hyperballRunSteps_exact_pathGraph_three` witnessing `D + 1 = 3 > 2 = D` on `pathGraph 3`).
- `Papers.arxiv_2604_08374.hyperballRunSumD_exact_eq_sumDist`: exact distance-sum recovery
  when the cardinality estimator is exact.
- `Papers.arxiv_2604_08374.hyperballTotalWork_le_of_no_isolated`,
  `Papers.arxiv_2604_08374.hyperballTotalWork_lt_allPairsBfsWork`, and
  `Papers.arxiv_2604_08374.hyperballExactWork_depth_proportional`: complexity bounds and exact
  depth-proportional runtime scaling (`main.tex:47-50, 785-798`).
-/

public section

namespace Papers.arxiv_2604_08374

/-! ### Vertex Distance Sums and Component Diameter -/

/-- Total shortest-path distance `∑ u, G.dist v u` from vertex `v` in a finite simple graph `G`
(since `G.dist v v = 0` and `G.dist v u = 0` for unreachable `u`, this coincides with
`∑_{u ≠ v, u ∈ C(v)} d(v, u)` in `main.tex:225`). -/
noncomputable def sumDist {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u : V, G.dist v u

/-- Explicit finite-sum formula for `sumDist`. -/
theorem sumDist_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    sumDist G v = ∑ u : V, G.dist v u := by
  rfl

/-- `sumDist G v` equals the sum over `u ≠ v` (`Finset.univ.erase v`). -/
theorem sumDist_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    sumDist G v = ∑ u ∈ Finset.univ.erase v, G.dist v u := by
  unfold sumDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, zero_add]

/-- Graph isomorphism preserves `sumDist`. -/
theorem sumDist_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    sumDist H (e v) = sumDist G v := by
  unfold sumDist
  symm
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ (e.dist_eq v u).symm

/-- Maximum finite shortest-path distance over all reachable vertex pairs of `G` (equal to
`G.diam` when `G` is connected, and to the maximum component diameter in general). -/
noncomputable def maxComponentDiam {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2

/-- Every pair of vertices has `G.dist u v ≤ maxComponentDiam G`. -/
theorem dist_le_maxComponentDiam {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.dist u v ≤ maxComponentDiam G :=
  Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))

/-- Every reachable pair `(u, v)` has extended distance at most `maxComponentDiam G`. -/
theorem edist_le_maxComponentDiam_of_reachable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (hr : G.Reachable u v) :
    G.edist u v ≤ maxComponentDiam G := by
  rw [← hr.coe_dist_eq_edist]
  exact_mod_cast dist_le_maxComponentDiam G u v

/-- For a connected finite simple graph, `maxComponentDiam G = G.diam`. -/
theorem maxComponentDiam_eq_diam_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    maxComponentDiam G = G.diam := by
  have hed : G.ediam ≤ maxComponentDiam G := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    exact edist_le_maxComponentDiam_of_reachable (hG u v)
  have hfin : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ ?_
    rw [SimpleGraph.diam, SimpleGraph.dist]
    exact ENat.toNat_le_toNat G.edist_le_ediam hfin
  · rw [SimpleGraph.diam]
    have hto := ENat.toNat_le_toNat hed (ENat.natCast_ne_top _)
    simpa only [ENat.toNat_natCast] using hto

/-- If `maxComponentDiam G > 0`, some reachable pair attains distance `maxComponentDiam G`. -/
theorem exists_dist_eq_maxComponentDiam_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpos : 0 < maxComponentDiam G) :
    ∃ u v : V, G.Reachable u v ∧ G.dist u v = maxComponentDiam G := by
  have hne : (Finset.univ : Finset (V × V)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : maxComponentDiam G = 0 := by simp [maxComponentDiam, hemp]
    omega
  obtain ⟨⟨u, v⟩, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun p : V × V ↦ G.dist p.1 p.2)
  have hdist : G.dist u v = maxComponentDiam G := hmax.symm
  have hr : G.Reachable u v := by
    by_contra hnr
    have h0 : G.dist u v = 0 := SimpleGraph.dist_eq_zero_of_not_reachable hnr
    omega
  exact ⟨u, v, hr, hdist⟩

private lemma walk_exists_mid {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (t : ℕ), t ≤ p.length →
      ∃ w : V, (∃ p₁ : G.Walk u w, p₁.length = t) ∧
        (∃ p₂ : G.Walk w v, p₂.length = p.length - t)
  | u, _, .nil, 0, _ => ⟨u, ⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | _, _, .cons hadj q, 0, _ => ⟨_, ⟨.nil, rfl⟩, ⟨.cons hadj q, rfl⟩⟩
  | _, _, .cons hadj q, t + 1, ht => by
    obtain ⟨w, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ :=
      walk_exists_mid q t (by simp only [SimpleGraph.Walk.length_cons] at ht; omega)
    exact ⟨w, ⟨.cons hadj p₁, by simp only [SimpleGraph.Walk.length_cons, hp₁]⟩,
      ⟨p₂, by simp only [SimpleGraph.Walk.length_cons, Nat.add_sub_add_right, hp₂]⟩⟩

/-- For every integer `t` with `1 ≤ t ≤ maxComponentDiam G`, there exist vertices at exact
extended distance `t`. -/
theorem exists_edist_eq_of_le_maxComponentDiam {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht1 : 1 ≤ t) (htD : t ≤ maxComponentDiam G) :
    ∃ u w : V, G.edist u w = t := by
  have hpos : 0 < maxComponentDiam G := by omega
  obtain ⟨u, v, hr, hdist⟩ := exists_dist_eq_maxComponentDiam_of_pos (G := G) hpos
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨w, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := walk_exists_mid p t (by omega)
  have hwu : G.Reachable u w := ⟨p₁⟩
  have hwv : G.Reachable w v := ⟨p₂⟩
  have hle1 : G.dist u w ≤ t := hp₁ ▸ SimpleGraph.dist_le p₁
  have hle2 : G.dist w v ≤ p.length - t := hp₂ ▸ SimpleGraph.dist_le p₂
  have htri : G.dist u v ≤ G.dist u w + G.dist w v := by
    have he := SimpleGraph.edist_triangle (G := G) (u := u) (v := w) (w := v)
    rw [← hr.coe_dist_eq_edist, ← hwu.coe_dist_eq_edist, ← hwv.coe_dist_eq_edist] at he
    exact_mod_cast he
  have hdw : G.dist u w = t := by omega
  exact ⟨u, w, by rw [← hwu.coe_dist_eq_edist, hdw]⟩

/-! ### Equation (1): HyperBall Neighbourhood-Function Identity (`main.tex:224-228`) -/

/-- Depth-limited HyperBall distance-sum identity in `ℕ`: the sum of distances to all vertices
within `d` hops of `v` equals `∑_{t=1}^{d} t · (|B(v, t)| - |B(v, t - 1)|)`. -/
theorem sum_dist_closedBallFinset_eq_hyperball_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (d : ℕ) :
    ∑ u ∈ G.closedBallFinset v d, G.dist v u =
      ∑ t ∈ Finset.Icc 1 d,
        t * ((G.closedBallFinset v t).card - (G.closedBallFinset v (t - 1)).card) := by
  classical
  induction d with
  | zero =>
    simp only [SimpleGraph.closedBallFinset_zero, Finset.sum_singleton, SimpleGraph.dist_self,
      Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
  | succ d ih =>
    rw [SimpleGraph.closedBallFinset_succ,
      Finset.sum_union (G.disjoint_closedBallFinset_sphereFinset_succ v d), ih]
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, add_comm]
    congr 1
    have hsphere : ∑ u ∈ G.sphereFinset v (d + 1), G.dist v u =
        (d + 1) * (G.sphereFinset v (d + 1)).card := by
      have hpt : ∀ u ∈ G.sphereFinset v (d + 1), G.dist v u = d + 1 := by
        intro u hu
        have hed : G.edist v u = (d + 1 : ℕ) := SimpleGraph.mem_sphereFinset.mp hu
        have hr : G.Reachable v u := SimpleGraph.reachable_of_edist_ne_top (by rw [hed]; simp)
        have hcoe : (G.dist v u : ℕ∞) = (d + 1 : ℕ) := by rw [hr.coe_dist_eq_edist, hed]
        exact Nat.cast_injective hcoe
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsphere, SimpleGraph.card_closedBallFinset_succ, Nat.add_sub_cancel_left]

/-- Depth-limited HyperBall distance-sum identity in `ℝ` (`main.tex:224-228, 401-404`). -/
theorem sum_dist_closedBallFinset_eq_hyperball_sum_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (d : ℕ) :
    (∑ u ∈ G.closedBallFinset v d, (G.dist v u : ℝ)) =
      ∑ t ∈ Finset.Icc 1 d,
        (t : ℝ) * (((G.closedBallFinset v t).card : ℝ) -
          ((G.closedBallFinset v (t - 1)).card : ℝ)) := by
  have hnat := sum_dist_closedBallFinset_eq_hyperball_sum G v d
  have hcast : ((∑ u ∈ G.closedBallFinset v d, G.dist v u : ℕ) : ℝ) =
      ((∑ t ∈ Finset.Icc 1 d,
        t * ((G.closedBallFinset v t).card - (G.closedBallFinset v (t - 1)).card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sum, Nat.cast_sum] at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hle : (G.closedBallFinset v (t - 1)).card ≤ (G.closedBallFinset v t).card :=
    SimpleGraph.card_closedBallFinset_mono (Nat.sub_le t 1)
  rw [Nat.cast_mul, Nat.cast_sub hle]

/-- Equation (1) (`eq:hbidentity`, `main.tex:224-228`) in `ℕ`: for any upper bound `D` on finite
distances from `v` (in particular `D = maxComponentDiam G` or `D = G.diam` when connected),
`sumDist G v = ∑_{t=1}^{D} t · (|B(v, t)| - |B(v, t - 1)|)`. -/
theorem sumDist_eq_hyperball_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {D : ℕ}
    (hD : ∀ u : V, G.Reachable v u → G.dist v u ≤ D) :
    sumDist G v =
      ∑ t ∈ Finset.Icc 1 D,
        t * ((G.closedBallFinset v t).card - (G.closedBallFinset v (t - 1)).card) := by
  rw [← sum_dist_closedBallFinset_eq_hyperball_sum G v D, sumDist]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  by_cases hr : G.Reachable v u
  · exfalso
    apply hu
    rw [SimpleGraph.mem_closedBallFinset, ← hr.coe_dist_eq_edist]
    exact_mod_cast hD u hr
  · exact SimpleGraph.dist_eq_zero_of_not_reachable hr

/-- Equation (1) (`eq:hbidentity`, `main.tex:224-228`) in `ℝ`. -/
theorem sumDist_eq_hyperball_sum_real {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {D : ℕ}
    (hD : ∀ u : V, G.Reachable v u → G.dist v u ≤ D) :
    (sumDist G v : ℝ) =
      ∑ t ∈ Finset.Icc 1 D,
        (t : ℝ) * (((G.closedBallFinset v t).card : ℝ) -
          ((G.closedBallFinset v (t - 1)).card : ℝ)) := by
  have hnat := sumDist_eq_hyperball_sum G v hD
  have hcast : (sumDist G v : ℝ) =
      ((∑ t ∈ Finset.Icc 1 D,
        t * ((G.closedBallFinset v t).card - (G.closedBallFinset v (t - 1)).card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hle : (G.closedBallFinset v (t - 1)).card ≤ (G.closedBallFinset v t).card :=
    SimpleGraph.card_closedBallFinset_mono (Nat.sub_le t 1)
  rw [Nat.cast_mul, Nat.cast_sub hle]

/-- Connected-graph specialization of Equation (1) (`eq:hbidentity`, `main.tex:224-228`) using the
graph diameter `G.diam`. -/
theorem Connected.sumDist_eq_hyperball_sum_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    sumDist G v =
      ∑ t ∈ Finset.Icc 1 G.diam,
        t * ((G.closedBallFinset v t).card - (G.closedBallFinset v (t - 1)).card) := by
  rw [← maxComponentDiam_eq_diam_of_connected hG]
  exact sumDist_eq_hyperball_sum G v fun u _ ↦ dist_le_maxComponentDiam G v u

/-! ### Equation (2): HyperBall Register Propagation and Exact `t`-Hop Ball Invariant -/

/-- One level-synchronous HyperBall register propagation step (`eq:hll-union`, `main.tex:387-392`):
`next[v] = cur[v] ⊔ sup_{w ∈ N(v)} cur[w]`. -/
def hyperballStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (cur : V → HllSketch p) : V → HllSketch p :=
  fun v ↦ cur v ⊔ (G.neighborFinset v).sup cur

/-- Register-wise evaluation of `hyperballStep`, matching Equation (2) verbatim. -/
theorem hyperballStep_reg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (cur : V → HllSketch p) (v : V) (j : Fin (2 ^ p)) :
    (hyperballStep G cur v).reg j =
      max ((cur v).reg j) ((G.neighborFinset v).sup fun w ↦ (cur w).reg j) := by
  simp only [hyperballStep, HllSketch.sup_reg, HllSketch.finset_sup_reg]

/-- Iterated HyperBall state after `t` propagation rounds starting from initial vertex sketches
`init` (Algorithm 1, `main.tex:444-463`). -/
def hyperballState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (init : V → HllSketch p) : ℕ → V → HllSketch p
  | 0 => init
  | t + 1 => hyperballStep G (hyperballState G init t)

/-- At `t = 0`, `hyperballState` equals `init`. -/
@[simp] theorem hyperballState_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) :
    hyperballState G init 0 = init := by
  rfl

/-- Successor recurrence for `hyperballState`. -/
@[simp] theorem hyperballState_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) (t : ℕ) :
    hyperballState G init (t + 1) = hyperballStep G (hyperballState G init t) := by
  rfl

/-- One-step ball expansion identity: the `(t + 1)`-hop closed ball around `v` is the union of the
`t`-hop closed ball around `v` and the `t`-hop closed balls around all neighbours of `v`. -/
theorem closedBallFinset_succ_eq_union_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (t : ℕ) :
    G.closedBallFinset v (t + 1) =
      G.closedBallFinset v t ∪ (G.neighborFinset v).biUnion fun w ↦ G.closedBallFinset w t := by
  ext u
  simp only [SimpleGraph.mem_closedBallFinset, Finset.mem_union, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  constructor
  · intro hle
    by_cases ht : G.edist v u ≤ t
    · exact Or.inl ht
    · right
      have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (t + 1)) hle
      have hr : G.Reachable v u := SimpleGraph.reachable_of_edist_ne_top hne
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hdist_le : G.dist v u ≤ t + 1 := by
        rw [← hr.coe_dist_eq_edist] at hle
        exact_mod_cast hle
      have hdist_gt : t < G.dist v u := by
        by_contra hle'
        apply ht
        rw [← hr.coe_dist_eq_edist]
        exact_mod_cast (by omega : G.dist v u ≤ t)
      cases p with
      | nil =>
        simp only [SimpleGraph.dist_self] at hdist_gt
        omega
      | @cons _ w _ hadj q =>
        refine ⟨w, hadj, ?_⟩
        have hqlen : q.length ≤ t := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
        have hw : G.edist w u ≤ q.length := SimpleGraph.edist_le q
        exact hw.trans (by exact_mod_cast hqlen)
  · rintro (ht | ⟨w, hadj, hwu⟩)
    · exact ht.trans (by exact_mod_cast Nat.le_succ t)
    · have hvw : G.edist v w ≤ 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      calc
        G.edist v u ≤ G.edist v w + G.edist w u := SimpleGraph.edist_triangle
        _ ≤ 1 + (t : ℕ∞) := add_le_add hvw hwu
        _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

/-- Core HyperBall invariant (`main.tex:220-222, 384-395`): after `t` propagation iterations of
Equation (2), every node `v`'s HLL counter equals the register-wise union of initial sketches over
the exact `t`-hop closed ball `G.closedBallFinset v t`. -/
theorem hyperballState_eq_sup_closedBallFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) (t : ℕ) (v : V) :
    hyperballState G init t v = (G.closedBallFinset v t).sup init := by
  classical
  induction t generalizing v with
  | zero =>
    simp only [hyperballState_zero, SimpleGraph.closedBallFinset_zero, Finset.sup_singleton]
  | succ t ih =>
    rw [hyperballState_succ, hyperballStep, ih v]
    have hsup : (G.neighborFinset v).sup (hyperballState G init t) =
        (G.neighborFinset v).sup fun w ↦ (G.closedBallFinset w t).sup init :=
      Finset.sup_congr rfl fun w _ ↦ ih w
    rw [hsup, ← Finset.sup_biUnion, ← Finset.sup_union,
      ← closedBallFinset_succ_eq_union_neighbors G v t]

/-- Register-level form of the HyperBall invariant. -/
theorem hyperballState_reg_eq_sup {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) (t : ℕ) (v : V) (j : Fin (2 ^ p)) :
    (hyperballState G init t v).reg j =
      (G.closedBallFinset v t).sup fun u ↦ (init u).reg j := by
  rw [hyperballState_eq_sup_closedBallFinset, HllSketch.finset_sup_reg]

/-- HyperBall register states are monotone in iteration count `t`. -/
theorem hyperballState_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (init : V → HllSketch p) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (v : V) :
    hyperballState G init t₁ v ≤ hyperballState G init t₂ v := by
  rw [hyperballState_eq_sup_closedBallFinset, hyperballState_eq_sup_closedBallFinset]
  exact Finset.sup_mono (SimpleGraph.closedBallFinset_mono ht)

/-- Every closed ball stabilizes once `t ≥ maxComponentDiam G`. -/
theorem closedBallFinset_eq_of_ge_maxComponentDiam {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) {t : ℕ} (ht : maxComponentDiam G ≤ t) :
    G.closedBallFinset v t = G.closedBallFinset v (maxComponentDiam G) := by
  apply Finset.Subset.antisymm
  · intro u hu
    rw [SimpleGraph.mem_closedBallFinset] at hu ⊢
    have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hu
    exact edist_le_maxComponentDiam_of_reachable (SimpleGraph.reachable_of_edist_ne_top hne)
  · exact SimpleGraph.closedBallFinset_mono ht

/-- Every node's HyperBall HLL register array reaches its fixed point by iteration
`maxComponentDiam G` (`main.tex:411-415`). -/
theorem hyperballState_eq_of_ge_maxComponentDiam {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) (v : V) {t : ℕ}
    (ht : maxComponentDiam G ≤ t) :
    hyperballState G init t v = hyperballState G init (maxComponentDiam G) v := by
  rw [hyperballState_eq_sup_closedBallFinset, hyperballState_eq_sup_closedBallFinset,
    closedBallFinset_eq_of_ge_maxComponentDiam G v ht]

/-- Exact active ball-expansion step count (`main.tex:101-102, 785-786`): among iterations
`t ∈ {1, ..., d}`, the number of iterations on which at least one vertex discovers a strictly
larger closed ball is literally `min d (maxComponentDiam G)`. -/
theorem card_activeBallSteps_eq_min {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    by
      classical
      exact ((Finset.Icc 1 d).filter fun t ↦
        ∃ v : V, (G.closedBallFinset v (t - 1)).card < (G.closedBallFinset v t).card).card =
          min d (maxComponentDiam G) := by
  classical
  have hfilt : ((Finset.Icc 1 d).filter fun t ↦
      ∃ v : V, (G.closedBallFinset v (t - 1)).card < (G.closedBallFinset v t).card) =
      Finset.Icc 1 (min d (maxComponentDiam G)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨ht1, htd⟩, v, hlt⟩
      refine ⟨ht1, htd, ?_⟩
      by_contra hgt
      have hge : maxComponentDiam G ≤ t - 1 := by omega
      have h1 := closedBallFinset_eq_of_ge_maxComponentDiam G v hge
      have h2 := closedBallFinset_eq_of_ge_maxComponentDiam G v (by omega : maxComponentDiam G ≤ t)
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨ht1, htd, htD⟩
      refine ⟨⟨ht1, htd⟩, ?_⟩
      obtain ⟨u, w, hed⟩ := exists_edist_eq_of_le_maxComponentDiam ht1 htD
      refine ⟨u, ?_⟩
      have hsub : G.closedBallFinset u (t - 1) ⊂ G.closedBallFinset u t := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨SimpleGraph.closedBallFinset_mono (Nat.sub_le t 1), fun heq ↦ ?_⟩
        have hmem : w ∈ G.closedBallFinset u t := by
          rw [SimpleGraph.mem_closedBallFinset, hed]
        rw [← heq, SimpleGraph.mem_closedBallFinset, hed] at hmem
        have hle : t ≤ t - 1 := Nat.cast_le.mp hmem
        omega
      exact Finset.card_lt_card hsub
  rw [hfilt, Nat.card_Icc]
  omega

/-! ### Equation (3) & Algorithm 1 (`alg:hyperball`, `main.tex:401-466`) -/

/-- Accumulated HyperBall distance sum over `T` iterations from a cardinality estimate sequence
`c : ℕ → V → ℝ` (`eq:sumD`, `main.tex:401-404, 457-458`). -/
def hyperballSumD {V : Type*} (c : ℕ → V → ℝ) (T : ℕ) (v : V) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (t : ℝ) * (c t v - c (t - 1) v)

/-- Algorithm 1 convergence-stopping condition at iteration `t` (`main.tex:412-413, 459`): no
vertex's cardinality estimate increases by more than `0.5`. -/
def ConvergedAt {V : Type*} (c : ℕ → V → ℝ) (t : ℕ) : Prop :=
  ∀ v : V, c t v - c (t - 1) v ≤ (1 / 2 : ℝ)

/-- Number of iterations executed by Algorithm 1 up to depth limit `maxSteps`, stopping at the
first iteration `t ∈ {1, ..., maxSteps}` satisfying `ConvergedAt c t` (`main.tex:448-463`). -/
noncomputable def hyperballRunSteps {V : Type*} (c : ℕ → V → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => by
    classical
    let prev := hyperballRunSteps c k
    exact if prev < k then prev
      else if 1 ≤ k ∧ ConvergedAt c k then k
      else k + 1

/-- Accumulated distance sum returned by Algorithm 1 with depth limit `maxSteps`. -/
noncomputable def hyperballRunSumD {V : Type*} (c : ℕ → V → ℝ) (maxSteps : ℕ) (v : V) : ℝ :=
  hyperballSumD c (hyperballRunSteps c maxSteps) v

/-- `hyperballRunSteps` never exceeds the depth limit `d`. -/
theorem hyperballRunSteps_le {V : Type*} (c : ℕ → V → ℝ) (d : ℕ) :
    hyperballRunSteps c d ≤ d := by
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    unfold hyperballRunSteps
    dsimp only
    split_ifs <;> omega

/-- If `ConvergedAt c t` holds for some `1 ≤ t ≤ d`, then Algorithm 1 stops at or before step
`t`. -/
theorem hyperballRunSteps_le_of_convergedAt {V : Type*} {c : ℕ → V → ℝ} {t d : ℕ}
    (ht1 : 1 ≤ t) (htd : t ≤ d) (hconv : ConvergedAt c t) :
    hyperballRunSteps c d ≤ t := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases htk : t ≤ k
    · have ihk := ih htk
      unfold hyperballRunSteps
      dsimp only
      split_ifs with hlt hcond
      · exact ihk
      · have heq : hyperballRunSteps c k = k := by
          have := hyperballRunSteps_le c k
          omega
        omega
      · exfalso
        have heq : hyperballRunSteps c k = k := by
          have := hyperballRunSteps_le c k
          omega
        have htk_eq : t = k := by omega
        subst htk_eq
        exact hcond ⟨ht1, hconv⟩
    · have hteq : t = k + 1 := by omega
      rw [hteq]
      exact hyperballRunSteps_le c (k + 1)

/-- If `ConvergedAt c t` fails for all `1 ≤ t < d`, then Algorithm 1 executes all `d` steps. -/
theorem hyperballRunSteps_eq_of_not_convergedAt {V : Type*} {c : ℕ → V → ℝ} {d : ℕ}
    (hnot : ∀ t : ℕ, 1 ≤ t → t < d → ¬ ConvergedAt c t) :
    hyperballRunSteps c d = d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have ihk : hyperballRunSteps c k = k := ih fun t ht1 htk ↦ hnot t ht1 (by omega)
    unfold hyperballRunSteps
    dsimp only
    rw [ihk]
    split_ifs with hlt hcond
    · omega
    · exact absurd hcond.2 (hnot k hcond.1 (by omega))
    · rfl

/-- For any deterministic estimator `est : HllSketch p → ℝ` and any initialization `init`,
Algorithm 1's convergence condition holds at every iteration `t > maxComponentDiam G`. -/
theorem convergedAt_hll_of_gt_maxComponentDiam {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p) (est : HllSketch p → ℝ) {t : ℕ}
    (ht : maxComponentDiam G < t) :
    ConvergedAt (fun k v ↦ est (hyperballState G init k v)) t := by
  intro v
  dsimp only
  have h1 : hyperballState G init t v = hyperballState G init (maxComponentDiam G) v :=
    hyperballState_eq_of_ge_maxComponentDiam G init v (by omega)
  have h2 : hyperballState G init (t - 1) v = hyperballState G init (maxComponentDiam G) v :=
    hyperballState_eq_of_ge_maxComponentDiam G init v (by omega)
  rw [h1, h2, sub_self]
  norm_num

/-- Universal termination bound for Algorithm 1 (`main.tex:411-421`): for any HLL precision `p`,
initialization `init`, deterministic estimator `est`, and depth limit `d`, Algorithm 1 executes at
most `min d (maxComponentDiam G + 1)` iterations. -/
theorem hyperballRunSteps_hll_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (init : V → HllSketch p) (est : HllSketch p → ℝ) (d : ℕ) :
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d ≤
      min d (maxComponentDiam G + 1) := by
  rw [le_min_iff]
  refine ⟨hyperballRunSteps_le _ d, ?_⟩
  by_cases hd : maxComponentDiam G + 1 ≤ d
  · exact hyperballRunSteps_le_of_convergedAt (by omega) hd
      (convergedAt_hll_of_gt_maxComponentDiam G init est (by omega))
  · exact (hyperballRunSteps_le _ d).trans (by omega)

/-- Exact neighbourhood cardinality oracle `|B(v, t)|` in `ℝ`. -/
noncomputable def exactCard {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ) (v : V) : ℝ :=
  ((G.closedBallFinset v t).card : ℝ)

/-- Under the exact neighbourhood cardinality oracle, `ConvergedAt (exactCard G) t` holds iff
`t > maxComponentDiam G` (for `t ≥ 1`). -/
theorem convergedAt_exactCard_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (ht1 : 1 ≤ t) :
    ConvergedAt (exactCard G) t ↔ maxComponentDiam G < t := by
  constructor
  · intro hconv
    by_contra hle
    have htD : t ≤ maxComponentDiam G := by omega
    obtain ⟨u, w, hed⟩ := exists_edist_eq_of_le_maxComponentDiam ht1 htD
    have hsub : G.closedBallFinset u (t - 1) ⊂ G.closedBallFinset u t := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨SimpleGraph.closedBallFinset_mono (Nat.sub_le t 1), fun heq ↦ ?_⟩
      have hmem : w ∈ G.closedBallFinset u t := by
        rw [SimpleGraph.mem_closedBallFinset, hed]
      rw [← heq, SimpleGraph.mem_closedBallFinset, hed] at hmem
      have h1 : t ≤ t - 1 := Nat.cast_le.mp hmem
      omega
    have hlt : (G.closedBallFinset u (t - 1)).card + 1 ≤ (G.closedBallFinset u t).card :=
      Finset.card_lt_card hsub
    have hltR : ((G.closedBallFinset u (t - 1)).card : ℝ) + 1 ≤
        ((G.closedBallFinset u t).card : ℝ) := by
      exact_mod_cast hlt
    have hu := hconv u
    unfold exactCard at hu
    linarith
  · intro ht v
    unfold exactCard
    rw [closedBallFinset_eq_of_ge_maxComponentDiam G v (by omega : maxComponentDiam G ≤ t),
      closedBallFinset_eq_of_ge_maxComponentDiam G v (by omega : maxComponentDiam G ≤ t - 1),
      sub_self]
    norm_num

/-- Exact iteration count of Algorithm 1 under exact neighbourhood cardinalities: for every depth
limit `d : ℕ`, Algorithm 1 executes literally `min d (maxComponentDiam G + 1)` iterations. -/
theorem hyperballRunSteps_exact_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    hyperballRunSteps (exactCard G) d = min d (maxComponentDiam G + 1) := by
  by_cases hd : d ≤ maxComponentDiam G + 1
  · rw [min_eq_left hd]
    refine hyperballRunSteps_eq_of_not_convergedAt fun t ht1 htd ↦ ?_
    rw [convergedAt_exactCard_iff G ht1]
    omega
  · rw [min_eq_right (by omega)]
    apply le_antisymm
    · exact hyperballRunSteps_le_of_convergedAt (by omega) (by omega)
        ((convergedAt_exactCard_iff G (by omega)).mpr (by omega))
    · have hbase : hyperballRunSteps (exactCard G) (maxComponentDiam G + 1) =
          maxComponentDiam G + 1 := by
        refine hyperballRunSteps_eq_of_not_convergedAt fun t ht1 htd ↦ ?_
        rw [convergedAt_exactCard_iff G ht1]
        omega
      have hmono : ∀ m, maxComponentDiam G + 1 ≤ m →
          maxComponentDiam G + 1 ≤ hyperballRunSteps (exactCard G) m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : maxComponentDiam G + 1 ≤ k
          · have ihk := ih hk
            unfold hyperballRunSteps
            dsimp only
            split_ifs <;> omega
          · have hkeq : k + 1 = maxComponentDiam G + 1 := by omega
            rw [hkeq, hbase]
      exact hmono d (by omega)

/-- Exact depth-limited distance-sum recovery by Algorithm 1 under exact cardinalities. -/
theorem hyperballRunSumD_exact_eq_closedBall {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) (v : V) :
    hyperballRunSumD (exactCard G) d v = ∑ u ∈ G.closedBallFinset v d, (G.dist v u : ℝ) := by
  unfold hyperballRunSumD hyperballSumD
  rw [hyperballRunSteps_exact_eq]
  simp only [exactCard]
  rw [← sum_dist_closedBallFinset_eq_hyperball_sum_real]
  by_cases hd : d ≤ maxComponentDiam G + 1
  · rw [min_eq_left hd]
  · rw [min_eq_right (by omega),
      closedBallFinset_eq_of_ge_maxComponentDiam G v (by omega : maxComponentDiam G ≤ d),
      closedBallFinset_eq_of_ge_maxComponentDiam G v
        (by omega : maxComponentDiam G ≤ maxComponentDiam G + 1)]

/-- Exact full distance-sum recovery by Algorithm 1 whenever `d ≥ maxComponentDiam G`: the
convergence-detection step at `t = D + 1` adds `(D + 1) · 0 = 0`, returning `sumDist G v`. -/
theorem hyperballRunSumD_exact_eq_sumDist {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : maxComponentDiam G ≤ d) (v : V) :
    hyperballRunSumD (exactCard G) d v = (sumDist G v : ℝ) := by
  rw [hyperballRunSumD_exact_eq_closedBall,
    closedBallFinset_eq_of_ge_maxComponentDiam G v hd,
    sum_dist_closedBallFinset_eq_hyperball_sum_real,
    ← sumDist_eq_hyperball_sum_real G v fun u _ ↦ dist_le_maxComponentDiam G v u]

/-- Concrete witness for the Algorithm 1 stopping-criterion off-by-one note (`main.tex:412-414,
459`): on the 3-vertex path graph `pathGraph 3` (diameter `D = 2`), Algorithm 1 under exact
cardinalities executes `3 = D + 1 > D` iterations to detect convergence, while recovering exact
distance sums. -/
theorem hyperballRunSteps_exact_pathGraph_three :
    maxComponentDiam (SimpleGraph.pathGraph 3) = 2 ∧
      hyperballRunSteps (exactCard (SimpleGraph.pathGraph 3)) 3 = 3 ∧
      hyperballRunSumD (exactCard (SimpleGraph.pathGraph 3)) 3 ⟨0, by omega⟩ = 3 ∧
      hyperballRunSumD (exactCard (SimpleGraph.pathGraph 3)) 3 ⟨1, by omega⟩ = 2 := by
  have hdist : ∀ i j : Fin 3, (SimpleGraph.pathGraph 3).dist i j =
      if i.val ≤ j.val then j.val - i.val else i.val - j.val := by
    intro i j
    rw [SimpleGraph.dist_pathGraph]
    split_ifs <;> omega
  have hD : maxComponentDiam (SimpleGraph.pathGraph 3) = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun p _ ↦ ?_
      rw [hdist]
      split_ifs <;> omega
    · have h02 : (SimpleGraph.pathGraph 3).dist ⟨0, by omega⟩ ⟨2, by omega⟩ = 2 := by
        rw [hdist]
        simp
      rw [← h02]
      exact dist_le_maxComponentDiam (SimpleGraph.pathGraph 3) ⟨0, by omega⟩ ⟨2, by omega⟩
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hyperballRunSteps_exact_eq, hD]
    norm_num
  · rw [hyperballRunSumD_exact_eq_sumDist _ (by omega), sumDist]
    simp only [Fin.sum_univ_three, hdist]
    norm_num
  · rw [hyperballRunSumD_exact_eq_sumDist _ (by omega), sumDist]
    simp only [Fin.sum_univ_three, hdist]
    norm_num

/-! ### Operation-Count and Complexity Bounds (`main.tex:43-44, 232-234, 369-371, 785-798`) -/

/-- Register operations performed in a single level-synchronous HyperBall iteration at precision `p`
(`m = 2 ^ p` registers per vertex and per directed edge, `main.tex:232-234, 369-371`). -/
def hyperballIterWork {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) : ℕ :=
  (Fintype.card V + 2 * G.edgeFinset.card) * 2 ^ p

/-- On any nonempty graph, each HyperBall iteration performs strictly positive register work. -/
theorem hyperballIterWork_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) :
    0 < hyperballIterWork G p := by
  unfold hyperballIterWork
  exact Nat.mul_pos (by have := Fintype.card_pos (α := V); omega) (Nat.two_pow_pos p)

/-- Operation count of exact all-pairs BFS across all `N = |V|` source vertices (`O(N · (N + |E|))`,
`main.tex:79, 177`). -/
def allPairsBfsWork {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card V * (Fintype.card V + 2 * G.edgeFinset.card)

/-- Total HyperBall register-operation bound over at most `min d (maxComponentDiam G + 1)`
iterations. -/
theorem hyperballTotalWork_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (init : V → HllSketch p) (est : HllSketch p → ℝ) (d : ℕ) :
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p ≤
      min d (maxComponentDiam G + 1) * (Fintype.card V + 2 * G.edgeFinset.card) * 2 ^ p := by
  have hsteps := hyperballRunSteps_hll_le G init est d
  calc
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p
        ≤ min d (maxComponentDiam G + 1) * hyperballIterWork G p :=
      Nat.mul_le_mul_right _ hsteps
    _ = min d (maxComponentDiam G + 1) * (Fintype.card V + 2 * G.edgeFinset.card) * 2 ^ p := by
      unfold hyperballIterWork
      ring

/-- Edge-dominated `O(min(d, D + 1) · |E| · 2 ^ p)` complexity bound (`main.tex:44, 99, 234, 370`):
on any graph with no isolated vertices (`∀ v, 0 < G.degree v`), total HyperBall work is bounded by
`4 · min(d, D + 1) · |E| · 2 ^ p`. -/
theorem hyperballTotalWork_le_of_no_isolated {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v) {p : ℕ} (init : V → HllSketch p)
    (est : HllSketch p → ℝ) (d : ℕ) :
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p ≤
      4 * min d (maxComponentDiam G + 1) * G.edgeFinset.card * 2 ^ p := by
  have hcard : Fintype.card V ≤ 2 * G.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc
      Fintype.card V = ∑ _v : V, 1 := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hnoiso v
  have hbase := hyperballTotalWork_le G init est d
  calc
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p
        ≤ min d (maxComponentDiam G + 1) * (Fintype.card V + 2 * G.edgeFinset.card) * 2 ^ p :=
      hbase
    _ ≤ min d (maxComponentDiam G + 1) * (2 * G.edgeFinset.card + 2 * G.edgeFinset.card) *
        2 ^ p := by
      gcongr
    _ = 4 * min d (maxComponentDiam G + 1) * G.edgeFinset.card * 2 ^ p := by ring

/-- Strict speedup criterion over exact all-pairs BFS (`main.tex:43-44, 98-99`): whenever
`min d (D + 1) · 2 ^ p < |V|` on a nonempty graph, HyperBall performs strictly fewer operations
than exact all-pairs BFS. -/
theorem hyperballTotalWork_lt_allPairsBfsWork {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (init : V → HllSketch p)
    (est : HllSketch p → ℝ) (d : ℕ)
    (hlt : min d (maxComponentDiam G + 1) * 2 ^ p < Fintype.card V) :
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p <
      allPairsBfsWork G := by
  have hpos : 0 < Fintype.card V + 2 * G.edgeFinset.card := by
    have := Fintype.card_pos (α := V)
    omega
  calc
    hyperballRunSteps (fun k v ↦ est (hyperballState G init k v)) d * hyperballIterWork G p
        ≤ min d (maxComponentDiam G + 1) * (Fintype.card V + 2 * G.edgeFinset.card) * 2 ^ p :=
      hyperballTotalWork_le G init est d
    _ = (min d (maxComponentDiam G + 1) * 2 ^ p) * (Fintype.card V + 2 * G.edgeFinset.card) := by
      ring
    _ < Fintype.card V * (Fintype.card V + 2 * G.edgeFinset.card) :=
      Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = allPairsBfsWork G := rfl

/-- Exact depth-proportional work scaling (`main.tex:47-50, 785-798, 1000-1002`): for any two
depth limits `d₁, d₂ ≤ maxComponentDiam G`, exact-cardinality HyperBall work scales strictly
linearly with the depth limit (`d₁ · work(d₂) = d₂ · work(d₁)`). -/
theorem hyperballExactWork_depth_proportional {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ maxComponentDiam G)
    (hd₂ : d₂ ≤ maxComponentDiam G) :
    d₁ * (hyperballRunSteps (exactCard G) d₂ * hyperballIterWork G p) =
      d₂ * (hyperballRunSteps (exactCard G) d₁ * hyperballIterWork G p) := by
  rw [hyperballRunSteps_exact_eq, hyperballRunSteps_exact_eq,
    min_eq_left (by omega : d₁ ≤ maxComponentDiam G + 1),
    min_eq_left (by omega : d₂ ≤ maxComponentDiam G + 1)]
  ring

end Papers.arxiv_2604_08374

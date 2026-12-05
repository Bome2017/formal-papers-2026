module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.BunemanTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2609_19372.Defs

import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Buneman Four-Point Rank Criterion, Cycle Graphs, and Complete Bipartite Graphs

This module formalizes Buneman's four-point characterization of phylogenetic rank at most `1` (and
equal to `1`), the general pair-partition four-point lower bound, the exact phylogenetic rank
$\lceil n / 2 \rceil$ and minimal consecutive path-map embeddings of $C_n$ ($n \ge 4$), and the
exact phylogenetic rank $2$ and minimal two-star embeddings of $K_{n,m}$ ($n, m \ge 2$) from
Section 3.1 of `arXiv:2609.19372v1` under standard Lean axioms.

## Main declarations

- `metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition`,
  `metricPhylogeneticRank_eq_one_iff_satisfiesFourPointCondition`,
  `phylogeneticRank_le_one_iff_satisfiesFourPointCondition`,
  `phylogeneticRank_eq_one_iff_satisfiesFourPointCondition`: Buneman four-point rank criterion.
- `le_metricPhylogeneticRank_of_fourPoint_violation`,
  `le_phylogeneticRank_of_fourPoint_violation`: general pair-family four-point lower bound.
- `connected_cycleGraph`, `dist_cycleGraph`, `cycleConsecutiveVertex`,
  `cycleConsecutiveTreeEmbedding`, `phylogeneticRank_cycleGraph`,
  `cycleConsecutiveTreeEmbedding_attainsRank`, `cycleConsecutiveTreeEmbedding_isMinimal`:
  cycle-graph distances, minimal consecutive path-map embeddings, and rank `(n + 1) / 2` (`n ≥ 4`).
- `connected_completeBipartiteGraph`, `completeBipartiteTreeEmbedding`,
  `phylogeneticRank_completeBipartiteGraph`, `phylogeneticRank_completeBipartiteGraph_fin`,
  `completeBipartiteTreeEmbedding_attainsRank`, `completeBipartiteTreeEmbedding_isMinimal`:
  two-star embeddings and rank `2` of $K_{n,m}$ ($n, m \ge 2$).

## Source correspondence

- `examples.tex` (`arXiv:2609.19372v1`, lines 10–96 and 278–294):
  - Proposition 3.1 (L10–19): four-point rank-`≤ 1` / `= 1`.
  - Pair-partition four-point lower bound (L91–95): `le_phylogeneticRank_of_fourPoint_violation`.
  - Proposition 3.2 (L24–72): `cycleConsecutiveTreeEmbedding`, `phylogeneticRank_cycleGraph`, and
    minimality.
  - Proposition 3.5 (L278–294): `completeBipartiteTreeEmbedding` and
    `phylogeneticRank_completeBipartiteGraph` / `phylogeneticRank_completeBipartiteGraph_fin`.

## Formalization notes

- Statement note on Proposition 3.1 (`examples.tex`, lines 10–19): under Definition 2.2
  ($k \in \mathbb{Z}_{\ge 0}$), $\mathrm{metricPhylogeneticRank}\, X \le 1$ iff $X$ satisfies
  Buneman's four-point condition, while exact rank $1$ holds under `[Nontrivial X]`.
-/

public section

namespace Papers.arxiv_2609_19372

open SimpleGraph

/-! ### 1. Buneman's Four-Point Criterion and Pair-Partition Lower Bound -/

section FourPointCriterion

/-- A finite pseudometric space `X` has phylogenetic rank `0` iff all distances vanish. -/
theorem metricPhylogeneticRank_eq_zero_iff_forall_dist_eq_zero {X : Type*} [PseudoMetricSpace X]
    [Finite X] : metricPhylogeneticRank X = 0 ↔ ∀ x y : X, dist x y = 0 := by
  refine ⟨fun h0 x y ↦ ?_, fun h0 ↦ Nat.eq_zero_of_le_zero
    (metricPhylogeneticRank_le_of_nonempty ⟨MetricTreeEmbedding.zeroOfDistEqZero h0⟩)⟩
  obtain ⟨ι⟩ := h0 ▸ exists_metricTreeEmbedding_rank X
  exact (ι.dist_apply x y).symm.trans (by simp [dist_pi_def])

/-- A finite metric space `X` has phylogenetic rank `0` if and only if `Subsingleton X`. -/
@[simp, grind =] theorem metricPhylogeneticRank_eq_zero_iff (X : Type*) [MetricSpace X] [Finite X] :
    metricPhylogeneticRank X = 0 ↔ Subsingleton X := by
  rw [metricPhylogeneticRank_eq_zero_iff_forall_dist_eq_zero]
  exact ⟨fun h ↦ ⟨fun x y ↦ dist_eq_zero.mp (h x y)⟩, fun hsub x y ↦ by simp [hsub.elim x y]⟩

/-- A finite metric space `X` has phylogenetic rank at least `1` if and only if `Nontrivial X`. -/
@[simp, grind =] theorem one_le_metricPhylogeneticRank_iff (X : Type*) [MetricSpace X] [Finite X] :
    1 ≤ metricPhylogeneticRank X ↔ Nontrivial X := by
  rw [Nat.one_le_iff_ne_zero, Ne, metricPhylogeneticRank_eq_zero_iff,
    not_subsingleton_iff_nontrivial]

/-- A finite pseudometric space `X` has phylogenetic rank at most `1` iff it satisfies Buneman's
four-point condition (`Metric.SatisfiesFourPointCondition X`). -/
theorem metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition {X : Type*}
    [PseudoMetricSpace X] [Finite X] :
    metricPhylogeneticRank X ≤ 1 ↔ Metric.SatisfiesFourPointCondition X := by
  refine ⟨fun hle ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨ι⟩ := exists_metricTreeEmbedding_rank X
    rcases (by omega : metricPhylogeneticRank X = 0 ∨ metricPhylogeneticRank X = 1) with h0 | h1
    · have hd0 := metricPhylogeneticRank_eq_zero_iff_forall_dist_eq_zero.mp h0
      exact Metric.satisfiesFourPointCondition_iff.mpr fun s t u v ↦ by simp [hd0]
    · let i₀ : Fin (metricPhylogeneticRank X) := ⟨0, by omega⟩
      have hf : Isometry (fun x : X ↦ ι x i₀) := Isometry.of_dist_eq fun x y ↦
        le_antisymm (ι.dist_coord_le i₀ x y) ((ι.dist_apply x y).symm ▸
          (dist_pi_le_iff dist_nonneg).mpr fun j ↦ by rw [show j = i₀ from Fin.ext (by omega)])
      exact Metric.Isometry.satisfiesFourPointCondition
        (Metric.IsRealTree.satisfiesFourPointCondition (ι.tree i₀).Point) hf
  · obtain ⟨nV, nE, Γ, hΓ, f, hf⟩ :=
      Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry.mp hX
    have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    exact metricPhylogeneticRank_le_of_nonempty
      ⟨MetricTreeEmbedding.ofCoordMaps 1 (fun _ ↦ ⟨nV, nE, Γ, hΓ⟩) (fun _ x ↦ f x)
        (fun _ x y ↦ (hf.dist_eq x y).le) (fun x y _ ↦ ⟨0, (hf.dist_eq x y).ge⟩)⟩

/-- A nontrivial finite metric space `X` has phylogenetic rank `1` iff it satisfies Buneman's
four-point condition (`Metric.SatisfiesFourPointCondition X`). -/
theorem metricPhylogeneticRank_eq_one_iff_satisfiesFourPointCondition {X : Type*}
    [MetricSpace X] [Finite X] [Nontrivial X] :
    metricPhylogeneticRank X = 1 ↔ Metric.SatisfiesFourPointCondition X := by
  have h1 : 1 ≤ metricPhylogeneticRank X := (one_le_metricPhylogeneticRank_iff X).mpr inferInstance
  rw [← metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition]; omega

/-- On a connected graph `G`, `Metric.SatisfiesFourPointCondition` on `hG.metricSpace` is
equivalent to the `ℕ`-valued four-point inequality on `G.dist`. -/
theorem satisfiesFourPointCondition_graph_iff {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    @Metric.SatisfiesFourPointCondition V hG.metricSpace.toPseudoMetricSpace ↔ ∀ s t u v : V,
      G.dist s t + G.dist u v ≤ max (G.dist s u + G.dist t v) (G.dist s v + G.dist u t) := by
  let _ : MetricSpace V := hG.metricSpace
  rw [Metric.satisfiesFourPointCondition_iff]; refine forall₄_congr fun s t u v ↦ ?_
  change ((G.dist s t : ℝ) + (G.dist u v : ℝ) ≤
    max ((G.dist s u : ℝ) + (G.dist t v : ℝ)) ((G.dist s v : ℝ) + (G.dist u t : ℝ))) ↔ _
  norm_cast

/-- A finite connected graph `G` has phylogenetic rank `≤ 1` iff its shortest-walk metric satisfies
Buneman's four-point condition. -/
theorem phylogeneticRank_le_one_iff_satisfiesFourPointCondition {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG ≤ 1 ↔
      @Metric.SatisfiesFourPointCondition V hG.metricSpace.toPseudoMetricSpace := by
  rw [phylogeneticRank_def]
  exact @metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition V
    hG.metricSpace.toPseudoMetricSpace _

/-- A finite connected graph `G` on `[Nontrivial V]` has phylogenetic rank `1` iff its
shortest-walk metric satisfies Buneman's four-point condition. -/
theorem phylogeneticRank_eq_one_iff_satisfiesFourPointCondition {V : Type*} [Finite V]
    [Nontrivial V] (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG = 1 ↔
      @Metric.SatisfiesFourPointCondition V hG.metricSpace.toPseudoMetricSpace := by
  rw [phylogeneticRank_def]
  exact @metricPhylogeneticRank_eq_one_iff_satisfiesFourPointCondition V hG.metricSpace _ _

/-- Combinatorial `G.dist` form of the rank-`≤ 1` four-point criterion on finite graphs. -/
theorem phylogeneticRank_le_one_iff_forall_fourPoint {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG ≤ 1 ↔ ∀ s t u v : V,
      G.dist s t + G.dist u v ≤ max (G.dist s u + G.dist t v) (G.dist s v + G.dist u t) :=
  (phylogeneticRank_le_one_iff_satisfiesFourPointCondition G hG).trans
    (satisfiesFourPointCondition_graph_iff G hG)

/-- Any four vertices violating Buneman's four-point inequality in a finite connected graph `G`
force `2 ≤ phylogeneticRank G hG`. -/
theorem two_le_phylogeneticRank_of_fourPoint_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {s t u v : V}
    (hviol : max (G.dist s u + G.dist t v) (G.dist s v + G.dist u t) < G.dist s t + G.dist u v) :
    2 ≤ phylogeneticRank G hG := by
  have hnot : ¬ phylogeneticRank G hG ≤ 1 := fun hle ↦
    hviol.not_ge ((phylogeneticRank_le_one_iff_forall_fourPoint G hG).mp hle s t u v)
  omega

private lemma dist_coord_eq_of_eq {X : Type*} [PseudoMetricSpace X] {r : ℕ}
    (emb : MetricTreeEmbedding X r) {i j : Fin r} (hij : i = j) (x y : X) :
    dist (emb x i) (emb y i) = dist (emb x j) (emb y j) := by cases hij; rfl

private lemma four_point_of_coord_dist_eq {X : Type*} [PseudoMetricSpace X] {r : ℕ}
    (emb : MetricTreeEmbedding X r) {j : Fin r} {s t u v : X}
    (hst : dist (emb s j) (emb t j) = dist s t) (huv : dist (emb u j) (emb v j) = dist u v) :
    dist s t + dist u v ≤ max (dist s u + dist t v) (dist s v + dist t u) := by
  have htree := Metric.satisfiesFourPointCondition_iff.mp
    (Metric.IsRealTree.satisfiesFourPointCondition (emb.tree j).Point)
    (emb s j) (emb t j) (emb u j) (emb v j)
  have hle1 := add_le_add (emb.dist_coord_le j s u) (emb.dist_coord_le j t v)
  have hle2 := add_le_add (emb.dist_coord_le j s v) (emb.dist_coord_le j u t)
  rw [_root_.dist_comm t u, ← hst, ← huv]
  exact htree.trans (max_le_max hle1 hle2)

/-- In any `MetricTreeEmbedding X r`, a finite family of positive-distance pairs `(p s, q s)` whose
distinct members pairwise violate Buneman's four-point inequality forces `Fintype.card ι ≤ r`. -/
theorem card_le_metricTreeEmbedding_rank_of_fourPoint_violation {X ι : Type*}
    [PseudoMetricSpace X] [Fintype ι] {r : ℕ} (emb : MetricTreeEmbedding X r) (p q : ι → X)
    (hpos : ∀ s : ι, 0 < dist (p s) (q s))
    (hviol : ∀ ⦃s t : ι⦄, s ≠ t →
      max (dist (p s) (p t) + dist (q s) (q t)) (dist (p s) (q t) + dist (q s) (p t)) <
        dist (p s) (q s) + dist (p t) (q t)) :
    Fintype.card ι ≤ r := by
  let coordOf : ι → Fin r := fun s ↦ (emb.exists_coord_dist_eq (Or.inl (hpos s))).choose
  have hcoord : ∀ s : ι, dist (emb (p s) (coordOf s)) (emb (q s) (coordOf s)) = dist (p s) (q s) :=
    fun s ↦ (emb.exists_coord_dist_eq (Or.inl (hpos s))).choose_spec
  have hinj : Function.Injective coordOf := fun s t hst_eq ↦ by
    by_contra hne
    have hjt := (dist_coord_eq_of_eq emb hst_eq (p t) (q t)).trans (hcoord t)
    exact (hviol hne).not_ge (four_point_of_coord_dist_eq emb (hcoord s) hjt)
  simpa using Fintype.card_le_of_injective coordOf hinj

/-- General pair-family four-point lower bound on `metricPhylogeneticRank X`. -/
theorem le_metricPhylogeneticRank_of_fourPoint_violation {X ι : Type*} [PseudoMetricSpace X]
    [Finite X] [Fintype ι] (p q : ι → X) (hpos : ∀ s : ι, 0 < dist (p s) (q s))
    (hviol : ∀ ⦃s t : ι⦄, s ≠ t →
      max (dist (p s) (p t) + dist (q s) (q t)) (dist (p s) (q t) + dist (q s) (p t)) <
        dist (p s) (q s) + dist (p t) (q t)) :
    Fintype.card ι ≤ metricPhylogeneticRank X :=
  let ⟨emb⟩ := exists_metricTreeEmbedding_rank X
  card_le_metricTreeEmbedding_rank_of_fourPoint_violation emb p q hpos hviol

/-- General pair-family four-point lower bound on `phylogeneticRank G hG`. -/
theorem le_phylogeneticRank_of_fourPoint_violation {V ι : Type*} [Finite V] [Fintype ι]
    {G : SimpleGraph V} (hG : G.Connected) (p q : ι → V) (hne : ∀ s : ι, p s ≠ q s)
    (hviol : ∀ ⦃s t : ι⦄, s ≠ t →
      max (G.dist (p s) (p t) + G.dist (q s) (q t)) (G.dist (p s) (q t) + G.dist (q s) (p t)) <
        G.dist (p s) (q s) + G.dist (p t) (q t)) :
    Fintype.card ι ≤ phylogeneticRank G hG := by
  let _ : MetricSpace V := hG.metricSpace
  rw [phylogeneticRank_def]
  refine le_metricPhylogeneticRank_of_fourPoint_violation p q (fun s ↦ ?_) (fun s t hst ↦ ?_)
  · change (0 : ℝ) < (G.dist (p s) (q s) : ℝ)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt hG.dist_eq_zero_iff.mp (hne s)))
  · change max ((G.dist (p s) (p t) : ℝ) + (G.dist (q s) (q t) : ℝ))
        ((G.dist (p s) (q t) : ℝ) + (G.dist (q s) (p t) : ℝ)) <
      (G.dist (p s) (q s) : ℝ) + (G.dist (p t) (q t) : ℝ)
    exact_mod_cast hviol hst

end FourPointCriterion

/-! ### 2. Cycle Graphs $C_n$ ($n \ge 4$) and Minimal Consecutive Path-Map Embeddings -/

section CycleGraphs

/-- For `1 ≤ n`, the cycle graph `cycleGraph n` on `Fin n` is connected. -/
theorem connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected where
  nonempty := ⟨⟨0, hn⟩⟩
  preconnected := preconnected_cycleGraph

private lemma fin_sub_val_eq {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - (b.val - a.val) := by
  have ha := a.2; have hb := b.2; conv_lhs => rw [Fin.sub_def]
  dsimp only; split_ifs with hle
  · rw [show n - b.val + a.val = n + (a.val - b.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show n - b.val + a.val = n - (b.val - a.val) by omega, Nat.mod_eq_of_lt (by omega)]
private lemma fin_add_val_eq {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.2; have hb := b.2; conv_lhs => rw [Fin.val_add]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show a.val + b.val = (a.val + b.val - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
private lemma min_fin_sub_eq_abs_min {n : ℕ} (x y : Fin n) :
    min (y - x).val (x - y).val =
      min (max x.val y.val - min x.val y.val) (n - (max x.val y.val - min x.val y.val)) := by
  have hx := x.2; have hy := y.2; rw [fin_sub_val_eq y x, fin_sub_val_eq x y]; split_ifs <;> omega
private lemma cycleGraph_walk_add {m : ℕ} :
    ∀ (d : ℕ) (hd : d < m + 2) (x : Fin (m + 2)),
      ∃ p : (cycleGraph (m + 2)).Walk x (x + ⟨d, hd⟩), p.length = d
  | 0, hd, x => ⟨Walk.nil.copy rfl (by ext; simp), Walk.length_copy _ _ _⟩
  | d + 1, hd, x => by
    obtain ⟨p, hp⟩ := cycleGraph_walk_add d (by omega) (x + 1)
    have hadj : (cycleGraph (m + 2)).Adj x (x + 1) :=
      cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left x 1))
    have h1d : (1 : Fin (m + 2)) + ⟨d, by omega⟩ = ⟨d + 1, hd⟩ := by
      ext; rw [fin_add_val_eq]; dsimp only
      change (if 1 + d < m + 2 then 1 + d else 1 + d - (m + 2)) = d + 1; split_ifs <;> omega
    exact ⟨(Walk.cons hadj p).copy rfl (by rw [add_assoc, h1d]), by simp [hp]⟩
private lemma min_abs_cycle_step {n : ℕ} {u w y : Fin n}
    (hadj : (u - w).val = 1 ∨ (w - u).val = 1) :
    min (max u.val y.val - min u.val y.val) (n - (max u.val y.val - min u.val y.val)) ≤
      1 + min (max w.val y.val - min w.val y.val) (n - (max w.val y.val - min w.val y.val)) := by
  have hu := u.2; have hw := w.2; have hy := y.2
  rw [fin_sub_val_eq u w, fin_sub_val_eq w u] at hadj; split_ifs at hadj <;> omega

/-- Exact shortest-walk distance in `cycleGraph n` for all `n : ℕ` and `x, y : Fin n`. -/
theorem dist_cycleGraph {n : ℕ} (x y : Fin n) :
    (cycleGraph n).dist x y = min (y - x).val (x - y).val := by
  match n with
  | 0 => exact x.elim0
  | 1 => rw [Subsingleton.elim x y]; simp
  | m + 2 =>
    refine le_antisymm ?_ ?_
    · obtain ⟨p₁, hp₁⟩ := cycleGraph_walk_add (y - x).val (y - x).2 x
      obtain ⟨p₂, hp₂⟩ := cycleGraph_walk_add (x - y).val (x - y).2 y
      have h1 : (cycleGraph (m + 2)).dist x y ≤ (y - x).val :=
        (dist_le (p₁.copy rfl (add_sub_cancel x y))).trans_eq (by simp [hp₁])
      have h2 : (cycleGraph (m + 2)).dist x y ≤ (x - y).val := by
        rw [SimpleGraph.dist_comm]
        exact (dist_le (p₂.copy rfl (add_sub_cancel y x))).trans_eq (by simp [hp₂])
      exact le_min h1 h2
    · rw [min_fin_sub_eq_abs_min]
      have hconn := connected_cycleGraph (n := m + 2) (by omega)
      suffices hwalk : ∀ {a b : Fin (m + 2)} (p : (cycleGraph (m + 2)).Walk a b),
          min (max a.val b.val - min a.val b.val) (m + 2 - (max a.val b.val - min a.val b.val)) ≤
            p.length by
        simpa [hconn.geodesicWalk_length] using hwalk (hconn.geodesicWalk x y)
      intro a b p; induction p with
      | nil => simp
      | @cons u w b hadj _ ih =>
        have hstep := min_abs_cycle_step (y := b) (cycleGraph_adj'.mp hadj)
        simp only [Walk.length_cons]; omega

/-- Explicit `ℕ` coordinate formula for shortest-walk distance in `cycleGraph n`. -/
theorem dist_cycleGraph_val {n : ℕ} (x y : Fin n) :
    (cycleGraph n).dist x y =
      min (max x.val y.val - min x.val y.val) (n - (max x.val y.val - min x.val y.val)) :=
  (dist_cycleGraph x y).trans (min_fin_sub_eq_abs_min x y)

/-- Right-translation invariance of shortest-walk distance in `cycleGraph n`. -/
@[local simp, local grind =] theorem dist_cycleGraph_add_right {n : ℕ} (x y c : Fin n) :
    (cycleGraph n).dist (x + c) (y + c) = (cycleGraph n).dist x y := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt c.2)⟩
  rw [dist_cycleGraph, dist_cycleGraph, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Left-translation invariance of shortest-walk distance in `cycleGraph n`. -/
@[local simp, local grind =] theorem dist_cycleGraph_add_left {n : ℕ} (c x y : Fin n) :
    (cycleGraph n).dist (c + x) (c + y) = (cycleGraph n).dist x y := by
  rw [add_comm c x, add_comm c y, dist_cycleGraph_add_right]

/-- The `i`-th consecutive vertex starting at `x₀` in `cycleGraph n` (`i : Fin ((n + 1) / 2)`). -/
def cycleConsecutiveVertex {n : ℕ} (x₀ : Fin n) (i : Fin ((n + 1) / 2)) : Fin n :=
  x₀ + ⟨i.1, by have := x₀.2; omega⟩
/-- Explicit formula for `cycleConsecutiveVertex x₀ i`. -/
theorem cycleConsecutiveVertex_def {n : ℕ} (x₀ : Fin n) (i : Fin ((n + 1) / 2)) :
    cycleConsecutiveVertex x₀ i = x₀ + ⟨i.1, by have := x₀.2; omega⟩ := by rfl

/-- Starting at `0 : Fin n`, `cycleConsecutiveVertex` returns `⟨i.1, _⟩`. -/
@[simp, grind =] theorem cycleConsecutiveVertex_zero_left {n : ℕ} (hn : 1 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    cycleConsecutiveVertex (⟨0, hn⟩ : Fin n) i = ⟨i.1, by omega⟩ := by
  ext; rw [cycleConsecutiveVertex_def, fin_add_val_eq]; dsimp only; split_ifs <;> omega

private lemma exists_consecutive_geodesic_zero {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    ∃ i : Fin ((n + 1) / 2),
      (cycleGraph n).dist ⟨i.1, by omega⟩ b =
          (cycleGraph n).dist ⟨i.1, by omega⟩ a + (cycleGraph n).dist a b ∨
        (cycleGraph n).dist ⟨i.1, by omega⟩ a =
          (cycleGraph n).dist ⟨i.1, by omega⟩ b + (cycleGraph n).dist b a := by
  suffices hdir : ∀ u v : Fin n, (v - u).val ≤ n / 2 → ∃ i : Fin ((n + 1) / 2),
      (cycleGraph n).dist ⟨i.1, by omega⟩ v =
          (cycleGraph n).dist ⟨i.1, by omega⟩ u + (cycleGraph n).dist u v ∨
        (cycleGraph n).dist ⟨i.1, by omega⟩ u =
          (cycleGraph n).dist ⟨i.1, by omega⟩ v + (cycleGraph n).dist v u by
    have hsum : (b - a).val ≤ n / 2 ∨ (a - b).val ≤ n / 2 := by
      have ha := a.2; have hb := b.2
      rw [fin_sub_val_eq b a, fin_sub_val_eq a b]; split_ifs <;> omega
    exact hsum.elim (hdir a b) fun hab ↦ let ⟨i, hi⟩ := hdir b a hab; ⟨i, hi.symm⟩
  intro u v huv
  by_cases hu : u.1 < (n + 1) / 2
  · refine ⟨⟨u.1, hu⟩, Or.inl ?_⟩
    rw [show (⟨u.1, by omega⟩ : Fin n) = u from Fin.ext rfl, SimpleGraph.dist_self, zero_add]
  · refine ⟨⟨u.1 + n / 2 - n, by have := u.2; omega⟩, Or.inr ?_⟩
    simp only [dist_cycleGraph_val]
    have hu_lt := u.2; have hv_lt := v.2; rw [fin_sub_val_eq v u] at huv; split_ifs at huv <;> omega

/-- Product of the `k = (n + 1) / 2` path maps based at the consecutive vertices
`cycleConsecutiveVertex x₀ i` (`i : Fin ((n + 1) / 2)`) of `cycleGraph n` (`n ≥ 4`). -/
noncomputable def cycleConsecutiveTreeEmbedding {n : ℕ} (hn : 4 ≤ n) (x₀ : Fin n) :
    TreeEmbedding (cycleGraph n) (connected_cycleGraph (by omega)) ((n + 1) / 2) := by
  let hC := connected_cycleGraph (n := n) (by omega)
  refine TreeEmbedding.ofCoordMaps (cycleGraph n) hC ((n + 1) / 2)
    (fun i ↦ pathMapTree (cycleGraph n) hC (cycleConsecutiveVertex x₀ i))
    (fun i u ↦ pathMap (cycleGraph n) hC (cycleConsecutiveVertex x₀ i) u)
    (fun i u v ↦ dist_pathMap_le (cycleGraph n) hC (cycleConsecutiveVertex x₀ i) u v)
    fun u v _ ↦ ?_
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, hi⟩ := exists_consecutive_geodesic_zero (by omega) (u - x₀) (v - x₀)
  refine ⟨i, ?_⟩
  have hshift : ∀ z : Fin n, (cycleGraph n).dist (cycleConsecutiveVertex x₀ i) z =
      (cycleGraph n).dist ⟨i.1, by omega⟩ (z - x₀) := fun z ↦ by
    change (cycleGraph n).dist (x₀ + ⟨i.1, by omega⟩) z = _
    conv_lhs => rw [show z = x₀ + (z - x₀) from (add_sub_cancel x₀ z).symm,
      dist_cycleGraph_add_left]
  rcases hi with h1 | h2
  · have hgeo : (cycleGraph n).dist (cycleConsecutiveVertex x₀ i) v =
        (cycleGraph n).dist (cycleConsecutiveVertex x₀ i) u + (cycleGraph n).dist u v := by
      rw [hshift v, hshift u, h1]; simp [sub_eq_add_neg]
    exact (dist_pathMap_eq_of_dist_eq_add (cycleGraph n) hC hgeo).ge
  · have hgeo : (cycleGraph n).dist (cycleConsecutiveVertex x₀ i) u =
        (cycleGraph n).dist (cycleConsecutiveVertex x₀ i) v + (cycleGraph n).dist v u := by
      rw [hshift u, hshift v, h2]; simp [sub_eq_add_neg]
    rw [_root_.dist_comm, @SimpleGraph.dist_comm _ (cycleGraph n) u v]
    exact (dist_pathMap_eq_of_dist_eq_add (cycleGraph n) hC hgeo).ge

/-- Coordinate trees and coordinate distances of `cycleConsecutiveTreeEmbedding`. -/
theorem cycleConsecutiveTreeEmbedding_def {n : ℕ} (hn : 4 ≤ n) (x₀ : Fin n)
    (i : Fin ((n + 1) / 2)) :
    (cycleConsecutiveTreeEmbedding hn x₀).tree i =
      pathMapTree (cycleGraph n) (connected_cycleGraph (by omega)) (cycleConsecutiveVertex x₀ i) ∧
    ∀ a b : Fin n,
      dist (cycleConsecutiveTreeEmbedding hn x₀ a i) (cycleConsecutiveTreeEmbedding hn x₀ b i) =
        |((cycleGraph n).dist (cycleConsecutiveVertex x₀ i) a : ℝ) -
          ((cycleGraph n).dist (cycleConsecutiveVertex x₀ i) b : ℝ)| :=
  ⟨rfl, fun a b ↦ dist_pathMap (cycleGraph n) (connected_cycleGraph (by omega))
    (cycleConsecutiveVertex x₀ i) a b⟩
private lemma le_phylogeneticRank_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    k ≤ phylogeneticRank (cycleGraph (2 * k)) (connected_cycleGraph (by omega)) := by
  let p : Fin k → Fin (2 * k) := fun s ↦ ⟨s.1, by omega⟩
  let q : Fin k → Fin (2 * k) := fun s ↦ ⟨s.1 + k, by omega⟩
  simpa using le_phylogeneticRank_of_fourPoint_violation
    (G := cycleGraph (2 * k)) (connected_cycleGraph (by omega)) p q
    (fun s hsq ↦ by have := congrArg Fin.val hsq; dsimp [p, q] at this; omega)
    (fun s t hst ↦ by
      have hs := s.2; have ht := t.2; have hne : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h)
      simp only [dist_cycleGraph_val, p, q]; omega)
private lemma card_le_two_of_no_three {α : Type*} (s : Finset α)
    (hno3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → False) : s.card ≤ 2 := by
  classical
  by_cases hne1 : s.Nonempty
  · obtain ⟨a, ha⟩ := hne1
    by_cases hne2 : (s.erase a).Nonempty
    · obtain ⟨b, hb⟩ := hne2; have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hsub : s ⊆ ({a, b} : Finset α) := fun c hc ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton]; by_contra! hne
        exact hno3 a ha b (Finset.mem_of_mem_erase hb) c hc hba.symm hne.1.symm hne.2.symm
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne2
      rcases hne2 with rfl | rfl <;> simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne1; subst hne1; simp
private lemma odd_cycle_pair_obstruction {m : ℕ} (hm : 2 ≤ m) {x y : Fin (2 * m + 1)}
    (h4 : 2 * m ≤ max
      ((cycleGraph (2 * m + 1)).dist x y +
        (cycleGraph (2 * m + 1)).dist (x + ⟨m, by omega⟩) (y + ⟨m, by omega⟩))
      ((cycleGraph (2 * m + 1)).dist x (y + ⟨m, by omega⟩) +
        (cycleGraph (2 * m + 1)).dist (x + ⟨m, by omega⟩) y)) :
    y = x ∨ y = x + ⟨m, by omega⟩ ∨ x = y + ⟨m, by omega⟩ := by
  have hx := x.2; have hy := y.2
  simp only [dist_cycleGraph_val, fin_add_val_eq] at h4
  simp only [Fin.ext_iff, fin_add_val_eq]; split_ifs at h4 ⊢ <;> omega
private lemma le_phylogeneticRank_cycleGraph_odd {m : ℕ} (hm : 2 ≤ m) :
    m + 1 ≤ phylogeneticRank (cycleGraph (2 * m + 1)) (connected_cycleGraph (by omega)) := by
  classical
  let G := cycleGraph (2 * m + 1)
  let hC : G.Connected := connected_cycleGraph (n := 2 * m + 1) (by omega)
  let _ : MetricSpace (Fin (2 * m + 1)) := hC.metricSpace
  obtain ⟨emb⟩ := exists_treeEmbedding_rank G hC
  let shift : Fin (2 * m + 1) → Fin (2 * m + 1) := fun x ↦ x + ⟨m, by omega⟩
  have hdist_shift : ∀ x, G.dist x (shift x) = m := fun x ↦ by
    have h0 := dist_cycleGraph_add_left x 0 ⟨m, by omega⟩
    rw [add_zero] at h0; rw [show G = cycleGraph (2 * m + 1) from rfl, h0, dist_cycleGraph_val]
    dsimp only; change min (max 0 m - min 0 m) (2 * m + 1 - (max 0 m - min 0 m)) = m; omega
  have hne_shift : ∀ x, x ≠ shift x := fun x hx ↦ by
    have hd := hdist_shift x; rw [← hx, SimpleGraph.dist_self] at hd; omega
  let coordOf : Fin (2 * m + 1) → Fin (phylogeneticRank G hC) :=
    fun x ↦ (emb.exists_coord_dist_eq (Or.inl (hne_shift x))).choose
  have hcoord : ∀ x, dist (emb x (coordOf x)) (emb (shift x) (coordOf x)) = dist x (shift x) :=
    fun x ↦ (emb.exists_coord_dist_eq (Or.inl (hne_shift x))).choose_spec
  have hrel : ∀ x y, coordOf x = coordOf y → y = x ∨ y = shift x ∨ x = shift y := fun x y hxy ↦ by
    have h4R := four_point_of_coord_dist_eq emb (hcoord x)
      ((dist_coord_eq_of_eq emb hxy y (shift y)).trans (hcoord y))
    change (G.dist x (shift x) : ℝ) + (G.dist y (shift y) : ℝ) ≤
      max ((G.dist x y : ℝ) + (G.dist (shift x) (shift y) : ℝ))
          ((G.dist x (shift y) : ℝ) + (G.dist (shift x) y : ℝ)) at h4R
    rw [hdist_shift x, hdist_shift y, ← two_mul] at h4R
    exact odd_cycle_pair_obstruction hm (by exact_mod_cast h4R)
  have hfiber : ∀ j, (Finset.univ.filter (fun x : Fin (2 * m + 1) ↦ coordOf x = j)).card ≤ 2 := by
    intro j; refine card_le_two_of_no_three _ fun a ha b hb c hc hab hac hbc ↦ ?_
    have hab_r := hrel a b ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hac_r := hrel a c ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
    have hbc_r := hrel b c ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hc).2.symm)
    have ha_lt := a.2; have hb_lt := b.2; have hc_lt := c.2
    simp only [Fin.ext_iff, shift, fin_add_val_eq] at hab hac hbc hab_r hac_r hbc_r
    split_ifs at hab_r hac_r hbc_r <;> omega
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * m + 1))))
    (t := (Finset.univ : Finset (Fin (phylogeneticRank G hC)))) (f := coordOf)
    fun _ _ ↦ Finset.mem_univ _
  have h1 : (Finset.univ : Finset (Fin (2 * m + 1))).card ≤
      ∑ _ ∈ (Finset.univ : Finset (Fin (phylogeneticRank G hC))), 2 := by
    rw [hsum]; exact Finset.sum_le_sum fun j _ ↦ hfiber j
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at h1
  dsimp only [G, hC] at h1; omega

/-- For every `n ≥ 4`, the `n`-cycle `cycleGraph n` has phylogenetic rank `(n + 1) / 2`. -/
@[simp, grind =] theorem phylogeneticRank_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    phylogeneticRank (cycleGraph n) (connected_cycleGraph (by omega)) = (n + 1) / 2 := by
  refine le_antisymm
    (phylogeneticRank_le_of_nonempty ⟨cycleConsecutiveTreeEmbedding hn ⟨0, by omega⟩⟩) ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega]; exact le_phylogeneticRank_cycleGraph_even (by omega)
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    exact le_phylogeneticRank_cycleGraph_odd (by omega)

/-- For `n ≥ 4`, `cycleConsecutiveTreeEmbedding hn x₀` attains the rank of `cycleGraph n`. -/
theorem cycleConsecutiveTreeEmbedding_attainsRank {n : ℕ} (hn : 4 ≤ n) (x₀ : Fin n) :
    (cycleConsecutiveTreeEmbedding hn x₀).AttainsRank := by
  rw [TreeEmbedding.attainsRank_iff, phylogeneticRank_cycleGraph hn]

/-- For `n ≥ 4`, `cycleConsecutiveTreeEmbedding hn x₀` is a minimal tree embedding of
`cycleGraph n`. -/
theorem cycleConsecutiveTreeEmbedding_isMinimal {n : ℕ} (hn : 4 ≤ n) (x₀ : Fin n) :
    (cycleConsecutiveTreeEmbedding hn x₀).IsMinimal :=
  (cycleConsecutiveTreeEmbedding_attainsRank hn x₀).isMinimal

/-- Sharpness of `4 ≤ n` in `phylogeneticRank_cycleGraph`: `cycleGraph 3` has rank `1 < 2`. -/
theorem phylogeneticRank_cycleGraph_three :
    phylogeneticRank (cycleGraph 3) (connected_cycleGraph (by omega)) = 1 := by
  let e : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨Equiv.refl _, by simp [cycleGraph_three_eq_top]⟩
  exact (phylogeneticRank_eq_of_iso (connected_cycleGraph (by omega)) connected_top e).trans
    (phylogeneticRank_top_eq_one (Fin 3))
end CycleGraphs

/-! ### 3. Complete Bipartite Graphs $K_{n,m}$ ($n, m \ge 2$) -/

section CompleteBipartiteGraphs

private lemma dist_eq_two_of_common_adj {W : Type*} {G : SimpleGraph W} (hG : G.Connected)
    {u v w : W} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (huw : G.Adj u w) (hwv : G.Adj w v) :
    G.dist u v = 2 := by
  have hle : G.dist u v ≤ 2 := (dist_le (.cons huw (.cons hwv .nil))).trans_eq rfl
  have hne0 : G.dist u v ≠ 0 := mt hG.dist_eq_zero_iff.mp huv
  have hne1 : G.dist u v ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj
  omega

/-- `completeBipartiteGraph α β` is connected whenever both parts `α` and `β` are nonempty. -/
theorem connected_completeBipartiteGraph (α β : Type*) [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected where
  nonempty := ⟨.inl (Classical.arbitrary α)⟩
  preconnected u v := by
    let a₀ : α := Classical.arbitrary α; let b₀ : β := Classical.arbitrary β
    rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · exact ⟨.cons (v := .inr b₀) (by simp) (.cons (by simp) .nil)⟩
    · exact ⟨.cons (by simp) .nil⟩
    · exact ⟨.cons (by simp) .nil⟩
    · exact ⟨.cons (v := .inl a₀) (by simp) (.cons (by simp) .nil)⟩

/-- `completeBipartiteGraph (Fin n) (Fin m)` is connected for `1 ≤ n` and `1 ≤ m`. -/
theorem connected_completeBipartiteGraph_fin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact connected_completeBipartiteGraph (Fin n) (Fin m)

/-- Cross-part vertices `.inl a` and `.inr b` have distance `1` in `completeBipartiteGraph α β`. -/
@[local simp, local grind =] theorem dist_completeBipartiteGraph_inl_inr {α β : Type*} (a : α)
    (b : β) :
    (completeBipartiteGraph α β).dist (.inl a) (.inr b) = 1 := dist_eq_one_iff_adj.mpr (by simp)

/-- Cross-part vertices `.inr b` and `.inl a` have distance `1` in `completeBipartiteGraph α β`. -/
@[local simp, local grind =] theorem dist_completeBipartiteGraph_inr_inl {α β : Type*} (b : β)
    (a : α) :
    (completeBipartiteGraph α β).dist (.inr b) (.inl a) = 1 := dist_eq_one_iff_adj.mpr (by simp)

/-- Distinct left-part vertices have distance `2` in `completeBipartiteGraph α β`. -/
theorem dist_completeBipartiteGraph_inl_inl {α β : Type*} [Nonempty β] {a₁ a₂ : α}
    (ha : a₁ ≠ a₂) : (completeBipartiteGraph α β).dist (.inl a₁) (.inl a₂) = 2 := by
  have : Nonempty α := ⟨a₁⟩
  exact dist_eq_two_of_common_adj (connected_completeBipartiteGraph α β) (by simp [ha]) (by simp)
    (w := .inr (Classical.arbitrary β)) (by simp) (by simp)

/-- Distinct right-part vertices have distance `2` in `completeBipartiteGraph α β`. -/
theorem dist_completeBipartiteGraph_inr_inr {α β : Type*} [Nonempty α] {b₁ b₂ : β}
    (hb : b₁ ≠ b₂) : (completeBipartiteGraph α β).dist (.inr b₁) (.inr b₂) = 2 := by
  have : Nonempty β := ⟨b₁⟩
  exact dist_eq_two_of_common_adj (connected_completeBipartiteGraph α β) (by simp [hb]) (by simp)
    (w := .inl (Classical.arbitrary α)) (by simp) (by simp)

private def bipartiteStarProj {V W : Type*} : V ⊕ W → Option W | .inl _ => none | .inr w => some w
private lemma dist_starGraph_none_some {W : Type*} (w : W) :
    (starGraph (none : Option W)).dist none (some w) = 1 := dist_eq_one_iff_adj.mpr (by simp)
private lemma dist_starGraph_some_none {W : Type*} (w : W) :
    (starGraph (none : Option W)).dist (some w) none = 1 := dist_eq_one_iff_adj.mpr (by simp)
private lemma dist_starGraph_some_some {W : Type*} {w₁ w₂ : W} (hw : w₁ ≠ w₂) :
    (starGraph (none : Option W)).dist (some w₁) (some w₂) = 2 :=
  dist_eq_two_of_common_adj (connected_starGraph _) (by simp [hw]) (by simp [hw])
    (w := none) (by simp) (by simp)
private lemma dist_starGraph_bipartiteStarProj_le {V W : Type*} [Nonempty V]
    (u v : V ⊕ W) :
    (starGraph (none : Option W)).dist (bipartiteStarProj u) (bipartiteStarProj v) ≤
      (completeBipartiteGraph V W).dist u v := by
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · simp [bipartiteStarProj]
  · simp [bipartiteStarProj, dist_starGraph_none_some]
  · simp [bipartiteStarProj, dist_starGraph_some_none]
  · by_cases hb : b₁ = b₂
    · subst hb; simp
    · simp [bipartiteStarProj, dist_starGraph_some_some hb, dist_completeBipartiteGraph_inr_inr hb]
private lemma dist_ofIsTree_coord_zero {W : Type*} [Finite W] {G : SimpleGraph W}
    (hT : G.IsTree) (x y : W) :
    dist (TreeEmbedding.ofIsTree hT x 0) (TreeEmbedding.ofIsTree hT y 0) = (G.dist x y : ℝ) := by
  refine le_antisymm ((TreeEmbedding.ofIsTree hT).dist_coord_le 0 x y) ?_
  rw [← (TreeEmbedding.ofIsTree hT).dist_toFun x y]
  exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ by rw [Subsingleton.elim j 0]

/-- Explicit $2$-tree embedding $\iota : K_{\alpha,\beta} \to \Gamma_1 \times \Gamma_2$ into two
unit-edge star `FinMetricTree`s, sending `.inl i ↦ (a, a_i)` and `.inr j ↦ (b_j, b)`. -/
noncomputable def completeBipartiteTreeEmbedding (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    TreeEmbedding (completeBipartiteGraph α β) (connected_completeBipartiteGraph α β) 2 := by
  let ι₁ := TreeEmbedding.ofIsTree (isTree_starGraph (none : Option β))
  let ι₂ := TreeEmbedding.ofIsTree (isTree_starGraph (none : Option α))
  let swapIso : completeBipartiteGraph α β ≃g completeBipartiteGraph β α :=
    ⟨Equiv.sumComm α β, fun {u v} ↦ by rcases u <;> rcases v <;> simp⟩
  let trees : Fin 2 → FinMetricTree | 0 => ι₁.tree 0 | 1 => ι₂.tree 0
  let coord : ∀ k : Fin 2, α ⊕ β → (trees k).Point
    | 0, u => ι₁ (bipartiteStarProj u) 0 | 1, u => ι₂ (bipartiteStarProj (swapIso u)) 0
  refine TreeEmbedding.ofCoordMaps (completeBipartiteGraph α β)
    (connected_completeBipartiteGraph α β) 2 trees coord
    (fun k u v ↦ by
      fin_cases k
      · change dist (ι₁ _ 0) (ι₁ _ 0) ≤ _; rw [dist_ofIsTree_coord_zero]
        exact_mod_cast dist_starGraph_bipartiteStarProj_le u v
      · change dist (ι₂ _ 0) (ι₂ _ 0) ≤ _; rw [dist_ofIsTree_coord_zero, ← swapIso.dist_eq u v]
        exact_mod_cast dist_starGraph_bipartiteStarProj_le (swapIso u) (swapIso v))
    fun u v huv ↦ ?_
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · have ha : a₁ ≠ a₂ := fun h ↦ huv (congrArg Sum.inl h)
    refine ⟨1, ?_⟩; change _ ≤ dist (ι₂ (some a₁) 0) (ι₂ (some a₂) 0)
    rw [dist_ofIsTree_coord_zero, dist_starGraph_some_some ha,
      dist_completeBipartiteGraph_inl_inl ha]
  · refine ⟨0, ?_⟩; change _ ≤ dist (ι₁ none 0) (ι₁ (some b₂) 0)
    rw [dist_ofIsTree_coord_zero, dist_starGraph_none_some]; simp
  · refine ⟨0, ?_⟩; change _ ≤ dist (ι₁ (some b₁) 0) (ι₁ none 0)
    rw [dist_ofIsTree_coord_zero, dist_starGraph_some_none]; simp
  · have hb : b₁ ≠ b₂ := fun h ↦ huv (congrArg Sum.inr h)
    refine ⟨0, ?_⟩; change _ ≤ dist (ι₁ (some b₁) 0) (ι₁ (some b₂) 0)
    rw [dist_ofIsTree_coord_zero, dist_starGraph_some_some hb,
      dist_completeBipartiteGraph_inr_inr hb]
/-- Cross-part coordinate distances of `completeBipartiteTreeEmbedding` equal `1` in both stars. -/
theorem completeBipartiteTreeEmbedding_def (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (a : α) (b : β) :
    dist (completeBipartiteTreeEmbedding α β (.inl a) 0)
        (completeBipartiteTreeEmbedding α β (.inr b) 0) = 1 ∧
      dist (completeBipartiteTreeEmbedding α β (.inl a) 1)
        (completeBipartiteTreeEmbedding α β (.inr b) 1) = 1 := by
  refine ⟨?_, ?_⟩
  · change dist (TreeEmbedding.ofIsTree _ none 0) (TreeEmbedding.ofIsTree _ (some b) 0) = 1
    simp [dist_ofIsTree_coord_zero, dist_starGraph_none_some]
  · change dist (TreeEmbedding.ofIsTree _ (some a) 0) (TreeEmbedding.ofIsTree _ none 0) = 1
    simp [dist_ofIsTree_coord_zero, dist_starGraph_some_none]

/-- Every finite complete bipartite graph with nonempty parts has phylogenetic rank at most `2`. -/
theorem phylogeneticRank_completeBipartiteGraph_le_two (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    phylogeneticRank (completeBipartiteGraph α β) (connected_completeBipartiteGraph α β) ≤ 2 :=
  phylogeneticRank_le_of_nonempty ⟨completeBipartiteTreeEmbedding α β⟩

/-- Every finite complete bipartite graph `completeBipartiteGraph α β` with `[Nontrivial α]` and
`[Nontrivial β]` ($|\alpha|, |\beta| \ge 2$) has phylogenetic rank `2`. -/
@[simp, grind =] theorem phylogeneticRank_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β]
    [Nontrivial α] [Nontrivial β] :
    phylogeneticRank (completeBipartiteGraph α β) (connected_completeBipartiteGraph α β) = 2 := by
  refine le_antisymm (phylogeneticRank_completeBipartiteGraph_le_two α β) ?_
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne α; obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne β
  refine two_le_phylogeneticRank_of_fourPoint_lt (connected_completeBipartiteGraph α β)
    (s := .inl a₁) (t := .inl a₂) (u := .inr b₁) (v := .inr b₂) ?_
  rw [dist_completeBipartiteGraph_inl_inl ha, dist_completeBipartiteGraph_inr_inr hb]; simp

/-- `completeBipartiteTreeEmbedding α β` attains the rank of `completeBipartiteGraph α β`. -/
theorem completeBipartiteTreeEmbedding_attainsRank (α β : Type*) [Finite α] [Finite β]
    [Nontrivial α] [Nontrivial β] : (completeBipartiteTreeEmbedding α β).AttainsRank := by
  rw [TreeEmbedding.attainsRank_iff, phylogeneticRank_completeBipartiteGraph]

/-- `completeBipartiteTreeEmbedding α β` is minimal under `[Nontrivial α] [Nontrivial β]`. -/
theorem completeBipartiteTreeEmbedding_isMinimal (α β : Type*) [Finite α] [Finite β]
    [Nontrivial α] [Nontrivial β] : (completeBipartiteTreeEmbedding α β).IsMinimal :=
  (completeBipartiteTreeEmbedding_attainsRank α β).isMinimal

/-- If `2 ≤ Fintype.card α` and `2 ≤ Fintype.card β`, `completeBipartiteGraph α β` has rank `2`. -/
theorem phylogeneticRank_completeBipartiteGraph_of_two_le_card {α β : Type*}
    [Fintype α] [Fintype β] (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) :
    phylogeneticRank (completeBipartiteGraph α β) (@connected_completeBipartiteGraph α β
      (Fintype.card_pos_iff.mp (by omega)) (Fintype.card_pos_iff.mp (by omega))) = 2 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact phylogeneticRank_completeBipartiteGraph α β

/-- For `2 ≤ n` and `2 ≤ m`, `completeBipartiteGraph (Fin n) (Fin m)` has phylogenetic rank `2`. -/
theorem phylogeneticRank_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    phylogeneticRank (completeBipartiteGraph (Fin n) (Fin m))
      (connected_completeBipartiteGraph_fin (by omega) (by omega)) = 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact phylogeneticRank_completeBipartiteGraph (Fin n) (Fin m)
end CompleteBipartiteGraphs

end Papers.arxiv_2609_19372

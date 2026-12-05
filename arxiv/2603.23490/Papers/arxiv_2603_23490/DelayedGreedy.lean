module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.NetTree
public import Papers.arxiv_2603_23490.GreedySpannerLightness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Greedy Spanner Invariants, Stretch, and Lightness (Section 2.2)

This module formalizes Section 2.2 of Sujoy Bhore, Jonathan Conroy, and Arnold Filtser,
*Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490`):

* `edgesBelowScale L i` (`L[i]`): subgraph of edges of `L` with scale strictly less than `i`.
* `distStar L u v` (`δ*(u, v) := δ_{L[scale(u, v)]}(u, v)`).
* **Invariant 2.7 (`inv:stretch`)**: `InvStretch S L ε`.
* **Invariant 2.8 (`inv:light`)**: `InvLight L ε`.
* **Lemma 2.9 (`lem:inv-implies-stretch`)**: `invStretch_implies_spanner` (`(1 + 3ε)`-spanner).
* **Lemma 2.10 (`lem:inv-implies-light`)**: `inv_implies_lightness` (lightness
  `(40000 / ε) ^ (22 * d)` proved unconditionally via our [BLW19] theorem
  `greedySpanner_lightness_le` on the shortest-path metric `(P, δ_L)`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section DelayedGreedyDefs

variable {X : Type*} [MetricSpace X]

theorem edgeScale_le_iff {u v : X} {i : ℕ} :
    edgeScale u v ≤ i ↔ dist u v ≤ (2 : ℝ) ^ i := by
  have h : edgeScale u v ≤ i ↔ edgeScale u v < i + 1 := by omega
  rw [h, edgeScale_lt_iff (Nat.succ_pos i)]
  simp

/-- Subgraph `L[i]` consisting of all edges of `L` with scale strictly less than `i`
(Section 2.2). -/
@[expose] def edgesBelowScale (L : SimpleGraph X) (i : ℕ) : SimpleGraph X where
  Adj u v := L.Adj u v ∧ edgeScale u v < i
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [edgeScale_comm]⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1.ne rfl⟩

theorem edgesBelowScale_adj_iff {L : SimpleGraph X} {i : ℕ} {u v : X} :
    (edgesBelowScale L i).Adj u v ↔ L.Adj u v ∧ edgeScale u v < i :=
  Iff.rfl

theorem edgesBelowScale_le (L : SimpleGraph X) (i : ℕ) : edgesBelowScale L i ≤ L :=
  fun _ _ h ↦ h.1

theorem edgesBelowScale_mono {L : SimpleGraph X} {i j : ℕ} (hij : i ≤ j) :
    edgesBelowScale L i ≤ edgesBelowScale L j :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le h2 hij⟩

theorem edgesBelowScale_zero (L : SimpleGraph X) : edgesBelowScale L 0 = ⊥ := by
  ext u v; simp [edgesBelowScale]

/-- Delayed-greedy distance `δ*(u, v) := δ_{L[i]}(u, v)` where `i = edgeScale u v`
(Section 2.2). -/
@[expose] noncomputable def distStar (L : SimpleGraph X) (u v : X) : ℝ≥0∞ :=
  geoDist (edgesBelowScale L (edgeScale u v)) u v

theorem distStar_eq_geoDist (L : SimpleGraph X) (u v : X) :
    distStar L u v = geoDist (edgesBelowScale L (edgeScale u v)) u v :=
  rfl

theorem distStar_comm (L : SimpleGraph X) (u v : X) : distStar L u v = distStar L v u := by
  unfold distStar
  rw [edgeScale_comm u v, geoDist_comm]

theorem geoDist_le_distStar (L : SimpleGraph X) (u v : X) : geoDist L u v ≤ distStar L u v :=
  graphDist_anti (edgesBelowScale_le L _) _ u v

theorem ofReal_dist_le_distStar (L : SimpleGraph X) (u v : X) :
    ENNReal.ofReal (dist u v) ≤ distStar L u v :=
  (ofReal_dist_le_geoDist L u v).trans (geoDist_le_distStar L u v)

/-- **Invariant 2.7 (`inv:stretch`)**: every edge `(u, v) ∈ S \ L` satisfies
`δ*(u, v) ≤ (1 + ε) · dist u v`. -/
@[expose] def InvStretch (S L : SimpleGraph X) (ε : ℝ) : Prop :=
  ∀ ⦃u v : X⦄, S.Adj u v → ¬ L.Adj u v → distStar L u v ≤ ENNReal.ofReal ((1 + ε) * dist u v)

/-- **Invariant 2.8 (`inv:light`)**: every edge `(u, v) ∈ L` satisfies
`δ*(u, v) > (1 + ε / 3) · dist u v`. -/
@[expose] def InvLight (L : SimpleGraph X) (ε : ℝ) : Prop :=
  ∀ ⦃u v : X⦄, L.Adj u v → ENNReal.ofReal ((1 + ε / 3) * dist u v) < distStar L u v

/-- Scale-truncated stretch invariant: Invariant 2.7 holds for all edges of `S` of scale `< i`. -/
@[expose] def InvStretchBelow (S L : SimpleGraph X) (ε : ℝ) (i : ℕ) : Prop :=
  ∀ ⦃u v : X⦄, S.Adj u v → edgeScale u v < i → ¬ L.Adj u v →
    distStar L u v ≤ ENNReal.ofReal ((1 + ε) * dist u v)

/-- Scale-truncated lightness invariant: Invariant 2.8 holds for all edges of `L` of scale `< i`. -/
@[expose] def InvLightBelow (L : SimpleGraph X) (ε : ℝ) (i : ℕ) : Prop :=
  ∀ ⦃u v : X⦄, L.Adj u v → edgeScale u v < i →
    ENNReal.ofReal ((1 + ε / 3) * dist u v) < distStar L u v

/-! ### Lemma 2.9 (`lem:inv-implies-stretch`) -/

/-- **Lemma 2.9 (`lem:inv-implies-stretch`)**: if `S` is the `ε`-net-tree spanner of a net
hierarchy `N` on a `(1, 2^k)`-bounded point set, `0 < ε ≤ 1`, `L ≤ S`, and Invariant 2.7 holds,
then `L` is a `(1 + 3 * ε)`-spanner of `N.points`. -/
theorem invStretch_implies_spanner {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    {L : SimpleGraph X} (hLS : L ≤ netTreeSpanner N ε)
    (hinv : InvStretch (netTreeSpanner N ε) L ε) :
    IsMetricSpanner N.points (1 + 3 * ε) L := by
  have hS := netTreeSpanner_isMetricSpanner N hε0 hbnd
  have hstep : ∀ ⦃u v : X⦄, (netTreeSpanner N ε).Adj u v →
      geoDist L u v ≤ ENNReal.ofReal ((1 + ε) * dist u v) := by
    intro u v hadj
    by_cases hL : L.Adj u v
    · refine (graphDist_adj_le _ hL).trans ?_
      rw [distWeight_mk]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)])
    · exact (geoDist_le_distStar L u v).trans (hinv hadj hL)
  have hprod := isMetricSpanner_of_subgraph (by linarith : 0 ≤ 1 + ε) hS hLS hstep
  refine ⟨hprod.1, fun u hu v hv ↦ (hprod.2 u hu v hv).trans ?_⟩
  have hmul : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by nlinarith
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmul dist_nonneg)

end DelayedGreedyDefs

/-! ### Shortest-Path Metric Space on `(P, δ_L)` for Lemma 2.10 -/

section ShortestPathMetric

/-- Type wrapper equipping a finite point set `P` with the shortest-path metric `δ_L` of a
`2`-spanner `L` on `P`. -/
private structure SPVert {X : Type*} [MetricSpace X] (P : Finset X) (L : SimpleGraph X)
    (hsp : IsMetricSpanner P 2 L) where
  val : P

private theorem spVert_geoDist_ne_top {X : Type*} [MetricSpace X] {P : Finset X}
    {L : SimpleGraph X} {hsp : IsMetricSpanner P 2 L} (a b : SPVert P L hsp) :
    geoDist L a.val.1 b.val.1 ≠ ⊤ :=
  (lt_of_le_of_lt (hsp.2 a.val.1 a.val.2 b.val.1 b.val.2) ENNReal.ofReal_lt_top).ne

private theorem spVert_dist_bounds {X : Type*} [MetricSpace X] {P : Finset X}
    {L : SimpleGraph X} {hsp : IsMetricSpanner P 2 L} (a b : SPVert P L hsp) :
    dist a.val.1 b.val.1 ≤ (geoDist L a.val.1 b.val.1).toReal ∧
      (geoDist L a.val.1 b.val.1).toReal ≤ 2 * dist a.val.1 b.val.1 := by
  have hfin := spVert_geoDist_ne_top a b
  have hlo : dist a.val.1 b.val.1 ≤ (geoDist L a.val.1 b.val.1).toReal := by
    have h1 := ENNReal.toReal_mono hfin (ofReal_dist_le_geoDist L a.val.1 b.val.1)
    rwa [ENNReal.toReal_ofReal dist_nonneg] at h1
  have hhi : (geoDist L a.val.1 b.val.1).toReal ≤ 2 * dist a.val.1 b.val.1 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsp.2 a.val.1 a.val.2 b.val.1 b.val.2)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  exact ⟨hlo, hhi⟩

private noncomputable instance instMetricSpaceSPVert {X : Type*} [MetricSpace X] {P : Finset X}
    {L : SimpleGraph X} {hsp : IsMetricSpanner P 2 L} : MetricSpace (SPVert P L hsp) where
  dist a b := (geoDist L a.val.1 b.val.1).toReal
  dist_self a := by simp
  dist_comm a b := by rw [geoDist_comm]
  dist_triangle a b c := by
    have hfin := ENNReal.add_ne_top.mpr ⟨spVert_geoDist_ne_top a b, spVert_geoDist_ne_top b c⟩
    have h1 := ENNReal.toReal_mono hfin (graphDist_triangle L _ a.val.1 b.val.1 c.val.1)
    rwa [ENNReal.toReal_add (spVert_geoDist_ne_top a b) (spVert_geoDist_ne_top b c)] at h1
  eq_of_dist_eq_zero {a b} h := by
    have hlo := (spVert_dist_bounds a b).1
    have hd0 : dist a.val.1 b.val.1 = 0 := le_antisymm (by linarith) dist_nonneg
    have hval : a.val.1 = b.val.1 := dist_eq_zero.mp hd0
    cases a; cases b; congr; exact Subtype.ext hval

private def spVertEquiv {X : Type*} [MetricSpace X] {P : Finset X} {L : SimpleGraph X}
    (hsp : IsMetricSpanner P 2 L) : P ≃ SPVert P L hsp where
  toFun := SPVert.mk
  invFun := SPVert.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem spVert_dist_eq {X : Type*} [MetricSpace X] {P : Finset X} {L : SimpleGraph X}
    {hsp : IsMetricSpanner P 2 L} (a b : SPVert P L hsp) :
    dist a b = (geoDist L a.val.1 b.val.1).toReal :=
  rfl

private theorem spVert_dist_eq_of_adj {X : Type*} [MetricSpace X] {P : Finset X}
    {L : SimpleGraph X} {hsp : IsMetricSpanner P 2 L} {a b : SPVert P L hsp}
    (hadj : L.Adj a.val.1 b.val.1) :
    dist a b = dist a.val.1 b.val.1 := by
  have hgeo : geoDist L a.val.1 b.val.1 = ENNReal.ofReal (dist a.val.1 b.val.1) :=
    le_antisymm (geoDist_adj_le hadj) (ofReal_dist_le_geoDist L _ _)
  rw [spVert_dist_eq, hgeo, ENNReal.toReal_ofReal dist_nonneg]

end ShortestPathMetric

section Lemma210

variable {X : Type*} [MetricSpace X]

/-- **Lemma 2.10 (`lem:inv-implies-light`)**: if `S` is the `ε`-net-tree spanner of a net
hierarchy `N` on a `(1, 2^k)`-bounded point set in a metric space of doubling dimension `d`,
`0 < ε ≤ 1 / 3`, `L ≤ S`, and Invariants 2.7 and 2.8 hold, then `L` has lightness at most
`(40000 / ε) ^ (22 * d)`. -/
theorem inv_implies_lightness {d k : ℕ} (hd : HasDoublingDim X d)
    (N : NetHierarchy X k) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    {L : SimpleGraph X} (hLS : L ≤ netTreeSpanner N ε)
    (hstretch : InvStretch (netTreeSpanner N ε) L ε)
    (hlight : InvLight L ε) :
    HasLightness N.points L ((40000 / ε) ^ (22 * d)) := by
  classical
  let P := N.points
  let S := netTreeSpanner N ε
  have hε1 : ε ≤ 1 := by linarith
  have hsp3 : IsMetricSpanner P (1 + 3 * ε) L :=
    invStretch_implies_spanner N hε0 hε1 hbnd hLS hstretch
  have hsp2 : IsMetricSpanner P 2 L :=
    ⟨hsp3.1, fun u hu v hv ↦ (hsp3.2 u hu v hv).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)]))⟩
  -- Handle `P.card ≤ 1` directly: `L` has no edges, so `geoEdgeWeightSum L = 0`.
  by_cases hsmall : P.card ≤ 1
  · have hempty : L.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro he
        have hadj := L.mem_edgeSet.mp he
        obtain ⟨hu, hv⟩ := hsp2.1 hadj
        exact hadj.ne (Finset.card_le_one.mp hsmall u hu v hv)
    have : Fintype L.edgeSet := by rw [hempty]; infer_instance
    have hfin0 : L.edgeFinset = ∅ := by
      ext e; simp [SimpleGraph.mem_edgeFinset, hempty]
    rw [hasLightness_iff, geoEdgeWeightSum_eq_edgeWeightSum]
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hfin0, Finset.sum_empty]
    exact mul_nonneg (by positivity) (mstWeight_nonneg P)
  have hP_ge2 : 2 ≤ P.card := by omega
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hntX : Nontrivial X := by
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    exact ⟨⟨u, v, hne⟩⟩
  have hd1 : 1 ≤ d := hd.one_le_of_nontrivial
  -- Equip `V := SPVert P L hsp2` with `Fintype`, `Nonempty`, and doubling dimension `4 * d`.
  let V := SPVert P L hsp2
  let eqv : P ≃ V := spVertEquiv hsp2
  have : Fintype V := Fintype.ofEquiv P eqv
  have : Nonempty P := hP_ne.to_subtype
  have : Nonempty V := ⟨eqv (Classical.arbitrary P)⟩
  have hd_P : HasDoublingDim P (2 * d) := hd.subtype (P : Set X)
  have hd_V : HasDoublingDim V (4 * d) := by
    have h4 : 2 * (2 * d) = 4 * d := by omega
    rw [← h4]
    exact hasDoublingDim_of_stretch_le_two hd_P eqv le_rfl
      (fun x y ↦ (spVert_dist_bounds (eqv x) (eqv y)).1)
      (fun x y ↦ (spVert_dist_bounds (eqv x) (eqv y)).2)
  -- Run the greedy `(1 + ε / 3)`-spanner `H_hat` on `(V, δ_L)`.
  let es := sortedEdgeList V
  have hes : IsSortedEdgeList es := sortedEdgeList_isSorted
  let H_hat := greedySpanner (ε / 3) es
  let T_hat := kruskalMST es
  have hBLW : SimpleGraph.edgeWeightSum H_hat distWeight ≤
      (10000 / (ε / 3)) ^ (5 * (4 * d)) * SimpleGraph.edgeWeightSum T_hat distWeight :=
    greedySpanner_lightness_le hd_V (by positivity) (by linarith) hes
  -- Step 1: `w_{δ_L}(T_hat) ≤ 2 * mstWeight P`.
  have hThat_le : SimpleGraph.edgeWeightSum T_hat distWeight ≤ 2 * mstWeight P := by
    let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
    obtain ⟨T_orig, hT_orig⟩ := SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := P)) wP
    have hT_orig_wt : SimpleGraph.edgeWeightSum T_orig wP = mstWeight P :=
      edgeWeightSum_eq_mstWeight_of_isMST hT_orig
    let T_map : SimpleGraph V := T_orig.map eqv.toEmbedding
    have hT_map_tree : T_map.IsTree := by
      let iso : T_orig ≃g T_map :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro a b
            constructor
            · rintro ⟨_, x, y, hxy, hx, hy⟩
              rw [← eqv.injective hx, ← eqv.injective hy]; exact hxy
            · intro hab
              exact ⟨fun h ↦ hab.ne (eqv.injective h), a, b, hab, rfl, rfl⟩ }
      exact iso.isTree_iff.mp hT_orig.1.2
    have hT_hat_mst : SimpleGraph.IsMST (⊤ : SimpleGraph V) distWeight T_hat := kruskalMST_isMST hes
    have hle1 : SimpleGraph.edgeWeightSum T_hat distWeight ≤
        SimpleGraph.edgeWeightSum T_map distWeight :=
      hT_hat_mst.2 T_map ⟨le_top, hT_map_tree⟩
    have himg : T_map.edgeFinset = T_orig.edgeFinset.image (Sym2.map eqv) := by
      ext f
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      induction f using Sym2.ind with
      | _ a b =>
        constructor
        · intro hf
          obtain ⟨_, x, y, hxy, rfl, rfl⟩ := T_map.mem_edgeSet.mp hf
          exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr (T_orig.mem_edgeSet.mpr hxy),
            by simp [Sym2.map_mk]⟩
        · rintro ⟨e, he, hmap⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : T_orig.Adj x y := T_orig.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
            rw [← hmap, Sym2.map_mk]
            exact T_map.mem_edgeSet.mpr ⟨fun h ↦ hxy.ne (eqv.injective h), x, y, hxy, rfl, rfl⟩
    have hle2 : SimpleGraph.edgeWeightSum T_map distWeight ≤
        2 * SimpleGraph.edgeWeightSum T_orig wP := by
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
        himg, Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective eqv.injective h), Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, distWeight_mk, wP]
        exact (spVert_dist_bounds (eqv x) (eqv y)).2
    linarith
  -- Step 2: Automatic subgraph property `H_hat ≤ L`!
  have hHhat_sub_L : ∀ ⦃a b : V⦄, H_hat.Adj a b → L.Adj a.val.1 b.val.1 := by
    intro a b hadj
    by_contra hnotL
    obtain ⟨idx, hidx, hidxeq, hgt⟩ := greedySpanner_edge_witness hes hadj
    have hreachL : L.Reachable a.val.1 b.val.1 := by
      rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
        (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact (spVert_geoDist_ne_top a b).lt_top
    obtain ⟨p, -, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist hsp2.1
      (fun _ _ _ ↦ distWeight_nonneg _) hreachL
    have hp_split : ∀ {u₀ v₀ : X} (q : L.Walk u₀ v₀), u₀ ≠ v₀ → ¬ L.Adj u₀ v₀ →
        ∃ (w : X) (h1 : L.Adj u₀ w) (rest : L.Walk w v₀),
          q = SimpleGraph.Walk.cons h1 rest ∧ 0 < SimpleGraph.walkLength distWeight rest := by
      intro u₀ v₀ q hne_uv hnot_uv
      cases q with
      | nil => exact (hne_uv rfl).elim
      | @cons _ w _ h1 rest =>
        cases rest with
        | nil => exact (hnot_uv h1).elim
        | @cons _ z _ h2 rest2 =>
          refine ⟨w, h1, SimpleGraph.Walk.cons h2 rest2, rfl, ?_⟩
          rw [SimpleGraph.walkLength_cons, distWeight_mk]
          have h2p : 0 < dist w z := dist_pos.mpr h2.ne
          have hnn := SimpleGraph.walkLength_nonneg distWeight
            (fun _ _ _ ↦ distWeight_nonneg _) rest2
          linarith
    have hab_val_ne : a.val.1 ≠ b.val.1 := fun h ↦
      hadj.ne (by cases a; cases b; congr; exact Subtype.ext h)
    have hp_walkLen : SimpleGraph.walkLength distWeight p = dist a b := by
      have h1 := walkWeightENN_ofReal_eq (w := distWeight) (fun _ _ _ ↦ distWeight_nonneg _) p
      rw [hp_eq] at h1
      have hnn : 0 ≤ SimpleGraph.walkLength distWeight p :=
        SimpleGraph.walkLength_nonneg distWeight (fun _ _ _ ↦ distWeight_nonneg _) p
      rw [spVert_dist_eq, geoDist_eq_graphDist, h1, ENNReal.toReal_ofReal hnn]
    have hstep_walk : ∀ {x y : X} (hx : x ∈ P) (hy : y ∈ P) (q : L.Walk x y),
        SimpleGraph.walkLength distWeight q < dist a b →
        geoDist (greedyPrefix (ε / 3) es idx) (eqv ⟨x, hx⟩) (eqv ⟨y, hy⟩) ≤
          ENNReal.ofReal ((1 + ε / 3) * SimpleGraph.walkLength distWeight q) := by
      intro x y hx hy q
      induction q with
      | nil => intro _; simp
      | @cons u v w huv rest ih =>
        intro hq_lt
        have hv : v ∈ P := (hsp2.1 huv).2
        have huv_pos : 0 < dist u v := dist_pos.mpr huv.ne
        have hrest_nn : 0 ≤ SimpleGraph.walkLength distWeight rest :=
          SimpleGraph.walkLength_nonneg distWeight (fun _ _ _ ↦ distWeight_nonneg _) rest
        rw [SimpleGraph.walkLength_cons, distWeight_mk] at hq_lt ⊢
        have huv_lt : dist (eqv ⟨u, hx⟩) (eqv ⟨v, hv⟩) < dist a b := by
          rw [spVert_dist_eq_of_adj huv]; change dist u v < dist a b; linarith
        have huv_ne : eqv ⟨u, hx⟩ ≠ eqv ⟨v, hv⟩ := fun h ↦
          huv.ne (congrArg Subtype.val (eqv.injective h))
        have hmem_es : s(eqv ⟨u, hx⟩, eqv ⟨v, hv⟩) ∈ es :=
          (hes.2.2 _).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr huv_ne)
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_es
        have hj_lt : j < idx := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · have heq_w : distWeight s(eqv ⟨u, hx⟩, eqv ⟨v, hv⟩) = distWeight s(a, b) := by
              rw [← hjeq, hidxeq]
            rw [distWeight_mk, distWeight_mk] at heq_w; linarith
          · have hle_w := List.pairwise_iff_getElem.mp hes.2.1 idx j hidx hj hlt
            rw [hidxeq, hjeq, distWeight_mk, distWeight_mk] at hle_w; linarith
        have htake : s(eqv ⟨u, hx⟩, eqv ⟨v, hv⟩) ∈ es.take idx :=
          List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simpa using hjeq⟩
        have h1 : geoDist (greedyPrefix (ε / 3) es idx) (eqv ⟨u, hx⟩) (eqv ⟨v, hv⟩) ≤
            ENNReal.ofReal ((1 + ε / 3) * dist u v) := by
          have hraw := greedyPrefix_stretch_of_mem_take (by positivity : 0 ≤ ε / 3) htake huv_ne
          rw [spVert_dist_eq_of_adj huv] at hraw
          exact hraw
        have h2 := ih hv hy (by linarith)
        refine (graphDist_triangle _ _ _ (eqv ⟨v, hv⟩) _).trans ((add_le_add h1 h2).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨w, h1, rest, hp, hrest_pos⟩ := hp_split p hab_val_ne hnotL
    have hw : w ∈ P := (hsp2.1 h1).2
    have h1_pos : 0 < dist a.val.1 w := dist_pos.mpr h1.ne
    rw [hp, SimpleGraph.walkLength_cons, distWeight_mk] at hp_walkLen
    have hpart1 : geoDist (greedyPrefix (ε / 3) es idx) a (eqv ⟨w, hw⟩) ≤
        ENNReal.ofReal ((1 + ε / 3) * dist a.val.1 w) := by
      have h := hstep_walk a.val.2 hw h1.toWalk (by
        rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero, distWeight_mk]
        linarith)
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero, distWeight_mk] at h
      exact h
    have hpart2 : geoDist (greedyPrefix (ε / 3) es idx) (eqv ⟨w, hw⟩) b ≤
        ENNReal.ofReal ((1 + ε / 3) * SimpleGraph.walkLength distWeight rest) :=
      hstep_walk hw b.val.2 rest (by linarith)
    have htot : geoDist (greedyPrefix (ε / 3) es idx) a b ≤
        ENNReal.ofReal ((1 + ε / 3) * dist a b) := by
      refine (graphDist_triangle _ _ a (eqv ⟨w, hw⟩) b).trans
        ((add_le_add hpart1 hpart2).trans ?_)
      have hnn := SimpleGraph.walkLength_nonneg distWeight
        (fun _ _ _ ↦ distWeight_nonneg _) rest
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    exact not_lt_of_ge htot hgt
  -- Step 3: Lift `L` to a graph `L_V` on `V` (`geoEdgeWeightSum L = edgeWeightSum L_V distWeight`).
  let L_V : SimpleGraph V := L.comap (fun a : V ↦ a.val.1)
  have hL_edge_fin : L.edgeSet.Finite := by
    have hsub : L.edgeSet ⊆ ((P ×ˢ P).image fun p ↦ s(p.1, p.2) : Finset (Sym2 X)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := hsp2.1 (L.mem_edgeSet.mp he)
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
    exact (Finset.finite_toSet _).subset hsub
  have : Fintype L.edgeSet := hL_edge_fin.fintype
  have hLV_wt_eq : geoEdgeWeightSum L = SimpleGraph.edgeWeightSum L_V distWeight := by
    rw [geoEdgeWeightSum_eq_edgeWeightSum]
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    let f : Sym2 V → Sym2 X := Sym2.map fun a : V ↦ a.val.1
    have hfinj : Function.Injective f := Sym2.map.injective fun a b h ↦ by
      cases a; cases b; congr; exact Subtype.ext h
    have himg : L.edgeFinset = L_V.edgeFinset.image f := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · intro he
          have hadj := L.mem_edgeSet.mp he
          obtain ⟨hu, hv⟩ := hsp2.1 hadj
          exact ⟨s(eqv ⟨u, hu⟩, eqv ⟨v, hv⟩),
            SimpleGraph.mem_edgeFinset.mpr (L_V.mem_edgeSet.mpr hadj),
            by simp [f, Sym2.map_mk, eqv, spVertEquiv]⟩
        · rintro ⟨e', he', hfeq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hadj : L.Adj a.val.1 b.val.1 :=
              L_V.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he')
            rw [← hfeq]
            simpa [f, Sym2.map_mk] using L.mem_edgeSet.mpr hadj
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : L.Adj a.val.1 b.val.1 := L_V.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      simp only [f, Sym2.map_mk, distWeight_mk]
      exact (spVert_dist_eq_of_adj hadj).symm
  -- Step 4: Charge each `e ∈ L_V.edgeFinset` to a same-scale edge `charge e ∈ H_hat.edgeFinset`.
  have hcharge_ex : ∀ e ∈ L_V.edgeFinset, ∃ f ∈ H_hat.edgeFinset,
      ∃ u v u' v' : V, e = s(u, v) ∧ f = s(u', v') ∧
        edgeScale u.val.1 v.val.1 = edgeScale u'.val.1 v'.val.1 ∧
        dist u.val.1 u'.val.1 ≤ 3 * (2 : ℝ) ^ edgeScale u'.val.1 v'.val.1 ∧
        dist v.val.1 u'.val.1 ≤ 3 * (2 : ℝ) ^ edgeScale u'.val.1 v'.val.1 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have habL : L.Adj a.val.1 b.val.1 := L_V.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      by_cases habH : H_hat.Adj a b
      · exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr (H_hat.mem_edgeSet.mpr habH),
          a, b, a, b, rfl, rfl, rfl, by simp,
          by
            have h1 := dist_le_two_pow_edgeScale a.val.1 b.val.1
            have h2 : (0 : ℝ) < (2 : ℝ) ^ edgeScale a.val.1 b.val.1 := by positivity
            rw [dist_comm]; linarith⟩
      · have hne : a ≠ b := fun h ↦ habL.ne (congrArg (fun z : V ↦ z.val.1) h)
        have hmem_es : s(a, b) ∈ es := (hes.2.2 _).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr hne)
        obtain ⟨idx, hidx, hidxeq⟩ := List.getElem_of_mem hmem_es
        have hle_geo : geoDist (greedyPrefix (ε / 3) es idx) a b ≤
            ENNReal.ofReal ((1 + ε / 3) * dist a b) := by
          by_contra hlt; push Not at hlt
          have hin : s(a, b) ∈ (greedyPrefix (ε / 3) es (idx + 1)).edgeSet := by
            rw [greedyPrefix_succ (ε / 3) hidx, hidxeq, stepGreedy_mk]
            simp only [hlt, ↓reduceIte]
            exact (SimpleGraph.sup_adj _ _ a b).mpr
              (Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
          have hinH : s(a, b) ∈ H_hat.edgeSet :=
            SimpleGraph.edgeSet_mono
              (greedyPrefix_le_greedySpanner (ε / 3) (Nat.succ_le_of_lt hidx)) hin
          exact habH (H_hat.mem_edgeSet.mp hinH)
        have hreach : (greedyPrefix (ε / 3) es idx).Reachable a b := by
          rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
            (fun _ _ ↦ ENNReal.ofReal_ne_top)]
          exact lt_of_le_of_lt hle_geo ENNReal.ofReal_lt_top
        obtain ⟨q, -, hq_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
          (P := Finset.univ) (fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun _ _ _ ↦ distWeight_nonneg _) hreach
        have hq_len : SimpleGraph.walkLength distWeight q ≤ (1 + ε / 3) * dist a.val.1 b.val.1 := by
          have h1 := walkWeightENN_ofReal_eq (w := distWeight) (fun _ _ _ ↦ distWeight_nonneg _) q
          rw [hq_eq] at h1
          have h2 : ENNReal.ofReal (SimpleGraph.walkLength distWeight q) ≤
              ENNReal.ofReal ((1 + ε / 3) * dist a.val.1 b.val.1) := by
            rw [← h1, ← spVert_dist_eq_of_adj habL]; exact hle_geo
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
        -- Every edge on `q` has length `≤ dist a b`, hence scale `≤ edgeScale a.val b.val`.
        have hq_edge_le : ∀ e' ∈ q.edges, ∀ x y : V, e' = s(x, y) →
            H_hat.Adj x y ∧ dist x.val.1 y.val.1 ≤ dist a.val.1 b.val.1 := by
          intro e' he' x y hxyeq
          have hin_k : s(x, y) ∈ (greedyPrefix (ε / 3) es idx).edgeSet :=
            hxyeq ▸ q.edges_subset_edgeSet he'
          have hin_H : H_hat.Adj x y := H_hat.mem_edgeSet.mp
            (SimpleGraph.edgeSet_mono (greedyPrefix_le_greedySpanner (ε / 3) hidx.le) hin_k)
          have htake := greedyPrefix_edgeSet_subset (ε / 3) es idx s(x, y) hin_k
          obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem htake
          have hj_lt : j < idx := by simp at hj_len; omega
          have hget : es[j]'(lt_trans hj_lt hidx) = s(x, y) := by simpa using hj_eq
          have hle_w := List.pairwise_iff_getElem.mp hes.2.1 j idx (lt_trans hj_lt hidx) hidx hj_lt
          rw [hget, hidxeq, distWeight_mk, distWeight_mk,
            spVert_dist_eq_of_adj (hHhat_sub_L hin_H), spVert_dist_eq_of_adj habL] at hle_w
          exact ⟨hin_H, hle_w⟩
        -- Some edge on `q` has scale `edgeScale a.val b.val` (else contradicts `hlight`).
        have hex_same : ∃ x y : V, s(x, y) ∈ q.edges ∧
            H_hat.Adj x y ∧ edgeScale x.val.1 y.val.1 = edgeScale a.val.1 b.val.1 ∧
            dist a.val.1 x.val.1 ≤ (1 + ε / 3) * dist a.val.1 b.val.1 := by
          by_contra hnone; push Not at hnone
          have hall_lt : ∀ {c d : V} (r : (greedyPrefix (ε / 3) es idx).Walk c d),
              (∀ e' ∈ r.edges, ∀ x y : V, e' = s(x, y) →
                H_hat.Adj x y ∧ edgeScale x.val.1 y.val.1 < edgeScale a.val.1 b.val.1) →
              geoDist (edgesBelowScale L (edgeScale a.val.1 b.val.1)) c.val.1 d.val.1 ≤
                ENNReal.ofReal (SimpleGraph.walkLength distWeight r) := by
            intro c d r hr
            induction r with
            | nil => simp
            | @cons x y z hxy rest ihr =>
              obtain ⟨hHxy, hsc⟩ := hr s(x, y) (by simp) x y rfl
              have hLxy : (edgesBelowScale L (edgeScale a.val.1 b.val.1)).Adj x.val.1 y.val.1 :=
                ⟨hHhat_sub_L hHxy, hsc⟩
              have hstep : geoDist (edgesBelowScale L (edgeScale a.val.1 b.val.1)) x.val.1 y.val.1 ≤
                  ENNReal.ofReal (dist x y) := by
                refine (graphDist_adj_le _ hLxy).trans ?_
                rw [distWeight_mk, spVert_dist_eq_of_adj (hHhat_sub_L hHxy)]
              have hrest := ihr fun e' he' u' v' huv' ↦
                hr e' (List.mem_cons_of_mem _ he') u' v' huv'
              rw [SimpleGraph.walkLength_cons, distWeight_mk]
              have hnn := SimpleGraph.walkLength_nonneg distWeight
                (fun _ _ _ ↦ distWeight_nonneg _) rest
              refine (graphDist_triangle _ _ _ y.val.1 _).trans ((add_le_add hstep hrest).trans ?_)
              rw [← ENNReal.ofReal_add dist_nonneg hnn]
          have hq_all_lt : ∀ e' ∈ q.edges, ∀ x y : V, e' = s(x, y) →
              H_hat.Adj x y ∧ edgeScale x.val.1 y.val.1 < edgeScale a.val.1 b.val.1 := by
            intro e' he' x y hxyeq
            obtain ⟨hHxy, hdle⟩ := hq_edge_le e' he' x y hxyeq
            refine ⟨hHxy, lt_of_le_of_ne ?_ ?_⟩
            · exact edgeScale_le_iff.mpr (hdle.trans (dist_le_two_pow_edgeScale a.val.1 b.val.1))
            · intro hsc_eq
              have hx_supp : x ∈ q.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges q (hxyeq ▸ he')
              have hdist_ax : dist a.val.1 x.val.1 ≤ SimpleGraph.walkLength distWeight q := by
                have htake_le : ∀ {c d : V} (r : (greedyPrefix (ε / 3) es idx).Walk c d),
                    x ∈ r.support → dist c.val.1 x.val.1 ≤ SimpleGraph.walkLength distWeight r := by
                  intro c d r hxr
                  induction r with
                  | @nil u =>
                    have hxu : x = u := by simpa using hxr
                    subst hxu; simp
                  | @cons u v w huv rest ihr =>
                    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hxr
                    rw [SimpleGraph.walkLength_cons, distWeight_mk]
                    have hnn := SimpleGraph.walkLength_nonneg distWeight
                      (fun _ _ _ ↦ distWeight_nonneg _) rest
                    rcases hxr with rfl | hrest
                    · rw [dist_self]; positivity
                    · have h1 := ihr hrest
                      have h2 : dist u.val.1 v.val.1 ≤ dist u v := (spVert_dist_bounds u v).1
                      have htri := dist_triangle u.val.1 v.val.1 x.val.1
                      linarith
                exact htake_le q hx_supp
              exact not_le_of_gt (hnone x y (hxyeq ▸ he') hHxy hsc_eq) (hdist_ax.trans hq_len)
          have hbad : distStar L a.val.1 b.val.1 ≤
              ENNReal.ofReal ((1 + ε / 3) * dist a.val.1 b.val.1) :=
            (hall_lt q hq_all_lt).trans (ENNReal.ofReal_le_ofReal hq_len)
          exact not_lt_of_ge hbad (hlight habL)
        obtain ⟨u', v', _, hH', hsc_eq, hdist_au'⟩ := hex_same
        have hsc_le : dist a.val.1 b.val.1 ≤ (2 : ℝ) ^ edgeScale u'.val.1 v'.val.1 := by
          rw [hsc_eq]; exact dist_le_two_pow_edgeScale a.val.1 b.val.1
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ edgeScale u'.val.1 v'.val.1 := by positivity
        refine ⟨s(u', v'), SimpleGraph.mem_edgeFinset.mpr (H_hat.mem_edgeSet.mpr hH'),
          a, b, u', v', rfl, rfl, hsc_eq.symm, ?_, ?_⟩
        · nlinarith
        · have htri := dist_triangle b.val.1 a.val.1 u'.val.1
          rw [dist_comm b.val.1 a.val.1] at htri
          nlinarith
  choose charge hcharge_H cu cv cu' cv' hce hcf hc_scale hc_du hc_dv using hcharge_ex
  -- Step 5: Bound each fiber of `charge` via `card_scale_edges_endpoints_le`.
  let fiber : Sym2 V → Finset (Sym2 V) := fun f ↦
    L_V.edgeFinset.attach.filter (fun p ↦ charge p.1 p.2 = f) |>.image Subtype.val
  have hfiber_wt : ∀ f ∈ H_hat.edgeFinset,
      ∑ e ∈ fiber f, distWeight e ≤ 2 * (2560 / ε) ^ (2 * d) * distWeight f := by
    intro f hfH
    induction f using Sym2.ind with
    | _ a' b' =>
      have hab'H : H_hat.Adj a' b' := H_hat.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hfH)
      have hab'L : L.Adj a'.val.1 b'.val.1 := hHhat_sub_L hab'H
      let s := edgeScale a'.val.1 b'.val.1
      have hs_le_k : s ≤ k :=
        edgeScale_le_iff.mpr (hbnd.2 a'.val.1 a'.val.2 b'.val.1 b'.val.2)
      obtain ⟨V_s, hVs_mem, hVs_card⟩ :=
        card_scale_edges_endpoints_le hd N hε0 (by norm_num : (1 : ℝ) ≤ 4) hbnd a'.val.1 s hs_le_k
      have hVs_bound : (V_s.card : ℝ) ≤ (2560 / ε) ^ d := by
        have hnc : 0 ≤ 32 * 4 * netSpannerConst ε := by
          have := netSpannerConst_pos hε0; positivity
        refine hVs_card.trans (pow_le_pow_left₀ hnc ?_ d)
        rw [netSpannerConst_eq]
        have h512 : (512 : ℝ) ≤ 512 / ε := by rw [le_div_iff₀ hε0]; nlinarith
        have hlin : 32 * 4 * (4 + 16 / ε) = 512 + 2048 / ε := by ring
        have h2560 : 2560 / ε = 512 / ε + 2048 / ε := by ring
        linarith
      have hfiber_sub : ∀ e ∈ fiber s(a', b'),
          distWeight e ≤ (2 : ℝ) ^ s ∧
          ∃ x y : V, e = s(x, y) ∧ x.val.1 ∈ V_s ∧ y.val.1 ∈ V_s := by
        intro e he
        obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp he
        have hp_eq : charge p.1 p.2 = s(a', b') := (Finset.mem_filter.mp hp_f).2
        have hp_cf := hcf p.1 p.2
        rw [hp_eq] at hp_cf
        have hce_p := hce p.1 p.2
        have hpL : L.Adj (cu p.1 p.2).val.1 (cv p.1 p.2).val.1 :=
          L_V.mem_edgeSet.mp (hce_p ▸ SimpleGraph.mem_edgeFinset.mp p.2)
        have hpS : S.Adj (cu p.1 p.2).val.1 (cv p.1 p.2).val.1 := hLS hpL
        have hsc_p : edgeScale (cu p.1 p.2).val.1 (cv p.1 p.2).val.1 = s := by
          rw [hc_scale p.1 p.2]
          rcases Sym2.eq_iff.mp hp_cf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
          · rw [← h1, ← h2, edgeScale_comm]
        have hdist_u_a' : dist (cu p.1 p.2).val.1 a'.val.1 ≤ 4 * (2 : ℝ) ^ s := by
          rcases Sym2.eq_iff.mp hp_cf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h := hc_du p.1 p.2; rw [← h1, ← h2] at h
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
          · have h1' := hc_du p.1 p.2; rw [← h1, ← h2, edgeScale_comm] at h1'
            have hba : dist b'.val.1 a'.val.1 ≤ (2 : ℝ) ^ s := by
              rw [dist_comm]; exact dist_le_two_pow_edgeScale a'.val.1 b'.val.1
            linarith [dist_triangle (cu p.1 p.2).val.1 b'.val.1 a'.val.1]
        have hdist_v_a' : dist (cv p.1 p.2).val.1 a'.val.1 ≤ 4 * (2 : ℝ) ^ s := by
          rcases Sym2.eq_iff.mp hp_cf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h := hc_dv p.1 p.2; rw [← h1, ← h2] at h
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
          · have h1' := hc_dv p.1 p.2; rw [← h1, ← h2, edgeScale_comm] at h1'
            have hba : dist b'.val.1 a'.val.1 ≤ (2 : ℝ) ^ s := by
              rw [dist_comm]; exact dist_le_two_pow_edgeScale a'.val.1 b'.val.1
            linarith [dist_triangle (cv p.1 p.2).val.1 b'.val.1 a'.val.1]
        exact ⟨by
            rw [hce_p, distWeight_mk, spVert_dist_eq_of_adj hpL, ← hsc_p]
            exact dist_le_two_pow_edgeScale _ _,
          cu p.1 p.2, cv p.1 p.2, hce_p, (hVs_mem hpS hsc_p hdist_u_a' hdist_v_a').1,
          (hVs_mem hpS hsc_p hdist_u_a' hdist_v_a').2⟩
      -- Bound `(fiber s(a', b')).card ≤ V_s.card ^ 2` via `V_s ×ˢ V_s`.
      have hcard_fiber : ((fiber s(a', b')).card : ℝ) ≤ (2560 / ε) ^ (2 * d) := by
        have hpick : ∀ e ∈ fiber s(a', b'), ∃ pr ∈ V_s ×ˢ V_s,
            Sym2.map (fun z : V ↦ z.val.1) e = s(pr.1, pr.2) := by
          intro e he
          obtain ⟨_, x, y, rfl, hx, hy⟩ := hfiber_sub e he
          exact ⟨(x.val.1, y.val.1), Finset.mem_product.mpr ⟨hx, hy⟩, by simp [Sym2.map_mk]⟩
        choose g hg_mem hg_eq using hpick
        have hinj : Set.InjOn (fun q : { e // e ∈ fiber s(a', b') } ↦ g q.1 q.2)
            ((fiber s(a', b')).attach : Set { e // e ∈ fiber s(a', b') }) := by
          intro q₁ _ q₂ _ heq
          dsimp only at heq
          have hmap : Sym2.map (fun z : V ↦ z.val.1) q₁.1 =
              Sym2.map (fun z : V ↦ z.val.1) q₂.1 := by
            rw [hg_eq q₁.1 q₁.2, hg_eq q₂.1 q₂.2, heq]
          have hinj_v : Function.Injective (fun z : V ↦ z.val.1) := fun x y h ↦ by
            cases x; cases y; congr; exact Subtype.ext h
          exact Subtype.ext (Sym2.map.injective hinj_v hmap)
        have hle_nat : (fiber s(a', b')).card ≤ (V_s ×ˢ V_s).card := by
          rw [← Finset.card_attach (s := fiber s(a', b'))]
          exact Finset.card_le_card_of_injOn (fun q ↦ g q.1 q.2) (fun q _ ↦ hg_mem q.1 q.2) hinj
        have hle_r : ((fiber s(a', b')).card : ℝ) ≤ (V_s.card : ℝ) * (V_s.card : ℝ) := by
          have : ((fiber s(a', b')).card : ℝ) ≤ ((V_s ×ˢ V_s).card : ℝ) := by exact_mod_cast hle_nat
          simpa [Finset.card_product] using this
        calc
          ((fiber s(a', b')).card : ℝ) ≤ (V_s.card : ℝ) * (V_s.card : ℝ) := hle_r
          _ ≤ (2560 / ε) ^ d * (2560 / ε) ^ d :=
            mul_le_mul hVs_bound hVs_bound (by positivity) (by positivity)
          _ = (2560 / ε) ^ (2 * d) := by rw [← pow_add, two_mul]
      have h2s_le : (2 : ℝ) ^ s ≤ 2 * distWeight s(a', b') := by
        rw [distWeight_mk, spVert_dist_eq_of_adj hab'L]
        have h1 : 1 ≤ dist a'.val.1 b'.val.1 := hbnd.1 a'.val.1 a'.val.2 b'.val.1 b'.val.2 hab'L.ne
        have hlt := half_two_pow_edgeScale_lt_dist h1
        dsimp [s]; linarith
      have hsum_le : ∑ e ∈ fiber s(a', b'), distWeight e ≤
          ((fiber s(a', b')).card : ℝ) * (2 : ℝ) ^ s := by
        calc
          ∑ e ∈ fiber s(a', b'), distWeight e ≤ ∑ _e ∈ fiber s(a', b'), (2 : ℝ) ^ s :=
            Finset.sum_le_sum fun e he ↦ (hfiber_sub e he).1
          _ = ((fiber s(a', b')).card : ℝ) * (2 : ℝ) ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
      calc
        ∑ e ∈ fiber s(a', b'), distWeight e
          ≤ ((fiber s(a', b')).card : ℝ) * (2 : ℝ) ^ s := hsum_le
        _ ≤ (2560 / ε) ^ (2 * d) * (2 * distWeight s(a', b')) :=
          mul_le_mul hcard_fiber h2s_le (by positivity) (by positivity)
        _ = 2 * (2560 / ε) ^ (2 * d) * distWeight s(a', b') := by ring
  -- Step 6: Sum over all `f ∈ H_hat.edgeFinset` and combine with `hBLW` and `hThat_le`.
  have hLV_sub : L_V.edgeFinset ⊆ H_hat.edgeFinset.biUnion fiber := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨charge e he, hcharge_H e he, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨e, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hLV_sum_le : SimpleGraph.edgeWeightSum L_V distWeight ≤
      2 * (2560 / ε) ^ (2 * d) * SimpleGraph.edgeWeightSum H_hat distWeight := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hbi : ∀ (s : Finset (Sym2 V)),
        ∑ e ∈ s.biUnion fiber, distWeight e ≤ ∑ f ∈ s, ∑ e ∈ fiber f, distWeight e := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 := Finset.sum_union_inter (s₁ := fiber a) (s₂ := s.biUnion fiber) (f := distWeight)
        have h2 : 0 ≤ ∑ e ∈ fiber a ∩ s.biUnion fiber, distWeight e :=
          Finset.sum_nonneg fun e _ ↦ distWeight_nonneg e
        linarith
    have h1 : ∑ e ∈ L_V.edgeFinset, distWeight e ≤
        ∑ e ∈ H_hat.edgeFinset.biUnion fiber, distWeight e :=
      Finset.sum_le_sum_of_subset_of_nonneg hLV_sub fun e _ _ ↦ distWeight_nonneg e
    have h2 := hbi H_hat.edgeFinset
    have h3 : ∑ f ∈ H_hat.edgeFinset, ∑ e ∈ fiber f, distWeight e ≤
        ∑ f ∈ H_hat.edgeFinset, (2 * (2560 / ε) ^ (2 * d) * distWeight f) :=
      Finset.sum_le_sum hfiber_wt
    rw [← Finset.mul_sum] at h3
    exact h1.trans (h2.trans h3)
  have hconst_dom : 4 * (2560 / ε) ^ (2 * d) * (10000 / (ε / 3)) ^ (5 * (4 * d)) ≤
      (40000 / ε) ^ (22 * d) := by
    have h4_pow : (4 : ℝ) ≤ (4 : ℝ) ^ (2 * d) := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have h30k : 10000 / (ε / 3) = 30000 / ε := by ring
    rw [h30k, show 5 * (4 * d) = 20 * d by omega]
    calc
      4 * (2560 / ε) ^ (2 * d) * (30000 / ε) ^ (20 * d)
        ≤ (4 : ℝ) ^ (2 * d) * (2560 / ε) ^ (2 * d) * (30000 / ε) ^ (20 * d) := by
          gcongr
      _ = (10240 / ε) ^ (2 * d) * (30000 / ε) ^ (20 * d) := by
          rw [← mul_pow]; congr 2; ring
      _ ≤ (40000 / ε) ^ (2 * d) * (40000 / ε) ^ (20 * d) :=
          mul_le_mul
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε0.le) _)
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε0.le) _)
            (by positivity) (by positivity)
      _ = (40000 / ε) ^ (22 * d) := by rw [← pow_add]; congr 1; omega
  rw [hasLightness_iff]
  rw [hLV_wt_eq]
  have hw_nn : 0 ≤ mstWeight P := mstWeight_nonneg P
  have hcomb : SimpleGraph.edgeWeightSum L_V distWeight ≤
      4 * (2560 / ε) ^ (2 * d) * (10000 / (ε / 3)) ^ (5 * (4 * d)) * mstWeight P := by
    have h1 := hLV_sum_le
    have h2 : 2 * (2560 / ε) ^ (2 * d) * SimpleGraph.edgeWeightSum H_hat distWeight ≤
        2 * (2560 / ε) ^ (2 * d) *
          ((10000 / (ε / 3)) ^ (5 * (4 * d)) * (2 * mstWeight P)) :=
      mul_le_mul_of_nonneg_left
        (hBLW.trans (mul_le_mul_of_nonneg_left hThat_le (by positivity))) (by positivity)
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hconst_dom hw_nn)

end Lemma210

end Papers.arxiv_2603_23490

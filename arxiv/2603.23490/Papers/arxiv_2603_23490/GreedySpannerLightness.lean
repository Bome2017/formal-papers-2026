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

public import Papers.arxiv_2603_23490.GreedySpannerBase
public import Papers.arxiv_2603_23490.SubdividedTree
public import Papers.arxiv_2603_23490.ClusterTreePotential

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Lightness Bound for the Greedy Spanner in Doubling Metrics ([BLW19])

This module completes the unconditional proof of the [BLW19] lightness bound for the greedy
`(1 + ε)`-spanner in doubling metrics on standard Lean axioms:

* `congruence_class_weight_le`: multi-level telescoping potential analysis over
  `single_level_contraction`, `geoDist_le_extGraphDist`, and `card_scale_slice_in_ball_le`
  for a single geometric congruence class of edge scales.
* `greedySpanner_lightness_le`: for any finite doubling metric `(V, dist)` of doubling dimension
  `d`, `0 < ε ≤ 1 / 2`, and sorted edge list `es`,
  `w(greedySpanner ε es) ≤ (10000 / ε) ^ (5 * d) * w(kruskalMST es)`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section GreedyLightness

variable {V : Type*} [MetricSpace V]

/-- Subgraph of `H` consisting of edges strictly shorter than `L`. -/
private def edgesLt (H : SimpleGraph V) (L : ℝ) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ dist u v < L
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1.ne rfl⟩

private theorem edgesLt_mono {H : SimpleGraph V} {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    edgesLt H L₁ ≤ edgesLt H L₂ :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le h2 h⟩

/-- Every edge of `edgesLt (greedySpanner ε es) L` precedes any edge of length `≥ L` in `es`. -/
private theorem edgesLt_le_greedyPrefix {ε : ℝ} {es : List (Sym2 V)} (hes : IsSortedEdgeList es)
    {k : ℕ} (hk : k < es.length) {L : ℝ} (hL : L ≤ distWeight es[k]) :
    edgesLt (greedySpanner ε es) L ≤ greedyPrefix ε es k := by
  intro a b ⟨hab_H, hab_lt⟩
  have hmem : s(a, b) ∈ es :=
    (hes.2.2 s(a, b)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr hab_H.ne)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have hjk : j < k := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · rw [hjeq, distWeight_mk] at hL; linarith
    · have hle := List.pairwise_iff_getElem.mp hes.2.1 k j hk hj hlt
      rw [hjeq, distWeight_mk] at hle; linarith
  have hpred := mem_greedyPrefix_of_idx_lt hes.1 hj hjk
    (by rw [hjeq]; exact (greedySpanner ε es).mem_edgeSet.mpr hab_H)
  rw [hjeq] at hpred
  exact (greedyPrefix ε es k).mem_edgeSet.mp hpred

/-- Distance between any two vertices is bounded by the total weight of any spanning tree `T`. -/
private theorem dist_le_tree_edgeWeightSum [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : dist u v ≤ SimpleGraph.edgeWeightSum T distWeight := by
  have := Fintype.ofFinite V
  classical
  let p := treePath hT u v
  have h1 : dist u v ≤ SimpleGraph.walkLength distWeight p := dist_le_walkLength_distWeight p
  have hwalk_sum : ∀ {a b : V} (q : T.Walk a b), q.edges.Nodup →
      SimpleGraph.walkLength distWeight q = ∑ e ∈ q.edges.toFinset, distWeight e := by
    intro a b q hnd
    induction q with
    | nil => simp
    | @cons x y _ hadj rest ih =>
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.walkLength_cons, SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  have h2 : SimpleGraph.walkLength distWeight p = ∑ e ∈ p.edges.toFinset, distWeight e :=
    hwalk_sum p (treePath_isPath hT u v).edges_nodup
  have hsub : p.edges.toFinset ⊆ T.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have h3 : ∑ e ∈ p.edges.toFinset, distWeight e ≤ ∑ e ∈ T.edgeFinset, distWeight e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ distWeight_nonneg e
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  linarith

/-- State maintained across levels of a single geometric congruence class at scale `L`. -/
private structure LevelState [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (δ₀ : ℝ) (H : SimpleGraph V) (ε L : ℝ) where
  n : ℕ
  π : SubVert T δ₀ → Fin n
  hsurj : Function.Surjective π
  Ti : SimpleGraph (Fin n)
  hTi : Ti.IsTree
  ω : Fin n → ℝ
  w_e : Sym2 (Fin n) → ℝ
  hω0 : ∀ q, 0 ≤ ω q
  hωδ : ∀ q, ω q ≤ (ε / 50) * L
  hw0 : ∀ f ∈ Ti.edgeSet, 0 ≤ w_e f
  hwδ : ∀ f ∈ Ti.edgeSet, w_e f ≤ δ₀
  hcluster : ∀ x y : SubVert T δ₀, π x = π y →
    graphDist (extGraph T δ₀ (edgesLt H L))
      (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e)) x y ≤
      ENNReal.ofReal (ω (π x))
  hedge : ∀ a b : Fin n, Ti.Adj a b →
    ∃ x y : SubVert T δ₀, π x = a ∧ π y = b ∧
      graphDist (extGraph T δ₀ (edgesLt H L))
        (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e)) x y ≤
        ENNReal.ofReal (w_e s(a, b))

/-- Potential of a `LevelState`: total vertex plus edge weight of its cluster tree. -/
private noncomputable def levelPot [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {δ₀ : ℝ} {H : SimpleGraph V} {ε L : ℝ} (st : LevelState T δ₀ H ε L) : ℝ :=
  treeWeight st.Ti st.ω st.w_e Finset.univ

private theorem levelPot_nonneg [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {δ₀ : ℝ} {H : SimpleGraph V} {ε L : ℝ} (st : LevelState T δ₀ H ε L) :
    0 ≤ levelPot st := by
  unfold levelPot
  rw [treeWeight_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun q _ ↦ st.hω0 q)
    (Finset.sum_nonneg fun e he ↦ st.hw0 e (mem_subEdges.mp he).1)

/-- Tree distance along a single edge `a — c` equals `ω a + ω c + w_e s(a, c)`. -/
private theorem treeDist_of_adj {U : Type*} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ) {a c : U} (hadj : T.Adj a c) :
    treeDist hT ω w_e a c = ω a + ω c + w_e s(a, c) := by
  have := Fintype.ofFinite U
  classical
  have hp_eq : treePath hT a c = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil := by
    have hpath : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [hadj.ne]
    exact (hT.existsUnique_path a c).unique (treePath_isPath hT a c) hpath
  have hverts : pathVerts hT a c = {a, c} := by
    ext z; simp [mem_pathVerts, hp_eq]
  have hedges : subEdges T ({a, c} : Finset U) = {s(a, c)} := by
    ext f
    rw [mem_subEdges, Finset.mem_singleton]
    induction f using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨hf, hsub⟩
        have hx := Finset.mem_insert.mp (hsub x (Sym2.mem_mk_left x y))
        have hy := Finset.mem_insert.mp (hsub y (Sym2.mem_mk_right x y))
        have hne : x ≠ y := (T.mem_edgeSet.mp hf).ne
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp hy]
        · rw [Finset.mem_singleton.mp hx, Sym2.eq_swap]
        · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
          exact (hne rfl).elim
      · intro hf_eq
        rw [hf_eq]
        refine ⟨T.mem_edgeSet.mpr hadj, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  rw [treeDist_eq_treeWeight, treeWeight_eq_sum, hverts, hedges,
    Finset.sum_pair hadj.ne, Finset.sum_singleton]

/-- Graph distances in `extGraph T δ₀ (edgesLt H L)` are bounded above by `treeDist` in the
current cluster tree. -/
private theorem extGraphDist_le_treeDist [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {δ₀ : ℝ} {H : SimpleGraph V} {ε L : ℝ} (st : LevelState T δ₀ H ε L)
    (x y : SubVert T δ₀) :
    graphDist (extGraph T δ₀ (edgesLt H L))
      (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e)) x y ≤
      ENNReal.ofReal (treeDist st.hTi st.ω st.w_e (st.π x) (st.π y)) := by
  let dG := graphDist (extGraph T δ₀ (edgesLt H L))
    (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e))
  suffices hlen : ∀ k : ℕ, ∀ x y : SubVert T δ₀,
      (treePath st.hTi (st.π x) (st.π y)).length = k →
      dG x y ≤ ENNReal.ofReal (treeDist st.hTi st.ω st.w_e (st.π x) (st.π y)) by
    exact hlen _ x y rfl
  intro k
  induction k with
  | zero =>
    intro x y hk
    have heq : st.π x = st.π y := SimpleGraph.Walk.eq_of_length_eq_zero hk
    rw [heq, treeDist_self]
    simpa [heq] using st.hcluster x y heq
  | succ m ih =>
    intro x y hk
    generalize ha_eq : st.π x = a at hk ⊢
    generalize hb_eq : st.π y = b at hk ⊢
    generalize hp : treePath st.hTi a b = p at hk
    cases p with
    | nil => simp at hk
    | @cons _ c _ hadj rest =>
      have hp_path : (SimpleGraph.Walk.cons hadj rest).IsPath := hp ▸ treePath_isPath st.hTi a b
      have hrest_path : rest.IsPath := hp_path.of_cons
      have hrest_eq : rest = treePath st.hTi c b :=
        (st.hTi.existsUnique_path c b).unique hrest_path (treePath_isPath st.hTi c b)
      have hlen_m : (treePath st.hTi c b).length = m := by
        rw [← hrest_eq]
        rw [SimpleGraph.Walk.length_cons] at hk
        omega
      have hc_mem : c ∈ pathVerts st.hTi a b := by
        rw [mem_pathVerts, hp, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support
      have hsplit := treeDist_split st.hTi st.ω st.w_e hc_mem
      have hadj_dist := treeDist_of_adj st.hTi st.ω st.w_e hadj
      have htd_eq : treeDist st.hTi st.ω st.w_e a b =
          st.ω a + st.w_e s(a, c) + treeDist st.hTi st.ω st.w_e c b := by
        linarith
      obtain ⟨x', y', hx', hy', hxy'⟩ := st.hedge a c hadj
      have h1 : dG x x' ≤ ENNReal.ofReal (st.ω a) := by
        have := st.hcluster x x' (ha_eq.trans hx'.symm)
        rwa [ha_eq] at this
      have h3 : dG y' y ≤ ENNReal.ofReal (treeDist st.hTi st.ω st.w_e c b) := by
        have := ih y' y (by rwa [hy', hb_eq])
        rwa [hy', hb_eq] at this
      have htri : dG x y ≤ dG x x' + (dG x' y' + dG y' y) :=
        (graphDist_triangle _ _ x x' y).trans (add_le_add le_rfl (graphDist_triangle _ _ x' y' y))
      have htd_nn : 0 ≤ treeDist st.hTi st.ω st.w_e c b :=
        treeDist_nonneg st.hTi st.hω0 st.hw0 c b
      have hw_nn : 0 ≤ st.w_e s(a, c) := st.hw0 _ (st.Ti.mem_edgeSet.mpr hadj)
      have hω_nn : 0 ≤ st.ω a := st.hω0 _
      refine htri.trans ((add_le_add h1 (add_le_add hxy' h3)).trans ?_)
      rw [← ENNReal.ofReal_add hw_nn htd_nn, ← ENNReal.ofReal_add hω_nn (add_nonneg hw_nn htd_nn)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- Single level transition `L_i → L_{i+1} = g * L_i` along a congruence class. -/
private theorem level_step [Fintype V] {d : ℕ} (hd : HasDoublingDim V d)
    {ε δ₀ L g : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ₀ : 0 < δ₀) (hL : 0 < L)
    (hδL : δ₀ ≤ (ε / 50) * L) (hg : 1000 / ε ≤ g)
    {es : List (Sym2 V)} (hes : IsSortedEdgeList es)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTeq : T = kruskalMST es) (hT : T.IsTree)
    (st : LevelState T δ₀ (greedySpanner ε es) ε L)
    [Fintype (greedySpanner ε es).edgeSet]
    [DecidablePred fun e : Sym2 V ↦
      e ∉ T.edgeFinset ∧ L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L] :
    ∃ st' : LevelState T δ₀ (greedySpanner ε es) ε (g * L),
      (∑ e ∈ (greedySpanner ε es).edgeFinset.filter (fun e ↦
          e ∉ T.edgeFinset ∧ L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L),
        distWeight e) ≤
        2 * (4352 / ε) ^ (2 * d) *
          (3 * L + (2000 / ε) * (levelPot st - levelPot st')) := by
  let H := greedySpanner ε es
  let E_i := H.edgeFinset.filter fun e ↦
    e ∉ T.edgeFinset ∧ L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L
  classical
  let E_proj : Finset (Fin st.n × Fin st.n) :=
    E_i.image fun e ↦ (st.π (Sum.inl e.out.1), st.π (Sum.inl e.out.2))
  have hg2 : 2 ≤ g := by
    have h1 : (2000 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε0]; linarith
    linarith
  have hL_lt_gL : (1 + ε / 16) * L < g * L := by nlinarith
  have hL_le_gL : L ≤ g * L := by nlinarith
  let dG_i := graphDist (extGraph T δ₀ (edgesLt H L))
    (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e))
  let dG_next := graphDist (extGraph T δ₀ (edgesLt H (g * L)))
    (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e))
  have hdG_mono : ∀ x y : SubVert T δ₀, dG_next x y ≤ dG_i x y := fun x y ↦
    graphDist_anti (extGraph_mono δ₀ (edgesLt_mono hL_le_gL)) _ x y
  have hproj_edge : ∀ p ∈ E_proj, ∃ u v : V,
      st.π (Sum.inl u) = p.1 ∧ st.π (Sum.inl v) = p.2 ∧
      L ≤ dist u v ∧ dist u v < (1 + ε / 16) * L ∧
      (1 + ε) * L < treeDist st.hTi st.ω st.w_e p.1 p.2 ∧
      dG_next (Sum.inl u) (Sum.inl v) ≤ ENNReal.ofReal ((1 + ε / 16) * L) := by
    intro p hp
    obtain ⟨e, he_Ei, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨heH, he_notT, he_lo, he_hi⟩ := Finset.mem_filter.mp he_Ei
    let u := e.out.1
    let v := e.out.2
    have huv_eq : s(u, v) = e := Quot.out_eq e
    have huv_H : H.Adj u v := H.mem_edgeSet.mp (huv_eq.symm ▸ SimpleGraph.mem_edgeFinset.mp heH)
    have huv_notT : ¬ (kruskalMST es).Adj u v := fun h ↦
      he_notT (SimpleGraph.mem_edgeFinset.mpr (hTeq ▸ huv_eq ▸ (kruskalMST es).mem_edgeSet.mpr h))
    have hduv_lo : L ≤ dist u v := by rwa [← distWeight_mk, huv_eq]
    have hduv_hi : dist u v < (1 + ε / 16) * L := by rwa [← distWeight_mk, huv_eq]
    obtain ⟨k, hk, hkeq, _⟩ := greedySpanner_edge_witness hes huv_H
    have hcyc := greedy_cycle_property hes hk hkeq huv_H huv_notT
    have hsub_lt : edgesLt H L ≤ greedyPrefix ε es k :=
      edgesLt_le_greedyPrefix hes hk (by rw [hkeq, huv_eq]; exact he_lo)
    have hgeo_lt : ENNReal.ofReal ((1 + ε) * L) < geoDist (T ⊔ edgesLt H L) u v := by
      have h1 : ENNReal.ofReal ((1 + ε) * L) ≤ ENNReal.ofReal ((1 + ε) * dist u v) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      have h2 : geoDist (kruskalMST es ⊔ greedyPrefix ε es k) u v ≤ geoDist (T ⊔ edgesLt H L) u v :=
        graphDist_anti (hTeq ▸ sup_le_sup_left hsub_lt _) _ u v
      exact lt_of_le_of_lt h1 (hcyc.trans_le h2)
    have hbridge := geoDist_le_extGraphDist hT δ₀ (edgesLt H L) u v
    have htd_bound := extGraphDist_le_treeDist st (Sum.inl u) (Sum.inl v)
    have htd_lt :
        (1 + ε) * L < treeDist st.hTi st.ω st.w_e (st.π (Sum.inl u)) (st.π (Sum.inl v)) := by
      have hlt_enn : ENNReal.ofReal ((1 + ε) * L) <
          ENNReal.ofReal (treeDist st.hTi st.ω st.w_e (st.π (Sum.inl u)) (st.π (Sum.inl v))) :=
        hgeo_lt.trans_le (hbridge.trans htd_bound)
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_lt_of_le (by positivity)
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt_enn).le)).mp hlt_enn
    have hadj_next : (extGraph T δ₀ (edgesLt H (g * L))).Adj (Sum.inl u) (Sum.inl v) :=
      extGraph_adj_inl δ₀ ⟨huv_H, hduv_hi.trans hL_lt_gL⟩
    have hd_next : dG_next (Sum.inl u) (Sum.inl v) ≤ ENNReal.ofReal ((1 + ε / 16) * L) := by
      refine (graphDist_adj_le _ hadj_next).trans ?_
      rw [extWeight_inl_inl]
      exact ENNReal.ofReal_le_ofReal hduv_hi.le
    exact ⟨u, v, rfl, rfl, hduv_lo, hduv_hi, htd_lt, hd_next⟩
  obtain ⟨nQ, π_step, TQ, rep, ωQ, C_step, hsurj_step, hTQ_tree, hrep, hωQ_bnd, hblocks,
      hcover, hpot_step⟩ :=
    single_level_contraction st.hTi hL hε0 hε2 st.hω0 st.hωδ st.hw0
      (fun f hf ↦ (st.hwδ f hf).trans hδL)
      (fun p hp ↦ (hproj_edge p hp).choose_spec.choose_spec.2.2.2.2.1)
  have hωQ_next : ∀ q : Fin nQ, ωQ q ≤ (ε / 50) * (g * L) := fun q ↦ by
    have h1 := (hωQ_bnd q).2
    have h2 : (20 : ℝ) ≤ (ε / 50) * g := by
      have hm := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ε / 50)
      have heq : (ε / 50) * (1000 / ε) = 20 := by field_simp; ring
      linarith
    nlinarith
  have hcluster_next : ∀ x y : SubVert T δ₀, π_step (st.π x) = π_step (st.π y) →
      dG_next x y ≤ ENNReal.ofReal (ωQ (π_step (st.π x))) := by
    intro x y hπ_eq
    set q := π_step (st.π x)
    have hx_blk : st.π x ∈ Finset.univ.filter fun z ↦ π_step z = q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hy_blk : st.π y ∈ Finset.univ.filter fun z ↦ π_step z = q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_eq.symm⟩
    rcases hblocks q with ⟨u₀, hsing, hωq⟩ | hvb
    · rw [hsing, Finset.mem_singleton] at hx_blk hy_blk
      rw [hωq]
      refine (hdG_mono x y).trans ?_
      simpa [hx_blk] using st.hcluster x y (hx_blk.trans hy_blk.symm)
    · rcases hvb.2.2.2 with ⟨_, hdiam⟩ | ⟨a, b', hab', hverts, hωq⟩ |
        ⟨B₁, B₂, a, b', p, hab', hverts, _, _, _, _, _, _, hrad₁, hrad₂, hωq⟩
      · exact (hdG_mono x y).trans
          ((extGraphDist_le_treeDist st x y).trans
            (ENNReal.ofReal_le_ofReal (hdiam _ hx_blk _ hy_blk)))
      · dsimp at hverts hωq
        rw [hverts] at hx_blk hy_blk
        obtain ⟨u_e, v_e, hu_e, hv_e, _, _, _, hedge_next⟩ := hproj_edge (a, b') hab'
        have hroute : ∀ x₁ y₁ : SubVert T δ₀,
            st.π x₁ ∈ pathVerts st.hTi a b' → st.π y₁ ∈ pathVerts st.hTi a b' →
            st.π y₁ ∈ pathVerts st.hTi (st.π x₁) b' →
            dG_next x₁ y₁ ≤ ENNReal.ofReal (ωQ q) := by
          intro x₁ y₁ hx₁ hy₁ hy₁_after
          have hr1 : dG_next x₁ y₁ ≤
              ENNReal.ofReal (treeDist st.hTi st.ω st.w_e (st.π x₁) (st.π y₁)) :=
            (hdG_mono x₁ y₁).trans (extGraphDist_le_treeDist st x₁ y₁)
          have hr2 : dG_next x₁ y₁ ≤
              ENNReal.ofReal (treeDist st.hTi st.ω st.w_e a (st.π x₁) +
                (1 + ε / 16) * L + treeDist st.hTi st.ω st.w_e (st.π y₁) b') := by
            have htri : dG_next x₁ y₁ ≤
                dG_next x₁ (Sum.inl u_e) + (dG_next (Sum.inl u_e) (Sum.inl v_e) +
                  dG_next (Sum.inl v_e) y₁) :=
              (graphDist_triangle _ _ _ _ _).trans
                (add_le_add le_rfl (graphDist_triangle _ _ _ _ _))
            have ha1 : dG_next x₁ (Sum.inl u_e) ≤
                ENNReal.ofReal (treeDist st.hTi st.ω st.w_e a (st.π x₁)) := by
              refine (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans ?_)
              rw [hu_e, treeDist_comm]
            have ha3 : dG_next (Sum.inl v_e) y₁ ≤
                ENNReal.ofReal (treeDist st.hTi st.ω st.w_e (st.π y₁) b') := by
              refine (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans ?_)
              rw [hv_e, treeDist_comm]
            have hnn1 := treeDist_nonneg st.hTi st.hω0 st.hw0 a (st.π x₁)
            have hnn2 : 0 ≤ (1 + ε / 16) * L := by positivity
            have hnn3 := treeDist_nonneg st.hTi st.hω0 st.hw0 (st.π y₁) b'
            refine htri.trans ((add_le_add ha1 (add_le_add hedge_next ha3)).trans ?_)
            rw [← ENNReal.ofReal_add hnn2 hnn3, ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 hnn3)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have hsp1 := treeDist_split st.hTi st.ω st.w_e hx₁
          have hsp2 := treeDist_split st.hTi st.ω st.w_e hy₁_after
          have htw : treeDist st.hTi st.ω st.w_e a b' =
              treeWeight st.Ti st.ω st.w_e (Finset.univ.filter fun z ↦ π_step z = q) := by
            rw [hverts, treeDist_eq_treeWeight]
          have hω1 := st.hωδ (st.π x₁)
          have hω2 := st.hωδ (st.π y₁)
          have hmin : min (treeDist st.hTi st.ω st.w_e (st.π x₁) (st.π y₁))
              (treeDist st.hTi st.ω st.w_e a (st.π x₁) + (1 + ε / 16) * L +
                treeDist st.hTi st.ω st.w_e (st.π y₁) b') ≤ ωQ q := by
            by_cases hle : treeDist st.hTi st.ω st.w_e (st.π x₁) (st.π y₁) ≤ ωQ q
            · exact (min_le_left _ _).trans hle
            · refine (min_le_right _ _).trans ?_; linarith
          rcases le_total (treeDist st.hTi st.ω st.w_e (st.π x₁) (st.π y₁))
              (treeDist st.hTi st.ω st.w_e a (st.π x₁) + (1 + ε / 16) * L +
                treeDist st.hTi st.ω st.w_e (st.π y₁) b') with hle | hle
          · exact hr1.trans (ENNReal.ofReal_le_ofReal (by rwa [min_eq_left hle] at hmin))
          · exact hr2.trans (ENNReal.ofReal_le_ofReal (by rwa [min_eq_right hle] at hmin))
        have hord : st.π y ∈ pathVerts st.hTi (st.π x) b' ∨
            st.π x ∈ pathVerts st.hTi (st.π y) b' := by
          have happ := treePath_append_of_mem st.hTi (mem_pathVerts.mp hx_blk)
          have hmem_app : st.π y ∈
              ((treePath st.hTi a (st.π x)).append (treePath st.hTi (st.π x) b')).support := by
            rw [happ]; exact mem_pathVerts.mp hy_blk
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem_app
          rcases hmem_app with hy_ax | hy_xb
          · right
            have hrev := treePath_append_of_mem st.hTi hy_ax
            have hcat : ((treePath st.hTi a (st.π y)).append
                ((treePath st.hTi (st.π y) (st.π x)).append
                  (treePath st.hTi (st.π x) b'))) = treePath st.hTi a b' := by
              rw [SimpleGraph.Walk.append_assoc, hrev, happ]
            have hpath_yb : ((treePath st.hTi (st.π y) (st.π x)).append
                (treePath st.hTi (st.π x) b')).IsPath := by
              have hfull : ((treePath st.hTi a (st.π y)).append
                  ((treePath st.hTi (st.π y) (st.π x)).append
                    (treePath st.hTi (st.π x) b'))).IsPath :=
                hcat.symm ▸ treePath_isPath st.hTi a b'
              exact SimpleGraph.Walk.IsPath.of_append_right hfull
            have huniq := (st.hTi.existsUnique_path (st.π y) b').unique
              hpath_yb (treePath_isPath st.hTi _ _)
            rw [mem_pathVerts, ← huniq, SimpleGraph.Walk.support_append, List.mem_append]
            exact Or.inl (treePath st.hTi (st.π y) (st.π x)).end_mem_support
          · exact Or.inl (mem_pathVerts.mpr (List.mem_of_mem_tail hy_xb))
        rcases hord with hxy | hyx
        · exact hroute x y hx_blk hy_blk hxy
        · dsimp only [dG_next]; rw [graphDist_comm]; exact hroute y x hy_blk hx_blk hyx
      · dsimp at hverts hωq
        rw [hverts, Finset.mem_union] at hx_blk hy_blk
        obtain ⟨u_e, v_e, hu_e, hv_e, _, _, _, hedge_next⟩ := hproj_edge (a, b') hab'
        have hcross : ∀ x₁ y₁ : SubVert T δ₀, st.π x₁ ∈ B₁ → st.π y₁ ∈ B₂ →
            dG_next x₁ y₁ ≤ ENNReal.ofReal (ωQ q) := by
          intro x₁ y₁ hx₁ hy₁
          have htri : dG_next x₁ y₁ ≤
              dG_next x₁ (Sum.inl u_e) + (dG_next (Sum.inl u_e) (Sum.inl v_e) +
                dG_next (Sum.inl v_e) y₁) :=
            (graphDist_triangle _ _ _ _ _).trans
              (add_le_add le_rfl (graphDist_triangle _ _ _ _ _))
          have h1 : dG_next x₁ (Sum.inl u_e) ≤
              ENNReal.ofReal (5 * L + treeDist st.hTi st.ω st.w_e p a) := by
            refine (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans ?_)
            rw [hu_e]
            have htr := treeDist_triangle st.hTi st.hω0 st.hw0 (st.π x₁) p a
            rw [treeDist_comm st.hTi st.ω st.w_e (st.π x₁) p] at htr
            exact ENNReal.ofReal_le_ofReal (by linarith [hrad₁ _ hx₁])
          have h3 : dG_next (Sum.inl v_e) y₁ ≤ ENNReal.ofReal (3 * L) := by
            refine (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans ?_)
            rw [hv_e]; exact ENNReal.ofReal_le_ofReal (hrad₂ _ hy₁)
          have hnn_pa := treeDist_nonneg st.hTi st.hω0 st.hw0 p a
          refine htri.trans ((add_le_add h1 (add_le_add hedge_next h3)).trans ?_)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hωq]
          exact le_trans (by linarith) (le_max_right _ _)
        rcases hx_blk with hx1 | hx2 <;> rcases hy_blk with hy1 | hy2
        · refine (hdG_mono x y).trans ((extGraphDist_le_treeDist st x y).trans ?_)
          have htr := treeDist_triangle st.hTi st.hω0 st.hw0 (st.π x) p (st.π y)
          rw [treeDist_comm st.hTi st.ω st.w_e (st.π x) p] at htr
          exact ENNReal.ofReal_le_ofReal
            (by rw [hωq]; exact le_trans (by linarith [hrad₁ _ hx1, hrad₁ _ hy1]) (le_max_left _ _))
        · exact hcross x y hx1 hy2
        · dsimp only [dG_next]; rw [graphDist_comm]; exact hcross y x hy1 hx2
        · refine (hdG_mono x y).trans ((extGraphDist_le_treeDist st x y).trans ?_)
          have htr := treeDist_triangle st.hTi st.hω0 st.hw0 (st.π x) b' (st.π y)
          rw [treeDist_comm st.hTi st.ω st.w_e (st.π x) b'] at htr
          exact ENNReal.ofReal_le_ofReal
            (by rw [hωq]; exact le_trans (by linarith [hrad₂ _ hx2, hrad₂ _ hy2]) (le_max_left _ _))
  have hedge_next : ∀ q₁ q₂ : Fin nQ, TQ.Adj q₁ q₂ →
      ∃ x y : SubVert T δ₀, π_step (st.π x) = q₁ ∧ π_step (st.π y) = q₂ ∧
        dG_next x y ≤ ENNReal.ofReal (st.w_e (rep s(q₁, q₂))) := by
    intro q₁ q₂ hq
    obtain ⟨hrep_T, hrep_map⟩ := hrep s(q₁, q₂) (TQ.mem_edgeSet.mpr hq)
    induction hrf : rep s(q₁, q₂) using Sym2.ind with
    | _ a b =>
      rw [hrf] at hrep_T hrep_map
      have hab : st.Ti.Adj a b := st.Ti.mem_edgeSet.mp hrep_T
      obtain ⟨x, y, hx, hy, hxy⟩ := st.hedge a b hab
      rw [Sym2.map_mk, Sym2.eq_iff] at hrep_map
      rcases hrep_map with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · exact ⟨x, y, by rw [hx, ha1], by rw [hy, hb2], (hdG_mono x y).trans hxy⟩
      · exact ⟨y, x, by rw [hy, hb1], by rw [hx, ha2],
          by dsimp only [dG_next]; rw [graphDist_comm]; exact (hdG_mono x y).trans hxy⟩
  let st' : LevelState T δ₀ H ε (g * L) :=
    { n := nQ
      π := fun x ↦ π_step (st.π x)
      hsurj := hsurj_step.comp st.hsurj
      Ti := TQ
      hTi := hTQ_tree
      ω := ωQ
      w_e := fun f ↦ st.w_e (rep f)
      hω0 := fun q ↦ (hωQ_bnd q).1
      hωδ := hωQ_next
      hw0 := fun f hf ↦ st.hw0 _ (hrep f hf).1
      hwδ := fun f hf ↦ st.hwδ _ (hrep f hf).1
      hcluster := hcluster_next
      hedge := hedge_next }
  have hassign_ex : ∀ e ∈ E_i, ∃ z ∈ C_step, ∃ w : Fin st.n,
      (treeDist st.hTi st.ω st.w_e (st.π (Sum.inl e.out.1)) w ≤ 11 * L ∨
       treeDist st.hTi st.ω st.w_e (st.π (Sum.inl e.out.2)) w ≤ 11 * L) ∧
      π_step w = π_step z := fun e he ↦
    hcover (st.π (Sum.inl e.out.1), st.π (Sum.inl e.out.2))
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  choose assign hassign_C hassign_w hassign_dist hassign_eq using hassign_ex
  have hto_z : ∀ (e : Sym2 V) (he : e ∈ E_i) (x_z : SubVert T δ₀),
      st.π x_z = assign e he →
      dG_next (Sum.inl e.out.1) x_z ≤ ENNReal.ofReal (33 * L) := by
    intro e he x_z hxz
    obtain ⟨x_w, hxw⟩ := st.hsurj (hassign_w e he)
    have hwx_z : dG_next x_w x_z ≤ ENNReal.ofReal (20 * L) := by
      have hπeq : π_step (st.π x_w) = π_step (st.π x_z) := by
        rw [hxw, hxz]; exact hassign_eq e he
      exact (hcluster_next x_w x_z hπeq).trans (ENNReal.ofReal_le_ofReal (hωQ_bnd _).2)
    rcases hassign_dist e he with h1 | h2
    · have hux : dG_next (Sum.inl e.out.1) x_w ≤ ENNReal.ofReal (11 * L) :=
        (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans
          (ENNReal.ofReal_le_ofReal (by rwa [hxw])))
      refine (graphDist_triangle _ _ _ x_w _).trans ((add_le_add hux hwx_z).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hvx : dG_next (Sum.inl e.out.2) x_w ≤ ENNReal.ofReal (11 * L) :=
        (hdG_mono _ _).trans ((extGraphDist_le_treeDist st _ _).trans
          (ENNReal.ofReal_le_ofReal (by rwa [hxw])))
      obtain ⟨heH, _, _, he_hi⟩ := Finset.mem_filter.mp he
      have huv_H : H.Adj e.out.1 e.out.2 :=
        H.mem_edgeSet.mp (by rw [sym2_out_eq]; exact SimpleGraph.mem_edgeFinset.mp heH)
      have hduv : dist e.out.1 e.out.2 < (1 + ε / 16) * L := by
        rwa [← distWeight_mk, sym2_out_eq]
      have huv_next : dG_next (Sum.inl e.out.1) (Sum.inl e.out.2) ≤ ENNReal.ofReal (2 * L) := by
        have hadj : (extGraph T δ₀ (edgesLt H (g * L))).Adj (Sum.inl e.out.1) (Sum.inl e.out.2) :=
          extGraph_adj_inl δ₀ ⟨huv_H, hduv.trans hL_lt_gL⟩
        refine (graphDist_adj_le _ hadj).trans ?_
        rw [extWeight_inl_inl]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      have htri : dG_next (Sum.inl e.out.1) x_z ≤
          dG_next (Sum.inl e.out.1) (Sum.inl e.out.2) +
            (dG_next (Sum.inl e.out.2) x_w + dG_next x_w x_z) :=
        (graphDist_triangle _ _ _ (Sum.inl e.out.2) _).trans
          (add_le_add le_rfl (graphDist_triangle _ _ _ x_w _))
      refine htri.trans ((add_le_add huv_next (add_le_add hvx hwx_z)).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  let fiber : Fin st.n → Finset (Sym2 V) := fun z ↦
    E_i.attach.filter (fun p ↦ assign p.1 p.2 = z) |>.image Subtype.val
  have hfiber_card : ∀ z ∈ C_step, ((fiber z).card : ℝ) ≤ (4352 / ε) ^ (2 * d) := by
    intro z _
    by_cases hne : (fiber z).Nonempty
    · obtain ⟨e₀, he₀_f⟩ := hne
      obtain ⟨p₀, hp₀_f, rfl⟩ := Finset.mem_image.mp he₀_f
      have hp₀_eq : assign p₀.1 p₀.2 = z := (Finset.mem_filter.mp hp₀_f).2
      let u₀ : V := p₀.1.out.1
      obtain ⟨x_z, hxz⟩ := st.hsurj z
      have hsub_ball : fiber z ⊆ (greedySpanner ε es).edgeFinset.filter (fun e ↦
          L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L ∧
          ∀ y ∈ e, dist y u₀ ≤ 68 * L) := by
        intro e he_f
        obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp he_f
        have hp_eq : assign p.1 p.2 = z := (Finset.mem_filter.mp hp_f).2
        obtain ⟨heH, _, he_lo, he_hi⟩ := Finset.mem_filter.mp p.2
        refine Finset.mem_filter.mpr ⟨heH, he_lo, he_hi, fun y hy ↦ ?_⟩
        have h1 := hto_z p.1 p.2 x_z (hxz.trans hp_eq.symm)
        have h2 := hto_z p₀.1 p₀.2 x_z (hxz.trans hp₀_eq.symm)
        have hdist_u : dist p.1.out.1 u₀ ≤ 66 * L := by
          have hlb : ENNReal.ofReal (dist p.1.out.1 u₀) ≤
              dG_next (Sum.inl p.1.out.1) (Sum.inl u₀) :=
            (ofReal_dist_le_geoDist (T ⊔ edgesLt H (g * L)) _ _).trans
              (geoDist_le_extGraphDist hT δ₀ (edgesLt H (g * L)) _ _)
          have hub : dG_next (Sum.inl p.1.out.1) (Sum.inl u₀) ≤ ENNReal.ofReal (66 * L) := by
            refine (graphDist_triangle _ _ _ x_z _).trans ?_
            rw [graphDist_comm _ _ x_z]
            refine (add_le_add h1 h2).trans ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hub)
        rw [← sym2_out_eq p.1, Sym2.mem_iff] at hy
        rcases hy with rfl | rfl
        · linarith
        · have hduv : dist p.1.out.2 p.1.out.1 < (1 + ε / 16) * L := by
            rw [dist_comm, ← distWeight_mk, sym2_out_eq]; exact he_hi
          have htr := dist_triangle p.1.out.2 p.1.out.1 u₀
          nlinarith
      have hcard_ball :=
        card_scale_slice_in_ball_le hd hε0 hε2 hL (by linarith : L ≤ 68 * L) hes u₀
      have hcard_le : ((fiber z).card : ℝ) ≤ (64 * (68 * L) / (ε * L)) ^ (2 * d) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_ball)).trans (by convert hcard_ball)
      have heq_const : 64 * (68 * L) / (ε * L) = 4352 / ε := by field_simp; ring
      rwa [heq_const] at hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hEi_sub : E_i ⊆ C_step.biUnion fiber := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨assign e he, hassign_C e he, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨e, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hEi_card : (E_i.card : ℝ) ≤ (4352 / ε) ^ (2 * d) * (C_step.card : ℝ) := by
    have h1 : E_i.card ≤ ∑ z ∈ C_step, (fiber z).card :=
      (Finset.card_le_card hEi_sub).trans Finset.card_biUnion_le
    have h2 : (E_i.card : ℝ) ≤ ∑ z ∈ C_step, ((fiber z).card : ℝ) := by exact_mod_cast h1
    calc
      (E_i.card : ℝ) ≤ ∑ z ∈ C_step, ((fiber z).card : ℝ) := h2
      _ ≤ ∑ _z ∈ C_step, (4352 / ε) ^ (2 * d) := Finset.sum_le_sum hfiber_card
      _ = (4352 / ε) ^ (2 * d) * (C_step.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hEi_wt : ∑ e ∈ E_i, distWeight e ≤ 2 * (4352 / ε) ^ (2 * d) * ((C_step.card : ℝ) * L) := by
    have h1 : ∑ e ∈ E_i, distWeight e ≤ ∑ _e ∈ E_i, (2 * L) :=
      Finset.sum_le_sum fun e he ↦ by
        have := (Finset.mem_filter.mp he).2.2.2; nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc
      ∑ e ∈ E_i, distWeight e ≤ (E_i.card : ℝ) * (2 * L) := h1
      _ ≤ ((4352 / ε) ^ (2 * d) * (C_step.card : ℝ)) * (2 * L) :=
        mul_le_mul_of_nonneg_right hEi_card (by positivity)
      _ = 2 * (4352 / ε) ^ (2 * d) * ((C_step.card : ℝ) * L) := by ring
  refine ⟨st', hEi_wt.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hpot_step (by positivity)

/-- Multi-level telescoping weight bound for a single geometric congruence class starting at
`L₀`. -/
private theorem congruence_class_weight_le [Fintype V] {d : ℕ} (hd : HasDoublingDim V d)
    {ε L₀ g : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hL₀ : 0 < L₀) (hg : 1000 / ε ≤ g)
    {es : List (Sym2 V)} (hes : IsSortedEdgeList es)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTeq : T = kruskalMST es) (hT : T.IsTree)
    (K : ℕ) (hLK : L₀ * g ^ K ≤ SimpleGraph.edgeWeightSum T distWeight)
    [Fintype (greedySpanner ε es).edgeSet]
    [∀ i : ℕ, DecidablePred fun e : Sym2 V ↦
      e ∉ T.edgeFinset ∧ L₀ * g ^ i ≤ distWeight e ∧
      distWeight e < (1 + ε / 16) * (L₀ * g ^ i)] :
    (∑ i ∈ Finset.range (K + 1),
      ∑ e ∈ (greedySpanner ε es).edgeFinset.filter (fun e ↦
        e ∉ T.edgeFinset ∧ L₀ * g ^ i ≤ distWeight e ∧
        distWeight e < (1 + ε / 16) * (L₀ * g ^ i)), distWeight e) ≤
      2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε) * SimpleGraph.edgeWeightSum T distWeight := by
  let H := greedySpanner ε es
  let δ₀ : ℝ := (ε / 50) * L₀
  have hδ₀ : 0 < δ₀ := by positivity
  have hg2 : 2 ≤ g := by
    have h1 : (2000 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε0]; linarith
    linarith
  have hg_pos : 0 < g := by linarith
  let n₀ := Fintype.card (SubVert T δ₀)
  let eqv : SubVert T δ₀ ≃ Fin n₀ := Fintype.equivFin (SubVert T δ₀)
  let T₀ : SimpleGraph (Fin n₀) := (subTree T δ₀).map eqv.toEmbedding
  have hT₀_tree : T₀.IsTree := by
    have hsub := subTree_isTree hT δ₀
    let iso : subTree T δ₀ ≃g T₀ :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro a b
          constructor
          · rintro ⟨_, x, y, hxy, hx, hy⟩
            have hxa : x = a := eqv.injective hx
            have hyb : y = b := eqv.injective hy
            rwa [← hxa, ← hyb]
          · intro hab
            exact ⟨fun h ↦ hab.ne (eqv.injective h), a, b, hab, rfl, rfl⟩ }
    exact iso.isTree_iff.mp hsub
  let w₀ : Sym2 (Fin n₀) → ℝ := fun f ↦ subWeight (T := T) δ₀ (Sym2.map eqv.symm f)
  have hst0_edge : ∀ a b : Fin n₀, T₀.Adj a b →
      ∃ x y : SubVert T δ₀, eqv x = a ∧ eqv y = b ∧
        graphDist (extGraph T δ₀ (edgesLt H (L₀ * g ^ 0)))
          (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e)) x y ≤
          ENNReal.ofReal (w₀ s(a, b)) := by
    intro a b hab
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := hab
    dsimp only [Equiv.toEmbedding_apply]
    refine ⟨x, y, rfl, rfl, ?_⟩
    have hadj_ext : (extGraph T δ₀ (edgesLt H (L₀ * g ^ 0))).Adj x y :=
      subTree_le_extGraph δ₀ _ hxy
    refine (graphDist_adj_le _ hadj_ext).trans ?_
    rw [extWeight_eq_subWeight_on_subTree δ₀ ((subTree T δ₀).mem_edgeSet.mpr hxy)]
    simp [w₀, Sym2.map_mk]
  let st₀ : LevelState T δ₀ H ε (L₀ * g ^ 0) :=
    { n := n₀
      π := eqv
      hsurj := eqv.surjective
      Ti := T₀
      hTi := hT₀_tree
      ω := fun _ ↦ 0
      w_e := w₀
      hω0 := fun _ ↦ le_rfl
      hωδ := fun _ ↦ by positivity
      hw0 := fun f _ ↦ subWeight_nonneg δ₀ _
      hwδ := fun f _ ↦ subWeight_le_delta hδ₀ _
      hcluster := fun x y hxy ↦ by
        have : x = y := eqv.injective hxy
        subst this; simp
      hedge := hst0_edge }
  have hpot0 : levelPot st₀ = SimpleGraph.edgeWeightSum T distWeight := by
    classical
    unfold levelPot
    rw [treeWeight_eq_sum, Finset.sum_const_zero, zero_add, subEdges_univ,
      ← treeWeight_subTree_eq (T := T) δ₀, treeWeight_eq_sum, Finset.sum_const_zero, zero_add,
      subEdges_univ]
    have himg : T₀.edgeFinset = (subTree T δ₀).edgeFinset.image (Sym2.map eqv) := by
      ext f
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      induction f using Sym2.ind with
      | _ a b =>
        constructor
        · intro hf
          obtain ⟨_, x, y, hxy, rfl, rfl⟩ := T₀.mem_edgeSet.mp hf
          dsimp only [Equiv.toEmbedding_apply]
          exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr ((subTree T δ₀).mem_edgeSet.mpr hxy),
            by simp [Sym2.map_mk]⟩
        · rintro ⟨e, he, hmap⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : (subTree T δ₀).Adj x y :=
              (subTree T δ₀).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
            rw [← hmap, Sym2.map_mk]
            exact T₀.mem_edgeSet.mpr ⟨fun h ↦ hxy.ne (eqv.injective h), x, y, hxy, rfl, rfl⟩
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective eqv.injective h)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      change w₀ (Sym2.map eqv s(x, y)) = subWeight (T := T) δ₀ s(x, y)
      simp [w₀, Sym2.map_mk]
  have htel : ∀ k : ℕ, ∃ st_k : LevelState T δ₀ H ε (L₀ * g ^ k),
      (∑ i ∈ Finset.range k,
        ∑ e ∈ H.edgeFinset.filter (fun e ↦
          e ∉ T.edgeFinset ∧ L₀ * g ^ i ≤ distWeight e ∧
          distWeight e < (1 + ε / 16) * (L₀ * g ^ i)), distWeight e) ≤
        2 * (4352 / ε) ^ (2 * d) *
          (3 * (∑ i ∈ Finset.range k, L₀ * g ^ i) +
            (2000 / ε) * (levelPot st₀ - levelPot st_k)) := by
    intro k
    induction k with
    | zero => exact ⟨st₀, by simp⟩
    | succ k ih =>
      obtain ⟨st_k, hbound_k⟩ := ih
      have hLk_pos : 0 < L₀ * g ^ k := mul_pos hL₀ (pow_pos hg_pos k)
      have hδLk : δ₀ ≤ (ε / 50) * (L₀ * g ^ k) := by
        have h1 : (1 : ℝ) ≤ g ^ k := one_le_pow₀ (by linarith)
        have h2 : L₀ ≤ L₀ * g ^ k := le_mul_of_one_le_right hL₀.le h1
        dsimp [δ₀]; nlinarith
      obtain ⟨st_next_raw, hstep⟩ :=
        level_step hd hε0 hε2 hδ₀ hLk_pos hδLk hg hes hTeq hT st_k
      have hscale_eq : g * (L₀ * g ^ k) = L₀ * g ^ (k + 1) := by rw [pow_succ]; ring
      let st_next : LevelState T δ₀ H ε (L₀ * g ^ (k + 1)) :=
        { n := st_next_raw.n
          π := st_next_raw.π
          hsurj := st_next_raw.hsurj
          Ti := st_next_raw.Ti
          hTi := st_next_raw.hTi
          ω := st_next_raw.ω
          w_e := st_next_raw.w_e
          hω0 := st_next_raw.hω0
          hωδ := fun q ↦ hscale_eq ▸ st_next_raw.hωδ q
          hw0 := st_next_raw.hw0
          hwδ := st_next_raw.hwδ
          hcluster := fun x y hxy ↦ hscale_eq ▸ st_next_raw.hcluster x y hxy
          hedge := fun a b hab ↦ hscale_eq ▸ st_next_raw.hedge a b hab }
      have hpot_eq : levelPot st_next = levelPot st_next_raw := rfl
      refine ⟨st_next, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hpot_eq]
      have hcomb := add_le_add hbound_k hstep
      have hring : 2 * (4352 / ε) ^ (2 * d) *
            (3 * ∑ i ∈ Finset.range k, L₀ * g ^ i +
              2000 / ε * (levelPot st₀ - levelPot st_k)) +
          2 * (4352 / ε) ^ (2 * d) *
            (3 * (L₀ * g ^ k) + 2000 / ε * (levelPot st_k - levelPot st_next_raw)) =
          2 * (4352 / ε) ^ (2 * d) *
            (3 * (∑ i ∈ Finset.range k, L₀ * g ^ i + L₀ * g ^ k) +
              2000 / ε * (levelPot st₀ - levelPot st_next_raw)) := by ring
      linarith
  obtain ⟨st_end, hbound_end⟩ := htel (K + 1)
  have hgeom_sum : ∑ i ∈ Finset.range (K + 1), L₀ * g ^ i ≤ 2 * (L₀ * g ^ K) := by
    have hid : (g - 1) * (∑ i ∈ Finset.range (K + 1), L₀ * g ^ i) =
        L₀ * g ^ (K + 1) - L₀ := by
      clear hLK st_end hbound_end htel
      induction K with
      | zero => simp; ring
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm, pow_succ, pow_succ]
        ring
    have hle1 : (g - 1) * (∑ i ∈ Finset.range (K + 1), L₀ * g ^ i) ≤
        2 * (g - 1) * (L₀ * g ^ K) := by
      have hg_le : g ≤ 2 * (g - 1) := by linarith
      have h1 : L₀ * g ^ (K + 1) = g * (L₀ * g ^ K) := by rw [pow_succ]; ring
      have h2 : g * (L₀ * g ^ K) ≤ (2 * (g - 1)) * (L₀ * g ^ K) :=
        mul_le_mul_of_nonneg_right hg_le (by positivity)
      linarith
    nlinarith
  have hpot_end_nn : 0 ≤ levelPot st_end := levelPot_nonneg st_end
  have hinner : 3 * (∑ i ∈ Finset.range (K + 1), L₀ * g ^ i) +
      (2000 / ε) * (levelPot st₀ - levelPot st_end) ≤
      (6 + 2000 / ε) * SimpleGraph.edgeWeightSum T distWeight := by
    rw [hpot0]
    have h2 : (2000 / ε) * (SimpleGraph.edgeWeightSum T distWeight - levelPot st_end) ≤
        (2000 / ε) * SimpleGraph.edgeWeightSum T distWeight :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine hbound_end.trans ?_
  calc
    2 * (4352 / ε) ^ (2 * d) *
        (3 * (∑ i ∈ Finset.range (K + 1), L₀ * g ^ i) +
          (2000 / ε) * (levelPot st₀ - levelPot st_end))
      ≤ 2 * (4352 / ε) ^ (2 * d) *
          ((6 + 2000 / ε) * SimpleGraph.edgeWeightSum T distWeight) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε) * SimpleGraph.edgeWeightSum T distWeight := by
        ring

/-- Upper bound on the sum of a nonnegative function over a `biUnion`. -/
private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have hsub := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

/-- **Unconditional Doubling-Metric Greedy Spanner Lightness Bound ([BLW19])**:
in any finite metric space `(V, dist)` of doubling dimension `d`, for `0 < ε ≤ 1 / 2` and any
sorted edge list `es`, the greedy `(1 + ε)`-spanner has total edge weight at most
`(10000 / ε) ^ (5 * d) · w(MST)`. -/
theorem greedySpanner_lightness_le [Finite V] {d : ℕ} (hd : HasDoublingDim V d)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {es : List (Sym2 V)} (hes : IsSortedEdgeList es) :
    SimpleGraph.edgeWeightSum (greedySpanner ε es) distWeight ≤
      (10000 / ε) ^ (5 * d) * SimpleGraph.edgeWeightSum (kruskalMST es) distWeight := by
  have := Fintype.ofFinite V
  classical
  let H := greedySpanner ε es
  let T := kruskalMST es
  by_cases hsub : Subsingleton V
  · have hH0 : H.edgeFinset = ∅ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ u v => intro h; exact (H.mem_edgeSet.mp h).ne (Subsingleton.elim u v)
    have hT0 : T.edgeFinset = ∅ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ u v => intro h; exact (T.mem_edgeSet.mp h).ne (Subsingleton.elim u v)
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      hH0, hT0, Finset.sum_empty, mul_zero]
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
  have : Nonempty V := inferInstance
  have hd1 : 1 ≤ d := hd.one_le_of_nontrivial
  have hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) distWeight T := kruskalMST_isMST hes
  have hT : T.IsTree := hMST.1.2
  have hT_le_H : T.edgeFinset ⊆ H.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono (kruskalMST_le_greedySpanner ε es)
        (SimpleGraph.mem_edgeFinset.mp he))
  have hwT_nn : 0 ≤ SimpleGraph.edgeWeightSum T distWeight := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    exact Finset.sum_nonneg fun e _ ↦ distWeight_nonneg e
  let H_nonT := H.edgeFinset.filter fun e ↦ e ∉ T.edgeFinset
  have hH_split : SimpleGraph.edgeWeightSum H distWeight =
      SimpleGraph.edgeWeightSum T distWeight + ∑ e ∈ H_nonT, distWeight e := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hdisj : Disjoint T.edgeFinset H_nonT :=
      Finset.disjoint_right.mpr fun e he ↦ (Finset.mem_filter.mp he).2
    have hunion : T.edgeFinset ∪ H_nonT = H.edgeFinset := by
      ext e
      simp only [Finset.mem_union, H_nonT, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun ht ↦ hT_le_H ht) And.left,
        fun hh ↦ if ht : e ∈ T.edgeFinset then Or.inl ht else Or.inr ⟨hh, ht⟩⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hconst_ge_one : (1 : ℝ) ≤ (10000 / ε) ^ (5 * d) :=
    one_le_pow₀ (by rw [le_div_iff₀ hε0]; linarith)
  by_cases hne : H_nonT.Nonempty
  · obtain ⟨e_min, he_min_mem, he_min_le⟩ := Finset.exists_min_image H_nonT distWeight hne
    let L_min : ℝ := distWeight e_min
    have hL_min_pos : 0 < L_min := by
      have heH : e_min ∈ H.edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he_min_mem).1
      induction h : e_min using Sym2.ind with
      | _ u v =>
        dsimp [L_min]
        rw [h, distWeight_mk]
        rw [h] at heH
        exact dist_pos.mpr (H.mem_edgeSet.mp heH).ne
    let η : ℝ := ε / 16
    let m : ℕ := ⌈16000 / ε ^ 2⌉₊
    let g : ℝ := (1 + η) ^ m
    have hη_pos : 0 < η := by positivity
    have hm_pos : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ 16000 / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hg_ge : 1000 / ε ≤ g := by
      have hbern : 1 + (m : ℝ) * η ≤ (1 + η) ^ m :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) m
      have hm_ge : 16000 / ε ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
      have hmη : 1000 / ε ≤ (m : ℝ) * η := by
        have h1 := mul_le_mul_of_nonneg_right hm_ge hη_pos.le
        have h2 : (16000 / ε ^ 2) * (ε / 16) = 1000 / ε := by field_simp; ring
        dsimp only [η] at h1 ⊢
        linarith
      dsimp [g]; linarith
    have hg2 : 2 ≤ g := by
      have h1 : (2000 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε0]; linarith
      linarith
    have hclass : ∀ r : ℕ, ∃ S_r : Finset (Sym2 V),
        (∀ e ∈ H_nonT, (∃ i : ℕ, L_min * (1 + η) ^ (m * i + r) ≤ distWeight e ∧
          distWeight e < (1 + η) * (L_min * (1 + η) ^ (m * i + r))) → e ∈ S_r) ∧
        ∑ e ∈ S_r, distWeight e ≤
          2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε) * SimpleGraph.edgeWeightSum T distWeight := by
      intro r
      let L₀ := L_min * (1 + η) ^ r
      have hL₀_pos : 0 < L₀ := mul_pos hL_min_pos (pow_pos (by linarith) r)
      by_cases hle_wT : L₀ ≤ SimpleGraph.edgeWeightSum T distWeight
      · have hex_big : ∃ k : ℕ, SimpleGraph.edgeWeightSum T distWeight < L₀ * g ^ (k + 1) := by
          let N := ⌈SimpleGraph.edgeWeightSum T distWeight / L₀⌉₊
          refine ⟨N, ?_⟩
          have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (g - 1) ≤ g ^ (N + 1) := by
            simpa [add_sub_cancel] using
              one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ g - 1) (N + 1)
          have hN_ge : SimpleGraph.edgeWeightSum T distWeight / L₀ ≤ (N : ℝ) := Nat.le_ceil _
          have hg_gt : SimpleGraph.edgeWeightSum T distWeight / L₀ < g ^ (N + 1) := by
            push_cast at hbern; nlinarith
          have hmul := mul_lt_mul_of_pos_left hg_gt hL₀_pos
          have heq : L₀ * (SimpleGraph.edgeWeightSum T distWeight / L₀) =
              SimpleGraph.edgeWeightSum T distWeight := by field_simp
          linarith
        let K := Nat.find hex_big
        have hK_gt : SimpleGraph.edgeWeightSum T distWeight < L₀ * g ^ (K + 1) :=
          Nat.find_spec hex_big
        have hK_le : L₀ * g ^ K ≤ SimpleGraph.edgeWeightSum T distWeight := by
          rcases Nat.eq_zero_or_pos K with h0 | hpos
          · rwa [h0, pow_zero, mul_one]
          · have hlt := Nat.find_min hex_big (Nat.sub_lt hpos Nat.one_pos)
            rw [Nat.sub_add_cancel hpos] at hlt
            exact not_lt.mp hlt
        let slice : ℕ → Finset (Sym2 V) := fun i ↦
          H.edgeFinset.filter fun e ↦
            e ∉ T.edgeFinset ∧ L₀ * g ^ i ≤ distWeight e ∧
            distWeight e < (1 + ε / 16) * (L₀ * g ^ i)
        refine ⟨(Finset.range (K + 1)).biUnion slice, ?_, ?_⟩
        · rintro e he ⟨i, hi_lo, hi_hi⟩
          have hscale_eq : L_min * (1 + η) ^ (m * i + r) = L₀ * g ^ i := by
            dsimp [L₀, g]; rw [pow_add, pow_mul]; ring
          rw [hscale_eq] at hi_lo hi_hi
          have he_le_wT : distWeight e ≤ SimpleGraph.edgeWeightSum T distWeight := by
            induction e using Sym2.ind with
            | _ u v => rw [distWeight_mk]; exact dist_le_tree_edgeWeightSum hT u v
          have hi_lt : i < K + 1 := by
            by_contra hge; push Not at hge
            have hpow : g ^ (K + 1) ≤ g ^ i := pow_le_pow_right₀ (by linarith) hge
            have h1 : L₀ * g ^ (K + 1) ≤ L₀ * g ^ i := mul_le_mul_of_nonneg_left hpow hL₀_pos.le
            linarith
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2,
            hi_lo, hi_hi⟩
        · have hsub_sum : ∑ e ∈ (Finset.range (K + 1)).biUnion slice, distWeight e ≤
              ∑ i ∈ Finset.range (K + 1), ∑ e ∈ slice i, distWeight e :=
            sum_biUnion_le_of_nonneg _ _ distWeight_nonneg
          exact hsub_sum.trans
            (congruence_class_weight_le hd hε0 hε2 hL₀_pos hg_ge hes rfl hT K hK_le)
      · refine ⟨∅, ?_, by simp only [Finset.sum_empty]; exact mul_nonneg (by positivity) hwT_nn⟩
        rintro e he ⟨i, hi_lo, _⟩
        have hscale_eq : L_min * (1 + η) ^ (m * i + r) = L₀ * g ^ i := by
          dsimp [L₀, g]; rw [pow_add, pow_mul]; ring
        rw [hscale_eq] at hi_lo
        have he_le_wT : distWeight e ≤ SimpleGraph.edgeWeightSum T distWeight := by
          induction e using Sym2.ind with
          | _ u v => rw [distWeight_mk]; exact dist_le_tree_edgeWeightSum hT u v
        have h1 : L₀ ≤ L₀ * g ^ i :=
          le_mul_of_one_le_right hL₀_pos.le (one_le_pow₀ (by linarith))
        linarith
    choose S_r hS_cov hS_wt using hclass
    have hHnonT_sub : H_nonT ⊆ (Finset.range m).biUnion S_r := by
      intro e he
      have hge_min : L_min ≤ distWeight e := he_min_le e he
      have hex_N : ∃ N : ℕ, distWeight e < L_min * (1 + η) ^ (N + 1) := by
        let M := ⌈(distWeight e / L_min) / η⌉₊
        refine ⟨M, ?_⟩
        have hbern : 1 + ((M + 1 : ℕ) : ℝ) * η ≤ (1 + η) ^ (M + 1) :=
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) (M + 1)
        have hM_ge : (distWeight e / L_min) / η ≤ (M : ℝ) := Nat.le_ceil _
        have hM_mul : distWeight e / L_min ≤ (M : ℝ) * η := by
          have h1 := mul_le_mul_of_nonneg_right hM_ge hη_pos.le
          have h2 : (distWeight e / L_min) / η * η = distWeight e / L_min := by field_simp
          linarith
        have hlt1 : distWeight e / L_min < (1 + η) ^ (M + 1) := by
          push_cast at hbern; nlinarith
        have hmul := mul_lt_mul_of_pos_left hlt1 hL_min_pos
        have heq : L_min * (distWeight e / L_min) = distWeight e := by field_simp
        linarith
      let N := Nat.find hex_N
      have hN_hi : distWeight e < (1 + η) * (L_min * (1 + η) ^ N) := by
        have h := Nat.find_spec hex_N
        rw [pow_succ] at h; linarith
      have hN_lo : L_min * (1 + η) ^ N ≤ distWeight e := by
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · rwa [h0, pow_zero, mul_one]
        · have hlt := Nat.find_min hex_N (Nat.sub_lt hpos Nat.one_pos)
          rw [Nat.sub_add_cancel hpos] at hlt
          exact not_lt.mp hlt
      let i := N / m
      let r := N % m
      have hr_lt : r < m := Nat.mod_lt N (by omega)
      have hN_eq : m * i + r = N := Nat.div_add_mod N m
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, hS_cov r e he ⟨i, ?_, ?_⟩⟩
      · rwa [hN_eq]
      · rwa [hN_eq]
    have hnonT_sum : ∑ e ∈ H_nonT, distWeight e ≤
        (m : ℝ) * (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε) *
          SimpleGraph.edgeWeightSum T distWeight) := by
      have h1 : ∑ e ∈ H_nonT, distWeight e ≤
          ∑ e ∈ (Finset.range m).biUnion S_r, distWeight e :=
        Finset.sum_le_sum_of_subset_of_nonneg hHnonT_sub fun e _ _ ↦ distWeight_nonneg e
      have h2 : ∑ e ∈ (Finset.range m).biUnion S_r, distWeight e ≤
          ∑ r ∈ Finset.range m, ∑ e ∈ S_r r, distWeight e :=
        sum_biUnion_le_of_nonneg _ _ distWeight_nonneg
      have h3 : ∑ r ∈ Finset.range m, ∑ e ∈ S_r r, distWeight e ≤
          ∑ _r ∈ Finset.range m, (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε) *
            SimpleGraph.edgeWeightSum T distWeight) :=
        Finset.sum_le_sum fun r _ ↦ hS_wt r
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
      exact h1.trans (h2.trans h3)
    have hfactor : 1 + (m : ℝ) * (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε)) ≤
        (10000 / ε) ^ (5 * d) := by
      have hm_le : (m : ℝ) ≤ 16001 / ε ^ 2 := by
        have h1 : (m : ℝ) < 16000 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
        have h3 : 16000 / ε ^ 2 + 1 / ε ^ 2 = 16001 / ε ^ 2 := by ring
        linarith
      have h6_le : 6 + 2000 / ε ≤ 2003 / ε := by
        have h1 : (6 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith
        have h2 : 3 / ε + 2000 / ε = 2003 / ε := by ring
        linarith
      have hprod_le : (m : ℝ) * (2 * (6 + 2000 / ε)) ≤ (1000 / ε) ^ 3 := by
        have h1 : (m : ℝ) * (2 * (6 + 2000 / ε)) ≤ (16001 / ε ^ 2) * (2 * (2003 / ε)) :=
          mul_le_mul hm_le (by linarith) (by positivity) (by positivity)
        have h2 : (16001 / ε ^ 2) * (2 * (2003 / ε)) = 64100006 / ε ^ 3 := by ring
        have h3 : (1000 / ε) ^ 3 = 1000000000 / ε ^ 3 := by rw [div_pow]; norm_num
        have h4 : 64100006 / ε ^ 3 ≤ 1000000000 / ε ^ 3 :=
          div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hε0.le 3)
        linarith
      have h1000_ge1 : (1 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε0]; linarith
      have hpow3 : (1000 / ε) ^ 3 ≤ (1000 / ε) ^ (3 * d) :=
        pow_le_pow_right₀ h1000_ge1 (by omega)
      have h4352_ge1 : (1 : ℝ) ≤ (4352 / ε) ^ (2 * d) :=
        one_le_pow₀ (by rw [le_div_iff₀ hε0]; linarith)
      have h1_le : (1 : ℝ) ≤ (1000 / ε) ^ (3 * d) * (4352 / ε) ^ (2 * d) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1000_ge1) h4352_ge1
      have hmain1 : (m : ℝ) * (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε)) ≤
          (1000 / ε) ^ (3 * d) * (4352 / ε) ^ (2 * d) := by
        have hrew : (m : ℝ) * (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε)) =
            ((m : ℝ) * (2 * (6 + 2000 / ε))) * (4352 / ε) ^ (2 * d) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (hprod_le.trans hpow3) (by positivity)
      have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * d) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (3 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      calc
        1 + (m : ℝ) * (2 * (4352 / ε) ^ (2 * d) * (6 + 2000 / ε))
          ≤ 2 * ((1000 / ε) ^ (3 * d) * (4352 / ε) ^ (2 * d)) := by linarith
        _ ≤ (2 : ℝ) ^ (3 * d) * ((1000 / ε) ^ (3 * d) * (4352 / ε) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right h2_le_pow (by positivity)
        _ = (2000 / ε) ^ (3 * d) * (4352 / ε) ^ (2 * d) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring
        _ ≤ (10000 / ε) ^ (3 * d) * (10000 / ε) ^ (2 * d) :=
          mul_le_mul
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε0.le) _)
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε0.le) _)
            (by positivity) (by positivity)
        _ = (10000 / ε) ^ (5 * d) := by rw [← pow_add]; congr 1; omega
    rw [hH_split]
    have hmul := mul_le_mul_of_nonneg_right hfactor hwT_nn
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, add_zero] at hH_split
    rw [hH_split]
    exact le_mul_of_one_le_left hwT_nn hconst_ge_one

end GreedyLightness

end Papers.arxiv_2603_23490

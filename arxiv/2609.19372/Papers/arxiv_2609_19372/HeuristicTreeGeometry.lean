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
public import Papers.arxiv_2609_19372.Defs

/-!
# Metric-Tree Geometry for the Greedy Heuristic Algorithm

Supporting finite metric-tree geometry used in Section 4 of `arXiv:2609.19372v1`
(`heuristicAlgorithm.tex`): oriented edge parametrization (`edgeEndpoints`, `edgePoint`),
edge-distance split formulas (`dist_vert_edgePt_split`, `dist_edgePoint_edgePoint_same`,
`dist_edgePoint_edgePoint_distinct`), convex hulls and gate projections (`SpanSet`,
`exists_gate_on_span`), isometric point attachment (`PointAttachment`, `attachPoint`), and
weighted path metric trees (`pathTree`, `dist_pathTree_vertex'`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_19372

section MetricTreeGeometry

private lemma abs_min_roof_sub_le (A B L r s : ℝ) :
    |min (A + r) (B + (L - r)) - min (A + s) (B + (L - s))| ≤ |r - s| := by
  have h (u w : ℝ) : min (A + u) (B + (L - u)) - min (A + w) (B + (L - w)) ≤ |u - w| := by
    rcases min_choice (A + w) (B + (L - w)) with hw | hw <;> rw [hw]
    · exact (sub_le_sub_right (min_le_left _ _) _).trans (by linarith [le_abs_self (u - w)])
    · exact (sub_le_sub_right (min_le_right _ _) _).trans (by linarith [neg_le_abs (u - w)])
  exact abs_le.mpr ⟨by linarith [h s r, abs_sub_comm r s], h r s⟩

private noncomputable def edgeBumpFun {V E : Type} [DecidableEq E]
    (G : MetricGraph V E Empty) (e₀ : E) : G.Point → ℝ :=
  G.mkFun (fun _ ↦ 0) (fun e s ↦ if e = e₀ then min s (G.edgeLen e₀ - s) else 0) Empty.elim

private lemma edgeBumpFun_edgeMap {V E : Type} [DecidableEq E] (G : MetricGraph V E Empty)
    (e₀ e : E) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    edgeBumpFun G e₀ (G.edgeMap e t) = if e = e₀ then min t (G.edgeLen e₀ - t) else 0 :=
  G.mkFun_edgeMap _ _ Empty.elim e
    (by split_ifs <;> [exact min_eq_left (by simp [(G.edgeLen_pos e₀).le]); rfl])
    (by split_ifs with h <;> [rw [h, sub_self, min_eq_right (G.edgeLen_pos e₀).le]; rfl]) ht

private lemma metricTree_vertex_ne_edge {V E : Type} (G : MetricGraph V E Empty) (e : E) (v : V)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (G.edgeLen e)) : G.edgeMap e t ≠ .vertex v := by
  classical
  intro heq; have h1 := congrArg (edgeBumpFun G e) heq
  rw [edgeBumpFun_edgeMap G e e ⟨ht.1.le, ht.2.le⟩] at h1
  change (if e = e then min t (G.edgeLen e - t) else 0) = 0 at h1
  simp only [↓reduceIte] at h1; linarith [lt_min ht.1 (sub_pos.mpr ht.2)]

private lemma metricTree_distinct_edges_ne_sym2 {V E : Type} (G : MetricGraph V E Empty)
    (hG : G.IsMetricTree) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    s(G.src e₁, G.tgt e₁) ≠ s(G.src e₂, G.tgt e₂) := by
  classical
  have : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
  have : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hG
  intro hsym; set L := G.edgeLen e₁; have hL := G.edgeLen_pos e₁
  have hm : G.edgeMap e₁ (L / 2) ∈
      Metric.metricSegment G.Point (.vertex (G.src e₁)) (.vertex (G.tgt e₁)) := by
    rw [G.metricSegment_src_tgt_eq_closedEdgeSet e₁, G.mem_closedEdgeSet_iff]
    exact ⟨L / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hseg : Metric.metricSegment G.Point (.vertex (G.src e₁)) (.vertex (G.tgt e₁)) =
      Metric.metricSegment G.Point (.vertex (G.src e₂)) (.vertex (G.tgt e₂)) := by
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rw [h1, h2]; rw [h1, h2, Metric.metricSegment_comm]]
  rw [hseg, G.metricSegment_src_tgt_eq_closedEdgeSet e₂, G.mem_closedEdgeSet_iff] at hm
  obtain ⟨t, ht, hmt⟩ := hm; have hcmp := congrArg (edgeBumpFun G e₁) hmt
  rw [edgeBumpFun_edgeMap G e₁ e₁ ⟨by linarith, by linarith⟩,
    edgeBumpFun_edgeMap G e₁ e₂ ht] at hcmp
  simp only [↓reduceIte, hne.symm] at hcmp
  have hmin : min (L / 2) (L - L / 2) = L / 2 := by rw [min_def]; split_ifs <;> linarith
  linarith

private lemma metricTree_vertex_dist_edge_dichotomy {V E : Type} (G : MetricGraph V E Empty)
    (hG : G.IsMetricTree) (e₀ : E) (v : V) :
    let _ : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
    dist (.vertex v : G.Point) (.vertex (G.tgt e₀)) =
        dist (.vertex v : G.Point) (.vertex (G.src e₀)) + G.edgeLen e₀ ∨
      dist (.vertex v : G.Point) (.vertex (G.src e₀)) =
        dist (.vertex v : G.Point) (.vertex (G.tgt e₀)) + G.edgeLen e₀ := by
  classical
  have : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
  have : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hG
  let dv (w : V) : ℝ := dist (.vertex w : G.Point) (.vertex v)
  set L := G.edgeLen e₀; have hL := G.edgeLen_pos e₀
  have hab : dist (.vertex (G.src e₀) : G.Point) (.vertex (G.tgt e₀)) = L :=
    G.dist_src_tgt_eq_edgeLen_of_isRealTree e₀
  by_contra hnot; dsimp only at hnot; rcases not_or.mp hnot with ⟨h1, h2⟩
  let t := (L + dv (G.src e₀) - dv (G.tgt e₀)) / 2
  have ht0 : 0 < t := by
    have := lt_of_le_of_ne ((dist_triangle (.vertex v : G.Point) (.vertex (G.src e₀))
      (.vertex (G.tgt e₀))).trans_eq (by rw [hab])) h1
    dsimp only [t, dv]; linarith [dist_comm (.vertex v : G.Point) (.vertex (G.src e₀)),
      dist_comm (.vertex v : G.Point) (.vertex (G.tgt e₀))]
  have htL : t < L := by
    have := lt_of_le_of_ne ((dist_triangle (.vertex v : G.Point) (.vertex (G.tgt e₀))
      (.vertex (G.src e₀))).trans_eq (by rw [dist_comm (.vertex (G.tgt e₀) : G.Point), hab])) h2
    dsimp only [t, dv]; linarith [dist_comm (.vertex v : G.Point) (.vertex (G.src e₀)),
      dist_comm (.vertex v : G.Point) (.vertex (G.tgt e₀))]
  let uE : E → ℝ → ℝ := fun e s ↦ if e = e₀ then min (dv (G.src e₀) + s) (dv (G.tgt e₀) + (L - s))
    else dv (G.src e) + s / G.edgeLen e * (dv (G.tgt e) - dv (G.src e))
  let f := G.mkFun dv uE Empty.elim
  have h0 : ∀ e, uE e 0 = dv (G.src e) := fun e ↦ by
    dsimp only [uE]; split_ifs with h
    · subst h; rw [add_zero, sub_zero, min_eq_left]; dsimp only [dv]
      linarith [dist_triangle (.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) (.vertex v),
        G.dist_src_tgt_eq_edgeLen_of_isRealTree e]
    · simp
  have h1' : ∀ e, uE e (G.edgeLen e) = dv (G.tgt e) := fun e ↦ by
    dsimp only [uE]; split_ifs with h
    · subst h; rw [show L - G.edgeLen e = 0 by simp [L], add_zero, min_eq_right]; dsimp only [dv]
      linarith [dist_triangle (.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) (.vertex v),
        dist_comm (.vertex (G.src e) : G.Point) (.vertex (G.tgt e)),
        G.dist_src_tgt_eq_edgeLen_of_isRealTree e]
    · simp [div_self (G.edgeLen_ne_zero e)]
  have hlip : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ r ∈ Set.Icc 0 (G.edgeLen e),
      |f (G.edgeMap e r) - f (G.edgeMap e s)| ≤ |r - s| := fun e s hs r hr ↦ by
    dsimp only [f]; rw [G.mkFun_edgeMap dv uE Empty.elim e (h0 e) (h1' e) hr,
      G.mkFun_edgeMap dv uE Empty.elim e (h0 e) (h1' e) hs]; dsimp only [uE]; split_ifs
    · exact abs_min_roof_sub_le _ _ _ r s
    · rw [show dv (G.src e) + r / G.edgeLen e * (dv (G.tgt e) - dv (G.src e)) -
          (dv (G.src e) + s / G.edgeLen e * (dv (G.tgt e) - dv (G.src e))) =
          (r - s) * ((dv (G.tgt e) - dv (G.src e)) / G.edgeLen e) by ring,
        abs_mul, abs_div, abs_of_pos (G.edgeLen_pos e)]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (G.edgeLen_pos e)).mpr
        ((abs_dist_sub_le _ _ _).trans
          (by rw [dist_comm, G.dist_src_tgt_eq_edgeLen_of_isRealTree e])))
  have hf_lip := G.abs_sub_le_dist_of_edge_ray_lipschitz hlip
    (fun r ↦ r.elim) (.vertex v) (G.edgeMap e₀ t)
  have hfv : f (.vertex v) = 0 := by dsimp only [f]; rw [G.mkFun_vertex]; simp [dv]
  have ham : dist (.vertex (G.src e₀) : G.Point) (G.edgeMap e₀ t) = t := by
    rw [← G.edgeMap_zero e₀, G.dist_edgeMap_eq_abs_sub_of_isRealTree e₀ ⟨le_rfl, hL.le⟩
      ⟨ht0.le, htL.le⟩, sub_zero, abs_of_pos ht0]
  have hmb : dist (G.edgeMap e₀ t) (.vertex (G.tgt e₀)) = L - t := by
    rw [← G.edgeMap_edgeLen e₀, G.dist_edgeMap_eq_abs_sub_of_isRealTree e₀ ⟨ht0.le, htL.le⟩
      ⟨hL.le, le_rfl⟩, abs_of_pos (sub_pos.mpr htL)]
  have hdmv : dist (G.edgeMap e₀ t) (.vertex v) ≤ (dv (G.src e₀) + dv (G.tgt e₀) - L) / 2 := by
    dsimp only [t, dv] at ham hmb
    rcases le_max_iff.mp (Metric.IsRealTree.four_point_ineq (.vertex (G.src e₀) : G.Point)
      (.vertex (G.tgt e₀)) (G.edgeMap e₀ t) (.vertex v)) with h | h <;>
      linarith [dist_comm (G.edgeMap e₀ t) (.vertex (G.tgt e₀))]
  have hfm : dist (.vertex v : G.Point) (G.edgeMap e₀ t) < f (G.edgeMap e₀ t) := by
    dsimp only [f]; rw [G.mkFun_edgeMap dv uE Empty.elim e₀ (h0 e₀) (h1' e₀) ⟨ht0.le, htL.le⟩]
    simp only [uE, ↓reduceIte]; rw [dist_comm] at hdmv
    exact lt_min (by dsimp only [t] at ht0 ⊢; linarith) (by dsimp only [t] at htL ⊢; linarith)
  rw [hfv, sub_zero] at hf_lip; linarith [(le_abs_self (f (G.edgeMap e₀ t))).trans hf_lip]

/-- Oriented endpoints `(a, b)` of edge `e` in `Γ`: `(src e, tgt e)` if `rev = false`, else
`(tgt e, src e)`. -/
@[expose] def edgeEndpoints (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool) :
    Fin Γ.numVerts × Fin Γ.numVerts :=
  if rev then (Γ.graph.tgt e, Γ.graph.src e) else (Γ.graph.src e, Γ.graph.tgt e)

/-- Defining equation of `edgeEndpoints`. -/
theorem edgeEndpoints_def (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool) :
    edgeEndpoints Γ e rev =
      if rev then (Γ.graph.tgt e, Γ.graph.src e) else (Γ.graph.src e, Γ.graph.tgt e) := rfl

/-- Distance between the oriented endpoints of edge `e` equals its edge length. -/
theorem dist_edgeEndpoints (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool) :
    dist (.vertex (edgeEndpoints Γ e rev).1 : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) =
      Γ.graph.edgeLen e := by
  cases rev <;> simp only [edgeEndpoints, Bool.false_eq_true, ↓reduceIte]
  exacts [Γ.graph.dist_src_tgt_eq_edgeLen_of_isRealTree e,
    by rw [dist_comm]; exact Γ.graph.dist_src_tgt_eq_edgeLen_of_isRealTree e]

/-- Every vertex of a metric tree lies strictly closer to one endpoint of `e` by `edgeLen e`. -/
theorem vertex_dist_edgeEndpoints_dichotomy (Γ : FinMetricTree) (e : Fin Γ.numEdges)
    (rev : Bool) (v : Fin Γ.numVerts) :
    dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) =
        dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) + Γ.graph.edgeLen e ∨
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) =
        dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) + Γ.graph.edgeLen e := by
  have hd := metricTree_vertex_dist_edge_dichotomy Γ.graph Γ.isMetricTree e v
  cases rev <;> simp only [edgeEndpoints, Bool.false_eq_true, ↓reduceIte]; exacts [hd, hd.symm]

/-- No vertex of a metric tree is equidistant from the two endpoints of an edge `e`. -/
theorem vertex_dist_edgeEndpoints_ne (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    (v : Fin Γ.numVerts) :
    dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) ≠
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) := by
  have hL := Γ.graph.edgeLen_pos e
  rcases vertex_dist_edgeEndpoints_dichotomy Γ e rev v with h | h <;> linarith

/-- Point at distance `t` along edge `e` oriented by `rev` (from `src` if `false`, `tgt` if
`true`). -/
noncomputable def edgePoint (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    (t : ℝ) : Γ.Point := Γ.graph.edgeMap e (if rev then Γ.graph.edgeLen e - t else t)

/-- Reversing the orientation of `e` replaces `t` by `edgeLen e - t`. -/
theorem edgePoint_not_rev (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool) (t : ℝ) :
    edgePoint Γ e (!rev) (Γ.graph.edgeLen e - t) = edgePoint Γ e rev t := by
  cases rev <;> simp [edgePoint]

/-- Distance from the first oriented endpoint of `e` to `edgePoint Γ e rev t` is `t`. -/
theorem dist_edgeEndpoints_edgePoint_left (Γ : FinMetricTree) (e : Fin Γ.numEdges)
    (rev : Bool) {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ Γ.graph.edgeLen e) :
    dist (.vertex (edgeEndpoints Γ e rev).1 : Γ.Point) (edgePoint Γ e rev t) = t := by
  cases rev <;> simp only [edgeEndpoints, edgePoint, Bool.false_eq_true, ↓reduceIte]
  · rw [← Γ.graph.edgeMap_zero e, Γ.graph.dist_edgeMap_eq_abs_sub_of_isRealTree e
      ⟨le_rfl, (Γ.graph.edgeLen_pos e).le⟩ ⟨ht0, htL⟩, sub_zero, abs_of_nonneg ht0]
  · rw [← Γ.graph.edgeMap_edgeLen e, Γ.graph.dist_edgeMap_eq_abs_sub_of_isRealTree e
      ⟨(Γ.graph.edgeLen_pos e).le, le_rfl⟩ ⟨sub_nonneg.mpr htL, sub_le_self _ ht0⟩,
      show Γ.graph.edgeLen e - t - Γ.graph.edgeLen e = -t by ring, abs_neg, abs_of_nonneg ht0]

/-- Distance from `edgePoint Γ e rev t` to the second oriented endpoint is `edgeLen e - t`. -/
theorem dist_edgeEndpoints_edgePoint_right (Γ : FinMetricTree) (e : Fin Γ.numEdges)
    (rev : Bool) {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ Γ.graph.edgeLen e) :
    dist (edgePoint Γ e rev t) (.vertex (edgeEndpoints Γ e rev).2 : Γ.Point) =
      Γ.graph.edgeLen e - t := by
  rw [dist_comm, ← edgePoint_not_rev Γ e rev t]
  have h1 : (edgeEndpoints Γ e (!rev)).1 = (edgeEndpoints Γ e rev).2 := by cases rev <;> rfl
  rw [← h1]
  exact dist_edgeEndpoints_edgePoint_left Γ e (!rev) (sub_nonneg.mpr htL) (sub_le_self _ ht0)

private lemma dist_vertex_edgePoint_of_lt (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ Γ.graph.edgeLen e) (v : Fin Γ.numVerts)
    (hlt : dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) <
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2)) :
    dist (.vertex v : Γ.Point) (edgePoint Γ e rev t) =
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) + t := by
  have hd1 := dist_edgeEndpoints_edgePoint_left Γ e rev ht0 htL
  have hd2 := dist_edgeEndpoints_edgePoint_right Γ e rev ht0 htL
  have hvb : dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) =
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) + Γ.graph.edgeLen e := by
    rcases vertex_dist_edgeEndpoints_dichotomy Γ e rev v with h | h <;> linarith
  linarith [dist_triangle (.vertex v : Γ.Point) (edgePoint Γ e rev t)
      (.vertex (edgeEndpoints Γ e rev).2),
    dist_triangle (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) (edgePoint Γ e rev t)]

private lemma dist_vertex_edgePoint_of_gt (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ Γ.graph.edgeLen e) (v : Fin Γ.numVerts)
    (hgt : dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) <
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1)) :
    dist (.vertex v : Γ.Point) (edgePoint Γ e rev t) =
      dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) + (Γ.graph.edgeLen e - t) := by
  rw [← edgePoint_not_rev Γ e rev t]
  have h1 : (edgeEndpoints Γ e (!rev)).1 = (edgeEndpoints Γ e rev).2 := by cases rev <;> rfl
  have h2 : (edgeEndpoints Γ e (!rev)).2 = (edgeEndpoints Γ e rev).1 := by cases rev <;> rfl
  rw [← h1]; exact dist_vertex_edgePoint_of_lt Γ e (!rev) (sub_nonneg.mpr htL)
    (sub_le_self _ ht0) v (by rwa [h1, h2])

/-- Distance from a vertex `v` to `edgePoint Γ e rev t` splits according to the closer endpoint
of `e`. -/
theorem dist_vert_edgePt_split (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = Γ.graph.edgeLen e) (v : Fin Γ.numVerts) :
    dist (.vertex v : Γ.Point) (edgePoint Γ e rev t) =
      if dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) <
          dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2)
      then dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) + t
      else dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) + s := by
  have htL : t ≤ Γ.graph.edgeLen e := by linarith
  split_ifs with hlt
  · exact dist_vertex_edgePoint_of_lt Γ e rev ht htL v hlt
  · have hgt : dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).2) <
        dist (.vertex v : Γ.Point) (.vertex (edgeEndpoints Γ e rev).1) :=
      lt_of_le_of_ne (not_lt.mp hlt) (vertex_dist_edgeEndpoints_ne Γ e rev v).symm
    rw [dist_vertex_edgePoint_of_gt Γ e rev ht htL v hgt,
      show Γ.graph.edgeLen e - t = s by linarith]

/-- Distance between two points on the same edge `e` equals `|t₂ - t₁|`. -/
theorem dist_edgePoint_edgePoint_same (Γ : FinMetricTree) (e : Fin Γ.numEdges) (rev : Bool)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 (Γ.graph.edgeLen e))
    (ht₂ : t₂ ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    dist (edgePoint Γ e rev t₁) (edgePoint Γ e rev t₂) = |t₂ - t₁| := by
  cases rev <;> simp only [edgePoint, Bool.false_eq_true, ↓reduceIte]
  · exact Γ.graph.dist_edgeMap_eq_abs_sub_of_isRealTree e ht₁ ht₂
  · rw [Γ.graph.dist_edgeMap_eq_abs_sub_of_isRealTree e
      ⟨sub_nonneg.mpr ht₁.2, sub_le_self _ ht₁.1⟩ ⟨sub_nonneg.mpr ht₂.2, sub_le_self _ ht₂.1⟩,
      show Γ.graph.edgeLen e - t₂ - (Γ.graph.edgeLen e - t₁) = -(t₂ - t₁) by ring, abs_neg]

/-- Distance between two points on distinct oriented edges facing each other across the closest
endpoint pair `((edgeEndpoints Γ e₁ rev₁).2, (edgeEndpoints Γ e₂ rev₂).1)`. -/
theorem dist_edgePoint_edgePoint_distinct (Γ : FinMetricTree) {e₁ e₂ : Fin Γ.numEdges}
    (hne : e₁ ≠ e₂) (rev₁ rev₂ : Bool)
    (hmin1 : dist (.vertex (edgeEndpoints Γ e₁ rev₁).2 : Γ.Point)
        (.vertex (edgeEndpoints Γ e₂ rev₂).1) ≤
      dist (.vertex (edgeEndpoints Γ e₁ rev₁).1 : Γ.Point)
        (.vertex (edgeEndpoints Γ e₂ rev₂).1))
    (hmin2 : dist (.vertex (edgeEndpoints Γ e₁ rev₁).2 : Γ.Point)
        (.vertex (edgeEndpoints Γ e₂ rev₂).1) ≤
      dist (.vertex (edgeEndpoints Γ e₁ rev₁).2 : Γ.Point)
        (.vertex (edgeEndpoints Γ e₂ rev₂).2))
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁L : t₁ ≤ Γ.graph.edgeLen e₁)
    (ht₂0 : 0 ≤ t₂) (ht₂L : t₂ ≤ Γ.graph.edgeLen e₂) :
    dist (edgePoint Γ e₁ rev₁ t₁) (edgePoint Γ e₂ rev₂ t₂) = (Γ.graph.edgeLen e₁ - t₁) +
      dist (.vertex (edgeEndpoints Γ e₁ rev₁).2 : Γ.Point)
        (.vertex (edgeEndpoints Γ e₂ rev₂).1) + t₂ := by
  let dv (x y : Fin Γ.numVerts) : ℝ := dist (.vertex x : Γ.Point) (.vertex y)
  set a₁ := (edgeEndpoints Γ e₁ rev₁).1; set b₁ := (edgeEndpoints Γ e₁ rev₁).2
  set a₂ := (edgeEndpoints Γ e₂ rev₂).1; set b₂ := (edgeEndpoints Γ e₂ rev₂).2
  set L₁ := Γ.graph.edgeLen e₁; set L₂ := Γ.graph.edgeLen e₂; have hL₁ := Γ.graph.edgeLen_pos e₁
  have ha₁a₂ : dv a₂ a₁ = dv a₂ b₁ + L₁ := by
    rcases vertex_dist_edgeEndpoints_dichotomy Γ e₁ rev₁ a₂ with h | h <;>
      linarith [dist_comm (.vertex a₂ : Γ.Point) (.vertex b₁),
        dist_comm (.vertex a₂ : Γ.Point) (.vertex a₁)]
  have hb₁b₂ : dv b₁ b₂ = dv b₁ a₂ + L₂ := by
    rcases vertex_dist_edgeEndpoints_dichotomy Γ e₂ rev₂ b₁ with h | h <;> linarith
  have ha₁b₂ : dv b₂ a₁ = dv b₂ b₁ + L₁ := by
    rcases vertex_dist_edgeEndpoints_dichotomy Γ e₁ rev₁ b₂ with h | h
    · exfalso
      have h' : dist (.vertex b₂ : Γ.Point) (.vertex b₁) =
          dist (.vertex b₂ : Γ.Point) (.vertex a₁) + L₁ := h
      have hda₁b₁ : dv a₁ b₁ = L₁ := dist_edgeEndpoints Γ e₁ rev₁
      have hda₂b₂ : dv a₂ b₂ = L₂ := dist_edgeEndpoints Γ e₂ rev₂
      have hb₁a₂ : b₁ = a₂ := MetricGraph.Point.vertex.inj (dist_eq_zero.mp (by
        rcases le_max_iff.mp (Metric.IsRealTree.four_point_ineq (.vertex a₁ : Γ.Point) (.vertex a₂)
          (.vertex b₁) (.vertex b₂)) with hm | hm <;>
          linarith [(dist_nonneg : 0 ≤ dist (.vertex b₁ : Γ.Point) (.vertex a₂)),
            dist_comm (.vertex a₁ : Γ.Point) (.vertex a₂),
            dist_comm (.vertex a₁ : Γ.Point) (.vertex b₂),
            dist_comm (.vertex b₂ : Γ.Point) (.vertex b₁),
            dist_comm (.vertex a₂ : Γ.Point) (.vertex b₁)]))
      dsimp only [dv] at ha₁a₂ hda₁b₁ hda₂b₂; rw [hb₁a₂] at ha₁a₂ h'
      have ha₁_mem : (.vertex a₁ : Γ.Point) ∈ Γ.graph.closedEdgeSet e₂ := by
        rw [← Γ.graph.metricSegment_src_tgt_eq_closedEdgeSet e₂]
        have hseg :
            Metric.metricSegment Γ.Point (.vertex (Γ.graph.src e₂)) (.vertex (Γ.graph.tgt e₂)) =
              Metric.metricSegment Γ.Point (.vertex a₂) (.vertex b₂) := by
          cases rev₂ <;> simp only [a₂, b₂, edgeEndpoints, Bool.false_eq_true, ↓reduceIte]
          rw [Metric.metricSegment_comm]
        rw [hseg, Metric.mem_metricSegment_iff]
        linarith [dist_self (.vertex a₂ : Γ.Point), dist_comm (.vertex b₂ : Γ.Point) (.vertex a₂),
          dist_comm (.vertex b₂ : Γ.Point) (.vertex a₁),
          dist_comm (.vertex a₂ : Γ.Point) (.vertex a₁)]
      obtain ⟨t, ht, hvt⟩ := (Γ.graph.mem_closedEdgeSet_iff e₂).mp ha₁_mem
      have ha₁_end : a₁ = Γ.graph.src e₂ ∨ a₁ = Γ.graph.tgt e₂ := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [Γ.graph.edgeMap_zero] at hvt; exact Or.inl (MetricGraph.Point.vertex.inj hvt.symm)
        · rcases eq_or_lt_of_le ht.2 with rfl | htL
          · rw [Γ.graph.edgeMap_edgeLen] at hvt
            exact Or.inr (MetricGraph.Point.vertex.inj hvt.symm)
          · exact False.elim (metricTree_vertex_ne_edge Γ.graph e₂ a₁ ⟨ht0, htL⟩ hvt)
      have hne1 : a₁ ≠ b₁ := fun heq ↦ by rw [heq, dist_self] at hda₁b₁; linarith
      have hs1 : s(Γ.graph.src e₁, Γ.graph.tgt e₁) = s(a₁, b₁) := by
        cases rev₁ <;> simp [a₁, b₁, edgeEndpoints, Sym2.eq_swap]
      have hsym : s(Γ.graph.src e₁, Γ.graph.tgt e₁) = s(Γ.graph.src e₂, Γ.graph.tgt e₂) := by
        rw [hs1, hb₁a₂]; rcases ha₁_end with ha | ha <;> cases rev₂ <;> simp only [a₂,
          edgeEndpoints, Bool.false_eq_true, ↓reduceIte] at hb₁a₂ ha hne1 ⊢
        exacts [absurd (ha.trans hb₁a₂.symm) hne1, by rw [ha], by rw [ha, Sym2.eq_swap],
          absurd (ha.trans hb₁a₂.symm) hne1]
      exact metricTree_distinct_edges_ne_sym2 Γ.graph Γ.isMetricTree hne hsym
    · exact h
  have hp₁a₂ : dist (edgePoint Γ e₁ rev₁ t₁) (.vertex a₂) = (L₁ - t₁) + dv b₁ a₂ := by
    rw [dist_comm, dist_vertex_edgePoint_of_gt Γ e₁ rev₁ ht₁0 ht₁L a₂ (by linarith),
      dist_comm (.vertex a₂ : Γ.Point) (.vertex b₁)]; ring
  have hp₁b₂ : dist (edgePoint Γ e₁ rev₁ t₁) (.vertex b₂) = (L₁ - t₁) + dv b₁ b₂ := by
    rw [dist_comm, dist_vertex_edgePoint_of_gt Γ e₁ rev₁ ht₁0 ht₁L b₂ (by linarith),
      dist_comm (.vertex b₂ : Γ.Point) (.vertex b₁)]; ring
  linarith [dist_triangle (edgePoint Γ e₁ rev₁ t₁) (edgePoint Γ e₂ rev₂ t₂) (.vertex b₂),
    dist_triangle (edgePoint Γ e₁ rev₁ t₁) (.vertex a₂) (edgePoint Γ e₂ rev₂ t₂),
    dist_edgeEndpoints_edgePoint_left Γ e₂ rev₂ ht₂0 ht₂L,
    dist_edgeEndpoints_edgePoint_right Γ e₂ rev₂ ht₂0 ht₂L]

private lemma realTree_dist_third_of_mem_metricSegment {M : Type*} [MetricSpace M]
    [Metric.IsRealTree M] {a b c z : M} (hz : z ∈ Metric.metricSegment M a b) :
    dist c z = (dist a c + dist b c - dist a b) / 2 +
      |dist a z - (dist a b + dist a c - dist b c) / 2| := by
  obtain ⟨m, ⟨hmab, hmbc, hmac⟩, -⟩ := Metric.IsRealTree.existsUnique_median a b c
  rw [Metric.mem_metricSegment_iff] at hz hmab hmbc hmac
  have h4 := le_max_iff.mp (Metric.IsRealTree.four_point_ineq a b z m)
  rcases le_total (dist a z) (dist a m) with hle | hle
  · have hzm : dist z m = dist a m - dist a z := by
      have := dist_triangle a z m; rcases h4 with h | h <;> linarith [dist_comm b m, dist_comm b z]
    rw [show dist c z = dist c m + (dist a m - dist a z) by
      linarith [dist_triangle a z c, dist_triangle z m c, dist_comm c a, dist_comm c z,
        dist_comm m c, dist_comm a c],
      abs_of_nonpos (sub_nonpos.mpr (by linarith [dist_comm b m, dist_comm m c]))]
    linarith [dist_comm b m, dist_comm m c]
  · have hzm : dist z m = dist a z - dist a m := by
      have := dist_triangle a m z; rcases h4 with h | h <;>
        linarith [dist_comm m z, dist_comm b m, dist_comm b z]
    rw [show dist c z = dist c m + (dist a z - dist a m) by
      linarith [dist_triangle c z b, dist_triangle c m z, dist_comm c b, dist_comm z m,
        dist_comm b m, dist_comm m c],
      abs_of_nonneg (sub_nonneg.mpr (by linarith [dist_comm b m, dist_comm m c]))]
    linarith [dist_comm b m, dist_comm m c]

/-- Extend an isometry on a finite vertex set `S` of `Γ` to any subset `Sub` spanned by metric
segments between vertices in `S`. -/
theorem isometry_extend_of_segment_span_set {Γ : FinMetricTree}
    {Sub : Set Γ.Point} {S : Finset (Fin Γ.numVerts)}
    (hspan : ∀ z ∈ Sub, ∃ u ∈ S, ∃ w ∈ S, z ∈ Metric.metricSegment Γ.Point (.vertex u) (.vertex w))
    {T : FinMetricTree} {p : S → T.Point}
    (hp : ∀ u w : S, dist (p u) (p w) = dist (.vertex u.1 : Γ.Point) (.vertex w.1)) :
    ∃ ψ : Sub → T.Point, Isometry ψ ∧ ∀ (u : S) (hu : (.vertex u.1 : Γ.Point) ∈ Sub),
      ψ ⟨.vertex u.1, hu⟩ = p u := by
  classical
  have hde {a₁ b₁ c₁ z₁ : Γ.Point} {a₂ b₂ c₂ z₂ : T.Point} (h1 : dist a₁ b₁ = dist a₂ b₂)
      (h2 : dist a₁ c₁ = dist a₂ c₂) (h3 : dist b₁ c₁ = dist b₂ c₂)
      (hz1 : z₁ ∈ Metric.metricSegment Γ.Point a₁ b₁)
      (hz2 : z₂ ∈ Metric.metricSegment T.Point a₂ b₂)
      (h4 : dist a₁ z₁ = dist a₂ z₂) : dist c₁ z₁ = dist c₂ z₂ := by
    rw [realTree_dist_third_of_mem_metricSegment hz1, realTree_dist_third_of_mem_metricSegment hz2,
      h1, h2, h3, h4]
  let p1 (z : Sub) : S := ⟨(hspan z.1 z.2).choose, (hspan z.1 z.2).choose_spec.1⟩
  let p2 (z : Sub) : S :=
    ⟨(hspan z.1 z.2).choose_spec.2.choose, (hspan z.1 z.2).choose_spec.2.choose_spec.1⟩
  have hseg (z : Sub) : z.1 ∈ Metric.metricSegment Γ.Point (.vertex (p1 z).1) (.vertex (p2 z).1) :=
    (hspan z.1 z.2).choose_spec.2.choose_spec.2
  have ht (z : Sub) :
      dist (.vertex (p1 z).1 : Γ.Point) z.1 ∈ Set.Icc (0 : ℝ) (dist (p (p1 z)) (p (p2 z))) :=
    ⟨dist_nonneg, by rw [hp]; linarith [Metric.mem_metricSegment_iff.mp (hseg z),
      (dist_nonneg : 0 ≤ dist z.1 (.vertex (p2 z).1 : Γ.Point))]⟩
  let ψ : Sub → T.Point := fun z ↦ Metric.IsRealTree.pointAtDist (p (p1 z)) (p (p2 z)) ⟨_, ht z⟩
  have hv (z : Sub) (x : S) : dist (p x) (ψ z) = dist (.vertex x.1 : Γ.Point) z.1 :=
    (hde (hp (p1 z) (p2 z)).symm (hp (p1 z) x).symm (hp (p2 z) x).symm (hseg z)
      (Metric.IsRealTree.pointAtDist_mem_metricSegment _ _ ⟨_, ht z⟩)
      (Metric.IsRealTree.dist_left_pointAtDist _ _ ⟨_, ht z⟩).symm).symm
  refine ⟨ψ, Isometry.of_dist_eq fun z₁ z₂ ↦ ?_, fun u hu ↦ ?_⟩
  · exact (hde (hp (p1 z₂) (p2 z₂)).symm (hv z₁ (p1 z₂)).symm (hv z₁ (p2 z₂)).symm (hseg z₂)
      (Metric.IsRealTree.pointAtDist_mem_metricSegment _ _ ⟨_, ht z₂⟩)
      (Metric.IsRealTree.dist_left_pointAtDist _ _ ⟨_, ht z₂⟩).symm).symm
  · exact (dist_eq_zero.mp ((hv ⟨.vertex u.1, hu⟩ u).trans (dist_self _))).symm

private lemma mem_metricSegment_split_union {M : Type*} [MetricSpace M] [Metric.IsRealTree M]
    {a b c z : M} (hz : z ∈ Metric.metricSegment M a b) :
    z ∈ Metric.metricSegment M a c ∨ z ∈ Metric.metricSegment M c b := by
  have hcz := realTree_dist_third_of_mem_metricSegment (c := c) hz
  have hzb := Metric.mem_metricSegment_iff.mp hz
  rcases le_total (dist a z) ((dist a b + dist a c - dist b c) / 2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hcz
    left; rw [Metric.mem_metricSegment_iff]; linarith [dist_comm c z]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hcz
    right; rw [Metric.mem_metricSegment_iff]; linarith [dist_comm c z, dist_comm b c]

private lemma vertex_cover_edgePoint (Γ : FinMetricTree) (hE : 0 < Γ.numEdges) (z : Γ.Point) :
    ∃ (e : Fin Γ.numEdges) (t : ℝ), 0 ≤ t ∧ t ≤ Γ.graph.edgeLen e ∧ z = edgePoint Γ e false t := by
  cases z with
  | vertex v =>
    obtain ⟨w⟩ := Γ.isMetricTree.isPreconnected v (Γ.graph.src ⟨0, hE⟩)
    cases w with
    | nil => exact ⟨⟨0, hE⟩, 0, le_rfl, (Γ.graph.edgeLen_pos _).le,
        by simp [edgePoint, Γ.graph.edgeMap_zero]⟩
    | consFwd e hs _ _ => exact ⟨e, 0, le_rfl, (Γ.graph.edgeLen_pos e).le,
        by simp [edgePoint, hs.symm, Γ.graph.edgeMap_zero]⟩
    | consBwd e hs _ _ => exact ⟨e, Γ.graph.edgeLen e, (Γ.graph.edgeLen_pos e).le, le_rfl,
        by simp [edgePoint, hs.symm, Γ.graph.edgeMap_edgeLen]⟩
  | edge e t =>
    exact ⟨e, t.1, t.2.1.le, t.2.2.le, by simp [edgePoint, Γ.graph.edgeMap_of_mem_Ioo e t.2]⟩
  | ray r _ => exact r.elim

/-- Convex hull of a finite set of vertices `S` inside the metric tree `Γ`. -/
@[expose] def SpanSet (Γ : FinMetricTree) (S : Finset (Fin Γ.numVerts)) : Set Γ.Point :=
  { z | ∃ u ∈ S, ∃ w ∈ S, z ∈ Metric.metricSegment Γ.Point (.vertex u) (.vertex w) }

private lemma spanSet_convex {Γ : FinMetricTree} {S : Finset (Fin Γ.numVerts)}
    {x y z : Γ.Point} (hx : x ∈ SpanSet Γ S) (hy : y ∈ SpanSet Γ S)
    (hz : z ∈ Metric.metricSegment Γ.Point x y) : z ∈ SpanSet Γ S := by
  have hleft {a b w z : Γ.Point} (hw : w ∈ Metric.metricSegment Γ.Point a b)
      (hzw : z ∈ Metric.metricSegment Γ.Point a w) : z ∈ Metric.metricSegment Γ.Point a b := by
    rw [Metric.mem_metricSegment_iff] at hw hzw ⊢
    linarith [dist_triangle a z b, dist_triangle z w b]
  rcases hx with ⟨a, ha, b, hb, hxa⟩; rcases hy with ⟨c, hc, d, hd, hyd⟩
  rcases mem_metricSegment_split_union (c := .vertex a) hz with h1 | h2
  · rw [Metric.metricSegment_comm] at h1; exact ⟨a, ha, b, hb, hleft hxa h1⟩
  · rcases mem_metricSegment_split_union (c := .vertex c) h2 with h21 | h22
    · exact ⟨a, ha, c, hc, h21⟩
    · exact ⟨c, hc, d, hd, hleft hyd h22⟩

/-- Gate projection of a point `y` in an $\mathbb{R}$-tree `T` onto an isometric image of
`SpanSet Γ S`. -/
theorem exists_gate_on_span (Γ : FinMetricTree) {S : Finset (Fin Γ.numVerts)}
    (hS2 : 2 ≤ S.card) (hE : 0 < Γ.numEdges) {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {ψ : SpanSet Γ S → T} (hψ : Isometry ψ) (y : T) :
    ∃ (e : Fin Γ.numEdges) (t : ℝ), 0 ≤ t ∧ t ≤ Γ.graph.edgeLen e ∧
      ∃ (hg : edgePoint Γ e false t ∈ SpanSet Γ S), ∀ (x : Γ.Point) (hx : x ∈ SpanSet Γ S),
        dist (ψ ⟨x, hx⟩) y =
          dist x (edgePoint Γ e false t) + dist (ψ ⟨edgePoint Γ e false t, hg⟩) y := by
  classical
  have : Nonempty S := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
  let u_sp (u : S) : SpanSet Γ S :=
    ⟨.vertex u.1, ⟨u.1, u.2, u.1, u.2, Metric.left_mem_metricSegment _ _⟩⟩
  let s (p : S × S) : ℝ := (dist (.vertex p.1.1 : Γ.Point) (.vertex p.2.1) +
    dist (ψ (u_sp p.1)) y - dist (ψ (u_sp p.2)) y) / 2
  have hs (p : S × S) : s p ∈ Set.Icc 0 (dist (.vertex p.1.1 : Γ.Point) (.vertex p.2.1)) := by
    have hpuw : dist (ψ (u_sp p.1)) (ψ (u_sp p.2)) =
        dist (.vertex p.1.1 : Γ.Point) (.vertex p.2.1) := hψ.dist_eq _ _
    refine ⟨by dsimp [s]; linarith [dist_triangle (ψ (u_sp p.2)) (ψ (u_sp p.1)) y,
      dist_comm (ψ (u_sp p.2)) (ψ (u_sp p.1))],
      by dsimp [s]; linarith [dist_triangle (ψ (u_sp p.1)) (ψ (u_sp p.2)) y]⟩
  let zp (p : S × S) : Γ.Point :=
    Metric.IsRealTree.pointAtDist (.vertex p.1.1) (.vertex p.2.1) ⟨s p, hs p⟩
  have hzp (p : S × S) : zp p ∈ SpanSet Γ S :=
    ⟨p.1.1, p.1.2, p.2.1, p.2.2, Metric.IsRealTree.pointAtDist_mem_metricSegment _ _ _⟩
  have hseg_min (u w : S) {z : Γ.Point}
      (hz_seg : z ∈ Metric.metricSegment Γ.Point (.vertex u.1) (.vertex w.1))
      (hz : z ∈ SpanSet Γ S) : dist (ψ ⟨zp (u, w), hzp (u, w)⟩) y ≤ dist (ψ ⟨z, hz⟩) y := by
    have hfor (q : Γ.Point) (hq : q ∈ Metric.metricSegment Γ.Point (.vertex u.1) (.vertex w.1))
        (hqsp : q ∈ SpanSet Γ S) :
        dist (ψ ⟨q, hqsp⟩) y = (dist (ψ (u_sp u)) y + dist (ψ (u_sp w)) y -
          dist (.vertex u.1 : Γ.Point) (.vertex w.1)) / 2 +
          |dist (.vertex u.1 : Γ.Point) q - s (u, w)| := by
      have hq' : ψ ⟨q, hqsp⟩ ∈ Metric.metricSegment T (ψ (u_sp u)) (ψ (u_sp w)) := by
        rw [Metric.mem_metricSegment_iff, hψ.dist_eq, hψ.dist_eq, hψ.dist_eq]
        exact Metric.mem_metricSegment_iff.mp hq
      have hd3 := realTree_dist_third_of_mem_metricSegment (c := y) hq'
      have hdu : dist (ψ (u_sp u)) (ψ ⟨q, hqsp⟩) = dist (.vertex u.1 : Γ.Point) q := hψ.dist_eq _ _
      have hdw : dist (ψ (u_sp u)) (ψ (u_sp w)) =
          dist (.vertex u.1 : Γ.Point) (.vertex w.1) := hψ.dist_eq _ _
      rw [dist_comm y] at hd3; rw [hd3, hdu, hdw]
    rw [hfor _ hz_seg hz, hfor _ (Metric.IsRealTree.pointAtDist_mem_metricSegment _ _ _)
      (hzp (u, w)), Metric.IsRealTree.dist_left_pointAtDist, sub_self, abs_zero, add_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image (Finset.univ : Finset (S × S))
    (fun p ↦ dist (ψ ⟨zp p, hzp p⟩) y) Finset.univ_nonempty
  let g : SpanSet Γ S := ⟨zp p₀, hzp p₀⟩
  have hg_min : ∀ z (hz : z ∈ SpanSet Γ S), dist (ψ g) y ≤ dist (ψ ⟨z, hz⟩) y := by
    rintro z ⟨u, hu, w, hw, hzuw⟩
    exact (hp₀ (⟨u, hu⟩, ⟨w, hw⟩) (Finset.mem_univ _)).trans
      (hseg_min ⟨u, hu⟩ ⟨w, hw⟩ hzuw ⟨u, hu, w, hw, hzuw⟩)
  obtain ⟨e, t, ht0, htL, hge⟩ := vertex_cover_edgePoint Γ hE g.1
  refine ⟨e, t, ht0, htL, hge ▸ g.2, fun x hx ↦ ?_⟩
  let x' : SpanSet Γ S := ⟨x, hx⟩
  obtain ⟨m, ⟨hm1, hm2, hm3⟩, -⟩ := Metric.IsRealTree.existsUnique_median (ψ x') (ψ g) y
  have hs_le : dist (ψ x') m ≤ dist x g.1 := by
    have hm1' := Metric.mem_metricSegment_iff.mp hm1
    change dist (ψ x') m ≤ dist x' g; rw [← hψ.dist_eq]
    linarith [(dist_nonneg : 0 ≤ dist m (ψ g))]
  let z_pt := Metric.IsRealTree.pointAtDist x g.1 ⟨dist (ψ x') m, dist_nonneg, hs_le⟩
  have hz_span : z_pt ∈ SpanSet Γ S := spanSet_convex hx g.2
    (Metric.IsRealTree.pointAtDist_mem_metricSegment x g.1 _)
  have hψz_eq : ψ ⟨z_pt, hz_span⟩ = m := Metric.IsRealTree.eq_of_mem_metricSegment_of_dist_eq (by
    rw [Metric.mem_metricSegment_iff, hψ.dist_eq, hψ.dist_eq, hψ.dist_eq]
    exact Metric.mem_metricSegment_iff.mp (Metric.IsRealTree.pointAtDist_mem_metricSegment x g.1 _))
    hm1 (by rw [hψ.dist_eq]; exact Metric.IsRealTree.dist_left_pointAtDist x g.1 _)
  have hmg : dist (ψ g) m = 0 := by
    have hm2' := Metric.mem_metricSegment_iff.mp hm2
    have hmy : dist m y = dist (ψ ⟨z_pt, hz_span⟩) y := congrArg (dist · y) hψz_eq.symm
    linarith [hg_min z_pt hz_span, (dist_nonneg : 0 ≤ dist (ψ g) m)]
  have hans : dist (ψ x') y = dist x g.1 + dist (ψ g) y := by
    rw [← Metric.mem_metricSegment_iff.mp hm3, (dist_eq_zero.mp hmg).symm, hψ.dist_eq]; rfl
  simpa only [show g = ⟨edgePoint Γ e false t, hge ▸ g.2⟩ from Subtype.ext hge] using hans

private structure AttachPt (Γ : FinMetricTree) (o : Γ.Point) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) where
  val : Fin Γ.numVerts ⊕ Unit

private noncomputable def attachDist (Γ : FinMetricTree) (o : Γ.Point) (ℓ : ℝ) {hℓ : 0 ≤ ℓ} :
    AttachPt Γ o ℓ hℓ → AttachPt Γ o ℓ hℓ → ℝ
  | ⟨.inl u⟩, ⟨.inl w⟩ => dist (.vertex u : Γ.Point) (.vertex w)
  | ⟨.inl u⟩, ⟨.inr _⟩ => dist (.vertex u : Γ.Point) o + ℓ
  | ⟨.inr _⟩, ⟨.inl w⟩ => dist (.vertex w : Γ.Point) o + ℓ
  | ⟨.inr _⟩, ⟨.inr _⟩ => 0

private noncomputable local instance instPseudoMetricSpaceAttachPt
    (Γ : FinMetricTree) (o : Γ.Point) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    PseudoMetricSpace (AttachPt Γ o ℓ hℓ) where
  dist := attachDist Γ o ℓ
  dist_self x := by rcases x with ⟨x⟩; cases x <;> simp [attachDist]
  dist_comm x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; cases x <;> cases y; exacts [dist_comm _ _, rfl, rfl, rfl]
  dist_triangle x y z := by
    rcases x with ⟨x1 | _⟩ <;> rcases y with ⟨y1 | _⟩ <;> rcases z with ⟨z1 | _⟩ <;>
      simp only [attachDist]
    · exact dist_triangle _ _ _
    · linarith [dist_triangle (.vertex x1 : Γ.Point) (.vertex y1) o]
    · linarith [dist_triangle (.vertex x1 : Γ.Point) o (.vertex z1),
        dist_comm o (.vertex z1 : Γ.Point)]
    · linarith [(dist_nonneg : 0 ≤ dist (.vertex x1 : Γ.Point) o)]
    · linarith [dist_triangle (.vertex z1 : Γ.Point) (.vertex y1) o,
        dist_comm (.vertex z1 : Γ.Point) (.vertex y1)]
    · linarith [(dist_nonneg : 0 ≤ dist (.vertex y1 : Γ.Point) o)]
    · linarith [(dist_nonneg : 0 ≤ dist (.vertex z1 : Γ.Point) o)]
    · norm_num

private lemma attachPt_fourPoint (Γ : FinMetricTree) (o : Γ.Point) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    Metric.SatisfiesFourPointCondition (AttachPt Γ o ℓ hℓ) := by
  rw [Metric.satisfiesFourPointCondition_iff_distinct]; intro s t u v hst hsu hsv htu htv huv
  let φ : AttachPt Γ o ℓ hℓ → Γ.Point | ⟨.inl x⟩ => .vertex x | ⟨.inr _⟩ => o
  let wt : AttachPt Γ o ℓ hℓ → ℝ | ⟨.inl _⟩ => 0 | ⟨.inr _⟩ => ℓ
  have hsh : ∀ {p q : AttachPt Γ o ℓ hℓ}, p ≠ q → dist p q = dist (φ p) (φ q) + wt p + wt q := by
    intro p q hpq; rcases p with ⟨x | _⟩ <;> rcases q with ⟨y | _⟩
    · change dist (.vertex x : Γ.Point) (.vertex y) = _; ring
    · change dist (.vertex x : Γ.Point) o + ℓ = dist (.vertex x : Γ.Point) o + 0 + ℓ; ring
    · change dist (.vertex y : Γ.Point) o + ℓ = dist o (.vertex y : Γ.Point) + ℓ + 0
      rw [dist_comm]; ring
    · exact False.elim (hpq (congrArg AttachPt.mk (by simp)))
  have h4 := Metric.satisfiesFourPointCondition_iff.mp
    (Metric.IsRealTree.satisfiesFourPointCondition Γ.Point)
  rw [hsh hst, hsh huv, hsh hsu, hsh htv, hsh hsv, hsh htu.symm]; refine ⟨?_, ?_, ?_⟩
  · rcases le_max_iff.mp (h4 (φ s) (φ t) (φ u) (φ v)) with h | h
    exacts [le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)]
  · rcases le_max_iff.mp (h4 (φ s) (φ u) (φ t) (φ v)) with h | h
    exacts [le_max_of_le_left (by linarith [dist_comm (φ t) (φ u)]),
      le_max_of_le_right (by linarith [dist_comm (φ t) (φ u)])]
  · rcases le_max_iff.mp (h4 (φ s) (φ v) (φ u) (φ t)) with h | h
    exacts [le_max_of_le_right (by linarith [dist_comm (φ v) (φ t)]),
      le_max_of_le_left (by linarith)]

/-- Isometric attachment of a new pendant vertex at distance `ℓ ≥ 0` from `o ∈ Γ.Point`. -/
structure PointAttachment (Γ : FinMetricTree) (o : Γ.Point) (ℓ : ℝ) where
  /-- Enlarged finite metric tree. -/ tree : FinMetricTree
  /-- Isometric embedding `Γ.Point → tree.Point`. -/ emb : Γ.Point → tree.Point
  /-- Proof that `emb` is an isometry. -/ isometry_emb : Isometry emb
  /-- Vertex map on old vertices. -/ embVert : Fin Γ.numVerts → Fin tree.numVerts
  /-- Compatibility of `emb` and `embVert`. -/
  emb_vertex : ∀ u, emb (.vertex u) = .vertex (embVert u)
  /-- Newly attached vertex. -/ ptVert : Fin tree.numVerts
  /-- Distance formula from every embedded point to the attached vertex. -/
  dist_emb_pt : ∀ x : Γ.Point, dist (emb x) (.vertex ptVert) = dist x o + ℓ

private lemma point_mem_span_univ (Γ : FinMetricTree) (z : Γ.Point) :
    ∃ u ∈ (Finset.univ : Finset (Fin Γ.numVerts)),
      ∃ w ∈ (Finset.univ : Finset (Fin Γ.numVerts)),
      z ∈ Metric.metricSegment Γ.Point (.vertex u) (.vertex w) := by
  by_cases hE : 0 < Γ.numEdges
  · obtain ⟨e, t, ht0, htL, rfl⟩ := vertex_cover_edgePoint Γ hE z
    refine ⟨Γ.graph.src e, Finset.mem_univ _, Γ.graph.tgt e, Finset.mem_univ _,
      Metric.mem_metricSegment_iff.mpr ?_⟩
    have h1 := dist_edgeEndpoints_edgePoint_left Γ e false ht0 htL
    have h2 := dist_edgeEndpoints_edgePoint_right Γ e false ht0 htL
    have h3 := dist_edgeEndpoints Γ e false
    simp only [edgeEndpoints, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3; linarith
  · have hE0 : Γ.numEdges = 0 := by omega
    cases z with
    | vertex v =>
      exact ⟨v, Finset.mem_univ _, v, Finset.mem_univ _, Metric.left_mem_metricSegment _ _⟩
    | edge e _ => exact absurd e.isLt (by omega)
    | ray r _ => exact r.elim

/-- Constructively attach a new vertex at distance `ℓ ≥ 0` from any point `o ∈ Γ.Point` via
Buneman's four-point theorem. -/
noncomputable def attachPoint (Γ : FinMetricTree) (o : Γ.Point) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    PointAttachment Γ o ℓ := by
  classical
  let _ : Finite (AttachPt Γ o ℓ hℓ) := Finite.of_equiv (Fin Γ.numVerts ⊕ Unit)
    ⟨AttachPt.mk, AttachPt.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hex := MetricGraph.exists_isMetricTree_vertex_isometry (attachPt_fourPoint Γ o hℓ)
  let nV := hex.choose; let nE := hex.choose_spec.choose
  let G' := hex.choose_spec.choose_spec.choose
  let hG' := hex.choose_spec.choose_spec.choose_spec.choose
  let _ : Fact G'.IsPreconnected := ⟨hG'.isPreconnected⟩
  let _ : Fact G'.HasPosInfEdgeLen := ⟨hG'.hasPosInfEdgeLen⟩
  let v := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hv : Isometry fun x : AttachPt Γ o ℓ hℓ ↦ (MetricGraph.Point.vertex (v x) : G'.Point) :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let T' : FinMetricTree := ⟨nV, nE, G', hG'⟩
  have _ : Metric.IsRealTree T'.Point := T'.instIsRealTreePoint
  have hexψ := isometry_extend_of_segment_span_set (Γ := Γ) (Sub := Set.univ) (S := Finset.univ)
    (fun z _ ↦ point_mem_span_univ Γ z) (T := T') (p := fun u ↦ .vertex (v ⟨.inl u.1⟩))
    (fun u w ↦ (hv.dist_eq ⟨.inl u.1⟩ ⟨.inl w.1⟩).trans rfl)
  let emb : Γ.Point → T'.Point := fun z ↦ hexψ.choose ⟨z, Set.mem_univ z⟩
  have hemb_iso : Isometry emb :=
    Isometry.of_dist_eq fun x y ↦ hexψ.choose_spec.1.dist_eq ⟨x, _⟩ ⟨y, _⟩
  have hemb_v : ∀ u, emb (.vertex u) = .vertex (v ⟨.inl u⟩) :=
    fun u ↦ hexψ.choose_spec.2 ⟨u, Finset.mem_univ u⟩ (Set.mem_univ _)
  refine ⟨T', emb, hemb_iso, fun u ↦ v ⟨.inl u⟩, hemb_v, v ⟨.inr ()⟩, fun x ↦ ?_⟩
  obtain ⟨u, -, w, -, hxseg⟩ := point_mem_span_univ Γ x
  have hux : emb x ∈ Metric.metricSegment T'.Point (emb (.vertex u)) (emb (.vertex w)) := by
    rw [Metric.mem_metricSegment_iff, hemb_iso.dist_eq, hemb_iso.dist_eq, hemb_iso.dist_eq]
    exact Metric.mem_metricSegment_iff.mp hxseg
  have hc1 : dist (emb (.vertex u)) (.vertex (v ⟨.inr ()⟩)) = dist (.vertex u : Γ.Point) o + ℓ := by
    rw [hemb_v u]; exact (hv.dist_eq ⟨.inl u⟩ ⟨.inr ()⟩).trans rfl
  have hc2 : dist (emb (.vertex w)) (.vertex (v ⟨.inr ()⟩)) = dist (.vertex w : Γ.Point) o + ℓ := by
    rw [hemb_v w]; exact (hv.dist_eq ⟨.inl w⟩ ⟨.inr ()⟩).trans rfl
  have hleft := realTree_dist_third_of_mem_metricSegment (c := .vertex (v ⟨.inr ()⟩)) hux
  have hright := realTree_dist_third_of_mem_metricSegment (c := o) hxseg
  rw [dist_comm (emb x), hleft, hc1, hc2, hemb_iso.dist_eq, hemb_iso.dist_eq, dist_comm x o, hright]
  have habs :
      (dist (.vertex u : Γ.Point) (.vertex w) + (dist (.vertex u : Γ.Point) o + ℓ) -
        (dist (.vertex w : Γ.Point) o + ℓ)) / 2 =
      (dist (.vertex u : Γ.Point) (.vertex w) + dist (.vertex u : Γ.Point) o -
        dist (.vertex w : Γ.Point) o) / 2 := by ring
  rw [habs]; ring

/-- Prefix sum of edge lengths along a path metric tree. -/
@[expose] noncomputable def pathPref (n : ℕ) (len : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 < k then len i else 0

/-- Defining equation of `pathPref`. -/
theorem pathPref_def (n : ℕ) (len : Fin n → ℝ) (k : ℕ) :
    pathPref n len k = ∑ i : Fin n, if i.1 < k then len i else 0 := rfl

private lemma pathPref_succ (n : ℕ) (len : Fin n → ℝ) (i : Fin n) :
    pathPref n len (i.1 + 1) - pathPref n len i.1 = len i := by
  simp only [pathPref, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i (fun j _ hne ↦ by
    have := Fin.val_ne_of_ne hne; split_ifs <;> first | omega | simp)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma pathMetricGraph_walk_le (n : ℕ) (len : Fin n → ℝ) (hlen : ∀ i, 0 < len i) :
    ∀ (d i j : ℕ) (_hij : i ≤ j), j - i = d → ∀ (hj : j < n + 1),
      ∃ w : (MetricGraph.ofEdgeLen Fin.castSucc Fin.succ len hlen Empty.elim).Walk
          ⟨i, by omega⟩ ⟨j, hj⟩,
        w.length = pathPref n len j - pathPref n len i := by
  intro d; induction d with
  | zero =>
    intro i j hij hdiff hj
    obtain rfl : i = j := by omega
    exact ⟨.nil (⟨i, hj⟩ : Fin (n + 1)), by simp⟩
  | succ d ih =>
    intro i j hij hdiff hj; obtain ⟨w, hw⟩ := ih (i + 1) j (by omega) (by omega) hj
    refine ⟨.consFwd ⟨i, by omega⟩ rfl rfl w, ?_⟩
    change len ⟨i, by omega⟩ + w.length = pathPref n len j - pathPref n len i
    rw [hw, ← pathPref_succ n len ⟨i, by omega⟩]; ring

/-- Path metric tree on `n + 1` vertices with positive edge lengths `len`. -/
@[expose] noncomputable def pathTree (n : ℕ) (len : Fin n → ℝ) (hlen : ∀ i, 0 < len i) :
    FinMetricTree :=
  ⟨n + 1, n, MetricGraph.ofEdgeLen Fin.castSucc Fin.succ len hlen Empty.elim, by
    rw [MetricGraph.isMetricTree_iff_card_eq]
    have hpc : (MetricGraph.ofEdgeLen Fin.castSucc Fin.succ len hlen Empty.elim).IsPreconnected :=
      fun u v ↦ by
        rcases le_total u.1 v.1 with h | h
        · obtain ⟨w, -⟩ := pathMetricGraph_walk_le n len hlen (v.1 - u.1) u.1 v.1 h rfl v.isLt
          exact ⟨w⟩
        · obtain ⟨w, -⟩ := pathMetricGraph_walk_le n len hlen (u.1 - v.1) v.1 u.1 h rfl u.isLt
          exact ⟨w.reverse⟩
    exact ⟨⟨⟨0⟩, hpc⟩, inferInstance, by simp⟩⟩

/-- Number of vertices of `pathTree`. -/
@[simp] theorem pathTree_numVerts {n : ℕ} {len : Fin n → ℝ} {hlen : ∀ i, 0 < len i} :
    (pathTree n len hlen).numVerts = n + 1 := rfl

/-- Number of edges of `pathTree`. -/
@[simp] theorem pathTree_numEdges {n : ℕ} {len : Fin n → ℝ} {hlen : ∀ i, 0 < len i} :
    (pathTree n len hlen).numEdges = n := rfl

/-- Source vertex of edge `e` in `pathTree`. -/
@[simp] theorem pathTree_src {n : ℕ} {len : Fin n → ℝ} {hlen : ∀ i, 0 < len i}
    (e : Fin n) : (pathTree n len hlen).graph.src e = Fin.castSucc e := rfl

/-- Target vertex of edge `e` in `pathTree`. -/
@[simp] theorem pathTree_tgt {n : ℕ} {len : Fin n → ℝ} {hlen : ∀ i, 0 < len i}
    (e : Fin n) : (pathTree n len hlen).graph.tgt e = Fin.succ e := rfl

/-- Length of edge `e` in `pathTree`. -/
@[simp] theorem pathTree_edgeLen {n : ℕ} {len : Fin n → ℝ} {hlen : ∀ i, 0 < len i}
    (e : Fin n) : (pathTree n len hlen).graph.edgeLen e = len e := rfl

/-- Distance between two vertices of `pathTree` equals the absolute difference of prefix sums. -/
theorem dist_pathTree_vertex' (n : ℕ) (len : Fin n → ℝ) (hlen : ∀ i, 0 < len i)
    (u v : Fin (pathTree n len hlen).numVerts) :
    dist (.vertex u : (pathTree n len hlen).Point) (.vertex v) =
      |pathPref n len v.1 - pathPref n len u.1| := by
  let G := (pathTree n len hlen).graph
  have hu_le : ∀ {a b : Fin (n + 1)}, a.1 ≤ b.1 →
      dist (.vertex a : (pathTree n len hlen).Point) (.vertex b) ≤
        pathPref n len b.1 - pathPref n len a.1 := fun {a b} hab ↦
    let ⟨w, hw⟩ := pathMetricGraph_walk_le n len hlen (b.1 - a.1) a.1 b.1 hab rfl b.isLt
    (G.dist_vertex_le_walk_length w).trans_eq hw
  have hle : dist (.vertex u : (pathTree n len hlen).Point) (.vertex v) ≤
      |pathPref n len v.1 - pathPref n len u.1| := by
    rcases le_total u.1 v.1 with h | h
    · exact (hu_le h).trans (le_abs_self _)
    · rw [dist_comm]; exact (hu_le h).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  let φ : Fin (n + 1) → ℝ := fun k ↦ pathPref n len k.1
  let uE : Fin n → ℝ → ℝ := fun e s ↦ pathPref n len e.1 + s
  have hge := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun φ uE Empty.elim)
    (fun (e : Fin n) s hs r hr ↦ by
      have h0 : uE e 0 = φ (G.src e) := by simp [uE, φ, G, pathTree_src]
      have h1 : uE e (G.edgeLen e) = φ (G.tgt e) := by
        change pathPref n len e.1 + len e = pathPref n len (e.1 + 1)
        linarith [pathPref_succ n len e]
      rw [G.mkFun_edgeMap φ uE Empty.elim e h0 h1 hr,
        G.mkFun_edgeMap φ uE Empty.elim e h0 h1 hs]
      simp [uE]) (fun r ↦ r.elim) (.vertex u) (.vertex v)
  have hgu : G.mkFun φ uE Empty.elim (.vertex u) = φ u := G.mkFun_vertex φ uE Empty.elim u
  have hgv : G.mkFun φ uE Empty.elim (.vertex v) = φ v := G.mkFun_vertex φ uE Empty.elim v
  rw [hgu, hgv] at hge
  exact le_antisymm hle hge

end MetricTreeGeometry

end Papers.arxiv_2609_19372

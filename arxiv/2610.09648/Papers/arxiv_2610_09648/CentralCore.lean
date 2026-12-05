module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.CoreBuilder

/-!
# Initial Central Subgraph, Shallow Attachments, and Axis Choice (`arXiv:2610.09648`)

Shortest-path tree instantiation of `AlignedTrees`, potential-telescoping core distance bounds,
outside-vertex distance bounds, shallow-attachment refinements, and the axis-choice theorem in
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `initialAlignedTrees`: shortest-path tree instantiation of `AlignedTrees` along `Q`.
* `initialCore_dist_le`, `central_core`, `exists_mem_coreGraph_dist_le_of_mem_partX`,
  `exists_mem_coreGraph_dist_le_of_mem_partY`, `edistToSet_coreGraph_le_of_mem_partX`,
  `edistToSet_coreGraph_le_of_mem_partY`: core and outside-vertex distance bounds.
* `initialCore_dist_of_source_shallow`, `initialCore_dist_of_target_shallow`,
  `initialCore_dist_of_both_shallow`, `initialCore_dist_critPair`: shallow-attachment bounds.
* `edgeCoverRadius`, `edgeCoverRadius_le_iff`, `axis_choice_of_one_le_excessRad`,
  `axis_choice_of_odd`: edge covering radius and axis-choice theorems.

## Source correspondence

* `new.tex`, Section 2 (`\label{lem:central-core}`,
  lines 77–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09648

open Graph
open scoped Graph Sym2

section InitialTrees
variable {V : Type*}

/-- Shortest-path tree instantiation of `AlignedTrees G` rooted at `p` and `q` containing `Q`. -/
@[expose] noncomputable def initialAlignedTrees (G : SimpleGraph V) (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hd : 1 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G) :
    AlignedTrees G where
  p := p; q := q; hG := hG; hbridge := hbridge; hd := hd; heven := heven
  hpq := hpq; Q := Q; hQ := hQ
  parentX := geodesicParent G hG p (walkPredecessorOverride Q)
  parentY := geodesicParent G hG q (walkTwoBranchOverride Q (radNat G))
  rankY := G.dist q
  parentX_step := by
    intro x hx hne; obtain ⟨hadj, hdp⟩ := geodesicParent_adj_and_dist hG
      (walkPredecessorOverride_spec hG (hQ.trans hpq.symm)) hne
    have htri : G.dist q x ≤ G.dist q (geodesicParent G hG p (walkPredecessorOverride Q) x) +
        G.dist (geodesicParent G hG p (walkPredecessorOverride Q) x) x := hG.dist_triangle
    have hux := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    refine ⟨hadj, hdp, ?_⟩; rw [mem_partX_iff] at hx ⊢; omega
  parentX_getVert := by
    intro i hi; have hi_lt : i < Q.length := by
      rw [hQ]; have := diamParity_eq_zero_or_one G.diam
      simp only [critIdx_def, excessRad_def] at hi; omega
    obtain ⟨hne, hover⟩ := walkPredecessorOverride_getVert_succ (hQ.trans hpq.symm) hi_lt
    exact geodesicParent_eq_of_some hG hne hover
  rankY_q := G.dist_self
  parentY_step := by
    intro y hy hne
    have hq_vert : Q.getVert (radNat G) = q := by rw [← hQ, SimpleGraph.Walk.getVert_length]
    have hspec : ∀ v u, walkTwoBranchOverride Q (radNat G) v = some u →
        G.Adj v u ∧ G.dist q u + 1 = G.dist q v := fun v u h ↦ by
      simpa [hq_vert] using walkTwoBranchOverride_spec hG (hQ.trans hpq.symm) hQ.symm.le v u h
    obtain ⟨hadj, hdq⟩ := geodesicParent_adj_and_dist hG hspec hne
    set u := geodesicParent G hG q (walkTwoBranchOverride Q (radNat G)) y
    have htri : G.dist p y ≤ G.dist p u + G.dist u y := hG.dist_triangle
    have huy := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    refine ⟨hadj, hdq, ?_⟩; rw [mem_partY_iff] at hy ⊢; omega
  parentY_getVert := by
    intro i _ hi_lt
    have hq_vert : Q.getVert (radNat G) = q := by rw [← hQ, SimpleGraph.Walk.getVert_length]
    obtain ⟨hne, hover⟩ := walkTwoBranchOverride_getVert_lt (hQ.trans hpq.symm) hQ.symm.le hi_lt
    rw [hq_vert] at hne; exact geodesicParent_eq_of_some hG hne hover
  rankY_getVert := fun i _ hi_le ↦ by
    have hd := (dist_getVert_of_geodesic hG (hQ.trans hpq.symm) (hQ.symm ▸ hi_le)).2
    rwa [hQ] at hd

section Projections
variable {G : SimpleGraph V} (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (hd : 1 ≤ G.diam)
  (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
  {p q : V} (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G)
@[simp] lemma initialAlignedTrees_p :
    (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).p = p := rfl
@[simp] lemma initialAlignedTrees_q :
    (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).q = q := rfl
@[simp] lemma initialAlignedTrees_Q :
    (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).Q = Q := rfl
@[simp] lemma initialAlignedTrees_rankY_apply (v : V) :
    (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).rankY v = G.dist q v := rfl
end Projections
end InitialTrees

section CentralCoreBounds
variable {V : Type*} {G : SimpleGraph V}

/-- Every adjacent pair `(x, y)` satisfies `radNat G ≤ G.dist p x + 1 + G.dist q y`. -/
theorem radNat_le_cross_sum (hG : G.Connected) {p q x y : V} (hpq : G.dist p q = radNat G)
    (hadj : G.Adj x y) : radNat G ≤ G.dist p x + 1 + G.dist q y := by
  have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have htri1 : G.dist p q ≤ G.dist p x + G.dist x q := hG.dist_triangle
  have htri2 : G.dist x q ≤ G.dist x y + G.dist y q := hG.dist_triangle
  rw [G.dist_comm (u := y) (v := q)] at htri2; omega

/-- Excess `G.dist p x + 1 + G.dist q y - radNat G` of any crossing edge is at most `G.diam`. -/
theorem cross_excess_le_diam [Finite V] (hG : G.Connected) {p q x y : V}
    (hp : p ∈ G.center) (hx : x ∈ partX G p q) (hy : y ∈ partY G p q) :
    G.dist p x + 1 + G.dist q y - radNat G ≤ G.diam := by
  rw [mem_partX_iff, partThreshold_def] at hx; rw [mem_partY_iff, partThreshold_def] at hy
  have := dist_le_radNat_of_mem_center hG hp x; have := dist_le_radNat_of_mem_center hG hp y
  have := dist_le_diam_of_connected hG q x; have := dist_le_diam_of_connected hG q y
  have := eq_two_mul_halfDiam_add_diamParity G.diam
  have := radNat_eq hG; have := diamParity_eq_zero_or_one G.diam; omega

/-- On `Q ∩ X` (`i ≤ critIdx`), `potential G p q (Q.getVert i) = i`. -/
theorem potential_getVert_of_le_critIdx [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p q : V}
    (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G) {i : ℕ}
    (hi : i ≤ critIdx G.diam (radNat G)) : potential G p q (Q.getVert i) = (i : ℤ) := by
  have hi_rad : i ≤ radNat G := hi.trans (critIdx_lt_radNat hG heven).le
  rw [potential_of_mem_partX ((getVert_mem_partX_iff hG heven hpq hQ hi_rad).mpr hi),
    (dist_getVert_of_geodesic hG (hQ.trans hpq.symm) (hQ.symm ▸ hi_rad)).1]

/-- On `Q ∩ Y` (`critIdx + 1 ≤ i ≤ radNat G`), `potential G p q (Q.getVert i) = G.diam + i`. -/
theorem potential_getVert_of_critIdx_lt [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p q : V}
    (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G) {i : ℕ}
    (hic : critIdx G.diam (radNat G) + 1 ≤ i) (hir : i ≤ radNat G) :
    potential G p q (Q.getVert i) = (G.diam : ℤ) + (i : ℤ) := by
  have hd := (dist_getVert_of_geodesic hG (hQ.trans hpq.symm) (hQ.symm ▸ hir)).2
  rw [hQ] at hd
  rw [potential_of_mem_partY ((getVert_mem_partY_iff hG heven hpq hQ hir).mpr hic), hd]; omega

/-- Potential increases by `1` along any `X`-tree step `u → v`. -/
theorem initialCore_potential_step_partX {p q u v : V} (hu : u ∈ partX G p q)
    (hv : v ∈ partX G p q) (hstep : G.dist p u + 1 = G.dist p v) :
    potential G p q v - potential G p q u = 1 := by
  rw [potential_of_mem_partX hu, potential_of_mem_partX hv]; omega

/-- Potential increases by `1` along any `Y`-tree step `u → v` towards `q`. -/
theorem initialCore_potential_step_partY {p q u v : V} (hu : u ∈ partY G p q)
    (hv : v ∈ partY G p q) (hstep : G.dist q v + 1 = G.dist q u) :
    potential G p q v - potential G p q u = 1 := by
  rw [potential_of_mem_partY hu, potential_of_mem_partY hv]; omega

/-- Potential change across a crossing step `x → y` equals `G.diam + 1 - m` and is at least `1`. -/
theorem initialCore_potential_step_noncritCross [Finite V] (hG : G.Connected) {p q x y : V}
    (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (hx : x ∈ partX G p q)
    (hy : y ∈ partY G p q) (hadj : G.Adj x y) :
    potential G p q y - potential G p q x =
      (G.diam : ℤ) + 1 - ((G.dist p x + 1 + G.dist q y - radNat G : ℕ) : ℤ) ∧
    1 ≤ potential G p q y - potential G p q x := by
  have := radNat_le_cross_sum hG hpq hadj; have := cross_excess_le_diam hG hp hx hy
  rw [potential_of_mem_partX hx, potential_of_mem_partY hy]; omega

/-- Along a noncritical reversed `Q` step `Q_{j+1} → Q_j`, potential changes by `-1`. -/
theorem initialCore_potential_step_revQ_ne_crit [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p q : V}
    (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G) {j : ℕ}
    (hj : j < radNat G) (hne : j ≠ critIdx G.diam (radNat G)) :
    potential G p q (Q.getVert j) - potential G p q (Q.getVert (j + 1)) = -1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [potential_getVert_of_le_critIdx hG heven hpq hQ hlt.le,
      potential_getVert_of_le_critIdx hG heven hpq hQ hlt]; omega
  · rw [potential_getVert_of_critIdx_lt hG heven hpq hQ hgt hj.le,
      potential_getVert_of_critIdx_lt hG heven hpq hQ (by omega) hj]; omega

/-- Along the reversed critical step `Q_{c+1} → Q_c`, potential changes by `-G.diam - 1`. -/
theorem initialCore_potential_step_revQ_crit [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p q : V}
    (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G) :
    let c := critIdx G.diam (radNat G)
    potential G p q (Q.getVert c) - potential G p q (Q.getVert (c + 1)) = -(G.diam : ℤ) - 1 := by
  dsimp only; have hc := critIdx_lt_radNat hG heven
  rw [potential_getVert_of_le_critIdx hG heven hpq hQ le_rfl,
    potential_getVert_of_critIdx_lt hG heven hpq hQ le_rfl hc]; omega
private lemma walk_edges_nodup_of_le_ofSimpleGraph {H : Graph V (Sym2 V)}
    (hle : H ≤ Graph.ofSimpleGraph G) {u v : V} {w : H.Walk u v} (hw : w.IsPath) :
    w.edges.Nodup := by
  induction w with
  | nil => simp
  | @cons _ _ _ _ h q ih =>
    rw [Walk.isPath_cons] at hw; rw [Walk.edges_cons, List.nodup_cons]
    exact ⟨fun he ↦ hw.2 (by simpa using
      (q.mapLe hle).mem_support_of_isLink_of_mem_edges (h.mono hle) (by simpa using he)), ih hw.1⟩
private lemma head_ne_start_and_tail_ne_end_of_isPath {H : Graph V (Sym2 V)}
    (hle : H ≤ Graph.ofSimpleGraph G) {o : H.Orientation} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) (hfol : w.FollowsOrientation o) {e : E(H)} (he : e.1 ∈ w.edges) :
    (o.head e : V) ≠ u ∧ (o.tail e : V) ≠ v := by
  induction w with
  | nil => simp at he
  | @cons _ _ _ _ h' q ih =>
    rw [Walk.isPath_cons] at hw; rw [Walk.followsOrientation_cons] at hfol
    rw [Walk.edges_cons, List.mem_cons] at he; rcases he with rfl | he_tail
    · rw [(Subtype.ext rfl : e = ⟨e.1, h'.edge_mem⟩), hfol.1, hfol.2.1]
      exact ⟨fun hba ↦ hw.2 (hba ▸ q.start_mem_support), fun hav ↦ hw.2 (hav ▸ q.end_mem_support)⟩
    · refine ⟨fun hhead ↦ hw.2 ?_, (ih hw.1 hfol.2.2 he_tail).2⟩
      simpa [hhead] using (q.mapLe hle).mem_support_of_isLink_of_mem_edges
        (((o.isLink e).mono hle).symm) (by simpa using he_tail)
private lemma exists_cross_step_on_walk {A : Set V} {a b : V} (P : G.Walk a b)
    (ha : a ∈ A) (hb : b ∉ A) : ∃ i < P.length, P.getVert i ∈ A ∧ P.getVert (i + 1) ∉ A := by
  induction P with
  | nil => exact (hb ha).elim
  | @cons _ v _ _ _ ih =>
    by_cases hv : v ∈ A
    · obtain ⟨i, hi, hiA, hiB⟩ := ih hv hb
      exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hiA, by simpa using hiB⟩
    · exact ⟨0, by simp, ha, by simpa using hv⟩

/-- No simple directed path in `T.coreGraph` from `Q_c` or to `Q_{c+1}` uses `T.criticalEdge`. -/
theorem initialCore_criticalEdge_notMem_of_source_or_target [Finite V] (T : AlignedTrees G)
    {u v : V} {w : T.coreGraph.Walk u v} (hw : w.IsPath) (hfol : w.FollowsOrientation T.coreOrient)
    (hend : u = T.Q.getVert T.c ∨ v = T.Q.getVert (T.c + 1)) : T.criticalEdge ∉ w.edges := by
  intro hmem; obtain ⟨hne_u, hne_v⟩ := head_ne_start_and_tail_ne_end_of_isPath T.coreGraph_le
    hw hfol (e := ⟨T.criticalEdge, T.criticalEdge_mem_coreGraph⟩) hmem
  obtain ⟨htail, hhead⟩ := T.coreOrient_criticalEdge
  rcases hend with rfl | rfl <;> [exact hne_u hhead; exact hne_v htail]
private noncomputable def noncritQEdges (T : AlignedTrees G) : List (Sym2 V) :=
  ((List.range (T.c - T.qMinIdx)).map (T.qMinIdx + ·) ++
    (List.range (T.qMaxIdx - (T.c + 1))).map (T.c + 1 + ·)).map
    (fun j ↦ s(T.Q.getVert j, T.Q.getVert (j + 1)))
private lemma noncritQEdges_length [Finite V] (T : AlignedTrees G) :
    (noncritQEdges T).length = T.qSpan - 1 := by
  have := T.qMinIdx_le_c; have := T.c_add_one_le_qMaxIdx; have := T.qSpan_def
  simp only [noncritQEdges, List.length_map, List.length_append, List.length_range]; omega
private lemma mem_noncritQEdges_of_bounds (T : AlignedTrees G) {j : ℕ}
    (hlo : T.qMinIdx ≤ j) (hhi : j < T.qMaxIdx) (hne : j ≠ T.c) :
    s(T.Q.getVert j, T.Q.getVert (j + 1)) ∈ noncritQEdges T := by
  simp only [noncritQEdges, List.mem_map, List.mem_append, List.mem_range]; refine ⟨j, ?_, rfl⟩
  exact (lt_or_gt_of_ne hne).imp (fun _ ↦ ⟨j - T.qMinIdx, by omega, by omega⟩)
    (fun _ ↦ ⟨j - (T.c + 1), by omega, by omega⟩)
private lemma filter_noncritQEdges_length_le [Finite V] [DecidableEq V] (T : AlignedTrees G)
    {L : List (Sym2 V)} (hnd : L.Nodup) :
    (L.filter (fun e ↦ decide (e ∈ noncritQEdges T))).length ≤ T.qSpan - 1 :=
  ((hnd.filter _).subperm fun _ he ↦ by simpa using (List.mem_filter.mp he).2).length_le.trans_eq
    (noncritQEdges_length T)
private lemma exists_shortest_directed_path [Finite V] (T : AlignedTrees G)
    (u v : V(T.coreGraph)) : ∃ w : T.coreGraph.Walk u.1 v.1,
      w.IsPath ∧ w.FollowsOrientation T.coreOrient ∧ w.length = T.coreOrient.dist u v := by
  obtain ⟨pw, hpw, hlen⟩ := T.coreOrient.exists_isPath_length_eq_of_edist_eq_coe
    (T.coreOrient.natCast_dist_eq_edist_of_isStronglyConnected
      T.coreOrient_stronglyConnected u v).symm
  exact ⟨T.coreOrient.forgetWalk pw, (T.coreOrient.isPath_forgetWalk_iff pw).mpr hpw,
    T.coreOrient.followsOrientation_forgetWalk pw, (T.coreOrient.length_forgetWalk pw).trans hlen⟩
section Telescoping
variable [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (hd : 1 ≤ G.diam)
  (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
  {p q : V} (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G)

private lemma initialCore_walk_telescoping [DecidableEq V] (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ {u v : V} (w : T.coreGraph.Walk u v), w.FollowsOrientation T.coreOrient →
      (w.length : ℤ) ≤ potential G p q v - potential G p q u +
        ((G.diam : ℤ) + 2) * ((w.edges.filter (fun e ↦ decide (e = T.criticalEdge))).length : ℤ) +
        2 * ((w.edges.filter (fun e ↦ decide (e ∈ noncritQEdges T))).length : ℤ) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  intro u v w hfol; induction w with
  | nil => simp
  | @cons a b _ e h rest ih =>
    rw [Walk.followsOrientation_cons] at hfol; obtain ⟨htail, hhead, hfol_rest⟩ := hfol
    have hrest := ih hfol_rest; have hcases := T.coreOrient_edge_cases ⟨e, h.edge_mem⟩
    dsimp only [T] at hcases; rw [htail, hhead] at hcases
    simp only [initialAlignedTrees_p, initialAlignedTrees_q, initialAlignedTrees_Q,
      initialAlignedTrees_rankY_apply] at hcases
    have hstep : 1 ≤ (potential G p q b - potential G p q a) +
        (if e = T.criticalEdge then (G.diam : ℤ) + 2 else 0) +
        (if e ∈ noncritQEdges T then (2 : ℤ) else 0) := by
      rcases hcases.2 with c1 | c2 | c3 | ⟨j, hjlo, hjhi, rfl, rfl⟩
      · have := initialCore_potential_step_partX c1.1 c1.2.1 c1.2.2.1; split_ifs <;> omega
      · have := initialCore_potential_step_partY c2.1 c2.2.1 c2.2.2.1; split_ifs <;> omega
      · have := (initialCore_potential_step_noncritCross hG hp hpq c3.1 c3.2.1 c3.2.2.1).2
        split_ifs <;> omega
      · have hj_rad : j < radNat G := lt_of_lt_of_le hjhi T.qMaxIdx_le_radNat
        by_cases hjc : j = T.c
        · subst hjc; have hcrit : e = T.criticalEdge := by rw [hcases.1, Sym2.eq_swap]; rfl
          have hp4 := initialCore_potential_step_revQ_crit hG heven hpq hQ
          dsimp only at hp4; rw [T.c_def]; split_ifs <;> omega
        · have hmem_nc : e ∈ noncritQEdges T := by
            rw [hcases.1, Sym2.eq_swap]; exact mem_noncritQEdges_of_bounds T hjlo hjhi hjc
          rw [T.c_def] at hjc
          have hp4 := initialCore_potential_step_revQ_ne_crit hG heven hpq hQ hj_rad hjc
          split_ifs <;> omega
    have hflt (f : Sym2 V → Bool) : ((e :: rest.edges).filter f).length =
        (if f e then 1 else 0) + (rest.edges.filter f).length := by
      rw [List.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    rw [Walk.length_cons, Walk.edges_cons, hflt, hflt, Nat.cast_add, Nat.cast_add]
    simp only [decide_eq_true_eq]; dsimp only [T] at hstep
    split_ifs at hstep ⊢ <;> push_cast <;> linarith

/-- Simple directed paths avoiding `T.criticalEdge` have length bounded with `2 * (T.qSpan - 1)`. -/
theorem initialCore_path_length_le_of_criticalEdge_notMem (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ {u v : V} {w : T.coreGraph.Walk u v}, w.IsPath → w.FollowsOrientation T.coreOrient →
      T.criticalEdge ∉ w.edges →
      (w.length : ℤ) ≤ potential G p q v - potential G p q u + 2 * ((T.qSpan - 1 : ℕ) : ℤ) := by
  classical
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u v w hw hfol hav
  have htele := initialCore_walk_telescoping hG hbridge hd heven hpq Q hQ hp w hfol
  have hnd : w.edges.Nodup := walk_edges_nodup_of_le_ofSimpleGraph T.coreGraph_le hw
  have hcrit_nil : w.edges.filter (fun e ↦ decide (e = T.criticalEdge)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]; rintro rfl; exact hav he
  have hlen_z : ((w.edges.filter (fun e ↦ decide (e ∈ noncritQEdges T))).length : ℤ) ≤
      ((T.qSpan - 1 : ℕ) : ℤ) := by exact_mod_cast filter_noncritQEdges_length_le T hnd
  dsimp only [T] at hcrit_nil hlen_z
  rw [hcrit_nil, List.length_nil, Nat.cast_zero, mul_zero] at htele; linarith

/-- Every simple directed path `w` in `T.coreGraph` has length at most
`potential G p q v - potential G p q u + G.diam + 2 * T.qSpan`. -/
theorem initialCore_path_length_le (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ {u v : V} {w : T.coreGraph.Walk u v}, w.IsPath → w.FollowsOrientation T.coreOrient →
      (w.length : ℤ) ≤
        potential G p q v - potential G p q u + (G.diam : ℤ) + 2 * (T.qSpan : ℤ) := by
  classical
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u v w hw hfol
  have htele := initialCore_walk_telescoping hG hbridge hd heven hpq Q hQ hp w hfol
  have hnd : w.edges.Nodup := walk_edges_nodup_of_le_ofSimpleGraph T.coreGraph_le hw
  have hsub_c : w.edges.filter (fun e ↦ decide (e = T.criticalEdge)) ⊆ [T.criticalEdge] :=
    fun _ he ↦ by
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton] at he ⊢; exact he.2
  have hc_z : ((w.edges.filter (fun e ↦ decide (e = T.criticalEdge))).length : ℤ) ≤ 1 := by
    exact_mod_cast ((hnd.filter _).subperm hsub_c).length_le
  have hlen_nc := filter_noncritQEdges_length_le T hnd; have h1le := T.one_le_qSpan
  have hnc_z : ((w.edges.filter (fun e ↦ decide (e ∈ noncritQEdges T))).length : ℤ) ≤
      (T.qSpan : ℤ) - 1 := by dsimp only [T] at h1le hlen_nc ⊢; omega
  dsimp only [T] at hc_z hnc_z
  have hprod : ((G.diam : ℤ) + 2) * ((w.edges.filter (fun e ↦
      decide (e = (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).criticalEdge))).length :
      ℤ) ≤ (G.diam : ℤ) + 2 := by nlinarith
  linarith

/-- Directed distance bound in `T.coreOrient` for all pairs `(u, v)` in `T.coreGraph`. -/
theorem initialCore_dist_le (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ u v : V(T.coreGraph), (T.coreOrient.dist u v : ℤ) ≤
      potential G p q v.1 - potential G p q u.1 + (G.diam : ℤ) + 2 * (T.qSpan : ℤ) := by
  dsimp only; intro u v; obtain ⟨w, hwP, hwF, hwL⟩ :=
    exists_shortest_directed_path (initialAlignedTrees G hG hbridge hd heven hpq Q hQ) u v
  rw [← hwL]; exact initialCore_path_length_le hG hbridge hd heven hpq Q hQ hp hwP hwF

/-- Directed distance bound in `T.coreOrient` when `u = Q_c` or `v = Q_{c+1}`. -/
theorem initialCore_dist_le_of_source_or_target_crit (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ u v : V(T.coreGraph), u.1 = Q.getVert T.c ∨ v.1 = Q.getVert (T.c + 1) →
      (T.coreOrient.dist u v : ℤ) ≤
        potential G p q v.1 - potential G p q u.1 + 2 * ((T.qSpan - 1 : ℕ) : ℤ) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u v hend
  obtain ⟨w, hwP, hwF, hwL⟩ := exists_shortest_directed_path T u v; rw [← hwL]
  exact initialCore_path_length_le_of_criticalEdge_notMem hG hbridge hd heven hpq Q hQ hp hwP hwF
    (initialCore_criticalEdge_notMem_of_source_or_target T hwP hwF hend)

/-- Bundled properties of the initial central subgraph `H = T.coreGraph` and `T.coreOrient`. -/
theorem central_core (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    T.coreGraph ≤ Graph.ofSimpleGraph G ∧ T.coreGraph.Connected ∧
    (∀ e, ¬ T.coreGraph.IsBridge e) ∧
    (∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → T.coreGraph.IsLink s(x, y) x y) ∧
    (1 ≤ T.qSpan ∧ T.qSpan ≤ radNat G ∧
      (∀ i ≤ radNat G, Q.getVert i ∈ V(T.coreGraph) ↔ T.qMinIdx ≤ i ∧ i ≤ T.qMaxIdx) ∧
      (∀ i < radNat G, s(Q.getVert i, Q.getVert (i + 1)) ∈ E(T.coreGraph) ↔
        T.qMinIdx ≤ i ∧ i < T.qMaxIdx)) ∧
    (@Quiver.IsStronglyConnected V(T.coreGraph) ⟨T.coreOrient.Hom⟩ ∧
      (∀ e : E(T.coreGraph),
        (T.coreOrient.tail e : V) ∈ partY G p q → (T.coreOrient.head e : V) ∈ partX G p q →
        (T.coreOrient.tail e : V) = Q.getVert (T.c + 1) ∧
          (T.coreOrient.head e : V) = Q.getVert T.c ∧ e.1 = T.criticalEdge) ∧
      (∀ u v : V(T.coreGraph), (T.coreOrient.dist u v : ℤ) ≤
        potential G p q v.1 - potential G p q u.1 + (G.diam : ℤ) + 2 * (T.qSpan : ℤ))) ∧
    (∀ K, K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(T.coreGraph)) →
      V(K) ∪ {s ∈ V(T.coreGraph) | ∃ u ∈ V(K), G.Adj u s} ⊆ partX G p q ∨
        V(K) ∪ {s ∈ V(T.coreGraph) | ∃ u ∈ V(K), G.Adj u s} ⊆ partY G p q) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  exact ⟨T.coreGraph_le, T.coreGraph_connected, T.coreGraph_bridgeless,
    fun _ hx _ hy hadj ↦ T.coreGraph_isLink_of_cross hx hy hadj,
    ⟨T.one_le_qSpan, T.qSpan_le_radNat, fun _ hi ↦ T.getVert_mem_coreGraph_iff hi,
      fun _ hi ↦ T.getVert_edge_mem_coreGraph_iff hi⟩,
    ⟨T.coreOrient_stronglyConnected, T.coreOrient_unique_partY_to_partX,
      initialCore_dist_le hG hbridge hd heven hpq Q hQ hp⟩,
    fun _ hK ↦ T.outsideComponent_subset_partX_or_partY hK⟩
end Telescoping

/-- Every `v ∈ partX G T.p T.q` lies within `halfDiam + diamParity - 1` of `T.coreGraph`. -/
theorem exists_mem_coreGraph_dist_le_of_mem_partX [Finite V] (T : AlignedTrees G) {v : V}
    (hv : v ∈ partX G T.p T.q) : ∃ s ∈ V(T.coreGraph),
      s ∈ partX G T.p T.q ∧ G.dist v s ≤ halfDiam G.diam + diamParity G.diam - 1 := by
  let P : G.Walk v T.q := (T.hG.exists_path_of_dist v T.q).choose
  have hP : P.length = G.dist v T.q := (T.hG.exists_path_of_dist v T.q).choose_spec.2
  obtain ⟨i, hi, hsX, ht_notX⟩ :=
    exists_cross_step_on_walk P hv (notMem_partX_iff.mpr (mem_partY_right T.hG T.hpq))
  obtain ⟨hdvs, hdqs⟩ := dist_getVert_of_geodesic T.hG hP hi.le
  rw [hP, G.dist_comm (u := v) (v := T.q)] at hdqs
  have hsV := (T.mem_coreGraph_of_cross hsX (notMem_partX_iff.mp ht_notX) (P.adj_getVert_succ hi)).1
  have := halfDiam_add_one_le_dist_of_mem_partX T.hG T.hpq hsX
  have := dist_le_diam_of_connected T.hG T.q v; have := eq_two_mul_halfDiam_add_diamParity G.diam
  exact ⟨P.getVert i, hsV, hsX, by omega⟩

/-- Every `v ∈ partY G T.p T.q` lies within `halfDiam G.diam` of `T.coreGraph`. -/
theorem exists_mem_coreGraph_dist_le_of_mem_partY [Finite V] (T : AlignedTrees G)
    (hp : T.p ∈ G.center) {v : V} (hv : v ∈ partY G T.p T.q) :
    ∃ s ∈ V(T.coreGraph), s ∈ partY G T.p T.q ∧ G.dist v s ≤ halfDiam G.diam := by
  let P : G.Walk v T.p := (T.hG.exists_path_of_dist v T.p).choose
  have hP : P.length = G.dist v T.p := (T.hG.exists_path_of_dist v T.p).choose_spec.2
  obtain ⟨i, hi, hsY, ht_notY⟩ := exists_cross_step_on_walk P hv fun hpY ↦
    (notMem_partX_iff.mpr hpY) (mem_partX_left T.hG T.heven T.hpq)
  obtain ⟨hdvs, hdps⟩ := dist_getVert_of_geodesic T.hG hP hi.le
  rw [hP, G.dist_comm (u := v) (v := T.p)] at hdps
  have htX : P.getVert (i + 1) ∈ partX G T.p T.q := by
    by_contra hnx; exact ht_notY (notMem_partX_iff.mp hnx)
  have hsV := (T.mem_coreGraph_of_cross htX hsY (P.adj_getVert_succ hi).symm).2
  have has := critIdx_add_one_le_dist_of_mem_partY T.hG T.heven T.hpq hsY
  have := dist_le_radNat_of_mem_center T.hG hp v; have := radNat_eq T.hG
  have hpar := diamParity_eq_zero_or_one G.diam
  have hte : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
    rcases hpar with h0 | h1 <;> [exact Nat.le_add_right_of_le (T.heven h0); omega]
  simp only [critIdx_def] at has; exact ⟨P.getVert i, hsV, hsY, by omega⟩

/-- Extended distance bound `G.edistToSet v V(T.coreGraph) ≤ halfDiam + diamParity - 1` on `X`. -/
theorem edistToSet_coreGraph_le_of_mem_partX [Finite V] (T : AlignedTrees G) {v : V}
    (hv : v ∈ partX G T.p T.q) :
    G.edistToSet v V(T.coreGraph) ≤ (halfDiam G.diam + diamParity G.diam - 1 : ℕ) := by
  obtain ⟨s, hs, _, hdist⟩ := exists_mem_coreGraph_dist_le_of_mem_partX T hv
  exact (SimpleGraph.edistToSet_le_of_mem hs).trans
    ((T.hG v s).coe_dist_eq_edist ▸ Nat.cast_le.mpr hdist)

/-- Extended distance bound `G.edistToSet v V(T.coreGraph) ≤ halfDiam G.diam` on `Y`. -/
theorem edistToSet_coreGraph_le_of_mem_partY [Finite V] (T : AlignedTrees G)
    (hp : T.p ∈ G.center) {v : V} (hv : v ∈ partY G T.p T.q) :
    G.edistToSet v V(T.coreGraph) ≤ (halfDiam G.diam : ℕ) := by
  obtain ⟨s, hs, _, hdist⟩ := exists_mem_coreGraph_dist_le_of_mem_partY T hp hv
  exact (SimpleGraph.edistToSet_le_of_mem hs).trans
    ((T.hG v s).coe_dist_eq_edist ▸ Nat.cast_le.mpr hdist)
end CentralCoreBounds

section ShallowAttachments
variable {V : Type*} [Finite V] {G : SimpleGraph V}
  (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (hd : 1 ≤ G.diam)
  (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
  {p q : V} (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G)

private lemma shallow_source_parentY_noncritCross {u : V} (huX : u ∈ partX G p q)
    (hub : G.dist q u = halfDiam G.diam + 1) (hne : u ≠ Q.getVert (critIdx G.diam (radNat G))) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    T.IsNoncritCross u (T.parentY u) ∧ G.dist q (T.parentY u) = halfDiam G.diam := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  have hu_ne_q : u ≠ q := fun h ↦ (notMem_partX_iff.mpr (mem_partY_right hG hpq)) (h ▸ huX)
  have hq_vert : Q.getVert (radNat G) = q := by rw [← hQ, SimpleGraph.Walk.getVert_length]
  have hspec : ∀ v w, walkTwoBranchOverride Q (radNat G) v = some w →
      G.Adj v w ∧ G.dist q w + 1 = G.dist q v := fun v w hw ↦ by
    simpa [hq_vert] using walkTwoBranchOverride_spec hG (hQ.trans hpq.symm) hQ.symm.le v w hw
  obtain ⟨hadj, hdq⟩ := geodesicParent_adj_and_dist hG hspec hu_ne_q
  change G.Adj u (T.parentY u) at hadj; change G.dist q (T.parentY u) + 1 = G.dist q u at hdq
  have hyY : T.parentY u ∈ partY G p q := by
    rw [← notMem_partX_iff]; intro hyX
    have := halfDiam_add_one_le_dist_of_mem_partX hG hpq hyX; omega
  have hncrit : s(u, T.parentY u) ≠ T.criticalEdge := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
    · rw [T.c_def] at hu_eq; exact hne hu_eq
    · rw [hu_eq] at huX
      exact (notMem_partX_iff.mpr (T.getVert_mem_partY le_rfl T.c_lt_radNat)) huX
  dsimp only [T] at hdq ⊢; exact ⟨⟨huX, hyY, hadj, hncrit⟩, by omega⟩
private lemma exists_source_shallow_seg :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ u : V(T.coreGraph), u.1 ∈ partX G p q → G.dist q u.1 = halfDiam G.diam + 1 →
      ∃ i, T.qMinIdx ≤ i ∧ i ≤ T.qMaxIdx ∧ ((u.1 = Q.getVert T.c ∧ i = T.c) ∨ T.c + 1 ≤ i) ∧
        ∃ hQi : Q.getVert i ∈ V(T.coreGraph), T.coreOrient.dist u ⟨Q.getVert i, hQi⟩ ≤ i - T.c := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u huX hub
  by_cases huc : u.1 = Q.getVert T.c
  · have hQi := T.coreGraph_isLink_criticalEdge.left_mem
    refine ⟨T.c, T.qMinIdx_le_c, T.c_add_one_le_qMaxIdx.trans' (Nat.le_succ _),
      Or.inl ⟨huc, rfl⟩, hQi, ?_⟩
    rw [(Subtype.ext huc.symm : (⟨Q.getVert T.c, hQi⟩ : V(T.coreGraph)) = u),
      T.coreOrient.dist_self]; omega
  · have huc' : u.1 ≠ Q.getVert (critIdx G.diam (radNat G)) := by rwa [← T.c_def]
    obtain ⟨hxy_raw, hdy⟩ :=
      shallow_source_parentY_noncritCross hG hbridge hd heven hpq Q hQ huX hub huc'
    let y := T.parentY u.1; have hxy : T.IsNoncritCross u.1 y := hxy_raw; let i := T.yIdx y
    have hic : T.c + 1 ≤ i := T.c_add_one_le_yIdx hxy.2.1
    have hi_max : i ≤ T.qMaxIdx := T.yIdx_le_qMaxIdx hxy
    have hi_min : T.qMinIdx ≤ i := T.qMinIdx_le_c.trans (Nat.le_of_succ_le hic)
    have hQi := (T.getVert_mem_coreGraph_iff (T.yIdx_le_radNat hxy.2.1)).mpr ⟨hi_min, hi_max⟩
    let w := (isLink_of_adj hxy.2.2.1).toWalk.append (T.yWalk hxy.2.1)
    have hwE : ∀ e, e ∈ w.edges → e ∈ E(T.coreGraph) := fun e he ↦ by
      dsimp only [w] at he
      rw [Walk.edges_append, List.mem_append, IsLink.edges_toWalk, List.mem_singleton] at he
      exact he.elim (fun h ↦ h ▸ (T.coreGraph_isLink_of_isNoncritCross hxy).edge_mem) fun heY ↦
        T.crossPath_edges_subset_coreGraph hxy e (by simp [AlignedTrees.crossPath_edges, heY])
    have hwD : DirectedSteps T.IsCoreStep w := by
      dsimp only [w]; rw [directedSteps_append, directedSteps_toWalk]
      exact ⟨⟨rfl, Or.inr (Or.inr (Or.inl hxy))⟩, T.yWalk_isCoreStep hxy.2.1⟩
    have hlen : w.length = 1 + (G.dist q y - (radNat G - i)) := (Walk.length_append _ _).trans
      (congrArg₂ (· + ·) (IsLink.length_toWalk _) (T.yWalk_length hxy.2.1))
    refine ⟨i, hi_min, hi_max, Or.inr hic, hQi,
      ((T.coreOrient_dist_le_length u.2 hQi w hwE hwD).trans_eq hlen).trans ?_⟩
    dsimp only [y] at hdy ⊢; rw [hdy]; have := radNat_eq hG
    have hpar := diamParity_eq_zero_or_one G.diam
    have hte : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
      rcases hpar with h0 | h1 <;> [exact Nat.le_add_right_of_le (heven h0); omega]
    dsimp only [i, T] at hic ⊢; rw [AlignedTrees.c_def, critIdx_def] at hic ⊢; omega
private lemma exists_target_shallow_seg :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ v : V(T.coreGraph), v.1 ∈ partY G p q → G.dist p v.1 = critIdx G.diam (radNat G) + 1 →
      ∃ j, T.qMinIdx ≤ j ∧ j ≤ T.qMaxIdx ∧ ((v.1 = Q.getVert (T.c + 1) ∧ j = T.c + 1) ∨ j ≤ T.c) ∧
        ∃ hQj : Q.getVert j ∈ V(T.coreGraph),
          T.coreOrient.dist ⟨Q.getVert j, hQj⟩ v ≤ T.c + 1 - j := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro v hvY hva
  by_cases hvc : v.1 = Q.getVert (T.c + 1)
  · have hQj := T.coreGraph_isLink_criticalEdge.right_mem
    refine ⟨T.c + 1, T.qMinIdx_le_c.trans (Nat.le_succ _), T.c_add_one_le_qMaxIdx,
      Or.inl ⟨hvc, rfl⟩, hQj, ?_⟩
    rw [(Subtype.ext hvc.symm : (⟨Q.getVert (T.c + 1), hQj⟩ : V(T.coreGraph)) = v),
      T.coreOrient.dist_self]; omega
  · have hv_ne_p : v.1 ≠ p := fun h ↦ by
      rw [h] at hvY; exact (notMem_partX_iff.mpr hvY) (mem_partX_left hG heven hpq)
    obtain ⟨hadj, hdp⟩ :=
      geodesicParent_adj_and_dist hG (walkPredecessorOverride_spec hG (hQ.trans hpq.symm)) hv_ne_p
    let x := T.parentX v.1; change G.Adj v.1 x at hadj; change G.dist p x + 1 = G.dist p v.1 at hdp
    have hxX : x ∈ partX G T.p T.q := by
      change x ∈ partX G p q; by_contra hnx
      have := critIdx_add_one_le_dist_of_mem_partY hG heven hpq (notMem_partX_iff.mp hnx); omega
    have hncrit : s(x, v.1) ≠ T.criticalEdge := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, hv_eq⟩ | ⟨hx_eq, _⟩
      · exact hvc hv_eq
      · rw [hx_eq] at hxX
        exact (notMem_partX_iff.mpr (T.getVert_mem_partY le_rfl T.c_lt_radNat)) hxX
    have hxy : T.IsNoncritCross x v.1 := ⟨hxX, hvY, hadj.symm, hncrit⟩
    let j := T.xIdx x; have hj_min : T.qMinIdx ≤ j := T.qMinIdx_le_xIdx hxy
    have hj_c : j ≤ T.c := T.xIdx_le_c hxX
    have hj_max : j ≤ T.qMaxIdx := hj_c.trans (T.c_add_one_le_qMaxIdx.trans' (Nat.le_succ _))
    have hQj : Q.getVert j ∈ V(T.coreGraph) :=
      (T.getVert_mem_coreGraph_iff (hj_max.trans T.qMaxIdx_le_radNat)).mpr ⟨hj_min, hj_max⟩
    let w := (T.xWalk hxX).append (isLink_of_adj hadj.symm).toWalk
    have hwE : ∀ e, e ∈ w.edges → e ∈ E(T.coreGraph) := fun e he ↦ by
      dsimp only [w] at he
      rw [Walk.edges_append, List.mem_append, IsLink.edges_toWalk, List.mem_singleton] at he
      exact he.elim (fun heX ↦
        T.crossPath_edges_subset_coreGraph hxy e (by simp [AlignedTrees.crossPath_edges, heX]))
        fun h ↦ h ▸ (T.coreGraph_isLink_of_isNoncritCross hxy).edge_mem
    have hwD : DirectedSteps T.IsCoreStep w := by
      dsimp only [w]; rw [directedSteps_append, directedSteps_toWalk]
      exact ⟨T.xWalk_isCoreStep hxX, rfl, Or.inr (Or.inr (Or.inl hxy))⟩
    have hlen : w.length = (G.dist p x - j) + 1 := (Walk.length_append _ _).trans
      (congrArg₂ (· + ·) (T.xWalk_length hxX) (IsLink.length_toWalk _))
    refine ⟨j, hj_min, hj_max, Or.inr hj_c, hQj,
      ((T.coreOrient_dist_le_length hQj v.2 w hwE hwD).trans_eq hlen).trans ?_⟩
    dsimp only [j, T] at hj_c ⊢; rw [AlignedTrees.c_def] at hj_c ⊢; omega

/-- Shallow `X`-source bound replacing `G.diam + 2 * T.qSpan` by `2 * T.qSpan + diamParity`. -/
theorem initialCore_dist_of_source_shallow (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ {u : V(T.coreGraph)}, u.1 ∈ partX G p q → G.dist q u.1 = halfDiam G.diam + 1 →
      ∀ v : V(T.coreGraph), (T.coreOrient.dist u v : ℤ) ≤
        potential G p q v.1 - potential G p q u.1 +
          2 * (T.qSpan : ℤ) + (diamParity G.diam : ℤ) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u huX hub v
  by_cases huc : u.1 = Q.getVert T.c
  · have h := initialCore_dist_le_of_source_or_target_crit hG hbridge hd heven hpq Q hQ hp
      u v (Or.inl huc)
    have h1 := T.one_le_qSpan; dsimp only [T] at *; omega
  · obtain ⟨i, _, hi_max, hcase, hQi, hd1⟩ :=
      exists_source_shallow_seg hG hbridge hd heven hpq Q hQ u huX hub
    have hic : T.c + 1 ≤ i := hcase.resolve_left (fun h ↦ huc h.1)
    have hic' : critIdx G.diam (radNat G) + 1 ≤ i := by rwa [← T.c_def]
    have hd2 := initialCore_dist_le hG hbridge hd heven hpq Q hQ hp ⟨Q.getVert i, hQi⟩ v
    have htri := T.coreOrient.dist_triangle_of_isStronglyConnected T.coreOrient_stronglyConnected
      u ⟨Q.getVert i, hQi⟩ v
    have hphi_Qi : potential G p q (⟨Q.getVert i, hQi⟩ : V(T.coreGraph)).1 =
        (G.diam : ℤ) + (i : ℤ) :=
      potential_getVert_of_critIdx_lt hG heven hpq hQ hic' (hi_max.trans T.qMaxIdx_le_radNat)
    have hphi_u := potential_of_mem_partX huX; have hx := mem_partX_iff.mp huX
    rw [hub, partThreshold_def] at hx; have := coe_critIdx G.diam (radNat G) heven
    have hc_eq := T.c_def; dsimp only [T] at *; omega

/-- Shallow `Y`-target bound replacing `G.diam + 2 * T.qSpan` by `2 * T.qSpan + 1 - diamParity`. -/
theorem initialCore_dist_of_target_shallow (hp : p ∈ G.center) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ (u : V(T.coreGraph)) {v : V(T.coreGraph)}, v.1 ∈ partY G p q →
      G.dist p v.1 = critIdx G.diam (radNat G) + 1 → (T.coreOrient.dist u v : ℤ) ≤
        potential G p q v.1 - potential G p q u.1 + 2 * (T.qSpan : ℤ) + 1 -
          (diamParity G.diam : ℤ) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ; intro u v hvY hva
  by_cases hvc : v.1 = Q.getVert (T.c + 1)
  · have h := initialCore_dist_le_of_source_or_target_crit hG hbridge hd heven hpq Q hQ hp
      u v (Or.inr hvc)
    have h1 := T.one_le_qSpan; have := diamParity_eq_zero_or_one G.diam; dsimp only [T] at *; omega
  · obtain ⟨j, _, _, hcase, hQj, hd2⟩ :=
      exists_target_shallow_seg hG hbridge hd heven hpq Q hQ v hvY hva
    have hjc : j ≤ T.c := hcase.resolve_left (fun h ↦ hvc h.1)
    have hjc' : j ≤ critIdx G.diam (radNat G) := by rwa [← T.c_def]
    have hd1 := initialCore_dist_le hG hbridge hd heven hpq Q hQ hp u ⟨Q.getVert j, hQj⟩
    have htri := T.coreOrient.dist_triangle_of_isStronglyConnected T.coreOrient_stronglyConnected
      u ⟨Q.getVert j, hQj⟩ v
    have hphi_Qj : potential G p q (⟨Q.getVert j, hQj⟩ : V(T.coreGraph)).1 = (j : ℤ) :=
      potential_getVert_of_le_critIdx hG heven hpq hQ hjc'
    have hphi_v := potential_of_mem_partY hvY; have hy := mem_partY_iff.mp hvY
    rw [hva, partThreshold_def] at hy; have := radNat_eq hG
    have := coe_critIdx G.diam (radNat G) heven; have hc_eq := T.c_def; dsimp only [T] at *; omega

/-- Double-shallow bound: `dist(u, v) ≤ 2 * T.qSpan + 1` whenever `(u, v) ≠ (Q_c, Q_{c+1})`. -/
theorem initialCore_dist_of_both_shallow :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    ∀ {u v : V(T.coreGraph)}, u.1 ∈ partX G p q → G.dist q u.1 = halfDiam G.diam + 1 →
      v.1 ∈ partY G p q → G.dist p v.1 = critIdx G.diam (radNat G) + 1 →
      (u.1, v.1) ≠ (Q.getVert T.c, Q.getVert (T.c + 1)) →
      T.coreOrient.dist u v ≤ 2 * T.qSpan + 1 := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  intro u v huX hub hvY hva hne
  obtain ⟨i, _, hi_max, hic_case, hQi, hd1⟩ :=
    exists_source_shallow_seg hG hbridge hd heven hpq Q hQ u huX hub
  obtain ⟨j, hj_min, _, hjc_case, hQj, hd3⟩ :=
    exists_target_shallow_seg hG hbridge hd heven hpq Q hQ v hvY hva
  have hji : j ≤ i ∧ T.c ≤ i ∧ j ≤ T.c + 1 := by
    rcases hic_case with ⟨huc, rfl⟩ | hic <;> rcases hjc_case with ⟨hvc, rfl⟩ | hjc
    · exact (hne (Prod.ext huc hvc)).elim
    · exact ⟨hjc, le_rfl, hjc.trans (Nat.le_succ _)⟩
    · exact ⟨hic, (Nat.le_succ _).trans hic, le_rfl⟩
    · exact ⟨hjc.trans ((Nat.le_succ _).trans hic), (Nat.le_succ _).trans hic,
        hjc.trans (Nat.le_succ _)⟩
  have hi_rad : i ≤ radNat G := hi_max.trans T.qMaxIdx_le_radNat
  have hd2 : T.coreOrient.dist ⟨Q.getVert i, hQi⟩ ⟨Q.getVert j, hQj⟩ ≤ i - j :=
    (T.coreOrient_dist_le_length hQi hQj (T.qSeg j i hji.1 hi_rad).reverse
      (T.qSeg_reverse_edges_subset_coreGraph j i hji.1 hi_rad hj_min hi_max)
      (T.qSeg_reverse_isCoreStep j i hji.1 hi_rad)).trans_eq
      ((Walk.length_reverse _).trans (T.qSeg_length j i hji.1 hi_rad))
  have htri1 := T.coreOrient.dist_triangle_of_isStronglyConnected T.coreOrient_stronglyConnected
    u ⟨Q.getVert i, hQi⟩ v
  have htri2 := T.coreOrient.dist_triangle_of_isStronglyConnected T.coreOrient_stronglyConnected
    ⟨Q.getVert i, hQi⟩ ⟨Q.getVert j, hQj⟩ v
  have hspan := T.qSpan_def; dsimp only [T] at *; omega

/-- Critical-pair bound: `dist(Q_c, Q_{c+1}) ≤ 2 * T.qSpan - 1 + m` for noncritical `(x, y)`. -/
theorem initialCore_dist_critPair {x y : V}
    (hxy : (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).IsNoncritCross x y) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    T.coreOrient.dist ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
      ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
      2 * T.qSpan - 1 + (G.dist p x + 1 + G.dist q y - radNat G) := by
  dsimp only; let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  let lam := T.xIdx x; let nu := T.yIdx y
  have hlam_min := T.qMinIdx_le_xIdx hxy; have hlam_c := T.xIdx_le_c hxy.1
  have hlam_a := T.xIdx_le_dist hxy.1; have hnu_c := T.c_add_one_le_yIdx hxy.2.1
  have hnu_max := T.yIdx_le_qMaxIdx hxy; have hnu_rad := T.yIdx_le_radNat hxy.2.1
  have hrank_rev :
      DirectedSteps (fun _ a b ↦ T.rankY a + 1 = T.rankY b) (T.yWalk hxy.2.1).reverse :=
    (directedSteps_reverse _ _).mpr
      (directedSteps_mono (fun _ _ _ h ↦ h.2.2.1) (T.yWalk_directedSteps hxy.2.1))
  have hnu_b : radNat G - nu ≤ G.dist q y := by
    have hadd := length_of_directedSteps_add_one hrank_rev
    rw [T.rankY_getVert nu hnu_c hnu_rad] at hadd
    change (radNat G - nu) + _ = G.dist q y at hadd; omega
  let w := ((T.qSeg lam T.c hlam_c T.c_lt_radNat.le).reverse).append
    ((T.crossPath hxy).append (T.qSeg (T.c + 1) nu hnu_c hnu_rad).reverse)
  have hwE : ∀ e, e ∈ w.edges → e ∈ E(T.coreGraph) := fun e he ↦ by
    dsimp only [w] at he
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
    exact he.elim (T.qSeg_reverse_edges_subset_coreGraph _ _ _ _ hlam_min
      (T.c_add_one_le_qMaxIdx.trans' (Nat.le_succ _)) e) fun h23 ↦
      h23.elim (T.crossPath_edges_subset_coreGraph hxy e)
        (T.qSeg_reverse_edges_subset_coreGraph _ _ _ _
          (T.qMinIdx_le_c.trans (Nat.le_succ _)) hnu_max e)
  have hwD : DirectedSteps T.IsCoreStep w := by
    dsimp only [w]; rw [directedSteps_append, directedSteps_append]
    exact ⟨T.qSeg_reverse_isCoreStep _ _ _ _, T.crossPath_isCoreStep hxy,
      T.qSeg_reverse_isCoreStep _ _ _ _⟩
  refine (T.coreOrient_dist_le_length T.coreGraph_isLink_criticalEdge.left_mem
    T.coreGraph_isLink_criticalEdge.right_mem w hwE hwD).trans ?_
  dsimp only [w]; rw [Walk.length_append, Walk.length_append, Walk.length_reverse, T.qSeg_length,
    T.crossPath_length hxy, Walk.length_reverse, T.qSeg_length]
  have hm_lo := radNat_le_cross_sum hG hpq hxy.2.2.1; have hspan := T.qSpan_def
  dsimp only [lam, nu] at hlam_min hlam_c hlam_a hnu_c hnu_max hnu_b ⊢
  dsimp only [T] at hlam_min hlam_c hlam_a hnu_c hnu_max hnu_b hspan ⊢
  simp only [initialAlignedTrees_p, initialAlignedTrees_rankY_apply] at hlam_a hnu_b ⊢; omega
end ShallowAttachments

section AxisChoice
/-- Covering radius `max_x min(dist(u, x), dist(v, x))` of an unordered vertex pair `(u, v)`. -/
@[expose] noncomputable def edgeCoverRadius {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup (Set.range fun x : V ↦ min (G.dist u x) (G.dist v x))
lemma edgeCoverRadius_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    edgeCoverRadius G u v = sSup (Set.range fun x : V ↦ min (G.dist u x) (G.dist v x)) := rfl
lemma edgeCoverRadius_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    edgeCoverRadius G u v = edgeCoverRadius G v u := by simp only [edgeCoverRadius_def, min_comm]
lemma min_dist_le_edgeCoverRadius {V : Type*} [Finite V] (G : SimpleGraph V) (u v x : V) :
    min (G.dist u x) (G.dist v x) ≤ edgeCoverRadius G u v :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self x)
@[simp] theorem edgeCoverRadius_le_iff {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    {u v : V} {R : ℕ} : edgeCoverRadius G u v ≤ R ↔ ∀ x : V, min (G.dist u x) (G.dist v x) ≤ R :=
  ⟨fun h x ↦ (min_dist_le_edgeCoverRadius G u v x).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (fun _ ⟨x, hx⟩ ↦ hx ▸ h x)⟩
private lemma mem_geodesic_getVert_and_dist_sum {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {a b x : V} {W : G.Walk a b} (hW : W.length = G.dist a b) (hx : x ∈ W.support) :
    G.dist a x ≤ W.length ∧ W.getVert (G.dist a x) = x ∧
      G.dist a x + G.dist x b = G.dist a b := by
  classical
  set k := W.support.idxOf x
  have hk : k ≤ W.length := by
    have := List.idxOf_lt_length_of_mem hx; have := W.length_support; omega
  obtain ⟨h1, h2⟩ := dist_getVert_of_geodesic hG hW hk
  rw [W.getVert_support_idxOf hx] at h1 h2; rw [G.dist_comm (u := b) (v := x)] at h2
  refine ⟨h1 ▸ hk, ?_, by omega⟩; rw [h1, W.getVert_support_idxOf hx]
private lemma getVert_edge_mem_walk_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) {i : ℕ} (hi : i < W.length) :
    s(W.getVert i, W.getVert (i + 1)) ∈ W.edges := by
  induction W generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => simp
    | succ k => simp [SimpleGraph.Walk.getVert_cons_succ, ih (Nat.succ_lt_succ_iff.mp hi)]
section AxisProof
variable {V : Type*} [Finite V] {G : SimpleGraph V}
private lemma mem_center_of_forall_dist_le_radNat (hG : G.Connected) {u : V}
    (hu : ∀ x : V, G.dist u x ≤ radNat G) : u ∈ G.center := by
  rw [SimpleGraph.mem_center_iff]; refine le_antisymm ?_ SimpleGraph.radius_le_eccent
  rw [← natCast_radNat_eq_radius hG, SimpleGraph.eccent_le_iff]
  intro x; rw [← (hG u x).coe_dist_eq_edist]; exact Nat.cast_le.mpr (hu x)
private lemma exists_midpoint_avoiding_two (hG : G.Connected) {a b u₁ u₂ : V}
    (hu₁ : G.diam < G.dist a u₁ + G.dist u₁ b) (hu₂ : G.diam < G.dist a u₂ + G.dist u₂ b) :
    ∃ w : V, w ≠ u₁ ∧ w ≠ u₂ ∧ G.dist a w ≤ halfDiam G.diam + diamParity G.diam ∧
      G.dist b w ≤ halfDiam G.diam + diamParity G.diam := by
  let M : G.Walk a b := (hG.exists_path_of_dist a b).choose
  have hM : M.length = G.dist a b := (hG.exists_path_of_dist a b).choose_spec.2
  have hM_le : M.length ≤ G.diam := hM ▸ dist_le_diam_of_connected hG a b
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  obtain ⟨hdaw, hdbw⟩ := dist_getVert_of_geodesic hG hM (Nat.div_le_self M.length 2)
  have hw_mem : M.getVert (M.length / 2) ∈ M.support := M.getVert_mem_support _
  refine ⟨M.getVert (M.length / 2), ?_, ?_, by omega, by omega⟩ <;>
    (rintro heq; rw [heq] at hw_mem;
     have := (mem_geodesic_getVert_and_dist_sum hG hM hw_mem).2.2; omega)
private lemma critPair_dist_of_excess (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G)
    (hex : ∃ x y : V, (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).IsNoncritCross x y ∧
      G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam) :
    let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
    T.coreOrient.dist ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
      ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
      2 * T.qSpan + halfDiam G.diam + diamParity G.diam - 1 := by
  dsimp only; obtain ⟨x, y, hxy, hm⟩ := hex
  have hcrit := initialCore_dist_critPair hG hbridge hd heven hpq Q hQ hxy
  have h1 := (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).one_le_qSpan; omega
private lemma noncritCross_of_avoiding_geodesic (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hd : 1 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p q w : V}
    (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q) (hQ : Q.length = radNat G)
    (hw_ne : w ≠ Q.getVert (critIdx G.diam (radNat G)))
    (hbw : G.dist q w ≤ halfDiam G.diam + diamParity G.diam) {W : G.Walk p w}
    (hW : W.length = G.dist p w) (havoid : s(Q.getVert (critIdx G.diam (radNat G)),
      Q.getVert (critIdx G.diam (radNat G) + 1)) ∉ W.edges) :
    ∃ x y : V, (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).IsNoncritCross x y ∧
      G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam := by
  by_cases hwX : w ∈ partX G p q
  · have hbw_lo := halfDiam_add_one_le_dist_of_mem_partX hG hpq hwX
    have hpar := diamParity_eq_zero_or_one G.diam
    have hbw_eq : G.dist q w = halfDiam G.diam + 1 := by omega
    obtain ⟨hxy, hdy⟩ :=
      shallow_source_parentY_noncritCross hG hbridge hd heven hpq Q hQ hwX hbw_eq hw_ne
    have hx_ineq := mem_partX_iff.mp hwX; rw [hbw_eq, partThreshold_def] at hx_ineq
    have := radNat_eq hG; exact ⟨w, _, hxy, by omega⟩
  · obtain ⟨i, hi, hxX, hy_notX⟩ := exists_cross_step_on_walk W (mem_partX_left hG heven hpq) hwX
    set x := W.getVert i; set y := W.getVert (i + 1); have hadj : G.Adj x y := W.adj_getVert_succ hi
    have hmem_e : s(x, y) ∈ W.edges := getVert_edge_mem_walk_edges W hi
    have hncrit : s(x, y) ≠ (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).criticalEdge := by
      intro heq; rw [heq, AlignedTrees.criticalEdge_def, AlignedTrees.c_def] at hmem_e
      exact havoid hmem_e
    have hdpx : G.dist p x = i := (dist_getVert_of_geodesic hG hW hi.le).1
    obtain ⟨hdpy, hdwy⟩ := dist_getVert_of_geodesic hG hW (Nat.succ_le_of_lt hi)
    change G.dist p y = i + 1 at hdpy; change G.dist w y = W.length - (i + 1) at hdwy
    rw [hW] at hdwy hi; have htri : G.dist q y ≤ G.dist q w + G.dist w y := hG.dist_triangle
    have hpw : G.dist p w ≤ radNat G := dist_le_radNat_of_mem_center hG hp w
    exact ⟨x, y, ⟨hxX, notMem_partX_iff.mp hy_notX, hadj, hncrit⟩, by omega⟩
private lemma diam_lt_dist_sum_of_step1 (hG : G.Connected) (ht : 1 ≤ excessRad G.diam (radNat G))
    {p₁ q₁ q₂ : V} (hpq₁ : G.dist p₁ q₁ = radNat G) (Q₁ : G.Walk p₁ q₁) (hQ₁ : Q₁.length = radNat G)
    (huq₂ : G.dist (Q₁.getVert 1) q₂ = radNat G) :
    G.diam < G.dist q₁ (Q₁.getVert (critIdx G.diam (radNat G))) +
      G.dist (Q₁.getVert (critIdx G.diam (radNat G))) q₂ := by
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam; have hrad_eq := radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  have hc_lt := critIdx_lt_radNat hG (fun _ ↦ ht); have hc_eq := critIdx_def G.diam (radNat G)
  have hgeod : Q₁.length = G.dist p₁ q₁ := hQ₁.trans hpq₁.symm
  let c := critIdx G.diam (radNat G)
  have hdq := (dist_getVert_of_geodesic hG hgeod (by omega : c ≤ Q₁.length)).2; rw [hQ₁] at hdq
  rcases Nat.eq_zero_or_pos c with hcz | hc_pos
  · have hc0 : critIdx G.diam (radNat G) = 0 := hcz
    dsimp only [c] at hdq; rw [hc0, SimpleGraph.Walk.getVert_zero] at hdq ⊢
    have htri : G.dist (Q₁.getVert 1) q₂ ≤ G.dist (Q₁.getVert 1) p₁ + G.dist p₁ q₂ :=
      hG.dist_triangle
    have hadj : G.Adj p₁ (Q₁.getVert 1) := by
      simpa using Q₁.adj_getVert_succ (by omega : 0 < Q₁.length)
    rw [G.dist_comm (u := Q₁.getVert 1) (v := p₁), SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    omega
  · have hdu : G.dist (Q₁.getVert 1) (Q₁.getVert c) = c - 1 :=
      dist_getVert_getVert_of_geodesic hG hgeod hc_pos (by omega)
    have htri : G.dist (Q₁.getVert 1) q₂ ≤
        G.dist (Q₁.getVert 1) (Q₁.getVert c) + G.dist (Q₁.getVert c) q₂ := hG.dist_triangle
    dsimp only [c] at *; omega
private lemma dist_step1_add_one_le_of_critEdge_mem (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p₁ q₁ w : V}
    (hpq₁ : G.dist p₁ q₁ = radNat G) (Q₁ : G.Walk p₁ q₁) (hQ₁ : Q₁.length = radNat G)
    {W : G.Walk p₁ w} (hW : W.length = G.dist p₁ w)
    (he : s(Q₁.getVert (critIdx G.diam (radNat G)),
      Q₁.getVert (critIdx G.diam (radNat G) + 1)) ∈ W.edges) :
    G.dist (Q₁.getVert 1) w + 1 ≤ G.dist p₁ w := by
  have hc_lt := critIdx_lt_radNat hG heven; have hgeod := hQ₁.trans hpq₁.symm
  let c := critIdx G.diam (radNat G)
  have hsum := (mem_geodesic_getVert_and_dist_sum hG hW (W.snd_mem_support_of_mem_edges he)).2.2
  have hd1 : G.dist p₁ (Q₁.getVert (c + 1)) = c + 1 :=
    (dist_getVert_of_geodesic hG hgeod (by omega)).1
  have hdu : G.dist (Q₁.getVert 1) (Q₁.getVert (c + 1)) = (c + 1) - 1 :=
    dist_getVert_getVert_of_geodesic hG hgeod (Nat.succ_pos c) (by omega)
  have htri : G.dist (Q₁.getVert 1) w ≤
      G.dist (Q₁.getVert 1) (Q₁.getVert (c + 1)) + G.dist (Q₁.getVert (c + 1)) w := hG.dist_triangle
  dsimp only [c] at *; omega
private lemma axis_choice_of_far_branch (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p₀ q₀ z : V} (hp₀ : p₀ ∈ G.center) (hpq₀ : G.dist p₀ q₀ = radNat G) (Q₀ : G.Walk p₀ q₀)
    (hQ₀ : Q₀.length = radNat G) (hpz : G.dist p₀ z = radNat G)
    (huz : radNat G ≤ G.dist (Q₀.getVert 1) z) :
    ∃ (q : V) (hpq : G.dist p₀ q = radNat G) (Q : G.Walk p₀ q) (hQ : Q.length = radNat G),
      ∃ x y : V, (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).IsNoncritCross x y ∧
        G.dist p₀ x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam := by
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam; have hrad_eq := radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  have hc_lt := critIdx_lt_radNat hG heven; have hc_eq := critIdx_def G.diam (radNat G)
  have hQ₀_geod := hQ₀.trans hpq₀.symm; let Z : G.Walk p₀ z := (hG.exists_path_of_dist p₀ z).choose
  have hZ : Z.length = radNat G := (hG.exists_path_of_dist p₀ z).choose_spec.2.trans hpz
  have hZ_geod := hZ.trans hpz.symm
  have hdisj_QZ : ∀ i, 1 ≤ i → i ≤ radNat G → Z.getVert i ≠ Q₀.getVert i := fun i hi1 hir heq ↦ by
    have hdu := dist_getVert_getVert_of_geodesic hG hQ₀_geod hi1 (by omega)
    have hdz := (dist_getVert_of_geodesic hG hZ_geod (by omega : i ≤ Z.length)).2
    rw [hZ, G.dist_comm (u := z)] at hdz
    have htri : G.dist (Q₀.getVert 1) z ≤
        G.dist (Q₀.getVert 1) (Q₀.getVert i) + G.dist (Q₀.getVert i) z := hG.dist_triangle
    rw [hdu, ← heq, hdz] at htri; omega
  let c := critIdx G.diam (radNat G)
  have hsum_Qc : G.diam < G.dist q₀ (Q₀.getVert c) + G.dist (Q₀.getVert c) z := by
    obtain ⟨_, hdq⟩ := dist_getVert_of_geodesic hG hQ₀_geod (i := c) (by omega); rw [hQ₀] at hdq
    have htri : G.dist p₀ z ≤ G.dist p₀ (Q₀.getVert c) + G.dist (Q₀.getVert c) z := hG.dist_triangle
    dsimp only [c] at *; omega
  have hsum_Zc : G.diam < G.dist q₀ (Z.getVert c) + G.dist (Z.getVert c) z := by
    obtain ⟨_, hdz⟩ := dist_getVert_of_geodesic hG hZ_geod (i := c) (by omega)
    rw [hZ, G.dist_comm (u := z)] at hdz
    have htri : G.dist p₀ q₀ ≤ G.dist p₀ (Z.getVert c) + G.dist (Z.getVert c) q₀ :=
      hG.dist_triangle
    rw [G.dist_comm (u := Z.getVert c) (v := q₀)] at htri; dsimp only [c] at *; omega
  obtain ⟨w, hwQ, hwZ, hbw_q₀, hbw_z⟩ := exists_midpoint_avoiding_two hG hsum_Qc hsum_Zc
  let W : G.Walk p₀ w := (hG.exists_path_of_dist p₀ w).choose
  have hW : W.length = G.dist p₀ w := (hG.exists_path_of_dist p₀ w).choose_spec.2
  by_cases heQ : s(Q₀.getVert c, Q₀.getVert (c + 1)) ∈ W.edges
  · have heZ : s(Z.getVert c, Z.getVert (c + 1)) ∉ W.edges := fun heZ_in ↦ by
      have hdQ1 : G.dist p₀ (Q₀.getVert (c + 1)) = c + 1 :=
        (dist_getVert_of_geodesic hG hQ₀_geod (by omega)).1
      have hdZ1 : G.dist p₀ (Z.getVert (c + 1)) = c + 1 :=
        (dist_getVert_of_geodesic hG hZ_geod (by omega)).1
      have hWQ := (mem_geodesic_getVert_and_dist_sum hG hW
        (W.snd_mem_support_of_mem_edges heQ)).2.1
      have hWZ := (mem_geodesic_getVert_and_dist_sum hG hW
        (W.snd_mem_support_of_mem_edges heZ_in)).2.1
      rw [hdQ1] at hWQ; rw [hdZ1] at hWZ
      exact hdisj_QZ (c + 1) (Nat.succ_pos c) hc_lt (hWZ.symm.trans hWQ)
    exact ⟨z, hpz, Z, hZ,
      noncritCross_of_avoiding_geodesic hG hbridge hd heven hp₀ hpz Z hZ hwZ hbw_z hW heZ⟩
  · exact ⟨q₀, hpq₀, Q₀, hQ₀,
      noncritCross_of_avoiding_geodesic hG hbridge hd heven hp₀ hpq₀ Q₀ hQ₀ hwQ hbw_q₀ hW heQ⟩

/-- Axis choice when `1 ≤ excessRad G.diam (radNat G)` bounding `dist(Q_c, Q_{c+1})`. -/
theorem axis_choice_of_one_le_excessRad (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (ht : 1 ≤ excessRad G.diam (radNat G)) :
    ∃ (p q : V), p ∈ G.center ∧ ∃ (hpq : G.dist p q = radNat G)
      (Q : G.Walk p q) (hQ : Q.length = radNat G),
      let T := initialAlignedTrees G hG hbridge hd (fun _ ↦ ht) hpq Q hQ
      (∃ x y, T.IsNoncritCross x y ∧
        G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam) ∧
      T.coreOrient.dist ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
        ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
        2 * T.qSpan + halfDiam G.diam + diamParity G.diam - 1 := by
  have hneV : Nonempty V := hG.nonempty; obtain ⟨p₀, hp₀⟩ := SimpleGraph.center_nonempty (G := G)
  have heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G) := fun _ ↦ ht
  have hrad_eq := radNat_eq hG; have hpar := diamParity_eq_zero_or_one G.diam
  obtain ⟨q₀, hpq₀⟩ := exists_dist_eq_radNat_of_mem_center hG hp₀
  let Q₀ := (hG.exists_path_of_dist p₀ q₀).choose; let u₀ := Q₀.getVert 1
  have hQ₀ : Q₀.length = radNat G := (hG.exists_path_of_dist p₀ q₀).choose_spec.2.trans hpq₀
  have hadj_p₀_u₀ : G.Adj p₀ u₀ := by
    simpa [u₀] using Q₀.adj_getVert_succ (by omega : 0 < Q₀.length)
  have hdist_p₀_u₀ := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_p₀_u₀
  by_cases hfar : ∃ z : V, G.dist p₀ z = radNat G ∧ radNat G ≤ G.dist u₀ z
  · obtain ⟨z, hpz, huz⟩ := hfar; obtain ⟨q, hpq, Q, hQ, hex⟩ :=
      axis_choice_of_far_branch hG hbridge hd heven hp₀ hpq₀ Q₀ hQ₀ hpz huz
    exact ⟨p₀, q, hp₀, hpq, Q, hQ, hex, critPair_dist_of_excess hG hbridge hd heven hpq Q hQ hex⟩
  · push Not at hfar
    have hu₀_center : u₀ ∈ G.center := mem_center_of_forall_dist_le_radNat hG fun x ↦ by
      have hpx := dist_le_radNat_of_mem_center hG hp₀ x
      by_cases heq : G.dist p₀ x = radNat G
      · exact (hfar x heq).le
      · have htri : G.dist u₀ x ≤ G.dist u₀ p₀ + G.dist p₀ x := hG.dist_triangle
        rw [G.dist_comm (u := u₀) (v := p₀), hdist_p₀_u₀] at htri; omega
    obtain ⟨z, huz⟩ := exists_dist_eq_radNat_of_mem_center hG hu₀_center
    have hpz : G.dist p₀ z = radNat G - 1 := by
      have := dist_le_radNat_of_mem_center hG hp₀ z
      have hne_rho : G.dist p₀ z ≠ radNat G := fun heq ↦ (hfar z heq).ne' huz.symm
      have htri : G.dist u₀ z ≤ G.dist u₀ p₀ + G.dist p₀ z := hG.dist_triangle
      rw [G.dist_comm (u := u₀) (v := p₀), hdist_p₀_u₀] at htri; omega
    let Z' := (hG.exists_path_of_dist p₀ z).choose
    have hZ' : Z'.length = radNat G - 1 := (hG.exists_path_of_dist p₀ z).choose_spec.2.trans hpz
    let Z : G.Walk u₀ z := SimpleGraph.Walk.cons hadj_p₀_u₀.symm Z'
    have hZ1 : Z.getVert 1 = p₀ := by simp [Z]
    have hZ : Z.length = radNat G := by rw [SimpleGraph.Walk.length_cons, hZ']; omega
    have hsum_Qc := diam_lt_dist_sum_of_step1 hG ht hpq₀ Q₀ hQ₀ huz
    have hsum_Zc : G.diam < G.dist q₀ (Z.getVert (critIdx G.diam (radNat G))) +
        G.dist (Z.getVert (critIdx G.diam (radNat G))) z := by
      have h := diam_lt_dist_sum_of_step1 hG ht huz Z hZ (hZ1.symm ▸ hpq₀)
      rwa [add_comm, G.dist_comm (u := Z.getVert _) (v := q₀),
        G.dist_comm (u := z) (v := Z.getVert _)] at h
    obtain ⟨w, hwQ, hwZ, hbw_q₀, hbw_z⟩ := exists_midpoint_avoiding_two hG hsum_Qc hsum_Zc
    let W_p := (hG.exists_path_of_dist p₀ w).choose; let W_u := (hG.exists_path_of_dist u₀ w).choose
    have hW_p : W_p.length = G.dist p₀ w := (hG.exists_path_of_dist p₀ w).choose_spec.2
    have hW_u : W_u.length = G.dist u₀ w := (hG.exists_path_of_dist u₀ w).choose_spec.2
    let c := critIdx G.diam (radNat G)
    by_cases heQ : s(Q₀.getVert c, Q₀.getVert (c + 1)) ∈ W_p.edges
    · have heZ : s(Z.getVert c, Z.getVert (c + 1)) ∉ W_u.edges := fun heZ_in ↦ by
        have h1 := dist_step1_add_one_le_of_critEdge_mem hG heven hpq₀ Q₀ hQ₀ hW_p heQ
        have h2 := dist_step1_add_one_le_of_critEdge_mem hG heven huz Z hZ hW_u heZ_in
        rw [hZ1] at h2; dsimp only [u₀] at *; omega
      have hex := noncritCross_of_avoiding_geodesic hG hbridge hd heven hu₀_center huz Z hZ
        hwZ hbw_z hW_u heZ
      exact ⟨u₀, z, hu₀_center, huz, Z, hZ, hex,
        critPair_dist_of_excess hG hbridge hd heven huz Z hZ hex⟩
    · have hex := noncritCross_of_avoiding_geodesic hG hbridge hd heven hp₀ hpq₀ Q₀ hQ₀
        hwQ hbw_q₀ hW_p heQ
      exact ⟨p₀, q₀, hp₀, hpq₀, Q₀, hQ₀, hex,
        critPair_dist_of_excess hG hbridge hd heven hpq₀ Q₀ hQ₀ hex⟩

/-- Axis choice when `diamParity G.diam = 1` and `excessRad G.diam (radNat G) = 0`. -/
theorem axis_choice_of_odd (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (hodd : diamParity G.diam = 1) (ht : excessRad G.diam (radNat G) = 0) :
    (∃ u v : V, G.Adj u v ∧ edgeCoverRadius G u v ≤ halfDiam G.diam) ∨
    ∃ (p q : V), p ∈ G.center ∧ ∃ (hpq : G.dist p q = radNat G)
      (Q : G.Walk p q) (hQ : Q.length = radNat G),
      let T := initialAlignedTrees G hG hbridge hd (by omega) hpq Q hQ
      (∃ x y, T.IsNoncritCross x y ∧
        G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam) ∧
      T.coreOrient.dist ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
        ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
        2 * T.qSpan + halfDiam G.diam + diamParity G.diam - 1 := by
  have hneV : Nonempty V := hG.nonempty; obtain ⟨p₀, hp₀⟩ := SimpleGraph.center_nonempty (G := G)
  have hrad_eq : radNat G = halfDiam G.diam + 1 := by have := radNat_eq hG; omega
  obtain ⟨q₀, hpq₀⟩ := exists_dist_eq_radNat_of_mem_center hG hp₀
  let Q₀ := (hG.exists_path_of_dist p₀ q₀).choose; let u₀ := Q₀.getVert 1
  have hQ₀ : Q₀.length = radNat G := (hG.exists_path_of_dist p₀ q₀).choose_spec.2.trans hpq₀
  have hadj_p₀_u₀ : G.Adj p₀ u₀ := by
    simpa [u₀] using Q₀.adj_getVert_succ (by omega : 0 < Q₀.length)
  by_cases hfar : ∃ z : V, G.dist p₀ z = radNat G ∧ radNat G ≤ G.dist u₀ z
  · obtain ⟨z, hpz, huz⟩ := hfar; obtain ⟨q, hpq, Q, hQ, hex⟩ :=
      axis_choice_of_far_branch hG hbridge hd (by omega) hp₀ hpq₀ Q₀ hQ₀ hpz huz
    exact Or.inr ⟨p₀, q, hp₀, hpq, Q, hQ, hex,
      critPair_dist_of_excess hG hbridge hd (by omega) hpq Q hQ hex⟩
  · push Not at hfar
    refine Or.inl ⟨p₀, u₀, hadj_p₀_u₀, edgeCoverRadius_le_iff.mpr fun x ↦ ?_⟩
    have hpx := dist_le_radNat_of_mem_center hG hp₀ x
    by_cases heq : G.dist p₀ x = radNat G
    · have := hfar x heq; exact (min_le_right _ _).trans (by omega)
    · exact (min_le_left _ _).trans (by omega)
end AxisProof
end AxisChoice
end Papers.arxiv_2610_09648

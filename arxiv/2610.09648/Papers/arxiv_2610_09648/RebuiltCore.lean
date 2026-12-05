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
# Rebuilt Central Subgraph and Directed Distance Estimates (`arXiv:2610.09648`)

Formalizes the rebuilt central subgraph (`rebuiltAlignedTrees`, `rebuiltCore_tree_bounds`,
`rebuilt_core`) and the directed distance bounds in its cycle-union strong orientation
(`rebuiltCore_dist_le`, `rebuiltCore_dist_of_source_shallow`, `rebuiltCore_dist_of_target_shallow`,
`rebuiltCore_dist_of_both_shallow`, `rebuiltCore_dist_critPair`,
`rebuiltCore_dist_of_odd_both_shallow`, `rebuiltCore_dist_of_odd_critPair`) from Section 5 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 5, Lemma 5.2 (`\label{lem:rebuilt-core}`, lines 475–506) and Lemma 5.3
  (`\label{lem:rebuilt-distances}`,
  lines 510–544).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09648

open Graph
open scoped Graph Sym2

private lemma dist_triangle_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {a b c : V} (hadj : G.Adj b c) : G.dist a c ≤ G.dist a b + 1 := by
  simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using hG.dist_triangle (u := a) (v := b) (w := c)

section RebuiltParameters

/-- Prefix length `P = t + 2` from the center `p` to the attachment `ξ`. -/
@[expose] def rebuiltPrefixLen (d ρ : ℕ) : ℕ := excessRad d ρ + 2
/-- Branch length `ℓ = r + ε - 2` from the attachment `ξ` to the farthest vertex `w`. -/
@[expose] def rebuiltBranchLen (d : ℕ) : ℕ := halfDiam d + diamParity d - 2
/-- Auxiliary distance upper bound `B(v) = ℓ + dist(ξ, v)` through `ξ`. -/
@[expose] noncomputable def rebuiltBDist {V : Type*} (G : SimpleGraph V) (ξ v : V) : ℕ :=
  rebuiltBranchLen G.diam + G.dist ξ v
/-- Intermediate zone `Z = {v | θ < a(v) - B(v)}` inside `partY G p w`. -/
def rebuiltZ {V : Type*} (G : SimpleGraph V) (p ξ : V) : Set V :=
  {v | partThreshold G.diam (radNat G) < (G.dist p v : ℤ) - (rebuiltBDist G ξ v : ℤ)}
/-- Excess `η(v) = D(v) - b(v)` of the `Y`-tree rank over the true graph distance to `T.q`. -/
@[expose] noncomputable def AlignedTrees.treeExcess {V : Type*} {G : SimpleGraph V}
    (T : AlignedTrees G) (v : V) : ℕ := T.rankY v - G.dist T.q v
lemma rebuiltPrefixLen_def (d ρ : ℕ) : rebuiltPrefixLen d ρ = excessRad d ρ + 2 := rfl
lemma rebuiltBranchLen_def (d : ℕ) : rebuiltBranchLen d = halfDiam d + diamParity d - 2 := rfl
lemma rebuiltBDist_def {V : Type*} (G : SimpleGraph V) (ξ v : V) :
    rebuiltBDist G ξ v = rebuiltBranchLen G.diam + G.dist ξ v := rfl
lemma AlignedTrees.treeExcess_def {V : Type*} {G : SimpleGraph V} (T : AlignedTrees G) (v : V) :
    T.treeExcess v = T.rankY v - G.dist T.q v := rfl
@[simp, grind =] lemma mem_rebuiltZ_iff {V : Type*} {G : SimpleGraph V} {p ξ v : V} :
    v ∈ rebuiltZ G p ξ ↔
      partThreshold G.diam (radNat G) + 1 ≤ (G.dist p v : ℤ) - (rebuiltBDist G ξ v : ℤ) := by
  change partThreshold G.diam (radNat G) < (G.dist p v : ℤ) - (rebuiltBDist G ξ v : ℤ) ↔ _; omega

end RebuiltParameters

section RebuiltGeneralWalks
variable {V : Type*} {G : SimpleGraph V}

lemma dist_le_rebuiltBDist (hG : G.Connected) {ξ w : V}
    (hξw : G.dist ξ w ≤ rebuiltBranchLen G.diam) (v : V) : G.dist w v ≤ rebuiltBDist G ξ v :=
  (by simpa [G.dist_comm] using hG.dist_triangle (u := w) (v := ξ) (w := v) :
    G.dist w v ≤ G.dist ξ w + G.dist ξ v).trans (Nat.add_le_add_right hξw _)
lemma rebuiltZ_subset_partY (hG : G.Connected) {p ξ w : V}
    (hξw : G.dist ξ w ≤ rebuiltBranchLen G.diam) : rebuiltZ G p ξ ⊆ partY G p w := fun v hv ↦ by
  rw [mem_rebuiltZ_iff] at hv; rw [mem_partY_iff]; have := dist_le_rebuiltBDist hG hξw v; omega
private lemma exists_first_exit_of_isPath {U : Set V} {a b : V} (R : G.Walk a b)
    (hR : R.IsPath) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ (z : V) (R₁ : G.Walk a z) (R₂ : G.Walk z b),
      z ∉ U ∧ (∃ u ∈ U, G.Adj u z) ∧ R₁.IsPath ∧ R₁.support ⊆ R.support ∧
      (∀ x ∈ R₁.support, x = z ∨ x ∈ U) ∧ R₁.length + R₂.length = R.length := by
  induction R with
  | nil => exact (hb ha).elim
  | @cons a c b hadj R' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hR
    by_cases hc : c ∈ U
    · obtain ⟨z, R₁', R₂, hz_not, hz_att, hR₁'_p, hR₁'_sub, hR₁'_sup, hlen⟩ := ih hR.1 hc hb
      refine ⟨z, .cons hadj R₁', R₂, hz_not, hz_att,
        (SimpleGraph.Walk.cons_isPath_iff hadj R₁').mpr ⟨hR₁'_p, fun m ↦ hR.2 (hR₁'_sub m)⟩,
        fun x hx ↦ ?_, fun x hx ↦ ?_, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
      all_goals simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
      · exact hx.elim Or.inl (fun h ↦ Or.inr (hR₁'_sub h))
      · exact hx.elim (fun h ↦ Or.inr (h ▸ ha)) (hR₁'_sup x)
    · refine ⟨c, .cons hadj .nil, R', hc, ⟨a, ha, hadj⟩,
        by simp [SimpleGraph.Walk.cons_isPath_iff, hadj.ne], fun x hx ↦ ?_, fun x hx ↦ ?_,
        by simp [Nat.add_comm]⟩
      all_goals simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      · exact hx.elim Or.inl (fun h ↦ Or.inr (h ▸ R'.start_mem_support))
      · exact hx.elim (fun h ↦ Or.inr (h ▸ ha)) Or.inl
lemma rebuiltBDist_sub_dist_le_of_notMem (hG : G.Connected) {p ξ w : V} {U : Set V}
    (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    {K : ℕ} (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ → ∀ R_we : G.Walk w e,
      R_we.IsPath → (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
      2 * rebuiltBranchLen G.diam - K ≤ R_we.length)
    {v : V} (hv : v ∉ U) : rebuiltBDist G ξ v - G.dist w v ≤ K := by
  obtain ⟨R, hR_path, hR_len⟩ := hG.exists_path_of_dist w v
  obtain ⟨z, R₁, R₂, hz_not, hz_att, hR₁_path, _, hR₁_sup, hlen⟩ :=
    exists_first_exit_of_isPath R hR_path hwU hv
  have hd2 := SimpleGraph.dist_le R₂
  by_cases hzξ : z = ξ
  · subst hzξ; have : rebuiltBranchLen G.diam ≤ R₁.length := by
      rw [← hξw_dist, G.dist_comm]; exact SimpleGraph.dist_le R₁
    rw [rebuiltBDist_def, ← hR_len, ← hlen]; omega
  · have := hfar z hz_not hz_att hzξ R₁ hR₁_path
      (fun x hx ↦ (hR₁_sup x hx).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
    obtain ⟨R_ξz, _, hR_ξz_le⟩ := hU_paths z (Or.inr ⟨hz_not, hz_att⟩)
    have := hG.dist_triangle.trans (Nat.add_le_add ((SimpleGraph.dist_le R_ξz).trans hR_ξz_le) hd2)
    rw [rebuiltBDist_def, ← hR_len, ← hlen]; omega
private lemma getVert_append_xi {p ξ w : V} {Q_pξ : G.Walk p ξ} (Q_ξw : G.Walk ξ w)
    {k : ℕ} (hk : Q_pξ.length = k) : (Q_pξ.append Q_ξw).getVert k = ξ := by
  subst hk; rw [SimpleGraph.Walk.getVert_append',
    ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), SimpleGraph.Walk.getVert_length]
/-- Rebuilt `Y`-tree parent map: follows `Q` forward on `Q`, `ξ`-geodesic tree on `Z \ Q`, and
`w`-geodesic tree outside `Z ∪ Q`. -/
noncomputable def rebuiltParentY (hG : G.Connected) {p w : V} (ξ : V)
    (Q : G.Walk p w) (v : V) : V := by
  classical
  exact if v ∈ Q.support then if v = w then w else Q.getVert (Q.support.idxOf v + 1)
    else if v ∈ rebuiltZ G p ξ then
      geodesicParent G hG ξ (walkTwoBranchOverride Q (rebuiltPrefixLen G.diam (radNat G))) v
    else geodesicParent G hG w (walkTwoBranchOverride Q (radNat G)) v
private noncomputable def rebuiltRankZAux (hG : G.Connected) {p w : V} (ξ : V)
    (Q : G.Walk p w) : ℕ → V → ℕ
  | 0, v => by classical exact if v ∈ Q.support then radNat G - Q.support.idxOf v else 0
  | k + 1, v => by
      classical
      exact if v ∈ Q.support then radNat G - Q.support.idxOf v else rebuiltRankZAux hG ξ Q k
        (geodesicParent G hG ξ (walkTwoBranchOverride Q (rebuiltPrefixLen G.diam (radNat G))) v) +
        1
private noncomputable def rebuiltRankWAux (hG : G.Connected) {p w : V} (ξ : V)
    (Q : G.Walk p w) : ℕ → V → ℕ
  | 0, v => by
      classical
      exact if v ∈ Q.support ∨ v ∈ rebuiltZ G p ξ then rebuiltRankZAux hG ξ Q (G.dist ξ v) v else 0
  | k + 1, v => by
      classical
      exact if v ∈ Q.support ∨ v ∈ rebuiltZ G p ξ then rebuiltRankZAux hG ξ Q (G.dist ξ v) v
        else rebuiltRankWAux hG ξ Q k (geodesicParent G hG w (walkTwoBranchOverride Q (radNat G)) v)
          + 1
/-- Rebuilt `Y`-tree rank `D(v)` measuring the tree-walk distance to `w`. -/
noncomputable def rebuiltRankY (hG : G.Connected) {p w : V} (ξ : V)
    (Q : G.Walk p w) (v : V) : ℕ := rebuiltRankWAux hG ξ Q (G.dist w v) v
private lemma idxOf_getVert_of_geodesic [DecidableEq V] {p w : V} {Q : G.Walk p w}
    (hQ_geod : Q.length = G.dist p w) {i : ℕ} (hi : i ≤ Q.length) :
    Q.support.idxOf (Q.getVert i) = i := by
  rw [Q.getVert_eq_support_getElem hi]
  exact (Q.isPath_of_length_eq_dist hQ_geod).support_nodup.idxOf_getElem i
    (Q.length_support ▸ Nat.lt_add_one_of_le hi)
private lemma rebuiltRankY_getVert (hG : G.Connected) {p w : V} (ξ : V) {Q : G.Walk p w}
    (hQ_len : Q.length = radNat G) (hQ_geod : Q.length = G.dist p w) {i : ℕ}
    (hi_le : i ≤ radNat G) : rebuiltRankY hG ξ Q (Q.getVert i) = radNat G - i := by
  classical
  have hmem := Q.getVert_mem_support i; rw [rebuiltRankY]
  have hw : ∀ k, rebuiltRankWAux hG ξ Q k (Q.getVert i) =
      rebuiltRankZAux hG ξ Q (G.dist ξ (Q.getVert i)) (Q.getVert i) := fun k ↦ by
    cases k <;> simp only [rebuiltRankWAux] <;>
      exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl hmem)).elim
  have hz : ∀ k, rebuiltRankZAux hG ξ Q k (Q.getVert i) =
      radNat G - Q.support.idxOf (Q.getVert i) := fun k ↦ by
    cases k <;> simp only [rebuiltRankZAux] <;> exact ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
  rw [hw, hz, idxOf_getVert_of_geodesic hQ_geod (hQ_len ▸ hi_le)]
private lemma parentW_adj_and_dist (hG : G.Connected) {p w : V}
    (hw_dist : G.dist p w = radNat G) {Q : G.Walk p w} (hQ_len : Q.length = radNat G)
    {v : V} (hv : v ≠ w) :
    let v' := geodesicParent G hG w (walkTwoBranchOverride Q (radNat G)) v
    G.Adj v v' ∧ G.dist w v' + 1 = G.dist w v := by
  have hQ_w : Q.getVert (radNat G) = w := by rw [← hQ_len, SimpleGraph.Walk.getVert_length]
  exact geodesicParent_adj_and_dist hG (fun a b hab ↦ by
    simpa [hQ_w] using walkTwoBranchOverride_spec hG (hQ_len.trans hw_dist.symm)
      (hQ_len ▸ le_rfl) a b hab) hv
/-- In any `AlignedTrees G`, `T.rankY v` bounds `G.dist T.q v` from above on `partY G T.p T.q`. -/
lemma AlignedTrees.dist_le_rankY_of_mem_partY (T : AlignedTrees G) {v : V}
    (hv : v ∈ partY G T.p T.q) : G.dist T.q v ≤ T.rankY v := by
  suffices ∀ d u, T.rankY u = d → u ∈ partY G T.p T.q → G.dist T.q u ≤ d from this _ v rfl hv
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro u hd hu; by_cases hne : u = T.q
    · subst hne; simp
    · obtain ⟨hadj, _, hu'⟩ := T.parentY_step u hu hne
      have := ih (T.rankY (T.parentY u)) (by omega) (T.parentY u) rfl hu'
      have := dist_triangle_adj T.hG (a := T.q) hadj.symm; omega
private lemma AlignedTrees.rankY_add_takeUntil_yWalk_length [DecidableEq V] (T : AlignedTrees G)
    {y v : V} (hy : y ∈ partY G T.p T.q) (hv_sup : v ∈ (T.yWalk hy).support) :
    T.rankY v + ((T.yWalk hy).takeUntil v hv_sup).length = T.rankY y := by
  simpa [Walk.length_reverse] using length_of_directedSteps_add_one ((directedSteps_reverse _ _).mpr
    (directedSteps_mono (fun _ _ _ h ↦ h.2.2.1)
      (directedSteps_takeUntil (T.yWalk_directedSteps hy) hv_sup)))
private lemma AlignedTrees.treeExcess_le_of_mem_yWalk (T : AlignedTrees G) {y v : V}
    (hy : y ∈ partY G T.p T.q) (hv_sup : v ∈ (T.yWalk hy).support) :
    T.treeExcess v ≤ T.treeExcess y := by
  classical
  have := T.rankY_add_takeUntil_yWalk_length hy hv_sup
  have : G.dist y v ≤ ((T.yWalk hy).takeUntil v hv_sup).length := by
    simpa [Graph.Walk.length_toSimpleGraph] using
      SimpleGraph.dist_le ((T.yWalk hy).takeUntil v hv_sup).toSimpleGraph
  have : G.dist T.q y ≤ G.dist T.q v + G.dist y v := by
    simpa [G.dist_comm (u := v) (v := y)] using T.hG.dist_triangle (u := T.q) (v := v) (w := y)
  simp only [AlignedTrees.treeExcess_def]; omega
end RebuiltGeneralWalks

section CoreOrientationRouting
variable {V : Type*} [Finite V] {G : SimpleGraph V}
private def AlignedTrees.TreeBounded (T : AlignedTrees G) (K B : ℕ) : Prop :=
  ∀ v ∈ V(T.coreGraph), v ∈ partY G T.p T.q →
    G.dist T.q v ≤ T.rankY v ∧ T.treeExcess v ≤ K ∧ 2 * T.yIdx v + T.treeExcess v ≤ B
private lemma AlignedTrees.c_le_qMaxIdx (T : AlignedTrees G) : T.c ≤ T.qMaxIdx :=
  T.c_add_one_le_qMaxIdx.trans' (Nat.le_succ _)
private lemma AlignedTrees.qMinIdx_le_c_add_one (T : AlignedTrees G) : T.qMinIdx ≤ T.c + 1 :=
  T.qMinIdx_le_c.trans (Nat.le_succ _)
private lemma AlignedTrees.qVertMem (T : AlignedTrees G) {i : ℕ} (hlo : T.qMinIdx ≤ i)
    (hhi : i ≤ T.qMaxIdx) : T.Q.getVert i ∈ V(T.coreGraph) :=
  (T.getVert_mem_coreGraph_iff (hhi.trans T.qMaxIdx_le_radNat)).mpr ⟨hlo, hhi⟩
private lemma AlignedTrees.tri (T : AlignedTrees G) (u z v : V(T.coreGraph)) :
    T.coreOrient.dist u v ≤ T.coreOrient.dist u z + T.coreOrient.dist z v :=
  T.coreOrient.dist_triangle_of_isStronglyConnected T.coreOrient_stronglyConnected u z v
private lemma AlignedTrees.sub_yIdx_le_rankY (T : AlignedTrees G) {y : V}
    (hy : y ∈ partY G T.p T.q) : radNat G - T.yIdx y ≤ T.rankY y := by
  by_contra! h; have hy_eq := Walk.eq_of_length_eq_zero (by rw [T.yWalk_length hy]; omega)
  have hrk := T.rankY_getVert (T.yIdx y) (T.c_add_one_le_yIdx hy) (T.yIdx_le_radNat hy)
  rw [← hy_eq] at hrk; omega
private lemma AlignedTrees.dist_qRev (T : AlignedTrees G) {u v : V(T.coreGraph)} {a b : ℕ}
    (ha : T.qMinIdx ≤ a) (hab : a ≤ b) (hb : b ≤ T.qMaxIdx)
    (hu : T.Q.getVert b = u.1) (hv : T.Q.getVert a = v.1) : T.coreOrient.dist u v ≤ b - a := by
  have hbr := hb.trans T.qMaxIdx_le_radNat
  have hbu := T.qVertMem (ha.trans hab) hb; have hav := T.qVertMem ha (hab.trans hb)
  have h1 := (T.coreOrient_dist_le_length hbu hav (T.qSeg a b hab hbr).reverse
    (T.qSeg_reverse_edges_subset_coreGraph a b hab hbr ha hb)
    (T.qSeg_reverse_isCoreStep a b hab hbr)).trans_eq (by rw [Walk.length_reverse, T.qSeg_length])
  rwa [show u = ⟨T.Q.getVert b, hbu⟩ from Subtype.ext hu.symm,
    show v = ⟨T.Q.getVert a, hav⟩ from Subtype.ext hv.symm]
private lemma AlignedTrees.qVert_partX_props (T : AlignedTrees G) (u : V(T.coreGraph)) {i : ℕ}
    (hi_le : i ≤ radNat G) (hu_eq : T.Q.getVert i = u.1) (huX : u.1 ∈ partX G T.p T.q) :
    T.qMinIdx ≤ i ∧ i ≤ T.c ∧ potential G T.p T.q u.1 = (i : ℤ) := by
  refine ⟨((T.getVert_mem_coreGraph_iff hi_le).mp (hu_eq ▸ u.2)).1,
    (getVert_mem_partX_iff T.hG T.heven T.hpq T.hQ hi_le).mp (hu_eq ▸ huX), ?_⟩
  rw [← hu_eq, potential_of_mem_partX (hu_eq ▸ huX)]
  exact_mod_cast (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hi_le)).1
private lemma AlignedTrees.qVert_partY_props (T : AlignedTrees G) (v : V(T.coreGraph)) {j : ℕ}
    (hj_le : j ≤ radNat G) (hv_eq : T.Q.getVert j = v.1) (hvY : v.1 ∈ partY G T.p T.q) :
    T.c + 1 ≤ j ∧ j ≤ T.qMaxIdx ∧ potential G T.p T.q v.1 = (G.diam : ℤ) + (j : ℤ) := by
  refine ⟨(getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hj_le).mp (hv_eq ▸ hvY),
    ((T.getVert_mem_coreGraph_iff hj_le).mp (hv_eq ▸ v.2)).2, ?_⟩
  rw [← hv_eq, potential_of_mem_partY (hv_eq ▸ hvY)]
  have hb := (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hj_le)).2
  rw [T.hQ] at hb; rw [hb]; omega
private lemma AlignedTrees.cross_sum_bounds (T : AlignedTrees G) (hp : T.p ∈ G.center) {x y : V}
    (hx : x ∈ partX G T.p T.q) (hy : y ∈ partY G T.p T.q) (hadj : G.Adj x y) :
    radNat G ≤ G.dist T.p x + 1 + G.dist T.q y ∧
      G.dist T.p x + 1 + G.dist T.q y ≤ radNat G + G.diam := by
  have h1 : G.dist T.p T.q ≤ G.dist T.p x + G.dist x T.q := T.hG.dist_triangle
  have := dist_triangle_adj T.hG (a := T.q) hadj.symm
  rw [T.hpq, G.dist_comm (u := x) (v := T.q)] at h1; refine ⟨by omega, ?_⟩
  have := radNat_eq T.hG; have := eq_two_mul_halfDiam_add_diamParity G.diam
  have := dist_le_radNat_of_mem_center T.hG hp x; have := dist_le_radNat_of_mem_center T.hG hp y
  have := dist_le_diam_of_connected T.hG T.q x; have := dist_le_diam_of_connected T.hG T.q y
  rw [mem_partX_iff, partThreshold_def] at hx; rw [mem_partY_iff, partThreshold_def] at hy
  rcases diamParity_eq_zero_or_one G.diam with h0 | h1p <;> omega
private lemma AlignedTrees.crossPath_length_int (T : AlignedTrees G) {x y : V}
    (hxy : T.IsNoncritCross x y) : ((T.crossPath hxy).length : ℤ) =
      ((G.dist T.p x : ℤ) + 1 + (G.dist T.q y : ℤ) - (radNat G : ℤ)) +
        (T.treeExcess y : ℤ) + (T.yIdx y : ℤ) - (T.xIdx x : ℤ) := by
  rw [T.crossPath_length hxy, AlignedTrees.treeExcess_def]
  have := T.xIdx_le_dist hxy.1; have := T.yIdx_le_radNat hxy.2.1
  have := T.sub_yIdx_le_rankY hxy.2.1; have := T.dist_le_rankY_of_mem_partY hxy.2.1; omega
private lemma AlignedTrees.dist_via_cross (T : AlignedTrees G) {u v : V(T.coreGraph)} {i j : ℕ}
    {xf yf : V} (hf : T.IsNoncritCross xf yf) (hlam_i : T.xIdx xf ≤ i) (hi_max : i ≤ T.qMaxIdx)
    (hj_min : T.qMinIdx ≤ j) (hj_νf : j ≤ T.yIdx yf)
    (hu : T.Q.getVert i = u.1) (hv : T.Q.getVert j = v.1) :
    (T.coreOrient.dist u v : ℤ) ≤
      (i : ℤ) - (j : ℤ) + ((G.dist T.p xf : ℤ) + 1 + (G.dist T.q yf : ℤ) - (radNat G : ℤ)) +
        (2 * (T.yIdx yf : ℤ) + (T.treeExcess yf : ℤ)) - 2 * (T.xIdx xf : ℤ) := by
  have hx_min := T.qMinIdx_le_xIdx hf; have hy_max := T.yIdx_le_qMaxIdx hf
  have hzx := T.qVertMem hx_min (hlam_i.trans hi_max)
  have hzy := T.qVertMem (hj_min.trans hj_νf) hy_max
  let zx : V(T.coreGraph) := ⟨T.Q.getVert (T.xIdx xf), hzx⟩
  let zy : V(T.coreGraph) := ⟨T.Q.getVert (T.yIdx yf), hzy⟩
  have := T.dist_qRev hx_min hlam_i hi_max hu (v := zx) rfl
  have h2 : T.coreOrient.dist zx zy ≤ (T.crossPath hf).length := T.coreOrient_dist_le_length hzx
    hzy (T.crossPath hf) (T.crossPath_edges_subset_coreGraph hf) (T.crossPath_isCoreStep hf)
  have := T.dist_qRev hj_min hj_νf hy_max (u := zy) rfl hv
  have := (T.tri u zx v).trans (Nat.add_le_add_left (T.tri zx zy v) _)
  have := T.crossPath_length_int hf; omega
private lemma AlignedTrees.dist_le_cross_toY (T : AlignedTrees G) {x y : V}
    (hxy : T.IsNoncritCross x y) (u : V(T.coreGraph))
    (r : (Graph.ofSimpleGraph G).Walk u.1 x) (he : r.edges ⊆ (T.xWalk hxy.1).edges)
    (hs : DirectedSteps T.IsCoreStep r) : T.coreOrient.dist u
      ⟨T.Q.getVert (T.yIdx y), T.qVertMem (T.qMinIdx_le_c_add_one.trans
        (T.c_add_one_le_yIdx hxy.2.1)) (T.yIdx_le_qMaxIdx hxy)⟩ ≤
      r.length + 1 + (T.yWalk hxy.2.1).length := by
  let w := r.append ((isLink_of_adj hxy.2.2.1).toWalk.append (T.yWalk hxy.2.1))
  refine (T.coreOrient_dist_le_length u.2 _ w (fun e hm ↦
    T.crossPath_edges_subset_coreGraph hxy e ?_) ?_).trans_eq (by simp [w, Nat.add_assoc])
  · rw [Walk.edges_append, Walk.edges_append, IsLink.edges_toWalk, List.singleton_append,
      List.mem_append] at hm
    rw [T.crossPath_edges, List.mem_append]; exact hm.imp (@he e) id
  · rw [directedSteps_append, directedSteps_append, directedSteps_toWalk]
    exact ⟨hs, ⟨rfl, Or.inr (Or.inr (Or.inl hxy))⟩, T.yWalk_isCoreStep hxy.2.1⟩
private lemma AlignedTrees.dist_le_cross_fromX (T : AlignedTrees G) {x y : V}
    (hxy : T.IsNoncritCross x y) (v : V(T.coreGraph))
    (r : (Graph.ofSimpleGraph G).Walk y v.1) (he : r.edges ⊆ (T.yWalk hxy.2.1).edges)
    (hs : DirectedSteps T.IsCoreStep r) : T.coreOrient.dist
      ⟨T.Q.getVert (T.xIdx x), T.qVertMem (T.qMinIdx_le_xIdx hxy)
        ((T.xIdx_le_c hxy.1).trans T.c_le_qMaxIdx)⟩ v ≤
      (T.xWalk hxy.1).length + 1 + r.length := by
  let w := (T.xWalk hxy.1).append ((isLink_of_adj hxy.2.2.1).toWalk.append r)
  refine (T.coreOrient_dist_le_length _ v.2 w (fun e hm ↦
    T.crossPath_edges_subset_coreGraph hxy e ?_) ?_).trans_eq (by simp [w, Nat.add_assoc])
  · rw [Walk.edges_append, Walk.edges_append, IsLink.edges_toWalk, List.singleton_append,
      List.mem_append] at hm
    rw [T.crossPath_edges, List.mem_append, List.mem_cons]
    exact hm.imp id fun h ↦ (List.mem_cons.mp h).imp id (@he e)
  · rw [directedSteps_append, directedSteps_append, directedSteps_toWalk]
    exact ⟨T.xWalk_isCoreStep hxy.1, ⟨rfl, Or.inr (Or.inr (Or.inl hxy))⟩, hs⟩
private lemma AlignedTrees.cross_props (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) {x y : V} (h : T.IsNoncritCross x y) :
    G.dist T.p x + 1 + G.dist T.q y ≤ radNat G + G.diam ∧
      T.treeExcess y ≤ K ∧ 2 * T.yIdx y + T.treeExcess y ≤ B :=
  let ⟨_, hexc, h2ν⟩ := htree y (T.coreGraph_isLink_of_isNoncritCross h).right_mem h.2.1
  ⟨(T.cross_sum_bounds hp h.1 h.2.1 h.2.2.1).2, hexc, h2ν⟩
private lemma AlignedTrees.exists_entry_general (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) (u : V(T.coreGraph))
    (hnotQX : ¬ (u.1 ∈ partX G T.p T.q ∧ ∃ i ≤ radNat G, T.Q.getVert i = u.1)) :
    ∃ (ν : ℕ) (z : V(T.coreGraph)), T.c + 1 ≤ ν ∧ ν ≤ T.qMaxIdx ∧ z.1 = T.Q.getVert ν ∧
      (T.coreOrient.dist u z : ℤ) ≤ -potential G T.p T.q u.1 + (G.diam : ℤ) + (B : ℤ) - (ν : ℤ) ∧
      (T.coreOrient.dist u z : ℤ) ≤
        -potential G T.p T.q u.1 + (G.diam : ℤ) + (K : ℤ) + (ν : ℤ) := by
  classical
  by_cases huX : u.1 ∈ partX G T.p T.q
  · obtain ⟨x, y, hxy, hu_sup⟩ :=
      T.exists_mem_xWalk_of_mem_coreGraph u.2 huX (fun h ↦ hnotQX ⟨huX, h⟩)
    obtain ⟨_, _, _⟩ := T.cross_props hp htree hxy
    have : T.xIdx x + ((T.xWalk hxy.1).takeUntil u.1 hu_sup).length = G.dist T.p u.1 := by
      have hlen := length_of_directedSteps_add_one (directedSteps_mono (fun _ _ _ h ↦ h.2.2.1)
        (directedSteps_takeUntil (T.xWalk_directedSteps hxy.1) hu_sup))
      rwa [(dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm)
        (T.hQ.symm ▸ (T.xIdx_le_c hxy.1).trans T.c_lt_radNat.le)).1] at hlen
    have : ((T.xWalk hxy.1).takeUntil u.1 hu_sup).length +
        ((T.xWalk hxy.1).dropUntil u.1 hu_sup).length = G.dist T.p x - T.xIdx x := by
      rw [← Walk.length_append, Walk.takeUntil_append_dropUntil, T.xWalk_length]
    have := T.crossPath_length_int hxy; have := T.crossPath_length hxy
    have := T.yWalk_length hxy.2.1; have := potential_of_mem_partX huX
    have hd := T.dist_le_cross_toY hxy u ((T.xWalk hxy.1).dropUntil u.1 hu_sup)
      (Walk.edges_dropUntil_subset_edges _ hu_sup)
      (directedSteps_dropUntil (T.xWalk_isCoreStep hxy.1) hu_sup)
    refine ⟨T.yIdx y, ⟨T.Q.getVert (T.yIdx y), T.qVertMem (T.qMinIdx_le_c_add_one.trans
        (T.c_add_one_le_yIdx hxy.2.1)) (T.yIdx_le_qMaxIdx hxy)⟩,
      T.c_add_one_le_yIdx hxy.2.1, T.yIdx_le_qMaxIdx hxy, rfl, ?_, ?_⟩ <;> omega
  · have huY := notMem_partX_iff.mp huX; obtain ⟨_, hexc_K, h2ν⟩ := htree u.1 u.2 huY
    have := T.yIdx_le_radNat huY; have := T.sub_yIdx_le_rankY huY
    have := potential_of_mem_partY huY; rw [AlignedTrees.treeExcess_def] at hexc_K h2ν
    have hhi : T.yIdx u.1 ≤ T.qMaxIdx := by
      by_cases hon : ∃ j ≤ radNat G, T.Q.getVert j = u.1
      · obtain ⟨j, hj_le, hju⟩ := hon; rw [← hju, T.yIdx_getVert hj_le]
        exact ((T.getVert_mem_coreGraph_iff hj_le).mp (hju ▸ u.2)).2
      · obtain ⟨_, _, hxy, hu_sup⟩ := T.exists_mem_yWalk_of_mem_coreGraph u.2 huY hon
        rw [(T.yWalk_edges_subset_of_mem_support hxy.2.1 huY hu_sup).1]; exact T.yIdx_le_qMaxIdx hxy
    have hlo := T.c_add_one_le_yIdx huY
    have hz := T.qVertMem (T.qMinIdx_le_c_add_one.trans hlo) hhi
    have hd' : T.coreOrient.dist u ⟨T.Q.getVert (T.yIdx u.1), hz⟩ ≤
        T.rankY u.1 - (radNat G - T.yIdx u.1) := (T.coreOrient_dist_le_length u.2 hz (T.yWalk huY)
      (T.yWalk_edges_subset_coreGraph u.2 huY) (T.yWalk_isCoreStep huY)).trans_eq (T.yWalk_length _)
    exact ⟨T.yIdx u.1, ⟨T.Q.getVert (T.yIdx u.1), hz⟩, hlo, hhi, rfl, by omega, by omega⟩
private lemma AlignedTrees.exists_exit_general (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) (v : V(T.coreGraph))
    (hnotQY : ¬ (v.1 ∈ partY G T.p T.q ∧ ∃ j ≤ radNat G, T.Q.getVert j = v.1)) :
    ∃ (lam : ℕ) (z : V(T.coreGraph)), T.qMinIdx ≤ lam ∧ lam ≤ T.c ∧ z.1 = T.Q.getVert lam ∧
      (T.coreOrient.dist z v : ℤ) ≤ potential G T.p T.q v.1 + (K : ℤ) - (lam : ℤ) := by
  classical
  by_cases hvX : v.1 ∈ partX G T.p T.q
  · have := T.xIdx_le_dist hvX
    have hmin : T.qMinIdx ≤ T.xIdx v.1 := by
      by_cases hon : ∃ i ≤ radNat G, T.Q.getVert i = v.1
      · obtain ⟨i, hi_le, hiv⟩ := hon; rw [← hiv, T.xIdx_getVert hi_le]
        exact ((T.getVert_mem_coreGraph_iff hi_le).mp (hiv ▸ v.2)).1
      · obtain ⟨_, _, hxy, hv_sup⟩ := T.exists_mem_xWalk_of_mem_coreGraph v.2 hvX hon
        rw [(T.xWalk_edges_subset_of_mem_support hxy.1 hvX hv_sup).1]; exact T.qMinIdx_le_xIdx hxy
    have hc := T.xIdx_le_c hvX; have hz := T.qVertMem hmin (hc.trans T.c_le_qMaxIdx)
    have hd' : T.coreOrient.dist ⟨T.Q.getVert (T.xIdx v.1), hz⟩ v ≤ G.dist T.p v.1 - T.xIdx v.1 :=
      (T.coreOrient_dist_le_length hz v.2 (T.xWalk hvX) (T.xWalk_edges_subset_coreGraph v.2 hvX)
        (T.xWalk_isCoreStep hvX)).trans_eq (T.xWalk_length hvX)
    have := potential_of_mem_partX hvX
    exact ⟨T.xIdx v.1, ⟨T.Q.getVert (T.xIdx v.1), hz⟩, hmin, hc, rfl, by omega⟩
  · have hvY := notMem_partX_iff.mp hvX
    obtain ⟨x, y, hxy, hv_sup⟩ :=
      T.exists_mem_yWalk_of_mem_coreGraph v.2 hvY (fun h ↦ hnotQY ⟨hvY, h⟩)
    obtain ⟨_, hexc_y, _⟩ := T.cross_props hp htree hxy; obtain ⟨_, _, _⟩ := htree v.1 v.2 hvY
    have := T.rankY_add_takeUntil_yWalk_length hxy.2.1 hv_sup
    have hv_le_y := T.treeExcess_le_of_mem_yWalk hxy.2.1 hv_sup
    simp only [AlignedTrees.treeExcess_def] at hexc_y hv_le_y
    have := T.xIdx_le_dist hxy.1; have := T.xWalk_length hxy.1
    have hd := T.dist_le_cross_fromX hxy v ((T.yWalk hxy.2.1).takeUntil v.1 hv_sup)
      (Walk.edges_takeUntil_subset_edges _ hv_sup)
      (directedSteps_takeUntil (T.yWalk_isCoreStep hxy.2.1) hv_sup)
    have := potential_of_mem_partY hvY
    refine ⟨T.xIdx x, ⟨T.Q.getVert (T.xIdx x), T.qVertMem (T.qMinIdx_le_xIdx hxy)
        ((T.xIdx_le_c hxy.1).trans T.c_le_qMaxIdx)⟩,
      T.qMinIdx_le_xIdx hxy, T.xIdx_le_c hxy.1, rfl, ?_⟩; omega
private lemma AlignedTrees.two_mul_c_le_of_tree_bounds (T : AlignedTrees G) {K B : ℕ}
    (htree : T.TreeBounded K B) : 2 * T.c ≤ B := by
  obtain ⟨_, yf, hf⟩ := T.exists_isNoncritCross
  obtain ⟨_, _, _⟩ := htree yf (T.coreGraph_isLink_of_isNoncritCross hf).right_mem hf.2.1
  have := T.c_add_one_le_yIdx hf.2.1; omega
private lemma AlignedTrees.dist_le_of_entry (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) (u v : V(T.coreGraph)) {M : ℤ} {ν : ℕ}
    (hlo : T.c + 1 ≤ ν) (hhi : ν ≤ T.qMaxIdx) (zν : V(T.coreGraph)) (hzν : zν.1 = T.Q.getVert ν)
    (hfine : (T.coreOrient.dist u zν : ℤ) ≤ -potential G T.p T.q u.1 + M + (B : ℤ) - (ν : ℤ))
    (hcoarse : (T.coreOrient.dist u zν : ℤ) ≤ -potential G T.p T.q u.1 + M + (K : ℤ) + (ν : ℤ)) :
    (T.coreOrient.dist u v : ℤ) ≤
      potential G T.p T.q v.1 - potential G T.p T.q u.1 + M + (B : ℤ) + (K : ℤ) := by
  have := T.tri u zν v; have := T.qMinIdx_le_c
  by_cases hvQY : v.1 ∈ partY G T.p T.q ∧ ∃ j ≤ radNat G, T.Q.getVert j = v.1
  · obtain ⟨hvY, j, hj_le, hv_eq⟩ := hvQY
    obtain ⟨hj_lo, hj_max, _⟩ := T.qVert_partY_props v hj_le hv_eq hvY
    by_cases hjν : j ≤ ν
    · have := T.dist_qRev (by omega) hjν hhi hzν.symm hv_eq; omega
    · obtain ⟨_, _, hg, hmax_g⟩ := T.exists_yIdx_eq_qMaxIdx
      have := T.cross_props hp htree hg; have := T.xIdx_le_c hg.1
      have := T.dist_via_cross hg (by omega) hhi (by omega) (hmax_g.symm ▸ hj_max) hzν.symm hv_eq
      omega
  · obtain ⟨lam, zlam, hmin, _, hzlam, _⟩ := T.exists_exit_general hp htree v hvQY
    have := T.tri zν zlam v; have := T.dist_qRev hmin (by omega) hhi hzν.symm hzlam.symm; omega
private lemma AlignedTrees.dist_le_of_exit (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) (u v : V(T.coreGraph)) {N : ℤ} {lam : ℕ}
    (hmin : T.qMinIdx ≤ lam) (hc : lam ≤ T.c) (zlam : V(T.coreGraph))
    (hzlam : zlam.1 = T.Q.getVert lam) (hwv : (T.coreOrient.dist zlam v : ℤ) ≤ N - (lam : ℤ)) :
    (T.coreOrient.dist u v : ℤ) ≤ -potential G T.p T.q u.1 + (G.diam : ℤ) + (B : ℤ) + N := by
  have := T.tri u zlam v
  by_cases huQX : u.1 ∈ partX G T.p T.q ∧ ∃ i ≤ radNat G, T.Q.getVert i = u.1
  · obtain ⟨huX, i, hi_le, hu_eq⟩ := huQX
    obtain ⟨hi_min, hi_c, _⟩ := T.qVert_partX_props u hi_le hu_eq huX
    have := T.two_mul_c_le_of_tree_bounds htree; have hi_max := hi_c.trans T.c_le_qMaxIdx
    by_cases hlam_i : lam ≤ i
    · have := T.dist_qRev hmin hlam_i hi_max hu_eq hzlam.symm; omega
    · obtain ⟨_, y_f, hf, hmin_f⟩ := T.exists_xIdx_eq_qMinIdx
      have := T.cross_props hp htree hf; have := T.c_add_one_le_yIdx hf.2.1
      have := T.dist_via_cross hf (hmin_f ▸ hi_min) hi_max hmin (by omega) hu_eq hzlam.symm; omega
  · obtain ⟨ν, zν, _, hhi, hzν, _, _⟩ := T.exists_entry_general hp htree u huQX
    have := T.tri u zν zlam; have := T.dist_qRev hmin (by omega) hhi hzν.symm hzlam.symm; omega
private lemma AlignedTrees.exists_entry_source_shallow (T : AlignedTrees G) {K B : ℕ}
    (htree : T.TreeBounded K B) (u : V(T.coreGraph)) (huX : u.1 ∈ partX G T.p T.q)
    (hbu : G.dist T.q u.1 = halfDiam G.diam + 1) :
    ∃ (ν η_y : ℕ) (z : V(T.coreGraph)),
      T.c ≤ ν ∧ (u.1 = T.Q.getVert T.c ∨ T.c + 1 ≤ ν) ∧ ν ≤ T.qMaxIdx ∧ z.1 = T.Q.getVert ν ∧
      2 * ν + η_y ≤ B ∧ (T.coreOrient.dist u z : ℤ) ≤ (η_y : ℤ) + (ν : ℤ) - (T.c : ℤ) ∧
      (T.coreOrient.dist u z : ℤ) ≤
        -potential G T.p T.q u.1 + (diamParity G.diam : ℤ) + (B : ℤ) - (ν : ℤ) ∧
      (T.coreOrient.dist u z : ℤ) ≤
        -potential G T.p T.q u.1 + (diamParity G.diam : ℤ) + (K : ℤ) + (ν : ℤ) := by
  have := radNat_eq T.hG; have := coe_critIdx G.diam (radNat G) T.heven
  have := diamParity_eq_zero_or_one G.diam
  have hc_eq : (T.c : ℤ) = critIdx G.diam (radNat G) := rfl
  by_cases hon : ∃ i ≤ radNat G, T.Q.getVert i = u.1
  · obtain ⟨i, hi_le, hu_eq⟩ := hon
    have hic : i = T.c := by
      have hb := (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hi_le)).2
      rw [T.hQ, hu_eq, hbu] at hb; rw [T.c_def]; omega
    subst hic; obtain ⟨_, _, _⟩ := T.qVert_partX_props u hi_le hu_eq huX
    have := T.two_mul_c_le_of_tree_bounds htree; have h0 : T.coreOrient.dist u u = 0 := by simp
    exact ⟨T.c, 0, u, le_rfl, Or.inl hu_eq.symm, T.c_le_qMaxIdx, hu_eq.symm,
      by omega, by simp, by omega, by omega⟩
  · obtain ⟨hadj, hd_w⟩ :=
      parentW_adj_and_dist T.hG T.hpq T.hQ (v := u.1) (fun heq ↦ by simp [heq] at hbu)
    set y := geodesicParent G T.hG T.q (walkTwoBranchOverride T.Q (radNat G)) u.1
    change G.Adj u.1 y at hadj; change G.dist T.q y + 1 = G.dist T.q u.1 at hd_w
    have hyY : y ∈ partY G T.p T.q := notMem_partX_iff.mp fun hyX ↦ by
      have := halfDiam_add_one_le_dist_of_mem_partX T.hG T.hpq hyX; omega
    have huy : T.IsNoncritCross u.1 y := ⟨huX, hyY, hadj, fun hcr ↦ (Sym2.eq_iff.mp hcr).elim
      (fun h ↦ hon ⟨T.c, T.c_lt_radNat.le, h.1.symm⟩)
      (fun h ↦ hon ⟨T.c + 1, T.c_lt_radNat, h.1.symm⟩)⟩
    obtain ⟨_, _, h2ν⟩ := htree y (T.coreGraph_isLink_of_isNoncritCross huy).right_mem hyY
    have hd := T.dist_le_cross_toY huy u .nil (by simp) trivial
    simp only [Walk.length_nil, Nat.zero_add, T.yWalk_length hyY] at hd
    have hlo := T.c_add_one_le_yIdx hyY
    have := T.yIdx_le_radNat hyY; have := T.sub_yIdx_le_rankY hyY
    have := radNat_le_dist_add_dist T.hG T.hpq u.1; have := mem_partX_iff.mp huX
    rw [partThreshold_def] at *; have := potential_of_mem_partX huX; have := T.treeExcess_def y
    refine ⟨T.yIdx y, T.treeExcess y, ⟨T.Q.getVert (T.yIdx y), T.qVertMem
        (T.qMinIdx_le_c_add_one.trans hlo) (T.yIdx_le_qMaxIdx huy)⟩,
      by omega, Or.inr hlo, T.yIdx_le_qMaxIdx huy, rfl, h2ν, ?_, ?_, ?_⟩ <;> omega
private lemma AlignedTrees.exists_exit_target_shallow (T : AlignedTrees G) (v : V(T.coreGraph))
    (hvY : v.1 ∈ partY G T.p T.q) (hav : G.dist T.p v.1 = critIdx G.diam (radNat G) + 1) :
    ∃ (lam : ℕ) (z : V(T.coreGraph)),
      T.qMinIdx ≤ lam ∧ (v.1 = T.Q.getVert (T.c + 1) ∨ lam ≤ T.c) ∧ lam ≤ T.c + 1 ∧
      z.1 = T.Q.getVert lam ∧ T.coreOrient.dist z v ≤ T.c + 1 - lam ∧
      (T.coreOrient.dist z v : ℤ) ≤
        potential G T.p T.q v.1 + 1 - (diamParity G.diam : ℤ) - (G.diam : ℤ) - (lam : ℤ) := by
  have := radNat_eq T.hG; have := coe_critIdx G.diam (radNat G) T.heven
  have := diamParity_eq_zero_or_one G.diam; have hc_eq : T.c = critIdx G.diam (radNat G) := rfl
  by_cases hon : ∃ j ≤ radNat G, T.Q.getVert j = v.1
  · obtain ⟨j, hj_le, hv_eq⟩ := hon
    have hjc : j = T.c + 1 := by
      have ha := (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hj_le)).1
      rw [hv_eq, hav] at ha; omega
    subst hjc; obtain ⟨_, _, _⟩ := T.qVert_partY_props v hj_le hv_eq hvY
    have := mem_partY_iff.mp hvY; rw [partThreshold_def] at *
    have h0 : T.coreOrient.dist v v = 0 := by simp
    exact ⟨T.c + 1, v, T.qMinIdx_le_c_add_one, Or.inl hv_eq.symm, le_rfl,
      hv_eq.symm, by simp, by omega⟩
  · obtain ⟨hadj_vx, hdp⟩ := geodesicParent_adj_and_dist T.hG
      (walkPredecessorOverride_spec T.hG (T.hQ.trans T.hpq.symm)) (v := v.1)
      (fun heq ↦ by simp [heq] at hav)
    set x := geodesicParent G T.hG T.p (walkPredecessorOverride T.Q) v.1
    change G.Adj v.1 x at hadj_vx; change G.dist T.p x + 1 = G.dist T.p v.1 at hdp
    have hxX : x ∈ partX G T.p T.q := by_contra fun hx_notX ↦ by
      have := critIdx_add_one_le_dist_of_mem_partY T.hG T.heven T.hpq (notMem_partX_iff.mp hx_notX)
      omega
    have hxv : T.IsNoncritCross x v.1 := ⟨hxX, hvY, hadj_vx.symm, fun hcr ↦
      (Sym2.eq_iff.mp hcr).elim (fun h ↦ hon ⟨T.c + 1, T.c_lt_radNat, h.2.symm⟩)
        (fun h ↦ hon ⟨T.c, T.c_lt_radNat.le, h.2.symm⟩)⟩
    have hd := T.dist_le_cross_fromX hxv v .nil (by simp) trivial
    simp only [Walk.length_nil, Nat.add_zero, T.xWalk_length hxX] at hd
    have hc := T.xIdx_le_c hxX; have := mem_partY_iff.mp hvY; rw [partThreshold_def] at *
    have := potential_of_mem_partY hvY
    refine ⟨T.xIdx x, ⟨T.Q.getVert (T.xIdx x), T.qVertMem (T.qMinIdx_le_xIdx hxv)
        (hc.trans T.c_le_qMaxIdx)⟩,
      T.qMinIdx_le_xIdx hxv, Or.inr hc, hc.trans (Nat.le_succ _), rfl, ?_, ?_⟩
    · exact hd.trans (by omega)
    · omega
private lemma AlignedTrees.coreOrient_dist_le_of_tree_bounds (T : AlignedTrees G)
    (hp : T.p ∈ G.center) {K B : ℕ} (htree : T.TreeBounded K B) (u v : V(T.coreGraph)) :
    (T.coreOrient.dist u v : ℤ) ≤
      potential G T.p T.q v.1 - potential G T.p T.q u.1 + (G.diam : ℤ) + (B : ℤ) + (K : ℤ) := by
  by_cases huQX : u.1 ∈ partX G T.p T.q ∧ ∃ i ≤ radNat G, T.Q.getVert i = u.1
  · by_cases hvQY : v.1 ∈ partY G T.p T.q ∧ ∃ j ≤ radNat G, T.Q.getVert j = v.1
    · obtain ⟨huX, i, hi_le, hu_eq⟩ := huQX; obtain ⟨hvY, j, hj_le, hv_eq⟩ := hvQY
      obtain ⟨hi_min, hi_c, _⟩ := T.qVert_partX_props u hi_le hu_eq huX
      obtain ⟨hj_lo, hj_max, _⟩ := T.qVert_partY_props v hj_le hv_eq hvY
      have hi_max := hi_c.trans T.c_le_qMaxIdx; have hj_min := T.qMinIdx_le_c_add_one.trans hj_lo
      obtain ⟨x_g, y_g, hg, hmax_g⟩ := T.exists_yIdx_eq_qMaxIdx; have := T.cross_props hp htree hg
      by_cases hlam_g_i : T.xIdx x_g ≤ i
      · have := T.dist_via_cross hg hlam_g_i hi_max hj_min (hmax_g.symm ▸ hj_max) hu_eq hv_eq; omega
      · obtain ⟨_, y_f, hf, hmin_f⟩ := T.exists_xIdx_eq_qMinIdx; have := T.cross_props hp htree hf
        by_cases hj_νf : j ≤ T.yIdx y_f
        · have := T.dist_via_cross hf (hmin_f ▸ hi_min) hi_max hj_min hj_νf hu_eq hv_eq; omega
        · have hνf_min := T.qMinIdx_le_c_add_one.trans (T.c_add_one_le_yIdx hf.2.1)
          have hνf_max := T.yIdx_le_qMaxIdx hf
          have hlamg_le : T.xIdx x_g ≤ T.yIdx y_f :=
            (T.xIdx_le_c hg.1).trans ((Nat.le_succ _).trans (T.c_add_one_le_yIdx hf.2.1))
          let zf : V(T.coreGraph) := ⟨T.Q.getVert (T.yIdx y_f), T.qVertMem hνf_min hνf_max⟩
          have hcr1 := T.dist_via_cross hf (hmin_f ▸ hi_min) hi_max hνf_min le_rfl hu_eq
            (v := zf) rfl
          have hcr2 := T.dist_via_cross hg hlamg_le hνf_max hj_min (hmax_g.symm ▸ hj_max)
            (u := zf) rfl hv_eq
          have := T.tri u zf v; rw [hmin_f] at hcr1; omega
    · obtain ⟨lam, zlam, hmin, hc, hzlam, hwv⟩ := T.exists_exit_general hp htree v hvQY
      have := T.dist_le_of_exit hp htree u v hmin hc zlam hzlam hwv; omega
  · obtain ⟨ν, zν, hlo, hhi, hzν, hfine, hcoarse⟩ := T.exists_entry_general hp htree u huQX
    exact T.dist_le_of_entry hp htree u v hlo hhi zν hzν hfine hcoarse
private lemma AlignedTrees.coreOrient_dist_of_source_shallow (T : AlignedTrees G)
    (hp : T.p ∈ G.center) {K B : ℕ} (htree : T.TreeBounded K B) {u : V(T.coreGraph)}
    (huX : u.1 ∈ partX G T.p T.q) (hbu : G.dist T.q u.1 = halfDiam G.diam + 1)
    (v : V(T.coreGraph)) : (T.coreOrient.dist u v : ℤ) ≤ potential G T.p T.q v.1 -
      potential G T.p T.q u.1 + (B : ℤ) + (K : ℤ) + (diamParity G.diam : ℤ) := by
  obtain ⟨ν, _, zν, _, hcase, hhi, hzν, _, _, hfine, hcoarse⟩ :=
    T.exists_entry_source_shallow htree u huX hbu
  rcases hcase with huc | hlo
  · have := T.qVert_partX_props u T.c_lt_radNat.le huc.symm huX
    by_cases hvQY : v.1 ∈ partY G T.p T.q ∧ ∃ j ≤ radNat G, T.Q.getVert j = v.1
    · obtain ⟨hvY, j, hj_le, hv_eq⟩ := hvQY
      obtain ⟨hj_lo, hj_max, _⟩ := T.qVert_partY_props v hj_le hv_eq hvY
      obtain ⟨_, _, hg, hmax_g⟩ := T.exists_yIdx_eq_qMaxIdx; have := T.cross_props hp htree hg
      have := T.dist_via_cross hg (T.xIdx_le_c hg.1) T.c_le_qMaxIdx
        (T.qMinIdx_le_c_add_one.trans hj_lo) (hmax_g.symm ▸ hj_max) huc.symm hv_eq; omega
    · obtain ⟨lam, zlam, hmin, hc, hzlam, hwv⟩ := T.exists_exit_general hp htree v hvQY
      have := T.tri u zlam v; have := T.dist_qRev hmin hc T.c_le_qMaxIdx huc.symm hzlam.symm; omega
  · have := T.dist_le_of_entry hp htree u v hlo hhi zν hzν hfine hcoarse; omega
private lemma AlignedTrees.coreOrient_dist_of_target_shallow (T : AlignedTrees G)
    (hp : T.p ∈ G.center) {K B : ℕ} (htree : T.TreeBounded K B) (u : V(T.coreGraph))
    {v : V(T.coreGraph)} (hvY : v.1 ∈ partY G T.p T.q)
    (hav : G.dist T.p v.1 = critIdx G.diam (radNat G) + 1) : (T.coreOrient.dist u v : ℤ) ≤
      potential G T.p T.q v.1 - potential G T.p T.q u.1 + (B : ℤ) + 1 -
        (diamParity G.diam : ℤ) := by
  have := diamParity_eq_zero_or_one G.diam
  obtain ⟨lam, zlam, hmin, hcase, _, hzlam, _, hwv_pot⟩ := T.exists_exit_target_shallow v hvY hav
  rcases hcase with hvc | hc
  · have := T.qVert_partY_props v T.c_lt_radNat hvc.symm hvY
    by_cases huQX : u.1 ∈ partX G T.p T.q ∧ ∃ i ≤ radNat G, T.Q.getVert i = u.1
    · obtain ⟨huX, i, hi_le, hu_eq⟩ := huQX
      obtain ⟨hi_min, hi_c, _⟩ := T.qVert_partX_props u hi_le hu_eq huX
      obtain ⟨_, _, hf, hmin_f⟩ := T.exists_xIdx_eq_qMinIdx; have := T.cross_props hp htree hf
      have := T.dist_via_cross hf (hmin_f ▸ hi_min) (hi_c.trans T.c_le_qMaxIdx)
        T.qMinIdx_le_c_add_one (T.c_add_one_le_yIdx hf.2.1) hu_eq hvc.symm; omega
    · obtain ⟨ν, zν, hlo, hhi, hzν, hfine, _⟩ := T.exists_entry_general hp htree u huQX
      have := T.tri u zν v; have := T.dist_qRev T.qMinIdx_le_c_add_one hlo hhi hzν.symm hvc.symm
      have : T.c + 1 ≤ ν := hlo; omega
  · have := T.dist_le_of_exit hp htree u v hmin hc zlam hzlam hwv_pot; omega
private lemma AlignedTrees.coreOrient_dist_of_both_shallow (T : AlignedTrees G) {K B : ℕ}
    (htree : T.TreeBounded K B) {u v : V(T.coreGraph)} (huX : u.1 ∈ partX G T.p T.q)
    (hbu : G.dist T.q u.1 = halfDiam G.diam + 1) (hvY : v.1 ∈ partY G T.p T.q)
    (hav : G.dist T.p v.1 = critIdx G.diam (radNat G) + 1)
    (hne : (u.1, v.1) ≠ (T.Q.getVert T.c, T.Q.getVert (T.c + 1))) :
    T.coreOrient.dist u v ≤ B + 1 := by
  have := T.two_mul_c_le_of_tree_bounds htree
  obtain ⟨ν, _, zν, hνc, huc_case, hν_max, hzν, _, _, _, _⟩ :=
    T.exists_entry_source_shallow htree u huX hbu
  obtain ⟨lam, zlam, hmin, hvc_case, _, hzlam, _, _⟩ := T.exists_exit_target_shallow v hvY hav
  have hlam_ν : lam ≤ ν := by
    rcases huc_case with hu | _ <;> rcases hvc_case with hv | _
    · exact (hne (Prod.ext hu hv)).elim
    all_goals omega
  have := T.dist_qRev hmin hlam_ν (hν_max.trans' le_rfl) hzν.symm hzlam.symm
  have := (T.tri u zν v).trans (Nat.add_le_add_left (T.tri zν zlam v) _); omega
private lemma AlignedTrees.coreOrient_dist_critPair (T : AlignedTrees G) (hp : T.p ∈ G.center)
    {K B : ℕ} (htree : T.TreeBounded K B) : T.coreOrient.dist
      ⟨T.Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
      ⟨T.Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤ G.diam + B - 1 := by
  obtain ⟨_, yf, hf⟩ := T.exists_isNoncritCross; have := T.cross_props hp htree hf
  have := T.dist_via_cross hf (T.xIdx_le_c hf.1) T.c_le_qMaxIdx T.qMinIdx_le_c_add_one
    (T.c_add_one_le_yIdx hf.2.1)
    (u := ⟨T.Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩)
    (v := ⟨T.Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩) rfl rfl
  have := T.hd; omega

end CoreOrientationRouting

section RebuiltTreeAndCore
variable {V : Type*} [Finite V] {G : SimpleGraph V}
private lemma two_le_halfDiam_add_diamParity_of_dist_xi (hG : G.Connected) {p ξ : V}
    (hp : p ∈ G.center) (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) :
    2 ≤ halfDiam G.diam + diamParity G.diam := by
  have := dist_le_radNat_of_mem_center hG hp ξ; have := radNat_eq hG
  rw [hξ_dist, rebuiltPrefixLen_def] at *; omega
/-- If `dist(p, ξ) = t + 2` for a center vertex `p`, then `1 ≤ G.diam`. -/
lemma one_le_diam_of_dist_xi (hG : G.Connected) {p ξ : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) : 1 ≤ G.diam := by
  have := two_le_halfDiam_add_diamParity_of_dist_xi hG hp hξ_dist
  have := eq_two_mul_halfDiam_add_diamParity G.diam; have := diamParity_eq_zero_or_one G.diam; omega
/-- Prefix length `P = t + 2` and branch length `ℓ = r + ε - 2` sum to `radNat G`. -/
lemma rebuiltPrefixLen_add_rebuiltBranchLen (hG : G.Connected) {p ξ : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) :
    rebuiltPrefixLen G.diam (radNat G) + rebuiltBranchLen G.diam = radNat G := by
  have := two_le_halfDiam_add_diamParity_of_dist_xi hG hp hξ_dist; have := radNat_eq hG
  simp only [rebuiltPrefixLen_def, rebuiltBranchLen_def]; omega
private lemma partThreshold_add_three_le_of_mem_or_att (hG : G.Connected) {p ξ : V}
    (hp : p ∈ G.center) (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) {U : Set V}
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    {v : V} (hv : v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) :
    partThreshold G.diam (radNat G) + 3 ≤ (G.dist p v : ℤ) - (rebuiltBDist G ξ v : ℤ) := by
  obtain ⟨R_ξv, hR_eq, _⟩ := hU_paths v hv; have := SimpleGraph.dist_le R_ξv
  have := two_le_halfDiam_add_diamParity_of_dist_xi hG hp hξ_dist
  have := diamParity_eq_zero_or_one G.diam
  rw [partThreshold_def, rebuiltBDist_def, rebuiltBranchLen_def]
  rw [rebuiltPrefixLen_def] at hR_eq; omega
private lemma notMem_U_of_cross (hG : G.Connected) {p ξ w : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hξw : G.dist ξ w ≤ rebuiltBranchLen G.diam) {U : Set V}
    (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam)
    {x y : V} (hx : x ∈ partX G p w) (hadj : G.Adj x y) : y ∉ U := fun hyU ↦ by
  have := partThreshold_add_three_le_of_mem_or_att hG hp hξ_dist hU_paths (Or.inl hyU)
  have := dist_le_rebuiltBDist hG hξw y; have := dist_triangle_adj hG (a := p) hadj
  have := dist_triangle_adj hG (a := w) hadj.symm; rw [mem_partX_iff] at hx; omega
/-- Concatenation `Q_pξ.append Q_ξw` has length `radNat G`. -/
lemma rebuiltConcat_length (hG : G.Connected) {p ξ w : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (Q_pξ : G.Walk p ξ) (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (Q_ξw : G.Walk ξ w) (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam) :
    (Q_pξ.append Q_ξw).length = radNat G := by
  rw [SimpleGraph.Walk.length_append, hQ_pξ_len, hQ_ξw_len,
    rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist]
private lemma dist_xi_getVert_concat (hG : G.Connected) {p ξ w : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) (hw_dist : G.dist p w = radNat G)
    (Q_pξ : G.Walk p ξ) (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (Q_ξw : G.Walk ξ w) (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam) {j : ℕ}
    (hjr : j ≤ radNat G) :
    (j ≤ rebuiltPrefixLen G.diam (radNat G) →
      G.dist ξ ((Q_pξ.append Q_ξw).getVert j) = rebuiltPrefixLen G.diam (radNat G) - j) ∧
    (rebuiltPrefixLen G.diam (radNat G) ≤ j →
      G.dist ξ ((Q_pξ.append Q_ξw).getVert j) = j - rebuiltPrefixLen G.diam (radNat G)) := by
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
  have hQ_xi := getVert_append_xi Q_ξw hQ_pξ_len; refine ⟨fun hjP ↦ ?_, fun hPj ↦ ?_⟩
  · simpa only [hQ_xi] using G.dist_comm.trans
      (dist_getVert_getVert_of_geodesic hG (hQ_len.trans hw_dist.symm) hjP (by omega))
  · simpa only [hQ_xi] using
      dist_getVert_getVert_of_geodesic hG (hQ_len.trans hw_dist.symm) hPj (hQ_len ▸ hjr)
private lemma getVert_mem_rebuiltZ (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p ξ w : V}
    (hp : p ∈ G.center) (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hw_dist : G.dist p w = radNat G) (Q_pξ : G.Walk p ξ)
    (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G)) (Q_ξw : G.Walk ξ w)
    (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam) {j : ℕ}
    (hjc : critIdx G.diam (radNat G) + 1 ≤ j) (hjr : j ≤ radNat G) :
    (Q_pξ.append Q_ξw).getVert j ∈ rebuiltZ G p ξ := by
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have ha := (dist_getVert_of_geodesic hG (hQ_len.trans hw_dist.symm) (hQ_len ▸ hjr)).1
  have := radNat_eq hG; have := coe_critIdx G.diam (radNat G) heven
  have := diamParity_eq_zero_or_one G.diam
  have := two_le_halfDiam_add_diamParity_of_dist_xi hG hp hξ_dist
  have hxi := dist_xi_getVert_concat hG hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hjr
  rw [mem_rebuiltZ_iff, ha, partThreshold_def, rebuiltBDist_def, rebuiltBranchLen_def]
  by_cases hjP : j ≤ rebuiltPrefixLen G.diam (radNat G)
  · have := hxi.1 hjP; rw [rebuiltPrefixLen_def] at *; omega
  · have := hxi.2 (by omega); rw [rebuiltPrefixLen_def] at *; omega
private lemma parentXi_adj_and_dist (hG : G.Connected) {p ξ w : V} (hp : p ∈ G.center)
    (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) (hw_dist : G.dist p w = radNat G)
    (Q_pξ : G.Walk p ξ) (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
    (Q_ξw : G.Walk ξ w) (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam) {v : V} (hv : v ≠ ξ) :
    let v' := geodesicParent G hG ξ
      (walkTwoBranchOverride (Q_pξ.append Q_ξw) (rebuiltPrefixLen G.diam (radNat G))) v
    G.Adj v v' ∧ G.dist ξ v' + 1 = G.dist ξ v := by
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
  have hQ_xi := getVert_append_xi Q_ξw hQ_pξ_len
  exact geodesicParent_adj_and_dist hG (fun a b hab ↦ by
    simpa [hQ_xi] using walkTwoBranchOverride_spec hG (hQ_len.trans hw_dist.symm)
      (by omega) a b hab) hv
/-- Concrete `AlignedTrees G` built along `Q = Q_pξ.append Q_ξw` with the rebuilt `Y`-tree. -/
@[expose] noncomputable def rebuiltAlignedTrees (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p ξ w : V}
    (hp : p ∈ G.center) (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G))
    (hw_dist : G.dist p w = radNat G) (Q_pξ : G.Walk p ξ)
    (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G)) (Q_ξw : G.Walk ξ w)
    (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam) : AlignedTrees G where
  p := p; q := w; hG := hG; hbridge := hbridge; hd := one_le_diam_of_dist_xi hG hp hξ_dist
  heven := heven; hpq := hw_dist; Q := Q_pξ.append Q_ξw
  hQ := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  parentX := geodesicParent G hG p (walkPredecessorOverride (Q_pξ.append Q_ξw))
  parentY := rebuiltParentY hG ξ (Q_pξ.append Q_ξw); rankY := rebuiltRankY hG ξ (Q_pξ.append Q_ξw)
  parentX_step := fun x hx hne ↦ by
    have hQ_geod := (rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).trans
      hw_dist.symm
    obtain ⟨hadj, hdp⟩ :=
      geodesicParent_adj_and_dist hG (walkPredecessorOverride_spec hG hQ_geod) hne
    have := dist_triangle_adj hG (a := w) hadj.symm; rw [mem_partX_iff] at hx ⊢
    exact ⟨hadj, hdp, by omega⟩
  parentX_getVert := fun i hi ↦ by
    have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    have := critIdx_lt_radNat hG heven
    obtain ⟨hne, hover⟩ :=
      walkPredecessorOverride_getVert_succ (hQ_len.trans hw_dist.symm) (i := i) (by omega)
    exact geodesicParent_eq_of_some hG hne hover
  rankY_q := by
    have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    have hw_get : (Q_pξ.append Q_ξw).getVert (radNat G) = w := by
      rw [← hQ_len, SimpleGraph.Walk.getVert_length]
    simpa [hw_get] using rebuiltRankY_getVert hG ξ hQ_len (hQ_len.trans hw_dist.symm) le_rfl
  parentY_step := fun y hy hne ↦ by
    classical
    set Q := Q_pξ.append Q_ξw
    have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    have hQ_geod := hQ_len.trans hw_dist.symm
    have hξw_le : G.dist ξ w ≤ rebuiltBranchLen G.diam :=
      (SimpleGraph.dist_le Q_ξw).trans_eq hQ_ξw_len
    by_cases hyQ : y ∈ Q.support
    · set i := Q.support.idxOf y; have := List.idxOf_lt_length_of_mem hyQ
      have := Q.length_support ▸ congrArg (· + 1) hQ_len; have hi_le : i ≤ radNat G := by omega
      have hy_eq := Q.getVert_support_idxOf hyQ
      have hi_lt : i < radNat G := lt_of_le_of_ne hi_le fun heq ↦ hne <| by
        have hlen := congrArg Q.getVert heq; rw [← hQ_len, SimpleGraph.Walk.getVert_length] at hlen
        exact hy_eq.symm.trans hlen
      have hic := (getVert_mem_partY_iff hG heven hw_dist hQ_len hi_le).mp (hy_eq ▸ hy)
      rw [show rebuiltParentY hG ξ Q y = Q.getVert (i + 1) by simp [rebuiltParentY, hyQ, hne, i]]
      have hrk_y := hy_eq ▸ rebuiltRankY_getVert hG ξ hQ_len hQ_geod hi_le
      have hrk_1 := rebuiltRankY_getVert hG ξ hQ_len hQ_geod (i := i + 1) hi_lt
      exact ⟨hy_eq ▸ Q.adj_getVert_succ (hQ_len ▸ hi_lt), by rw [hrk_y, hrk_1]; omega,
        (getVert_mem_partY_iff hG heven hw_dist hQ_len hi_lt).mpr (by omega)⟩
    · by_cases hyZ : y ∈ rebuiltZ G p ξ
      · have hy_ne_xi : y ≠ ξ := fun h ↦
          hyQ (h ▸ getVert_append_xi Q_ξw hQ_pξ_len ▸ Q.getVert_mem_support _)
        set y' :=
          geodesicParent G hG ξ (walkTwoBranchOverride Q (rebuiltPrefixLen G.diam (radNat G))) y
        rw [show rebuiltParentY hG ξ Q y = y' by simp [rebuiltParentY, hyQ, hyZ, y']]
        obtain ⟨hadj, hd_eq⟩ :=
          parentXi_adj_and_dist hG hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hy_ne_xi
        change G.Adj y y' at hadj; change G.dist ξ y' + 1 = G.dist ξ y at hd_eq
        have := dist_triangle_adj hG (a := p) hadj.symm
        have hy'Z : y' ∈ rebuiltZ G p ξ := by
          rw [mem_rebuiltZ_iff, rebuiltBDist_def] at hyZ ⊢; omega
        have hrk : ∀ {u} (hu : u ∈ rebuiltZ G p ξ),
            rebuiltRankY hG ξ Q u = rebuiltRankZAux hG ξ Q (G.dist ξ u) u := fun hu ↦ by
          rw [rebuiltRankY]
          cases G.dist w _ <;> simp only [rebuiltRankWAux] <;>
            exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr hu)).elim
        have hstep : rebuiltRankZAux hG ξ Q (G.dist ξ y) y =
            rebuiltRankZAux hG ξ Q (G.dist ξ y') y' + 1 := by
          rw [← hd_eq]; simp only [rebuiltRankZAux]; exact ite_eq_right_iff.mpr fun h ↦ (hyQ h).elim
        exact ⟨hadj, by rw [hrk hyZ, hrk hy'Z, hstep], rebuiltZ_subset_partY hG hξw_le hy'Z⟩
      · set y' := geodesicParent G hG w (walkTwoBranchOverride Q (radNat G)) y
        rw [show rebuiltParentY hG ξ Q y = y' by simp [rebuiltParentY, hyQ, hyZ, y']]
        obtain ⟨hadj, hd_eq⟩ := parentW_adj_and_dist hG hw_dist hQ_len hne
        change G.Adj y y' at hadj; change G.dist w y' + 1 = G.dist w y at hd_eq
        have := dist_triangle_adj hG (a := p) hadj.symm
        have hy'Y : y' ∈ partY G p w := by rw [mem_partY_iff] at hy ⊢; omega
        have hrk_step : rebuiltRankY hG ξ Q y = rebuiltRankY hG ξ Q y' + 1 := by
          rw [rebuiltRankY, ← hd_eq]; simp only [rebuiltRankWAux]
          exact ite_eq_right_iff.mpr fun h ↦ (h.elim hyQ hyZ).elim
        exact ⟨hadj, by omega, hy'Y⟩
  parentY_getVert := fun i _ hi_lt ↦ by
    classical
    have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    have hQ_geod := hQ_len.trans hw_dist.symm
    have hidx := idxOf_getVert_of_geodesic hQ_geod (hQ_len ▸ hi_lt.le)
    have hne : (Q_pξ.append Q_ξw).getVert i ≠ w := fun heq ↦ by
      have hlen := idxOf_getVert_of_geodesic hQ_geod le_rfl
      rw [SimpleGraph.Walk.getVert_length, hQ_len] at hlen; rw [heq, hlen] at hidx; omega
    simp [rebuiltParentY, (Q_pξ.append Q_ξw).getVert_mem_support i, hne, hidx]
  rankY_getVert := fun i _ hi_le ↦ by
    have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    exact rebuiltRankY_getVert hG ξ hQ_len (hQ_len.trans hw_dist.symm) hi_le
section WithRebuiltTrees
variable (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
  (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
  {p ξ w : V} (hp : p ∈ G.center)
  (hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G)) (hw_dist : G.dist p w = radNat G)
  (Q_pξ : G.Walk p ξ) (hQ_pξ_len : Q_pξ.length = rebuiltPrefixLen G.diam (radNat G))
  (Q_ξw : G.Walk ξ w) (hQ_ξw_len : Q_ξw.length = rebuiltBranchLen G.diam)
@[simp] lemma rebuiltAlignedTrees_p : (rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).p = p := rfl
@[simp] lemma rebuiltAlignedTrees_q : (rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).q = w := rfl
@[simp] lemma rebuiltAlignedTrees_Q : (rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).Q = Q_pξ.append Q_ξw := rfl
private lemma rankY_add_two_mul_max_eq_rebuiltBDist {z : V} (hzZ : z ∈ rebuiltZ G p ξ) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    (T.rankY z : ℤ) + 2 * max ((T.yIdx z : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 =
      (rebuiltBDist G ξ z : ℤ) := by
  set T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  set Q := Q_pξ.append Q_ξw; have hsum := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have hP_le : rebuiltPrefixLen G.diam (radNat G) ≤ radNat G := by omega
  have hQ_xi := getVert_append_xi Q_ξw hQ_pξ_len
  have hξw_le : G.dist ξ w ≤ rebuiltBranchLen G.diam :=
    (SimpleGraph.dist_le Q_ξw).trans_eq hQ_ξw_len
  suffices ∀ k u, G.dist ξ u = k → u ∈ rebuiltZ G p ξ →
      (T.rankY u : ℤ) + 2 * max ((T.yIdx u : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 =
        (rebuiltBDist G ξ u : ℤ) from this _ z rfl hzZ
  intro k; induction k with
  | zero =>
    intro u hk huZ; have hu_eq : u = ξ := (hG.dist_eq_zero_iff.mp hk).symm
    have huY : Q.getVert (rebuiltPrefixLen G.diam (radNat G)) ∈ partY G p w :=
      hQ_xi ▸ hu_eq ▸ rebuiltZ_subset_partY hG hξw_le huZ
    have hc_le := (getVert_mem_partY_iff hG heven hw_dist hQ_len hP_le).mp huY
    have hidx : T.yIdx ξ = rebuiltPrefixLen G.diam (radNat G) := by
      simpa [T, Q, hQ_xi] using T.yIdx_getVert hP_le
    have hrk : T.rankY ξ = radNat G - rebuiltPrefixLen G.diam (radNat G) := by
      simpa [T, Q, hQ_xi] using T.rankY_getVert _ hc_le hP_le
    rw [hu_eq, hidx, hrk, rebuiltBDist_def, G.dist_self]; omega
  | succ k ih =>
    intro u hk huZ
    by_cases huQ : ∃ m ≤ radNat G, Q.getVert m = u
    · obtain ⟨m, hm_le, rfl⟩ := huQ
      have hc_le := (getVert_mem_partY_iff hG heven hw_dist hQ_len hm_le).mp
        (rebuiltZ_subset_partY hG hξw_le huZ)
      have hidx_m : T.yIdx (Q.getVert m) = m := T.yIdx_getVert hm_le
      have hrk_m : T.rankY (Q.getVert m) = radNat G - m := T.rankY_getVert m hc_le hm_le
      have hxi := dist_xi_getVert_concat hG hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hm_le
      rw [hidx_m, hrk_m, rebuiltBDist_def]
      by_cases hmP : m ≤ rebuiltPrefixLen G.diam (radNat G)
      · rw [max_eq_right (by omega), hxi.1 hmP]; omega
      · rw [max_eq_left (by omega), hxi.2 (by omega)]; omega
    · have huQ' : ¬ ∃ m ≤ radNat G, T.Q.getVert m = u := huQ
      have hu_not_sup : u ∉ Q.support := fun hm ↦ huQ' ((T.mem_support_Q_iff u).mp hm)
      have hu_ne_xi : u ≠ ξ := fun h ↦ hu_not_sup (h ▸ hQ_xi ▸ Q.getVert_mem_support _)
      have hu_ne_w : u ≠ w := fun h ↦ hu_not_sup (h ▸ Q.end_mem_support)
      have huY := rebuiltZ_subset_partY hG hξw_le huZ
      set u' :=
        geodesicParent G hG ξ (walkTwoBranchOverride Q (rebuiltPrefixLen G.diam (radNat G))) u
      have hpar_eq : T.parentY u = u' := by
        change rebuiltParentY hG ξ Q u = u'; simp [rebuiltParentY, hu_not_sup, huZ, u']
      obtain ⟨hadj, hd_eq⟩ :=
        parentXi_adj_and_dist hG hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hu_ne_xi
      change G.Adj u u' at hadj; change G.dist ξ u' + 1 = G.dist ξ u at hd_eq
      have := dist_triangle_adj hG (a := p) hadj.symm
      have hu'Z : u' ∈ rebuiltZ G p ξ := by rw [mem_rebuiltZ_iff, rebuiltBDist_def] at huZ ⊢; omega
      have := hpar_eq ▸ T.yIdx_parentY huY huQ'
      have := hpar_eq ▸ (T.parentY_step u huY hu_ne_w).2.1
      have hstep := ih u' (by omega) hu'Z; rw [rebuiltBDist_def] at hstep ⊢; omega
section WithFarthestExtraction
variable {U : Set V} (hwU : w ∈ U) (hξw_dist : G.dist ξ w = rebuiltBranchLen G.diam)
  (hU_paths : ∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
    rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
      R_ξv.length ≤ rebuiltBranchLen G.diam)
  {K : ℕ}
  (hfar : ∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ → ∀ R_we : G.Walk w e, R_we.IsPath →
    (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) → 2 * rebuiltBranchLen G.diam - K ≤ R_we.length)
include hwU hξw_dist hU_paths hfar
private lemma treeExcess_add_two_mul_max_le_of_notMem {y : V} (hyY : y ∈ partY G p w)
    (hyU : y ∉ U) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    (T.treeExcess y : ℤ) +
      2 * max ((T.yIdx y : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 ≤ (K : ℤ) := by
  set T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  set Q := Q_pξ.append Q_ξw; have hT_q : T.q = w := rfl
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  suffices ∀ k u, G.dist w u = k → u ∈ partY G p w → u ∉ U →
      (T.treeExcess u : ℤ) +
        2 * max ((T.yIdx u : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 ≤ (K : ℤ) from
    this _ y rfl hyY hyU
  intro k; induction k with
  | zero => intro u hk _ huU; exact (huU ((hG.dist_eq_zero_iff.mp hk) ▸ hwU)).elim
  | succ k ih =>
    intro u hk huY huU; rw [AlignedTrees.treeExcess_def, hT_q]
    by_cases huZ : u ∈ rebuiltZ G p ξ
    · have heq : (T.rankY u : ℤ) +
          2 * max ((T.yIdx u : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 =
          (rebuiltBDist G ξ u : ℤ) := rankY_add_two_mul_max_eq_rebuiltBDist hG hbridge heven hp
        hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len huZ
      have := hT_q ▸ T.dist_le_rankY_of_mem_partY huY; have := dist_le_rebuiltBDist hG hξw_dist.le u
      have := rebuiltBDist_sub_dist_le_of_notMem hG hwU hξw_dist hU_paths hfar huU; omega
    · have huQ : ¬ ∃ m ≤ radNat G, T.Q.getVert m = u := by
        rintro ⟨m, hm_le, rfl⟩
        exact huZ (getVert_mem_rebuiltZ hG heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
          ((getVert_mem_partY_iff hG heven hw_dist hQ_len hm_le).mp huY) hm_le)
      have hu_not_sup : u ∉ Q.support := fun hm ↦ huQ ((T.mem_support_Q_iff u).mp hm)
      have hu_ne_w : u ≠ w := fun h ↦ huU (h ▸ hwU)
      set u' := geodesicParent G hG w (walkTwoBranchOverride Q (radNat G)) u
      have hpar_eq : T.parentY u = u' := by
        change rebuiltParentY hG ξ Q u = u'; simp [rebuiltParentY, hu_not_sup, huZ, u']
      obtain ⟨hadj, hd_eq⟩ := parentW_adj_and_dist hG hw_dist hQ_len hu_ne_w
      change G.Adj u u' at hadj; change G.dist w u' + 1 = G.dist w u at hd_eq
      have hu'U : u' ∉ U := fun hU' ↦ by
        have := partThreshold_add_three_le_of_mem_or_att hG hp hξ_dist hU_paths
          (Or.inr ⟨huU, u', hU', hadj.symm⟩)
        rw [mem_rebuiltZ_iff] at huZ; omega
      obtain ⟨_, hrk, hu'Y⟩ := T.parentY_step u huY hu_ne_w; rw [hpar_eq] at hrk hu'Y
      have := hpar_eq ▸ T.yIdx_parentY huY huQ; have := hT_q ▸ T.dist_le_rankY_of_mem_partY huY
      have := hT_q ▸ T.dist_le_rankY_of_mem_partY hu'Y; have hstep := ih u' (by omega) hu'Y hu'U
      rw [AlignedTrees.treeExcess_def, hT_q] at hstep; omega
/-- Tree-excess and `Q`-arrival bounds (`0 ≤ η(v) ≤ K` and `2ν(v) + η(v) ≤ 2P + K`) on every
retained `Y` vertex of the rebuilt central subgraph. -/
theorem rebuiltCore_tree_bounds {v : V}
    (hvH : v ∈ V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
      Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)) (hvY : v ∈ partY G p w) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    G.dist w v ≤ T.rankY v ∧ T.treeExcess v ≤ K ∧
      2 * T.yIdx v + T.treeExcess v ≤ 2 * rebuiltPrefixLen G.diam (radNat G) + K := by
  set T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have hQ_len := rebuiltConcat_length hG hp hξ_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  have hcross : ∀ {x y : V}, T.IsNoncritCross x y → T.treeExcess y ≤ K ∧
      2 * T.yIdx y + T.treeExcess y ≤ 2 * rebuiltPrefixLen G.diam (radNat G) + K :=
    fun {_ y} hxy ↦ by
      have hbd : (T.treeExcess y : ℤ) +
          2 * max ((T.yIdx y : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0 ≤ (K : ℤ) :=
        treeExcess_add_two_mul_max_le_of_notMem hG hbridge heven hp hξ_dist hw_dist
          Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar hxy.2.1
          (notMem_U_of_cross hG hp hξ_dist hξw_dist.le hU_paths hxy.1 hxy.2.2.1)
      have := le_max_right ((T.yIdx y : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0
      have := le_max_left ((T.yIdx y : ℤ) - (rebuiltPrefixLen G.diam (radNat G) : ℤ)) 0
      exact ⟨by omega, by omega⟩
  refine ⟨T.dist_le_rankY_of_mem_partY hvY, ?_⟩
  by_cases hon : ∃ j ≤ radNat G, T.Q.getVert j = v
  · obtain ⟨j, hj_le, rfl⟩ := hon
    have hjc := (getVert_mem_partY_iff hG heven hw_dist hQ_len hj_le).mp hvY
    have hj_max := ((T.getVert_mem_coreGraph_iff hj_le).mp hvH).2
    have hbw : G.dist w (T.Q.getVert j) = radNat G - j := by
      have hb := (dist_getVert_of_geodesic hG (hQ_len.trans hw_dist.symm) (hQ_len ▸ hj_le)).2
      rwa [hQ_len] at hb
    have hexc : T.treeExcess (T.Q.getVert j) = 0 := by
      change T.rankY (T.Q.getVert j) - G.dist w (T.Q.getVert j) = 0
      rw [T.rankY_getVert j hjc hj_le, hbw, Nat.sub_self]
    obtain ⟨_, y₀, hxy₀, _⟩ := T.exists_yIdx_eq_qMaxIdx
    obtain ⟨_, _⟩ := hcross hxy₀; rw [T.yIdx_getVert hj_le, hexc]; omega
  · obtain ⟨_, y, hxy, hv_sup⟩ := T.exists_mem_yWalk_of_mem_coreGraph hvH hvY hon
    obtain ⟨_, _⟩ := T.yWalk_edges_subset_of_mem_support hxy.2.1 hvY hv_sup
    have := T.treeExcess_le_of_mem_yWalk hxy.2.1 hv_sup; obtain ⟨h1, _⟩ := hcross hxy
    exact ⟨this.trans h1, by omega⟩
private lemma rebuiltCore_treeBounded : (rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).TreeBounded K (2 * rebuiltPrefixLen G.diam (radNat G) + K) :=
  fun _ hvH hvY ↦ rebuiltCore_tree_bounds hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar hvH hvY
/-- Complete structural summary of the rebuilt central subgraph and its strong orientation. -/
theorem rebuilt_core :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    T.coreGraph ≤ Graph.ofSimpleGraph G ∧ T.coreGraph.Connected ∧ (∀ e, ¬ T.coreGraph.IsBridge e) ∧
      (∀ x ∈ partX G p w, ∀ y ∈ partY G p w, G.Adj x y → T.coreGraph.IsLink s(x, y) x y) ∧
      @Quiver.IsStronglyConnected V(T.coreGraph) ⟨T.coreOrient.Hom⟩ ∧
      (∀ v ∈ V(T.coreGraph), v ∈ partY G p w →
        G.dist w v ≤ T.rankY v ∧ T.treeExcess v ≤ K ∧
          2 * T.yIdx v + T.treeExcess v ≤ 2 * rebuiltPrefixLen G.diam (radNat G) + K) :=
  let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
  ⟨T.coreGraph_le, T.coreGraph_connected, T.coreGraph_bridgeless,
    fun _ hx _ hy hadj ↦ T.coreGraph_isLink_of_cross hx hy hadj, T.coreOrient_stronglyConnected,
    rebuiltCore_treeBounded hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
      hwU hξw_dist hU_paths hfar⟩
/-- General directed distance upper bound `dist(u, v) ≤ φ(v) - φ(u) + d + T + K`. -/
theorem rebuiltCore_dist_le (u v : V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    (T.coreOrient.dist u v : ℤ) ≤ potential G p w v.1 - potential G p w u.1 + (G.diam : ℤ) +
      (2 * rebuiltPrefixLen G.diam (radNat G) + K : ℤ) + (K : ℤ) :=
  AlignedTrees.coreOrient_dist_le_of_tree_bounds _ hp (rebuiltCore_treeBounded hG hbridge heven hp
    hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar) u v
/-- Shallow-source directed distance bound `dist(u, v) ≤ φ(v) - φ(u) + T + K + ε`. -/
theorem rebuiltCore_dist_of_source_shallow {u : V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist
    hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)} (huX : u.1 ∈ partX G p w)
    (hbu : G.dist w u.1 = halfDiam G.diam + 1) (v : V((rebuiltAlignedTrees hG hbridge heven hp
      hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    (T.coreOrient.dist u v : ℤ) ≤ potential G p w v.1 - potential G p w u.1 +
      (2 * rebuiltPrefixLen G.diam (radNat G) + K : ℤ) + (K : ℤ) + (diamParity G.diam : ℤ) :=
  AlignedTrees.coreOrient_dist_of_source_shallow _ hp (rebuiltCore_treeBounded hG hbridge heven hp
    hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar) huX hbu v
/-- Shallow-target directed distance bound `dist(u, v) ≤ φ(v) - φ(u) + T + 1 - ε`. -/
theorem rebuiltCore_dist_of_target_shallow (u : V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist
    hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)) {v : V((rebuiltAlignedTrees hG hbridge heven
      hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)} (hvY : v.1 ∈ partY G p w)
    (hav : G.dist p v.1 = critIdx G.diam (radNat G) + 1) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    (T.coreOrient.dist u v : ℤ) ≤ potential G p w v.1 - potential G p w u.1 +
      (2 * rebuiltPrefixLen G.diam (radNat G) + K : ℤ) + 1 - (diamParity G.diam : ℤ) :=
  AlignedTrees.coreOrient_dist_of_target_shallow _ hp (rebuiltCore_treeBounded hG hbridge heven hp
    hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar) u hvY hav
/-- Double-shallow directed distance bound `dist(u, v) ≤ T + 1` excluding `(Q_c, Q_{c+1})`. -/
theorem rebuiltCore_dist_of_both_shallow {u v : V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist
    hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len).coreGraph)} (huX : u.1 ∈ partX G p w)
    (hbu : G.dist w u.1 = halfDiam G.diam + 1) (hvY : v.1 ∈ partY G p w)
    (hav : G.dist p v.1 = critIdx G.diam (radNat G) + 1)
    (hne : (u.1, v.1) ≠ ((Q_pξ.append Q_ξw).getVert (critIdx G.diam (radNat G)),
      (Q_pξ.append Q_ξw).getVert (critIdx G.diam (radNat G) + 1))) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    T.coreOrient.dist u v ≤ 2 * rebuiltPrefixLen G.diam (radNat G) + K + 1 :=
  AlignedTrees.coreOrient_dist_of_both_shallow _ (rebuiltCore_treeBounded hG hbridge heven hp
    hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar) huX hbu hvY hav hne
/-- Exceptional critical-pair directed distance bound `dist(Q_c, Q_{c+1}) ≤ d + T - 1`. -/
theorem rebuiltCore_dist_critPair :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    T.coreOrient.dist ⟨T.Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
      ⟨T.Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
      G.diam + (2 * rebuiltPrefixLen G.diam (radNat G) + K) - 1 :=
  AlignedTrees.coreOrient_dist_critPair _ hp (rebuiltCore_treeBounded hG hbridge heven hp hξ_dist
    hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar)
/-- Odd-diameter double-shallow bound `dist(u, v) ≤ T + 1` excluding `(Q_t, Q_{t+1})`. -/
theorem rebuiltCore_dist_of_odd_both_shallow (hodd : diamParity G.diam = 1)
    {u v : V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw
      hQ_ξw_len).coreGraph)} (huX : u.1 ∈ partX G p w) (hbu : G.dist w u.1 = halfDiam G.diam + 1)
    (hvY : v.1 ∈ partY G p w) (hav : G.dist p v.1 = critIdx G.diam (radNat G) + 1)
    (hne : (u.1, v.1) ≠ ((Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G)),
      (Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G) + 1))) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    T.coreOrient.dist u v ≤ 2 * rebuiltPrefixLen G.diam (radNat G) + K + 1 := by
  have hc_eq : critIdx G.diam (radNat G) = excessRad G.diam (radNat G) := by
    rw [critIdx_def, hodd]; omega
  refine rebuiltCore_dist_of_both_shallow hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len
    Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar huX hbu hvY hav ?_
  rwa [hc_eq]
/-- Odd-diameter critical-pair directed distance bound `dist(Q_t, Q_{t+1}) ≤ d + T - 1`. -/
theorem rebuiltCore_dist_of_odd_critPair (hodd : diamParity G.diam = 1)
    (ht0 : (Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G)) ∈
      V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw
        hQ_ξw_len).coreGraph))
    (ht1 : (Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G) + 1) ∈
      V((rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw
        hQ_ξw_len).coreGraph)) :
    let T := rebuiltAlignedTrees hG hbridge heven hp hξ_dist hw_dist Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len
    T.coreOrient.dist ⟨(Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G)), ht0⟩
      ⟨(Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G) + 1), ht1⟩ ≤
      G.diam + (2 * rebuiltPrefixLen G.diam (radNat G) + K) - 1 := by
  intro T; have hc_eq : T.c = excessRad G.diam (radNat G) := by
    rw [AlignedTrees.c_def, critIdx_def, hodd]; omega
  have hu_eq : (⟨(Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G)), ht0⟩ :
      V(T.coreGraph)) = ⟨T.Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩ :=
    Subtype.ext (congrArg T.Q.getVert hc_eq.symm)
  have hv_eq : (⟨(Q_pξ.append Q_ξw).getVert (excessRad G.diam (radNat G) + 1), ht1⟩ :
      V(T.coreGraph)) = ⟨T.Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ :=
    Subtype.ext (congrArg T.Q.getVert (by omega))
  rw [hu_eq, hv_eq]; exact rebuiltCore_dist_critPair hG hbridge heven hp hξ_dist hw_dist
    Q_pξ hQ_pξ_len Q_ξw hQ_ξw_len hwU hξw_dist hU_paths hfar
end WithFarthestExtraction
end WithRebuiltTrees
end RebuiltTreeAndCore
end Papers.arxiv_2610_09648

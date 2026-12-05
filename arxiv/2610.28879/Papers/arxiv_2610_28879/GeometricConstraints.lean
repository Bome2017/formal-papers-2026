module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Jesse van Rhijn, Marc Uetz,
   Wick Wijnholds, "Physics-Informed Mixed Integer Programming Methods for Optimal Patch
   Antennas", arXiv:2610.28879v1, https://arxiv.org/abs/2610.28879v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2610_28879.Defs

/-!
# Geometric Mesh Connectivity, Point-Connection, Symmetry, and Degree Constraints

This module formalizes Section 4.1 (Geometric Constraints) and the geometric design constraints of
Section 5.1 of Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick Wijnholds,
*Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.TriangleMesh.dualGraph`, `TriangleMesh.incidentTriangles`,
  `TriangleMesh.vertexDegree`, `TriangleMesh.vertexStar`, `TriangleMesh.IsPointConnection`:
  edge-adjacency dual graph `G_ℳ`, vertex incident star and degree `d_ℳ(v)`, and point-connection
  predicate, together with `isPointConnection_iff_two_le_card_connectedComponents`,
  `not_exists_isPointConnection_iff`, and `not_isPointConnection_iff_connected_of_nonempty`.
* `Papers.arxiv_2610_28879.SubmeshFlowValid`, `exists_submeshFlowValid_iff_connected`:
  single-commodity linear network flow formulation on `G_ℳ` and exact equivalence with dual-graph
  connectivity of the selected submesh.
* `Papers.arxiv_2610_28879.VertexStarFlowValid`,
  `exists_vertexStarFlowValid_iff_not_isPointConnection`,
  `card_vertexStarEdges_le_two_mul_vertexDegree`: local linear single-commodity flow formulation
  on induced vertex stars excluding point connections using `O(d_ℳ(v))` variables and constraints
  per mesh vertex `v`.
* `Papers.arxiv_2610_28879.IsSymmetricSelector`, `HasMinDualDegreeTwo`,
  `hasMinDualDegreeTwo_iff_card_active_neighbors`: reflection-symmetry invariance and minimum
  dual-degree-two linear constraints excluding single-triangle sharp edges.
* `Papers.arxiv_2610_28879.fig2StarMesh`, `fig2BadSelector`, `fig2GoodSelector`,
  `fig2FullSelector`, `fig2ReflectX`: concrete 4-triangle square star mesh benchmarks from
  Figure 2 verifying point-connection detection, exclusion, reflection symmetry, and minimum
  dual degree 2.

## Source correspondence

* Section 4.1 (`\label{sec: geometric constraints}`, `\label{fig: bad mesh}`):
  `TriangleMesh.dualGraph`, `SubmeshFlowValid`, `exists_submeshFlowValid_iff_connected`,
  `TriangleMesh.vertexStar`, `TriangleMesh.IsPointConnection`,
  `isPointConnection_iff_two_le_card_connectedComponents`, `not_exists_isPointConnection_iff`,
  `not_isPointConnection_iff_connected_of_nonempty`, `VertexStarFlowValid`,
  `exists_vertexStarFlowValid_iff_not_isPointConnection`,
  `card_vertexStarEdges_le_two_mul_vertexDegree`, `fig2StarMesh`,
  `fig2StarMesh_bad_isPointConnection`, `fig2StarMesh_good_no_pointConnection`,
  `fig2StarMesh_full_no_pointConnection`.
* Section 5.1 (`\label{section: patch}`, `main.tex` lines 1536–1545, Geometric constraints):
  `IsSymmetricSelector`, `HasMinDualDegreeTwo`, `hasMinDualDegreeTwo_iff_card_active_neighbors`,
  `fig2StarMesh_full_minDualDegreeTwo`, `fig2StarMesh_good_not_minDualDegreeTwo`,
  `fig2StarMesh_full_symmetric`, `fig2StarMesh_bad_symmetric`, `fig2StarMesh_good_not_symmetric`.
-/

public section

namespace Papers.arxiv_2610_28879

/-! ### Section 4.1: Dual Mesh Graph, Vertex Stars, and Point Connections -/

namespace TriangleMesh

variable {V : Type*} [DecidableEq V]

/-- Dual edge-adjacency graph `G_ℳ` on the triangles of `M`, where two distinct triangles are
adjacent precisely when they share an edge (two vertices). -/
def dualGraph (M : TriangleMesh V) : SimpleGraph M.triangles where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ((t₁ : Finset V) ∩ (t₂ : Finset V)).card = 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma dualGraph_adj (M : TriangleMesh V) (t₁ t₂ : M.triangles) :
    M.dualGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ ((t₁ : Finset V) ∩ (t₂ : Finset V)).card = 2 := by
  rfl

instance instDecidableRelDualGraphAdj (M : TriangleMesh V) : DecidableRel M.dualGraph.Adj :=
  fun t₁ t₂ ↦ decidable_of_iff' _ (M.dualGraph_adj t₁ t₂)

/-- Finite set of mesh triangles incident to a vertex `v`. -/
def incidentTriangles (M : TriangleMesh V) (v : V) : Finset M.triangles :=
  Finset.univ.filter fun t : M.triangles ↦ v ∈ (t : Finset V)

@[simp]
lemma mem_incidentTriangles_iff (M : TriangleMesh V) (v : V) (t : M.triangles) :
    t ∈ M.incidentTriangles v ↔ v ∈ (t : Finset V) := by
  simp [incidentTriangles]

/-- Vertex triangle-incidence degree `d_ℳ(v)` in mesh `M`. -/
def vertexDegree (M : TriangleMesh V) (v : V) : ℕ :=
  (M.incidentTriangles v).card

lemma vertexDegree_def (M : TriangleMesh V) (v : V) :
    M.vertexDegree v = (M.incidentTriangles v).card := by
  rfl

/-- Active triangle star around vertex `v`, consisting of selected triangles (`x t = 1`) that
contain `v`. -/
def vertexStar (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) : Set M.triangles :=
  {t | x t = 1 ∧ v ∈ (t : Finset V)}

lemma vertexStar_def (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) :
    M.vertexStar x v = {t | x t = 1 ∧ v ∈ (t : Finset V)} := by
  rfl

@[simp]
lemma mem_vertexStar_iff (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) (t : M.triangles) :
    t ∈ M.vertexStar x v ↔ x t = 1 ∧ v ∈ (t : Finset V) := by
  rfl

/-- A vertex `v` is a point connection for selector `x` when the dual subgraph induced by the
selected triangles incident to `v` is not preconnected. -/
def IsPointConnection (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) : Prop :=
  ¬ (M.dualGraph.induce (M.vertexStar x v)).Preconnected

lemma isPointConnection_iff (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) :
    M.IsPointConnection x v ↔ ¬ (M.dualGraph.induce (M.vertexStar x v)).Preconnected := by
  rfl

end TriangleMesh

/-- A vertex `v` is a point connection if and only if the dual subgraph induced by its active
vertex star has at least two connected components. -/
theorem isPointConnection_iff_two_le_card_connectedComponents {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) :
    M.IsPointConnection x v ↔
      2 ≤ Nat.card (M.dualGraph.induce (M.vertexStar x v)).ConnectedComponent := by
  let G' := M.dualGraph.induce (M.vertexStar x v)
  have hSub : G'.Preconnected ↔ Subsingleton G'.ConnectedComponent := by
    refine ⟨fun hPre ↦ ⟨fun c₁ c₂ ↦ ?_⟩,
      fun hSub u w ↦ SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | h u =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | h w =>
    exact SimpleGraph.ConnectedComponent.eq.mpr (hPre u w)
  rw [TriangleMesh.isPointConnection_iff,
    show M.dualGraph.induce (M.vertexStar x v) = G' from rfl, hSub,
    not_subsingleton_iff_nontrivial, ← Finite.one_lt_card_iff_nontrivial]
  omega

/-- Absence of point connections across all mesh vertices is equivalent to preconnectivity of
every induced vertex-star subgraph. -/
theorem not_exists_isPointConnection_iff {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (x : M.triangles → ℝ) :
    (∀ v ∈ M.verts, ¬ M.IsPointConnection x v) ↔
      ∀ v ∈ M.verts, (M.dualGraph.induce (M.vertexStar x v)).Preconnected :=
  forall₂_congr fun v _ ↦ by rw [TriangleMesh.isPointConnection_iff, not_not]

/-- Whenever a vertex has at least one selected incident triangle, absence of a point connection
at that vertex is equivalent to connectivity of its induced vertex-star dual subgraph. -/
theorem not_isPointConnection_iff_connected_of_nonempty {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (x : M.triangles → ℝ) (v : V) (hne : (M.vertexStar x v).Nonempty) :
    ¬ M.IsPointConnection x v ↔ (M.dualGraph.induce (M.vertexStar x v)).Connected := by
  rw [TriangleMesh.isPointConnection_iff, not_not, SimpleGraph.connected_iff]
  exact ⟨fun h ↦ ⟨h, hne.to_subtype⟩, fun h ↦ h.1⟩

/-! ### Single-Commodity Linear Network Flow Engine on Induced Subgraphs -/

private def walkFlow {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A : Set α} :
    ∀ {a b : A}, (G.induce A).Walk a b → α → α → ℝ
  | _, _, .nil, _, _ => 0
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ _ q, u, v =>
      (if u = a.1 ∧ v = c.1 then 1 else 0) + walkFlow q u v

private lemma walkFlow_nonneg {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A : Set α}
    {a b : A} (w : (G.induce A).Walk a b) (u v : α) : 0 ≤ walkFlow w u v := by
  induction w with
  | nil => simp [walkFlow]
  | cons _ _ ih => dsimp [walkFlow]; refine add_nonneg (by split_ifs <;> norm_num) ih

private lemma walkFlow_eq_zero_of_not_adj {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {A : Set α} {a b : A} (w : (G.induce A).Walk a b) {u v : α} (hnadj : ¬ G.Adj u v) :
    walkFlow w u v = 0 := by
  induction w with
  | nil => rfl
  | @cons x y _ hadj _ ih =>
    have hne : ¬ (u = x.1 ∧ v = y.1) := by rintro ⟨rfl, rfl⟩; exact hnadj hadj
    simp [walkFlow, hne, ih]

private lemma walkFlow_eq_zero_of_not_mem {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {A : Set α} {a b : A} (w : (G.induce A).Walk a b) {u v : α} (h : u ∉ A ∨ v ∉ A) :
    walkFlow w u v = 0 := by
  induction w with
  | nil => rfl
  | @cons x y _ _ _ ih =>
    have hne : ¬ (u = x.1 ∧ v = y.1) := by
      rintro ⟨rfl, rfl⟩; exact h.elim (fun hx ↦ hx x.2) (fun hy ↦ hy y.2)
    simp [walkFlow, hne, ih]

private lemma walkFlow_mem_support_of_ne_zero {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {A : Set α} {a b : A} (w : (G.induce A).Walk a b) {u v : α} (hne : walkFlow w u v ≠ 0) :
    ∃ z ∈ w.support, z.1 = u := by
  induction w with
  | nil => simp [walkFlow] at hne
  | @cons x y _ _ q ih =>
    by_cases huv : u = x.1 ∧ v = y.1
    · exact ⟨x, by simp, huv.1.symm⟩
    · rcases ih (by simpa [walkFlow, huv] using hne) with ⟨z', hz', rfl⟩
      exact ⟨z', by simp [hz'], rfl⟩

private lemma walkFlow_le_one_of_nodup {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {A : Set α} {a b : A} (w : (G.induce A).Walk a b) (hnodup : w.support.Nodup) (u v : α) :
    walkFlow w u v ≤ 1 := by
  induction w with
  | nil => simp [walkFlow]
  | @cons x y _ _ q ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_mem, hq_nodup⟩
    change (if u = x.1 ∧ v = y.1 then (1 : ℝ) else 0) + walkFlow q u v ≤ 1
    by_cases huv : u = x.1 ∧ v = y.1
    · have hq0 : walkFlow q u v = 0 := by
        by_contra hne
        rcases walkFlow_mem_support_of_ne_zero q hne with ⟨z', hz', hz_eq⟩
        exact hx_not_mem ((Subtype.ext (hz_eq.trans huv.1) : z' = x) ▸ hz')
      rw [hq0, add_zero]; simp [huv]
    · simpa [huv] using ih hq_nodup

private lemma walkFlow_net_inflow {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A : Set α}
    (S : Finset α) (hA_sub : ∀ z : A, z.1 ∈ S) {a b : A} (w : (G.induce A).Walk a b) (t : α) :
    (∑ u ∈ S, walkFlow w u t) - (∑ v ∈ S, walkFlow w t v) =
      (if t = b.1 then 1 else 0) - (if t = a.1 then 1 else 0) := by
  induction w with
  | nil => simp [walkFlow]
  | @cons x y _ _ _ ih =>
    have hin :
        (∑ u ∈ S, if u = x.1 ∧ t = y.1 then (1 : ℝ) else 0) = if t = y.1 then 1 else 0 := by
      by_cases ht : t = y.1
      · subst ht; simp [hA_sub x]
      · simp [ht]
    have hout :
        (∑ v ∈ S, if t = x.1 ∧ v = y.1 then (1 : ℝ) else 0) = if t = x.1 then 1 else 0 := by
      by_cases ht : t = x.1
      · subst ht; simp [hA_sub y]
      · simp [ht]
    dsimp [walkFlow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hin, hout]
    linarith [ih]

private lemma connected_induce_of_cut_flow {α : Type*} {G : SimpleGraph α}
    (S : Finset α) {y : α → ℝ} (hy : IsBinaryVec y) {A : Set α}
    (hAS : ∀ a : α, a ∈ A ↔ y a = 1 ∧ a ∈ S) (r₀ : A) {flow : α → α → ℝ}
    (hnonneg : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ flow u v)
    (hnadj : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v → flow u v = 0)
    (hzero_target : ∀ u ∈ S, ∀ v ∈ S, y v = 0 → flow u v = 0)
    (hcons : ∀ t ∈ S, t ≠ r₀.1 → y t ≤ (∑ u ∈ S, flow u t) - (∑ w ∈ S, flow t w)) :
    (G.induce A).Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨r₀⟩⟩
  suffices hFrom : ∀ z : A, (G.induce A).Reachable r₀ z from
    fun z₁ z₂ ↦ (hFrom z₁).symm.trans (hFrom z₂)
  intro z
  by_contra hNotReach
  let P : α → Prop := fun a ↦ ∃ ha : a ∈ A, (G.induce A).Reachable r₀ ⟨a, ha⟩
  let R : Finset α := S.filter P
  let U : Finset α := S.filter (fun a ↦ ¬ P a)
  have hz_notP : ¬ P z.1 := fun ⟨_, hr⟩ ↦ hNotReach hr
  have hzU : z.1 ∈ U := Finset.mem_filter.mpr ⟨((hAS z.1).mp z.2).2, hz_notP⟩
  have hrP : P r₀.1 := ⟨r₀.2, SimpleGraph.Reachable.refl r₀⟩
  have hcut_zero : ∀ u ∈ R, ∀ t ∈ U, flow u t = 0 := by
    intro u huR t htU
    rcases Finset.mem_filter.mp huR with ⟨huS, ⟨huA, hreach⟩⟩
    rcases Finset.mem_filter.mp htU with ⟨htS, ht_notP⟩
    by_cases hadj : G.Adj u t
    · rcases isBinaryVec_iff.mp hy t with ht0 | ht1
      · exact hzero_target u huS t htS ht0
      · exact False.elim (ht_notP ⟨(hAS t).mpr ⟨ht1, htS⟩,
          hreach.trans (SimpleGraph.Adj.reachable hadj)⟩)
    · exact hnadj u huS t htS hadj
  have hsum_le : ∑ t ∈ U, y t ≤
      (∑ t ∈ U, ∑ u ∈ S, flow u t) - (∑ t ∈ U, ∑ w ∈ S, flow t w) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t htU ↦ hcons t (Finset.mem_filter.mp htU).1
      fun htr ↦ (Finset.mem_filter.mp htU).2 (htr ▸ hrP)
  have hin_eq : (∑ t ∈ U, ∑ u ∈ S, flow u t) = ∑ u ∈ U, ∑ t ∈ U, flow u t := by
    calc
      (∑ t ∈ U, ∑ u ∈ S, flow u t)
        = ∑ t ∈ U, ((∑ u ∈ R, flow u t) + (∑ u ∈ U, flow u t)) :=
            Finset.sum_congr rfl fun t _ ↦
              (Finset.sum_filter_add_sum_filter_not S P (fun u ↦ flow u t)).symm
      _ = ∑ t ∈ U, ∑ u ∈ U, flow u t := Finset.sum_congr rfl fun t htU ↦ by
            rw [Finset.sum_eq_zero fun u huR ↦ hcut_zero u huR t htU, zero_add]
      _ = ∑ u ∈ U, ∑ t ∈ U, flow u t := Finset.sum_comm
  have hout_ge : (∑ t ∈ U, ∑ w ∈ U, flow t w) ≤ ∑ t ∈ U, ∑ w ∈ S, flow t w := by
    refine Finset.sum_le_sum fun t htU ↦ ?_
    have hsplit := (Finset.sum_filter_add_sum_filter_not S P (fun w ↦ flow t w)).symm
    have hR_nonneg : 0 ≤ ∑ w ∈ R, flow t w := Finset.sum_nonneg fun w hwR ↦
      hnonneg t (Finset.mem_filter.mp htU).1 w (Finset.mem_filter.mp hwR).1
    linarith
  have hy_nonneg : ∀ t ∈ U, 0 ≤ y t := fun t _ ↦ by
    rcases isBinaryVec_iff.mp hy t with h | h <;> simp [h]
  have hy_pos : 1 ≤ ∑ t ∈ U, y t := by
    have hz1 : y z.1 = 1 := ((hAS z.1).mp z.2).1
    linarith [Finset.single_le_sum hy_nonneg hzU]
  linarith

private lemma exists_cut_flow_of_connected {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) {y : α → ℝ} (hy : IsBinaryVec y) {A : Set α}
    (hAS : ∀ a : α, a ∈ A ↔ y a = 1 ∧ a ∈ S) (r₀ : A) (hConn : (G.induce A).Connected) :
    ∃ flow : α → α → ℝ,
      (∀ u v, 0 ≤ flow u v) ∧
      (∀ u v, ¬ (u ∈ S ∧ v ∈ S ∧ G.Adj u v) → flow u v = 0) ∧
      (∀ u v, y u = 0 → flow u v = 0) ∧
      (∀ u v, y v = 0 → flow u v = 0) ∧
      (∀ u v, flow u v ≤ (Nat.card A : ℝ)) ∧
      (∀ t ∈ S, (∑ u ∈ S, flow u t) - (∑ w ∈ S, flow t w) =
        if t = r₀.1 then 1 - (Nat.card A : ℝ) else y t) := by
  classical
  have hA_sub : ∀ z : A, z.1 ∈ S := fun z ↦ ((hAS z.1).mp z.2).2
  have hFinA : Finite A := Finite.of_injective
    (fun z : A ↦ (⟨z.1, hA_sub z⟩ : S))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → α) h)
  let _ : Fintype A := Fintype.ofFinite A
  have hPath : ∀ z : A, ∃ p : (G.induce A).Walk r₀ z, p.support.Nodup := fun z ↦ by
    let w := Classical.choice (hConn.preconnected r₀ z)
    exact ⟨w.toPath.1, w.toPath.2.support_nodup⟩
  choose p hp_nodup using hPath
  let flow : α → α → ℝ := fun u v ↦ ∑ z : A, if z = r₀ then 0 else walkFlow (p z) u v
  refine ⟨flow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; refine Finset.sum_nonneg fun z _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact walkFlow_nonneg (p z) u v
  · intro u v hnot; refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs
    · rfl
    · by_cases hadj : G.Adj u v
      · refine walkFlow_eq_zero_of_not_mem (p z) ?_
        by_contra hboth; push Not at hboth
        exact hnot ⟨((hAS u).mp hboth.1).2, ((hAS v).mp hboth.2).2, hadj⟩
      · exact walkFlow_eq_zero_of_not_adj (p z) hadj
  · intro u v hu0; refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs
    · rfl
    · exact walkFlow_eq_zero_of_not_mem (p z)
        (Or.inl fun huA ↦ by linarith [((hAS u).mp huA).1, hu0])
  · intro u v hv0; refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs
    · rfl
    · exact walkFlow_eq_zero_of_not_mem (p z)
        (Or.inr fun hvA ↦ by linarith [((hAS v).mp hvA).1, hv0])
  · intro u v
    calc
      flow u v ≤ ∑ _z : A, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ by
        split_ifs
        · norm_num
        · exact walkFlow_le_one_of_nodup (p z) (hp_nodup z) u v
      _ = (Nat.card A : ℝ) := by simp
  · intro t htS
    have hin_c : (∑ u ∈ S, flow u t) =
        ∑ z : A, ∑ u ∈ S, (if z = r₀ then 0 else walkFlow (p z) u t) := Finset.sum_comm
    have hout_c : (∑ w ∈ S, flow t w) =
        ∑ z : A, ∑ w ∈ S, (if z = r₀ then 0 else walkFlow (p z) t w) := Finset.sum_comm
    rw [hin_c, hout_c, ← Finset.sum_sub_distrib]
    by_cases htr : t = r₀.1
    · rw [htr, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hterm : ∀ z : A,
          ((∑ u ∈ S, if z = r₀ then (0 : ℝ) else walkFlow (p z) u r₀.1) -
            (∑ w ∈ S, if z = r₀ then (0 : ℝ) else walkFlow (p z) r₀.1 w)) =
          if z = r₀ then 0 else -1 := by
        intro z
        split_ifs with hzr
        · simp
        · rw [walkFlow_net_inflow S hA_sub (p z) r₀.1]
          have htz : r₀.1 ≠ z.1 := fun h ↦ hzr (Subtype.ext h.symm)
          simp [htz]
      simp_rw [hterm]
      calc
        ∑ z : A, (if z = r₀ then (0 : ℝ) else -1)
          = ∑ z : A, ((-1 : ℝ) + if z = r₀ then 1 else 0) :=
              Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> norm_num
        _ = (∑ _z : A, (-1 : ℝ)) + ∑ z : A, (if z = r₀ then (1 : ℝ) else 0) :=
              Finset.sum_add_distrib
        _ = 1 - (Nat.card A : ℝ) := by simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr]
      have hterm : ∀ z : A,
          ((∑ u ∈ S, if z = r₀ then (0 : ℝ) else walkFlow (p z) u t) -
            (∑ w ∈ S, if z = r₀ then (0 : ℝ) else walkFlow (p z) t w)) =
          if t = z.1 then 1 else 0 := by
        intro z
        split_ifs with hzr htz htz
        · exact False.elim (htr (htz.trans (congrArg Subtype.val hzr)))
        · simp
        · rw [walkFlow_net_inflow S hA_sub (p z) t]; simp [← htz, htr]
        · rw [walkFlow_net_inflow S hA_sub (p z) t]; simp [htr, htz]
      simp_rw [hterm]
      rcases isBinaryVec_iff.mp hy t with ht0 | ht1
      · rw [ht0]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have htz : t ≠ z.1 := fun h ↦ by linarith [h ▸ ht0, ((hAS z.1).mp z.2).1]
        simp [htz]
      · rw [ht1]
        let tz : A := ⟨t, (hAS t).mpr ⟨ht1, htS⟩⟩
        have hsum : (∑ z : A, if t = z.1 then (1 : ℝ) else 0) =
            ∑ z : A, if z = tz then 1 else 0 := Finset.sum_congr rfl fun z _ ↦ by
          have heq : (t = z.1) ↔ (z = tz) :=
            ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩
          simp [heq]
        rw [hsum]; simp

/-- Linear single-commodity network flow constraints on `M.dualGraph` rooted at feed/reference
triangle `t₀` ensuring connectivity of the selected submesh `{t | x t = 1}`. -/
structure SubmeshFlowValid {V : Type*} [DecidableEq V] (M : TriangleMesh V) (t₀ : M.triangles)
    (x : M.triangles → ℝ) (flow : M.triangles → M.triangles → ℝ) : Prop where
  /-- Root triangle `t₀` is selected. -/
  root_active : x t₀ = 1
  /-- Nonnegativity of directed edge flows. -/
  flow_nonneg : ∀ t₁ t₂, 0 ≤ flow t₁ t₂
  /-- Flows vanish between non-adjacent triangles in `M.dualGraph`. -/
  flow_zero_of_not_adj : ∀ t₁ t₂, ¬ M.dualGraph.Adj t₁ t₂ → flow t₁ t₂ = 0
  /-- Big-M capacity bound at the source triangle of each directed edge. -/
  flow_le_source : ∀ t₁ t₂, flow t₁ t₂ ≤ (Fintype.card M.triangles : ℝ) * x t₁
  /-- Big-M capacity bound at the target triangle of each directed edge. -/
  flow_le_target : ∀ t₁ t₂, flow t₁ t₂ ≤ (Fintype.card M.triangles : ℝ) * x t₂
  /-- Unit-demand flow conservation at every non-root triangle `t ≠ t₀`. -/
  flow_conservation : ∀ t, t ≠ t₀ → (∑ u, flow u t) - (∑ w, flow t w) = x t

/-- **Exactness of the submesh connectivity flow formulation**: for any binary selector `x` with
`x t₀ = 1`, a feasible single-commodity flow exists if and only if the dual subgraph induced by
active triangles `{t | x t = 1}` is connected. -/
theorem exists_submeshFlowValid_iff_connected {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (t₀ : M.triangles) {x : M.triangles → ℝ}
    (hx : IsBinaryVec x) (ht₀ : x t₀ = 1) :
    (∃ flow, SubmeshFlowValid M t₀ x flow) ↔
      (M.dualGraph.induce {t : M.triangles | x t = 1}).Connected := by
  classical
  let A : Set M.triangles := {t : M.triangles | x t = 1}
  let r₀ : A := ⟨t₀, ht₀⟩
  constructor
  · rintro ⟨flow, hF⟩
    exact connected_induce_of_cut_flow Finset.univ hx (by simp) r₀
      (fun u _ v _ ↦ hF.flow_nonneg u v) (fun u _ v _ hn ↦ hF.flow_zero_of_not_adj u v hn)
      (fun u _ v _ hv0 ↦ le_antisymm (by simpa [hv0] using hF.flow_le_target u v)
        (hF.flow_nonneg u v))
      (fun t _ hne ↦ (hF.flow_conservation t hne).ge)
  · intro hConn
    rcases exists_cut_flow_of_connected Finset.univ hx (fun _ ↦ by simp [A]) r₀ hConn with
      ⟨flow, hnonneg, hsupp, hzu, hzv, hle, hnet⟩
    have hcard : (Nat.card A : ℝ) ≤ (Fintype.card M.triangles : ℝ) := by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_subtype_le _
    refine ⟨flow, ht₀, hnonneg, fun u v hn ↦ hsupp u v (fun h ↦ hn h.2.2), ?_, ?_, ?_⟩
    · intro u v
      rcases isBinaryVec_iff.mp hx u with hu0 | hu1
      · simp [hzu u v hu0, hu0]
      · simpa [hu1] using (hle u v).trans hcard
    · intro u v
      rcases isBinaryVec_iff.mp hx v with hv0 | hv1
      · simp [hzv u v hv0, hv0]
      · simpa [hv1] using (hle u v).trans hcard
    · intro t hne
      simpa [r₀, hne] using hnet t (Finset.mem_univ t)

/-- Local linear single-commodity flow formulation on the incident triangle star of vertex `v`
excluding point connections at `v`, supported strictly on `M.incidentTriangles v` and dual-graph
edges within `M.incidentTriangles v`. -/
structure VertexStarFlowValid {V : Type*} [DecidableEq V] (M : TriangleMesh V) (v : V)
    (x r_star : M.triangles → ℝ) (flow : M.triangles → M.triangles → ℝ) : Prop where
  /-- Binary root-selection indicator `r_star ∈ {0, 1}^{T(ℳ)}`. -/
  r_binary : IsBinaryVec r_star
  /-- Root indicator vanishes outside `M.incidentTriangles v`. -/
  r_zero_outside : ∀ t, t ∉ M.incidentTriangles v → r_star t = 0
  /-- Root can only be placed on an active triangle (`r_star t ≤ x t`). -/
  r_le_x : ∀ t ∈ M.incidentTriangles v, r_star t ≤ x t
  /-- At most one root is chosen in `M.incidentTriangles v`. -/
  r_sum_le_one : ∑ t ∈ M.incidentTriangles v, r_star t ≤ 1
  /-- Nonnegativity of local flow variables. -/
  flow_nonneg : ∀ t₁ t₂, 0 ≤ flow t₁ t₂
  /-- Local flow is supported solely on dual-graph edges induced by `M.incidentTriangles v`. -/
  flow_supported :
    ∀ t₁ t₂,
      ¬ (t₁ ∈ M.incidentTriangles v ∧ t₂ ∈ M.incidentTriangles v ∧ M.dualGraph.Adj t₁ t₂) →
        flow t₁ t₂ = 0
  /-- Local degree-scaled capacity bound at the source triangle. -/
  flow_le_source : ∀ t₁ t₂, flow t₁ t₂ ≤ (M.vertexDegree v : ℝ) * x t₁
  /-- Local degree-scaled capacity bound at the target triangle. -/
  flow_le_target : ∀ t₁ t₂, flow t₁ t₂ ≤ (M.vertexDegree v : ℝ) * x t₂
  /-- Linearized flow conservation at every triangle `t ∈ M.incidentTriangles v`. -/
  flow_conservation_lower :
    ∀ t ∈ M.incidentTriangles v,
      x t - (M.vertexDegree v : ℝ) * r_star t ≤
        (∑ u ∈ M.incidentTriangles v, flow u t) - (∑ w ∈ M.incidentTriangles v, flow t w)
  /-- Upper demand bound at every triangle `t ∈ M.incidentTriangles v`. -/
  flow_conservation_upper :
    ∀ t ∈ M.incidentTriangles v,
      (∑ u ∈ M.incidentTriangles v, flow u t) - (∑ w ∈ M.incidentTriangles v, flow t w) ≤ x t

/-- **Exactness of the local vertex-star flow formulation**: for any binary selector `x`, a valid
vertex-star flow `(r_star, flow)` exists at `v` if and only if `v` is not a point connection. -/
theorem exists_vertexStarFlowValid_iff_not_isPointConnection {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (v : V) {x : M.triangles → ℝ} (hx : IsBinaryVec x) :
    (∃ r_star flow, VertexStarFlowValid M v x r_star flow) ↔ ¬ M.IsPointConnection x v := by
  classical
  let S : Finset M.triangles := M.incidentTriangles v
  let A : Set M.triangles := M.vertexStar x v
  have hAS : ∀ t : M.triangles, t ∈ A ↔ x t = 1 ∧ t ∈ S := by simp [A, S]
  have hx_bin := isBinaryVec_iff.mp hx
  constructor
  · rintro ⟨r_star, flow, hF⟩
    have hr_bin := isBinaryVec_iff.mp hF.r_binary
    by_cases hne : A.Nonempty
    · rw [not_isPointConnection_iff_connected_of_nonempty M x v hne]
      rcases hne with ⟨t₁, ht₁⟩
      rcases (hAS t₁).mp ht₁ with ⟨hxt₁, ht₁S⟩
      have hr_ex : ∃ t₀ ∈ S, r_star t₀ = 1 := by
        by_contra hnone; push Not at hnone
        have hr0 : ∀ t ∈ S, r_star t = 0 := fun t htS ↦ (hr_bin t).resolve_right (hnone t htS)
        have hsum_zero : ∑ t ∈ S, ((∑ u ∈ S, flow u t) - (∑ w ∈ S, flow t w)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
        have hsum_le : ∑ t ∈ S, x t ≤ 0 := calc
          ∑ t ∈ S, x t = ∑ t ∈ S, (x t - (M.vertexDegree v : ℝ) * r_star t) :=
            Finset.sum_congr rfl fun t htS ↦ by simp [hr0 t htS]
          _ ≤ ∑ t ∈ S, ((∑ u ∈ S, flow u t) - (∑ w ∈ S, flow t w)) :=
            Finset.sum_le_sum hF.flow_conservation_lower
          _ = 0 := hsum_zero
        have hx_nonneg : ∀ t ∈ S, 0 ≤ x t := fun t _ ↦ by
          rcases hx_bin t with h | h <;> simp [h]
        linarith [Finset.single_le_sum hx_nonneg ht₁S]
      rcases hr_ex with ⟨t₀, ht₀S, hrt₀⟩
      have hxt₀ : x t₀ = 1 := by
        rcases hx_bin t₀ with h0 | h1
        · linarith [hF.r_le_x t₀ ht₀S]
        · exact h1
      let r₀ : A := ⟨t₀, (hAS t₀).mpr ⟨hxt₀, ht₀S⟩⟩
      have hr_other : ∀ t ∈ S, t ≠ t₀ → r_star t = 0 := by
        intro t htS hne_t
        rcases hr_bin t with h0 | h1
        · exact h0
        · exfalso
          have hpair : ({t, t₀} : Finset M.triangles) ⊆ S := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have h2 : (2 : ℝ) ≤ ∑ z ∈ S, r_star z := calc
            (2 : ℝ) = ∑ z ∈ ({t, t₀} : Finset M.triangles), r_star z := by
              rw [Finset.sum_pair hne_t, h1, hrt₀]; norm_num
            _ ≤ ∑ z ∈ S, r_star z := Finset.sum_le_sum_of_subset_of_nonneg hpair fun z _ _ ↦ by
              rcases hr_bin z with hz | hz <;> simp [hz]
          linarith [hF.r_sum_le_one]
      exact connected_induce_of_cut_flow S hx hAS r₀
        (fun u _ w _ ↦ hF.flow_nonneg u w)
        (fun u _ w _ hnadj ↦ hF.flow_supported u w fun h ↦ hnadj h.2.2)
        (fun u _ w _ hw0 ↦ le_antisymm (by simpa [hw0] using hF.flow_le_target u w)
          (hF.flow_nonneg u w))
        (fun t htS hne_t ↦ by
          simpa [hr_other t htS hne_t] using hF.flow_conservation_lower t htS)
    · rw [TriangleMesh.isPointConnection_iff, not_not]
      exact fun z₁ _ ↦ False.elim (hne ⟨z₁.1, z₁.2⟩)
  · intro hNoPC
    by_cases hne : A.Nonempty
    · have hConn := (not_isPointConnection_iff_connected_of_nonempty M x v hne).mp hNoPC
      rcases hne with ⟨t₀, ht₀A⟩
      rcases (hAS t₀).mp ht₀A with ⟨hxt₀, ht₀S⟩
      let r₀ : A := ⟨t₀, ht₀A⟩
      rcases exists_cut_flow_of_connected S hx hAS r₀ hConn with
        ⟨flow, hnonneg, hsupp, hzu, hzv, hle, hnet⟩
      let r_star : M.triangles → ℝ := fun t ↦ if t = t₀ then 1 else 0
      have hcard : (Nat.card A : ℝ) ≤ (M.vertexDegree v : ℝ) := by
        rw [TriangleMesh.vertexDegree_def, Nat.card_eq_fintype_card]
        have hinj : Function.Injective (fun z : A ↦ (⟨z.1, ((hAS z.1).mp z.2).2⟩ : S)) :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → M.triangles) h)
        exact_mod_cast (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe S)
      refine ⟨r_star, flow, ?_, ?_, ?_, ?_, hnonneg, hsupp, ?_, ?_, ?_, ?_⟩
      · refine isBinaryVec_iff.mpr fun t ↦ ?_; dsimp [r_star]; split_ifs <;> simp
      · intro t htS; dsimp [r_star]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ ht₀S) htS
      · intro t _; dsimp [r_star]; split_ifs with h
        · rw [h]; linarith
        · rcases hx_bin t with ht | ht <;> simp [ht]
      · rw [Finset.sum_eq_single t₀ (fun t _ hne_t ↦ by simp [r_star, hne_t])
          (fun h ↦ absurd ht₀S h)]
        simp [r_star]
      · intro u w; rcases hx_bin u with hu0 | hu1
        · simp [hzu u w hu0, hu0]
        · simpa [hu1] using (hle u w).trans hcard
      · intro u w; rcases hx_bin w with hw0 | hw1
        · simp [hzv u w hw0, hw0]
        · simpa [hw1] using (hle u w).trans hcard
      · intro t htS; rw [hnet t htS]; dsimp only [r_star, r₀]
        split_ifs with htt₀
        · rw [htt₀]; linarith
        · linarith
      · intro t htS; rw [hnet t htS]; dsimp only [r₀]
        split_ifs with htt₀
        · rw [htt₀]
          have hpos : (1 : ℝ) ≤ (Nat.card A : ℝ) := by
            have : 1 ≤ Nat.card A := Nat.card_pos_iff.mpr ⟨⟨r₀⟩, inferInstance⟩
            exact_mod_cast this
          linarith
        · exact le_rfl
    · refine ⟨0, 0, isBinaryVec_iff.mpr fun _ ↦ Or.inl rfl, fun _ _ ↦ rfl, ?_, by simp,
        fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
      · intro t _; rcases hx_bin t with ht | ht <;> simp [ht]
      · intro u _; rcases hx_bin u with h | h <;> simp [h]
      · intro _ w; rcases hx_bin w with h | h <;> simp [h]
      · intro t htS; simp [(hx_bin t).resolve_right fun h1 ↦ hne ⟨t, (hAS t).mpr ⟨h1, htS⟩⟩]
      · intro t htS; simp [(hx_bin t).resolve_right fun h1 ↦ hne ⟨t, (hAS t).mpr ⟨h1, htS⟩⟩]

/-- In any manifold-without-branching triangle mesh (where each mesh edge belongs to at most two
triangles), the number of directed dual-graph edges induced by `M.incidentTriangles v` is at most
`2 * M.vertexDegree v`, confirming the `O(d_ℳ(v))` linear constraint size per vertex `v`. -/
theorem card_vertexStarEdges_le_two_mul_vertexDegree {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) (v : V)
    (hManifold : ∀ t₁ t₂ t₃ : M.triangles,
      ((t₁ : Finset V) ∩ (t₂ : Finset V)).card = 2 →
      (t₁ : Finset V) ∩ (t₃ : Finset V) = (t₁ : Finset V) ∩ (t₂ : Finset V) →
        t₃ = t₁ ∨ t₃ = t₂) :
    ((M.incidentTriangles v ×ˢ M.incidentTriangles v).filter
        fun p : M.triangles × M.triangles ↦ M.dualGraph.Adj p.1 p.2).card ≤
      2 * M.vertexDegree v := by
  have hfiber : ∀ t₁ ∈ M.incidentTriangles v,
      ((M.incidentTriangles v).filter (M.dualGraph.Adj t₁)).card ≤ 2 := by
    intro t₁ ht₁
    have hv₁ : v ∈ (t₁ : Finset V) := (M.mem_incidentTriangles_iff v t₁).mp ht₁
    have hcard_erase : ((t₁ : Finset V).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv₁, M.card_eq_three t₁.1 t₁.2]
    let N := (M.incidentTriangles v).filter (M.dualGraph.Adj t₁)
    suffices hle : N.card ≤ ((t₁ : Finset V).erase v).card from hcard_erase ▸ hle
    have hother : ∀ t₂ ∈ N, ∃ w ∈ (t₁ : Finset V).erase v,
        (t₁ : Finset V) ∩ (t₂ : Finset V) = {v, w} := by
      intro t₂ ht₂
      rcases Finset.mem_filter.mp ht₂ with ⟨ht₂_inc, _, hcard2⟩
      have hv₂ : v ∈ (t₂ : Finset V) := (M.mem_incidentTriangles_iff v t₂).mp ht₂_inc
      have hv_inter : v ∈ (t₁ : Finset V) ∩ (t₂ : Finset V) := Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
      have hc1 : (((t₁ : Finset V) ∩ (t₂ : Finset V)).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv_inter, hcard2]
      rcases Finset.card_eq_one.mp hc1 with ⟨w, hw_eq⟩
      rcases Finset.mem_erase.mp (hw_eq ▸ Finset.mem_singleton_self w) with ⟨hw_ne, hw_inter⟩
      refine ⟨w, Finset.mem_erase.mpr ⟨hw_ne, (Finset.mem_inter.mp hw_inter).1⟩, ?_⟩
      rw [← Finset.insert_erase hv_inter, hw_eq, Finset.pair_comm]
    choose f hf_mem hf_inter using hother
    refine Finset.card_le_card_of_injOn (fun t₂ ↦ if h : t₂ ∈ N then f t₂ h else v)
      (fun t₂ ht₂ ↦ ?_) ?_
    · have ht₂N : t₂ ∈ N := Finset.mem_coe.mp ht₂
      simpa [ht₂N] using Finset.mem_coe.mpr (hf_mem t₂ ht₂N)
    · intro t₂ ht₂ t₃ ht₃ heq
      have ht₂N : t₂ ∈ N := Finset.mem_coe.mp ht₂
      have ht₃N : t₃ ∈ N := Finset.mem_coe.mp ht₃
      have hfeq : f t₂ ht₂N = f t₃ ht₃N := by simpa [ht₂N, ht₃N] using heq
      have hinter_eq : (t₁ : Finset V) ∩ (t₃ : Finset V) = (t₁ : Finset V) ∩ (t₂ : Finset V) := by
        rw [hf_inter t₃ ht₃N, hf_inter t₂ ht₂N, hfeq]
      have hadj₂ : M.dualGraph.Adj t₁ t₂ := (Finset.mem_filter.mp ht₂N).2
      have hadj₃ : M.dualGraph.Adj t₁ t₃ := (Finset.mem_filter.mp ht₃N).2
      rcases hManifold t₁ t₂ t₃ hadj₂.2 hinter_eq with rfl | rfl
      · exact False.elim (hadj₃.1 rfl)
      · rfl
  have hprod : ((M.incidentTriangles v ×ˢ M.incidentTriangles v).filter
      fun p : M.triangles × M.triangles ↦ M.dualGraph.Adj p.1 p.2).card =
      ∑ t₁ ∈ M.incidentTriangles v,
        ((M.incidentTriangles v).filter (M.dualGraph.Adj t₁)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hprod, TriangleMesh.vertexDegree_def]
  exact (Finset.sum_le_sum hfiber).trans_eq (by simp [Nat.mul_comm])

/-! ### Section 5.1: Reflection Symmetry and Minimum Dual-Degree-2 Constraints -/

/-- Symmetry constraint `x (σ t) = x t` requiring a triangle selector `x` to be invariant under
a mesh symmetry permutation `σ : M.triangles ≃ M.triangles` (e.g., reflection across an axis). -/
def IsSymmetricSelector {V : Type*} [DecidableEq V] (M : TriangleMesh V)
    (σ : M.triangles ≃ M.triangles) (x : M.triangles → ℝ) : Prop :=
  ∀ t : M.triangles, x (σ t) = x t

@[simp]
lemma isSymmetricSelector_iff {V : Type*} [DecidableEq V] (M : TriangleMesh V)
    (σ : M.triangles ≃ M.triangles) (x : M.triangles → ℝ) :
    IsSymmetricSelector M σ x ↔ ∀ t : M.triangles, x (σ t) = x t := by
  rfl

/-- Linear minimum-degree-2 constraint `2 x_t ≤ ∑_{u : Adj t u} x_u` on `M.dualGraph`, ensuring
that every selected triangle has at least two selected edge-sharing neighbors in `G_{ℳ'}`. -/
def HasMinDualDegreeTwo {V : Type*} [DecidableEq V] (M : TriangleMesh V)
    (x : M.triangles → ℝ) : Prop :=
  ∀ t : M.triangles,
    2 * x t ≤ ∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), x u

@[simp]
lemma hasMinDualDegreeTwo_iff {V : Type*} [DecidableEq V] (M : TriangleMesh V)
    (x : M.triangles → ℝ) :
    HasMinDualDegreeTwo M x ↔
      ∀ t : M.triangles, 2 * x t ≤ ∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), x u := by
  rfl

/-- For any binary triangle selector `x`, `HasMinDualDegreeTwo M x` holds if and only if every
selected triangle (`x t = 1`) has at least two selected neighbors in `M.dualGraph`. -/
theorem hasMinDualDegreeTwo_iff_card_active_neighbors {V : Type*} [DecidableEq V]
    (M : TriangleMesh V) {x : M.triangles → ℝ} (hx : IsBinaryVec x) :
    HasMinDualDegreeTwo M x ↔
      ∀ t : M.triangles, x t = 1 →
        2 ≤ Nat.card {u : M.triangles | M.dualGraph.Adj t u ∧ x u = 1} := by
  classical
  have hx_bin := isBinaryVec_iff.mp hx
  have hsum_eq : ∀ t : M.triangles,
      (∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), x u) =
        (Nat.card {u : M.triangles | M.dualGraph.Adj t u ∧ x u = 1} : ℝ) := by
    intro t
    let F := Finset.univ.filter fun u : M.triangles ↦ M.dualGraph.Adj t u ∧ x u = 1
    have h1 : (∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), x u) = (F.card : ℝ) := calc
      (∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), x u)
        = ∑ u ∈ Finset.univ.filter (M.dualGraph.Adj t), if x u = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun u _ ↦ by rcases hx_bin u with h | h <;> simp [h]
      _ = (F.card : ℝ) := by rw [← Finset.sum_filter, Finset.filter_filter]; simp [F]
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_of_subtype F (by simp [F])]
  constructor
  · intro hDeg t hxt
    have h := hDeg t; rw [hxt, mul_one, hsum_eq t] at h; exact_mod_cast h
  · intro hCard t; rw [hsum_eq t]
    rcases hx_bin t with h0 | h1
    · rw [h0, mul_zero]; positivity
    · rw [h1, mul_one]; exact_mod_cast hCard t h1

/-! ### Figure 2 (`fig: bad mesh`) Four-Triangle Square Star Mesh Benchmarks -/

/-- First triangle `{0, 1, 2}` of the four-triangle square star mesh around center vertex `0`. -/
def fig2Tri1 : Finset (Fin 5) := {0, 1, 2}

/-- Second triangle `{0, 2, 3}` of the four-triangle square star mesh around center vertex `0`. -/
def fig2Tri2 : Finset (Fin 5) := {0, 2, 3}

/-- Third triangle `{0, 3, 4}` of the four-triangle square star mesh around center vertex `0`. -/
def fig2Tri3 : Finset (Fin 5) := {0, 3, 4}

/-- Fourth triangle `{0, 4, 1}` of the four-triangle square star mesh around center vertex `0`. -/
def fig2Tri4 : Finset (Fin 5) := {0, 4, 1}

/-- Four-triangle square star mesh on `Fin 5` with center vertex `0` and outer cycle `1-2-3-4`. -/
def fig2StarMesh : TriangleMesh (Fin 5) where
  verts := Finset.univ
  triangles := {fig2Tri1, fig2Tri2, fig2Tri3, fig2Tri4}
  triangles_subset _ _ := Finset.subset_univ _
  card_eq_three := by decide

/-- Binary triangle selector keeping opposite triangles `{0, 1, 2}` and `{0, 3, 4}` whose tips
meet only at center vertex `0` (Figure 2). -/
def fig2BadSelector (t : fig2StarMesh.triangles) : ℝ :=
  if (t : Finset (Fin 5)) = fig2Tri1 ∨ (t : Finset (Fin 5)) = fig2Tri3 then 1 else 0

/-- Binary triangle selector keeping adjacent triangles `{0, 1, 2}` and `{0, 2, 3}` sharing edge
`{0, 2}`. -/
def fig2GoodSelector (t : fig2StarMesh.triangles) : ℝ :=
  if (t : Finset (Fin 5)) = fig2Tri1 ∨ (t : Finset (Fin 5)) = fig2Tri2 then 1 else 0

/-- Binary triangle selector keeping all four triangles of `fig2StarMesh`. -/
def fig2FullSelector (_ : fig2StarMesh.triangles) : ℝ := 1

lemma fig2BadSelector_binary : IsBinaryVec fig2BadSelector :=
  isBinaryVec_iff.mpr fun _ ↦ by dsimp [fig2BadSelector]; split_ifs <;> simp

lemma fig2GoodSelector_binary : IsBinaryVec fig2GoodSelector :=
  isBinaryVec_iff.mpr fun _ ↦ by dsimp [fig2GoodSelector]; split_ifs <;> simp

lemma fig2FullSelector_binary : IsBinaryVec fig2FullSelector :=
  isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl

private lemma fig2StarMesh_mem_cases (t : fig2StarMesh.triangles) :
    t = ⟨fig2Tri1, by decide⟩ ∨ t = ⟨fig2Tri2, by decide⟩ ∨
      t = ⟨fig2Tri3, by decide⟩ ∨ t = ⟨fig2Tri4, by decide⟩ := by
  rcases t with ⟨t, ht⟩
  simp only [fig2StarMesh, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma fig2_reachable_of_adj {S : Set fig2StarMesh.triangles} {u w : S}
    {a b : fig2StarMesh.triangles} (hu : u.1 = a) (hw : w.1 = b)
    (hadj : fig2StarMesh.dualGraph.Adj a b) :
    (fig2StarMesh.dualGraph.induce S).Reachable u w :=
  SimpleGraph.Adj.reachable (by change fig2StarMesh.dualGraph.Adj u.1 w.1; rwa [hu, hw])

private lemma fig2_preconnected_of_pair {S : Set fig2StarMesh.triangles}
    {a b : fig2StarMesh.triangles} (hadj : fig2StarMesh.dualGraph.Adj a b)
    (hsub : ∀ z : S, z.1 = a ∨ z.1 = b) :
    (fig2StarMesh.dualGraph.induce S).Preconnected := by
  intro u w
  rcases hsub u with hu | hu <;> rcases hsub w with hw | hw
  · rw [show w = u from Subtype.ext (hw.trans hu.symm)]
  · exact fig2_reachable_of_adj hu hw hadj
  · exact fig2_reachable_of_adj hu hw hadj.symm
  · rw [show w = u from Subtype.ext (hw.trans hu.symm)]

/-- Keeping opposite triangles `{0, 1, 2}` and `{0, 3, 4}` creates a point connection at the
center vertex `0`. -/
theorem fig2StarMesh_bad_isPointConnection :
    fig2StarMesh.IsPointConnection fig2BadSelector 0 := by
  rw [TriangleMesh.isPointConnection_iff]
  intro hPre
  let t1 : fig2StarMesh.triangles := ⟨fig2Tri1, by decide⟩
  let t3 : fig2StarMesh.triangles := ⟨fig2Tri3, by decide⟩
  have ht1 : t1 ∈ fig2StarMesh.vertexStar fig2BadSelector 0 := by
    simp [fig2BadSelector, t1, fig2Tri1]
  have ht3 : t3 ∈ fig2StarMesh.vertexStar fig2BadSelector 0 := by
    simp [fig2BadSelector, t3, fig2Tri3]
  have hNoWalk : ∀ (a b : fig2StarMesh.vertexStar fig2BadSelector 0),
      (fig2StarMesh.dualGraph.induce (fig2StarMesh.vertexStar fig2BadSelector 0)).Walk a b →
        a = b := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons u v _ hadj _ _ =>
      exfalso
      have hbad : ∀ z : fig2StarMesh.vertexStar fig2BadSelector 0,
          (z.1 : Finset (Fin 5)) = fig2Tri1 ∨ (z.1 : Finset (Fin 5)) = fig2Tri3 := fun z ↦ by
        have hx := z.2.1; dsimp [fig2BadSelector] at hx
        split_ifs at hx with h
        · exact h
        · norm_num at hx
      have hadj' : u.1 ≠ v.1 ∧ ((u.1 : Finset (Fin 5)) ∩ (v.1 : Finset (Fin 5))).card = 2 := hadj
      rcases hbad u with hu1 | hu3 <;> rcases hbad v with hv1 | hv3
      · exact hadj'.1 (Subtype.ext (hu1.trans hv1.symm))
      · rw [hu1, hv3] at hadj'; exact absurd hadj'.2 (by decide)
      · rw [hu3, hv1] at hadj'; exact absurd hadj'.2 (by decide)
      · exact hadj'.1 (Subtype.ext (hu3.trans hv3.symm))
  rcases hPre ⟨t1, ht1⟩ ⟨t3, ht3⟩ with ⟨p⟩
  have hne : (t1 : Finset (Fin 5)) ≠ (t3 : Finset (Fin 5)) := by decide
  exact hne (congrArg (fun z : fig2StarMesh.vertexStar fig2BadSelector 0 ↦
    (z.1 : Finset (Fin 5))) (hNoWalk ⟨t1, ht1⟩ ⟨t3, ht3⟩ p))

/-- Keeping adjacent triangles `{0, 1, 2}` and `{0, 2, 3}` produces no point connections at any
vertex. -/
theorem fig2StarMesh_good_no_pointConnection :
    ∀ v : Fin 5, ¬ fig2StarMesh.IsPointConnection fig2GoodSelector v := by
  let t1 : fig2StarMesh.triangles := ⟨fig2Tri1, by decide⟩
  let t2 : fig2StarMesh.triangles := ⟨fig2Tri2, by decide⟩
  intro v; rw [TriangleMesh.isPointConnection_iff, not_not]
  refine fig2_preconnected_of_pair (a := t1) (b := t2) ⟨by decide, by decide⟩ fun z ↦ ?_
  have hx := z.2.1; dsimp [fig2GoodSelector] at hx
  split_ifs at hx with h
  · exact h.imp (fun h1 ↦ Subtype.ext h1) (fun h2 ↦ Subtype.ext h2)
  · norm_num at hx

/-- Keeping all four triangles of `fig2StarMesh` produces no point connections at any vertex. -/
theorem fig2StarMesh_full_no_pointConnection :
    ∀ v : Fin 5, ¬ fig2StarMesh.IsPointConnection fig2FullSelector v := by
  let t1 : fig2StarMesh.triangles := ⟨fig2Tri1, by decide⟩
  let t2 : fig2StarMesh.triangles := ⟨fig2Tri2, by decide⟩
  let t3 : fig2StarMesh.triangles := ⟨fig2Tri3, by decide⟩
  let t4 : fig2StarMesh.triangles := ⟨fig2Tri4, by decide⟩
  have hadj12 : fig2StarMesh.dualGraph.Adj t1 t2 := ⟨by decide, by decide⟩
  have hadj23 : fig2StarMesh.dualGraph.Adj t2 t3 := ⟨by decide, by decide⟩
  have hadj34 : fig2StarMesh.dualGraph.Adj t3 t4 := ⟨by decide, by decide⟩
  have hadj41 : fig2StarMesh.dualGraph.Adj t4 t1 := ⟨by decide, by decide⟩
  intro v; rw [TriangleMesh.isPointConnection_iff, not_not]
  fin_cases v
  · intro u w
    let s1 : fig2StarMesh.vertexStar fig2FullSelector 0 := ⟨t1, ⟨rfl, by decide⟩⟩
    let s2 : fig2StarMesh.vertexStar fig2FullSelector 0 := ⟨t2, ⟨rfl, by decide⟩⟩
    let s3 : fig2StarMesh.vertexStar fig2FullSelector 0 := ⟨t3, ⟨rfl, by decide⟩⟩
    let s4 : fig2StarMesh.vertexStar fig2FullSelector 0 := ⟨t4, ⟨rfl, by decide⟩⟩
    have hr12 := fig2_reachable_of_adj (u := s1) (w := s2) rfl rfl hadj12
    have hr23 := fig2_reachable_of_adj (u := s2) (w := s3) rfl rfl hadj23
    have hr34 := fig2_reachable_of_adj (u := s3) (w := s4) rfl rfl hadj34
    have hFrom1 : ∀ z : fig2StarMesh.vertexStar fig2FullSelector 0,
        (fig2StarMesh.dualGraph.induce _).Reachable s1 z := fun z ↦ by
      rcases fig2StarMesh_mem_cases z.1 with h | h | h | h
      · rw [show z = s1 from Subtype.ext h]
      · rw [show z = s2 from Subtype.ext h]; exact hr12
      · rw [show z = s3 from Subtype.ext h]; exact hr12.trans hr23
      · rw [show z = s4 from Subtype.ext h]; exact (hr12.trans hr23).trans hr34
    exact (hFrom1 u).symm.trans (hFrom1 w)
  · refine fig2_preconnected_of_pair hadj41.symm ?_
    rintro ⟨⟨t, ht⟩, hleft, hmem⟩; dsimp only; clear hleft; revert t; decide
  · refine fig2_preconnected_of_pair hadj12 ?_
    rintro ⟨⟨t, ht⟩, hleft, hmem⟩; dsimp only; clear hleft; revert t; decide
  · refine fig2_preconnected_of_pair hadj23 ?_
    rintro ⟨⟨t, ht⟩, hleft, hmem⟩; dsimp only; clear hleft; revert t; decide
  · refine fig2_preconnected_of_pair hadj34 ?_
    rintro ⟨⟨t, ht⟩, hleft, hmem⟩; dsimp only; clear hleft; revert t; decide

/-- Full four-triangle selection on `fig2StarMesh` satisfies `HasMinDualDegreeTwo` (each triangle
has two active neighbors in the 4-cycle dual graph). -/
theorem fig2StarMesh_full_minDualDegreeTwo :
    HasMinDualDegreeTwo fig2StarMesh fig2FullSelector := by
  rw [hasMinDualDegreeTwo_iff_card_active_neighbors fig2StarMesh fig2FullSelector_binary]
  let t1 : fig2StarMesh.triangles := ⟨fig2Tri1, by decide⟩
  let t2 : fig2StarMesh.triangles := ⟨fig2Tri2, by decide⟩
  let t3 : fig2StarMesh.triangles := ⟨fig2Tri3, by decide⟩
  let t4 : fig2StarMesh.triangles := ⟨fig2Tri4, by decide⟩
  have hadj12 : fig2StarMesh.dualGraph.Adj t1 t2 := ⟨by decide, by decide⟩
  have hadj23 : fig2StarMesh.dualGraph.Adj t2 t3 := ⟨by decide, by decide⟩
  have hadj34 : fig2StarMesh.dualGraph.Adj t3 t4 := ⟨by decide, by decide⟩
  have hadj41 : fig2StarMesh.dualGraph.Adj t4 t1 := ⟨by decide, by decide⟩
  have htwo : ∀ {t a b : fig2StarMesh.triangles},
      fig2StarMesh.dualGraph.Adj t a → fig2StarMesh.dualGraph.Adj t b → a ≠ b →
        2 ≤ Nat.card {u : fig2StarMesh.triangles |
          fig2StarMesh.dualGraph.Adj t u ∧ fig2FullSelector u = 1} := by
    intro t a b ha hb hab
    have hnt : Nontrivial {u : fig2StarMesh.triangles |
        fig2StarMesh.dualGraph.Adj t u ∧ fig2FullSelector u = 1} :=
      ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
    have := Finite.one_lt_card_iff_nontrivial.mpr hnt
    omega
  intro t _
  rcases fig2StarMesh_mem_cases t with rfl | rfl | rfl | rfl
  · exact htwo hadj12 hadj41.symm (by decide)
  · exact htwo hadj12.symm hadj23 (by decide)
  · exact htwo hadj23.symm hadj34 (by decide)
  · exact htwo hadj34.symm hadj41 (by decide)

/-- The two-triangle adjacent selector `fig2GoodSelector` excludes point connections yet fails
`HasMinDualDegreeTwo` because each selected triangle has only one selected dual neighbor. -/
theorem fig2StarMesh_good_not_minDualDegreeTwo :
    ¬ HasMinDualDegreeTwo fig2StarMesh fig2GoodSelector := by
  rw [hasMinDualDegreeTwo_iff_card_active_neighbors fig2StarMesh fig2GoodSelector_binary]
  intro hDeg
  let t1 : fig2StarMesh.triangles := ⟨fig2Tri1, by decide⟩
  let t2 : fig2StarMesh.triangles := ⟨fig2Tri2, by decide⟩
  have h2 := hDeg t1 (by simp [fig2GoodSelector, t1])
  have hsub : Subsingleton {u : fig2StarMesh.triangles |
      fig2StarMesh.dualGraph.Adj t1 u ∧ fig2GoodSelector u = 1} := by
    refine ⟨fun a b ↦ ?_⟩
    have huniq : ∀ z : {u : fig2StarMesh.triangles |
        fig2StarMesh.dualGraph.Adj t1 u ∧ fig2GoodSelector u = 1}, z.1 = t2 := fun z ↦ by
      have hxz := z.2.2; dsimp [fig2GoodSelector] at hxz
      split_ifs at hxz with hor
      · exact hor.elim (fun h1 ↦ False.elim (z.2.1.1 (Subtype.ext h1).symm))
          (fun h2 ↦ Subtype.ext h2)
      · norm_num at hxz
    exact Subtype.ext ((huniq a).trans (huniq b).symm)
  have hle1 := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

private def fig2VertReflect : Fin 5 → Fin 5 := ![0, 2, 1, 4, 3]

private lemma fig2VertReflect_involutive : Function.Involutive fig2VertReflect := by
  intro i; fin_cases i <;> rfl

private lemma fig2VertReflect_mem_triangles :
    ∀ t : fig2StarMesh.triangles,
      (t : Finset (Fin 5)).image fig2VertReflect ∈ fig2StarMesh.triangles := by
  rintro ⟨t, ht⟩; revert t; decide

private lemma fig2VertReflect_image_involutive (s : Finset (Fin 5)) :
    (s.image fig2VertReflect).image fig2VertReflect = s := by
  ext x; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [fig2VertReflect_involutive z] using hz
  · intro hx; exact ⟨fig2VertReflect x, ⟨x, hx, rfl⟩, fig2VertReflect_involutive x⟩

/-- Reflection involution across the `x`-axis on `fig2StarMesh` fixing `fig2Tri1` and `fig2Tri3`
while swapping `fig2Tri2` and `fig2Tri4`. -/
def fig2ReflectX : fig2StarMesh.triangles ≃ fig2StarMesh.triangles where
  toFun t := ⟨(t : Finset (Fin 5)).image fig2VertReflect, fig2VertReflect_mem_triangles t⟩
  invFun t := ⟨(t : Finset (Fin 5)).image fig2VertReflect, fig2VertReflect_mem_triangles t⟩
  left_inv t := Subtype.ext (fig2VertReflect_image_involutive t.1)
  right_inv t := Subtype.ext (fig2VertReflect_image_involutive t.1)

/-- Full selector `fig2FullSelector` is symmetric under `fig2ReflectX`. -/
theorem fig2StarMesh_full_symmetric :
    IsSymmetricSelector fig2StarMesh fig2ReflectX fig2FullSelector :=
  fun _ ↦ rfl

/-- Opposite-triangle selector `fig2BadSelector` is symmetric under `fig2ReflectX`. -/
theorem fig2StarMesh_bad_symmetric :
    IsSymmetricSelector fig2StarMesh fig2ReflectX fig2BadSelector := by
  intro t
  have hiff : ((fig2ReflectX t : Finset (Fin 5)) = fig2Tri1 ∨
      (fig2ReflectX t : Finset (Fin 5)) = fig2Tri3) ↔
      ((t : Finset (Fin 5)) = fig2Tri1 ∨ (t : Finset (Fin 5)) = fig2Tri3) := by
    rcases t with ⟨t, ht⟩; revert t; decide
  simp only [fig2BadSelector, hiff]

/-- Adjacent two-triangle selector `fig2GoodSelector` is not symmetric under `fig2ReflectX`. -/
theorem fig2StarMesh_good_not_symmetric :
    ¬ IsSymmetricSelector fig2StarMesh fig2ReflectX fig2GoodSelector := by
  intro hSym
  let t2 : fig2StarMesh.triangles := ⟨fig2Tri2, by decide⟩
  let t4 : fig2StarMesh.triangles := ⟨fig2Tri4, by decide⟩
  have hrefl : fig2ReflectX t2 = t4 := Subtype.ext (by decide)
  have h1 : fig2GoodSelector t2 = 1 := by simp [fig2GoodSelector, t2]
  have h0 : fig2GoodSelector t4 = 0 := by
    have hnot : ¬ (fig2Tri4 = fig2Tri1 ∨ fig2Tri4 = fig2Tri2) := by decide
    simp [fig2GoodSelector, t4, hnot]
  have heq := hSym t2
  rw [hrefl, h0, h1] at heq
  norm_num at heq

end Papers.arxiv_2610_28879

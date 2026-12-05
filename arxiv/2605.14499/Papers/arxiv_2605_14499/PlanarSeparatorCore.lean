module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Triangulated Planar Map Fundamental-Cycle Separator

Core combinatorial machinery for the weighted Lipton–Tarjan planar separator theorem under
standard Lean axioms:

1. Full combinatorial triangulation of any finite `IsWagnerPlanar` graph (`|V| ≥ 3`) using
   `WagnerEdgeSurgery`, `PlanarTwoSum`, and `NearTriangulation`.
2. BFS spanning tree of bounded depth and tree even-degree / fundamental-path characterization.
3. Dual cotree construction (`T*`), Euler-formula tree identity, weighted tree centroid via
   total distance potential `Φ(c) = ∑ x, w x * dist c x`, and `1/2`-balanced fundamental-cycle
   separator of size `≤ 3 * D + 1`.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Full Triangulation of Finite Wagner-Planar Graphs -/

section Triangulation

private theorem sameFace_not_symm_of_twoConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (e : G.Dart) :
    ¬ M.SameFace e e.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 e
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame e.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) e).fst = (M.facePerm e).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm e = e.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) e).fst = ((M.facePerm ^ 0) e).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

/-- Every finite Wagner-planar graph on at least `3` vertices extends to a `2`-connected
spanning supergraph admitting a combinatorial `PlanarMap` in which every face is a triangle. -/
theorem exists_triangulated_planarMap {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  classical
  have hcard' : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨G₁, hGG₁, hW₁, h2₁⟩ := exists_twoConnected_isWagnerPlanar_sup hcard' hW
  obtain ⟨G₂, hG₁G₂, _, h2₂, ⟨M₂⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2₁ hW₁
  -- Pick any dart `d₀` of `G₂`.
  have hconn₂ : G₂.Connected := h2₂.connected (by decide)
  obtain ⟨v₀⟩ := hconn₂.nonempty
  have hdeg₀ : 2 ≤ G₂.degree v₀ := h2₂.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := (G₂.degree_pos_iff_exists_adj v₀).mp (by omega)
  let d₀ : G₂.Dart := ⟨(v₀, w₀), hw₀⟩
  -- First pass: triangulate all faces other than `d₀`'s face.
  obtain ⟨G₃, M₃, d₃, hG₂G₃, h2₃, _, _, _, htri₃⟩ := exists_nearTriangulation h2₂ M₂ d₀
  have hnot_symm : ¬ M₃.SameFace d₃.symm d₃ := fun h =>
    sameFace_not_symm_of_twoConnected h2₃ M₃ d₃ h.symm
  have hd₃_symm_tri : (M₃.facePerm ^ 3) d₃.symm = d₃.symm := htri₃ d₃.symm hnot_symm
  -- Second pass: keep `d₃.symm`'s triangular face as outer face and triangulate all other faces.
  obtain ⟨H, MH, dH, hG₃H, h2H, _, _, honOuter, htriH⟩ :=
    exists_nearTriangulation h2₃ M₃ d₃.symm
  -- Show `dH`'s face still has length `3` (`≤ 3` vertices since `onOuter` matches `d₃.symm`).
  obtain ⟨m, hm3, hperH, _, hc_injH, _, hsameH⟩ := MH.exists_faceCycle_enum h2H dH
  have hm_le : m ≤ 3 := by
    let fVert : Fin m → V := fun k => ((MH.facePerm ^ k.val) dH).fst
    have hinj : Function.Injective fVert := hc_injH
    let S3 : Finset V :=
      {d₃.symm.fst, (M₃.facePerm d₃.symm).fst, ((M₃.facePerm ^ 2) d₃.symm).fst}
    have hsub : Finset.univ.image fVert ⊆ S3 := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      have hout : onOuter MH dH (fVert k) :=
        ⟨(MH.facePerm ^ k.val) dH, ⟨(k.val : ℤ), by rw [zpow_natCast]⟩, rfl⟩
      obtain ⟨d', hd'_sf, hd'_fst⟩ := (honOuter _).mp hout
      obtain ⟨t, ht⟩ := hd'_sf
      have hmod : (M₃.facePerm ^ t) d₃.symm = (M₃.facePerm ^ (t % 3).toNat) d₃.symm := by
        have hq : t = 3 * (t / 3) + t % 3 := by omega
        have hnn : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
        conv_lhs => rw [hq, zpow_add, zpow_mul]
        have hp3 : (M₃.facePerm ^ (3 : ℤ)) d₃.symm = d₃.symm := by
          rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; exact hd₃_symm_tri
        have hpinv : (M₃.facePerm ^ (3 : ℤ))⁻¹ d₃.symm = d₃.symm := by
          calc (M₃.facePerm ^ (3 : ℤ))⁻¹ d₃.symm
              = (M₃.facePerm ^ (3 : ℤ))⁻¹ ((M₃.facePerm ^ (3 : ℤ)) d₃.symm) := by rw [hp3]
            _ = d₃.symm := (M₃.facePerm ^ (3 : ℤ)).symm_apply_apply d₃.symm
        have hpow_fix : ∀ z : ℤ, ((M₃.facePerm ^ (3 : ℤ)) ^ z) d₃.symm = d₃.symm := by
          intro z
          refine Int.induction_on z (by simp) ?_ ?_
          · intro n ih; rw [zpow_add_one, Perm.mul_apply, hp3, ih]
          · intro n ih; rw [zpow_sub_one, Perm.mul_apply, hpinv, ih]
        have hcomm : (M₃.facePerm ^ (3 : ℤ)) ^ (t / 3) * M₃.facePerm ^ (t % 3).toNat =
            M₃.facePerm ^ (t % 3).toNat * (M₃.facePerm ^ (3 : ℤ)) ^ (t / 3) := by
          rw [← zpow_mul, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
        rw [show (M₃.facePerm ^ (t % 3)) = M₃.facePerm ^ (t % 3).toNat by
            rw [← zpow_natCast, Int.toNat_of_nonneg hnn],
          hcomm, Perm.mul_apply, hpow_fix]
      have hlt3 : (t % 3).toNat < 3 := by
        have h1 : t % 3 < 3 := Int.emod_lt_of_pos t (by decide)
        have h2 : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
        omega
      rw [← hd'_fst, ← ht, hmod]
      rcases (show (t % 3).toNat = 0 ∨ (t % 3).toNat = 1 ∨ (t % 3).toNat = 2 by omega) with
        hval | hval | hval <;> rw [hval] <;> simp [S3]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hS3_le : S3.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    omega
  have hm_eq : m = 3 := by omega
  have hdH_tri : (MH.facePerm ^ 3) dH = dH := hm_eq ▸ hperH
  refine ⟨H, MH, hGG₁.trans (hG₁G₂.trans (hG₂G₃.trans hG₃H)), h2H, fun d => ?_⟩
  by_cases hsf : MH.SameFace d dH
  · obtain ⟨k, hk⟩ := hsf.symm
    rw [← hk]
    have hcomm : (MH.facePerm ^ 3) * (MH.facePerm ^ k) = (MH.facePerm ^ k) * (MH.facePerm ^ 3) := by
      rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
    rw [← Perm.mul_apply, hcomm, Perm.mul_apply, hdH_tri]
  · exact htriH d hsf

end Triangulation

/-! ### 2. BFS Spanning Tree and Even-Degree Subgraphs of a Tree -/

section TreeHelpers

/-- Every finite connected graph `H` with `∀ v, H.dist r v ≤ D` admits a spanning tree `T ≤ H`
in which every vertex has a `T`-walk to `r` of length at most `D`. -/
private theorem exists_bfs_spanning_tree {V : Type*} [Finite V]
    {H : SimpleGraph V} (hconn : H.Connected) (r : V) {D : ℕ} (hD : ∀ v : V, H.dist r v ≤ D) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧
      ∀ v : V, ∃ p : T.Walk v r, p.length ≤ D := by
  classical
  have := Fintype.ofFinite V
  have hex_parent : ∀ v : V, v ≠ r → ∃ u : V, H.Adj v u ∧ H.dist r u + 1 = H.dist r v := by
    intro v hvr
    have hpos : 0 < H.dist r v := by
      by_contra h0
      have hd0 : H.dist r v = 0 := by omega
      exact hvr ((hconn.dist_eq_zero_iff.mp hd0).symm)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
    cases hrev : p.reverse with
    | nil =>
      have h0 : p.reverse.length = 0 := by rw [hrev]; rfl
      rw [Walk.length_reverse] at h0
      omega
    | @cons _ u _ hadj rest =>
      refine ⟨u, hadj, ?_⟩
      have hlen_rest : rest.length + 1 = H.dist r v := by
        have h0 : p.reverse.length = rest.length + 1 := by rw [hrev]; rfl
        rw [Walk.length_reverse] at h0
        omega
      have hle1 : H.dist r u ≤ rest.length := by
        simpa [dist_comm] using H.dist_le rest
      have hle2 : H.dist r v ≤ H.dist r u + 1 := by
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist r u
        simpa [hq] using H.dist_le (q.concat hadj.symm)
      omega
  let parent : V → V := fun v => if h : v = r then r else (hex_parent v h).choose
  have hparent_adj : ∀ v : V, v ≠ r → H.Adj v (parent v) := fun v h => by
    dsimp only [parent]; rw [dite_eq_right h]; exact (hex_parent v h).choose_spec.1
  have hparent_dist : ∀ v : V, v ≠ r → H.dist r (parent v) + 1 = H.dist r v := fun v h => by
    dsimp only [parent]; rw [dite_eq_right h]; exact (hex_parent v h).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun u v => (u ≠ r ∧ parent u = v) ∨ (v ≠ r ∧ parent v = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
          exact (hparent_adj u hu).ne heq.symm⟩ }
  have hTH : T ≤ H := fun u v h => by
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hparent_adj u hu
    · exact (hparent_adj v hv).symm
  have hwalk : ∀ (k : ℕ) (v : V), H.dist r v = k → ∃ p : T.Walk v r, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvr : v = r := (hconn.dist_eq_zero_iff.mp hv).symm
      subst hvr; exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro v hv
      have hvr : v ≠ r := fun h => by subst h; simp at hv
      have hd_par : H.dist r (parent v) = k := by have := hparent_dist v hvr; omega
      obtain ⟨q, hq⟩ := ih (parent v) hd_par
      have hadjT : T.Adj v (parent v) := Or.inl ⟨hvr, rfl⟩
      exact ⟨Walk.cons hadjT q, by simp [hq]⟩
  have hTconn : T.Connected := by
    have : Nonempty V := ⟨r⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨pu, _⟩ := hwalk (H.dist r u) u rfl
    obtain ⟨pv, _⟩ := hwalk (H.dist r v) v rfl
    exact ⟨pu.append pv.reverse⟩
  have hTedges_le : T.edgeFinset.card + 1 ≤ Fintype.card V := by
    have hsub : T.edgeFinset ⊆ (Finset.univ.erase r).image (fun u => s(u, parent u)) := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hTedges_ge : Fintype.card V ≤ T.edgeFinset.card + 1 := by
    have h := hTconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, show Nat.card T.edgeSet = T.edgeFinset.card by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl] at h
    exact h
  have hTtree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTconn, ?_⟩
    rw [Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := T.edgeSet),
      show Fintype.card T.edgeSet = T.edgeFinset.card by rw [← Set.toFinset_card]; congr 1]
    omega
  refine ⟨T, hTH, hTtree, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hwalk (H.dist r v) v rfl
  exact ⟨p, hp.symm ▸ hD v⟩

/-- Degree of vertex `v` in an edge subset `A : Finset (Sym2 V)`. -/
private def edgeSetDeg {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) (v : V) : ℕ :=
  (A.filter fun e => v ∈ e).card

/-- Every finite edge subset of an acyclic graph in which every vertex has even degree is empty. -/
private theorem edge_sub_tree_even_deg_eq_empty {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsAcyclic) {A : Finset (Sym2 V)}
    (hA : A ⊆ T.edgeFinset) (heven : ∀ v : V, Even (edgeSetDeg A v)) : A = ∅ := by
  classical
  have := Fintype.ofFinite V
  by_contra hne
  obtain ⟨e, heA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  have hFT : F ≤ T := fun u v huv => by
    have hmem : s(u, v) ∈ T.edgeFinset := hA huv.1
    exact T.mem_edgeSet.mp (mem_edgeFinset.mp hmem)
  have hFacyc : F.IsAcyclic := hT.anti hFT
  induction e using Sym2.ind with | _ a b =>
  have habT : T.Adj a b := T.mem_edgeSet.mp (mem_edgeFinset.mp (hA heA))
  have habF : F.Adj a b := ⟨heA, habT.ne⟩
  let C : F.ConnectedComponent := F.connectedComponentMk a
  have hCtree : C.toSimpleGraph.IsTree := hFacyc.isTree_connectedComponent C
  have hbC : b ∈ C.supp := by
    change F.connectedComponentMk b = F.connectedComponentMk a
    exact ConnectedComponent.eq.mpr habF.symm.reachable
  have : Nontrivial C.supp := ⟨⟨⟨a, rfl⟩, ⟨b, hbC⟩, fun h => habT.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨x, hxdeg⟩ := hCtree.exists_vert_degree_one_of_nontrivial
  have hdeg_eq : edgeSetDeg A x.1 = C.toSimpleGraph.degree x := by
    rw [edgeSetDeg, ← C.toSimpleGraph.card_neighborFinset_eq_degree x]
    refine Finset.card_bij (fun e he => ?_) ?_ ?_ ?_
    · have he1 : e ∈ A := (Finset.mem_filter.mp he).1
      have hx_in : x.1 ∈ e := (Finset.mem_filter.mp he).2
      have he_notdiag : ¬ e.IsDiag := T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA he1))
      let y : V := Sym2.Mem.other hx_in
      have heq : s(x.1, y) = e := Sym2.other_spec hx_in
      have hxyF : F.Adj x.1 y :=
        ⟨by change s(x.1, y) ∈ A; rw [heq]; exact he1,
         fun h => he_notdiag (heq ▸ Sym2.mk_isDiag_iff.mpr h)⟩
      have hyC : y ∈ C.supp := by
        have hxC : F.connectedComponentMk x.1 = C := x.2
        change F.connectedComponentMk y = C
        rw [← hxC]
        exact ConnectedComponent.eq.mpr hxyF.symm.reachable
      exact ⟨y, hyC⟩
    · intro e he
      simp only [SimpleGraph.mem_neighborFinset]
      have he1 : e ∈ A := (Finset.mem_filter.mp he).1
      have hx_in : x.1 ∈ e := (Finset.mem_filter.mp he).2
      have he_notdiag : ¬ e.IsDiag := T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA he1))
      have heq : s(x.1, Sym2.Mem.other hx_in) = e := Sym2.other_spec hx_in
      exact ⟨by
          change s(x.1, Sym2.Mem.other hx_in) ∈ A
          rw [heq]; exact he1,
        fun h => he_notdiag (heq ▸ Sym2.mk_isDiag_iff.mpr h)⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hx₁ : x.1 ∈ e₁ := (Finset.mem_filter.mp he₁).2
      have hx₂ : x.1 ∈ e₂ := (Finset.mem_filter.mp he₂).2
      have hy : Sym2.Mem.other hx₁ = Sym2.Mem.other hx₂ := congrArg Subtype.val heq
      rw [← Sym2.other_spec hx₁, ← Sym2.other_spec hx₂, hy]
    · intro y hy
      have hxyF : F.Adj x.1 y.1 := (C.toSimpleGraph.mem_neighborFinset x y).mp hy
      refine ⟨s(x.1, y.1), Finset.mem_filter.mpr ⟨hxyF.1, Sym2.mem_mk_left _ _⟩, ?_⟩
      apply Subtype.ext
      have h := Sym2.other_spec (Sym2.mem_mk_left x.1 y.1)
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (hxyF.ne h1).elim
  have hodd : ¬ Even (edgeSetDeg A x.1) := by rw [hdeg_eq, hxdeg]; decide
  exact hodd (heven x.1)

/-- Degree of every vertex in the edge finset of a simple path `p : G.Walk u v` (`u ≠ v`). -/
private theorem edgeSetDeg_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) (x : V) :
    edgeSetDeg p.edges.toFinset x =
      if x = u ∨ x = v then 1 else if x ∈ p.support then 2 else 0 := by
  classical
  induction p with
  | nil => exact (huv rfl).elim
  | @cons a b c hab rest ih =>
    have hnd : (a :: rest.support).Nodup := hp.support_nodup
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ rest.support := hnd.1
    have hrest_path : rest.IsPath := hp.of_cons
    have he_not : s(a, b) ∉ rest.edges.toFinset := by
      intro hmem
      have h1 := List.mem_toFinset.mp hmem
      exact ha_not (Walk.fst_mem_support_of_mem_edges rest h1)
    have htoFin : (Walk.cons hab rest).edges.toFinset = insert s(a, b) rest.edges.toFinset := by
      simp [Walk.edges_cons]
    have hdeg_ins : edgeSetDeg (insert s(a, b) rest.edges.toFinset) x =
        (if x ∈ (s(a, b) : Sym2 V) then 1 else 0) + edgeSetDeg rest.edges.toFinset x := by
      unfold edgeSetDeg
      rw [Finset.filter_insert]
      split_ifs with hx
      · rw [Finset.card_insert_of_notMem (fun h => he_not (Finset.mem_filter.mp h).1)]; omega
      · omega
    rw [htoFin, hdeg_ins]
    by_cases hbc : b = c
    · subst hbc
      have hrest_nil : rest = Walk.nil := by
        cases rest with
        | nil => rfl
        | cons h1 _ =>
          have hdup := hrest_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hdup
          exact (hdup.1 (Walk.end_mem_support _)).elim
      subst hrest_nil
      simp only [Walk.edges_nil, List.toFinset_nil, edgeSetDeg, Finset.filter_empty,
        Finset.card_empty, Nat.add_zero, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.mem_iff]
      by_cases hxab : x = a ∨ x = b <;> simp [hxab]
    · have ihx := ih hrest_path hbc
      rw [ihx]
      have hxa_not_rest : x = a → x ∉ rest.support := fun h => h ▸ ha_not
      have hxb_mem_rest : b ∈ rest.support := Walk.start_mem_support rest
      simp only [Walk.support_cons, List.mem_cons, Sym2.mem_iff]
      by_cases hxa : x = a
      · subst x
        simp [hab.ne, huv, ha_not]
      · by_cases hxb : x = b
        · subst x
          simp [hxa, hbc, hxb_mem_rest]
        · by_cases hxc : x = c
          · subst x
            simp [hxa, hxb]
          · simp [hxa, hxb, hxc]

/-- In a finite tree `T`, an edge subset `A ⊆ T.edgeFinset` whose odd-degree vertices are
precisely `u` and `v` (`u ≠ v`) is the edge set of the unique `T`-path between `u` and `v`. -/
private theorem edge_sub_tree_eq_path_of_odd_pair {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {A : Finset (Sym2 V)}
    (hA : A ⊆ T.edgeFinset) {u v : V} (huv : u ≠ v)
    (hodd_u : Odd (edgeSetDeg A u)) (hodd_v : Odd (edgeSetDeg A v))
    (heven_other : ∀ x : V, x ≠ u → x ≠ v → Even (edgeSetDeg A x))
    (p : T.Walk u v) (hp : p.IsPath) :
    A = p.edges.toFinset := by
  classical
  let P : Finset (Sym2 V) := p.edges.toFinset
  have hP_sub : P ⊆ T.edgeFinset := fun e he =>
    mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  let D : Finset (Sym2 V) := symmDiff A P
  have hD_sub : D ⊆ T.edgeFinset := fun e he => by
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hA h1
    · exact hP_sub h2
  have hD_even : ∀ x : V, Even (edgeSetDeg D x) := by
    intro x
    have hsplit : edgeSetDeg D x + 2 * edgeSetDeg (A ∩ P) x = edgeSetDeg A x + edgeSetDeg P x := by
      unfold edgeSetDeg
      have hfD : D.filter (fun e => x ∈ e) =
          (A.filter fun e => x ∈ e) \ (P.filter fun e => x ∈ e) ∪
          (P.filter fun e => x ∈ e) \ (A.filter fun e => x ∈ e) := by
        ext e; simp [D, Finset.mem_symmDiff]; tauto
      have hfI : (A ∩ P).filter (fun e => x ∈ e) =
          (A.filter fun e => x ∈ e) ∩ (P.filter fun e => x ∈ e) := by
        ext e; simp; tauto
      rw [hfD, hfI]
      set SA := A.filter (fun e => x ∈ e)
      set SP := P.filter (fun e => x ∈ e)
      have hdisj : Disjoint (SA \ SP) (SP \ SA) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 := Finset.card_sdiff_add_card_inter SA SP
      have h2 := Finset.card_sdiff_add_card_inter SP SA
      rw [Finset.inter_comm SP SA] at h2
      omega
    have hPdeg := edgeSetDeg_path hp huv x
    by_cases hxu : x = u
    · subst x
      have hP1 : edgeSetDeg P u = 1 := by rw [show edgeSetDeg P u = _ from hPdeg]; simp
      rcases hodd_u with ⟨k, hk⟩
      refine ⟨(edgeSetDeg D u) / 2, ?_⟩
      omega
    · by_cases hxv : x = v
      · subst x
        have hP1 : edgeSetDeg P v = 1 := by rw [show edgeSetDeg P v = _ from hPdeg]; simp
        rcases hodd_v with ⟨k, hk⟩
        refine ⟨(edgeSetDeg D v) / 2, ?_⟩
        omega
      · have hPeven : Even (edgeSetDeg P x) := by
          rw [show edgeSetDeg P x = if x = u ∨ x = v then 1 else if x ∈ p.support then 2 else 0
            from hPdeg]
          split_ifs <;> simp_all
        rcases heven_other x hxu hxv with ⟨k₁, hk₁⟩
        rcases hPeven with ⟨k₂, hk₂⟩
        refine ⟨(edgeSetDeg D x) / 2, ?_⟩
        omega
  have hD_empty : D = ∅ := edge_sub_tree_even_deg_eq_empty hT.isAcyclic hD_sub hD_even
  exact symmDiff_eq_bot.mp hD_empty

end TreeHelpers

/-! ### 3. Weighted Tree Centroid via Distance Potential -/

section TreeCentroid

/-- In a finite tree `G` with vertex weights `w : α → ℕ`, there exists a centroid vertex `c`
such that every connected component of `G - {c}` has total weight at most `(∑ x, w x) / 2`. -/
private theorem exists_tree_centroid {α : Type*} [Fintype α] [Nonempty α]
    {G : SimpleGraph α} (hT : G.IsTree) (w : α → ℕ) :
    ∃ c : α, ∀ K : (G.induce ({c}ᶜ : Set α)).ConnectedComponent,
      2 * (∑ x ∈ (Set.toFinite K.supp).toFinset, w x.1) ≤ ∑ x : α, w x := by
  classical
  let Φ : α → ℕ := fun v => ∑ x : α, w x * G.dist v x
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  -- Helper: in a tree, the distance between `u` and `v` equals the length of any `G`-path `p`.
  have hdist_eq_path : ∀ {u v : α} (p : G.Walk u v), p.IsPath → G.dist u v = p.length := by
    intro u v p hp
    obtain ⟨p_min, hp_min⟩ := hT.connected.exists_walk_length_eq_dist u v
    have heq : p_min.bypass = p :=
      (hT.existsUnique_path u v).unique p_min.bypass_isPath hp
    have hle1 : p.length ≤ G.dist u v := by
      rw [← heq, ← hp_min]; exact p_min.length_bypass_le_length
    exact le_antisymm (G.dist_le p) hle1
  -- Helper: lift a `G`-walk avoiding `c` into `G - {c}`.
  let rec liftAvoid : ∀ {a b : α} (q : G.Walk a b) (ha : a ≠ c) (hb : b ≠ c),
      (∀ z ∈ q.support, z ≠ c) →
      (G.induce ({c}ᶜ : Set α)).Walk ⟨a, ha⟩ ⟨b, hb⟩
    | _, _, Walk.nil, _, _, _ => Walk.nil
    | _, _, @Walk.cons _ _ _ v_mid _ hab r, ha, hc, hne =>
      have hb : v_mid ≠ c := hne v_mid (List.mem_cons_of_mem _ (Walk.start_mem_support r))
      have hadj : (G.induce ({c}ᶜ : Set α)).Adj ⟨_, ha⟩ ⟨v_mid, hb⟩ := hab
      Walk.cons hadj (liftAvoid r hb hc fun z hz => hne z (List.mem_cons_of_mem _ hz))
  refine ⟨c, fun K => ?_⟩
  -- Pick a representative `x₀ ∈ K` and find the unique neighbor `c'` of `c` in `K`.
  obtain ⟨⟨x₀, hx₀⟩, hKx₀⟩ := K.exists_rep
  obtain ⟨p₀, hp₀, _⟩ := hT.existsUnique_path c x₀
  cases hp₀_eq : p₀ with
  | nil => exact (hx₀ rfl).elim
  | @cons _ c' _ hcc' rest =>
    have hc'_ne : c' ≠ c := hcc'.ne'
    have hrest_path : rest.IsPath := (hp₀_eq ▸ hp₀).of_cons
    have hc_not_rest : c ∉ rest.support := by
      have hnd := (hp₀_eq ▸ hp₀).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hreach_c'_x₀ : (G.induce ({c}ᶜ : Set α)).Reachable ⟨c', hc'_ne⟩ ⟨x₀, hx₀⟩ :=
      ⟨liftAvoid rest hc'_ne hx₀ fun z hz hzc => hc_not_rest (hzc ▸ hz)⟩
    have hc'_in_K : (G.induce ({c}ᶜ : Set α)).connectedComponentMk ⟨c', hc'_ne⟩ = K := by
      rw [← hKx₀]
      exact ConnectedComponent.eq.mpr hreach_c'_x₀
    let S : Finset α := Finset.univ.filter fun x =>
      ∃ hx : x ≠ c, (G.induce ({c}ᶜ : Set α)).connectedComponentMk ⟨x, hx⟩ = K
    -- For `x ∈ S`, `G.dist c x = G.dist c' x + 1`; for `x ∉ S`, `G.dist c' x = G.dist c x + 1`.
    have hdist_in : ∀ x ∈ S, G.dist c x = G.dist c' x + 1 := by
      intro x hxS
      obtain ⟨hxne, hxK⟩ := (Finset.mem_filter.mp hxS).2
      have hreach_ind : (G.induce ({c}ᶜ : Set α)).Reachable ⟨c', hc'_ne⟩ ⟨x, hxne⟩ :=
        ConnectedComponent.eq.mp (hc'_in_K.trans hxK.symm)
      obtain ⟨q_ind⟩ := hreach_ind
      let q_walk : G.Walk c' x := q_ind.bypass.map (Embedding.induce ({c}ᶜ : Set α)).toHom
      have hq_path : q_walk.IsPath :=
        (Walk.isPath_map_iff_of_injective (f := (Embedding.induce ({c}ᶜ : Set α)).toHom)
          Subtype.val_injective).mpr q_ind.bypass_isPath
      have hc_not_q : c ∉ q_walk.support := by
        intro hc_mem
        have hsup : q_walk.support = q_ind.bypass.support.map Subtype.val :=
          Walk.support_map (Embedding.induce ({c}ᶜ : Set α)).toHom q_ind.bypass
        rw [hsup, List.mem_map] at hc_mem
        obtain ⟨z, _, hzc⟩ := hc_mem
        exact z.2 hzc
      have hcons_path : (Walk.cons hcc' q_walk).IsPath := hq_path.cons hc_not_q
      rw [hdist_eq_path _ hcons_path, hdist_eq_path _ hq_path, Walk.length_cons]
    have hdist_out : ∀ x ∉ S, G.dist c' x = G.dist c x + 1 := by
      intro x hxnotS
      obtain ⟨p_cx, hp_cx, _⟩ := hT.existsUnique_path c x
      have hc'_not_p : c' ∉ p_cx.support := by
        intro hc'_mem
        have hxne : x ≠ c := by
          intro hxc
          subst x
          have hnil : p_cx = Walk.nil := (hT.existsUnique_path c c).unique hp_cx Walk.IsPath.nil
          subst hnil; exact hc'_ne (by simpa using hc'_mem)
        let suf := p_cx.dropUntil c' hc'_mem
        have hc_not_suf : c ∉ suf.support := by
          have hnd := hp_cx.support_nodup
          have htake := p_cx.take_spec hc'_mem
          have hsup_eq :
              (p_cx.takeUntil c' hc'_mem).support ++ suf.support.tail = p_cx.support := by
            rw [← Walk.support_append, htake]
          rw [← hsup_eq, List.nodup_append] at hnd
          have hc_in_take : c ∈ (p_cx.takeUntil c' hc'_mem).support := Walk.start_mem_support _
          have hc_not_tail : c ∉ suf.support.tail := fun h => hnd.2.2 c hc_in_take c h rfl
          have hsuf_eq : suf.support = c' :: suf.support.tail := by
            cases suf <;> simp
          rw [hsuf_eq, List.mem_cons]
          rintro (h | h)
          · exact hc'_ne h.symm
          · exact hc_not_tail h
        have hreach_ind : (G.induce ({c}ᶜ : Set α)).Reachable ⟨c', hc'_ne⟩ ⟨x, hxne⟩ :=
          ⟨liftAvoid suf hc'_ne hxne fun z hz hzc => hc_not_suf (hzc ▸ hz)⟩
        have hxK : (G.induce ({c}ᶜ : Set α)).connectedComponentMk ⟨x, hxne⟩ = K := by
          rw [← hc'_in_K]
          exact ConnectedComponent.eq.mpr hreach_ind.symm
        exact hxnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, hxK⟩)
      have hcons_path : (Walk.cons hcc'.symm p_cx).IsPath := hp_cx.cons hc'_not_p
      rw [hdist_eq_path _ hcons_path, hdist_eq_path _ hp_cx, Walk.length_cons]
    have hΦ_le : Φ c ≤ Φ c' := hc_min c' (Finset.mem_univ c')
    have hΦ_c : Φ c = (∑ x ∈ S, w x * G.dist c' x) + (∑ x ∈ S, w x) +
        (∑ x ∈ Sᶜ, w x * G.dist c x) := by
      dsimp only [Φ]
      rw [← Finset.sum_add_sum_compl S]
      have hS_eq : ∑ x ∈ S, w x * G.dist c x = (∑ x ∈ S, w x * G.dist c' x) + ∑ x ∈ S, w x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hdist_in x hx, mul_add, mul_one]
      rw [hS_eq]
    have hΦ_c' : Φ c' = (∑ x ∈ S, w x * G.dist c' x) +
        (∑ x ∈ Sᶜ, w x * G.dist c x) + (∑ x ∈ Sᶜ, w x) := by
      dsimp only [Φ]
      rw [← Finset.sum_add_sum_compl S]
      have hSc_eq : ∑ x ∈ Sᶜ, w x * G.dist c' x =
          (∑ x ∈ Sᶜ, w x * G.dist c x) + ∑ x ∈ Sᶜ, w x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hdist_out x (Finset.mem_compl.mp hx), mul_add, mul_one]
      rw [hSc_eq, add_assoc]
    have hW : ∑ x ∈ S, w x + ∑ x ∈ Sᶜ, w x = ∑ x : α, w x := Finset.sum_add_sum_compl S w
    have hS_eq_K : ∑ x ∈ (Set.toFinite K.supp).toFinset, w x.1 = ∑ x ∈ S, w x := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Set.Finite.mem_toFinset _).mp hx⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨hxne, hxK⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, hxne⟩, (Set.Finite.mem_toFinset _).mpr hxK, rfl⟩
    rw [hS_eq_K]
    omega

end TreeCentroid

/-! ### 4. Dual Cotree and Fundamental-Cycle `1/2`-Separator on Triangulated Planar Maps -/

section TriangulatedSeparator

/-- For any `2`-coloring `P` of the faces of a combinatorial `PlanarMap`, every vertex has even
degree in the set of boundary edges separating the two color classes. -/
private theorem even_bdry_deg_at_vertex {V : Type*} [Finite V] [DecidableEq V]
    {H : SimpleGraph V} [Fintype H.edgeSet] (M : PlanarMap H)
    (P : Quotient (SameCycle.setoid M.facePerm) → Bool)
    [DecidablePred fun e => ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ P ⟦d⟧ ≠ P ⟦d.symm⟧] (v : V) :
    Even (edgeSetDeg (H.edgeFinset.filter fun e =>
      ∃ d : H.Dart, s(d.fst, d.snd) = e ∧
        P ⟦d⟧ ≠ P ⟦d.symm⟧) v) := by
  classical
  have := Fintype.ofFinite V
  let D : Finset H.Dart := Finset.univ.filter fun d => d.fst = v
  let B : Finset (Sym2 V) := H.edgeFinset.filter fun e =>
    ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ P ⟦d⟧ ≠ P ⟦d.symm⟧
  -- Bijection between `{e ∈ B | v ∈ e}` and `{d ∈ D | P ⟦d⟧ ≠ P ⟦d.symm⟧}`.
  have hcard_eq : edgeSetDeg B v = (D.filter fun d => P ⟦d⟧ ≠ P ⟦d.symm⟧).card := by
    unfold edgeSetDeg
    refine Finset.card_bij (fun e he => ?_) ?_ ?_ ?_
    · have heH : e ∈ H.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hv : v ∈ e := (Finset.mem_filter.mp he).2
      let y : V := Sym2.Mem.other hv
      have heq : s(v, y) = e := Sym2.other_spec hv
      exact ⟨(v, y), H.mem_edgeSet.mp (heq ▸ mem_edgeFinset.mp heH)⟩
    · intro e he
      have heB := (Finset.mem_filter.mp he).1
      have hv := (Finset.mem_filter.mp he).2
      obtain ⟨_, d, hd_eq, hd_ne⟩ := Finset.mem_filter.mp heB
      have heq : s(v, Sym2.Mem.other hv) = e := Sym2.other_spec hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      have hsym : s(d.fst, d.snd) = s(v, Sym2.Mem.other hv) := hd_eq.trans heq.symm
      have hadj_vy : H.Adj v (Sym2.Mem.other hv) := by
        have hmem := mem_edgeFinset.mp (Finset.mem_filter.mp heB).1
        rw [← heq] at hmem
        exact H.mem_edgeSet.mp hmem
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hdeq : d = ⟨(v, Sym2.Mem.other hv), hadj_vy⟩ :=
          Dart.ext _ _ (Prod.ext h1 h2)
        rw [← hdeq]; exact hd_ne
      · have hdeq : d.symm = ⟨(v, Sym2.Mem.other hv), hadj_vy⟩ :=
          Dart.ext _ _ (Prod.ext h2 h1)
        rw [← hdeq, Dart.symm_symm]; exact hd_ne.symm
    · intro e₁ he₁ e₂ he₂ heq
      have hv₁ := (Finset.mem_filter.mp he₁).2
      have hv₂ := (Finset.mem_filter.mp he₂).2
      have hy : Sym2.Mem.other hv₁ = Sym2.Mem.other hv₂ :=
        congrArg (fun d : H.Dart => d.snd) heq
      rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hy]
    · intro d hd
      obtain ⟨hdD, hd_ne⟩ := Finset.mem_filter.mp hd
      have hfst : d.fst = v := (Finset.mem_filter.mp hdD).2
      refine ⟨s(d.fst, d.snd), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr d.adj, d, rfl, hd_ne⟩,
         hfst ▸ Sym2.mem_mk_left _ _⟩, ?_⟩
      apply Dart.ext; apply Prod.ext
      · exact hfst.symm
      · cases hfst
        have h := Sym2.other_spec (Sym2.mem_mk_left d.fst d.snd)
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (d.adj.ne h1).elim
  rw [hcard_eq]
  -- Key identity: `M.rot d = M.facePerm d.symm`, so `⟦M.rot d⟧ = ⟦d.symm⟧`.
  have hrot_face : ∀ d : H.Dart,
      (⟦M.rot d⟧ : Quotient (SameCycle.setoid M.facePerm)) = ⟦d.symm⟧ := fun d =>
    Quotient.sound ⟨(-1 : ℤ), by
      have h : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_apply]
      rw [zpow_neg_one, ← h]
      exact M.facePerm.symm_apply_apply d.symm⟩
  -- Sum over `D` in `ZMod 2`: `∑ d ∈ D, (c d + c (M.rot d)) = 0`.
  let c : H.Dart → ZMod 2 := fun d => if P ⟦d⟧ then 1 else 0
  have hrot_mem : ∀ d ∈ D, M.rot d ∈ D := fun d hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.rot_fst d).trans (Finset.mem_filter.mp hd).2⟩
  have hsum_rot : ∑ d ∈ D, c (M.rot d) = ∑ d ∈ D, c d :=
    Finset.sum_nbij M.rot hrot_mem (fun _ _ _ _ h => M.rot.injective h)
      (fun d hd => ⟨M.rot⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := M.rot_fst (M.rot⁻¹ d); simp at h
        exact h.symm.trans (Finset.mem_filter.mp hd).2⟩, M.rot.apply_symm_apply d⟩)
      (fun _ _ => rfl)
  have hsum_zero : ∑ d ∈ D, (c d + c (M.rot d)) = 0 := by
    rw [Finset.sum_add_distrib, hsum_rot]
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this _
  have hterm : ∀ d ∈ D, c d + c (M.rot d) =
      if P ⟦d⟧ ≠ P ⟦d.symm⟧ then (1 : ZMod 2) else 0 := fun d _ => by
    dsimp only [c]; rw [hrot_face d]
    cases P ⟦d⟧ <;> cases P ⟦d.symm⟧ <;> decide
  have hcast : ((D.filter fun d => P ⟦d⟧ ≠ P ⟦d.symm⟧).card : ZMod 2) = 0 := by
    rw [← hsum_zero, Finset.sum_congr rfl hterm, Finset.sum_boole]
  exact (ZMod.natCast_eq_zero_iff_even).mp hcast

/-- Fundamental-cycle `1/2`-separator on a triangulated `2`-connected `PlanarMap` with a spanning
tree of depth `≤ D`: produces a separator `S` containing `r` with `S.card ≤ 3 * D + 1` such that
every connected component of `H - S` has total `w`-weight at most `W / 2`. -/
theorem exists_triangulated_planarMap_separator {V : Type*} [Fintype V]
    {H : SimpleGraph V} (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    (r : V) {D : ℕ} (hD : ∀ v : V, H.dist r v ≤ D) (w : V → ℕ) :
    ∃ S : Finset V, r ∈ S ∧ S.card ≤ 3 * D + 1 ∧
      ∀ C : (H.induce ((S : Set V)ᶜ)).ConnectedComponent,
        2 * (∑ v ∈ (Set.toFinite C.supp).toFinset, w v.1) ≤ ∑ v : V, w v := by
  classical
  have hconn : H.Connected := h2.connected (by decide)
  obtain ⟨T, hTH, hTtree, hTwalk⟩ := exists_bfs_spanning_tree hconn r hD
  let Face := Quotient (SameCycle.setoid M.facePerm)
  let faceOf : H.Dart → Face := fun d => ⟦d⟧
  -- Non-isolated vertices (since `H` is `2`-connected).
  have hnoiso : ∀ v : V, ∃ u : V, H.Adj v u := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (by have := h2.two_le_degree_of_two v; omega)
  have hneDart : Nonempty H.Dart := by
    obtain ⟨u, hu⟩ := hnoiso r; exact ⟨⟨(r, u), hu⟩⟩
  have : Nonempty Face := ⟨faceOf hneDart.some⟩
  -- Helper: any nontrivial 2-coloring `P` of `Face` has at least one boundary dart.
  have hex_bdry : ∀ P : Face → Bool, (∃ f₁ f₂ : Face, P f₁ ≠ P f₂) →
      ∃ d : H.Dart, P (faceOf d) ≠ P (faceOf d.symm) := by
    intro P ⟨f₁, f₂, hPne⟩
    induction f₁ using Quotient.inductionOn with | _ d₁ =>
    induction f₂ using Quotient.inductionOn with | _ d₂ =>
    -- Walk in `H` from `d₁.fst` to `d₂.fst`; if no dart flips `P`, then `P ∘ faceOf` is constant
    -- around every vertex (since `faceOf (M.rot d) = faceOf d.symm`) and across every edge!
    by_contra hnone
    push Not at hnone
    have hrot_const : ∀ d : H.Dart, P (faceOf (M.rot d)) = P (faceOf d) := fun d => by
      have hf : faceOf (M.rot d) = faceOf d.symm := Quotient.sound ⟨(-1 : ℤ), by
        have h : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_apply]
        rw [zpow_neg_one, ← h]
        exact M.facePerm.symm_apply_apply d.symm⟩
      rw [hf]; exact (hnone d).symm
    have hrot_pow : ∀ (k : ℤ) (d : H.Dart), P (faceOf ((M.rot ^ k) d)) = P (faceOf d) := by
      intro k
      refine Int.induction_on k (fun _ => rfl) ?_ ?_
      · intro n ih d; rw [zpow_add_one, Perm.mul_apply, ih, hrot_const]
      · intro n ih d
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (hrot_const (M.rot⁻¹ d)).symm
    have hsame_fst : ∀ d a : H.Dart, d.fst = a.fst → P (faceOf d) = P (faceOf a) := fun d a h => by
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d a h
      rw [← hk, hrot_pow]
    have hwalk_const : ∀ {u v : V} (p : H.Walk u v) (du dv : H.Dart),
        du.fst = u → dv.fst = v → P (faceOf du) = P (faceOf dv) := by
      intro u v p
      induction p with
      | nil => intro du dv hu hv; exact hsame_fst du dv (hu.trans hv.symm)
      | @cons a b c hab rest ih =>
        intro du dv ha hc
        let dab : H.Dart := ⟨(a, b), hab⟩
        have h1 : P (faceOf du) = P (faceOf dab) := hsame_fst du dab ha
        have h2 : P (faceOf dab) = P (faceOf dab.symm) := hnone dab
        exact h1.trans (h2.trans (ih dab.symm dv rfl hc))
    obtain ⟨p⟩ := hconn d₁.fst d₂.fst
    exact hPne (hwalk_const p d₁ d₂ rfl rfl)
  -- Define dual cotree graph `Tstar` on `Face` using non-tree edges `H \ T`.
  let Tstar : SimpleGraph Face :=
    { Adj := fun f₁ f₂ =>
        f₁ ≠ f₂ ∧ ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧ faceOf d = f₁ ∧ faceOf d.symm = f₂
      symm := ⟨fun f₁ f₂ ⟨hne, d, hnt, h1, h2⟩ =>
        ⟨hne.symm, d.symm, fun h => hnt h.symm, h2, by simpa using h1⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  -- Prove `Tstar` is connected: any nonempty proper union of components would give a nonempty
  -- even-degree boundary contained in `T`, impossible.
  have hTstar_conn : Tstar.Connected := by
    refine ⟨fun f₁ f₂ => ?_⟩
    by_contra hnr
    let P : Face → Bool := fun f => decide (Tstar.Reachable f₁ f)
    have hPne : ∃ a b : Face, P a ≠ P b :=
      ⟨f₁, f₂, by simp [P, hnr]⟩
    let Bdry : Finset (Sym2 V) := H.edgeFinset.filter fun e =>
      ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ P (faceOf d) ≠ P (faceOf d.symm)
    have hBdry_ne : Bdry.Nonempty := by
      obtain ⟨d, hd⟩ := hex_bdry P hPne
      exact ⟨s(d.fst, d.snd), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr d.adj, d, rfl, hd⟩⟩
    have hBdry_sub_T : Bdry ⊆ T.edgeFinset := by
      intro e he
      obtain ⟨_, d, rfl, hd_ne⟩ := Finset.mem_filter.mp he
      by_contra hnt
      have hnt' : ¬ T.Adj d.fst d.snd := fun h => hnt (mem_edgeFinset.mpr h)
      have hne_f : faceOf d ≠ faceOf d.symm := fun h => hd_ne (congrArg P h)
      have hadj_star : Tstar.Adj (faceOf d) (faceOf d.symm) := ⟨hne_f, d, hnt', rfl, rfl⟩
      have hiff : Tstar.Reachable f₁ (faceOf d) ↔ Tstar.Reachable f₁ (faceOf d.symm) :=
        ⟨fun h => h.trans hadj_star.reachable, fun h => h.trans hadj_star.symm.reachable⟩
      exact hd_ne (by simp [P, hiff])
    have hBdry_empty : Bdry = ∅ :=
      edge_sub_tree_even_deg_eq_empty hTtree.isAcyclic hBdry_sub_T
        (even_bdry_deg_at_vertex M P)
    exact Finset.nonempty_iff_ne_empty.mp hBdry_ne hBdry_empty
  -- Euler's formula: `|H.edgeFinset \ T.edgeFinset| + 1 = Fintype.card Face`.
  have hFace_card : (H.edgeFinset \ T.edgeFinset).card + 1 = Fintype.card Face := by
    have hV_orb : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
    have hD_card : Nat.card H.Dart = 2 * H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges]
    have hE_orb : TauCeti.orbitCount H.dartSymmPerm = H.edgeFinset.card := by
      have h2 := H.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
      rw [hD_card] at h2; omega
    have hF_orb : TauCeti.orbitCount (H.dartSymmPerm * M.rot) = Fintype.card Face := by
      have hconj : H.dartSymmPerm * M.rot = H.dartSymmPerm.permCongr M.facePerm := by
        apply Equiv.ext; intro d
        simp [PlanarMap.facePerm_def]
      rw [hconj, Equiv.orbitCount_permCongr, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have heuler := M.euler_eq_two
    rw [hV_orb, hE_orb, hF_orb, hD_card] at heuler
    have hT_card : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
    have hT_sub : T.edgeFinset ⊆ H.edgeFinset := fun e he =>
      mem_edgeFinset.mpr (edgeSet_mono hTH (mem_edgeFinset.mp he))
    have hsdiff := Finset.card_sdiff_of_subset hT_sub
    have hT_le_H : T.edgeFinset.card ≤ H.edgeFinset.card := Finset.card_le_card hT_sub
    omega
  -- Surjection from `H.edgeFinset \ T.edgeFinset` onto `Tstar.edgeFinset`, proving both
  -- `Tstar.IsTree` and uniqueness of the non-tree edge realizing each `Tstar`-edge!
  let nonTree : Finset (Sym2 V) := H.edgeFinset \ T.edgeFinset
  have hnonTree_dart : ∀ e ∈ nonTree, ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ ¬ T.Adj d.fst d.snd := by
    intro e he
    obtain ⟨heH, heT⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with | _ a b =>
    exact ⟨⟨(a, b), H.mem_edgeSet.mp (mem_edgeFinset.mp heH)⟩, rfl,
      fun h => heT (mem_edgeFinset.mpr h)⟩
  let dualEdge : Sym2 V → Sym2 Face := fun e =>
    if h : e ∈ nonTree then
      let d := (hnonTree_dart e h).choose
      s(faceOf d, faceOf d.symm)
    else s(faceOf hneDart.some, faceOf hneDart.some)
  have hdualEdge_eq : ∀ d : H.Dart, ¬ T.Adj d.fst d.snd →
      dualEdge s(d.fst, d.snd) = s(faceOf d, faceOf d.symm) := by
    intro d hnt
    have hmem : s(d.fst, d.snd) ∈ nonTree :=
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr d.adj, fun h => hnt (mem_edgeFinset.mp h)⟩
    dsimp only [dualEdge]; rw [dite_eq_left hmem]
    set d' := (hnonTree_dart s(d.fst, d.snd) hmem).choose
    have hd'_eq : s(d'.fst, d'.snd) = s(d.fst, d.snd) :=
      (hnonTree_dart s(d.fst, d.snd) hmem).choose_spec.1
    rcases Sym2.eq_iff.mp hd'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : d' = d := Dart.ext _ _ (Prod.ext h1 h2)
      rw [this]
    · have : d' = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
      rw [this, Dart.symm_symm, Sym2.eq_swap]
  have hTstar_sub_img : Tstar.edgeFinset ⊆ nonTree.image dualEdge := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ f₁ f₂ =>
    rw [mem_edgeSet] at he
    obtain ⟨_, d, hnt, rfl, rfl⟩ := he
    refine Finset.mem_image.mpr ⟨s(d.fst, d.snd),
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr d.adj, fun h => hnt (mem_edgeFinset.mp h)⟩,
      hdualEdge_eq d hnt⟩
  have hTstar_card_le : Tstar.edgeFinset.card ≤ nonTree.card :=
    (Finset.card_le_card hTstar_sub_img).trans Finset.card_image_le
  have hTstar_card_ge : Fintype.card Face ≤ Tstar.edgeFinset.card + 1 := by
    have h := hTstar_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, show Nat.card Tstar.edgeSet = Tstar.edgeFinset.card by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl] at h
    exact h
  have hFace_card' : nonTree.card + 1 = Fintype.card Face := hFace_card
  have hTstar_card_eq : Tstar.edgeFinset.card = nonTree.card := by omega
  have hTstar_tree : Tstar.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTstar_conn, ?_⟩
    rw [Nat.card_eq_fintype_card (α := Face), Nat.card_eq_fintype_card (α := Tstar.edgeSet),
      show Fintype.card Tstar.edgeSet = Tstar.edgeFinset.card by rw [← Set.toFinset_card]; congr 1]
    omega
  have hdual_inj : Set.InjOn dualEdge (nonTree : Set (Sym2 V)) := by
    have hcard_img : (nonTree.image dualEdge).card = nonTree.card :=
      le_antisymm Finset.card_image_le (hTstar_card_eq ▸ Finset.card_le_card hTstar_sub_img)
    exact Finset.injOn_of_card_image_eq hcard_img
  -- Assign each vertex `v : V` to one incident face `φ v : Face`.
  let φ : V → Face := fun v => faceOf ⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩
  let wF : Face → ℕ := fun f => ∑ v ∈ Finset.univ.filter (fun v => φ v = f), w v
  have hwF_sum : ∑ f : Face, wF f = ∑ v : V, w v := by
    dsimp only [wF]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w
  -- Take a weighted centroid face `f₀` of the cotree `Tstar`.
  obtain ⟨f₀, hf₀⟩ := exists_tree_centroid hTstar_tree wF
  -- Pick a dart `d₀` on `f₀`; its 3 vertices `{v₀, v₁, v₂}` are ALL vertices incident to `f₀`.
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f₀
  let v₀ : V := d₀.fst
  let v₁ : V := (M.facePerm d₀).fst
  let v₂ : V := ((M.facePerm ^ 2) d₀).fst
  have hf₀_verts : ∀ d : H.Dart, faceOf d = f₀ → d.fst = v₀ ∨ d.fst = v₁ ∨ d.fst = v₂ := by
    intro d hd
    have hsc : M.SameFace d₀ d := Quotient.exact (hd₀.trans hd.symm)
    obtain ⟨k, hk⟩ := hsc
    have hmod : (M.facePerm ^ k) d₀ = (M.facePerm ^ (k % 3).toNat) d₀ := by
      have hq : k = 3 * (k / 3) + k % 3 := by omega
      have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      conv_lhs => rw [hq, zpow_add, zpow_mul]
      have hp3 : (M.facePerm ^ (3 : ℤ)) d₀ = d₀ := by
        rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; exact htri d₀
      have hpinv : (M.facePerm ^ (3 : ℤ))⁻¹ d₀ = d₀ := by
        calc (M.facePerm ^ (3 : ℤ))⁻¹ d₀
            = (M.facePerm ^ (3 : ℤ))⁻¹ ((M.facePerm ^ (3 : ℤ)) d₀) := by rw [hp3]
          _ = d₀ := (M.facePerm ^ (3 : ℤ)).symm_apply_apply d₀
      have hpow_fix : ∀ z : ℤ, ((M.facePerm ^ (3 : ℤ)) ^ z) d₀ = d₀ := by
        intro z
        refine Int.induction_on z (by simp) ?_ ?_
        · intro n ih; rw [zpow_add_one, Perm.mul_apply, hp3, ih]
        · intro n ih; rw [zpow_sub_one, Perm.mul_apply, hpinv, ih]
      have hcomm : (M.facePerm ^ (3 : ℤ)) ^ (k / 3) * M.facePerm ^ (k % 3).toNat =
          M.facePerm ^ (k % 3).toNat * (M.facePerm ^ (3 : ℤ)) ^ (k / 3) := by
        rw [← zpow_mul, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
      rw [show (M.facePerm ^ (k % 3)) = M.facePerm ^ (k % 3).toNat by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnn],
        hcomm, Perm.mul_apply, hpow_fix]
    have hlt3 : (k % 3).toNat < 3 := by
      have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      have h2 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      omega
    rw [← hk, hmod]
    rcases (show (k % 3).toNat = 0 ∨ (k % 3).toNat = 1 ∨ (k % 3).toNat = 2 by omega) with
      hval | hval | hval <;> rw [hval]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- Build separator `S` as the union of the `3` BFS-tree paths from `v₀, v₁, v₂` to `r`.
  obtain ⟨p₀, hp₀_len⟩ := hTwalk v₀
  obtain ⟨p₁, hp₁_len⟩ := hTwalk v₁
  obtain ⟨p₂, hp₂_len⟩ := hTwalk v₂
  let q₀ := p₀.bypass
  let q₁ := p₁.bypass
  let q₂ := p₂.bypass
  have hq₀_len : q₀.length ≤ D := p₀.length_bypass_le_length.trans hp₀_len
  have hq₁_len : q₁.length ≤ D := p₁.length_bypass_le_length.trans hp₁_len
  have hq₂_len : q₂.length ≤ D := p₂.length_bypass_le_length.trans hp₂_len
  let S : Finset V := q₀.support.toFinset ∪ q₁.support.toFinset ∪ q₂.support.toFinset
  have hr_S : r ∈ S :=
    Finset.mem_union_left _
      (Finset.mem_union_left _ (List.mem_toFinset.mpr (Walk.end_mem_support _)))
  have hv₀_S : v₀ ∈ S :=
    Finset.mem_union_left _
      (Finset.mem_union_left _ (List.mem_toFinset.mpr (Walk.start_mem_support _)))
  have hv₁_S : v₁ ∈ S :=
    Finset.mem_union_left _
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.start_mem_support _)))
  have hv₂_S : v₂ ∈ S :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.start_mem_support _))
  have hS_card : S.card ≤ 3 * D + 1 := by
    have hcard_le {u : V} (q : T.Walk u r) (hlen : q.length ≤ D) :
        (q.support.toFinset.erase r).card ≤ D := by
      have hr_in : r ∈ q.support.toFinset := List.mem_toFinset.mpr (Walk.end_mem_support q)
      have h1 := Finset.card_erase_of_mem hr_in
      have h2 : q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le _
      rw [Walk.length_support] at h2
      omega
    have hS_erase : S.erase r =
        (q₀.support.toFinset.erase r) ∪ (q₁.support.toFinset.erase r) ∪
          (q₂.support.toFinset.erase r) := by
      ext x; simp [S]; tauto
    have h1 := Finset.card_erase_of_mem hr_S
    rw [hS_erase] at h1
    have h2 :
        ((q₀.support.toFinset.erase r) ∪ (q₁.support.toFinset.erase r) ∪
          (q₂.support.toFinset.erase r)).card ≤
        (q₀.support.toFinset.erase r).card + (q₁.support.toFinset.erase r).card +
          (q₂.support.toFinset.erase r).card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have c0 := hcard_le q₀ hq₀_len
    have c1 := hcard_le q₁ hq₁_len
    have c2 := hcard_le q₂ hq₂_len
    omega
  -- Key separation property: for any component `K` of `Tstar - {f₀}`, every vertex incident to
  -- a boundary edge separating `K` from `Kᶜ` belongs to `S`!
  have hbdry_in_S : ∀ (K : (Tstar.induce ({f₀}ᶜ : Set Face)).ConnectedComponent)
      (d : H.Dart),
      let P : Face → Bool := fun f =>
        decide (∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ = K)
      P (faceOf d) ≠ P (faceOf d.symm) → d.fst ∈ S := by
    intro K d_in P hd_in
    -- Find the unique neighbor `f₁` of `f₀` in `K`.
    obtain ⟨⟨f_rep, hf_rep⟩, hKf_rep⟩ := K.exists_rep
    obtain ⟨p_star, hp_star, _⟩ := hTstar_tree.existsUnique_path f₀ f_rep
    cases hp_star_eq : p_star with
    | nil => exact (hf_rep rfl).elim
    | @cons _ f₁ _ hf₀₁ rest_star =>
      have hf₁_ne : f₁ ≠ f₀ := hf₀₁.ne'
      have hf₀_not_rest : f₀ ∉ rest_star.support := by
        have hnd := (hp_star_eq ▸ hp_star).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hf₁_in_K : (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f₁, hf₁_ne⟩ = K := by
        let rec liftStar : ∀ {a b : Face} (q : Tstar.Walk a b) (ha : a ≠ f₀) (hb : b ≠ f₀),
            (∀ z ∈ q.support, z ≠ f₀) →
            (Tstar.induce ({f₀}ᶜ : Set Face)).Walk ⟨a, ha⟩ ⟨b, hb⟩
          | _, _, Walk.nil, _, _, _ => Walk.nil
          | _, _, @Walk.cons _ _ _ v_mid _ hab r, ha, hb, hne =>
            have hb' : v_mid ≠ f₀ := hne v_mid (List.mem_cons_of_mem _ (Walk.start_mem_support r))
            have hadj : (Tstar.induce ({f₀}ᶜ : Set Face)).Adj ⟨_, ha⟩ ⟨v_mid, hb'⟩ := hab
            Walk.cons hadj (liftStar r hb' hb fun z hz => hne z (List.mem_cons_of_mem _ hz))
        rw [← hKf_rep]
        exact ConnectedComponent.eq.mpr
          ⟨liftStar rest_star hf₁_ne hf_rep fun z hz h => hf₀_not_rest (h ▸ hz)⟩
      -- Any `Tstar`-edge between `K` and `Kᶜ` MUST be `s(f₀, f₁)`.
      have hTstar_cut : ∀ a b : Face, Tstar.Adj a b → P a ≠ P b → s(a, b) = s(f₀, f₁) := by
        intro a b hab hPab
        -- One of `a, b` must equal `f₀` (else `a, b` are adjacent in `Tstar - f₀`, so `P a = P b`).
        have h0 : a = f₀ ∨ b = f₀ := by
          by_contra hneither; push Not at hneither
          have hreach : (Tstar.induce ({f₀}ᶜ : Set Face)).Reachable
              ⟨a, hneither.1⟩ ⟨b, hneither.2⟩ := Adj.reachable hab
          have hmk : (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨a, hneither.1⟩ =
              (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨b, hneither.2⟩ :=
            ConnectedComponent.eq.mpr hreach
          exact hPab (by simp [P, hneither.1, hneither.2, hmk])
        -- And the other must lie in `K`, hence equals `f₁` (since `Tstar` is a tree!).
        have huniq_nb : ∀ z : Face, Tstar.Adj f₀ z →
            (∃ hz : z ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨z, hz⟩ = K) →
            z = f₁ := by
          intro z hfz ⟨hzne, hzK⟩
          by_contra hzf₁
          have hreach_z : (Tstar.induce ({f₀}ᶜ : Set Face)).Reachable ⟨z, hzne⟩ ⟨f₁, hf₁_ne⟩ :=
            ConnectedComponent.eq.mp (hzK.trans hf₁_in_K.symm)
          obtain ⟨qz⟩ := hreach_z
          let qz_walk : Tstar.Walk z f₁ :=
            qz.bypass.map (Embedding.induce ({f₀}ᶜ : Set Face)).toHom
          have hqz_path : qz_walk.IsPath :=
            (Walk.isPath_map_iff_of_injective (f := (Embedding.induce ({f₀}ᶜ : Set Face)).toHom)
              Subtype.val_injective).mpr qz.bypass_isPath
          have hf₀_not_qz : f₀ ∉ qz_walk.support := by
            intro hmem
            have hsup : qz_walk.support = qz.bypass.support.map Subtype.val :=
              Walk.support_map (Embedding.induce ({f₀}ᶜ : Set Face)).toHom qz.bypass
            rw [hsup, List.mem_map] at hmem
            obtain ⟨y, _, hy⟩ := hmem; exact y.2 hy
          have hp1 : (Walk.cons hfz qz_walk).IsPath := hqz_path.cons hf₀_not_qz
          have hp2 : (Walk.cons hf₀₁ Walk.nil).IsPath :=
            Walk.IsPath.nil.cons (by simp [hf₁_ne.symm])
          have heq := (hTstar_tree.existsUnique_path f₀ f₁).unique hp1 hp2
          have : z = f₁ := by
            have := congrArg Walk.snd heq; simpa using this
          exact hzf₁ this
        rcases h0 with ha0 | hb0
        · subst a
          have hbK : ∃ hb : b ≠ f₀,
              (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨b, hb⟩ = K := by
            have hPf0 : P f₀ = false := by simp [P]
            have hPb : P b = true := by cases h : P b <;> simp_all
            exact of_decide_eq_true hPb
          rw [huniq_nb b hab hbK]
        · subst b
          have haK : ∃ ha : a ≠ f₀,
              (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨a, ha⟩ = K := by
            have hPf0 : P f₀ = false := by simp [P]
            have hPa : P a = true := by cases h : P a <;> simp_all
            exact of_decide_eq_true hPa
          rw [huniq_nb a hab.symm haK, Sym2.eq_swap]
      -- Get the UNIQUE non-tree dart `d_star` realizing `s(f₀, f₁)`.
      obtain ⟨_, d_star, hd_star_nt, hd_star_f0, hd_star_f1⟩ := hf₀₁
      let e_star : Sym2 V := s(d_star.fst, d_star.snd)
      have he_star_nt : e_star ∈ nonTree :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr d_star.adj,
          fun h => hd_star_nt (mem_edgeFinset.mp h)⟩
      let Bdry : Finset (Sym2 V) := H.edgeFinset.filter fun e =>
        ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ P (faceOf d) ≠ P (faceOf d.symm)
      have he_star_in : e_star ∈ Bdry := by
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr d_star.adj, d_star, rfl, ?_⟩
        rw [hd_star_f0, hd_star_f1]
        have hPf0 : P f₀ = false := by simp [P]
        have hPf1 : P f₁ = true := decide_eq_true ⟨hf₁_ne, hf₁_in_K⟩
        simp [hPf0, hPf1]
      -- Every edge of `Bdry \ {e_star}` MUST lie in `T.edgeFinset`!
      have hBdry_erase_T : Bdry.erase e_star ⊆ T.edgeFinset := by
        intro e he
        obtain ⟨hne_e, heB⟩ := Finset.mem_erase.mp he
        obtain ⟨heH, d, rfl, hd_ne⟩ := Finset.mem_filter.mp heB
        by_contra hnt
        have hnt' : ¬ T.Adj d.fst d.snd := fun h => hnt (mem_edgeFinset.mpr h)
        have hmem_nt : s(d.fst, d.snd) ∈ nonTree := Finset.mem_sdiff.mpr ⟨heH, hnt⟩
        have hadj_st : Tstar.Adj (faceOf d) (faceOf d.symm) :=
          ⟨fun h => hd_ne (congrArg P h), d, hnt', rfl, rfl⟩
        have hcut := hTstar_cut (faceOf d) (faceOf d.symm) hadj_st hd_ne
        have hdeq : dualEdge s(d.fst, d.snd) = dualEdge e_star := by
          rw [hdualEdge_eq d hnt', hdualEdge_eq d_star hd_star_nt, hd_star_f0, hd_star_f1, hcut]
        exact hne_e (hdual_inj hmem_nt he_star_nt hdeq)
      -- By `edge_sub_tree_eq_path_of_odd_pair`, `Bdry.erase e_star` equals the unique `T`-path
      -- between `d_star.fst` and `d_star.snd`!
      have hdeg_erase : ∀ x : V, edgeSetDeg Bdry x =
          (if x = d_star.fst ∨ x = d_star.snd then 1 else 0) +
            edgeSetDeg (Bdry.erase e_star) x := by
        intro x
        unfold edgeSetDeg
        have h1 : (Bdry.filter fun e => x ∈ e) =
            if x ∈ e_star then insert e_star ((Bdry.erase e_star).filter fun e => x ∈ e)
            else (Bdry.erase e_star).filter fun e => x ∈ e := by
          split_ifs with hx
          · ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨heB, hxe⟩
              by_cases h : e = e_star
              · exact Or.inl h
              · exact Or.inr ⟨⟨h, heB⟩, hxe⟩
            · rintro (rfl | ⟨⟨_, heB⟩, hxe⟩)
              · exact ⟨he_star_in, hx⟩
              · exact ⟨heB, hxe⟩
          · ext e; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨heB, hxe⟩; exact ⟨⟨fun h => hx (h ▸ hxe), heB⟩, hxe⟩
            · rintro ⟨⟨_, heB⟩, hxe⟩; exact ⟨heB, hxe⟩
        rw [h1]
        have hmem_iff : x ∈ e_star ↔ x = d_star.fst ∨ x = d_star.snd := Sym2.mem_iff
        by_cases hx : x ∈ e_star
        · rw [ite_eq_left hx, ite_eq_left (hmem_iff.mp hx),
            Finset.card_insert_of_notMem (by simp)]; omega
        · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hmem_iff.mpr h))]; omega
      obtain ⟨p_uv, hp_uv, _⟩ := hTtree.existsUnique_path d_star.fst d_star.snd
      have hBdry_eq : Bdry.erase e_star = p_uv.edges.toFinset := by
        refine edge_sub_tree_eq_path_of_odd_pair hTtree hBdry_erase_T d_star.adj.ne
          ?_ ?_ ?_ p_uv hp_uv
        · have hev := even_bdry_deg_at_vertex M P d_star.fst
          have hd := hdeg_erase d_star.fst
          rcases hev with ⟨k, hk⟩
          change edgeSetDeg Bdry d_star.fst = k + k at hk
          refine ⟨k - 1, ?_⟩; simp at hd; omega
        · have hev := even_bdry_deg_at_vertex M P d_star.snd
          have hd := hdeg_erase d_star.snd
          rcases hev with ⟨k, hk⟩
          change edgeSetDeg Bdry d_star.snd = k + k at hk
          refine ⟨k - 1, ?_⟩; simp at hd; omega
        · intro x hxu hxv
          have hev := even_bdry_deg_at_vertex M P x
          have hd := hdeg_erase x
          simp only [hxu, hxv, or_self, ↓reduceIte, zero_add] at hd
          exact hd ▸ hev
      -- Both `d_star.fst` and `d_star.snd` are vertices of `f₀`, hence in `{v₀, v₁, v₂}`!
      have hds_fst : d_star.fst = v₀ ∨ d_star.fst = v₁ ∨ d_star.fst = v₂ :=
        hf₀_verts d_star hd_star_f0
      have hds_snd : d_star.snd = v₀ ∨ d_star.snd = v₁ ∨ d_star.snd = v₂ := by
        have hfp : faceOf (M.facePerm d_star) = f₀ := by
          rw [← hd_star_f0]
          exact Quotient.sound ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply _⟩
        have hv := hf₀_verts (M.facePerm d_star) hfp
        rwa [M.facePerm_fst] at hv
      -- And the unique `T`-path `p_uv` lies inside `path_T(u, r) ∪ path_T(v, r) ⊆ S`!
      have hp_uv_sub_S : ∀ x ∈ p_uv.support, x ∈ S := by
        have hpath_to_r : ∀ y : V, y = v₀ ∨ y = v₁ ∨ y = v₂ →
            ∃ q : T.Walk y r, ∀ z ∈ q.support, z ∈ S := by
          rintro y (rfl | rfl | rfl)
          · exact ⟨q₀, fun z hz => Finset.mem_union_left _
              (Finset.mem_union_left _ (List.mem_toFinset.mpr hz))⟩
          · exact ⟨q₁, fun z hz => Finset.mem_union_left _
              (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))⟩
          · exact ⟨q₂, fun z hz => Finset.mem_union_right _ (List.mem_toFinset.mpr hz)⟩
        obtain ⟨qu, hqu⟩ := hpath_to_r d_star.fst hds_fst
        obtain ⟨qv, hqv⟩ := hpath_to_r d_star.snd hds_snd
        let comb := (qu.append qv.reverse).toPath
        have heq_p : p_uv = comb.val :=
          (hTtree.existsUnique_path d_star.fst d_star.snd).unique hp_uv comb.property
        intro x hx
        rw [heq_p] at hx
        have hmem := Walk.support_toPath_subset_support (qu.append qv.reverse) hx
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
        exact hmem.elim (hqu x) (hqv x)
      -- Now `s(d_in.fst, d_in.snd) ∈ Bdry`, so either it equals `e_star` or it lies in
      -- `p_uv.edges`.
      have hdin_in : s(d_in.fst, d_in.snd) ∈ Bdry :=
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr d_in.adj, d_in, rfl, hd_in⟩
      by_cases heq : s(d_in.fst, d_in.snd) = e_star
      · have hmem : d_in.fst ∈ e_star := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h1 | h1
        · rw [h1]; exact hp_uv_sub_S _ (Walk.start_mem_support p_uv)
        · rw [h1]; exact hp_uv_sub_S _ (Walk.end_mem_support p_uv)
      · have hmem_er : s(d_in.fst, d_in.snd) ∈ p_uv.edges := by
          rw [← List.mem_toFinset, ← hBdry_eq]
          exact Finset.mem_erase.mpr ⟨heq, hdin_in⟩
        exact hp_uv_sub_S _ (Walk.fst_mem_support_of_mem_edges p_uv hmem_er)
  -- Conclude: for every `x ∉ S`, ALL darts out of `x` have faces in the SAME component of
  -- `Tstar - {f₀}`, and adjacent vertices in `H - S` share that component!
  have hnot_f0 : ∀ (x : V), x ∉ S → ∀ d : H.Dart, d.fst = x → faceOf d ≠ f₀ := by
    intro x hxS d hfst hf0
    rcases hf₀_verts d hf0 with h | h | h
    · exact hxS (hfst ▸ h ▸ hv₀_S)
    · exact hxS (hfst ▸ h ▸ hv₁_S)
    · exact hxS (hfst ▸ h ▸ hv₂_S)
  let compOf (x : V) (hx : x ∉ S) : (Tstar.induce ({f₀}ᶜ : Set Face)).ConnectedComponent :=
    (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
      ⟨φ x, hnot_f0 x hx _ rfl⟩
  have hdart_comp : ∀ (x : V) (hx : x ∉ S) (d : H.Dart) (hfst : d.fst = x),
      (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
        ⟨faceOf d, hnot_f0 x hx d hfst⟩ = compOf x hx := by
    intro x hx d hfst
    let d_ref : H.Dart := ⟨(x, (hnoiso x).choose), (hnoiso x).choose_spec⟩
    -- All `M.rot`-steps around `x` stay in the same component of `Tstar - {f₀}`!
    have hstep : ∀ (d' : H.Dart) (hfst' : d'.fst = x),
        (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
          ⟨faceOf (M.rot d'), hnot_f0 x hx (M.rot d') ((M.rot_fst d').trans hfst')⟩ =
        (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
          ⟨faceOf d', hnot_f0 x hx d' hfst'⟩ := by
      intro d' hfst'
      set K := (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
        ⟨faceOf d', hnot_f0 x hx d' hfst'⟩
      have hsame_P : (decide (∃ hf : faceOf d' ≠ f₀,
          (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨faceOf d', hf⟩ = K)) =
          (decide (∃ hf : faceOf d'.symm ≠ f₀,
          (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨faceOf d'.symm, hf⟩ = K)) := by
        by_contra hne
        exact hx (hfst' ▸ hbdry_in_S K d' hne)
      have htrue : (decide (∃ hf : faceOf d' ≠ f₀,
          (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨faceOf d', hf⟩ = K)) = true :=
        decide_eq_true ⟨hnot_f0 x hx d' hfst', rfl⟩
      rw [htrue] at hsame_P
      obtain ⟨hsym_ne, hsym_K⟩ := of_decide_eq_true hsame_P.symm
      have hrot_f : faceOf (M.rot d') = faceOf d'.symm := Quotient.sound ⟨(-1 : ℤ), by
        have h : M.facePerm d'.symm = M.rot d' := by simp [PlanarMap.facePerm_apply]
        rw [zpow_neg_one, ← h]
        exact M.facePerm.symm_apply_apply d'.symm⟩
      have heq_sub : (⟨faceOf (M.rot d'), hnot_f0 x hx (M.rot d') ((M.rot_fst d').trans hfst')⟩ :
          ({f₀}ᶜ : Set Face)) = ⟨faceOf d'.symm, hsym_ne⟩ := Subtype.ext hrot_f
      rw [heq_sub, hsym_K]
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d_ref d hfst.symm
    have hfz : ∀ (t : ℤ) (a : H.Dart), ((M.rot ^ t) a).fst = a.fst := fun t =>
      Int.induction_on t (fun _ => rfl)
        (fun n ih a => by rw [zpow_add_one, Perm.mul_apply, ih, M.rot_fst])
        (fun n ih a => by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          simpa using (M.rot_fst (M.rot⁻¹ a)).symm)
    have hpow : ∀ (z : ℤ) (d' : H.Dart) (h' : d'.fst = x),
        (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk
          ⟨faceOf ((M.rot ^ z) d'), hnot_f0 x hx _ ((hfz z d').trans h')⟩ =
        (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨faceOf d', hnot_f0 x hx d' h'⟩ := by
      intro z
      refine Int.induction_on z (fun d' h' => rfl) ?_ ?_
      · intro n ih d' h'
        have heq_d : (M.rot ^ ((n : ℤ) + 1)) d' = (M.rot ^ (n : ℤ)) (M.rot d') := by
          rw [zpow_add_one, Perm.mul_apply]
        have hsub_eq :
            (⟨faceOf ((M.rot ^ ((n : ℤ) + 1)) d'),
              hnot_f0 x hx _ ((hfz ((n : ℤ) + 1) d').trans h')⟩ : ({f₀}ᶜ : Set Face)) =
            ⟨faceOf ((M.rot ^ (n : ℤ)) (M.rot d')),
              hnot_f0 x hx _ ((hfz n (M.rot d')).trans ((M.rot_fst d').trans h'))⟩ :=
          Subtype.ext (congrArg faceOf heq_d)
        rw [hsub_eq, ih (M.rot d') ((M.rot_fst d').trans h'), hstep d' h']
      · intro n ih d' h'
        have hinv_fst : (M.rot⁻¹ d').fst = x := by
          have := M.rot_fst (M.rot⁻¹ d'); simp at this; exact this.symm.trans h'
        have heq_d : (M.rot ^ (-(n : ℤ) - 1)) d' = (M.rot ^ (-(n : ℤ))) (M.rot⁻¹ d') := by
          rw [zpow_sub_one, Perm.mul_apply]
        have hsub_eq :
            (⟨faceOf ((M.rot ^ (-(n : ℤ) - 1)) d'),
              hnot_f0 x hx _ ((hfz (-(n : ℤ) - 1) d').trans h')⟩ : ({f₀}ᶜ : Set Face)) =
            ⟨faceOf ((M.rot ^ (-(n : ℤ))) (M.rot⁻¹ d')),
              hnot_f0 x hx _ ((hfz (-(n : ℤ)) (M.rot⁻¹ d')).trans hinv_fst)⟩ :=
          Subtype.ext (congrArg faceOf heq_d)
        rw [hsub_eq, ih (M.rot⁻¹ d') hinv_fst]
        have h1 := hstep (M.rot⁻¹ d') hinv_fst
        have hsub2 :
            (⟨faceOf (M.rot (M.rot⁻¹ d')),
              hnot_f0 x hx _ ((M.rot_fst _).trans hinv_fst)⟩ : ({f₀}ᶜ : Set Face)) =
            ⟨faceOf d', hnot_f0 x hx d' h'⟩ :=
              Subtype.ext (congrArg faceOf (M.rot.apply_symm_apply d'))
        rw [hsub2] at h1
        exact h1.symm
    have hpk := hpow k d_ref rfl
    have heq_sub : (⟨faceOf d, hnot_f0 x hx d hfst⟩ : ({f₀}ᶜ : Set Face)) =
        ⟨faceOf ((M.rot ^ k) d_ref), hnot_f0 x hx _ ((hfz k d_ref).trans rfl)⟩ :=
      Subtype.ext (congrArg faceOf hk.symm)
    rw [heq_sub]
    exact hpk
  have hadj_comp : ∀ {u v : {x : V // x ∉ S}}, (H.induce ((S : Set V)ᶜ)).Adj u v →
      compOf u.1 u.2 = compOf v.1 v.2 := by
    intro u v huv
    let d : H.Dart := ⟨(u.1, v.1), huv⟩
    have h1 := hdart_comp u.1 u.2 d rfl
    have h2 := hdart_comp v.1 v.2 (M.facePerm d) (M.facePerm_fst d)
    have hfeq : faceOf (M.facePerm d) = faceOf d :=
      Quotient.sound ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply d⟩
    have hsub : (⟨faceOf (M.facePerm d), hnot_f0 v.1 v.2 (M.facePerm d) (M.facePerm_fst d)⟩ :
        ({f₀}ᶜ : Set Face)) = ⟨faceOf d, hnot_f0 u.1 u.2 d rfl⟩ := Subtype.ext hfeq
    rw [← h1, ← h2, hsub]
  have hreach_comp : ∀ {u v : {x : V // x ∉ S}}, (H.induce ((S : Set V)ᶜ)).Reachable u v →
      compOf u.1 u.2 = compOf v.1 v.2 := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj_comp hab).trans ih
  refine ⟨S, hr_S, hS_card, fun C => ?_⟩
  obtain ⟨u₀, hu₀⟩ := C.exists_rep
  let K := compOf u₀.1 u₀.2
  have hC_eq : ∑ v ∈ (Set.toFinite C.supp).toFinset, w v.1 =
      ∑ v ∈ Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ S, (H.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C), w v := by
    refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, (Set.Finite.mem_toFinset _).mp hv⟩
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v, hvS⟩, (Set.Finite.mem_toFinset _).mpr hvC, rfl⟩
  have hK_eq : ∑ f ∈ (Set.toFinite K.supp).toFinset, wF f.1 =
      ∑ f ∈ Finset.univ.filter (fun f : Face =>
        ∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ = K),
        wF f := by
    refine Finset.sum_bij (fun f _ => f.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2, (Set.Finite.mem_toFinset _).mp hf⟩
    · intro f₁ _ f₂ _ h; exact Subtype.ext h
    · intro f hf
      obtain ⟨hf0, hfK⟩ := (Finset.mem_filter.mp hf).2
      exact ⟨⟨f, hf0⟩, (Set.Finite.mem_toFinset _).mpr hfK, rfl⟩
  have hsub_faces :
      Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ S, (H.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) ⊆
      (Finset.univ.filter fun f : Face =>
        ∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ = K).biUnion
        fun f => Finset.univ.filter fun v : V => φ v = f := by
    intro v hv
    obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
    have hreach : (H.induce ((S : Set V)ᶜ)).Reachable ⟨v, hvS⟩ u₀ :=
      ConnectedComponent.eq.mp (hvC.trans hu₀.symm)
    have hcomp_eq : compOf v hvS = K := hreach_comp hreach
    refine Finset.mem_biUnion.mpr ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hnot_f0 v hvS _ rfl, hcomp_eq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hsum_le :
      ∑ v ∈ Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ S, (H.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C), w v ≤
      ∑ f ∈ Finset.univ.filter (fun f : Face =>
        ∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ = K),
        wF f := by
    calc _ ≤ ∑ v ∈ (Finset.univ.filter fun f : Face =>
              ∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ =
                K).biUnion
              (fun f => Finset.univ.filter fun v : V => φ v = f), w v :=
            Finset.sum_le_sum_of_subset hsub_faces
      _ = ∑ f ∈ Finset.univ.filter (fun f : Face =>
              ∃ hf : f ≠ f₀, (Tstar.induce ({f₀}ᶜ : Set Face)).connectedComponentMk ⟨f, hf⟩ = K),
              wF f := by
            rw [Finset.sum_biUnion]
            intro f₁ _ f₂ _ hne
            exact Finset.disjoint_left.mpr fun v h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcent := hf₀ K
  rw [hwF_sum, hK_eq] at hcent
  rw [hC_eq]
  omega

end TriangulatedSeparator

end Papers.arxiv_2605_14499

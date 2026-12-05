module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.WiPSForgetStep
import Mathlib.Tactic

/-!
# WiPS Join-Bag Structural, Disjointness, and Edge-Sharing Invariants

This module proves the twelve structural, vertex-disjointness, and shared-edge invariants of
`stepJoin` (`WipsJoinStruct`), factored out from the peeling and coface-degree proofs in
`WiPSJoinStep.lean` (`00ARXIVmain.tex:2336-2390`).
-/

public section

namespace Papers.arxiv_2603_05406

/-! #### Preservation across `.join` and the full induction `wipsBuild_invariant` -/

theorem filter_biUnion_eq_singleton_or_empty {α β : Type*} [DecidableEq α]
    (I : Finset β) (f : β → Finset α) (p : α → Prop) [DecidablePred p]
    (huniq : ∀ x₁ ∈ I, ∀ x₂ ∈ I,
      (f x₁).filter p ≠ ∅ → (f x₂).filter p ≠ ∅ → x₁ = x₂) :
    (I.biUnion f).filter p = ∅ ∨ ∃ x ∈ I, (I.biUnion f).filter p = (f x).filter p := by
  by_cases hemp : ∀ x ∈ I, (f x).filter p = ∅
  · left
    rw [Finset.filter_eq_empty_iff]
    intro a ha hp
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
    have := hemp x hx
    rw [Finset.filter_eq_empty_iff] at this
    exact this hax hp
  · push Not at hemp
    obtain ⟨x, hx, hne⟩ := hemp
    right
    refine ⟨x, hx, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨y, hy, hay⟩, hp⟩
      have hney : (f y).filter p ≠ ∅ :=
        Finset.Nonempty.ne_empty ⟨a, Finset.mem_filter.mpr ⟨hay, hp⟩⟩
      have hyx : y = x := huniq y hy x hx hney hne.ne_empty
      exact ⟨hyx ▸ hay, hp⟩
    · rintro ⟨hax, hp⟩
      exact ⟨⟨x, hx, hax⟩, hp⟩

theorem idxOf_ne_of_nodup {V : Type*} [DecidableEq V] {l : List V} (_hnd : l.Nodup)
    {x₁ x₂ : V} (h₁ : x₁ ∈ l) (h₂ : x₂ ∈ l) (hne : x₁ ≠ x₂) :
    l.idxOf x₁ ≠ l.idxOf x₂ := by
  intro heq
  have hi₁ : l.idxOf x₁ < l.length := List.idxOf_lt_length_of_mem h₁
  have hi₂ : l.idxOf x₂ < l.length := List.idxOf_lt_length_of_mem h₂
  have hget₁ : l[l.idxOf x₁] = x₁ := List.getElem_idxOf hi₁
  have hget₂ : l[l.idxOf x₂] = x₂ := List.getElem_idxOf hi₂
  have heq_get : l[l.idxOf x₁] = l[l.idxOf x₂] :=
    congrArg (fun i : Fin l.length => l[i.1])
      (Fin.ext (a := ⟨l.idxOf x₁, hi₁⟩) (b := ⟨l.idxOf x₂, hi₂⟩) heq)
  exact hne (hget₁.symm.trans (heq_get.trans hget₂))


/-- Structural, disjointness, and shared-edge clauses of `WipsInvariant` at a `.join` bag. -/
structure WipsJoinStruct {V : Type*} [DecidableEq V] (l r : EdgeNiceTree V) (base : ℕ)
    (S : WipsState V base) : Prop where
  empty_outside : ∀ w, w ∉ (EdgeNiceTree.join l r).subtreeVerts →
    S.lockTri w = ∅ ∧ S.fuseTri w = ∅ ∧ S.lockOutCircles w = ∅ ∧ S.fuseInPins w = ∅
  edgeCyl_outside : ∀ a b, ¬ (EdgeNiceTree.join l r).processedGraph.Adj a b → S.edgeCyl a b = ∅
  tri_bounds : ∀ w τ, τ ∈ S.vertexTris w → τ.card = 3 ∧ ∀ z ∈ τ, base ≤ z ∧ z < S.top
  outCircles_bounds : ∀ w P, P ∈ S.lockOutCircles w →
    (∀ z ∈ P.verts, base ≤ z ∧ z < S.top) ∧
    Disjoint P.verts (S.lockBdry w).verts ∧
    (w ∈ (EdgeNiceTree.join l r).bag → Disjoint P.verts (S.fuseBdry w).verts)
  inPins_valid : ∀ v p, p ∈ S.fuseInPins v →
    (EdgeNiceTree.join l r).processedGraph.Adj p.1 v ∧ p.2 ∈ S.lockOutCircles p.1 ∧
    Disjoint p.2.verts (S.fuseBdry v).verts
  detonator_mem : ∀ w ∈ (EdgeNiceTree.join l r).subtreeVerts, S.detonator w ∈ S.lockTri w
  bdry_eq_forgotten : ∀ w ∈ (EdgeNiceTree.join l r).subtreeVerts,
    w ∉ (EdgeNiceTree.join l r).bag → S.lockBdry w = S.fuseBdry w
  lockVerts_disj : ∀ w₁ ∈ (EdgeNiceTree.join l r).subtreeVerts,
    ∀ w₂ ∈ (EdgeNiceTree.join l r).subtreeVerts, w₁ ≠ w₂ →
      Disjoint (S.lockVerts w₁) (S.lockVerts w₂)
  fuseVerts_disj : ∀ w₁ ∈ (EdgeNiceTree.join l r).subtreeVerts,
    ∀ w₂ ∈ (EdgeNiceTree.join l r).subtreeVerts, w₁ ≠ w₂ →
      Disjoint (S.fuseVerts w₁) (S.fuseVerts w₂)
  activeBdry_disj : ∀ w ∈ (EdgeNiceTree.join l r).bag,
    (∀ v ∈ (EdgeNiceTree.join l r).subtreeVerts, Disjoint (S.lockBdry w).verts (S.fuseVerts v)) ∧
    (∀ u ∈ (EdgeNiceTree.join l r).subtreeVerts, Disjoint (S.fuseBdry w).verts (S.lockVerts u))
  pieces_disj : (∀ w, Disjoint (S.lockTri w) (S.fuseTri w)) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (S.vertexTris w₁) (S.vertexTris w₂))
  lock_fuse_shared : ∀ u v, ∀ τ₁ ∈ S.lockTri u, ∀ τ₂ ∈ S.fuseTri v, ∀ e : Finset ℕ,
    e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ →
      (u = v ∧ u ∉ (EdgeNiceTree.join l r).bag ∧ e ∈ (S.lockBdry u).edges) ∨
      (u ≠ v ∧ ∃ P, (u, P) ∈ S.fuseInPins v ∧ P ∈ S.lockOutCircles u ∧ e ∈ P.edges)

theorem wipsJoinStruct_stepJoin {V : Type*} [DecidableEq V]
    {l r : EdgeNiceTree V} {base : ℕ}
    {sl : WipsState V base} {sr : WipsState V sl.top}
    (hbag_eq : l.bag = r.bag)
    (hdisj_sub : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts)
    (hl_val : l.Valid) (hr_val : r.Valid)
    (ihl : WipsInvariant l base sl) (ihr : WipsInvariant r sl.top sr) :
    WipsJoinStruct l r base (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr) := by
  let bagList := l.bag.toList
  have hbagList_nd : bagList.Nodup := Finset.nodup_toList l.bag
  have hmem_bl : ∀ x : V, x ∈ bagList ↔ x ∈ l.bag := fun x => Finset.mem_toList
  let m := sr.top
  let jC (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x)
  let fN (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x + 3)
  let lN (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x + 6)
  have hbl_sl : base + 3 ≤ sl.top := sl.base_le_top
  have hsl_sr : sl.top + 3 ≤ m := sr.base_le_top
  have hLL_LR : ∀ x : V, Disjoint (sl.lockBdry x).verts (sr.lockBdry x).verts := fun x =>
    disjoint_of_lt_ge (fun z hz => (sl.lockBdry_bounds x z hz).2)
      (fun z hz => (sr.lockBdry_bounds x z hz).1)
  have hLR_LN : ∀ x : V, Disjoint (sr.lockBdry x).verts (lN x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x + 6)
      (fun z hz => (sr.lockBdry_bounds x z hz).2) (by omega)
  have hLN_LL : ∀ x : V, Disjoint (lN x).verts (sl.lockBdry x).verts := fun x =>
    (disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x + 6)
      (fun z hz => (sl.lockBdry_bounds x z hz).2.trans_le (by omega)) (by omega)).symm
  have hFL_J : ∀ x : V, Disjoint (sl.fuseBdry x).verts (jC x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x)
      (fun z hz => (sl.fuseBdry_bounds x z hz).2.trans_le (by omega)) (by omega)
  have hFR_J : ∀ x : V, Disjoint (sr.fuseBdry x).verts (jC x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x)
      (fun z hz => (sr.fuseBdry_bounds x z hz).2) (by omega)
  have hJ_FN : ∀ x : V, Disjoint (jC x).verts (fN x).verts := fun x =>
    disjoint_mkCircle3_of_add (a := m + 9 * bagList.idxOf x) (b := m + 9 * bagList.idxOf x + 3)
      (by omega)
  let Pt (x : V) := pantsTriangles (sl.lockBdry x) (sr.lockBdry x) (lN x)
    (hLL_LR x) (hLR_LN x) (hLN_LL x)
  let CFL (x : V) := prismTriangles (sl.fuseBdry x) (jC x) (hFL_J x)
  let CFR (x : V) := prismTriangles (sr.fuseBdry x) (jC x) (hFR_J x)
  let CJN (x : V) := prismTriangles (jC x) (fN x) (hJ_FN x)
  let JNew (x : V) := Pt x ∪ (CFL x ∪ CFR x ∪ CJN x)
  let S := stepJoin bagList l.subtreeVerts l.hasArc r.hasArc sl sr
  have hnot_r_of_l : ∀ x ∈ l.subtreeVerts, x ∉ l.bag → x ∉ r.subtreeVerts := fun x hxl hnb hxr =>
    Finset.disjoint_left.mp hdisj_sub (Finset.mem_sdiff.mpr ⟨hxl, hnb⟩) hxr
  have hnot_l_of_r : ∀ x ∈ r.subtreeVerts, x ∉ l.bag → x ∉ l.subtreeVerts := fun x hxr hnb hxl =>
    Finset.disjoint_left.mp hdisj_sub (Finset.mem_sdiff.mpr ⟨hxl, hnb⟩) hxr
  have hsl_disj_sr_tri : ∀ x y, Disjoint (sl.vertexTris x) (sr.vertexTris y) := by
    intro x y
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ihl.tri_bounds x τ h₁
    obtain ⟨_, hbd₂⟩ := ihr.tri_bounds y τ h₂
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have := (hbd₁ z hz).2; have := (hbd₂ z hz).1; omega
  have hPt_disj_sl : ∀ x w, Disjoint (sl.vertexTris w) (Pt x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (pantsTriangles_not_subset _ _ _ _ _ _ τ h₂).1 fun z hz => ?_
    have hz_lt := ((ihl.tri_bounds w τ h₁).2 z hz).2
    have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1 τ h₂).2 hz
    rcases Finset.mem_union.mp hsub with h12 | h3
    · rcases Finset.mem_union.mp h12 with hA | hB
      · exact hA
      · have := (sr.lockBdry_bounds x z hB).1; omega
    · have := (mkCircle3_verts_bounds _ h3).1; omega
  have hPt_disj_sr : ∀ x w, Disjoint (sr.vertexTris w) (Pt x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (pantsTriangles_not_subset _ _ _ _ _ _ τ h₂).2.1 fun z hz => ?_
    obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds w τ h₁).2 z hz
    have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1 τ h₂).2 hz
    rcases Finset.mem_union.mp hsub with h12 | h3
    · rcases Finset.mem_union.mp h12 with hA | hB
      · have := (sl.lockBdry_bounds x z hA).2; omega
      · exact hB
    · have := (mkCircle3_verts_bounds _ h3).1; omega
  have hCFL_disj_sl : ∀ x w, Disjoint (sl.vertexTris w) (CFL x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset _ _ _ τ h₂).1 fun z hz => ?_
    have hz_lt := ((ihl.tri_bounds w τ h₁).2 z hz).2
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J x)).1 τ h₂).2 hz) with hF | hJ
    · exact hF
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
  have hCFL_disj_sr : ∀ x w, Disjoint (sr.vertexTris w) (CFL x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ihr.tri_bounds w τ h₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    obtain ⟨hz_ge, hz_lt⟩ := hbd₁ z hz
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J x)).1 τ h₂).2 hz) with hF | hJ
    · have := (sl.fuseBdry_bounds x z hF).2; omega
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
  have hCFR_disj_sl : ∀ x w, Disjoint (sl.vertexTris w) (CFR x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ihl.tri_bounds w τ h₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have hz_lt := (hbd₁ z hz).2
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J x)).1 τ h₂).2 hz) with hF | hJ
    · have := (sr.fuseBdry_bounds x z hF).1; omega
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
  have hCFR_disj_sr : ∀ x w, Disjoint (sr.vertexTris w) (CFR x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset _ _ _ τ h₂).1 fun z hz => ?_
    have hz_lt := ((ihr.tri_bounds w τ h₁).2 z hz).2
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J x)).1 τ h₂).2 hz) with hF | hJ
    · exact hF
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
  have hCJN_disj_sl : ∀ x w, Disjoint (sl.vertexTris w) (CJN x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ihl.tri_bounds w τ h₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have hz_lt := (hbd₁ z hz).2
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ h₂).2 hz) with hJ | hF
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
    · have := (mkCircle3_verts_bounds _ hF).1; omega
  have hCJN_disj_sr : ∀ x w, Disjoint (sr.vertexTris w) (CJN x) := by
    intro x w
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ihr.tri_bounds w τ h₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have hz_lt := (hbd₁ z hz).2
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ h₂).2 hz) with hJ | hF
    · have := (mkCircle3_verts_bounds _ hJ).1; omega
    · have := (mkCircle3_verts_bounds _ hF).1; omega
  have hCFL_JN : ∀ x, Disjoint (CFL x) (CJN x) := by
    intro x
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset _ _ _ τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J x)).1 τ h₁).2 hz) with hF | hJ
    · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ h₂).2 hz) with
        hJ' | hFN
      · exact hJ'
      · have := (sl.fuseBdry_bounds x z hF).2
        have := (mkCircle3_verts_bounds _ hFN).1; omega
    · exact hJ
  have hCFR_JN : ∀ x, Disjoint (CFR x) (CJN x) := by
    intro x
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset _ _ _ τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J x)).1 τ h₁).2 hz) with hF | hJ
    · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ h₂).2 hz) with
        hJ' | hFN
      · exact hJ'
      · have := (sr.fuseBdry_bounds x z hF).2
        have := (mkCircle3_verts_bounds _ hFN).1; omega
    · exact hJ
  have hPt_verts_disj_fuse : ∀ x ∈ l.bag, ∀ y ∈ l.bag,
      Disjoint ((sl.lockBdry x).verts ∪ (sr.lockBdry x).verts ∪ (lN x).verts)
        ((sl.fuseBdry y).verts ∪ (sr.fuseBdry y).verts ∪ (jC y).verts ∪ (fN y).verts) := by
    intro x hx y hy
    have hxr : x ∈ r.bag := hbag_eq ▸ hx
    have hyr : y ∈ r.bag := hbag_eq ▸ hy
    have hyl_sub := l.bag_subset_subtreeVerts hy
    have hyr_sub := r.bag_subset_subtreeVerts hyr
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_union.mp hz₁ with h12 | hLN
    · rcases Finset.mem_union.mp h12 with hLL | hLR
      · have hz_lt := (sl.lockBdry_bounds x z hLL).2
        rcases Finset.mem_union.mp hz₂ with h123 | hFN
        · rcases Finset.mem_union.mp h123 with h12' | hJ
          · rcases Finset.mem_union.mp h12' with hFL | hFR
            · exact Finset.disjoint_left.mp
                ((ihl.activeBdry_disj x hx).1 y hyl_sub) hLL (Finset.mem_union_right _ hFL)
            · have := (sr.fuseBdry_bounds y z hFR).1; omega
          · have := (mkCircle3_verts_bounds _ hJ).1; omega
        · have := (mkCircle3_verts_bounds _ hFN).1; omega
      · obtain ⟨hz_ge, hz_lt⟩ := sr.lockBdry_bounds x z hLR
        rcases Finset.mem_union.mp hz₂ with h123 | hFN
        · rcases Finset.mem_union.mp h123 with h12' | hJ
          · rcases Finset.mem_union.mp h12' with hFL | hFR
            · have := (sl.fuseBdry_bounds y z hFL).2; omega
            · exact Finset.disjoint_left.mp
                ((ihr.activeBdry_disj x hxr).1 y hyr_sub) hLR (Finset.mem_union_right _ hFR)
          · have := (mkCircle3_verts_bounds _ hJ).1; omega
        · have := (mkCircle3_verts_bounds _ hFN).1; omega
    · have rLN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 6) hLN
      rcases Finset.mem_union.mp hz₂ with h123 | hFN
      · rcases Finset.mem_union.mp h123 with h12' | hJ
        · rcases Finset.mem_union.mp h12' with hFL | hFR
          · have := (sl.fuseBdry_bounds y z hFL).2; omega
          · have := (sr.fuseBdry_bounds y z hFR).2; omega
        · have rJ := mkCircle3_verts_bounds (m + 9 * bagList.idxOf y) hJ
          omega
      · have rFN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf y + 3) hFN
        omega
  have hJNew_verts_disj_ne : ∀ x₁ ∈ l.bag, ∀ x₂ ∈ l.bag, x₁ ≠ x₂ →
      Disjoint
        ((sl.lockBdry x₁).verts ∪ (sr.lockBdry x₁).verts ∪ (lN x₁).verts ∪
          (sl.fuseBdry x₁).verts ∪ (sr.fuseBdry x₁).verts ∪ (jC x₁).verts ∪ (fN x₁).verts)
        ((sl.lockBdry x₂).verts ∪ (sr.lockBdry x₂).verts ∪ (lN x₂).verts ∪
          (sl.fuseBdry x₂).verts ∪ (sr.fuseBdry x₂).verts ∪ (jC x₂).verts ∪ (fN x₂).verts) := by
    intro x₁ hx₁ x₂ hx₂ hne
    have hidx_ne := idxOf_ne_of_nodup hbagList_nd ((hmem_bl x₁).mpr hx₁) ((hmem_bl x₂).mpr hx₂) hne
    have hx₁r : x₁ ∈ r.bag := hbag_eq ▸ hx₁
    have hx₂r : x₂ ∈ r.bag := hbag_eq ▸ hx₂
    have h1l := l.bag_subset_subtreeVerts hx₁
    have h2l := l.bag_subset_subtreeVerts hx₂
    have h1r := r.bag_subset_subtreeVerts hx₁r
    have h2r := r.bag_subset_subtreeVerts hx₂r
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    have hcls : ∀ x ∈ l.bag,
        z ∈ ((sl.lockBdry x).verts ∪ (sr.lockBdry x).verts ∪ (lN x).verts ∪
          (sl.fuseBdry x).verts ∪ (sr.fuseBdry x).verts ∪ (jC x).verts ∪ (fN x).verts) →
        (z ∈ (sl.lockBdry x).verts ∨ z ∈ (sl.fuseBdry x).verts) ∨
        (z ∈ (sr.lockBdry x).verts ∨ z ∈ (sr.fuseBdry x).verts) ∨
        (m + 9 * bagList.idxOf x ≤ z ∧ z < m + 9 * bagList.idxOf x + 9) := by
      intro x _ hz
      simp only [Finset.mem_union] at hz
      rcases hz with (((((hLL | hLR) | hLN) | hFL) | hFR) | hJ) | hFN
      · exact Or.inl (Or.inl hLL)
      · exact Or.inr (Or.inl (Or.inl hLR))
      · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 6) hLN
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr hFL)
      · exact Or.inr (Or.inl (Or.inr hFR))
      · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x) hJ
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 3) hFN
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    rcases hcls x₁ hx₁ hz₁ with hL1 | hR1 | ⟨hge1, hlt1⟩ <;>
      rcases hcls x₂ hx₂ hz₂ with hL2 | hR2 | ⟨hge2, hlt2⟩
    · rcases hL1 with h1 | h1 <;> rcases hL2 with h2 | h2
      · exact Finset.disjoint_left.mp (ihl.lockVerts_disj x₁ h1l x₂ h2l hne)
          (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp ((ihl.activeBdry_disj x₁ hx₁).1 x₂ h2l) h1
          (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp ((ihl.activeBdry_disj x₁ hx₁).2 x₂ h2l) h1
          (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp (ihl.fuseVerts_disj x₁ h1l x₂ h2l hne)
          (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
    · have hlt : z < sl.top := hL1.elim (fun h => (sl.lockBdry_bounds x₁ z h).2)
        (fun h => (sl.fuseBdry_bounds x₁ z h).2)
      have hge : sl.top ≤ z := hR2.elim (fun h => (sr.lockBdry_bounds x₂ z h).1)
        (fun h => (sr.fuseBdry_bounds x₂ z h).1)
      omega
    · have hlt : z < sl.top := hL1.elim (fun h => (sl.lockBdry_bounds x₁ z h).2)
        (fun h => (sl.fuseBdry_bounds x₁ z h).2)
      omega
    · have hge : sl.top ≤ z := hR1.elim (fun h => (sr.lockBdry_bounds x₁ z h).1)
        (fun h => (sr.fuseBdry_bounds x₁ z h).1)
      have hlt : z < sl.top := hL2.elim (fun h => (sl.lockBdry_bounds x₂ z h).2)
        (fun h => (sl.fuseBdry_bounds x₂ z h).2)
      omega
    · rcases hR1 with h1 | h1 <;> rcases hR2 with h2 | h2
      · exact Finset.disjoint_left.mp (ihr.lockVerts_disj x₁ h1r x₂ h2r hne)
          (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp ((ihr.activeBdry_disj x₁ hx₁r).1 x₂ h2r) h1
          (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp ((ihr.activeBdry_disj x₁ hx₁r).2 x₂ h2r) h1
          (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp (ihr.fuseVerts_disj x₁ h1r x₂ h2r hne)
          (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
    · have hlt : z < m := hR1.elim (fun h => (sr.lockBdry_bounds x₁ z h).2)
        (fun h => (sr.fuseBdry_bounds x₁ z h).2)
      omega
    · have hlt : z < sl.top := hL2.elim (fun h => (sl.lockBdry_bounds x₂ z h).2)
        (fun h => (sl.fuseBdry_bounds x₂ z h).2)
      omega
    · have hlt : z < m := hR2.elim (fun h => (sr.lockBdry_bounds x₂ z h).2)
        (fun h => (sr.fuseBdry_bounds x₂ z h).2)
      omega
    · omega
  refine
    { empty_outside := fun w hw => ?_
      edgeCyl_outside := fun a b hab => ?_
      tri_bounds := fun w τ hτ => ?_
      outCircles_bounds := fun w P₀ hP₀ => ?_
      inPins_valid := fun w p hp => ?_
      detonator_mem := fun w hw => ?_
      bdry_eq_forgotten := fun w hw hnb => ?_
      lockVerts_disj := fun w₁ hw₁ w₂ hw₂ hne => ?_
      fuseVerts_disj := fun w₁ hw₁ w₂ hw₂ hne => ?_
      activeBdry_disj := fun w hw => ?_
      pieces_disj := ⟨fun w => ?_, fun w₁ w₂ hne => ?_⟩
      lock_fuse_shared := fun x y τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_ }
  · simp only [EdgeNiceTree.subtreeVerts_join, Finset.mem_union, not_or] at hw
    have hnb_bag : w ∉ l.bag := fun h => hw.1 (l.bag_subset_subtreeVerts h)
    obtain ⟨hl1, hl2, hl3, hl4⟩ := ihl.empty_outside w hw.1
    obtain ⟨hr1, hr2, hr3, hr4⟩ := ihr.empty_outside w hw.2
    simp [hnb_bag, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4]
  · simp only [EdgeNiceTree.processedGraph_join, Digraph.sup_adj, not_or] at hab
    have hnl : l.hasArc a b = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hab.1 ((l.hasArc_eq_true_iff a b).mp ht)
    have hnr : r.hasArc a b = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hab.2 ((r.hasArc_eq_true_iff a b).mp ht)
    simp only [stepJoin_edgeCyl, hnl, hnr, Bool.false_eq_true, ↓reduceIte, ite_self]
  · simp only [WipsState.vertexTris_eq, stepJoin_lockTri, stepJoin_fuseTri,
      stepJoin_top] at hτ ⊢
    have htri_l : ∀ τ ∈ sl.vertexTris w, τ.card = 3 ∧
        ∀ z ∈ τ, base ≤ z ∧ z < m + 9 * l.bag.toList.length + 3 := fun τ h =>
      let ⟨hc3, hbd⟩ := ihl.tri_bounds w τ h
      ⟨hc3, fun z hz => ⟨(hbd z hz).1, by have := (hbd z hz).2; omega⟩⟩
    have htri_r : ∀ τ ∈ sr.vertexTris w, τ.card = 3 ∧
        ∀ z ∈ τ, base ≤ z ∧ z < m + 9 * l.bag.toList.length + 3 := fun τ h =>
      let ⟨hc3, hbd⟩ := ihr.tri_bounds w τ h
      ⟨hc3, fun z hz => ⟨by have := (hbd z hz).1; omega, by have := (hbd z hz).2; omega⟩⟩
    by_cases hwb : w ∈ l.bag.toList
    · simp only [hwb, ↓reduceIte] at hτ
      have hidx : l.bag.toList.idxOf w < l.bag.toList.length := List.idxOf_lt_length_of_mem hwb
      simp only [Finset.mem_union] at hτ
      rcases hτ with ((hL1 | hL2) | hPt) | ((((hF1 | hF2) | hFL) | hFR) | hJN)
      · exact htri_l τ (Finset.mem_union_left _ hL1)
      · exact htri_r τ (Finset.mem_union_left _ hL2)
      · obtain ⟨hc3, hsub⟩ := (pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).1 τ hPt
        refine ⟨hc3, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hsub hz) with h12 | h3
        · rcases Finset.mem_union.mp h12 with hA | hB
          · obtain ⟨ha, hb⟩ := sl.lockBdry_bounds w z hA; omega
          · obtain ⟨ha, hb⟩ := sr.lockBdry_bounds w z hB; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w + 6) h3; omega
      · exact htri_l τ (Finset.mem_union_right _ hF1)
      · exact htri_r τ (Finset.mem_union_right _ hF2)
      · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hFL_J w)).1 τ hFL
        refine ⟨hc3, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hsub hz) with hF | hJ
        · obtain ⟨ha, hb⟩ := sl.fuseBdry_bounds w z hF; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w) hJ; omega
      · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hFR_J w)).1 τ hFR
        refine ⟨hc3, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hsub hz) with hF | hJ
        · obtain ⟨ha, hb⟩ := sr.fuseBdry_bounds w z hF; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w) hJ; omega
      · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hJ_FN w)).1 τ hJN
        refine ⟨hc3, fun z hz => ?_⟩
        rcases Finset.mem_union.mp (hsub hz) with hJ | hF
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w) hJ; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w + 3) hF; omega
    · simp only [hwb, ↓reduceIte, Finset.mem_union] at hτ
      rcases hτ with (hL1 | hL2) | (hF1 | hF2)
      · exact htri_l τ (Finset.mem_union_left _ hL1)
      · exact htri_r τ (Finset.mem_union_left _ hL2)
      · exact htri_l τ (Finset.mem_union_right _ hF1)
      · exact htri_r τ (Finset.mem_union_right _ hF2)
  · simp only [stepJoin_lockOutCircles, stepJoin_top, stepJoin_lockBdry, stepJoin_fuseBdry,
      EdgeNiceTree.bag_join] at hP₀ ⊢
    rcases Finset.mem_union.mp hP₀ with hPl | hPr
    · obtain ⟨h1, h2, _⟩ := ihl.outCircles_bounds w P₀ hPl
      have hwl : w ∈ l.subtreeVerts := by
        by_contra hnl; rw [(ihl.empty_outside w hnl).2.2.1] at hPl; exact Finset.notMem_empty _ hPl
      refine ⟨fun z hz => ⟨(h1 z hz).1, by have := (h1 z hz).2; omega⟩, ?_, fun hwb => ?_⟩
      · by_cases hbl : w ∈ l.bag.toList
        · simp only [hbl, ↓reduceIte]
          exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 6)
            (fun z hz => (h1 z hz).2.trans_le (by omega)) (by omega)
        · simp only [hbl, hwl, ↓reduceIte]; exact h2
      · have hbl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
        simp only [hbl, ↓reduceIte]
        exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 3)
          (fun z hz => (h1 z hz).2.trans_le (by omega)) (by omega)
    · obtain ⟨h1, h2, _⟩ := ihr.outCircles_bounds w P₀ hPr
      have hwr : w ∈ r.subtreeVerts := by
        by_contra hnr; rw [(ihr.empty_outside w hnr).2.2.1] at hPr; exact Finset.notMem_empty _ hPr
      refine ⟨fun z hz => ⟨by have := (h1 z hz).1; omega, by have := (h1 z hz).2; omega⟩,
        ?_, fun hwb => ?_⟩
      · by_cases hbl : w ∈ l.bag.toList
        · simp only [hbl, ↓reduceIte]
          exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 6)
            (fun z hz => (h1 z hz).2) (by omega)
        · have hnl : w ∉ l.subtreeVerts := hnot_l_of_r w hwr fun hb => hbl ((hmem_bl w).mpr hb)
          simp only [hbl, hnl, ↓reduceIte]; exact h2
      · have hbl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
        simp only [hbl, ↓reduceIte]
        exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 3)
          (fun z hz => (h1 z hz).2) (by omega)
  · simp only [stepJoin_fuseInPins, stepJoin_lockOutCircles, stepJoin_fuseBdry] at hp ⊢
    rcases Finset.mem_union.mp hp with hpl | hpr
    · obtain ⟨hadj, hp_out, hdisj⟩ := ihl.inPins_valid w p hpl
      have hwl : w ∈ l.subtreeVerts := (hl_val.adj_mem_subtreeVerts hadj).2.1
      obtain ⟨h1, _, _⟩ := ihl.outCircles_bounds p.1 p.2 hp_out
      refine ⟨Or.inl hadj, Finset.mem_union_left _ hp_out, ?_⟩
      by_cases hbl : w ∈ l.bag.toList
      · simp only [hbl, ↓reduceIte]
        exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 3)
          (fun z hz => (h1 z hz).2.trans_le (by omega)) (by omega)
      · simp only [hbl, hwl, ↓reduceIte]; exact hdisj
    · obtain ⟨hadj, hp_out, hdisj⟩ := ihr.inPins_valid w p hpr
      have hwr : w ∈ r.subtreeVerts := (hr_val.adj_mem_subtreeVerts hadj).2.1
      obtain ⟨h1, _, _⟩ := ihr.outCircles_bounds p.1 p.2 hp_out
      refine ⟨Or.inr hadj, Finset.mem_union_right _ hp_out, ?_⟩
      by_cases hbl : w ∈ l.bag.toList
      · simp only [hbl, ↓reduceIte]
        exact disjoint_lt_mkCircle3 (m := m) (k := m + 9 * l.bag.toList.idxOf w + 3)
          (fun z hz => (h1 z hz).2) (by omega)
      · have hnl : w ∉ l.subtreeVerts := hnot_l_of_r w hwr fun hb => hbl ((hmem_bl w).mpr hb)
        simp only [hbl, hnl, ↓reduceIte]; exact hdisj
  · simp only [stepJoin_detonator, stepJoin_lockTri]
    by_cases hwl : w ∈ l.subtreeVerts
    · simp only [hwl, ↓reduceIte]
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ihl.detonator_mem w hwl))
      · exact Finset.mem_union_left _ (ihl.detonator_mem w hwl)
    · have hwr : w ∈ r.subtreeVerts := (Finset.mem_union.mp hw).resolve_left hwl
      simp only [hwl, ↓reduceIte]
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihr.detonator_mem w hwr))
      · exact Finset.mem_union_right _ (ihr.detonator_mem w hwr)
  · have hnb' : w ∉ l.bag.toList := fun h => hnb ((hmem_bl w).mp h)
    simp only [stepJoin_lockBdry, stepJoin_fuseBdry, hnb', ↓reduceIte]
    split_ifs with hwl
    · exact ihl.bdry_eq_forgotten w hwl hnb
    · exact ihr.bdry_eq_forgotten w ((Finset.mem_union.mp hw).resolve_left hwl) (hbag_eq ▸ hnb)
  · have hsub_L : ∀ x ∈ l.subtreeVerts ∪ r.subtreeVerts, ∀ z ∈ S.lockVerts x,
        (x ∈ l.subtreeVerts ∧ z ∈ sl.lockVerts x) ∨
        (x ∈ r.subtreeVerts ∧ z ∈ sr.lockVerts x) ∨
        (x ∈ l.bag ∧ m + 9 * bagList.idxOf x + 6 ≤ z ∧ z < m + 9 * bagList.idxOf x + 9) := by
      intro x hx z hz
      simp only [WipsState.lockVerts_eq, S, stepJoin_lockTri, stepJoin_lockBdry] at hz
      by_cases hxb : x ∈ bagList
      · simp only [hxb, ↓reduceIte] at hz
        have hxb' : x ∈ l.bag := (hmem_bl x).mp hxb
        have hxl := l.bag_subset_subtreeVerts hxb'
        have hxr := r.bag_subset_subtreeVerts (hbag_eq ▸ hxb')
        rcases Finset.mem_union.mp hz with htri | hLN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          simp only [Finset.mem_union] at hτ
          rcases hτ with (hL1 | hL2) | hPt
          · exact Or.inl ⟨hxl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL1, hzτ⟩)⟩
          · exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨τ, hL2, hzτ⟩)⟩)
          · have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
              τ hPt).2 hzτ
            rcases Finset.mem_union.mp hsub with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · exact Or.inl ⟨hxl, Finset.mem_union_right _ hA⟩
              · exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_right _ hB⟩)
            · exact Or.inr (Or.inr ⟨hxb', mkCircle3_verts_bounds _ h3⟩)
        · exact Or.inr (Or.inr ⟨hxb', mkCircle3_verts_bounds _ hLN⟩)
      · simp only [hxb, ↓reduceIte] at hz
        rcases Finset.mem_union.mp hz with htri | hbd
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL1 | hL2
          · have hxl : x ∈ l.subtreeVerts := by
              by_contra hnl; rw [(ihl.empty_outside x hnl).1] at hL1
              exact Finset.notMem_empty _ hL1
            exact Or.inl ⟨hxl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL1, hzτ⟩)⟩
          · have hxr : x ∈ r.subtreeVerts := by
              by_contra hnr; rw [(ihr.empty_outside x hnr).1] at hL2
              exact Finset.notMem_empty _ hL2
            exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨τ, hL2, hzτ⟩)⟩)
        · by_cases hxl : x ∈ l.subtreeVerts
          · simp only [hxl, ↓reduceIte] at hbd
            exact Or.inl ⟨hxl, Finset.mem_union_right _ hbd⟩
          · simp only [hxl, ↓reduceIte] at hbd
            exact Or.inr (Or.inl ⟨(Finset.mem_union.mp hx).resolve_left hxl,
              Finset.mem_union_right _ hbd⟩)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_L w₁ hw₁ z hz₁ with ⟨h1l, hc₁⟩ | ⟨h1r, hc₁⟩ | ⟨hb₁, hge₁, hlt₁⟩ <;>
      rcases hsub_L w₂ hw₂ z hz₂ with ⟨h2l, hc₂⟩ | ⟨h2r, hc₂⟩ | ⟨hb₂, hge₂, hlt₂⟩
    · exact Finset.disjoint_left.mp (ihl.lockVerts_disj w₁ h1l w₂ h2l hne) hc₁ hc₂
    · have := (lockVerts_bounds ihl w₁ hc₁).2; have := (lockVerts_bounds ihr w₂ hc₂).1; omega
    · have := (lockVerts_bounds ihl w₁ hc₁).2; omega
    · have := (lockVerts_bounds ihr w₁ hc₁).1; have := (lockVerts_bounds ihl w₂ hc₂).2; omega
    · exact Finset.disjoint_left.mp (ihr.lockVerts_disj w₁ h1r w₂ h2r hne) hc₁ hc₂
    · have := (lockVerts_bounds ihr w₁ hc₁).2; omega
    · have := (lockVerts_bounds ihl w₂ hc₂).2; omega
    · have := (lockVerts_bounds ihr w₂ hc₂).2; omega
    · have := idxOf_ne_of_nodup hbagList_nd ((hmem_bl w₁).mpr hb₁) ((hmem_bl w₂).mpr hb₂) hne
      omega
  · have hsub_F : ∀ x ∈ l.subtreeVerts ∪ r.subtreeVerts, ∀ z ∈ S.fuseVerts x,
        (x ∈ l.subtreeVerts ∧ z ∈ sl.fuseVerts x) ∨
        (x ∈ r.subtreeVerts ∧ z ∈ sr.fuseVerts x) ∨
        (x ∈ l.bag ∧ m + 9 * bagList.idxOf x ≤ z ∧ z < m + 9 * bagList.idxOf x + 6) := by
      intro x hx z hz
      simp only [WipsState.fuseVerts_eq, S, stepJoin_fuseTri, stepJoin_fuseBdry] at hz
      by_cases hxb : x ∈ bagList
      · simp only [hxb, ↓reduceIte] at hz
        have hxb' : x ∈ l.bag := (hmem_bl x).mp hxb
        have hxl := l.bag_subset_subtreeVerts hxb'
        have hxr := r.bag_subset_subtreeVerts (hbag_eq ▸ hxb')
        rcases Finset.mem_union.mp hz with htri | hFN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          simp only [Finset.mem_union] at hτ
          rcases hτ with (((hF1 | hF2) | hFL) | hFR) | hJN
          · exact Or.inl ⟨hxl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF1, hzτ⟩)⟩
          · exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨τ, hF2, hzτ⟩)⟩)
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J x)).1 τ hFL).2 hzτ) with
              hFo | hJ
            · exact Or.inl ⟨hxl, Finset.mem_union_right _ hFo⟩
            · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x) hJ
              exact Or.inr (Or.inr ⟨hxb', by omega, by omega⟩)
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J x)).1 τ hFR).2 hzτ) with
              hFo | hJ
            · exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_right _ hFo⟩)
            · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x) hJ
              exact Or.inr (Or.inr ⟨hxb', by omega, by omega⟩)
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ hJN).2 hzτ) with
              hJ | hFn
            · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x) hJ
              exact Or.inr (Or.inr ⟨hxb', by omega, by omega⟩)
            · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 3) hFn
              exact Or.inr (Or.inr ⟨hxb', by omega, by omega⟩)
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 3) hFN
          exact Or.inr (Or.inr ⟨hxb', by omega, by omega⟩)
      · simp only [hxb, ↓reduceIte] at hz
        rcases Finset.mem_union.mp hz with htri | hbd
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hF1 | hF2
          · have hxl : x ∈ l.subtreeVerts := by
              by_contra hnl; rw [(ihl.empty_outside x hnl).2.1] at hF1
              exact Finset.notMem_empty _ hF1
            exact Or.inl ⟨hxl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF1, hzτ⟩)⟩
          · have hxr : x ∈ r.subtreeVerts := by
              by_contra hnr; rw [(ihr.empty_outside x hnr).2.1] at hF2
              exact Finset.notMem_empty _ hF2
            exact Or.inr (Or.inl ⟨hxr, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨τ, hF2, hzτ⟩)⟩)
        · by_cases hxl : x ∈ l.subtreeVerts
          · simp only [hxl, ↓reduceIte] at hbd
            exact Or.inl ⟨hxl, Finset.mem_union_right _ hbd⟩
          · simp only [hxl, ↓reduceIte] at hbd
            exact Or.inr (Or.inl ⟨(Finset.mem_union.mp hx).resolve_left hxl,
              Finset.mem_union_right _ hbd⟩)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_F w₁ hw₁ z hz₁ with ⟨h1l, hc₁⟩ | ⟨h1r, hc₁⟩ | ⟨hb₁, hge₁, hlt₁⟩ <;>
      rcases hsub_F w₂ hw₂ z hz₂ with ⟨h2l, hc₂⟩ | ⟨h2r, hc₂⟩ | ⟨hb₂, hge₂, hlt₂⟩
    · exact Finset.disjoint_left.mp (ihl.fuseVerts_disj w₁ h1l w₂ h2l hne) hc₁ hc₂
    · have := (fuseVerts_bounds ihl w₁ hc₁).2; have := (fuseVerts_bounds ihr w₂ hc₂).1; omega
    · have := (fuseVerts_bounds ihl w₁ hc₁).2; omega
    · have := (fuseVerts_bounds ihr w₁ hc₁).1; have := (fuseVerts_bounds ihl w₂ hc₂).2; omega
    · exact Finset.disjoint_left.mp (ihr.fuseVerts_disj w₁ h1r w₂ h2r hne) hc₁ hc₂
    · have := (fuseVerts_bounds ihr w₁ hc₁).2; omega
    · have := (fuseVerts_bounds ihl w₂ hc₂).2; omega
    · have := (fuseVerts_bounds ihr w₂ hc₂).2; omega
    · have := idxOf_ne_of_nodup hbagList_nd ((hmem_bl w₁).mpr hb₁) ((hmem_bl w₂).mpr hb₂) hne
      omega
  · refine ⟨fun x _ => ?_, fun x _ => ?_⟩
    · refine Finset.disjoint_left.mpr fun z hzB hzF => ?_
      have hwb : w ∈ l.bag.toList := (hmem_bl w).mpr hw
      simp only [stepJoin_lockBdry, hwb, ↓reduceIte] at hzB
      have rLN := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w + 6) hzB
      simp only [WipsState.fuseVerts_eq, stepJoin_fuseTri, stepJoin_fuseBdry] at hzF
      by_cases hxb : x ∈ l.bag.toList
      · simp only [hxb, ↓reduceIte] at hzF
        rcases Finset.mem_union.mp hzF with htri | hFN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          simp only [Finset.mem_union] at hτ
          rcases hτ with (((hF1 | hF2) | hFL) | hFR) | hJN
          · have := ((ihl.tri_bounds x τ (Finset.mem_union_right _ hF1)).2 z hzτ).2; omega
          · have := ((ihr.tri_bounds x τ (Finset.mem_union_right _ hF2)).2 z hzτ).2; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J x)).1 τ hFL).2 hzτ) with
              hFo | hJ
            · have := (sl.fuseBdry_bounds x z hFo).2; omega
            · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x) hJ; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J x)).1 τ hFR).2 hzτ) with
              hFo | hJ
            · have := (sr.fuseBdry_bounds x z hFo).2; omega
            · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x) hJ; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN x)).1 τ hJN).2 hzτ) with
              hJ | hFn
            · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x) hJ; omega
            · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x + 3) hFn; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x + 3) hFN; omega
      · simp only [hxb, ↓reduceIte] at hzF
        rcases Finset.mem_union.mp hzF with htri | hbd
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hF1 | hF2
          · have := ((ihl.tri_bounds x τ (Finset.mem_union_right _ hF1)).2 z hzτ).2; omega
          · have := ((ihr.tri_bounds x τ (Finset.mem_union_right _ hF2)).2 z hzτ).2; omega
        · by_cases hxl : x ∈ l.subtreeVerts
          · simp only [hxl, ↓reduceIte] at hbd
            have := (sl.fuseBdry_bounds x z hbd).2; omega
          · simp only [hxl, ↓reduceIte] at hbd
            have := (sr.fuseBdry_bounds x z hbd).2; omega
    · refine Finset.disjoint_left.mpr fun z hzB hzL => ?_
      have hwb : w ∈ l.bag.toList := (hmem_bl w).mpr hw
      simp only [stepJoin_fuseBdry, hwb, ↓reduceIte] at hzB
      have rFN := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf w + 3) hzB
      simp only [WipsState.lockVerts_eq, stepJoin_lockTri, stepJoin_lockBdry] at hzL
      by_cases hxb : x ∈ l.bag.toList
      · simp only [hxb, ↓reduceIte] at hzL
        rcases Finset.mem_union.mp hzL with htri | hLN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          simp only [Finset.mem_union] at hτ
          rcases hτ with (hL1 | hL2) | hPt
          · have := ((ihl.tri_bounds x τ (Finset.mem_union_left _ hL1)).2 z hzτ).2; omega
          · have := ((ihr.tri_bounds x τ (Finset.mem_union_left _ hL2)).2 z hzτ).2; omega
          · have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
              τ hPt).2 hzτ
            rcases Finset.mem_union.mp hsub with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · have := (sl.lockBdry_bounds x z hA).2; omega
              · have := (sr.lockBdry_bounds x z hB).2; omega
            · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x + 6) h3; omega
        · have := mkCircle3_verts_bounds (m + 9 * l.bag.toList.idxOf x + 6) hLN; omega
      · simp only [hxb, ↓reduceIte] at hzL
        rcases Finset.mem_union.mp hzL with htri | hbd
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL1 | hL2
          · have := ((ihl.tri_bounds x τ (Finset.mem_union_left _ hL1)).2 z hzτ).2; omega
          · have := ((ihr.tri_bounds x τ (Finset.mem_union_left _ hL2)).2 z hzτ).2; omega
        · by_cases hxl : x ∈ l.subtreeVerts
          · simp only [hxl, ↓reduceIte] at hbd
            have := (sl.lockBdry_bounds x z hbd).2; omega
          · simp only [hxl, ↓reduceIte] at hbd
            have := (sr.lockBdry_bounds x z hbd).2; omega
  · simp only [stepJoin_lockTri, stepJoin_fuseTri]
    split_ifs with hwb
    · have hwb' : w ∈ l.bag := (hmem_bl w).mp hwb
      refine Finset.disjoint_left.mpr fun τ hL hF => ?_
      have hL' : τ ∈ sl.lockTri w ∨ τ ∈ sr.lockTri w ∨ τ ∈ Pt w := by
        dsimp only [Pt]; simp only [Finset.mem_union] at hL; tauto
      have hF' : τ ∈ sl.fuseTri w ∨ τ ∈ sr.fuseTri w ∨
          τ ∈ CFL w ∨ τ ∈ CFR w ∨ τ ∈ CJN w := by
        dsimp only [CFL, CFR, CJN]; simp only [Finset.mem_union] at hF; tauto
      rcases hL' with hL1 | hL2 | hPt <;> rcases hF' with hF1 | hF2 | hFL | hFR | hJN
      · exact Finset.disjoint_left.mp (ihl.pieces_disj.1 w) hL1 hF1
      · exact Finset.disjoint_left.mp (hsl_disj_sr_tri w w)
          (Finset.mem_union_left _ hL1) (Finset.mem_union_right _ hF2)
      · exact Finset.disjoint_left.mp (hCFL_disj_sl w w) (Finset.mem_union_left _ hL1) hFL
      · exact Finset.disjoint_left.mp (hCFR_disj_sl w w) (Finset.mem_union_left _ hL1) hFR
      · exact Finset.disjoint_left.mp (hCJN_disj_sl w w) (Finset.mem_union_left _ hL1) hJN
      · exact Finset.disjoint_left.mp (hsl_disj_sr_tri w w)
          (Finset.mem_union_right _ hF1) (Finset.mem_union_left _ hL2)
      · exact Finset.disjoint_left.mp (ihr.pieces_disj.1 w) hL2 hF2
      · exact Finset.disjoint_left.mp (hCFL_disj_sr w w) (Finset.mem_union_left _ hL2) hFL
      · exact Finset.disjoint_left.mp (hCFR_disj_sr w w) (Finset.mem_union_left _ hL2) hFR
      · exact Finset.disjoint_left.mp (hCJN_disj_sr w w) (Finset.mem_union_left _ hL2) hJN
      · exact Finset.disjoint_left.mp (hPt_disj_sl w w) (Finset.mem_union_right _ hF1) hPt
      · exact Finset.disjoint_left.mp (hPt_disj_sr w w) (Finset.mem_union_right _ hF2) hPt
      · obtain ⟨hc3, hsub1⟩ := (pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).1 τ hPt
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
        have hsub2 := ((prismTriangles_props _ _ (hFL_J w)).1 τ hFL).2 hz
        exact Finset.disjoint_left.mp (hPt_verts_disj_fuse w hwb' w hwb') (hsub1 hz)
          (by simp only [Finset.mem_union] at hsub2 ⊢; tauto)
      · obtain ⟨hc3, hsub1⟩ := (pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).1 τ hPt
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
        have hsub2 := ((prismTriangles_props _ _ (hFR_J w)).1 τ hFR).2 hz
        exact Finset.disjoint_left.mp (hPt_verts_disj_fuse w hwb' w hwb') (hsub1 hz)
          (by simp only [Finset.mem_union] at hsub2 ⊢; tauto)
      · obtain ⟨hc3, hsub1⟩ := (pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).1 τ hPt
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
        have hsub2 := ((prismTriangles_props _ _ (hJ_FN w)).1 τ hJN).2 hz
        exact Finset.disjoint_left.mp (hPt_verts_disj_fuse w hwb' w hwb') (hsub1 hz)
          (by simp only [Finset.mem_union] at hsub2 ⊢; tauto)
    · refine Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨ihl.pieces_disj.1 w,
          (hsl_disj_sr_tri w w).mono Finset.subset_union_left Finset.subset_union_right⟩,
         Finset.disjoint_union_right.mpr
          ⟨(hsl_disj_sr_tri w w).symm.mono Finset.subset_union_left Finset.subset_union_right,
            ihr.pieces_disj.1 w⟩⟩
  · have hcls : ∀ w τ, τ ∈ S.vertexTris w →
        τ ∈ sl.vertexTris w ∨ τ ∈ sr.vertexTris w ∨ (w ∈ l.bag ∧ τ ∈ JNew w) := by
      intro w τ hτ
      simp only [WipsState.vertexTris_eq, S, stepJoin_lockTri, stepJoin_fuseTri] at hτ
      split_ifs at hτ with hwb
      · have hwb' : w ∈ l.bag := (hmem_bl w).mp hwb
        simp only [Finset.mem_union] at hτ
        rcases hτ with ((hL1 | hL2) | hPt) | ((((hF1 | hF2) | hFL) | hFR) | hJN)
        · exact Or.inl (Finset.mem_union_left _ hL1)
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hL2))
        · exact Or.inr (Or.inr ⟨hwb', Finset.mem_union_left _ hPt⟩)
        · exact Or.inl (Finset.mem_union_right _ hF1)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ hF2))
        · exact Or.inr (Or.inr ⟨hwb', Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hFL))⟩)
        · exact Or.inr (Or.inr ⟨hwb', Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hFR))⟩)
        · exact Or.inr (Or.inr ⟨hwb', Finset.mem_union_right _ (Finset.mem_union_right _ hJN)⟩)
      · simp only [Finset.mem_union] at hτ
        rcases hτ with (hL1 | hL2) | (hF1 | hF2)
        · exact Or.inl (Finset.mem_union_left _ hL1)
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hL2))
        · exact Or.inl (Finset.mem_union_right _ hF1)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ hF2))
    have hJNew_disj_sl : ∀ x w, Disjoint (sl.vertexTris w) (JNew x) := fun x w =>
      Finset.disjoint_union_right.mpr ⟨hPt_disj_sl x w, Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hCFL_disj_sl x w, hCFR_disj_sl x w⟩, hCJN_disj_sl x w⟩⟩
    have hJNew_disj_sr : ∀ x w, Disjoint (sr.vertexTris w) (JNew x) := fun x w =>
      Finset.disjoint_union_right.mpr ⟨hPt_disj_sr x w, Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hCFL_disj_sr x w, hCFR_disj_sr x w⟩, hCJN_disj_sr x w⟩⟩
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    rcases hcls w₁ τ h₁ with hl1 | hr1 | ⟨hb1, hj1⟩ <;>
      rcases hcls w₂ τ h₂ with hl2 | hr2 | ⟨hb2, hj2⟩
    · exact Finset.disjoint_left.mp (ihl.pieces_disj.2 w₁ w₂ hne) hl1 hl2
    · exact Finset.disjoint_left.mp (hsl_disj_sr_tri w₁ w₂) hl1 hr2
    · exact Finset.disjoint_left.mp (hJNew_disj_sl w₂ w₁) hl1 hj2
    · exact Finset.disjoint_left.mp (hsl_disj_sr_tri w₂ w₁) hl2 hr1
    · exact Finset.disjoint_left.mp (ihr.pieces_disj.2 w₁ w₂ hne) hr1 hr2
    · exact Finset.disjoint_left.mp (hJNew_disj_sr w₂ w₁) hr1 hj2
    · exact Finset.disjoint_left.mp (hJNew_disj_sl w₁ w₂) hl2 hj1
    · exact Finset.disjoint_left.mp (hJNew_disj_sr w₁ w₂) hr2 hj1
    · have hsub_v : ∀ x τ₀, τ₀ ∈ JNew x → τ₀.card = 3 ∧
          τ₀ ⊆ (sl.lockBdry x).verts ∪ (sr.lockBdry x).verts ∪ (lN x).verts ∪
            (sl.fuseBdry x).verts ∪ (sr.fuseBdry x).verts ∪ (jC x).verts ∪ (fN x).verts := by
        intro x τ₀ hτ₀
        simp only [JNew, Finset.mem_union] at hτ₀
        rcases hτ₀ with hPt | ((hFL | hFR) | hJN)
        · obtain ⟨hc3, hsub⟩ := (pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
            τ₀ hPt
          exact ⟨hc3, fun z hz => by have := hsub hz; simp only [Finset.mem_union] at this ⊢; tauto⟩
        · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hFL_J x)).1 τ₀ hFL
          exact ⟨hc3, fun z hz => by have := hsub hz; simp only [Finset.mem_union] at this ⊢; tauto⟩
        · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hFR_J x)).1 τ₀ hFR
          exact ⟨hc3, fun z hz => by have := hsub hz; simp only [Finset.mem_union] at this ⊢; tauto⟩
        · obtain ⟨hc3, hsub⟩ := (prismTriangles_props _ _ (hJ_FN x)).1 τ₀ hJN
          exact ⟨hc3, fun z hz => by have := hsub hz; simp only [Finset.mem_union] at this ⊢; tauto⟩
      obtain ⟨hc3, hs1⟩ := hsub_v w₁ τ hj1
      obtain ⟨_, hs2⟩ := hsub_v w₂ τ hj2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
      exact Finset.disjoint_left.mp (hJNew_verts_disj_ne w₁ hb1 w₂ hb2 hne) (hs1 hz) (hs2 hz)
  · obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hL_cls : τ₁ ∈ sl.lockTri x ∨ τ₁ ∈ sr.lockTri x ∨ (x ∈ l.bag ∧ τ₁ ∈ Pt x) := by
      simp only [stepJoin_lockTri] at hτ₁
      split_ifs at hτ₁ with hxb
      · simp only [Finset.mem_union] at hτ₁
        rcases hτ₁ with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨(hmem_bl x).mp hxb, h3⟩)
      · rcases Finset.mem_union.mp hτ₁ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    have hF_cls : τ₂ ∈ sl.fuseTri y ∨ τ₂ ∈ sr.fuseTri y ∨
        (y ∈ l.bag ∧ τ₂ ∈ CFL y ∪ CFR y ∪ CJN y) := by
      simp only [stepJoin_fuseTri] at hτ₂
      split_ifs at hτ₂ with hyb
      · simp only [Finset.mem_union] at hτ₂
        rcases hτ₂ with (((h1 | h2) | h3) | h4) | h5
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨(hmem_bl y).mp hyb,
            Finset.mem_union_left _ (Finset.mem_union_left _ h3)⟩)
        · exact Or.inr (Or.inr ⟨(hmem_bl y).mp hyb,
            Finset.mem_union_left _ (Finset.mem_union_right _ h4)⟩)
        · exact Or.inr (Or.inr ⟨(hmem_bl y).mp hyb, Finset.mem_union_right _ h5⟩)
      · rcases Finset.mem_union.mp hτ₂ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    rcases hL_cls with hL1 | hL2 | ⟨hxb, hPt⟩ <;> rcases hF_cls with hF1 | hF2 | ⟨hyb, hFN⟩
    · rcases ihl.lock_fuse_shared x y τ₁ hL1 τ₂ hF1 e he2 he₁ he₂ with
        ⟨rfl, hnb, heB⟩ | ⟨hne_xy, P₀, hp_in, hp_out, heP₀⟩
      · have hxl : x ∈ l.subtreeVerts := by
          by_contra hnl; rw [(ihl.empty_outside x hnl).1] at hL1; exact Finset.notMem_empty _ hL1
        have hnb' : x ∉ bagList := fun h => hnb ((hmem_bl x).mp h)
        have heB' : e ∈ (S.lockBdry x).edges := by
          simp only [S, stepJoin_lockBdry, hnb', hxl, ↓reduceIte]
          exact heB
        exact Or.inl ⟨rfl, hnb, heB'⟩
      · exact Or.inr ⟨hne_xy, P₀, Finset.mem_union_left _ hp_in, Finset.mem_union_left _ hp_out,
          heP₀⟩
    · have := ((ihl.tri_bounds x τ₁ (Finset.mem_union_left _ hL1)).2 z₀ (he₁ hz₀)).2
      have := ((ihr.tri_bounds y τ₂ (Finset.mem_union_right _ hF2)).2 z₀ (he₂ hz₀)).1; omega
    · exfalso
      have hxl : x ∈ l.subtreeVerts := by
        by_contra hnl; rw [(ihl.empty_outside x hnl).1] at hL1; exact Finset.notMem_empty _ hL1
      have hz_lt := ((ihl.tri_bounds x τ₁ (Finset.mem_union_left _ hL1)).2 z₀ (he₁ hz₀)).2
      simp only [Finset.mem_union] at hFN
      rcases hFN with (hFL | hFR) | hJN
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J y)).1 τ₂ hFL).2 (he₂ hz₀))
          with hFo | hJ
        · exact Finset.disjoint_left.mp ((ihl.activeBdry_disj y hyb).2 x hxl) hFo
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hL1, he₁ hz₀⟩))
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J y)).1 τ₂ hFR).2 (he₂ hz₀))
          with hFo | hJ
        · have := (sr.fuseBdry_bounds y z₀ hFo).1; omega
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN y)).1 τ₂ hJN).2 (he₂ hz₀))
          with hJ | hF
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
        · have := (mkCircle3_verts_bounds _ hF).1; omega
    · have := ((ihr.tri_bounds x τ₁ (Finset.mem_union_left _ hL2)).2 z₀ (he₁ hz₀)).1
      have := ((ihl.tri_bounds y τ₂ (Finset.mem_union_right _ hF1)).2 z₀ (he₂ hz₀)).2; omega
    · rcases ihr.lock_fuse_shared x y τ₁ hL2 τ₂ hF2 e he2 he₁ he₂ with
        ⟨rfl, hnb, heB⟩ | ⟨hne_xy, P₀, hp_in, hp_out, heP₀⟩
      · have hxr : x ∈ r.subtreeVerts := by
          by_contra hnr; rw [(ihr.empty_outside x hnr).1] at hL2; exact Finset.notMem_empty _ hL2
        have hnb_l : x ∉ l.bag := hbag_eq.symm ▸ hnb
        have hnb' : x ∉ bagList := fun h => hnb_l ((hmem_bl x).mp h)
        have hnl : x ∉ l.subtreeVerts := hnot_l_of_r x hxr hnb_l
        have heB' : e ∈ (S.lockBdry x).edges := by
          simp only [S, stepJoin_lockBdry, hnb', hnl, ↓reduceIte]
          exact heB
        exact Or.inl ⟨rfl, hnb_l, heB'⟩
      · exact Or.inr ⟨hne_xy, P₀, Finset.mem_union_right _ hp_in,
          Finset.mem_union_right _ hp_out, heP₀⟩
    · exfalso
      have hxr : x ∈ r.subtreeVerts := by
        by_contra hnr; rw [(ihr.empty_outside x hnr).1] at hL2; exact Finset.notMem_empty _ hL2
      obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds x τ₁ (Finset.mem_union_left _ hL2)).2 z₀ (he₁ hz₀)
      simp only [Finset.mem_union] at hFN
      rcases hFN with (hFL | hFR) | hJN
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J y)).1 τ₂ hFL).2 (he₂ hz₀))
          with hFo | hJ
        · have := (sl.fuseBdry_bounds y z₀ hFo).2; omega
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J y)).1 τ₂ hFR).2 (he₂ hz₀))
          with hFo | hJ
        · exact Finset.disjoint_left.mp ((ihr.activeBdry_disj y (hbag_eq ▸ hyb)).2 x hxr) hFo
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hL2, he₁ hz₀⟩))
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
      · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN y)).1 τ₂ hJN).2 (he₂ hz₀))
          with hJ | hF
        · have := (mkCircle3_verts_bounds _ hJ).1; omega
        · have := (mkCircle3_verts_bounds _ hF).1; omega
    · exfalso
      have hyl : y ∈ l.subtreeVerts := by
        by_contra hnl; rw [(ihl.empty_outside y hnl).2.1] at hF1; exact Finset.notMem_empty _ hF1
      have hz_lt := ((ihl.tri_bounds y τ₂ (Finset.mem_union_right _ hF1)).2 z₀ (he₂ hz₀)).2
      have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
        τ₁ hPt).2 (he₁ hz₀)
      rcases Finset.mem_union.mp hsub with h12 | h3
      · rcases Finset.mem_union.mp h12 with hA | hB
        · exact Finset.disjoint_left.mp ((ihl.activeBdry_disj x hxb).1 y hyl) hA
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hF1, he₂ hz₀⟩))
        · have := (sr.lockBdry_bounds x z₀ hB).1; omega
      · have := (mkCircle3_verts_bounds _ h3).1; omega
    · exfalso
      have hyr : y ∈ r.subtreeVerts := by
        by_contra hnr; rw [(ihr.empty_outside y hnr).2.1] at hF2; exact Finset.notMem_empty _ hF2
      obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds y τ₂ (Finset.mem_union_right _ hF2)).2 z₀ (he₂ hz₀)
      have hsub := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
        τ₁ hPt).2 (he₁ hz₀)
      rcases Finset.mem_union.mp hsub with h12 | h3
      · rcases Finset.mem_union.mp h12 with hA | hB
        · have := (sl.lockBdry_bounds x z₀ hA).2; omega
        · exact Finset.disjoint_left.mp ((ihr.activeBdry_disj x (hbag_eq ▸ hxb)).1 y hyr) hB
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hF2, he₂ hz₀⟩))
      · have := (mkCircle3_verts_bounds _ h3).1; omega
    · exfalso
      have hz1 := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1
        τ₁ hPt).2 (he₁ hz₀)
      have hz2 : z₀ ∈ (sl.fuseBdry y).verts ∪ (sr.fuseBdry y).verts ∪
          (jC y).verts ∪ (fN y).verts := by
        simp only [Finset.mem_union] at hFN ⊢
        rcases hFN with (hFL | hFR) | hJN
        · have := ((prismTriangles_props _ _ (hFL_J y)).1 τ₂ hFL).2 (he₂ hz₀)
          simp only [Finset.mem_union] at this; tauto
        · have := ((prismTriangles_props _ _ (hFR_J y)).1 τ₂ hFR).2 (he₂ hz₀)
          simp only [Finset.mem_union] at this; tauto
        · have := ((prismTriangles_props _ _ (hJ_FN y)).1 τ₂ hJN).2 (he₂ hz₀)
          simp only [Finset.mem_union] at this; tauto
      exact Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb y hyb) hz1 hz2

end Papers.arxiv_2603_05406

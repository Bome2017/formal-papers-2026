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

public import Papers.arxiv_2603_05406.WiPSJoinStruct
import Mathlib.Tactic

/-!
# WiPS Join-Bag Peeling, Two-Core, Coface Degree, and Full Inductive Invariant

This module completes `wipsInvariant_join` (peeling, two-core, edge-cylinder, and coface-degree
clauses) and proves the full structural induction `wipsBuild_invariant`, `isTwoDim_wipsComplex`,
and `hasTopCofaceDegreeAtMost_wipsComplex` over every valid `EdgeNiceTree`
(`00ARXIVmain.tex:2336-2489`).
-/

public section

namespace Papers.arxiv_2603_05406

private theorem wipsInvariant_join_coface_deg {V : Type*} [DecidableEq V]
    {l r : EdgeNiceTree V} {base : ℕ}
    {sl : WipsState V base} {sr : WipsState V sl.top}
    (hbag_eq : l.bag = r.bag)
    (ihl : WipsInvariant l base sl) (ihr : WipsInvariant r sl.top sr)
    (e : Finset ℕ) (he2 : e.card = 2) :
    (∀ w ∈ (EdgeNiceTree.join l r).bag,
      e ∈ ((stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockBdry w).edges ∪
          ((stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).fuseBdry w).edges →
      (((stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).allTris
          (EdgeNiceTree.join l r).subtreeVerts).filter (e ⊆ ·)).card = 1) ∧
    (((stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).allTris
        (EdgeNiceTree.join l r).subtreeVerts).filter (e ⊆ ·)).card ≤ 3 := by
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
  have hallTris_eq : S.allTris (l.subtreeVerts ∪ r.subtreeVerts) =
      sl.allTris l.subtreeVerts ∪ sr.allTris r.subtreeVerts ∪ l.bag.biUnion JNew := by
    ext τ
    simp only [WipsState.allTris_eq_biUnion, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨w, hw, hτ⟩
      simp only [WipsState.vertexTris_eq, S, stepJoin_lockTri, stepJoin_fuseTri] at hτ
      split_ifs at hτ with hwb
      · have hwb' : w ∈ l.bag := (hmem_bl w).mp hwb
        simp only [Finset.mem_union] at hτ
        rcases hτ with ((hL1 | hL2) | hPt) | ((((hF1 | hF2) | hFL) | hFR) | hJN)
        · exact Or.inl (Or.inl ⟨w, l.bag_subset_subtreeVerts hwb', Finset.mem_union_left _ hL1⟩)
        · exact Or.inl (Or.inr ⟨w, r.bag_subset_subtreeVerts (hbag_eq ▸ hwb'),
            Finset.mem_union_left _ hL2⟩)
        · exact Or.inr ⟨w, hwb', Finset.mem_union_left _ hPt⟩
        · exact Or.inl (Or.inl ⟨w, l.bag_subset_subtreeVerts hwb', Finset.mem_union_right _ hF1⟩)
        · exact Or.inl (Or.inr ⟨w, r.bag_subset_subtreeVerts (hbag_eq ▸ hwb'),
            Finset.mem_union_right _ hF2⟩)
        · exact Or.inr ⟨w, hwb', Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hFL))⟩
        · exact Or.inr ⟨w, hwb', Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hFR))⟩
        · exact Or.inr ⟨w, hwb', Finset.mem_union_right _ (Finset.mem_union_right _ hJN)⟩
      · simp only [Finset.mem_union] at hτ
        rcases hτ with (hL1 | hL2) | (hF1 | hF2)
        · have hwl : w ∈ l.subtreeVerts := by
            by_contra hnl; rw [(ihl.empty_outside w hnl).1] at hL1; exact Finset.notMem_empty _ hL1
          exact Or.inl (Or.inl ⟨w, hwl, Finset.mem_union_left _ hL1⟩)
        · have hwr : w ∈ r.subtreeVerts := by
            by_contra hnr; rw [(ihr.empty_outside w hnr).1] at hL2; exact Finset.notMem_empty _ hL2
          exact Or.inl (Or.inr ⟨w, hwr, Finset.mem_union_left _ hL2⟩)
        · have hwl : w ∈ l.subtreeVerts := by
            by_contra hnl; rw [(ihl.empty_outside w hnl).2.1] at hF1
            exact Finset.notMem_empty _ hF1
          exact Or.inl (Or.inl ⟨w, hwl, Finset.mem_union_right _ hF1⟩)
        · have hwr : w ∈ r.subtreeVerts := by
            by_contra hnr; rw [(ihr.empty_outside w hnr).2.1] at hF2
            exact Finset.notMem_empty _ hF2
          exact Or.inl (Or.inr ⟨w, hwr, Finset.mem_union_right _ hF2⟩)
    · rintro ((⟨w, hwl, hτ⟩ | ⟨w, hwr, hτ⟩) | ⟨w, hwb, hτ⟩)
      · refine ⟨w, Or.inl hwl, ?_⟩
        simp only [WipsState.vertexTris_eq, S, stepJoin_lockTri, stepJoin_fuseTri]
        split_ifs <;> (rcases Finset.mem_union.mp hτ with h | h <;> simp [h])
      · refine ⟨w, Or.inr hwr, ?_⟩
        simp only [WipsState.vertexTris_eq, S, stepJoin_lockTri, stepJoin_fuseTri]
        split_ifs <;> (rcases Finset.mem_union.mp hτ with h | h <;> simp [h])
      · refine ⟨w, Or.inl (l.bag_subset_subtreeVerts hwb), ?_⟩
        simp only [WipsState.vertexTris_eq, S, stepJoin_lockTri, stepJoin_fuseTri,
          (hmem_bl w).mpr hwb, ↓reduceIte]
        rcases Finset.mem_union.mp hτ with hPt | hF
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hPt)
        · rcases Finset.mem_union.mp hF with hFLR | hJN
          · rcases Finset.mem_union.mp hFLR with hFL | hFR
            · exact Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hFL)))
            · exact Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_union_right _ hFR))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hJN)
  rw [EdgeNiceTree.subtreeVerts_join, EdgeNiceTree.bag_join]
  rw [hallTris_eq]
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have huniq_J : ∀ x₁ ∈ l.bag, ∀ x₂ ∈ l.bag,
      (JNew x₁).filter (e ⊆ ·) ≠ ∅ → (JNew x₂).filter (e ⊆ ·) ≠ ∅ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne1 hne2
    by_contra hne
    obtain ⟨τ₁, hτ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hne1
    obtain ⟨τ₂, hτ₂⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
    obtain ⟨hτ₁J, heτ₁⟩ := Finset.mem_filter.mp hτ₁
    obtain ⟨hτ₂J, heτ₂⟩ := Finset.mem_filter.mp hτ₂
    have hsub_v : ∀ x τ₀, τ₀ ∈ JNew x →
        τ₀ ⊆ (sl.lockBdry x).verts ∪ (sr.lockBdry x).verts ∪ (lN x).verts ∪
          (sl.fuseBdry x).verts ∪ (sr.fuseBdry x).verts ∪ (jC x).verts ∪ (fN x).verts := by
      intro x τ₀ hτ₀
      simp only [JNew, Finset.mem_union] at hτ₀
      rcases hτ₀ with hPt | ((hFL | hFR) | hJN)
      · exact fun z hz => by
          have := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).1 τ₀ hPt).2 hz
          simp only [Finset.mem_union] at this ⊢; tauto
      · exact fun z hz => by
          have := ((prismTriangles_props _ _ (hFL_J x)).1 τ₀ hFL).2 hz
          simp only [Finset.mem_union] at this ⊢; tauto
      · exact fun z hz => by
          have := ((prismTriangles_props _ _ (hFR_J x)).1 τ₀ hFR).2 hz
          simp only [Finset.mem_union] at this ⊢; tauto
      · exact fun z hz => by
          have := ((prismTriangles_props _ _ (hJ_FN x)).1 τ₀ hJN).2 hz
          simp only [Finset.mem_union] at this ⊢; tauto
    exact Finset.disjoint_left.mp (hJNew_verts_disj_ne x₁ hx₁ x₂ hx₂ hne)
      (hsub_v x₁ τ₁ hτ₁J (heτ₁ hz₀)) (hsub_v x₂ τ₂ hτ₂J (heτ₂ hz₀))
  have hsplit_J := filter_biUnion_eq_singleton_or_empty l.bag JNew (e ⊆ ·) huniq_J
  have hle_top : ((sl.allTris l.subtreeVerts ∪ sr.allTris r.subtreeVerts ∪
      l.bag.biUnion JNew).filter (e ⊆ ·)).card ≤
      ((sl.allTris l.subtreeVerts).filter (e ⊆ ·)).card +
      ((sr.allTris r.subtreeVerts).filter (e ⊆ ·)).card +
      ((l.bag.biUnion JNew).filter (e ⊆ ·)).card := by
    have h1 := filter_union_card_le (sl.allTris l.subtreeVerts ∪ sr.allTris r.subtreeVerts)
      (l.bag.biUnion JNew) (e ⊆ ·)
    have h2 := filter_union_card_le (sl.allTris l.subtreeVerts) (sr.allTris r.subtreeVerts)
      (e ⊆ ·)
    omega
  have hJ_sum : ∀ x, ((JNew x).filter (e ⊆ ·)).card ≤
      ((Pt x).filter (e ⊆ ·)).card + ((CFL x).filter (e ⊆ ·)).card +
      ((CFR x).filter (e ⊆ ·)).card + ((CJN x).filter (e ⊆ ·)).card := by
    intro x
    dsimp only [JNew]
    have h1 := filter_union_card_le (Pt x) (CFL x ∪ CFR x ∪ CJN x) (e ⊆ ·)
    have h2 := filter_union_card_le (CFL x ∪ CFR x) (CJN x) (e ⊆ ·)
    have h3 := filter_union_card_le (CFL x) (CFR x) (e ⊆ ·)
    omega
  refine ⟨fun w hwb heB => ?_, ?_⟩
  · have hwb_bl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
    simp only [stepJoin_lockBdry, stepJoin_fuseBdry, hwb_bl, ↓reduceIte] at heB
    have h0_l := filter_allTris_empty_of_not_bounds ihl fun h => by
      have := (h z₀ hz₀).2
      rcases Finset.mem_union.mp heB with h1 | h2
      · have := (mkCircle3_verts_bounds _ ((lN w).edge_subset_verts h1 hz₀)).1; omega
      · have := (mkCircle3_verts_bounds _ ((fN w).edge_subset_verts h2 hz₀)).1; omega
    have h0_r := filter_allTris_empty_of_not_bounds ihr fun h => by
      have := (h z₀ hz₀).2
      rcases Finset.mem_union.mp heB with h1 | h2
      · have := (mkCircle3_verts_bounds _ ((lN w).edge_subset_verts h1 hz₀)).1; omega
      · have := (mkCircle3_verts_bounds _ ((fN w).edge_subset_verts h2 hz₀)).1; omega
    rcases Finset.mem_union.mp heB with heL | heF
    · have hc1 : ((Pt w).filter (e ⊆ ·)).card = 1 :=
        ((pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).2.2.2.2.2.2 e he2).1
          (Finset.mem_union_right _ heL)
      have hne_w : (JNew w).filter (e ⊆ ·) ≠ ∅ := by
        intro hemp
        have hsub : (Pt w).filter (e ⊆ ·) ⊆ (JNew w).filter (e ⊆ ·) :=
          Finset.filter_subset_filter _ Finset.subset_union_left
        have hle0 := Finset.card_le_card hsub
        rw [hc1, hemp, Finset.card_empty] at hle0; omega
      have hbi_eq : (l.bag.biUnion JNew).filter (e ⊆ ·) = (JNew w).filter (e ⊆ ·) := by
        rcases hsplit_J with hemp | ⟨x, hx, heq⟩
        · exfalso; apply hne_w
          exact Finset.subset_empty.mp (hemp ▸ Finset.filter_subset_filter _
            (Finset.subset_biUnion_of_mem JNew hwb))
        · rw [huniq_J x hx w hwb (heq ▸ Finset.Nonempty.ne_empty (by
            obtain ⟨τ, hτ⟩ := Finset.nonempty_iff_ne_empty.mpr hne_w
            exact ⟨τ, Finset.filter_subset_filter _ (Finset.subset_biUnion_of_mem JNew hwb) hτ⟩))
            hne_w] at heq
          exact heq
      have rLN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 6)
        ((lN w).edge_subset_verts heL hz₀)
      have h0_FL := ((prismTriangles_props _ _ (hFL_J w)).2.2.2.2.2 e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (sl.fuseBdry_bounds w z₀ h1).2; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) h2; omega
      have h0_FR := ((prismTriangles_props _ _ (hFR_J w)).2.2.2.2.2 e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (sr.fuseBdry_bounds w z₀ h1).2; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) h2; omega
      have h0_JN := ((prismTriangles_props _ _ (hJ_FN w)).2.2.2.2.2 e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) h1; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 3) h2; omega
      have hJw_le := hJ_sum w
      dsimp only [Pt, CFL, CFR, CJN] at hJw_le hc1
      rw [hc1, h0_FL, h0_FR, h0_JN, Finset.card_empty] at hJw_le
      simp only [h0_l, h0_r, hbi_eq, Finset.card_empty] at hle_top
      have hge : 1 ≤ ((sl.allTris l.subtreeVerts ∪ sr.allTris r.subtreeVerts ∪
          l.bag.biUnion JNew).filter (e ⊆ ·)).card := by
        rw [← hc1]
        exact Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_union_left.trans
            ((Finset.subset_biUnion_of_mem JNew hwb).trans Finset.subset_union_right)))
      omega
    · have hc1 : ((CJN w).filter (e ⊆ ·)).card = 1 :=
        ((prismTriangles_props _ _ (hJ_FN w)).2.2.2.2.2 e he2).1 (Finset.mem_union_right _ heF)
      have hne_w : (JNew w).filter (e ⊆ ·) ≠ ∅ := by
        intro hemp
        have hsub : (CJN w).filter (e ⊆ ·) ⊆ (JNew w).filter (e ⊆ ·) :=
          Finset.filter_subset_filter _
            (Finset.subset_union_right.trans Finset.subset_union_right)
        have hle0 := Finset.card_le_card hsub
        rw [hc1, hemp, Finset.card_empty] at hle0; omega
      have hbi_eq : (l.bag.biUnion JNew).filter (e ⊆ ·) = (JNew w).filter (e ⊆ ·) := by
        rcases hsplit_J with hemp | ⟨x, hx, heq⟩
        · exfalso; apply hne_w
          exact Finset.subset_empty.mp (hemp ▸ Finset.filter_subset_filter _
            (Finset.subset_biUnion_of_mem JNew hwb))
        · rw [huniq_J x hx w hwb (heq ▸ Finset.Nonempty.ne_empty (by
            obtain ⟨τ, hτ⟩ := Finset.nonempty_iff_ne_empty.mpr hne_w
            exact ⟨τ, Finset.filter_subset_filter _ (Finset.subset_biUnion_of_mem JNew hwb) hτ⟩))
            hne_w] at heq
          exact heq
      have rFN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 3)
        ((fN w).edge_subset_verts heF hz₀)
      have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR w) (hLR_LN w) (hLN_LL w)).2.2.2.2.2.2
        e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h12 | h3
        · rcases Finset.mem_union.mp h12 with hA | hB
          · have := (sl.lockBdry_bounds w z₀ hA).2; omega
          · have := (sr.lockBdry_bounds w z₀ hB).2; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 6) h3; omega
      have h0_FL := ((prismTriangles_props _ _ (hFL_J w)).2.2.2.2.2 e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (sl.fuseBdry_bounds w z₀ h1).2; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) h2; omega
      have h0_FR := ((prismTriangles_props _ _ (hFR_J w)).2.2.2.2.2 e he2).2.2 fun h => by
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (sr.fuseBdry_bounds w z₀ h1).2; omega
        · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) h2; omega
      have hJw_le := hJ_sum w
      dsimp only [Pt, CFL, CFR, CJN] at hJw_le hc1
      rw [hc1, h0_Pt, h0_FL, h0_FR, Finset.card_empty] at hJw_le
      simp only [h0_l, h0_r, hbi_eq, Finset.card_empty] at hle_top
      have hge : 1 ≤ ((sl.allTris l.subtreeVerts ∪ sr.allTris r.subtreeVerts ∪
          l.bag.biUnion JNew).filter (e ⊆ ·)).card := by
        rw [← hc1]
        exact Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_union_right.trans (Finset.subset_union_right.trans
            ((Finset.subset_biUnion_of_mem JNew hwb).trans Finset.subset_union_right))))
      omega
  · rcases hsplit_J with h0_J | ⟨x, hxb, hbi_eq⟩
    · rw [h0_J, Finset.card_empty] at hle_top
      by_cases hl_bd : ∀ z ∈ e, base ≤ z ∧ z < sl.top
      · have h0_r := filter_allTris_empty_of_not_bounds ihr fun h => by
          have := (hl_bd z₀ hz₀).2; have := (h z₀ hz₀).1; omega
        have hl3 := (ihl.coface_deg e he2).2
        rw [h0_r, Finset.card_empty] at hle_top; omega
      · have h0_l := filter_allTris_empty_of_not_bounds ihl hl_bd
        have hr3 := (ihr.coface_deg e he2).2
        rw [h0_l, Finset.card_empty] at hle_top; omega
    · rw [hbi_eq] at hle_top
      have hJx_le := hJ_sum x
      have hxr : x ∈ r.bag := hbag_eq ▸ hxb
      have hPt_le2 : ((Pt x).filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ (sl.lockBdry x).edges ∪ (sr.lockBdry x).edges ∪ (lN x).edges
        · rw [((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).2.2.2.2.2.2
            e he2).1 heB]; omega
        · exact ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).2.2.2.2.2.2
            e he2).2.1 heB
      have hFL_le2 : ((CFL x).filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ (sl.fuseBdry x).edges ∪ (jC x).edges
        · rw [((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).1 heB]; omega
        · exact ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.1 heB
      have hFR_le2 : ((CFR x).filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ (sr.fuseBdry x).edges ∪ (jC x).edges
        · rw [((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).1 heB]; omega
        · exact ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.1 heB
      have hJN_le2 : ((CJN x).filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ (jC x).edges ∪ (fN x).edges
        · rw [((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).1 heB]; omega
        · exact ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.1 heB
      dsimp only [Pt, CFL, CFR, CJN] at hJx_le hPt_le2 hFL_le2 hFR_le2 hJN_le2
      by_cases hl_bd : ∀ z ∈ e, base ≤ z ∧ z < sl.top
      · have h0_r := filter_allTris_empty_of_not_bounds ihr fun h => by
          have := (hl_bd z₀ hz₀).2; have := (h z₀ hz₀).1; omega
        have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 fun h => by
          have hlt := (hl_bd z₀ hz₀).2
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (sr.fuseBdry_bounds x z₀ h1).1; omega
          · have := (mkCircle3_verts_bounds _ h2).1; omega
        have h0_JN := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.2 fun h => by
          have hlt := (hl_bd z₀ hz₀).2
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (mkCircle3_verts_bounds _ h1).1; omega
          · have := (mkCircle3_verts_bounds _ h2).1; omega
        by_cases heLL : e ⊆ (sl.lockBdry x).verts
        · have heLL_m : e ∈ (sl.lockBdry x).edges := Circle3.mem_edges_iff.mpr ⟨he2, heLL⟩
          have hc1 := (ihl.coface_deg e he2).1 x hxb (Finset.mem_union_left _ heLL_m)
          have hPt1 := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x) (hLN_LL x)).2.2.2.2.2.2
            e he2).1 (Finset.mem_union_left _ (Finset.mem_union_left _ heLL_m))
          have h0_FL := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.2 fun h => by
            rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
            · exact Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb)
                (Finset.mem_union_left _ (Finset.mem_union_left _ (heLL hz₀)))
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hFo)))
            · have := (hl_bd z₀ hz₀).2; have := (mkCircle3_verts_bounds _ hJ).1; omega
          simp only [h0_r, hc1, Finset.card_empty] at hle_top; simp only [hPt1, h0_FL, h0_FR,
            h0_JN, Finset.card_empty] at hJx_le; omega
        · by_cases heFL : e ⊆ (sl.fuseBdry x).verts
          · have heFL_m : e ∈ (sl.fuseBdry x).edges := Circle3.mem_edges_iff.mpr ⟨he2, heFL⟩
            have hc1 := (ihl.coface_deg e he2).1 x hxb (Finset.mem_union_right _ heFL_m)
            have hFL1 := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).1
              (Finset.mem_union_left _ heFL_m)
            have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
              (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 fun h => by
              exact Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (h hz₀)
                (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (heFL hz₀))))
            simp only [h0_r, hc1, Finset.card_empty] at hle_top; simp only [h0_Pt, hFL1, h0_FR,
              h0_JN, Finset.card_empty] at hJx_le; omega
          · have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
              (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 fun h => heLL fun z hz => by
              have hlt := (hl_bd z hz).2
              rcases Finset.mem_union.mp (h hz) with h12 | h3
              · rcases Finset.mem_union.mp h12 with hA | hB
                · exact hA
                · have := (sr.lockBdry_bounds x z hB).1; omega
              · have := (mkCircle3_verts_bounds _ h3).1; omega
            have h0_FL := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.2 fun h =>
              heFL fun z hz => by
                have hlt := (hl_bd z hz).2
                rcases Finset.mem_union.mp (h hz) with hFo | hJ
                · exact hFo
                · have := (mkCircle3_verts_bounds _ hJ).1; omega
            have hl3 := (ihl.coface_deg e he2).2
            simp only [h0_r, Finset.card_empty] at hle_top; simp only [h0_Pt, h0_FL, h0_FR, h0_JN,
              Finset.card_empty] at hJx_le; omega
      · have h0_l := filter_allTris_empty_of_not_bounds ihl hl_bd
        rw [h0_l, Finset.card_empty] at hle_top
        by_cases hr_bd : ∀ z ∈ e, sl.top ≤ z ∧ z < m
        · have h0_FL := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.2 fun h => by
            obtain ⟨hge, hlt⟩ := hr_bd z₀ hz₀
            rcases Finset.mem_union.mp (h hz₀) with h1 | h2
            · have := (sl.fuseBdry_bounds x z₀ h1).2; omega
            · have := (mkCircle3_verts_bounds _ h2).1; omega
          have h0_JN := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.2 fun h => by
            obtain ⟨_, hlt⟩ := hr_bd z₀ hz₀
            rcases Finset.mem_union.mp (h hz₀) with h1 | h2
            · have := (mkCircle3_verts_bounds _ h1).1; omega
            · have := (mkCircle3_verts_bounds _ h2).1; omega
          by_cases heLR : e ⊆ (sr.lockBdry x).verts
          · have heLR_m : e ∈ (sr.lockBdry x).edges := Circle3.mem_edges_iff.mpr ⟨he2, heLR⟩
            have hc1 := (ihr.coface_deg e he2).1 x hxr (Finset.mem_union_left _ heLR_m)
            have hPt1 := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
              (hLN_LL x)).2.2.2.2.2.2 e he2).1
              (Finset.mem_union_left _ (Finset.mem_union_right _ heLR_m))
            have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 fun h => by
              rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
              · exact Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb)
                  (Finset.mem_union_left _ (Finset.mem_union_right _ (heLR hz₀)))
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hFo)))
              · have := (hr_bd z₀ hz₀).2; have := (mkCircle3_verts_bounds _ hJ).1; omega
            rw [hc1] at hle_top; simp only [hPt1, h0_FL, h0_FR, h0_JN,
              Finset.card_empty] at hJx_le; omega
          · by_cases heFR : e ⊆ (sr.fuseBdry x).verts
            · have heFR_m : e ∈ (sr.fuseBdry x).edges := Circle3.mem_edges_iff.mpr ⟨he2, heFR⟩
              have hc1 := (ihr.coface_deg e he2).1 x hxr (Finset.mem_union_right _ heFR_m)
              have hFR1 := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).1
                (Finset.mem_union_left _ heFR_m)
              have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
                (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 fun h =>
                Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (h hz₀)
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (heFR hz₀))))
              rw [hc1] at hle_top; simp only [h0_Pt, h0_FL, hFR1, h0_JN,
                Finset.card_empty] at hJx_le; omega
            · have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
                (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 fun h => heLR fun z hz => by
                obtain ⟨hge, hlt⟩ := hr_bd z hz
                rcases Finset.mem_union.mp (h hz) with h12 | h3
                · rcases Finset.mem_union.mp h12 with hA | hB
                  · have := (sl.lockBdry_bounds x z hA).2; omega
                  · exact hB
                · have := (mkCircle3_verts_bounds _ h3).1; omega
              have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 fun h =>
                heFR fun z hz => by
                  obtain ⟨_, hlt⟩ := hr_bd z hz
                  rcases Finset.mem_union.mp (h hz) with hFo | hJ
                  · exact hFo
                  · have := (mkCircle3_verts_bounds _ hJ).1; omega
              have hr3 := (ihr.coface_deg e he2).2
              simp only [h0_Pt, h0_FL, h0_FR, h0_JN, Finset.card_empty] at hJx_le; omega
        · have h0_r := filter_allTris_empty_of_not_bounds ihr hr_bd
          rw [h0_r, Finset.card_empty] at hle_top
          by_cases heJ : e ⊆ (jC x).verts
          · have heJ_m : e ∈ (jC x).edges := Circle3.mem_edges_iff.mpr ⟨he2, heJ⟩
            have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
              (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 fun h =>
              Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (h hz₀)
                (Finset.mem_union_left _ (Finset.mem_union_right _ (heJ hz₀)))
            have hFL1 := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).1
              (Finset.mem_union_right _ heJ_m)
            have hFR1 := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).1
              (Finset.mem_union_right _ heJ_m)
            have hJN1 := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).1
              (Finset.mem_union_left _ heJ_m)
            simp only [h0_Pt, hFL1, hFR1, hJN1, Finset.card_empty] at hJx_le; omega
          · by_cases hsubPt : e ⊆ (sl.lockBdry x).verts ∪ (sr.lockBdry x).verts ∪ (lN x).verts
            · have h0_FL := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.2 fun h =>
                Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (hsubPt hz₀)
                  (by have := h hz₀; simp only [Finset.mem_union] at this ⊢; tauto)
              have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 fun h =>
                Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (hsubPt hz₀)
                  (by have := h hz₀; simp only [Finset.mem_union] at this ⊢; tauto)
              have h0_JN := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.2 fun h =>
                Finset.disjoint_left.mp (hPt_verts_disj_fuse x hxb x hxb) (hsubPt hz₀)
                  (by have := h hz₀; simp only [Finset.mem_union] at this ⊢; tauto)
              simp only [h0_FL, h0_FR, h0_JN, Finset.card_empty] at hJx_le; omega
            · have h0_Pt := ((pantsTriangles_props _ _ _ (hLL_LR x) (hLR_LN x)
                (hLN_LL x)).2.2.2.2.2.2 e he2).2.2 hsubPt
              simp only [h0_Pt, Finset.card_empty] at hJx_le
              by_cases hsubFL : e ⊆ (sl.fuseBdry x).verts ∪ (jC x).verts
              · have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 fun h =>
                  heJ fun z hz => by
                    rcases Finset.mem_union.mp (hsubFL hz) with h1 | hJ
                    · rcases Finset.mem_union.mp (h hz) with h2 | hJ'
                      · have := (sl.fuseBdry_bounds x z h1).2
                        have := (sr.fuseBdry_bounds x z h2).1; omega
                      · exact hJ'
                    · exact hJ
                have h0_JN := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.2 fun h =>
                  heJ fun z hz => by
                    rcases Finset.mem_union.mp (hsubFL hz) with h1 | hJ
                    · rcases Finset.mem_union.mp (h hz) with hJ' | h2
                      · exact hJ'
                      · have := (sl.fuseBdry_bounds x z h1).2
                        have := (mkCircle3_verts_bounds _ h2).1; omega
                    · exact hJ
                simp only [h0_FR, h0_JN, Finset.card_empty] at hJx_le; omega
              · have h0_FL := ((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e he2).2.2 hsubFL
                simp only [h0_FL, Finset.card_empty] at hJx_le
                by_cases hsubFR : e ⊆ (sr.fuseBdry x).verts ∪ (jC x).verts
                · have h0_JN := ((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e he2).2.2
                    fun h => heJ fun z hz => by
                      rcases Finset.mem_union.mp (hsubFR hz) with h1 | hJ
                      · rcases Finset.mem_union.mp (h hz) with hJ' | h2
                        · exact hJ'
                        · have := (sr.fuseBdry_bounds x z h1).2
                          have := (mkCircle3_verts_bounds _ h2).1; omega
                      · exact hJ
                  simp only [h0_JN, Finset.card_empty] at hJx_le; omega
                · have h0_FR := ((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e he2).2.2 hsubFR
                  simp only [h0_FR, Finset.card_empty] at hJx_le; omega


theorem wipsInvariant_join {V : Type*} [DecidableEq V]
    {l r : EdgeNiceTree V} {base : ℕ}
    {sl : WipsState V base} {sr : WipsState V sl.top}
    (hbag_eq : l.bag = r.bag)
    (hdisj_sub : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts)
    (hl_val : l.Valid) (hr_val : r.Valid)
    (ihl : WipsInvariant l base sl) (ihr : WipsInvariant r sl.top sr) :
    WipsInvariant (.join l r) base (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr)
      := by
  have hst := wipsJoinStruct_stepJoin hbag_eq hdisj_sub hl_val hr_val ihl ihr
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
  refine
    { empty_outside := hst.empty_outside
      edgeCyl_outside := hst.edgeCyl_outside
      tri_bounds := hst.tri_bounds
      outCircles_bounds := hst.outCircles_bounds
      inPins_valid := hst.inPins_valid
      detonator_mem := hst.detonator_mem
      bdry_eq_forgotten := hst.bdry_eq_forgotten
      lockVerts_disj := hst.lockVerts_disj
      fuseVerts_disj := hst.fuseVerts_disj
      activeBdry_disj := hst.activeBdry_disj
      pieces_disj := hst.pieces_disj
      lock_fuse_shared := hst.lock_fuse_shared
      lock_peel_erase := fun w hw τ hτ => ?_
      lock_peel_bdry := fun w hw => ?_
      fuse_peel_bdry := fun w hw => ?_
      lock_twoCore := fun w hw => ?_
      edgeCyl_props := fun a b hadj => ?_
      coface_deg := fun e he2 =>
        wipsInvariant_join_coface_deg hbag_eq ihl ihr e he2 }
  · by_cases hwb : w ∈ l.bag
    · have hwl := l.bag_subset_subtreeVerts hwb
      have hwr := r.bag_subset_subtreeVerts (hbag_eq ▸ hwb)
      have hwb_bl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
      have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges w =
          sl.lockOutEdges w ∪ sr.lockOutEdges w := by
        simp [WipsState.lockOutEdges_eq, Finset.union_biUnion]
      rw [hout_eq]
      simp only [stepJoin_lockTri, stepJoin_lockBdry, hwb_bl, ↓reduceIte] at hτ ⊢
      obtain ⟨hPt_bd, hPt_A, hPt_B, _, hPt_er, _, _⟩ :=
        pantsTriangles_props (sl.lockBdry w) (sr.lockBdry w) (lN w) (hLL_LR w) (hLR_LN w) (hLN_LL w)
      have hsl_disj_sr : Disjoint (sl.lockTri w) (sr.lockTri w) :=
        (hsl_disj_sr_tri w w).mono Finset.subset_union_left Finset.subset_union_left
      have hsl_disj_Pt : Disjoint (sl.lockTri w) (Pt w) :=
        (hPt_disj_sl w w).mono_left Finset.subset_union_left
      have hsr_disj_Pt : Disjoint (sr.lockTri w) (Pt w) :=
        (hPt_disj_sr w w).mono_left Finset.subset_union_left
      have hsl_avoids : ∀ τ₀ ∈ sl.lockTri w, ∀ e ∈ (lN w).edges ∪ sr.lockOutEdges w, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        rcases Finset.mem_union.mp he with heN | heR
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(lN w).edge_card heN]; omega)
          have := ((ihl.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
          have := (mkCircle3_verts_bounds _ ((lN w).edge_subset_verts heN hz)).1; omega
        · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heR
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have := ((ihl.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
          have := ((ihr.outCircles_bounds w P₀ hP₀).1 z (P₀.edge_subset_verts heP₀ hz)).1; omega
      have hsr_avoids : ∀ τ₀ ∈ sr.lockTri w, ∀ e ∈ (lN w).edges ∪ sl.lockOutEdges w, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        rcases Finset.mem_union.mp he with heN | heL
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(lN w).edge_card heN]; omega)
          have := ((ihr.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
          have := (mkCircle3_verts_bounds _ ((lN w).edge_subset_verts heN hz)).1; omega
        · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heL
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have := ((ihr.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).1
          have := ((ihl.outCircles_bounds w P₀ hP₀).1 z (P₀.edge_subset_verts heP₀ hz)).2; omega
      have hPt_avoids : ∀ τ₀ ∈ Pt w, ∀ e ∈ sl.lockOutEdges w ∪ sr.lockOutEdges w, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        rcases Finset.mem_union.mp he with heL | heR
        · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heL
          obtain ⟨hbd, hdisj, _⟩ := ihl.outCircles_bounds w P₀ hP₀
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have hzP := P₀.edge_subset_verts heP₀ hz
          have hz_lt := (hbd z hzP).2
          rcases Finset.mem_union.mp ((hPt_bd τ₀ hτ₀).2 (heτ₀ hz)) with h12 | h3
          · rcases Finset.mem_union.mp h12 with hA | hB
            · exact Finset.disjoint_left.mp hdisj hzP hA
            · have := (sr.lockBdry_bounds w z hB).1; omega
          · have := (mkCircle3_verts_bounds _ h3).1; omega
        · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heR
          obtain ⟨hbd, hdisj, _⟩ := ihr.outCircles_bounds w P₀ hP₀
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have hzP := P₀.edge_subset_verts heP₀ hz
          obtain ⟨hz_ge, hz_lt⟩ := hbd z hzP
          rcases Finset.mem_union.mp ((hPt_bd τ₀ hτ₀).2 (heτ₀ hz)) with h12 | h3
          · rcases Finset.mem_union.mp h12 with hA | hB
            · have := (sl.lockBdry_bounds w z hA).2; omega
            · exact Finset.disjoint_left.mp hdisj hzP hB
          · have := (mkCircle3_verts_bounds _ h3).1; omega
      have hsep_L : ∀ τ₁ ∈ sl.lockTri w, ∀ τ₂ ∈ sr.lockTri w ∪ Pt w, ∀ e : Finset ℕ,
          e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ (sl.lockBdry w).edges := by
        intro τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        have hz_lt := ((ihl.tri_bounds w τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)).2
        rcases Finset.mem_union.mp hτ₂ with hR | hP
        · have := ((ihr.tri_bounds w τ₂ (Finset.mem_union_left _ hR)).2 z (he₂ hz)).1; omega
        · rcases Finset.mem_union.mp ((hPt_bd τ₂ hP).2 (he₂ hz)) with h12 | h3
          · rcases Finset.mem_union.mp h12 with hA | hB
            · exact hA
            · have := (sr.lockBdry_bounds w z hB).1; omega
          · have := (mkCircle3_verts_bounds _ h3).1; omega
      have hsep_R : ∀ τ₁ ∈ sr.lockTri w, ∀ τ₂ ∈ sl.lockTri w ∪ Pt w, ∀ e : Finset ℕ,
          e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ (sr.lockBdry w).edges := by
        intro τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds w τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)
        rcases Finset.mem_union.mp hτ₂ with hL | hP
        · have := ((ihl.tri_bounds w τ₂ (Finset.mem_union_left _ hL)).2 z (he₂ hz)).2; omega
        · rcases Finset.mem_union.mp ((hPt_bd τ₂ hP).2 (he₂ hz)) with h12 | h3
          · rcases Finset.mem_union.mp h12 with hA | hB
            · have := (sl.lockBdry_bounds w z hA).2; omega
            · exact hB
          · have := (mkCircle3_verts_bounds _ h3).1; omega
      have hpeel_L_bdry : PeelsTo (↑((lN w).edges ∪ (sl.lockOutEdges w ∪ sr.lockOutEdges w)))
          (sl.lockTri w) ∅ :=
        ((ihl.lock_peel_bdry w hwl).avoid_disjoint (B := ↑((lN w).edges ∪ sr.lockOutEdges w))
          fun τ₀ hτ₀ e he => hsl_avoids τ₀ hτ₀ e (by simpa using he)).mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
      have hpeel_R_bdry : PeelsTo (↑((lN w).edges ∪ (sl.lockOutEdges w ∪ sr.lockOutEdges w)))
          (sr.lockTri w) ∅ :=
        ((ihr.lock_peel_bdry w hwr).avoid_disjoint (B := ↑((lN w).edges ∪ sl.lockOutEdges w))
          fun τ₀ hτ₀ e he => hsr_avoids τ₀ hτ₀ e (by simpa using he)).mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
      simp only [Finset.mem_union] at hτ
      rcases hτ with (hτL | hτR) | hτP
      · have hnotR : τ ∉ sr.lockTri w := Finset.disjoint_left.mp hsl_disj_sr hτL
        have hnotP : τ ∉ Pt w := Finset.disjoint_left.mp hsl_disj_Pt hτL
        have her : (sl.lockTri w ∪ sr.lockTri w ∪ Pt w).erase τ =
            (sl.lockTri w).erase τ ∪ (Pt w ∪ sr.lockTri w) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, (h1 | h2) | h3⟩
            · exact Or.inl ⟨hne, h1⟩
            · exact Or.inr (Or.inr h2)
            · exact Or.inr (Or.inl h3)
          · rintro (⟨hne, h1⟩ | (h3 | h2))
            · exact ⟨hne, Or.inl (Or.inl h1)⟩
            · exact ⟨fun h => hnotP (h ▸ h3), Or.inr h3⟩
            · exact ⟨fun h => hnotR (h ▸ h2), Or.inl (Or.inr h2)⟩
        rw [her]
        have hp1 := ((ihl.lock_peel_erase w hwl τ hτL).avoid_disjoint
          (B := ↑((lN w).edges ∪ sr.lockOutEdges w)) fun τ₀ hτ₀ e he =>
            hsl_avoids τ₀ (Finset.erase_subset _ _ hτ₀) e (by simpa using he)).peel_union_left
          (Pt w ∪ sr.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
            left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _ (hsep_L τ₁ (Finset.erase_subset _ _ hτ₁) τ₂
              (by simpa [Finset.union_comm] using hτ₂) e he2 he₁ he₂)
        have hp2 := (hPt_A.avoid_disjoint (B := ↑(sl.lockOutEdges w ∪ sr.lockOutEdges w))
          fun τ₀ hτ₀ e he => hPt_avoids τ₀ hτ₀ e (by simpa using he)).peel_union_left
          (sr.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
            left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _ (hsep_R τ₂ hτ₂ τ₁ (Finset.mem_union_right _ hτ₁)
              e he2 he₂ he₁)
        exact (hp1.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto).trans
          ((hp2.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto).trans
            hpeel_R_bdry)
      · have hnotL : τ ∉ sl.lockTri w := fun h => Finset.disjoint_left.mp hsl_disj_sr h hτR
        have hnotP : τ ∉ Pt w := Finset.disjoint_left.mp hsr_disj_Pt hτR
        have her : (sl.lockTri w ∪ sr.lockTri w ∪ Pt w).erase τ =
            (sr.lockTri w).erase τ ∪ (Pt w ∪ sl.lockTri w) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, (h1 | h2) | h3⟩
            · exact Or.inr (Or.inr h1)
            · exact Or.inl ⟨hne, h2⟩
            · exact Or.inr (Or.inl h3)
          · rintro (⟨hne, h2⟩ | (h3 | h1))
            · exact ⟨hne, Or.inl (Or.inr h2)⟩
            · exact ⟨fun h => hnotP (h ▸ h3), Or.inr h3⟩
            · exact ⟨fun h => hnotL (h ▸ h1), Or.inl (Or.inl h1)⟩
        rw [her]
        have hp1 := ((ihr.lock_peel_erase w hwr τ hτR).avoid_disjoint
          (B := ↑((lN w).edges ∪ sl.lockOutEdges w)) fun τ₀ hτ₀ e he =>
            hsr_avoids τ₀ (Finset.erase_subset _ _ hτ₀) e (by simpa using he)).peel_union_left
          (Pt w ∪ sl.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
            left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _ (hsep_R τ₁ (Finset.erase_subset _ _ hτ₁) τ₂
              (by simpa [Finset.union_comm] using hτ₂) e he2 he₁ he₂)
        have hp2 := (hPt_B.avoid_disjoint (B := ↑(sl.lockOutEdges w ∪ sr.lockOutEdges w))
          fun τ₀ hτ₀ e he => hPt_avoids τ₀ hτ₀ e (by simpa using he)).peel_union_left
          (sl.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
            left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _ (hsep_L τ₂ hτ₂ τ₁ (Finset.mem_union_right _ hτ₁)
              e he2 he₂ he₁)
        exact (hp1.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto).trans
          ((hp2.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto).trans
            hpeel_L_bdry)
      · have hnotL : τ ∉ sl.lockTri w := fun h => Finset.disjoint_left.mp hsl_disj_Pt h hτP
        have hnotR : τ ∉ sr.lockTri w := fun h => Finset.disjoint_left.mp hsr_disj_Pt h hτP
        have her : (sl.lockTri w ∪ sr.lockTri w ∪ Pt w).erase τ =
            (Pt w).erase τ ∪ (sl.lockTri w ∪ sr.lockTri w) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, (h1 | h2) | h3⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl ⟨hne, h3⟩
          · rintro (⟨hne, h3⟩ | (h1 | h2))
            · exact ⟨hne, Or.inr h3⟩
            · exact ⟨fun h => hnotL (h ▸ h1), Or.inl (Or.inl h1)⟩
            · exact ⟨fun h => hnotR (h ▸ h2), Or.inl (Or.inr h2)⟩
        rw [her]
        have hp1 := ((hPt_er τ hτP).avoid_disjoint (B := ↑(sl.lockOutEdges w ∪ sr.lockOutEdges w))
          fun τ₀ hτ₀ e he =>
            hPt_avoids τ₀ (Finset.erase_subset _ _ hτ₀) e (by simpa using he)).peel_union_left
          (sl.lockTri w ∪ sr.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
            left; rw [Finset.mem_coe]
            apply Finset.mem_union_left
            rcases Finset.mem_union.mp hτ₂ with hL | hR
            · exact Finset.mem_union_left _
                (hsep_L τ₂ hL τ₁ (Finset.mem_union_right _ (Finset.erase_subset _ _ hτ₁))
                  e he2 he₂ he₁)
            · exact Finset.mem_union_right _
                (hsep_R τ₂ hR τ₁ (Finset.mem_union_right _ (Finset.erase_subset _ _ hτ₁))
                  e he2 he₂ he₁)
        have hp2 := hpeel_L_bdry.peel_union_left (sr.lockTri w)
          fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have := ((ihl.tri_bounds w τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)).2
          have := ((ihr.tri_bounds w τ₂ (Finset.mem_union_left _ hτ₂)).2 z (he₂ hz)).1; omega
        exact (hp1.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto).trans
          (hp2.trans hpeel_R_bdry)
    · have hnb' : w ∉ l.bag.toList := fun h => hwb ((hmem_bl w).mp h)
      by_cases hwl : w ∈ l.subtreeVerts
      · have hnr := hnot_r_of_l w hwl hwb
        obtain ⟨hr1, _, hr3, _⟩ := ihr.empty_outside w hnr
        have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges
            w = sl.lockOutEdges w := by
          simp [WipsState.lockOutEdges_eq, hr3]
        rw [hout_eq]
        simp only [stepJoin_lockTri, stepJoin_lockBdry, hnb', hwl, hr1, Finset.union_empty,
          ↓reduceIte] at hτ ⊢
        exact ihl.lock_peel_erase w hwl τ hτ
      · have hwr := (Finset.mem_union.mp hw).resolve_left hwl
        obtain ⟨hl1, _, hl3, _⟩ := ihl.empty_outside w hwl
        have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges
            w = sr.lockOutEdges w := by
          simp [WipsState.lockOutEdges_eq, hl3]
        rw [hout_eq]
        simp only [stepJoin_lockTri, stepJoin_lockBdry, hnb', hwl, hl1, Finset.empty_union,
          ↓reduceIte] at hτ ⊢
        exact ihr.lock_peel_erase w hwr τ hτ
  · by_cases hwb : w ∈ l.bag
    · have hwl := l.bag_subset_subtreeVerts hwb
      have hwr := r.bag_subset_subtreeVerts (hbag_eq ▸ hwb)
      have hwb_bl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
      have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges w =
          sl.lockOutEdges w ∪ sr.lockOutEdges w := by
        simp [WipsState.lockOutEdges_eq, Finset.union_biUnion]
      rw [hout_eq]
      simp only [stepJoin_lockTri, hwb_bl, ↓reduceIte]
      change PeelsTo (↑(sl.lockOutEdges w ∪ sr.lockOutEdges w))
        (sl.lockTri w ∪ sr.lockTri w ∪ Pt w) ∅
      rw [Finset.union_comm (sl.lockTri w ∪ sr.lockTri w) (Pt w)]
      obtain ⟨hPt_bd, _, _, hPt_C, _, _, _⟩ :=
        pantsTriangles_props (sl.lockBdry w) (sr.lockBdry w) (lN w) (hLL_LR w) (hLR_LN w) (hLN_LL w)
      have hp1 := (hPt_C.avoid_disjoint (B := ↑(sl.lockOutEdges w ∪ sr.lockOutEdges w))
        fun τ₀ hτ₀ e he heτ₀ => by
          rcases (by simpa using he : e ∈ sl.lockOutEdges w ∨ e ∈ sr.lockOutEdges w) with heL | heR
          · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heL
            obtain ⟨hbd, hdisj, _⟩ := ihl.outCircles_bounds w P₀ hP₀
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
            have hzP := P₀.edge_subset_verts heP₀ hz
            have hz_lt := (hbd z hzP).2
            rcases Finset.mem_union.mp ((hPt_bd τ₀ hτ₀).2 (heτ₀ hz)) with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · exact Finset.disjoint_left.mp hdisj hzP hA
              · have := (sr.lockBdry_bounds w z hB).1; omega
            · have := (mkCircle3_verts_bounds _ h3).1; omega
          · obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp heR
            obtain ⟨hbd, hdisj, _⟩ := ihr.outCircles_bounds w P₀ hP₀
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
            have hzP := P₀.edge_subset_verts heP₀ hz
            obtain ⟨hz_ge, hz_lt⟩ := hbd z hzP
            rcases Finset.mem_union.mp ((hPt_bd τ₀ hτ₀).2 (heτ₀ hz)) with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · have := (sl.lockBdry_bounds w z hA).2; omega
              · exact Finset.disjoint_left.mp hdisj hzP hB
            · have := (mkCircle3_verts_bounds _ h3).1; omega).peel_union_left
        (sl.lockTri w ∪ sr.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left; rw [Finset.mem_coe]
          rcases Finset.mem_union.mp hτ₂ with hL | hR
          · apply Finset.mem_union_left; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
            have hz_lt := ((ihl.tri_bounds w τ₂ (Finset.mem_union_left _ hL)).2 z (he₂ hz)).2
            rcases Finset.mem_union.mp ((hPt_bd τ₁ hτ₁).2 (he₁ hz)) with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · exact hA
              · have := (sr.lockBdry_bounds w z hB).1; omega
            · have := (mkCircle3_verts_bounds _ h3).1; omega
          · apply Finset.mem_union_right; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
            obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds w τ₂ (Finset.mem_union_left _ hR)).2 z (he₂ hz)
            rcases Finset.mem_union.mp ((hPt_bd τ₁ hτ₁).2 (he₁ hz)) with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA | hB
              · have := (sl.lockBdry_bounds w z hA).2; omega
              · exact hB
            · have := (mkCircle3_verts_bounds _ h3).1; omega
      have hpL := (ihl.lock_peel_bdry w hwl).avoid_disjoint (B := (sr.lockOutEdges w : Set _))
        fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have := ((ihl.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
          have := ((ihr.outCircles_bounds w P₀ hP₀).1 z (P₀.edge_subset_verts heP₀ hz)).1; omega
      have hpR := (ihr.lock_peel_bdry w hwr).avoid_disjoint (B := (sl.lockOutEdges w : Set _))
        fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
          have := ((ihr.tri_bounds w τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).1
          have := ((ihl.outCircles_bounds w P₀ hP₀).1 z (P₀.edge_subset_verts heP₀ hz)).2; omega
      have hp2 := (hpL.mono_aglet
        (show ((sl.lockOutEdges w ∪ sr.lockOutEdges w : Finset (Finset ℕ)) : Set (Finset ℕ)) ⊆
            ((sl.lockOutEdges w : Set (Finset ℕ)) ∪ (sr.lockOutEdges w : Set (Finset ℕ))) by
          simp)).peel_union_left
        (sr.lockTri w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have := ((ihl.tri_bounds w τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)).2
          have := ((ihr.tri_bounds w τ₂ (Finset.mem_union_left _ hτ₂)).2 z (he₂ hz)).1; omega
      exact (hp1.mono_aglet Set.subset_union_right).trans
        (hp2.trans (hpR.mono_aglet
          (show ((sl.lockOutEdges w ∪ sr.lockOutEdges w : Finset (Finset ℕ)) : Set (Finset ℕ)) ⊆
              ((sr.lockOutEdges w : Set (Finset ℕ)) ∪ (sl.lockOutEdges w : Set (Finset ℕ))) by
            intro e he; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢
            tauto)))
    · have hnb' : w ∉ l.bag.toList := fun h => hwb ((hmem_bl w).mp h)
      by_cases hwl : w ∈ l.subtreeVerts
      · have hnr := hnot_r_of_l w hwl hwb
        obtain ⟨hr1, _, hr3, _⟩ := ihr.empty_outside w hnr
        have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges
            w = sl.lockOutEdges w := by
          simp [WipsState.lockOutEdges_eq, hr3]
        rw [hout_eq]
        simp only [stepJoin_lockTri, hnb', hr1, Finset.union_empty, ↓reduceIte]
        exact ihl.lock_peel_bdry w hwl
      · have hwr := (Finset.mem_union.mp hw).resolve_left hwl
        obtain ⟨hl1, _, hl3, _⟩ := ihl.empty_outside w hwl
        have hout_eq : (stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr).lockOutEdges
            w = sr.lockOutEdges w := by
          simp [WipsState.lockOutEdges_eq, hl3]
        rw [hout_eq]
        simp only [stepJoin_lockTri, hnb', hl1, Finset.empty_union, ↓reduceIte]
        exact ihr.lock_peel_bdry w hwr
  · by_cases hwb : w ∈ l.bag
    · have hwl := l.bag_subset_subtreeVerts hwb
      have hwr := r.bag_subset_subtreeVerts (hbag_eq ▸ hwb)
      have hwb_bl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
      simp only [stepJoin_fuseBdry, stepJoin_fuseTri, hwb_bl, ↓reduceIte]
      have hre : sl.fuseTri w ∪ sr.fuseTri w ∪ CFL w ∪ CFR w ∪ CJN w =
          sl.fuseTri w ∪ (sr.fuseTri w ∪ (CFL w ∪ (CFR w ∪ CJN w))) := by
        simp [Finset.union_assoc]
      rw [hre]
      have hpL := ((ihl.fuse_peel_bdry w hwl).avoid_disjoint (B := ((fN w).edges : Set _))
        fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(fN w).edge_card he]; omega)
          have := ((ihl.tri_bounds w τ₀ (Finset.mem_union_right _ hτ₀)).2 z (heτ₀ hz)).2
          have := (mkCircle3_verts_bounds _ ((fN w).edge_subset_verts he hz)).1
          omega).peel_union_left
        (sr.fuseTri w ∪ (CFL w ∪ (CFR w ∪ CJN w))) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          have hz_lt := ((ihl.tri_bounds w τ₁ (Finset.mem_union_right _ hτ₁)).2 z (he₁ hz)).2
          simp only [Finset.mem_union] at hτ₂
          rcases hτ₂ with hR | hFL | hFR | hJN
          · have := ((ihr.tri_bounds w τ₂ (Finset.mem_union_right _ hR)).2 z (he₂ hz)).1; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J w)).1 τ₂ hFL).2
              (he₂ hz)) with hFo | hJ
            · exact hFo
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J w)).1 τ₂ hFR).2
              (he₂ hz)) with hFo | hJ
            · have := (sr.fuseBdry_bounds w z hFo).1; omega
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN w)).1 τ₂ hJN).2
              (he₂ hz)) with hJ | hFn
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
            · have := (mkCircle3_verts_bounds _ hFn).1; omega
      have hpR := ((ihr.fuse_peel_bdry w hwr).avoid_disjoint (B := ((fN w).edges : Set _))
        fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(fN w).edge_card he]; omega)
          have := ((ihr.tri_bounds w τ₀ (Finset.mem_union_right _ hτ₀)).2 z (heτ₀ hz)).2
          have := (mkCircle3_verts_bounds _ ((fN w).edge_subset_verts he hz)).1
          omega).peel_union_left
        (CFL w ∪ (CFR w ∪ CJN w)) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          obtain ⟨hz_ge, hz_lt⟩ := (ihr.tri_bounds w τ₁ (Finset.mem_union_right _ hτ₁)).2 z (he₁ hz)
          simp only [Finset.mem_union] at hτ₂
          rcases hτ₂ with hFL | hFR | hJN
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J w)).1 τ₂ hFL).2
              (he₂ hz)) with hFo | hJ
            · have := (sl.fuseBdry_bounds w z hFo).2; omega
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J w)).1 τ₂ hFR).2
              (he₂ hz)) with hFo | hJ
            · exact hFo
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
          · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN w)).1 τ₂ hJN).2
              (he₂ hz)) with hJ | hFn
            · have := (mkCircle3_verts_bounds _ hJ).1; omega
            · have := (mkCircle3_verts_bounds _ hFn).1; omega
      have hpFL := ((prismTriangles_props _ _ (hFL_J w)).2.1.avoid_disjoint
        (B := ((fN w).edges : Set _)) fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(fN w).edge_card he]; omega)
          have rFN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 3)
            ((fN w).edge_subset_verts he hz)
          rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J w)).1 τ₀ hτ₀).2
            (heτ₀ hz)) with hFo | hJ
          · have := (sl.fuseBdry_bounds w z hFo).2; omega
          · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) hJ; omega).peel_union_left
        (CFR w ∪ CJN w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFL_J w)).1 τ₁ hτ₁).2
            (he₁ hz)) with hFo | hJ
          · have hlt := (sl.fuseBdry_bounds w z hFo).2
            rcases Finset.mem_union.mp hτ₂ with hFR | hJN
            · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J w)).1 τ₂ hFR).2
                (he₂ hz)) with hFo2 | hJ2
              · have := (sr.fuseBdry_bounds w z hFo2).1; omega
              · have := (mkCircle3_verts_bounds _ hJ2).1; omega
            · rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN w)).1 τ₂ hJN).2
                (he₂ hz)) with hJ2 | hFn
              · have := (mkCircle3_verts_bounds _ hJ2).1; omega
              · have := (mkCircle3_verts_bounds _ hFn).1; omega
          · exact hJ
      have hpFR := ((prismTriangles_props _ _ (hFR_J w)).2.1.avoid_disjoint
        (B := ((fN w).edges : Set _)) fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(fN w).edge_card he]; omega)
          have rFN := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w + 3)
            ((fN w).edge_subset_verts he hz)
          rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J w)).1 τ₀ hτ₀).2
            (heτ₀ hz)) with hFo | hJ
          · have := (sr.fuseBdry_bounds w z hFo).2; omega
          · have := mkCircle3_verts_bounds (m + 9 * bagList.idxOf w) hJ; omega).peel_union_left
        (CJN w) fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left; refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hFR_J w)).1 τ₁ hτ₁).2
            (he₁ hz)) with hFo | hJ
          · have hlt := (sr.fuseBdry_bounds w z hFo).2
            rcases Finset.mem_union.mp (((prismTriangles_props _ _ (hJ_FN w)).1 τ₂ hτ₂).2
              (he₂ hz)) with hJ2 | hFn
            · have := (mkCircle3_verts_bounds _ hJ2).1; omega
            · have := (mkCircle3_verts_bounds _ hFn).1; omega
          · exact hJ
      exact (hpL.mono_aglet Set.subset_union_right).trans
        ((hpR.mono_aglet Set.subset_union_right).trans
          ((hpFL.mono_aglet Set.subset_union_right).trans
            ((hpFR.mono_aglet Set.subset_union_right).trans
              (prismTriangles_props _ _ (hJ_FN w)).2.1)))
    · have hnb' : w ∉ l.bag.toList := fun h => hwb ((hmem_bl w).mp h)
      by_cases hwl : w ∈ l.subtreeVerts
      · have hnr := hnot_r_of_l w hwl hwb
        obtain ⟨_, hr2, _, _⟩ := ihr.empty_outside w hnr
        simp only [stepJoin_fuseBdry, stepJoin_fuseTri, hnb', hwl, hr2, Finset.union_empty,
          ↓reduceIte]
        exact ihl.fuse_peel_bdry w hwl
      · have hwr := (Finset.mem_union.mp hw).resolve_left hwl
        obtain ⟨_, hl2, _, _⟩ := ihl.empty_outside w hwl
        simp only [stepJoin_fuseBdry, stepJoin_fuseTri, hnb', hwl, hl2, Finset.empty_union,
          ↓reduceIte]
        exact ihr.fuse_peel_bdry w hwr
  · by_cases hwb : w ∈ l.bag
    · have hwl := l.bag_subset_subtreeVerts hwb
      have hwr := r.bag_subset_subtreeVerts (hbag_eq ▸ hwb)
      have hwb_bl : w ∈ l.bag.toList := (hmem_bl w).mpr hwb
      simp only [stepJoin_lockTri, stepJoin_lockBdry, hwb_bl, ↓reduceIte]
      obtain ⟨hPt_bd, _, _, _, _, hPt_core, hPt_deg⟩ :=
        pantsTriangles_props (sl.lockBdry w) (sr.lockBdry w) (lN w) (hLL_LR w) (hLR_LN w) (hLN_LL w)
      have hcov_LL : ∀ e ∈ (sl.lockBdry w).edges, ∃ τ ∈ Pt w, e ⊂ τ := fun e he =>
        exists_ssubset_of_filter_pos (fun τ hτ => (hPt_bd τ hτ).1) ((sl.lockBdry w).edge_card he)
          (by rw [(hPt_deg e ((sl.lockBdry w).edge_card he)).1
            (Finset.mem_union_left _ (Finset.mem_union_left _ he))]; omega)
      have hcov_LR : ∀ e ∈ (sr.lockBdry w).edges, ∃ τ ∈ Pt w, e ⊂ τ := fun e he =>
        exists_ssubset_of_filter_pos (fun τ hτ => (hPt_bd τ hτ).1) ((sr.lockBdry w).edge_card he)
          (by rw [(hPt_deg e ((sr.lockBdry w).edge_card he)).1
            (Finset.mem_union_left _ (Finset.mem_union_right _ he))]; omega)
      have hcov_LN : ∀ e ∈ (lN w).edges, ∃ τ ∈ sl.lockTri w ∪ sr.lockTri w ∪ Pt w, e ⊂ τ := by
        intro e he
        obtain ⟨τ, hτ, hss⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hPt_bd τ hτ).1)
          ((lN w).edge_card he)
          (by rw [(hPt_deg e ((lN w).edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
        exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩
      refine ⟨fun τ hτ z hz => ?_, hcov_LN⟩
      simp only [Finset.mem_union] at hτ
      rcases hτ with (hL | hR) | hP
      · rcases (ihl.lock_twoCore w hwl).1 τ hL z hz with heB | ⟨τ', hτ', hne, hss⟩
        · obtain ⟨τ', hτ', hss⟩ := hcov_LL _ heB
          exact Or.inr ⟨τ', Finset.mem_union_right _ hτ',
            fun heq => Finset.disjoint_left.mp
              ((hPt_disj_sl w w).mono_left Finset.subset_union_left)
              hL (heq ▸ hτ'), hss⟩
        · exact Or.inr ⟨τ', Finset.mem_union_left _ (Finset.mem_union_left _ hτ'), hne, hss⟩
      · rcases (ihr.lock_twoCore w hwr).1 τ hR z hz with heB | ⟨τ', hτ', hne, hss⟩
        · obtain ⟨τ', hτ', hss⟩ := hcov_LR _ heB
          exact Or.inr ⟨τ', Finset.mem_union_right _ hτ',
            fun heq => Finset.disjoint_left.mp
              ((hPt_disj_sr w w).mono_left Finset.subset_union_left)
              hR (heq ▸ hτ'), hss⟩
        · exact Or.inr ⟨τ', Finset.mem_union_left _ (Finset.mem_union_right _ hτ'), hne, hss⟩
      · rcases hPt_core τ hP z hz with heB | ⟨τ', hτ', hne, hss⟩
        · rcases Finset.mem_union.mp heB with heAB | heC
          · rcases Finset.mem_union.mp heAB with heA | heB'
            · obtain ⟨τ', hτ', hss⟩ := (ihl.lock_twoCore w hwl).2 _ heA
              exact Or.inr ⟨τ', Finset.mem_union_left _ (Finset.mem_union_left _ hτ'),
                fun heq => Finset.disjoint_left.mp
                  ((hPt_disj_sl w w).mono_left Finset.subset_union_left) hτ' (heq.symm ▸ hP), hss⟩
            · obtain ⟨τ', hτ', hss⟩ := (ihr.lock_twoCore w hwr).2 _ heB'
              exact Or.inr ⟨τ', Finset.mem_union_left _ (Finset.mem_union_right _ hτ'),
                fun heq => Finset.disjoint_left.mp
                  ((hPt_disj_sr w w).mono_left Finset.subset_union_left) hτ' (heq.symm ▸ hP), hss⟩
          · exact Or.inl heC
        · exact Or.inr ⟨τ', Finset.mem_union_right _ hτ', hne, hss⟩
    · have hnb' : w ∉ l.bag.toList := fun h => hwb ((hmem_bl w).mp h)
      by_cases hwl : w ∈ l.subtreeVerts
      · have hnr := hnot_r_of_l w hwl hwb
        obtain ⟨hr1, _, _, _⟩ := ihr.empty_outside w hnr
        simp only [stepJoin_lockTri, stepJoin_lockBdry, hnb', hwl, hr1, Finset.union_empty,
          ↓reduceIte]
        exact ihl.lock_twoCore w hwl
      · have hwr := (Finset.mem_union.mp hw).resolve_left hwl
        obtain ⟨hl1, _, _, _⟩ := ihl.empty_outside w hwl
        simp only [stepJoin_lockTri, stepJoin_lockBdry, hnb', hwl, hl1, Finset.empty_union,
          ↓reduceIte]
        exact ihr.lock_twoCore w hwr
  · have hcov_J_FL : ∀ x e, e ∈ (jC x).edges → ∃ τ ∈ CFL x, e ⊂ τ := fun x e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hFL_J x)).1 τ hτ).1)
        ((jC x).edge_card he) (by
          rw [((prismTriangles_props _ _ (hFL_J x)).2.2.2.2.2 e ((jC x).edge_card he)).1
            (Finset.mem_union_right _ he)]; omega)
    have hcov_J_FR : ∀ x e, e ∈ (jC x).edges → ∃ τ ∈ CFR x, e ⊂ τ := fun x e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hFR_J x)).1 τ hτ).1)
        ((jC x).edge_card he) (by
          rw [((prismTriangles_props _ _ (hFR_J x)).2.2.2.2.2 e ((jC x).edge_card he)).1
            (Finset.mem_union_right _ he)]; omega)
    have hcov_J_JN : ∀ x e, e ∈ (jC x).edges → ∃ τ ∈ CJN x, e ⊂ τ := fun x e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hJ_FN x)).1 τ hτ).1)
        ((jC x).edge_card he) (by
          rw [((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e ((jC x).edge_card he)).1
            (Finset.mem_union_left _ he)]; omega)
    have hcov_FN_JN : ∀ x e, e ∈ (fN x).edges → ∃ τ ∈ CJN x, e ⊂ τ := fun x e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hJ_FN x)).1 τ hτ).1)
        ((fN x).edge_card he) (by
          rw [((prismTriangles_props _ _ (hJ_FN x)).2.2.2.2.2 e ((fN x).edge_card he)).1
            (Finset.mem_union_right _ he)]; omega)
    by_cases hadjL : l.processedGraph.Adj a b
    · have htrueL : l.hasArc a b = true := (l.hasArc_eq_true_iff a b).mpr hadjL
      obtain ⟨hsub_cyl, hne_cyl, hpin_mem, hpin_cov, hfb_cov, hcyl_core⟩ :=
        ihl.edgeCyl_props a b hadjL
      have hbl_sub : b ∈ l.subtreeVerts := (hl_val.adj_mem_subtreeVerts hadjL).2.1
      by_cases hbb : b ∈ l.bag
      · have hbb_bl : b ∈ l.bag.toList := (hmem_bl b).mpr hbb
        simp only [stepJoin_edgeCyl, stepJoin_fuseTri, stepJoin_pinchCircle,
          stepJoin_lockOutCircles, stepJoin_lockTri, stepJoin_fuseBdry, hbb_bl, htrueL, ↓reduceIte]
        have hdisj1 : Disjoint (sl.edgeCyl a b) (CFL b) :=
          (hCFL_disj_sl b b).mono_left (hsub_cyl.trans Finset.subset_union_right)
        have hdisj2 : Disjoint (sl.edgeCyl a b ∪ CFL b) (CJN b) :=
          Finset.disjoint_union_left.mpr
            ⟨(hCJN_disj_sl b b).mono_left (hsub_cyl.trans Finset.subset_union_right), hCFL_JN b⟩
        have hcov_FL : ∀ e ∈ (sl.fuseBdry b).edges, ∃ τ ∈ CFL b, e ⊂ τ := fun e he =>
          exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hFL_J b)).1 τ hτ).1)
            ((sl.fuseBdry b).edge_card he) (by
              rw [((prismTriangles_props _ _ (hFL_J b)).2.2.2.2.2 e
                ((sl.fuseBdry b).edge_card he)).1
                (Finset.mem_union_left _ he)]; omega)
        have hcore_mid := twoCore_glue_along_circle hdisj1 hcyl_core
          (prismTriangles_props _ _ (hFL_J b)).2.2.2.2.1 hfb_cov hcov_FL
        refine ⟨fun τ hτ => ?_,
          hne_cyl.mono (Finset.subset_union_left.trans Finset.subset_union_left),
          Finset.mem_union_left _ hpin_mem,
          fun e he => let ⟨τ, hτ, hss⟩ := hpin_cov e he
            ⟨τ, by split_ifs <;> simp [hτ], hss⟩,
          fun e he => let ⟨τ, hτ, hss⟩ := hcov_FN_JN b e he
            ⟨τ, Finset.mem_union_right _ hτ, hss⟩,
          twoCore_glue_along_circle hdisj2 hcore_mid (prismTriangles_props _ _ (hJ_FN b)).2.2.2.2.1
            (fun e he =>
              let ⟨τ, hτ, hss⟩ := hcov_J_FL b e he
              ⟨τ, Finset.mem_union_right _ hτ, hss⟩)
            (hcov_J_JN b)⟩
        rcases Finset.mem_union.mp hτ with h12 | hJN
        · rcases Finset.mem_union.mp h12 with hcyl | hFL
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub_cyl hcyl))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hFL))
        · exact Finset.mem_union_right _ hJN
      · have hnb' : b ∉ l.bag.toList := fun h => hbb ((hmem_bl b).mp h)
        simp only [stepJoin_edgeCyl, stepJoin_fuseTri, stepJoin_pinchCircle,
          stepJoin_lockOutCircles, stepJoin_lockTri, stepJoin_fuseBdry, hnb', htrueL, hbl_sub,
          ↓reduceIte]
        exact ⟨hsub_cyl.trans Finset.subset_union_left, hne_cyl, Finset.mem_union_left _ hpin_mem,
          fun e he => let ⟨τ, hτ, hss⟩ := hpin_cov e he; ⟨τ, by split_ifs <;> simp [hτ], hss⟩,
          hfb_cov, hcyl_core⟩
    · have hadjR : r.processedGraph.Adj a b := hadj.resolve_left hadjL
      have hfalseL : l.hasArc a b = false := by
        rw [Bool.eq_false_iff]; intro ht; exact hadjL ((l.hasArc_eq_true_iff a b).mp ht)
      have htrueR : r.hasArc a b = true := (r.hasArc_eq_true_iff a b).mpr hadjR
      obtain ⟨hsub_cyl, hne_cyl, hpin_mem, hpin_cov, hfb_cov, hcyl_core⟩ :=
        ihr.edgeCyl_props a b hadjR
      have hbr_sub : b ∈ r.subtreeVerts := (hr_val.adj_mem_subtreeVerts hadjR).2.1
      by_cases hbb : b ∈ l.bag
      · have hbb_bl : b ∈ l.bag.toList := (hmem_bl b).mpr hbb
        simp only [stepJoin_edgeCyl, stepJoin_fuseTri, stepJoin_pinchCircle,
          stepJoin_lockOutCircles, stepJoin_lockTri, stepJoin_fuseBdry, hbb_bl, hfalseL,
          Bool.false_eq_true, htrueR, ↓reduceIte]
        have hdisj1 : Disjoint (sr.edgeCyl a b) (CFR b) :=
          (hCFR_disj_sr b b).mono_left (hsub_cyl.trans Finset.subset_union_right)
        have hdisj2 : Disjoint (sr.edgeCyl a b ∪ CFR b) (CJN b) :=
          Finset.disjoint_union_left.mpr
            ⟨(hCJN_disj_sr b b).mono_left (hsub_cyl.trans Finset.subset_union_right), hCFR_JN b⟩
        have hcov_FR : ∀ e ∈ (sr.fuseBdry b).edges, ∃ τ ∈ CFR b, e ⊂ τ := fun e he =>
          exists_ssubset_of_filter_pos (fun τ hτ => ((prismTriangles_props _ _ (hFR_J b)).1 τ hτ).1)
            ((sr.fuseBdry b).edge_card he) (by
              rw [((prismTriangles_props _ _ (hFR_J b)).2.2.2.2.2 e
                ((sr.fuseBdry b).edge_card he)).1
                (Finset.mem_union_left _ he)]; omega)
        have hcore_mid := twoCore_glue_along_circle hdisj1 hcyl_core
          (prismTriangles_props _ _ (hFR_J b)).2.2.2.2.1 hfb_cov hcov_FR
        refine ⟨fun τ hτ => ?_,
          hne_cyl.mono (Finset.subset_union_left.trans Finset.subset_union_left),
          Finset.mem_union_right _ hpin_mem,
          fun e he => let ⟨τ, hτ, hss⟩ := hpin_cov e he
            ⟨τ, by split_ifs <;> simp [hτ], hss⟩,
          fun e he => let ⟨τ, hτ, hss⟩ := hcov_FN_JN b e he
            ⟨τ, Finset.mem_union_right _ hτ, hss⟩,
          twoCore_glue_along_circle hdisj2 hcore_mid (prismTriangles_props _ _ (hJ_FN b)).2.2.2.2.1
            (fun e he =>
              let ⟨τ, hτ, hss⟩ := hcov_J_FR b e he
              ⟨τ, Finset.mem_union_right _ hτ, hss⟩)
            (hcov_J_JN b)⟩
        rcases Finset.mem_union.mp hτ with h12 | hJN
        · rcases Finset.mem_union.mp h12 with hcyl | hFR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (hsub_cyl hcyl))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hFR)
        · exact Finset.mem_union_right _ hJN
      · have hnb' : b ∉ l.bag.toList := fun h => hbb ((hmem_bl b).mp h)
        have hbnl : b ∉ l.subtreeVerts := hnot_l_of_r b hbr_sub hbb
        simp only [stepJoin_edgeCyl, stepJoin_fuseTri, stepJoin_pinchCircle,
          stepJoin_lockOutCircles, stepJoin_lockTri, stepJoin_fuseBdry, hnb', hfalseL,
          Bool.false_eq_true, htrueR, hbnl, ↓reduceIte]
        exact ⟨hsub_cyl.trans Finset.subset_union_right, hne_cyl, Finset.mem_union_right _ hpin_mem,
          fun e he => let ⟨τ, hτ, hss⟩ := hpin_cov e he; ⟨τ, by split_ifs <;> simp [hτ], hss⟩,
          hfb_cov, hcyl_core⟩

/-- Full structural induction establishing `WipsInvariant` for `wipsBuild t base` over any valid
`EdgeNiceTree V` (`00ARXIVmain.tex:2163-2489`). -/
theorem wipsBuild_invariant {V : Type*} [DecidableEq V] {t : EdgeNiceTree V} (ht : t.Valid)
    (base : ℕ) : WipsInvariant t base (wipsBuild t base) := by
  induction t generalizing base with
  | leaf => exact wipsInvariant_leaf base
  | introduceVertex v c ih =>
    exact wipsInvariant_introduceVertex ht.1 ht.2 (ih ht.2 base)
  | introduceEdge u v c ih =>
    obtain ⟨hu, hv, hne, hna, hc⟩ := ht
    exact wipsInvariant_introduceEdge hu hv hne hna hc (ih hc base)
  | forgetVertex u c ih =>
    exact wipsInvariant_forgetVertex ht.1 ht.2 (ih ht.2 base)
  | join l r ihL ihR =>
    obtain ⟨hbag, hdisj, _, hl, hr⟩ := ht
    exact wipsInvariant_join hbag hdisj hl hr (ihL hl base) (ihR hr (wipsBuild l base).top)

/-- `wipsComplex t base` is always a two-dimensional simplicial complex. -/
theorem isTwoDim_wipsComplex {V : Type*} [DecidableEq V] {t : EdgeNiceTree V} (ht : t.Valid)
    (base : ℕ) : Morse.PreAbstractSimplicialComplex.IsTwoDim (wipsComplex t base) :=
  isTwoDim_triComplex fun _ hτ => (allTris_bounds (wipsBuild_invariant ht base) hτ).1

/-- Every 1-simplex of `wipsComplex t base` lies in at most `3 ≤ 4` triangles
(`00ARXIVmain.tex:610-615`). -/
theorem hasTopCofaceDegreeAtMost_wipsComplex {V : Type*} [DecidableEq V] {t : EdgeNiceTree V}
    (ht : t.Valid) (base : ℕ) : HasTopCofaceDegreeAtMost (wipsComplex t base) 4 :=
  hasTopCofaceDegreeAtMost_triComplex
    (fun _ hτ => (allTris_bounds (wipsBuild_invariant ht base) hτ).1)
    (fun e he2 => ((wipsBuild_invariant ht base).coface_deg e he2).2.trans (by omega))

end Papers.arxiv_2603_05406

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

public import Papers.arxiv_2603_05406.WiPSConstruction
import Mathlib.Tactic

/-!
# WiPS Inductive Preservation at `introduceEdge` Bags

This module proves `wipsInvariant_introduceEdge`, establishing preservation of all WiPS structural
invariants, Crucial Properties (1)–(5), and top coface degree at most `3 ≤ 4` across
`EdgeNiceTree.introduceEdge` bags (`00ARXIVmain.tex:2253-2334`).
-/

public section

namespace Papers.arxiv_2603_05406

/-! #### Preservation across `.introduceEdge` -/

private theorem wipsInvariant_introduceEdge_coface_deg {V : Type*} [DecidableEq V]
    {u v : V} {c : EdgeNiceTree V} {base : ℕ} {sc : WipsState V base}
    (hu_bag : u ∈ c.bag) (hv_bag : v ∈ c.bag) (hne_uv : u ≠ v)
    (ih : WipsInvariant c base sc) (e : Finset ℕ) (he2 : e.card = 2) :
    (∀ w ∈ (EdgeNiceTree.introduceEdge u v c).bag,
      e ∈ ((stepIntroEdge u v c.hasArc sc).lockBdry w).edges ∪
          ((stepIntroEdge u v c.hasArc sc).fuseBdry w).edges →
      (((stepIntroEdge u v c.hasArc sc).allTris
          (EdgeNiceTree.introduceEdge u v c).subtreeVerts).filter (e ⊆ ·)).card = 1) ∧
    (((stepIntroEdge u v c.hasArc sc).allTris
        (EdgeNiceTree.introduceEdge u v c).subtreeVerts).filter (e ⊆ ·)).card ≤ 3 := by
  let m := sc.top
  let L_old := sc.lockBdry u
  let F_old := sc.fuseBdry v
  let L_new := mkCircle3 m
  let P := mkCircle3 (m + 3)
  let M := mkCircle3 (m + 6)
  let J := mkCircle3 (m + 9)
  let F_new := mkCircle3 (m + 12)
  have hu_sub : u ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hu_bag
  have hv_sub : v ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hv_bag
  have hLold_lt : ∀ z ∈ L_old.verts, z < m := fun z hz => (sc.lockBdry_bounds u z hz).2
  have hFold_lt : ∀ z ∈ F_old.verts, z < m := fun z hz => (sc.fuseBdry_bounds v z hz).2
  have hd1 := disjoint_lt_mkCircle3 hLold_lt (k := m) (by omega)
  have hd2 := disjoint_lt_mkCircle3 hLold_lt (k := m + 3) (by omega)
  have hd3 := disjoint_lt_mkCircle3 hLold_lt (k := m + 6) (by omega)
  have hd4 := disjoint_mkCircle3_of_add (a := m) (b := m + 3) (by omega)
  have hd5 := disjoint_mkCircle3_of_add (a := m) (b := m + 6) (by omega)
  have hd6 := disjoint_mkCircle3_of_add (a := m + 3) (b := m + 6) (by omega)
  have hdPJ := disjoint_mkCircle3_of_add (a := m + 3) (b := m + 9) (by omega)
  have hdFJ := disjoint_lt_mkCircle3 hFold_lt (k := m + 9) (by omega)
  have hdJN := disjoint_mkCircle3_of_add (a := m + 9) (b := m + 12) (by omega)
  let H := handleTriangles L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6
  let C_PJ := prismTriangles P J hdPJ
  let C_FJ := prismTriangles F_old J hdFJ
  let C_JN := prismTriangles J F_new hdJN
  let S := stepIntroEdge u v c.hasArc sc
  obtain ⟨_, _, _, _, _, hH_deg⟩ :=
    handleTriangles_props L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6
  obtain ⟨_, _, _, _, _, hPJ_deg⟩ := prismTriangles_props P J hdPJ
  obtain ⟨_, _, _, _, _, hFJ_deg⟩ := prismTriangles_props F_old J hdFJ
  obtain ⟨_, _, _, _, _, hJN_deg⟩ := prismTriangles_props J F_new hdJN
  have hLold_disj_Fold : Disjoint L_old.verts F_old.verts :=
    ((ih.activeBdry_disj u hu_bag).1 v hv_sub).mono_right Finset.subset_union_right
  have hallTris_eq : S.allTris c.subtreeVerts =
      sc.allTris c.subtreeVerts ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN)) := by
    ext τ
    simp only [WipsState.allTris_eq_biUnion, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨w, hw, hτ⟩
      simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri] at hτ
      by_cases hwu : w = u
      · subst w
        simp only [↓reduceIte, hne_uv] at hτ
        rcases Finset.mem_union.mp hτ with hL | hF
        · rcases Finset.mem_union.mp hL with hL0 | hH
          · exact Or.inl ⟨u, hw, Finset.mem_union_left _ hL0⟩
          · exact Or.inr (Or.inl hH)
        · exact Or.inl ⟨u, hw, Finset.mem_union_right _ hF⟩
      · by_cases hwv : w = v
        · subst w
          simp only [↓reduceIte, hwu] at hτ
          rcases Finset.mem_union.mp hτ with hL | hF
          · exact Or.inl ⟨v, hw, Finset.mem_union_left _ hL⟩
          · simp only [Finset.mem_union] at hF
            rcases hF with ((hF0 | hPJ) | hFJ) | hJN
            · exact Or.inl ⟨v, hw, Finset.mem_union_right _ hF0⟩
            · exact Or.inr (Or.inr (Or.inl (Or.inl hPJ)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr hFJ)))
            · exact Or.inr (Or.inr (Or.inr hJN))
        · simp only [hwu, hwv, ↓reduceIte] at hτ
          exact Or.inl ⟨w, hw, hτ⟩
    · rintro (⟨w, hw, hτ⟩ | hH | (hPJ | hFJ) | hJN)
      · refine ⟨w, hw, ?_⟩
        simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri]
        rcases Finset.mem_union.mp hτ with hL | hF
        · by_cases hwu : w = u
          · subst w; simp only [↓reduceIte]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
          · simp only [hwu, ↓reduceIte]; exact Finset.mem_union_left _ hL
        · by_cases hwv : w = v
          · subst w; simp only [↓reduceIte]
            exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hF)))
          · simp only [hwv, ↓reduceIte]; exact Finset.mem_union_right _ hF
      · exact ⟨u, hu_sub, by
          simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri,
            ↓reduceIte, hne_uv]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hH)⟩
      · exact ⟨v, hv_sub, by
          simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri,
            ↓reduceIte, hne_uv.symm]
          exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hPJ)))⟩
      · exact ⟨v, hv_sub, by
          simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri,
            ↓reduceIte, hne_uv.symm]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hFJ))⟩
      · exact ⟨v, hv_sub, by
          simp only [WipsState.vertexTris_eq, S, stepIntroEdge_lockTri, stepIntroEdge_fuseTri,
            ↓reduceIte, hne_uv.symm]
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hJN)⟩
  rw [EdgeNiceTree.subtreeVerts_introduceEdge]
  rw [hallTris_eq]
  dsimp only [H, C_PJ, C_FJ, C_JN]
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hle_sum : ∀ A, ((A ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN))).filter (e ⊆ ·)).card ≤
      (A.filter (e ⊆ ·)).card + (H.filter (e ⊆ ·)).card +
      (C_PJ.filter (e ⊆ ·)).card + (C_FJ.filter (e ⊆ ·)).card +
      (C_JN.filter (e ⊆ ·)).card := by
    intro A
    have h1 := filter_union_card_le A (H ∪ (C_PJ ∪ C_FJ ∪ C_JN)) (e ⊆ ·)
    have h2 := filter_union_card_le H (C_PJ ∪ C_FJ ∪ C_JN) (e ⊆ ·)
    have h3 := filter_union_card_le (C_PJ ∪ C_FJ) C_JN (e ⊆ ·)
    have h4 := filter_union_card_le C_PJ C_FJ (e ⊆ ·)
    omega
  refine ⟨fun w hwb heB => ?_, ?_⟩
  · have hw_sub : w ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hwb
    simp only [stepIntroEdge_lockBdry, stepIntroEdge_fuseBdry] at heB
    rcases Finset.mem_union.mp heB with heL | heF
    · split_ifs at heL with hwu
      · have hsub_Ln := L_new.edge_subset_verts heL
        have hz_Ln := mkCircle3_verts_bounds m (hsub_Ln hz₀)
        have h0_sc := filter_allTris_empty_of_not_bounds ih fun h => by
          have := (h z₀ hz₀).2; omega
        have h0_PJ := (hPJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := mkCircle3_verts_bounds (m + 3) h1; omega
          · have := mkCircle3_verts_bounds (m + 9) h2; omega
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := hFold_lt z₀ h1; omega
          · have := mkCircle3_verts_bounds (m + 9) h2; omega
        have h0_JN := (hJN_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := mkCircle3_verts_bounds (m + 9) h1; omega
          · have := mkCircle3_verts_bounds (m + 12) h2; omega
        have hc1 : (H.filter (e ⊆ ·)).card = 1 :=
          (hH_deg e he2).1 (Finset.mem_union_right _ heL)
        have hle := hle_sum (sc.allTris c.subtreeVerts)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hle hc1
        simp only [h0_sc, h0_PJ, h0_FJ, h0_JN, hc1, Finset.card_empty] at hle
        have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN))).filter
            (e ⊆ ·)).card := by
          dsimp only [H, C_PJ, C_FJ, C_JN]
          rw [← hc1]
          exact Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.subset_union_left.trans Finset.subset_union_right))
        dsimp only [H, C_PJ, C_FJ, C_JN] at hge
        omega
      · have hsub_Lw := (sc.lockBdry w).edge_subset_verts heL
        have hz_lt := (sc.lockBdry_bounds w z₀ (hsub_Lw hz₀)).2
        have hdisj_Lo : Disjoint (sc.lockBdry w).verts L_old.verts :=
          (ih.lockVerts_disj w hw_sub u hu_sub hwu).mono
            Finset.subset_union_right Finset.subset_union_right
        have hdisj_Fo : Disjoint (sc.lockBdry w).verts F_old.verts :=
          ((ih.activeBdry_disj w hwb).1 v hv_sub).mono_right Finset.subset_union_right
        have h0_H := (hH_deg e he2).2.2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h123 | hM
          · rcases Finset.mem_union.mp h123 with h12 | hP
            · rcases Finset.mem_union.mp h12 with hLo | hB
              · exact Finset.disjoint_left.mp hdisj_Lo (hsub_Lw hz₀) hLo
              · have := (mkCircle3_verts_bounds m hB).1; omega
            · have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
          · have := (mkCircle3_verts_bounds (m + 6) hM).1; omega
        have h0_PJ := (hPJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (mkCircle3_verts_bounds (m + 3) h1).1; omega
          · have := (mkCircle3_verts_bounds (m + 9) h2).1; omega
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
          · exact Finset.disjoint_left.mp hdisj_Fo (hsub_Lw hz₀) hFo
          · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
        have h0_JN := (hJN_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (mkCircle3_verts_bounds (m + 9) h1).1; omega
          · have := (mkCircle3_verts_bounds (m + 12) h2).1; omega
        have hc1 := (ih.coface_deg e he2).1 w hwb (Finset.mem_union_left _ heL)
        have hle := hle_sum (sc.allTris c.subtreeVerts)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hle
        simp only [h0_H, h0_PJ, h0_FJ, h0_JN, hc1, Finset.card_empty] at hle
        have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN))).filter
            (e ⊆ ·)).card := by
          rw [← hc1]
          exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hge
        omega
    · split_ifs at heF with hwv
      · have hsub_Fn := F_new.edge_subset_verts heF
        have hz_Fn := mkCircle3_verts_bounds (m + 12) (hsub_Fn hz₀)
        have h0_sc := filter_allTris_empty_of_not_bounds ih fun h => by
          have := (h z₀ hz₀).2; omega
        have h0_H := (hH_deg e he2).2.2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h123 | hM
          · rcases Finset.mem_union.mp h123 with h12 | hP
            · rcases Finset.mem_union.mp h12 with hLo | hB
              · have := hLold_lt z₀ hLo; omega
              · have := mkCircle3_verts_bounds m hB; omega
            · have := mkCircle3_verts_bounds (m + 3) hP; omega
          · have := mkCircle3_verts_bounds (m + 6) hM; omega
        have h0_PJ := (hPJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := mkCircle3_verts_bounds (m + 3) h1; omega
          · have := mkCircle3_verts_bounds (m + 9) h2; omega
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := hFold_lt z₀ h1; omega
          · have := mkCircle3_verts_bounds (m + 9) h2; omega
        have hc1 : (C_JN.filter (e ⊆ ·)).card = 1 :=
          (hJN_deg e he2).1 (Finset.mem_union_right _ heF)
        have hle := hle_sum (sc.allTris c.subtreeVerts)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hle hc1
        simp only [h0_sc, h0_H, h0_PJ, h0_FJ, hc1, Finset.card_empty] at hle
        have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN))).filter
            (e ⊆ ·)).card := by
          dsimp only [H, C_PJ, C_FJ, C_JN]
          rw [← hc1]
          exact Finset.card_le_card (Finset.filter_subset_filter _ fun x hx =>
            Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
        dsimp only [H, C_PJ, C_FJ, C_JN] at hge
        omega
      · have hsub_Fw := (sc.fuseBdry w).edge_subset_verts heF
        have hz_lt := (sc.fuseBdry_bounds w z₀ (hsub_Fw hz₀)).2
        have hdisj_Fo : Disjoint (sc.fuseBdry w).verts F_old.verts :=
          (ih.fuseVerts_disj w hw_sub v hv_sub hwv).mono
            Finset.subset_union_right Finset.subset_union_right
        have hdisj_Lo : Disjoint (sc.fuseBdry w).verts L_old.verts :=
          ((ih.activeBdry_disj w hwb).2 u hu_sub).mono_right Finset.subset_union_right
        have h0_H := (hH_deg e he2).2.2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h123 | hM
          · rcases Finset.mem_union.mp h123 with h12 | hP
            · rcases Finset.mem_union.mp h12 with hLo | hB
              · exact Finset.disjoint_left.mp hdisj_Lo (hsub_Fw hz₀) hLo
              · have := (mkCircle3_verts_bounds m hB).1; omega
            · have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
          · have := (mkCircle3_verts_bounds (m + 6) hM).1; omega
        have h0_PJ := (hPJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (mkCircle3_verts_bounds (m + 3) h1).1; omega
          · have := (mkCircle3_verts_bounds (m + 9) h2).1; omega
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
          · exact Finset.disjoint_left.mp hdisj_Fo (hsub_Fw hz₀) hFo
          · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
        have h0_JN := (hJN_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with h1 | h2
          · have := (mkCircle3_verts_bounds (m + 9) h1).1; omega
          · have := (mkCircle3_verts_bounds (m + 12) h2).1; omega
        have hc1 := (ih.coface_deg e he2).1 w hwb (Finset.mem_union_right _ heF)
        have hle := hle_sum (sc.allTris c.subtreeVerts)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hle
        simp only [h0_H, h0_PJ, h0_FJ, h0_JN, hc1, Finset.card_empty] at hle
        have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (H ∪ (C_PJ ∪ C_FJ ∪ C_JN))).filter
            (e ⊆ ·)).card := by
          rw [← hc1]
          exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        dsimp only [H, C_PJ, C_FJ, C_JN] at hge
        omega
  · have hH_le2 : (H.filter (e ⊆ ·)).card ≤ 2 := by
      by_cases heAB : e ∈ L_old.edges ∪ L_new.edges
      · rw [(hH_deg e he2).1 heAB]; omega
      · exact (hH_deg e he2).2.2.1 heAB
    have hPJ_le2 : (C_PJ.filter (e ⊆ ·)).card ≤ 2 := by
      by_cases heB : e ∈ P.edges ∪ J.edges
      · rw [(hPJ_deg e he2).1 heB]; omega
      · exact (hPJ_deg e he2).2.1 heB
    have hFJ_le2 : (C_FJ.filter (e ⊆ ·)).card ≤ 2 := by
      by_cases heB : e ∈ F_old.edges ∪ J.edges
      · rw [(hFJ_deg e he2).1 heB]; omega
      · exact (hFJ_deg e he2).2.1 heB
    have hJN_le2 : (C_JN.filter (e ⊆ ·)).card ≤ 2 := by
      by_cases heB : e ∈ J.edges ∪ F_new.edges
      · rw [(hJN_deg e he2).1 heB]; omega
      · exact (hJN_deg e he2).2.1 heB
    have hle := hle_sum (sc.allTris c.subtreeVerts)
    dsimp only [H, C_PJ, C_FJ, C_JN] at hle hH_le2 hPJ_le2 hFJ_le2 hJN_le2
    by_cases hall_lt : ∀ z ∈ e, base ≤ z ∧ z < m
    · have h0_PJ := (hPJ_deg e he2).2.2 fun h => by
        have := (hall_lt z₀ hz₀).2
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (mkCircle3_verts_bounds (m + 3) h1).1; omega
        · have := (mkCircle3_verts_bounds (m + 9) h2).1; omega
      have h0_JN := (hJN_deg e he2).2.2 fun h => by
        have := (hall_lt z₀ hz₀).2
        rcases Finset.mem_union.mp (h hz₀) with h1 | h2
        · have := (mkCircle3_verts_bounds (m + 9) h1).1; omega
        · have := (mkCircle3_verts_bounds (m + 12) h2).1; omega
      by_cases he_Lo : e ⊆ L_old.verts
      · have heLo_mem : e ∈ L_old.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_Lo⟩
        have hc1 := (ih.coface_deg e he2).1 u hu_bag (Finset.mem_union_left _ heLo_mem)
        have hH1 := (hH_deg e he2).1 (Finset.mem_union_left _ heLo_mem)
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
          · exact Finset.disjoint_left.mp hLold_disj_Fold (he_Lo hz₀) hFo
          · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
        simp only [hc1, hH1, h0_PJ, h0_FJ, h0_JN, Finset.card_empty] at hle; omega
      · by_cases he_Fo : e ⊆ F_old.verts
        · have heFo_mem : e ∈ F_old.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_Fo⟩
          have hc1 := (ih.coface_deg e he2).1 v hv_bag (Finset.mem_union_right _ heFo_mem)
          have hFJ1 := (hFJ_deg e he2).1 (Finset.mem_union_left _ heFo_mem)
          have h0_H := (hH_deg e he2).2.2.2 fun h => by
            rcases Finset.mem_union.mp (h hz₀) with h123 | hM
            · rcases Finset.mem_union.mp h123 with h12 | hP
              · rcases Finset.mem_union.mp h12 with hLo | hB
                · exact Finset.disjoint_left.mp hLold_disj_Fold hLo (he_Fo hz₀)
                · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds m hB).1; omega
              · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
            · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds (m + 6) hM).1; omega
          simp only [hc1, h0_H, h0_PJ, hFJ1, h0_JN, Finset.card_empty] at hle; omega
        · have h0_H := (hH_deg e he2).2.2.2 fun h => he_Lo fun z hz => by
            have hz_lt := (hall_lt z hz).2
            rcases Finset.mem_union.mp (h hz) with h123 | hM
            · rcases Finset.mem_union.mp h123 with h12 | hP
              · rcases Finset.mem_union.mp h12 with hLo | hB
                · exact hLo
                · have := (mkCircle3_verts_bounds m hB).1; omega
              · have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
            · have := (mkCircle3_verts_bounds (m + 6) hM).1; omega
          have h0_FJ := (hFJ_deg e he2).2.2 fun h => he_Fo fun z hz => by
            have hz_lt := (hall_lt z hz).2
            rcases Finset.mem_union.mp (h hz) with hFo | hJ
            · exact hFo
            · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
          have hc3 := (ih.coface_deg e he2).2
          simp only [h0_H, h0_PJ, h0_FJ, h0_JN, Finset.card_empty] at hle; omega
    · have h0_sc := filter_allTris_empty_of_not_bounds ih hall_lt
      rw [h0_sc, Finset.card_empty] at hle
      by_cases he_P : e ⊆ P.verts
      · have heP_mem : e ∈ P.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_P⟩
        have hH2 := (hH_deg e he2).2.1 heP_mem
        have hPJ1 := (hPJ_deg e he2).1 (Finset.mem_union_left _ heP_mem)
        have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
          have rP := mkCircle3_verts_bounds (m + 3) (he_P hz₀)
          rcases Finset.mem_union.mp (h hz₀) with hFo | hJ
          · have := hFold_lt z₀ hFo; omega
          · have := mkCircle3_verts_bounds (m + 9) hJ; omega
        have h0_JN := (hJN_deg e he2).2.2 fun h => by
          have rP := mkCircle3_verts_bounds (m + 3) (he_P hz₀)
          rcases Finset.mem_union.mp (h hz₀) with hJ | hFN
          · have := mkCircle3_verts_bounds (m + 9) hJ; omega
          · have := mkCircle3_verts_bounds (m + 12) hFN; omega
        simp only [hH2, hPJ1, h0_FJ, h0_JN, Finset.card_empty] at hle; omega
      · by_cases he_J : e ⊆ J.verts
        · have heJ_mem : e ∈ J.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_J⟩
          have h0_H := (hH_deg e he2).2.2.2 fun h => by
            have rJ := mkCircle3_verts_bounds (m + 9) (he_J hz₀)
            rcases Finset.mem_union.mp (h hz₀) with h123 | hM
            · rcases Finset.mem_union.mp h123 with h12 | hP
              · rcases Finset.mem_union.mp h12 with hLo | hB
                · have := hLold_lt z₀ hLo; omega
                · have := mkCircle3_verts_bounds m hB; omega
              · have := mkCircle3_verts_bounds (m + 3) hP; omega
            · have := mkCircle3_verts_bounds (m + 6) hM; omega
          have hPJ1 := (hPJ_deg e he2).1 (Finset.mem_union_right _ heJ_mem)
          have hFJ1 := (hFJ_deg e he2).1 (Finset.mem_union_right _ heJ_mem)
          have hJN1 := (hJN_deg e he2).1 (Finset.mem_union_left _ heJ_mem)
          simp only [h0_H, hPJ1, hFJ1, hJN1, Finset.card_empty] at hle; omega
        · by_cases hsubH : e ⊆ L_old.verts ∪ L_new.verts ∪ P.verts ∪ M.verts
          · have h_inH : ∀ z ∈ e, z ∈ L_old.verts ∨ z ∈ P.verts ∨
                (m ≤ z ∧ z < m + 3) ∨ (m + 6 ≤ z ∧ z < m + 9) := fun z hz => by
              rcases Finset.mem_union.mp (hsubH hz) with h123 | hM
              · rcases Finset.mem_union.mp h123 with h12 | hP
                · rcases Finset.mem_union.mp h12 with hLo | hB
                  · exact Or.inl hLo
                  · exact Or.inr (Or.inr (Or.inl (mkCircle3_verts_bounds m hB)))
                · exact Or.inr (Or.inl hP)
              · exact Or.inr (Or.inr (Or.inr (mkCircle3_verts_bounds (m + 6) hM)))
            have h0_PJ := (hPJ_deg e he2).2.2 fun h => he_P fun z hz => by
              rcases Finset.mem_union.mp (h hz) with hP | hJ
              · exact hP
              · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
                rcases h_inH z hz with hLo | hP | ⟨_, hlt⟩ | ⟨_, hlt⟩
                · have := hLold_lt z hLo; omega
                · exact hP
                · omega
                · omega
            have h0_FJ := (hFJ_deg e he2).2.2 fun h => by
              obtain ⟨z, hz, _⟩ := (show ∃ z ∈ e, True from ⟨z₀, hz₀, trivial⟩)
              rcases Finset.mem_union.mp (h hz) with hFo | hJ
              · rcases h_inH z hz with hLo | hP | ⟨hge, _⟩ | ⟨hge, _⟩
                · exact Finset.disjoint_left.mp hLold_disj_Fold hLo hFo
                · have := hFold_lt z hFo; have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
                · have := hFold_lt z hFo; omega
                · have := hFold_lt z hFo; omega
              · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
                rcases h_inH z hz with hLo | hP | ⟨_, hlt⟩ | ⟨_, hlt⟩
                · have := hLold_lt z hLo; omega
                · have := mkCircle3_verts_bounds (m + 3) hP; omega
                · omega
                · omega
            have h0_JN := (hJN_deg e he2).2.2 fun h => by
              rcases Finset.mem_union.mp (h hz₀) with hJ | hFN
              · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
                rcases h_inH z₀ hz₀ with hLo | hP | ⟨_, hlt⟩ | ⟨_, hlt⟩
                · have := hLold_lt z₀ hLo; omega
                · have := mkCircle3_verts_bounds (m + 3) hP; omega
                · omega
                · omega
              · have rF := (mkCircle3_verts_bounds (m + 12) hFN).1
                rcases h_inH z₀ hz₀ with hLo | hP | ⟨_, hlt⟩ | ⟨_, hlt⟩
                · have := hLold_lt z₀ hLo; omega
                · have := mkCircle3_verts_bounds (m + 3) hP; omega
                · omega
                · omega
            simp only [h0_PJ, h0_FJ, h0_JN, Finset.card_empty] at hle; omega
          · have h0_H := (hH_deg e he2).2.2.2 hsubH
            simp only [h0_H, Finset.card_empty] at hle
            by_cases hsubPJ : e ⊆ P.verts ∪ J.verts
            · have h0_FJ := (hFJ_deg e he2).2.2 fun h => he_J fun z hz => by
                rcases Finset.mem_union.mp (hsubPJ hz) with hP | hJ
                · rcases Finset.mem_union.mp (h hz) with hFo | hJ'
                  · have := hFold_lt z hFo; have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
                  · exact hJ'
                · exact hJ
              have h0_JN := (hJN_deg e he2).2.2 fun h => he_J fun z hz => by
                rcases Finset.mem_union.mp (hsubPJ hz) with hP | hJ
                · rcases Finset.mem_union.mp (h hz) with hJ' | hFN
                  · exact hJ'
                  · have := mkCircle3_verts_bounds (m + 3) hP
                    have := mkCircle3_verts_bounds (m + 12) hFN; omega
                · exact hJ
              simp only [h0_FJ, h0_JN, Finset.card_empty] at hle; omega
            · have h0_PJ := (hPJ_deg e he2).2.2 hsubPJ
              simp only [h0_PJ, Finset.card_empty] at hle
              by_cases hsubFJ : e ⊆ F_old.verts ∪ J.verts
              · have h0_JN := (hJN_deg e he2).2.2 fun h => he_J fun z hz => by
                  rcases Finset.mem_union.mp (hsubFJ hz) with hFo | hJ
                  · rcases Finset.mem_union.mp (h hz) with hJ' | hFN
                    · exact hJ'
                    · have := hFold_lt z hFo
                      have := (mkCircle3_verts_bounds (m + 12) hFN).1; omega
                  · exact hJ
                simp only [h0_JN, Finset.card_empty] at hle; omega
              · have h0_FJ := (hFJ_deg e he2).2.2 hsubFJ
                simp only [h0_FJ, Finset.card_empty] at hle; omega



theorem wipsInvariant_introduceEdge {V : Type*} [DecidableEq V]
    {u v : V} {c : EdgeNiceTree V} {base : ℕ} {sc : WipsState V base}
    (hu_bag : u ∈ c.bag) (hv_bag : v ∈ c.bag) (hne_uv : u ≠ v)
    (hnot_adj : ¬ c.processedGraph.Adj u v) (_hc_val : c.Valid)
    (ih : WipsInvariant c base sc) :
    WipsInvariant (.introduceEdge u v c) base (stepIntroEdge u v c.hasArc sc) := by
  let m := sc.top
  let L_old := sc.lockBdry u
  let F_old := sc.fuseBdry v
  let L_new := mkCircle3 m
  let P := mkCircle3 (m + 3)
  let M := mkCircle3 (m + 6)
  let J := mkCircle3 (m + 9)
  let F_new := mkCircle3 (m + 12)
  have hu_sub : u ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hu_bag
  have hv_sub : v ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hv_bag
  have hLold_lt : ∀ z ∈ L_old.verts, z < m := fun z hz => (sc.lockBdry_bounds u z hz).2
  have hFold_lt : ∀ z ∈ F_old.verts, z < m := fun z hz => (sc.fuseBdry_bounds v z hz).2
  have hd1 := disjoint_lt_mkCircle3 hLold_lt (k := m) (by omega)
  have hd2 := disjoint_lt_mkCircle3 hLold_lt (k := m + 3) (by omega)
  have hd3 := disjoint_lt_mkCircle3 hLold_lt (k := m + 6) (by omega)
  have hd4 := disjoint_mkCircle3_of_add (a := m) (b := m + 3) (by omega)
  have hd5 := disjoint_mkCircle3_of_add (a := m) (b := m + 6) (by omega)
  have hd6 := disjoint_mkCircle3_of_add (a := m + 3) (b := m + 6) (by omega)
  have hdPJ := disjoint_mkCircle3_of_add (a := m + 3) (b := m + 9) (by omega)
  have hdFJ := disjoint_lt_mkCircle3 hFold_lt (k := m + 9) (by omega)
  have hdJN := disjoint_mkCircle3_of_add (a := m + 9) (b := m + 12) (by omega)
  let H := handleTriangles L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6
  let C_PJ := prismTriangles P J hdPJ
  let C_FJ := prismTriangles F_old J hdFJ
  let C_JN := prismTriangles J F_new hdJN
  let S := stepIntroEdge u v c.hasArc sc
  obtain ⟨hH_bd, hH_peelA, hH_peelB, hH_erase, hH_core, hH_deg⟩ :=
    handleTriangles_props L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6
  obtain ⟨hPJ_bd, hPJ_peelP, _, _, hPJ_core, hPJ_deg⟩ := prismTriangles_props P J hdPJ
  obtain ⟨hFJ_bd, hFJ_peelF, _, _, hFJ_core, hFJ_deg⟩ := prismTriangles_props F_old J hdFJ
  obtain ⟨hJN_bd, hJN_peelJ, _, _, hJN_core, hJN_deg⟩ := prismTriangles_props J F_new hdJN
  have hLold_disj_Fold : Disjoint L_old.verts F_old.verts :=
    ((ih.activeBdry_disj u hu_bag).1 v hv_sub).mono_right Finset.subset_union_right
  have hH_disj_sc : ∀ w, Disjoint (sc.vertexTris w) H := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    refine (handleTriangles_not_subset L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6 τ hτ₂).1
      fun z hz => ?_
    have hz_lt := ((ih.tri_bounds w τ hτ₁).2 z hz).2
    rcases Finset.mem_union.mp ((hH_bd τ hτ₂).2 hz) with h123 | hM
    · rcases Finset.mem_union.mp h123 with h12 | hP
      · rcases Finset.mem_union.mp h12 with hA | hB
        · exact hA
        · have := (mkCircle3_verts_bounds m hB).1; omega
      · have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
    · have := (mkCircle3_verts_bounds (m + 6) hM).1; omega
  have hFJ_disj_sc : ∀ w, Disjoint (sc.vertexTris w) C_FJ := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    refine (prismTriangles_not_subset F_old J hdFJ τ hτ₂).1 fun z hz => ?_
    have hz_lt := ((ih.tri_bounds w τ hτ₁).2 z hz).2
    rcases Finset.mem_union.mp ((hFJ_bd τ hτ₂).2 hz) with hF | hJ
    · exact hF
    · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
  have hPJ_disj_sc : ∀ w, Disjoint (sc.vertexTris w) C_PJ := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ih.tri_bounds w τ hτ₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have hz_lt := (hbd₁ z hz).2
    rcases Finset.mem_union.mp ((hPJ_bd τ hτ₂).2 hz) with hP | hJ
    · have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
    · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
  have hJN_disj_sc : ∀ w, Disjoint (sc.vertexTris w) C_JN := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    obtain ⟨hc3, hbd₁⟩ := ih.tri_bounds w τ hτ₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
    have hz_lt := (hbd₁ z hz).2
    rcases Finset.mem_union.mp ((hJN_bd τ hτ₂).2 hz) with hJ | hFN
    · have := (mkCircle3_verts_bounds (m + 9) hJ).1; omega
    · have := (mkCircle3_verts_bounds (m + 12) hFN).1; omega
  have hPJ_JN : Disjoint C_PJ C_JN := by
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset P J hdPJ τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp ((hPJ_bd τ h₁).2 hz) with hP | hJ
    · rcases Finset.mem_union.mp ((hJN_bd τ h₂).2 hz) with hJ' | hFN
      · exact hJ'
      · have r1 := mkCircle3_verts_bounds (m + 3) hP
        have r2 := mkCircle3_verts_bounds (m + 12) hFN; omega
    · exact hJ
  have hFJ_JN : Disjoint C_FJ C_JN := by
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset F_old J hdFJ τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp ((hFJ_bd τ h₁).2 hz) with hF | hJ
    · rcases Finset.mem_union.mp ((hJN_bd τ h₂).2 hz) with hJ' | hFN
      · exact hJ'
      · have r1 := hFold_lt z hF
        have r2 := (mkCircle3_verts_bounds (m + 12) hFN).1; omega
    · exact hJ
  have hPJ_FJ : Disjoint C_PJ C_FJ := by
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset P J hdPJ τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp ((hPJ_bd τ h₁).2 hz) with hP | hJ
    · rcases Finset.mem_union.mp ((hFJ_bd τ h₂).2 hz) with hF | hJ'
      · have r1 := (mkCircle3_verts_bounds (m + 3) hP).1
        have r2 := hFold_lt z hF; omega
      · exact hJ'
    · exact hJ
  have hH_disj_fuses : Disjoint H (C_PJ ∪ C_FJ ∪ C_JN) := by
    refine Finset.disjoint_left.mpr fun τ hH hF => ?_
    have hnotP := (handleTriangles_not_subset L_old L_new P M hd1 hd2 hd3 hd4 hd5 hd6 τ hH).2.2.1
    refine hnotP fun z hz => ?_
    have hzH := (hH_bd τ hH).2 hz
    have hzH_range : z ∈ L_old.verts ∨ (m ≤ z ∧ z < m + 9) := by
      rcases Finset.mem_union.mp hzH with h123 | hM
      · rcases Finset.mem_union.mp h123 with h12 | hP
        · rcases Finset.mem_union.mp h12 with hA | hB
          · exact Or.inl hA
          · have := mkCircle3_verts_bounds m hB; exact Or.inr ⟨by omega, by omega⟩
        · have := mkCircle3_verts_bounds (m + 3) hP; exact Or.inr ⟨by omega, by omega⟩
      · have := mkCircle3_verts_bounds (m + 6) hM; exact Or.inr ⟨by omega, by omega⟩
    rcases Finset.mem_union.mp hF with hPF | hJN
    · rcases Finset.mem_union.mp hPF with hPJ | hFJ
      · rcases Finset.mem_union.mp ((hPJ_bd τ hPJ).2 hz) with hP | hJ
        · exact hP
        · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
          rcases hzH_range with hA | ⟨_, hlt⟩
          · have := hLold_lt z hA; omega
          · omega
      · rcases Finset.mem_union.mp ((hFJ_bd τ hFJ).2 hz) with hFo | hJ
        · rcases hzH_range with hA | ⟨hge, _⟩
          · exact (Finset.disjoint_left.mp hLold_disj_Fold hA hFo).elim
          · have := hFold_lt z hFo; omega
        · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
          rcases hzH_range with hA | ⟨_, hlt⟩
          · have := hLold_lt z hA; omega
          · omega
    · rcases Finset.mem_union.mp ((hJN_bd τ hJN).2 hz) with hJ | hFN
      · have rJ := (mkCircle3_verts_bounds (m + 9) hJ).1
        rcases hzH_range with hA | ⟨_, hlt⟩
        · have := hLold_lt z hA; omega
        · omega
      · have rF := (mkCircle3_verts_bounds (m + 12) hFN).1
        rcases hzH_range with hA | ⟨_, hlt⟩
        · have := hLold_lt z hA; omega
        · omega
  have hH_verts_range : ∀ z, (∃ τ ∈ H, z ∈ τ) → z ∈ L_old.verts ∨ (m ≤ z ∧ z < m + 9) := by
    rintro z ⟨τ, hτ, hz⟩
    rcases Finset.mem_union.mp ((hH_bd τ hτ).2 hz) with h123 | hM
    · rcases Finset.mem_union.mp h123 with h12 | hP
      · rcases Finset.mem_union.mp h12 with hA | hB
        · exact Or.inl hA
        · have := mkCircle3_verts_bounds m hB; exact Or.inr ⟨by omega, by omega⟩
      · have := mkCircle3_verts_bounds (m + 3) hP; exact Or.inr ⟨by omega, by omega⟩
    · have := mkCircle3_verts_bounds (m + 6) hM; exact Or.inr ⟨by omega, by omega⟩
  have hFuseNew_verts_range : ∀ z, (∃ τ ∈ C_PJ ∪ C_FJ ∪ C_JN, z ∈ τ) →
      z ∈ F_old.verts ∨ z ∈ P.verts ∨ (m + 9 ≤ z ∧ z < m + 15) := by
    rintro z ⟨τ, hτ, hz⟩
    simp only [Finset.mem_union] at hτ
    rcases hτ with (hPJ | hFJ) | hJN
    · rcases Finset.mem_union.mp ((hPJ_bd τ hPJ).2 hz) with hP | hJ
      · exact Or.inr (Or.inl hP)
      · have := mkCircle3_verts_bounds (m + 9) hJ; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases Finset.mem_union.mp ((hFJ_bd τ hFJ).2 hz) with hF | hJ
      · exact Or.inl hF
      · have := mkCircle3_verts_bounds (m + 9) hJ; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases Finset.mem_union.mp ((hJN_bd τ hJN).2 hz) with hJ | hFN
      · have := mkCircle3_verts_bounds (m + 9) hJ; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · have := mkCircle3_verts_bounds (m + 12) hFN; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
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
      lock_fuse_shared := fun x y τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_
      lock_peel_erase := fun w hw τ hτ => ?_
      lock_peel_bdry := fun w hw => ?_
      fuse_peel_bdry := fun w hw => ?_
      lock_twoCore := fun w hw => ?_
      edgeCyl_props := fun a b hadj => ?_
      coface_deg := fun e he2 =>
        wipsInvariant_introduceEdge_coface_deg hu_bag hv_bag hne_uv ih e he2 }
  · have hwu : w ≠ u := fun h => hw (h ▸ hu_sub)
    have hwv : w ≠ v := fun h => hw (h ▸ hv_sub)
    simp [hwu, hwv, ih.empty_outside w hw]
  · simp only [EdgeNiceTree.processedGraph_introduceEdge, Digraph.sup_adj,
      EdgeNiceTree.singleArc_adj, not_or] at hab
    have hnot_c : c.hasArc a b = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hab.1 ((c.hasArc_eq_true_iff a b).mp ht)
    rw [stepIntroEdge_edgeCyl]
    split_ifs with h1 h2
    · exact (hab.2 h1).elim
    · rcases h2 with ⟨rfl, ht⟩; simp [hnot_c] at ht
    · exact ih.edgeCyl_outside a b hab.1
  · have hbt := sc.base_le_top
    simp only [WipsState.vertexTris_eq, stepIntroEdge_lockTri, stepIntroEdge_fuseTri,
      stepIntroEdge_top] at hτ ⊢
    rcases Finset.mem_union.mp hτ with hL | hF
    · split_ifs at hL with hwu
      · rcases Finset.mem_union.mp hL with hL0 | hH
        · obtain ⟨hc3, hbd⟩ := ih.tri_bounds u τ (Finset.mem_union_left _ hL0)
          exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
        · refine ⟨(hH_bd τ hH).1, fun z hz => ?_⟩
          rcases hH_verts_range z ⟨τ, hH, hz⟩ with hLo | ⟨hge, hlt⟩
          · obtain ⟨ha, hb⟩ := sc.lockBdry_bounds u z hLo; omega
          · omega
      · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ (Finset.mem_union_left _ hL)
        exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
    · split_ifs at hF with hwv
      · simp only [Finset.mem_union] at hF
        rcases hF with ((hF0 | hPJ) | hFJ) | hJN
        · obtain ⟨hc3, hbd⟩ := ih.tri_bounds v τ (Finset.mem_union_right _ hF0)
          exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
        · refine ⟨(hPJ_bd τ hPJ).1, fun z hz => ?_⟩
          rcases hFuseNew_verts_range z
              ⟨τ, Finset.mem_union_left _ (Finset.mem_union_left _ hPJ), hz⟩ with
              hFo | hP | ⟨hge, hlt⟩
          · obtain ⟨ha, hb⟩ := sc.fuseBdry_bounds v z hFo; omega
          · have := mkCircle3_verts_bounds (m + 3) hP; omega
          · omega
        · refine ⟨(hFJ_bd τ hFJ).1, fun z hz => ?_⟩
          rcases hFuseNew_verts_range z
              ⟨τ, Finset.mem_union_left _ (Finset.mem_union_right _ hFJ), hz⟩ with
              hFo | hP | ⟨hge, hlt⟩
          · obtain ⟨ha, hb⟩ := sc.fuseBdry_bounds v z hFo; omega
          · have := mkCircle3_verts_bounds (m + 3) hP; omega
          · omega
        · refine ⟨(hJN_bd τ hJN).1, fun z hz => ?_⟩
          rcases hFuseNew_verts_range z ⟨τ, Finset.mem_union_right _ hJN, hz⟩ with
              hFo | hP | ⟨hge, hlt⟩
          · obtain ⟨ha, hb⟩ := sc.fuseBdry_bounds v z hFo; omega
          · have := mkCircle3_verts_bounds (m + 3) hP; omega
          · omega
      · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ (Finset.mem_union_right _ hF)
        exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
  · have hbt := sc.base_le_top
    simp only [stepIntroEdge_lockOutCircles, stepIntroEdge_top, stepIntroEdge_lockBdry,
      stepIntroEdge_fuseBdry, EdgeNiceTree.bag_introduceEdge] at hP₀ ⊢
    by_cases hwu : w = u
    · subst w
      simp only [↓reduceIte, hne_uv] at hP₀ ⊢
      rcases Finset.mem_insert.mp hP₀ with rfl | hP_old
      · refine ⟨fun z hz => by have := mkCircle3_verts_bounds (m + 3) hz; omega,
          (disjoint_mkCircle3_of_add (a := m) (b := m + 3) (by omega)).symm, fun _ => ?_⟩
        exact (disjoint_lt_mkCircle3 (m := m) (k := m + 3)
          (fun z hz => (sc.fuseBdry_bounds u z hz).2) (by omega)).symm
      · obtain ⟨h1, _, h3⟩ := ih.outCircles_bounds u P₀ hP_old
        exact ⟨fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.trans_le (by omega)⟩,
          disjoint_lt_mkCircle3 (m := m) (k := m) (fun z hz => (h1 z hz).2) le_rfl, h3⟩
    · simp only [hwu, ↓reduceIte] at hP₀ ⊢
      obtain ⟨h1, h2, h3⟩ := ih.outCircles_bounds w P₀ hP₀
      refine ⟨fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.trans_le (by omega)⟩, h2, fun hwb => ?_⟩
      by_cases hwv : w = v
      · simp only [hwv, ↓reduceIte]
        exact disjoint_lt_mkCircle3 (m := m) (k := m + 12) (fun z hz => (h1 z hz).2) (by omega)
      · simp only [hwv, ↓reduceIte]; exact h3 hwb
  · simp only [stepIntroEdge_fuseInPins, stepIntroEdge_lockOutCircles,
      stepIntroEdge_fuseBdry] at hp ⊢
    by_cases hwv : w = v
    · subst w
      simp only [↓reduceIte] at hp ⊢
      rcases Finset.mem_insert.mp hp with hp_eq | hp_old
      · rw [hp_eq]
        refine ⟨Or.inr ⟨rfl, rfl⟩, by simp,
          disjoint_mkCircle3_of_add (a := m + 3) (b := m + 12) (by omega)⟩
      · obtain ⟨hadj, hp_out, _⟩ := ih.inPins_valid v p hp_old
        obtain ⟨h1, _, _⟩ := ih.outCircles_bounds p.1 p.2 hp_out
        refine ⟨Or.inl hadj, ?_,
          disjoint_lt_mkCircle3 (m := m) (k := m + 12) (fun z hz => (h1 z hz).2) (by omega)⟩
        by_cases hpu : p.1 = u
        · simp only [hpu, ↓reduceIte]; exact Finset.mem_insert_of_mem (hpu ▸ hp_out)
        · simp only [hpu, ↓reduceIte]; exact hp_out
    · simp only [hwv, ↓reduceIte] at hp ⊢
      obtain ⟨hadj, hp_out, hdisj⟩ := ih.inPins_valid w p hp
      refine ⟨Or.inl hadj, ?_, hdisj⟩
      by_cases hpu : p.1 = u
      · simp only [hpu, ↓reduceIte]; exact Finset.mem_insert_of_mem (hpu ▸ hp_out)
      · simp only [hpu, ↓reduceIte]; exact hp_out
  · simp only [stepIntroEdge_detonator, stepIntroEdge_lockTri]
    split_ifs with hwu
    · subst hwu; exact Finset.mem_union_left _ (ih.detonator_mem w hw)
    · exact ih.detonator_mem w hw
  · have hwu : w ≠ u := fun h => hnb (h ▸ hu_bag)
    have hwv : w ≠ v := fun h => hnb (h ▸ hv_bag)
    simpa [S, hwu, hwv] using ih.bdry_eq_forgotten w hw hnb
  · have hsub_L : ∀ x ∈ c.subtreeVerts, ∀ z ∈ S.lockVerts x,
        z ∈ sc.lockVerts x ∨ (x = u ∧ m ≤ z ∧ z < m + 9) := by
      intro x _ z hz
      simp only [WipsState.lockVerts_eq, S, stepIntroEdge_lockTri, stepIntroEdge_lockBdry] at hz
      split_ifs at hz with hxu
      · subst x
        rcases Finset.mem_union.mp hz with htri | hzB
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL0 | hH
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL0, hzτ⟩))
          · rcases hH_verts_range z ⟨τ, hH, hzτ⟩ with hLo | ⟨hge, hlt⟩
            · exact Or.inl (Finset.mem_union_right _ hLo)
            · exact Or.inr ⟨rfl, hge, hlt⟩
        · have := mkCircle3_verts_bounds m hzB; exact Or.inr ⟨rfl, by omega, by omega⟩
      · exact Or.inl hz
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_L w₁ hw₁ z hz₁ with hc₁ | ⟨rfl, hge₁, _⟩ <;>
      rcases hsub_L w₂ hw₂ z hz₂ with hc₂ | ⟨rfl, hge₂, _⟩
    · exact Finset.disjoint_left.mp (ih.lockVerts_disj w₁ hw₁ w₂ hw₂ hne) hc₁ hc₂
    · have := (lockVerts_bounds ih w₁ hc₁).2; omega
    · have := (lockVerts_bounds ih w₂ hc₂).2; omega
    · exact hne rfl
  · have hsub_F : ∀ x ∈ c.subtreeVerts, ∀ z ∈ S.fuseVerts x,
        z ∈ sc.fuseVerts x ∨ (x = v ∧ m + 3 ≤ z ∧ z < m + 15) := by
      intro x _ z hz
      simp only [WipsState.fuseVerts_eq, S, stepIntroEdge_fuseTri, stepIntroEdge_fuseBdry] at hz
      split_ifs at hz with hxv
      · subst x
        rcases Finset.mem_union.mp hz with htri | hzB
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          have hτ_split : τ ∈ sc.fuseTri v ∨ τ ∈ C_PJ ∪ C_FJ ∪ C_JN := by
            dsimp only [C_PJ, C_FJ, C_JN]
            simp only [Finset.mem_union] at hτ ⊢; tauto
          rcases hτ_split with hF0 | hNew
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF0, hzτ⟩))
          · rcases hFuseNew_verts_range z ⟨τ, hNew, hzτ⟩ with hFo | hP | ⟨hge, hlt⟩
            · exact Or.inl (Finset.mem_union_right _ hFo)
            · have := mkCircle3_verts_bounds (m + 3) hP; exact Or.inr ⟨rfl, by omega, by omega⟩
            · exact Or.inr ⟨rfl, by omega, hlt⟩
        · have := mkCircle3_verts_bounds (m + 12) hzB; exact Or.inr ⟨rfl, by omega, by omega⟩
      · exact Or.inl hz
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_F w₁ hw₁ z hz₁ with hc₁ | ⟨rfl, hge₁, _⟩ <;>
      rcases hsub_F w₂ hw₂ z hz₂ with hc₂ | ⟨rfl, hge₂, _⟩
    · exact Finset.disjoint_left.mp (ih.fuseVerts_disj w₁ hw₁ w₂ hw₂ hne) hc₁ hc₂
    · have := (fuseVerts_bounds ih w₁ hc₁).2; omega
    · have := (fuseVerts_bounds ih w₂ hc₂).2; omega
    · exact hne rfl
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine Finset.disjoint_left.mpr fun z hzB hzF => ?_
      rw [stepIntroEdge_lockBdry] at hzB
      simp only [WipsState.fuseVerts_eq, stepIntroEdge_fuseTri, stepIntroEdge_fuseBdry] at hzF
      split_ifs at hzB with hwu <;> split_ifs at hzF with hxv
      · subst x
        have r1 := mkCircle3_verts_bounds m hzB
        rcases Finset.mem_union.mp hzF with htri | hzFN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          have hτ_s : τ ∈ sc.fuseTri v ∨ τ ∈ C_PJ ∪ C_FJ ∪ C_JN := by
            dsimp only [C_PJ, C_FJ, C_JN]
            simp only [Finset.mem_union] at hτ ⊢; tauto
          rcases hτ_s with hF0 | hNew
          · have := ((ih.tri_bounds v τ (Finset.mem_union_right _ hF0)).2 z hzτ).2; omega
          · rcases hFuseNew_verts_range z ⟨τ, hNew, hzτ⟩ with hFo | hP | ⟨hge, _⟩
            · have := hFold_lt z hFo; omega
            · have := mkCircle3_verts_bounds (m + 3) hP; omega
            · omega
        · have := mkCircle3_verts_bounds (m + 12) hzFN; omega
      · have r1 := mkCircle3_verts_bounds m hzB
        have r2 := (fuseVerts_bounds ih x hzF).2; omega
      · subst x
        have hzB_lt := (sc.lockBdry_bounds w z hzB).2
        rcases Finset.mem_union.mp hzF with htri | hzFN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          have hτ_s : τ ∈ sc.fuseTri v ∨ τ ∈ C_PJ ∪ C_FJ ∪ C_JN := by
            dsimp only [C_PJ, C_FJ, C_JN]
            simp only [Finset.mem_union] at hτ ⊢; tauto
          rcases hτ_s with hF0 | hNew
          · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).1 v hx) hzB
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF0, hzτ⟩))
          · rcases hFuseNew_verts_range z ⟨τ, hNew, hzτ⟩ with hFo | hP | ⟨hge, _⟩
            · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).1 v hx) hzB
                (Finset.mem_union_right _ hFo)
            · have := mkCircle3_verts_bounds (m + 3) hP; omega
            · omega
        · have := mkCircle3_verts_bounds (m + 12) hzFN; omega
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).1 x hx) hzB hzF
    · refine Finset.disjoint_left.mpr fun z hzB hzL => ?_
      rw [stepIntroEdge_fuseBdry] at hzB
      simp only [WipsState.lockVerts_eq, stepIntroEdge_lockTri, stepIntroEdge_lockBdry] at hzL
      split_ifs at hzB with hwv <;> split_ifs at hzL with hxu
      · subst x
        have r1 := mkCircle3_verts_bounds (m + 12) hzB
        rcases Finset.mem_union.mp hzL with htri | hzLN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL0 | hH
          · have := ((ih.tri_bounds u τ (Finset.mem_union_left _ hL0)).2 z hzτ).2; omega
          · rcases hH_verts_range z ⟨τ, hH, hzτ⟩ with hLo | ⟨_, hlt⟩
            · have := hLold_lt z hLo; omega
            · omega
        · have := mkCircle3_verts_bounds m hzLN; omega
      · have r1 := mkCircle3_verts_bounds (m + 12) hzB
        have r2 := (lockVerts_bounds ih x hzL).2; omega
      · subst hxu
        have hzB_lt := (sc.fuseBdry_bounds w z hzB).2
        rcases Finset.mem_union.mp hzL with htri | hzLN
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL0 | hH
          · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).2 x hx) hzB
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL0, hzτ⟩))
          · rcases hH_verts_range z ⟨τ, hH, hzτ⟩ with hLo | ⟨hge, _⟩
            · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).2 x hx) hzB
                (Finset.mem_union_right _ hLo)
            · omega
        · have := mkCircle3_verts_bounds m hzLN; omega
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hw).2 x hx) hzB hzL
  · simp only [stepIntroEdge_lockTri, stepIntroEdge_fuseTri]
    by_cases hwu : w = u
    · subst w
      simp only [↓reduceIte, hne_uv]
      exact Finset.disjoint_union_left.mpr ⟨ih.pieces_disj.1 u,
        (hH_disj_sc u).symm.mono_right Finset.subset_union_right⟩
    · by_cases hwv : w = v
      · subst w
        simp only [↓reduceIte, hwu]
        have hsub : sc.fuseTri v ∪ C_PJ ∪ C_FJ ∪ C_JN =
            sc.fuseTri v ∪ (C_PJ ∪ (C_FJ ∪ C_JN)) := by simp [Finset.union_assoc]
        change Disjoint (sc.lockTri v) (sc.fuseTri v ∪ C_PJ ∪ C_FJ ∪ C_JN)
        rw [hsub]
        refine Finset.disjoint_union_right.mpr ⟨ih.pieces_disj.1 v,
          Finset.disjoint_union_right.mpr
            ⟨(hPJ_disj_sc v).mono_left Finset.subset_union_left,
              Finset.disjoint_union_right.mpr
                ⟨(hFJ_disj_sc v).mono_left Finset.subset_union_left,
                  (hJN_disj_sc v).mono_left Finset.subset_union_left⟩⟩⟩
      · simp only [hwu, hwv, ↓reduceIte]
        exact ih.pieces_disj.1 w
  · refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    have hcls : ∀ w, τ ∈ (stepIntroEdge u v c.hasArc sc).vertexTris w →
        τ ∈ sc.vertexTris w ∨ (w = u ∧ τ ∈ H) ∨ (w = v ∧ τ ∈ C_PJ ∪ C_FJ ∪ C_JN) := by
      intro w hτ
      simp only [WipsState.vertexTris_eq, stepIntroEdge_lockTri, stepIntroEdge_fuseTri] at hτ
      by_cases hwu : w = u
      · subst w; simp only [↓reduceIte, hne_uv, Finset.mem_union] at hτ
        rcases hτ with (hL | hH) | hF
        · exact Or.inl (Finset.mem_union_left _ hL)
        · exact Or.inr (Or.inl ⟨rfl, hH⟩)
        · exact Or.inl (Finset.mem_union_right _ hF)
      · by_cases hwv : w = v
        · subst w; simp only [↓reduceIte, hwu, Finset.mem_union] at hτ
          rcases hτ with hL | (((hF | hPJ) | hFJ) | hJN)
          · exact Or.inl (Finset.mem_union_left _ hL)
          · exact Or.inl (Finset.mem_union_right _ hF)
          · exact Or.inr (Or.inr ⟨rfl, Finset.mem_union_left _ (Finset.mem_union_left _ hPJ)⟩)
          · exact Or.inr (Or.inr ⟨rfl, Finset.mem_union_left _ (Finset.mem_union_right _ hFJ)⟩)
          · exact Or.inr (Or.inr ⟨rfl, Finset.mem_union_right _ hJN⟩)
        · simp only [hwu, hwv, ↓reduceIte] at hτ
          exact Or.inl hτ
    have h₁ := hcls w₁ hτ₁
    have h₂ := hcls w₂ hτ₂
    rcases h₁ with hc₁ | ⟨rfl, hH₁⟩ | ⟨rfl, hF₁⟩ <;>
      rcases h₂ with hc₂ | ⟨rfl, hH₂⟩ | ⟨rfl, hF₂⟩
    · exact Finset.disjoint_left.mp (ih.pieces_disj.2 w₁ w₂ hne) hc₁ hc₂
    · exact Finset.disjoint_left.mp (hH_disj_sc w₁) hc₁ hH₂
    · simp only [Finset.mem_union] at hF₂
      rcases hF₂ with (hPJ | hFJ) | hJN
      · exact Finset.disjoint_left.mp (hPJ_disj_sc w₁) hc₁ hPJ
      · exact Finset.disjoint_left.mp (hFJ_disj_sc w₁) hc₁ hFJ
      · exact Finset.disjoint_left.mp (hJN_disj_sc w₁) hc₁ hJN
    · exact Finset.disjoint_left.mp (hH_disj_sc w₂) hc₂ hH₁
    · exact hne rfl
    · exact Finset.disjoint_left.mp hH_disj_fuses hH₁ hF₂
    · simp only [Finset.mem_union] at hF₁
      rcases hF₁ with (hPJ | hFJ) | hJN
      · exact Finset.disjoint_left.mp (hPJ_disj_sc w₂) hc₂ hPJ
      · exact Finset.disjoint_left.mp (hFJ_disj_sc w₂) hc₂ hFJ
      · exact Finset.disjoint_left.mp (hJN_disj_sc w₂) hc₂ hJN
    · exact Finset.disjoint_left.mp hH_disj_fuses hH₂ hF₁
    · exact hne rfl
  · obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hL_cases : τ₁ ∈ sc.lockTri x ∨ (x = u ∧ τ₁ ∈ H) := by
      rw [stepIntroEdge_lockTri] at hτ₁
      split_ifs at hτ₁ with hxu
      · subst hxu; exact (Finset.mem_union.mp hτ₁).imp_right fun h => ⟨rfl, h⟩
      · exact Or.inl hτ₁
    have hF_cases : τ₂ ∈ sc.fuseTri y ∨ (y = v ∧ τ₂ ∈ C_PJ ∪ C_FJ ∪ C_JN) := by
      rw [stepIntroEdge_fuseTri] at hτ₂
      split_ifs at hτ₂ with hyv
      · subst y
        dsimp only [C_PJ, C_FJ, C_JN]
        simp only [Finset.mem_union] at hτ₂ ⊢
        tauto
      · exact Or.inl hτ₂
    rcases hL_cases with hL0 | ⟨hxu, hH⟩ <;> rcases hF_cases with hF0 | ⟨hyv, hFnew⟩
    · rcases ih.lock_fuse_shared x y τ₁ hL0 τ₂ hF0 e he2 he₁ he₂ with
        ⟨rfl, hnb, heB⟩ | ⟨hne_xy, P₀, hp_in, hp_out, heP₀⟩
      · have hxu : x ≠ u := fun h => hnb (h ▸ hu_bag)
        exact Or.inl ⟨rfl, hnb, by simpa [S, hxu] using heB⟩
      · refine Or.inr ⟨hne_xy, P₀, ?_, ?_, heP₀⟩
        · rw [stepIntroEdge_fuseInPins]; split_ifs with hyv
          · subst hyv; exact Finset.mem_insert_of_mem hp_in
          · exact hp_in
        · rw [stepIntroEdge_lockOutCircles]; split_ifs with hxu
          · subst hxu; exact Finset.mem_insert_of_mem hp_out
          · exact hp_out
    · subst y
      exfalso
      have hx_sub : x ∈ c.subtreeVerts := by
        by_contra hnx; rw [(ih.empty_outside x hnx).1] at hL0; exact Finset.notMem_empty _ hL0
      have hz_lt := ((ih.tri_bounds x τ₁ (Finset.mem_union_left _ hL0)).2 z₀ (he₁ hz₀)).2
      rcases hFuseNew_verts_range z₀ ⟨τ₂, hFnew, he₂ hz₀⟩ with hFo | hP | ⟨hge, _⟩
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj v hv_bag).2 x hx_sub) hFo
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hL0, he₁ hz₀⟩))
      · have := mkCircle3_verts_bounds (m + 3) hP; omega
      · omega
    · subst x
      exfalso
      have hy_sub : y ∈ c.subtreeVerts := by
        by_contra hny; rw [(ih.empty_outside y hny).2.1] at hF0; exact Finset.notMem_empty _ hF0
      have hz_lt := ((ih.tri_bounds y τ₂ (Finset.mem_union_right _ hF0)).2 z₀ (he₂ hz₀)).2
      rcases hH_verts_range z₀ ⟨τ₁, hH, he₁ hz₀⟩ with hLo | ⟨hge, _⟩
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj u hu_bag).1 y hy_sub) hLo
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hF0, he₂ hz₀⟩))
      · omega
    · subst x; subst y
      refine Or.inr ⟨hne_uv, P, by simp [P, m], by simp [P, m], ?_⟩
      refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
      rcases hH_verts_range z ⟨τ₁, hH, he₁ hz⟩ with hLo | ⟨_, hlt9⟩ <;>
        rcases hFuseNew_verts_range z ⟨τ₂, hFnew, he₂ hz⟩ with hFo | hP | ⟨hge9, _⟩
      · exact (Finset.disjoint_left.mp hLold_disj_Fold hLo hFo).elim
      · have := hLold_lt z hLo; have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
      · have := hLold_lt z hLo; omega
      · have := hFold_lt z hFo; omega
      · exact hP
      · omega
  · by_cases hwu : w = u
    · subst w
      have hdisj_LH : Disjoint (sc.lockTri u) H :=
        (hH_disj_sc u).mono_left Finset.subset_union_left
      have hout_eq : (stepIntroEdge u v c.hasArc sc).lockOutEdges u =
          P.edges ∪ sc.lockOutEdges u := by
        simp [WipsState.lockOutEdges_eq, P, m]
      have hsc_avoids_NP : ∀ τ₀ ∈ sc.lockTri u, ∀ e ∈ L_new.edges ∪ P.edges, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < e.card by
          rcases Finset.mem_union.mp he with h1 | h2
          · rw [L_new.edge_card h1]; omega
          · rw [P.edge_card h2]; omega)
        have hz_lt := ((ih.tri_bounds u τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
        rcases Finset.mem_union.mp he with h1 | h2
        · have := (mkCircle3_verts_bounds m (L_new.edge_subset_verts h1 hz)).1; omega
        · have := (mkCircle3_verts_bounds (m + 3) (P.edge_subset_verts h2 hz)).1; omega
      have hH_avoids_out : ∀ τ₀ ∈ H, ∀ e ∈ sc.lockOutEdges u, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hP₀_bd, hP₀_disj, _⟩ := ih.outCircles_bounds u P₀ hP₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
        have hzP₀ := P₀.edge_subset_verts heP₀ hz
        have hz_lt := (hP₀_bd z hzP₀).2
        rcases hH_verts_range z ⟨τ₀, hτ₀, heτ₀ hz⟩ with hLo | ⟨hge, _⟩
        · exact Finset.disjoint_left.mp hP₀_disj hzP₀ hLo
        · omega
      have hsep_LH : ∀ τ₁ ∈ sc.lockTri u, ∀ τ₂ ∈ H, ∀ e : Finset ℕ,
          e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ L_old.edges := by
        intro τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        have hz_lt := ((ih.tri_bounds u τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)).2
        rcases hH_verts_range z ⟨τ₂, hτ₂, he₂ hz⟩ with hLo | ⟨hge, _⟩
        · exact hLo
        · omega
      rw [hout_eq]
      simp only [stepIntroEdge_lockTri, stepIntroEdge_lockBdry, ↓reduceIte] at hτ ⊢
      rcases Finset.mem_union.mp hτ with hτL | hτH
      · have hτ_notH : τ ∉ H := Finset.disjoint_left.mp hdisj_LH hτL
        have herase_eq : (sc.lockTri u ∪ H).erase τ = (sc.lockTri u).erase τ ∪ H := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, h1 | h2⟩
            · exact Or.inl ⟨hne, h1⟩
            · exact Or.inr h2
          · rintro (⟨hne, h1⟩ | h2)
            · exact ⟨hne, Or.inl h1⟩
            · exact ⟨fun h => hτ_notH (h ▸ h2), Or.inr h2⟩
        rw [herase_eq]
        have hp1 := (ih.lock_peel_erase u hw τ hτL).avoid_disjoint
          (B := ↑(L_new.edges ∪ P.edges)) fun τ₀ hτ₀ e he =>
            hsc_avoids_NP τ₀ (Finset.erase_subset _ _ hτ₀) e (by simpa using he)
        have hp1_u : PeelsTo (↑(L_new.edges ∪ (P.edges ∪ sc.lockOutEdges u)))
            ((sc.lockTri u).erase τ ∪ H) H := by
          refine (hp1.peel_union_left H fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet ?_
          · left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _
              (hsep_LH τ₁ (Finset.erase_subset _ _ hτ₁) τ₂ hτ₂ e he2 he₁ he₂)
          · intro e he
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢
            tauto
        have hp2 : PeelsTo (↑(L_new.edges ∪ (P.edges ∪ sc.lockOutEdges u))) H ∅ := by
          have hp2_raw := hH_peelA.avoid_disjoint (B := (sc.lockOutEdges u : Set (Finset ℕ)))
            fun τ₀ hτ₀ e he => hH_avoids_out τ₀ hτ₀ e he
          exact hp2_raw.mono_aglet fun e he => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
        exact hp1_u.trans hp2
      · have hτ_notL : τ ∉ sc.lockTri u := fun h => Finset.disjoint_left.mp hdisj_LH h hτH
        have herase_eq : (sc.lockTri u ∪ H).erase τ = H.erase τ ∪ sc.lockTri u := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, h1 | h2⟩
            · exact Or.inr h1
            · exact Or.inl ⟨hne, h2⟩
          · rintro (⟨hne, h2⟩ | h1)
            · exact ⟨hne, Or.inr h2⟩
            · exact ⟨fun h => hτ_notL (h ▸ h1), Or.inl h1⟩
        rw [herase_eq]
        have hp1 := (hH_erase τ hτH).avoid_disjoint (B := (sc.lockOutEdges u : Set (Finset ℕ)))
          fun τ₀ hτ₀ e he => hH_avoids_out τ₀ (Finset.erase_subset _ _ hτ₀) e he
        have hp1_u : PeelsTo (↑(L_new.edges ∪ (P.edges ∪ sc.lockOutEdges u)))
            (H.erase τ ∪ sc.lockTri u) (sc.lockTri u) := by
          refine (hp1.peel_union_left (sc.lockTri u)
            fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet ?_
          · left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (hsep_LH τ₂ hτ₂ τ₁ (Finset.erase_subset _ _ hτ₁) e he2 he₂ he₁))
          · intro e he
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
        have hp2 := (ih.lock_peel_bdry u hw).avoid_disjoint
          (B := ↑(L_new.edges ∪ P.edges)) fun τ₀ hτ₀ e he =>
            hsc_avoids_NP τ₀ hτ₀ e (by simpa using he)
        exact hp1_u.trans (hp2.mono_aglet fun e he => by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto)
    · simpa [S, WipsState.lockOutEdges_eq, hwu] using
        ih.lock_peel_erase w hw τ (by simpa [S, hwu] using hτ)
  · by_cases hwu : w = u
    · subst w
      have hout_eq : (stepIntroEdge u v c.hasArc sc).lockOutEdges u =
          P.edges ∪ sc.lockOutEdges u := by
        simp [WipsState.lockOutEdges_eq, P, m]
      rw [hout_eq]
      simp only [stepIntroEdge_lockTri, ↓reduceIte]
      change PeelsTo (↑(P.edges ∪ sc.lockOutEdges u)) (sc.lockTri u ∪ H) ∅
      rw [Finset.union_comm (sc.lockTri u) H]
      have hH_avoids_out : ∀ τ₀ ∈ H, ∀ e ∈ sc.lockOutEdges u, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hP₀_bd, hP₀_disj, _⟩ := ih.outCircles_bounds u P₀ hP₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
        have hzP₀ := P₀.edge_subset_verts heP₀ hz
        have hz_lt := (hP₀_bd z hzP₀).2
        rcases hH_verts_range z ⟨τ₀, hτ₀, heτ₀ hz⟩ with hLo | ⟨hge, _⟩
        · exact Finset.disjoint_left.mp hP₀_disj hzP₀ hLo
        · omega
      have hsc_avoids_P : ∀ τ₀ ∈ sc.lockTri u, ∀ e ∈ P.edges, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P.edge_card he]; omega)
        have hz_lt := ((ih.tri_bounds u τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
        have := (mkCircle3_verts_bounds (m + 3) (P.edge_subset_verts he hz)).1; omega
      have hp1 := hH_peelB.avoid_disjoint (B := (sc.lockOutEdges u : Set (Finset ℕ)))
        fun τ₀ hτ₀ e he => hH_avoids_out τ₀ hτ₀ e he
      have hp1_u : PeelsTo (↑(P.edges ∪ sc.lockOutEdges u)) (H ∪ sc.lockTri u) (sc.lockTri u) := by
        refine (hp1.peel_union_left (sc.lockTri u)
          fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet ?_
        · left; rw [Finset.mem_coe]; apply Finset.mem_union_left
          refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          have hz_lt := ((ih.tri_bounds u τ₂ (Finset.mem_union_left _ hτ₂)).2 z (he₂ hz)).2
          rcases hH_verts_range z ⟨τ₁, hτ₁, he₁ hz⟩ with hLo | ⟨hge, _⟩
          · exact hLo
          · omega
        · intro e he
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
      have hp2 := (ih.lock_peel_bdry u hw).avoid_disjoint (B := (P.edges : Set (Finset ℕ)))
        fun τ₀ hτ₀ e he => hsc_avoids_P τ₀ hτ₀ e he
      exact hp1_u.trans (hp2.mono_aglet fun e he => by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto)
    · simpa [S, WipsState.lockOutEdges_eq, hwu] using ih.lock_peel_bdry w hw
  · by_cases hwv : w = v
    · subst hwv
      simp only [stepIntroEdge_fuseBdry, stepIntroEdge_fuseTri, ↓reduceIte]
      have hp_sc : PeelsTo ((F_old.edges : Set _) ∪ F_new.edges)
          (sc.fuseTri w ∪ C_PJ ∪ C_FJ ∪ C_JN) (C_PJ ∪ C_FJ ∪ C_JN) := by
        have hre : sc.fuseTri w ∪ C_PJ ∪ C_FJ ∪ C_JN =
            sc.fuseTri w ∪ (C_PJ ∪ C_FJ ∪ C_JN) := by simp [Finset.union_assoc]
        rw [hre]
        have hp0 := (ih.fuse_peel_bdry w hw).avoid_disjoint (B := (F_new.edges : Set (Finset ℕ)))
          fun τ₀ hτ₀ e he heτ₀ => by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [F_new.edge_card he]; omega)
            have hz_lt := ((ih.tri_bounds w τ₀ (Finset.mem_union_right _ hτ₀)).2 z (heτ₀ hz)).2
            have := (mkCircle3_verts_bounds (m + 12) (F_new.edge_subset_verts he hz)).1; omega
        exact hp0.peel_union_left _ fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left
          refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          have hz_lt := ((ih.tri_bounds w τ₁ (Finset.mem_union_right _ hτ₁)).2 z (he₁ hz)).2
          rcases hFuseNew_verts_range z ⟨τ₂, hτ₂, he₂ hz⟩ with hFo | hP | ⟨hge, _⟩
          · exact hFo
          · have := mkCircle3_verts_bounds (m + 3) hP; omega
          · omega
      have hp_PJ : PeelsTo ((J.edges : Set _) ∪ F_new.edges)
          (C_PJ ∪ C_FJ ∪ C_JN) (C_FJ ∪ C_JN) := by
        rw [Finset.union_assoc C_PJ C_FJ C_JN]
        have hp0 := hPJ_peelP.avoid_disjoint (B := (F_new.edges : Set (Finset ℕ)))
          fun τ₀ hτ₀ e he heτ₀ => by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [F_new.edge_card he]; omega)
            have rFN := (mkCircle3_verts_bounds (m + 12) (F_new.edge_subset_verts he hz)).1
            rcases Finset.mem_union.mp ((hPJ_bd τ₀ hτ₀).2 (heτ₀ hz)) with hP | hJ
            · have := mkCircle3_verts_bounds (m + 3) hP; omega
            · have := mkCircle3_verts_bounds (m + 9) hJ; omega
        exact hp0.peel_union_left _ fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left
          refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          rcases Finset.mem_union.mp ((hPJ_bd τ₁ hτ₁).2 (he₁ hz)) with hP | hJ
          · rcases Finset.mem_union.mp hτ₂ with hFJ | hJN
            · rcases Finset.mem_union.mp ((hFJ_bd τ₂ hFJ).2 (he₂ hz)) with hFo | hJ'
              · have := hFold_lt z hFo; have := (mkCircle3_verts_bounds (m + 3) hP).1; omega
              · have := mkCircle3_verts_bounds (m + 3) hP
                have := mkCircle3_verts_bounds (m + 9) hJ'; omega
            · rcases Finset.mem_union.mp ((hJN_bd τ₂ hJN).2 (he₂ hz)) with hJ' | hFN
              · have := mkCircle3_verts_bounds (m + 3) hP
                have := mkCircle3_verts_bounds (m + 9) hJ'; omega
              · have := mkCircle3_verts_bounds (m + 3) hP
                have := mkCircle3_verts_bounds (m + 12) hFN; omega
          · exact hJ
      have hp_FJ : PeelsTo ((J.edges : Set _) ∪ F_new.edges) (C_FJ ∪ C_JN) C_JN := by
        have hp0 := hFJ_peelF.avoid_disjoint (B := (F_new.edges : Set (Finset ℕ)))
          fun τ₀ hτ₀ e he heτ₀ => by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [F_new.edge_card he]; omega)
            have rFN := (mkCircle3_verts_bounds (m + 12) (F_new.edge_subset_verts he hz)).1
            rcases Finset.mem_union.mp ((hFJ_bd τ₀ hτ₀).2 (heτ₀ hz)) with hFo | hJ
            · have := hFold_lt z hFo; omega
            · have := mkCircle3_verts_bounds (m + 9) hJ; omega
        exact hp0.peel_union_left C_JN fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => by
          left
          refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
          rcases Finset.mem_union.mp ((hFJ_bd τ₁ hτ₁).2 (he₁ hz)) with hFo | hJ
          · rcases Finset.mem_union.mp ((hJN_bd τ₂ hτ₂).2 (he₂ hz)) with hJ' | hFN
            · have := hFold_lt z hFo; have := (mkCircle3_verts_bounds (m + 9) hJ').1; omega
            · have := hFold_lt z hFo; have := (mkCircle3_verts_bounds (m + 12) hFN).1; omega
          · exact hJ
      exact (hp_sc.mono_aglet Set.subset_union_right).trans
        ((hp_PJ.mono_aglet Set.subset_union_right).trans
          ((hp_FJ.mono_aglet Set.subset_union_right).trans hJN_peelJ))
    · simpa [S, hwv] using ih.fuse_peel_bdry w hw
  · by_cases hwu : w = u
    · subst hwu
      simp only [stepIntroEdge_lockTri, stepIntroEdge_lockBdry, ↓reduceIte]
      have hcov_Lo : ∀ e ∈ L_old.edges, ∃ τ ∈ H, e ⊂ τ := fun e he =>
        exists_ssubset_of_filter_pos (fun τ hτ => (hH_bd τ hτ).1) (L_old.edge_card he)
          (by rw [(hH_deg e (L_old.edge_card he)).1 (Finset.mem_union_left _ he)]; omega)
      have hcov_Ln : ∀ e ∈ L_new.edges, ∃ τ ∈ sc.lockTri w ∪ H, e ⊂ τ := fun e he => by
        obtain ⟨τ, hτ, hss⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hH_bd τ hτ).1)
          (L_new.edge_card he)
          (by rw [(hH_deg e (L_new.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
        exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩
      exact ⟨twoCore_lock_glue ((hH_disj_sc w).mono_left Finset.subset_union_left)
        (ih.lock_twoCore w hw).1 hH_core (ih.lock_twoCore w hw).2 hcov_Lo, hcov_Ln⟩
    · simpa [S, hwu] using ih.lock_twoCore w hw
  · have hcov_J_PJ : ∀ e ∈ J.edges, ∃ τ ∈ C_PJ, e ⊂ τ := fun e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => (hPJ_bd τ hτ).1) (J.edge_card he)
        (by rw [(hPJ_deg e (J.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
    have hcov_J_FJ : ∀ e ∈ J.edges, ∃ τ ∈ C_FJ, e ⊂ τ := fun e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => (hFJ_bd τ hτ).1) (J.edge_card he)
        (by rw [(hFJ_deg e (J.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
    have hcov_J_JN : ∀ e ∈ J.edges, ∃ τ ∈ C_JN, e ⊂ τ := fun e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => (hJN_bd τ hτ).1) (J.edge_card he)
        (by rw [(hJN_deg e (J.edge_card he)).1 (Finset.mem_union_left _ he)]; omega)
    have hcov_FN_JN : ∀ e ∈ F_new.edges, ∃ τ ∈ C_JN, e ⊂ τ := fun e he =>
      exists_ssubset_of_filter_pos (fun τ hτ => (hJN_bd τ hτ).1) (F_new.edge_card he)
        (by rw [(hJN_deg e (F_new.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
    rcases hadj with hc_ab | ⟨rfl, rfl⟩
    · have h_not_uv : ¬ (a = u ∧ b = v) := by rintro ⟨rfl, rfl⟩; exact hnot_adj hc_ab
      obtain ⟨hsub_cyl, hne_cyl, hpin_mem, hpin_cov, hfb_cov, hcyl_core⟩ :=
        ih.edgeCyl_props a b hc_ab
      by_cases hbv : b = v
      · subst b
        have hau : a ≠ u := fun h => h_not_uv ⟨h, rfl⟩
        have htrue : c.hasArc a v = true := (c.hasArc_eq_true_iff a v).mpr hc_ab
        simp only [stepIntroEdge_edgeCyl, stepIntroEdge_fuseTri, stepIntroEdge_pinchCircle,
          stepIntroEdge_lockOutCircles, stepIntroEdge_lockTri, stepIntroEdge_fuseBdry,
          hau, false_and, ↓reduceIte, true_and, htrue]
        have hdisj_1 : Disjoint (sc.edgeCyl a v) C_FJ :=
          (hFJ_disj_sc v).mono_left (hsub_cyl.trans Finset.subset_union_right)
        have hdisj_2 : Disjoint (sc.edgeCyl a v ∪ C_FJ) C_JN :=
          Finset.disjoint_union_left.mpr
            ⟨(hJN_disj_sc v).mono_left (hsub_cyl.trans Finset.subset_union_right), hFJ_JN⟩
        have hcov_Fo : ∀ e ∈ F_old.edges, ∃ τ ∈ C_FJ, e ⊂ τ := fun e he =>
          exists_ssubset_of_filter_pos (fun τ hτ => (hFJ_bd τ hτ).1) (F_old.edge_card he)
            (by rw [(hFJ_deg e (F_old.edge_card he)).1 (Finset.mem_union_left _ he)]; omega)
        have hcore_mid := twoCore_glue_along_circle hdisj_1 hcyl_core hFJ_core hfb_cov hcov_Fo
        refine ⟨?_, hne_cyl.mono (Finset.subset_union_left.trans Finset.subset_union_left),
          hpin_mem, hpin_cov, ?_, ?_⟩
        · intro τ hτ
          rcases Finset.mem_union.mp hτ with h12 | hJN
          · rcases Finset.mem_union.mp h12 with hcyl | hFJ
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (hsub_cyl hcyl)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hFJ)
          · exact Finset.mem_union_right _ hJN
        · intro e he
          obtain ⟨τ, hτ, hss⟩ := hcov_FN_JN e he
          exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩
        · exact twoCore_glue_along_circle hdisj_2 hcore_mid hJN_core
            (fun e he => let ⟨τ, hτ, hss⟩ := hcov_J_FJ e he; ⟨τ, Finset.mem_union_right _ hτ, hss⟩)
            hcov_J_JN
      · simp only [stepIntroEdge_edgeCyl, stepIntroEdge_fuseTri, stepIntroEdge_pinchCircle,
          stepIntroEdge_lockOutCircles, stepIntroEdge_lockTri, stepIntroEdge_fuseBdry,
          hbv, and_false, false_and, ↓reduceIte]
        refine ⟨hsub_cyl, hne_cyl, ?_, ?_, hfb_cov, hcyl_core⟩
        · by_cases hau : a = u
          · subst a; simp only [↓reduceIte]; exact Finset.mem_insert_of_mem hpin_mem
          · simp only [hau, ↓reduceIte]; exact hpin_mem
        · intro e he
          obtain ⟨τ, hτ, hss⟩ := hpin_cov e he
          refine ⟨τ, ?_, hss⟩
          by_cases hau : a = u
          · subst a; simp only [↓reduceIte]; exact Finset.mem_union_left _ hτ
          · simp only [hau, ↓reduceIte]; exact hτ
    · simp only [stepIntroEdge_edgeCyl, stepIntroEdge_fuseTri, stepIntroEdge_pinchCircle,
        stepIntroEdge_lockOutCircles, stepIntroEdge_lockTri, stepIntroEdge_fuseBdry,
        and_self, ↓reduceIte, Finset.mem_insert_self]
      have he₀ : {P.v0, P.v1} ∈ P.edges := Finset.mem_insert_self _ _
      obtain ⟨τ₀, hτ₀, _⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hPJ_bd τ hτ).1)
        (P.edge_card he₀)
          (by rw [(hPJ_deg _ (P.edge_card he₀)).1 (Finset.mem_union_left _ he₀)]; omega)
      refine ⟨fun τ hτ => ?_,
        ⟨τ₀, Finset.mem_union_left _ hτ₀⟩, trivial,
        fun e he => ?_,
        fun e he => let ⟨τ, hτ, hss⟩ := hcov_FN_JN e he; ⟨τ, Finset.mem_union_right _ hτ, hss⟩,
        twoCore_glue_along_circle hPJ_JN hPJ_core hJN_core hcov_J_PJ hcov_J_JN⟩
      · rcases Finset.mem_union.mp hτ with hPJ | hJN
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hPJ))
        · exact Finset.mem_union_right _ hJN
      obtain ⟨τ, hτ, hss⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hH_bd τ hτ).1)
        (P.edge_card he) (by rw [(hH_deg e (P.edge_card he)).2.1 he]; omega)
      exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩

end Papers.arxiv_2603_05406

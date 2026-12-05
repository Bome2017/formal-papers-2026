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

public import Papers.arxiv_2603_05406.WiPSEdgeStep
import Mathlib.Tactic

/-!
# WiPS Inductive Preservation at `forgetVertex` Bags

This module proves `wipsInvariant_forgetVertex`, establishing preservation of all WiPS structural
invariants, Crucial Properties (1)–(5), and top coface degree at most `3 ≤ 4` across
`EdgeNiceTree.forgetVertex` bags (`00ARXIVmain.tex:2392-2460`).
-/

public section

namespace Papers.arxiv_2603_05406

/-! #### Preservation across `.forgetVertex` -/

theorem wipsInvariant_forgetVertex {V : Type*} [DecidableEq V]
    {u : V} {c : EdgeNiceTree V} {base : ℕ} {sc : WipsState V base}
    (hu_bag : u ∈ c.bag) (hc_val : c.Valid) (ih : WipsInvariant c base sc) :
    WipsInvariant (.forgetVertex u c) base (stepForgetVert u c.hasArc sc) := by
  let m := sc.top
  let L_old := sc.lockBdry u
  let F_old := sc.fuseBdry u
  let B_new := mkCircle3 m
  have hu_sub : u ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hu_bag
  have hLold_lt : ∀ z ∈ L_old.verts, z < m := fun z hz => (sc.lockBdry_bounds u z hz).2
  have hFold_lt : ∀ z ∈ F_old.verts, z < m := fun z hz => (sc.fuseBdry_bounds u z hz).2
  have hdLB := disjoint_lt_mkCircle3 hLold_lt le_rfl
  have hdFB := disjoint_lt_mkCircle3 hFold_lt le_rfl
  let C_LB := prismTriangles L_old B_new hdLB
  let C_FB := prismTriangles F_old B_new hdFB
  let S := stepForgetVert u c.hasArc sc
  obtain ⟨hLB_bd, hLB_peelL, hLB_peelB, hLB_erase, hLB_core, hLB_deg⟩ :=
    prismTriangles_props L_old B_new hdLB
  obtain ⟨hFB_bd, hFB_peelF, _, _, hFB_core, hFB_deg⟩ :=
    prismTriangles_props F_old B_new hdFB
  have hLold_disj_Fold : Disjoint L_old.verts F_old.verts :=
    ((ih.activeBdry_disj u hu_bag).1 u hu_sub).mono_right Finset.subset_union_right
  have hLB_disj_sc : ∀ w, Disjoint (sc.vertexTris w) C_LB := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    refine (prismTriangles_not_subset L_old B_new hdLB τ hτ₂).1 fun z hz => ?_
    have hz_lt := ((ih.tri_bounds w τ hτ₁).2 z hz).2
    rcases Finset.mem_union.mp ((hLB_bd τ hτ₂).2 hz) with hLo | hB
    · exact hLo
    · have := (mkCircle3_verts_bounds m hB).1; omega
  have hFB_disj_sc : ∀ w, Disjoint (sc.vertexTris w) C_FB := by
    intro w
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    refine (prismTriangles_not_subset F_old B_new hdFB τ hτ₂).1 fun z hz => ?_
    have hz_lt := ((ih.tri_bounds w τ hτ₁).2 z hz).2
    rcases Finset.mem_union.mp ((hFB_bd τ hτ₂).2 hz) with hFo | hB
    · exact hFo
    · have := (mkCircle3_verts_bounds m hB).1; omega
  have hLB_disj_FB : Disjoint C_LB C_FB := by
    refine Finset.disjoint_left.mpr fun τ h₁ h₂ => ?_
    refine (prismTriangles_not_subset L_old B_new hdLB τ h₁).2 fun z hz => ?_
    rcases Finset.mem_union.mp ((hLB_bd τ h₁).2 hz) with hLo | hB
    · rcases Finset.mem_union.mp ((hFB_bd τ h₂).2 hz) with hFo | hB'
      · exact (Finset.disjoint_left.mp hLold_disj_Fold hLo hFo).elim
      · exact hB'
    · exact hB
  have hallTris_eq : S.allTris c.subtreeVerts =
      sc.allTris c.subtreeVerts ∪ (C_LB ∪ C_FB) := by
    ext τ
    simp only [WipsState.allTris_eq_biUnion, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨w, hw, hτ⟩
      simp only [WipsState.vertexTris_eq, S, stepForgetVert_lockTri, stepForgetVert_fuseTri] at hτ
      split_ifs at hτ with hwu
      · subst w
        simp only [Finset.mem_union] at hτ
        rcases hτ with (hL | hLB) | (hF | hFB)
        · exact Or.inl ⟨u, hw, Finset.mem_union_left _ hL⟩
        · exact Or.inr (Or.inl hLB)
        · exact Or.inl ⟨u, hw, Finset.mem_union_right _ hF⟩
        · exact Or.inr (Or.inr hFB)
      · exact Or.inl ⟨w, hw, hτ⟩
    · rintro (⟨w, hw, hτ⟩ | hLB | hFB)
      · refine ⟨w, hw, ?_⟩
        simp only [WipsState.vertexTris_eq, S, stepForgetVert_lockTri, stepForgetVert_fuseTri]
        split_ifs with hwu
        · subst hwu
          rcases Finset.mem_union.mp hτ with hL | hF
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hF)
        · exact hτ
      · exact ⟨u, hu_sub, by
          simp only [WipsState.vertexTris_eq, S, stepForgetVert_lockTri, stepForgetVert_fuseTri,
            ↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hLB)⟩
      · exact ⟨u, hu_sub, by
          simp only [WipsState.vertexTris_eq, S, stepForgetVert_lockTri, stepForgetVert_fuseTri,
            ↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hFB)⟩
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
      coface_deg := fun e he2 => ?_ }
  · have hwu : w ≠ u := fun h => hw (h ▸ hu_sub)
    simp [hwu, ih.empty_outside w hw]
  · have hnot_c : c.hasArc a b = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hab ((c.hasArc_eq_true_iff a b).mp ht)
    rw [stepForgetVert_edgeCyl]
    split_ifs with h1
    · rcases h1 with ⟨rfl, ht⟩; simp [hnot_c] at ht
    · exact ih.edgeCyl_outside a b hab
  · have hbt := sc.base_le_top
    simp only [WipsState.vertexTris_eq, stepForgetVert_lockTri, stepForgetVert_fuseTri,
      stepForgetVert_top] at hτ ⊢
    split_ifs at hτ with hwu
    · simp only [Finset.mem_union] at hτ
      rcases hτ with (hL | hLB) | (hF | hFB)
      · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ (Finset.mem_union_left _ (hwu ▸ hL))
        exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
      · refine ⟨(hLB_bd τ hLB).1, fun z hz => ?_⟩
        rcases Finset.mem_union.mp ((hLB_bd τ hLB).2 hz) with hLo | hB
        · obtain ⟨ha, hb⟩ := sc.lockBdry_bounds u z hLo; omega
        · have := mkCircle3_verts_bounds m hB; omega
      · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ (Finset.mem_union_right _ (hwu ▸ hF))
        exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
      · refine ⟨(hFB_bd τ hFB).1, fun z hz => ?_⟩
        rcases Finset.mem_union.mp ((hFB_bd τ hFB).2 hz) with hFo | hB
        · obtain ⟨ha, hb⟩ := sc.fuseBdry_bounds u z hFo; omega
        · have := mkCircle3_verts_bounds m hB; omega
    · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ hτ
      exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
  · obtain ⟨h1, h2, h3⟩ := ih.outCircles_bounds w P₀ hP₀
    simp only [stepForgetVert_top, stepForgetVert_lockBdry, stepForgetVert_fuseBdry,
      EdgeNiceTree.bag_forgetVertex]
    refine ⟨fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.trans_le (by omega)⟩, ?_, fun hwb => ?_⟩
    · split_ifs with hwu
      · exact disjoint_lt_mkCircle3 (m := m) (k := m) (fun z hz => (h1 z hz).2) le_rfl
      · exact h2
    · obtain ⟨hwu, hwc⟩ := Finset.mem_erase.mp hwb
      simpa [hwu] using h3 hwc
  · obtain ⟨hadj, hp_out, hdisj⟩ := ih.inPins_valid w p hp
    obtain ⟨h1, _, _⟩ := ih.outCircles_bounds p.1 p.2 hp_out
    refine ⟨hadj, hp_out, ?_⟩
    rw [stepForgetVert_fuseBdry]
    split_ifs with hwu
    · exact disjoint_lt_mkCircle3 (m := m) (k := m) (fun z hz => (h1 z hz).2) le_rfl
    · exact hdisj
  · simp only [stepForgetVert_detonator, stepForgetVert_lockTri]
    split_ifs with hwu
    · subst hwu; exact Finset.mem_union_left _ (ih.detonator_mem w hw)
    · exact ih.detonator_mem w hw
  · simp only [stepForgetVert_lockBdry, stepForgetVert_fuseBdry]
    split_ifs with hwu
    · rfl
    · exact ih.bdry_eq_forgotten w hw fun hwb => hnb (Finset.mem_erase.mpr ⟨hwu, hwb⟩)
  · have hsub_L : ∀ x ∈ c.subtreeVerts, ∀ z ∈ S.lockVerts x,
        z ∈ sc.lockVerts x ∨ (x = u ∧ m ≤ z ∧ z < m + 3) := by
      intro x _ z hz
      simp only [WipsState.lockVerts_eq, S, stepForgetVert_lockTri, stepForgetVert_lockBdry] at hz
      split_ifs at hz with hxu
      · subst x
        rcases Finset.mem_union.mp hz with htri | hzB
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL0 | hLB
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL0, hzτ⟩))
          · rcases Finset.mem_union.mp ((hLB_bd τ hLB).2 hzτ) with hLo | hB
            · exact Or.inl (Finset.mem_union_right _ hLo)
            · exact Or.inr ⟨rfl, mkCircle3_verts_bounds m hB⟩
        · exact Or.inr ⟨rfl, mkCircle3_verts_bounds m hzB⟩
      · exact Or.inl hz
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_L w₁ hw₁ z hz₁ with hc₁ | ⟨rfl, hge₁, _⟩ <;>
      rcases hsub_L w₂ hw₂ z hz₂ with hc₂ | ⟨rfl, hge₂, _⟩
    · exact Finset.disjoint_left.mp (ih.lockVerts_disj w₁ hw₁ w₂ hw₂ hne) hc₁ hc₂
    · have := (lockVerts_bounds ih w₁ hc₁).2; omega
    · have := (lockVerts_bounds ih w₂ hc₂).2; omega
    · exact hne rfl
  · have hsub_F : ∀ x ∈ c.subtreeVerts, ∀ z ∈ S.fuseVerts x,
        z ∈ sc.fuseVerts x ∨ (x = u ∧ m ≤ z ∧ z < m + 3) := by
      intro x _ z hz
      simp only [WipsState.fuseVerts_eq, S, stepForgetVert_fuseTri, stepForgetVert_fuseBdry] at hz
      split_ifs at hz with hxu
      · subst x
        rcases Finset.mem_union.mp hz with htri | hzB
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hF0 | hFB
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF0, hzτ⟩))
          · rcases Finset.mem_union.mp ((hFB_bd τ hFB).2 hzτ) with hFo | hB
            · exact Or.inl (Finset.mem_union_right _ hFo)
            · exact Or.inr ⟨rfl, mkCircle3_verts_bounds m hB⟩
        · exact Or.inr ⟨rfl, mkCircle3_verts_bounds m hzB⟩
      · exact Or.inl hz
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hsub_F w₁ hw₁ z hz₁ with hc₁ | ⟨rfl, hge₁, _⟩ <;>
      rcases hsub_F w₂ hw₂ z hz₂ with hc₂ | ⟨rfl, hge₂, _⟩
    · exact Finset.disjoint_left.mp (ih.fuseVerts_disj w₁ hw₁ w₂ hw₂ hne) hc₁ hc₂
    · have := (fuseVerts_bounds ih w₁ hc₁).2; omega
    · have := (fuseVerts_bounds ih w₂ hc₂).2; omega
    · exact hne rfl
  · obtain ⟨hwu, hwb⟩ := Finset.mem_erase.mp hw
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine Finset.disjoint_left.mpr fun z hzB hzF => ?_
      simp only [stepForgetVert_lockBdry, hwu, ↓reduceIte] at hzB
      have hzB_lt := (sc.lockBdry_bounds w z hzB).2
      simp only [WipsState.fuseVerts_eq, stepForgetVert_fuseTri, stepForgetVert_fuseBdry] at hzF
      split_ifs at hzF with hxu
      · subst hxu
        rcases Finset.mem_union.mp hzF with htri | hzBn
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hF0 | hFB
          · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).1 x hx) hzB
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hF0, hzτ⟩))
          · rcases Finset.mem_union.mp ((hFB_bd τ hFB).2 hzτ) with hFo | hB
            · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).1 x hx) hzB
                (Finset.mem_union_right _ hFo)
            · have := (mkCircle3_verts_bounds m hB).1; omega
        · have := (mkCircle3_verts_bounds m hzBn).1; omega
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).1 x hx) hzB hzF
    · refine Finset.disjoint_left.mpr fun z hzB hzL => ?_
      simp only [stepForgetVert_fuseBdry, hwu, ↓reduceIte] at hzB
      have hzB_lt := (sc.fuseBdry_bounds w z hzB).2
      simp only [WipsState.lockVerts_eq, stepForgetVert_lockTri, stepForgetVert_lockBdry] at hzL
      split_ifs at hzL with hxu
      · subst hxu
        rcases Finset.mem_union.mp hzL with htri | hzBn
        · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
          rcases Finset.mem_union.mp hτ with hL0 | hLB
          · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).2 x hx) hzB
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ, hL0, hzτ⟩))
          · rcases Finset.mem_union.mp ((hLB_bd τ hLB).2 hzτ) with hLo | hB
            · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).2 x hx) hzB
                (Finset.mem_union_right _ hLo)
            · have := (mkCircle3_verts_bounds m hB).1; omega
        · have := (mkCircle3_verts_bounds m hzBn).1; omega
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj w hwb).2 x hx) hzB hzL
  · simp only [stepForgetVert_lockTri, stepForgetVert_fuseTri]
    split_ifs with hwu
    · subst hwu
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨ih.pieces_disj.1 w, (hFB_disj_sc w).mono_left Finset.subset_union_left⟩,
         Finset.disjoint_union_right.mpr
          ⟨(hLB_disj_sc w).symm.mono_right Finset.subset_union_right, hLB_disj_FB⟩⟩
    · exact ih.pieces_disj.1 w
  · refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    have hcls : ∀ w, τ ∈ (stepForgetVert u c.hasArc sc).vertexTris w →
        τ ∈ sc.vertexTris w ∨ (w = u ∧ (τ ∈ C_LB ∨ τ ∈ C_FB)) := by
      intro w hτ
      simp only [WipsState.vertexTris_eq, stepForgetVert_lockTri, stepForgetVert_fuseTri] at hτ
      split_ifs at hτ with hwu
      · subst w; simp only [Finset.mem_union] at hτ
        rcases hτ with (hL | hLB) | (hF | hFB)
        · exact Or.inl (Finset.mem_union_left _ hL)
        · exact Or.inr ⟨rfl, Or.inl hLB⟩
        · exact Or.inl (Finset.mem_union_right _ hF)
        · exact Or.inr ⟨rfl, Or.inr hFB⟩
      · exact Or.inl hτ
    rcases hcls w₁ hτ₁ with hc₁ | ⟨rfl, hLB | hFB⟩ <;>
      rcases hcls w₂ hτ₂ with hc₂ | ⟨rfl, hLB₂ | hFB₂⟩
    · exact Finset.disjoint_left.mp (ih.pieces_disj.2 w₁ w₂ hne) hc₁ hc₂
    · exact Finset.disjoint_left.mp (hLB_disj_sc w₁) hc₁ hLB₂
    · exact Finset.disjoint_left.mp (hFB_disj_sc w₁) hc₁ hFB₂
    · exact Finset.disjoint_left.mp (hLB_disj_sc w₂) hc₂ hLB
    · exact hne rfl
    · exact hne rfl
    · exact Finset.disjoint_left.mp (hFB_disj_sc w₂) hc₂ hFB
    · exact hne rfl
    · exact hne rfl
  · obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hL_cases : τ₁ ∈ sc.lockTri x ∨ (x = u ∧ τ₁ ∈ C_LB) := by
      rw [stepForgetVert_lockTri] at hτ₁
      split_ifs at hτ₁ with hxu
      · subst hxu; exact (Finset.mem_union.mp hτ₁).imp_right fun h => ⟨rfl, h⟩
      · exact Or.inl hτ₁
    have hF_cases : τ₂ ∈ sc.fuseTri y ∨ (y = u ∧ τ₂ ∈ C_FB) := by
      rw [stepForgetVert_fuseTri] at hτ₂
      split_ifs at hτ₂ with hyu
      · subst hyu; exact (Finset.mem_union.mp hτ₂).imp_right fun h => ⟨rfl, h⟩
      · exact Or.inl hτ₂
    rcases hL_cases with hL0 | ⟨hxu, hLB⟩ <;> rcases hF_cases with hF0 | ⟨hyu, hFB⟩
    · rcases ih.lock_fuse_shared x y τ₁ hL0 τ₂ hF0 e he2 he₁ he₂ with
        ⟨rfl, hnb, heB⟩ | ⟨hne_xy, P₀, hp_in, hp_out, heP₀⟩
      · have hxu : x ≠ u := fun h => hnb (h ▸ hu_bag)
        exact Or.inl ⟨rfl, fun hm => hnb (Finset.mem_of_mem_erase hm),
          by simpa [S, hxu] using heB⟩
      · exact Or.inr ⟨hne_xy, P₀, hp_in, hp_out, heP₀⟩
    · subst y
      exfalso
      have hx_sub : x ∈ c.subtreeVerts := by
        by_contra hnx; rw [(ih.empty_outside x hnx).1] at hL0; exact Finset.notMem_empty _ hL0
      have hz_lt := ((ih.tri_bounds x τ₁ (Finset.mem_union_left _ hL0)).2 z₀ (he₁ hz₀)).2
      rcases Finset.mem_union.mp ((hFB_bd τ₂ hFB).2 (he₂ hz₀)) with hFo | hB
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj u hu_bag).2 x hx_sub) hFo
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hL0, he₁ hz₀⟩))
      · have := (mkCircle3_verts_bounds m hB).1; omega
    · subst x
      exfalso
      have hy_sub : y ∈ c.subtreeVerts := by
        by_contra hny; rw [(ih.empty_outside y hny).2.1] at hF0; exact Finset.notMem_empty _ hF0
      have hz_lt := ((ih.tri_bounds y τ₂ (Finset.mem_union_right _ hF0)).2 z₀ (he₂ hz₀)).2
      rcases Finset.mem_union.mp ((hLB_bd τ₁ hLB).2 (he₁ hz₀)) with hLo | hB
      · exact Finset.disjoint_left.mp ((ih.activeBdry_disj u hu_bag).1 y hy_sub) hLo
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hF0, he₂ hz₀⟩))
      · have := (mkCircle3_verts_bounds m hB).1; omega
    · subst x; subst y
      refine Or.inl ⟨rfl, Finset.notMem_erase u c.bag, ?_⟩
      simp only [stepForgetVert_lockBdry, ↓reduceIte]
      refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
      rcases Finset.mem_union.mp ((hLB_bd τ₁ hLB).2 (he₁ hz)) with hLo | hB
      · rcases Finset.mem_union.mp ((hFB_bd τ₂ hFB).2 (he₂ hz)) with hFo | hB'
        · exact (Finset.disjoint_left.mp hLold_disj_Fold hLo hFo).elim
        · exact hB'
      · exact hB
  · by_cases hwu : w = u
    · subst w
      have hdisj_LB : Disjoint (sc.lockTri u) C_LB :=
        (hLB_disj_sc u).mono_left Finset.subset_union_left
      have hsc_avoids_B : ∀ τ₀ ∈ sc.lockTri u, ∀ e ∈ B_new.edges, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [B_new.edge_card he]; omega)
        have hz_lt := ((ih.tri_bounds u τ₀ (Finset.mem_union_left _ hτ₀)).2 z (heτ₀ hz)).2
        have := (mkCircle3_verts_bounds m (B_new.edge_subset_verts he hz)).1; omega
      have hLB_avoids_out : ∀ τ₀ ∈ C_LB, ∀ e ∈ sc.lockOutEdges u, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hP₀_bd, hP₀_disj, _⟩ := ih.outCircles_bounds u P₀ hP₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
        have hzP₀ := P₀.edge_subset_verts heP₀ hz
        have hz_lt := (hP₀_bd z hzP₀).2
        rcases Finset.mem_union.mp ((hLB_bd τ₀ hτ₀).2 (heτ₀ hz)) with hLo | hB
        · exact Finset.disjoint_left.mp hP₀_disj hzP₀ hLo
        · have := (mkCircle3_verts_bounds m hB).1; omega
      have hsep_LB : ∀ τ₁ ∈ sc.lockTri u, ∀ τ₂ ∈ C_LB, ∀ e : Finset ℕ,
          e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ L_old.edges := by
        intro τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        have hz_lt := ((ih.tri_bounds u τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hz)).2
        rcases Finset.mem_union.mp ((hLB_bd τ₂ hτ₂).2 (he₂ hz)) with hLo | hB
        · exact hLo
        · have := (mkCircle3_verts_bounds m hB).1; omega
      have hout_eq : (stepForgetVert u c.hasArc sc).lockOutEdges u = sc.lockOutEdges u := rfl
      rw [hout_eq]
      simp only [stepForgetVert_lockTri, stepForgetVert_lockBdry, ↓reduceIte] at hτ ⊢
      rcases Finset.mem_union.mp hτ with hτL | hτLB
      · have hτ_not : τ ∉ C_LB := Finset.disjoint_left.mp hdisj_LB hτL
        have herase_eq : (sc.lockTri u ∪ C_LB).erase τ = (sc.lockTri u).erase τ ∪ C_LB := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, h1 | h2⟩
            · exact Or.inl ⟨hne, h1⟩
            · exact Or.inr h2
          · rintro (⟨hne, h1⟩ | h2)
            · exact ⟨hne, Or.inl h1⟩
            · exact ⟨fun h => hτ_not (h ▸ h2), Or.inr h2⟩
        rw [herase_eq]
        have hp1 := (ih.lock_peel_erase u hw τ hτL).avoid_disjoint (B := (B_new.edges : Set _))
          fun τ₀ hτ₀ e he => hsc_avoids_B τ₀ (Finset.erase_subset _ _ hτ₀) e he
        have hp1_u : PeelsTo (↑(B_new.edges ∪ sc.lockOutEdges u))
            ((sc.lockTri u).erase τ ∪ C_LB) C_LB := by
          refine (hp1.peel_union_left C_LB fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet ?_
          · left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _
              (hsep_LB τ₁ (Finset.erase_subset _ _ hτ₁) τ₂ hτ₂ e he2 he₁ he₂)
          · intro e he
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
        have hp2 := hLB_peelL.avoid_disjoint (B := (sc.lockOutEdges u : Set _))
          fun τ₀ hτ₀ e he => hLB_avoids_out τ₀ hτ₀ e he
        exact hp1_u.trans (hp2.mono_aglet fun e he => by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; exact he)
      · have hτ_not : τ ∉ sc.lockTri u := fun h => Finset.disjoint_left.mp hdisj_LB h hτLB
        have herase_eq : (sc.lockTri u ∪ C_LB).erase τ = C_LB.erase τ ∪ sc.lockTri u := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]; constructor
          · rintro ⟨hne, h1 | h2⟩
            · exact Or.inr h1
            · exact Or.inl ⟨hne, h2⟩
          · rintro (⟨hne, h2⟩ | h1)
            · exact ⟨hne, Or.inr h2⟩
            · exact ⟨fun h => hτ_not (h ▸ h1), Or.inl h1⟩
        rw [herase_eq]
        have hp1 := (hLB_erase τ hτLB).avoid_disjoint (B := (sc.lockOutEdges u : Set _))
          fun τ₀ hτ₀ e he => hLB_avoids_out τ₀ (Finset.erase_subset _ _ hτ₀) e he
        have hp1_u : PeelsTo (↑(B_new.edges ∪ sc.lockOutEdges u))
            (C_LB.erase τ ∪ sc.lockTri u) (sc.lockTri u) := by
          refine (hp1.peel_union_left (sc.lockTri u)
            fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet ?_
          · left; rw [Finset.mem_coe]
            exact Finset.mem_union_left _
              (hsep_LB τ₂ hτ₂ τ₁ (Finset.erase_subset _ _ hτ₁) e he2 he₂ he₁)
          · intro e he
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto
        have hp2 := (ih.lock_peel_bdry u hw).avoid_disjoint (B := (B_new.edges : Set _))
          fun τ₀ hτ₀ e he => hsc_avoids_B τ₀ hτ₀ e he
        exact hp1_u.trans (hp2.mono_aglet fun e he => by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he ⊢; tauto)
    · simpa [S, WipsState.lockOutEdges_eq, hwu] using
        ih.lock_peel_erase w hw τ (by simpa [S, hwu] using hτ)
  · by_cases hwu : w = u
    · subst w
      have hout_eq : (stepForgetVert u c.hasArc sc).lockOutEdges u = sc.lockOutEdges u := rfl
      rw [hout_eq]
      simp only [stepForgetVert_lockTri, ↓reduceIte]
      change PeelsTo (↑(sc.lockOutEdges u)) (sc.lockTri u ∪ C_LB) ∅
      rw [Finset.union_comm (sc.lockTri u) C_LB]
      have hLB_avoids_out : ∀ τ₀ ∈ C_LB, ∀ e ∈ sc.lockOutEdges u, ¬ e ⊆ τ₀ := by
        intro τ₀ hτ₀ e he heτ₀
        obtain ⟨P₀, hP₀, heP₀⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hP₀_bd, hP₀_disj, _⟩ := ih.outCircles_bounds u P₀ hP₀
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [P₀.edge_card heP₀]; omega)
        have hzP₀ := P₀.edge_subset_verts heP₀ hz
        have hz_lt := (hP₀_bd z hzP₀).2
        rcases Finset.mem_union.mp ((hLB_bd τ₀ hτ₀).2 (heτ₀ hz)) with hLo | hB
        · exact Finset.disjoint_left.mp hP₀_disj hzP₀ hLo
        · have := (mkCircle3_verts_bounds m hB).1; omega
      have hp1 := hLB_peelB.avoid_disjoint (B := (sc.lockOutEdges u : Set _))
        fun τ₀ hτ₀ e he => hLB_avoids_out τ₀ hτ₀ e he
      have hp1_u : PeelsTo (↑(sc.lockOutEdges u)) (C_LB ∪ sc.lockTri u) (sc.lockTri u) := by
        refine (hp1.peel_union_left (sc.lockTri u)
          fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet Set.subset_union_right
        left
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        have hz_lt := ((ih.tri_bounds u τ₂ (Finset.mem_union_left _ hτ₂)).2 z (he₂ hz)).2
        rcases Finset.mem_union.mp ((hLB_bd τ₁ hτ₁).2 (he₁ hz)) with hLo | hB
        · exact hLo
        · have := (mkCircle3_verts_bounds m hB).1; omega
      exact hp1_u.trans (ih.lock_peel_bdry u hw)
    · simpa [S, WipsState.lockOutEdges_eq, hwu] using ih.lock_peel_bdry w hw
  · by_cases hwu : w = u
    · subst hwu
      simp only [stepForgetVert_fuseBdry, stepForgetVert_fuseTri, ↓reduceIte]
      have hp1 := (ih.fuse_peel_bdry w hw).avoid_disjoint (B := (B_new.edges : Set _))
        fun τ₀ hτ₀ e he heτ₀ => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [B_new.edge_card he]; omega)
          have hz_lt := ((ih.tri_bounds w τ₀ (Finset.mem_union_right _ hτ₀)).2 z (heτ₀ hz)).2
          have := (mkCircle3_verts_bounds m (B_new.edge_subset_verts he hz)).1; omega
      have hp1_u : PeelsTo (↑B_new.edges) (sc.fuseTri w ∪ C_FB) C_FB := by
        refine (hp1.peel_union_left C_FB fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet
          Set.subset_union_right
        left
        refine Circle3.mem_edges_iff.mpr ⟨he2, fun z hz => ?_⟩
        have hz_lt := ((ih.tri_bounds w τ₁ (Finset.mem_union_right _ hτ₁)).2 z (he₁ hz)).2
        rcases Finset.mem_union.mp ((hFB_bd τ₂ hτ₂).2 (he₂ hz)) with hFo | hB
        · exact hFo
        · have := (mkCircle3_verts_bounds m hB).1; omega
      exact hp1_u.trans hFB_peelF
    · simpa [S, hwu] using ih.fuse_peel_bdry w hw
  · by_cases hwu : w = u
    · subst hwu
      simp only [stepForgetVert_lockTri, stepForgetVert_lockBdry, ↓reduceIte]
      have hcov_Lo : ∀ e ∈ L_old.edges, ∃ τ ∈ C_LB, e ⊂ τ := fun e he =>
        exists_ssubset_of_filter_pos (fun τ hτ => (hLB_bd τ hτ).1) (L_old.edge_card he)
          (by rw [(hLB_deg e (L_old.edge_card he)).1 (Finset.mem_union_left _ he)]; omega)
      have hcov_Bn : ∀ e ∈ B_new.edges, ∃ τ ∈ sc.lockTri w ∪ C_LB, e ⊂ τ := fun e he => by
        obtain ⟨τ, hτ, hss⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hLB_bd τ hτ).1)
          (B_new.edge_card he)
          (by rw [(hLB_deg e (B_new.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
        exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩
      exact ⟨twoCore_lock_glue ((hLB_disj_sc w).mono_left Finset.subset_union_left)
        (ih.lock_twoCore w hw).1 hLB_core (ih.lock_twoCore w hw).2 hcov_Lo, hcov_Bn⟩
    · simpa [S, hwu] using ih.lock_twoCore w hw
  · obtain ⟨hsub_cyl, hne_cyl, hpin_mem, hpin_cov, hfb_cov, hcyl_core⟩ :=
      ih.edgeCyl_props a b hadj
    by_cases hbu : b = u
    · subst hbu
      have htrue : c.hasArc a b = true := (c.hasArc_eq_true_iff a b).mpr hadj
      have hau : a ≠ b := (hc_val.adj_mem_subtreeVerts hadj).2.2
      simp only [stepForgetVert_edgeCyl, stepForgetVert_fuseTri, stepForgetVert_pinchCircle,
        stepForgetVert_lockOutCircles, stepForgetVert_lockTri, stepForgetVert_fuseBdry,
        true_and, htrue, ↓reduceIte, hau]
      have hdisj_cyl : Disjoint (sc.edgeCyl a b) C_FB :=
        (hFB_disj_sc b).mono_left (hsub_cyl.trans Finset.subset_union_right)
      have hcov_Fo : ∀ e ∈ F_old.edges, ∃ τ ∈ C_FB, e ⊂ τ := fun e he =>
        exists_ssubset_of_filter_pos (fun τ hτ => (hFB_bd τ hτ).1) (F_old.edge_card he)
          (by rw [(hFB_deg e (F_old.edge_card he)).1 (Finset.mem_union_left _ he)]; omega)
      have hcov_Bn : ∀ e ∈ B_new.edges, ∃ τ ∈ sc.edgeCyl a b ∪ C_FB, e ⊂ τ := fun e he => by
        obtain ⟨τ, hτ, hss⟩ := exists_ssubset_of_filter_pos (fun τ hτ => (hFB_bd τ hτ).1)
          (B_new.edge_card he)
          (by rw [(hFB_deg e (B_new.edge_card he)).1 (Finset.mem_union_right _ he)]; omega)
        exact ⟨τ, Finset.mem_union_right _ hτ, hss⟩
      exact ⟨Finset.union_subset_union_left hsub_cyl,
        hne_cyl.mono Finset.subset_union_left, hpin_mem, hpin_cov, hcov_Bn,
        twoCore_glue_along_circle hdisj_cyl hcyl_core hFB_core hfb_cov hcov_Fo⟩
    · simp only [stepForgetVert_edgeCyl, stepForgetVert_fuseTri, stepForgetVert_pinchCircle,
        stepForgetVert_lockOutCircles, stepForgetVert_lockTri, stepForgetVert_fuseBdry,
        hbu, false_and, ↓reduceIte]
      refine ⟨hsub_cyl, hne_cyl, hpin_mem, fun e he => ?_, hfb_cov, hcyl_core⟩
      obtain ⟨τ, hτ, hss⟩ := hpin_cov e he
      refine ⟨τ, ?_, hss⟩
      split_ifs with hau
      · subst hau; exact Finset.mem_union_left _ hτ
      · exact hτ
  · rw [EdgeNiceTree.subtreeVerts_forgetVertex]
    rw [hallTris_eq]
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hle_sum : ∀ A, ((A ∪ (C_LB ∪ C_FB)).filter (e ⊆ ·)).card ≤
        (A.filter (e ⊆ ·)).card + (C_LB.filter (e ⊆ ·)).card + (C_FB.filter (e ⊆ ·)).card := by
      intro A
      have h1 := filter_union_card_le A (C_LB ∪ C_FB) (e ⊆ ·)
      have h2 := filter_union_card_le C_LB C_FB (e ⊆ ·)
      omega
    refine ⟨fun w hwb heB => ?_, ?_⟩
    · obtain ⟨hwu, hwc⟩ := Finset.mem_erase.mp hwb
      have hw_sub : w ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hwc
      simp only [stepForgetVert_lockBdry, stepForgetVert_fuseBdry, hwu, ↓reduceIte] at heB
      have h0_LB : C_LB.filter (e ⊆ ·) = ∅ := by
        refine (hLB_deg e he2).2.2 fun h => ?_
        rcases Finset.mem_union.mp heB with heL | heF
        · have hz_w := (sc.lockBdry w).edge_subset_verts heL hz₀
          have hz_lt := (sc.lockBdry_bounds w z₀ hz_w).2
          have hd := (ih.lockVerts_disj w hw_sub u hu_sub hwu).mono
            Finset.subset_union_right Finset.subset_union_right
          rcases Finset.mem_union.mp (h hz₀) with hLo | hB
          · exact Finset.disjoint_left.mp hd hz_w hLo
          · have := (mkCircle3_verts_bounds m hB).1; omega
        · have hz_w := (sc.fuseBdry w).edge_subset_verts heF hz₀
          have hz_lt := (sc.fuseBdry_bounds w z₀ hz_w).2
          have hd := ((ih.activeBdry_disj w hwc).2 u hu_sub).mono_right Finset.subset_union_right
          rcases Finset.mem_union.mp (h hz₀) with hLo | hB
          · exact Finset.disjoint_left.mp hd hz_w hLo
          · have := (mkCircle3_verts_bounds m hB).1; omega
      have h0_FB : C_FB.filter (e ⊆ ·) = ∅ := by
        refine (hFB_deg e he2).2.2 fun h => ?_
        rcases Finset.mem_union.mp heB with heL | heF
        · have hz_w := (sc.lockBdry w).edge_subset_verts heL hz₀
          have hz_lt := (sc.lockBdry_bounds w z₀ hz_w).2
          have hd := ((ih.activeBdry_disj w hwc).1 u hu_sub).mono_right Finset.subset_union_right
          rcases Finset.mem_union.mp (h hz₀) with hFo | hB
          · exact Finset.disjoint_left.mp hd hz_w hFo
          · have := (mkCircle3_verts_bounds m hB).1; omega
        · have hz_w := (sc.fuseBdry w).edge_subset_verts heF hz₀
          have hz_lt := (sc.fuseBdry_bounds w z₀ hz_w).2
          have hd := (ih.fuseVerts_disj w hw_sub u hu_sub hwu).mono
            Finset.subset_union_right Finset.subset_union_right
          rcases Finset.mem_union.mp (h hz₀) with hFo | hB
          · exact Finset.disjoint_left.mp hd hz_w hFo
          · have := (mkCircle3_verts_bounds m hB).1; omega
      have hc1 := (ih.coface_deg e he2).1 w hwc heB
      have hle := hle_sum (sc.allTris c.subtreeVerts)
      simp only [h0_LB, h0_FB, hc1, Finset.card_empty] at hle
      have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (C_LB ∪ C_FB)).filter (e ⊆ ·)).card := by
        rw [← hc1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
      omega
    · have hLB_le2 : (C_LB.filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ L_old.edges ∪ B_new.edges
        · rw [(hLB_deg e he2).1 heB]; omega
        · exact (hLB_deg e he2).2.1 heB
      have hFB_le2 : (C_FB.filter (e ⊆ ·)).card ≤ 2 := by
        by_cases heB : e ∈ F_old.edges ∪ B_new.edges
        · rw [(hFB_deg e he2).1 heB]; omega
        · exact (hFB_deg e he2).2.1 heB
      have hle := hle_sum (sc.allTris c.subtreeVerts)
      dsimp only [C_LB, C_FB] at hle hLB_le2 hFB_le2 ⊢
      by_cases hall_lt : ∀ z ∈ e, base ≤ z ∧ z < m
      · by_cases he_Lo : e ⊆ L_old.verts
        · have heLo_mem : e ∈ L_old.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_Lo⟩
          have hc1 := (ih.coface_deg e he2).1 u hu_bag (Finset.mem_union_left _ heLo_mem)
          have hLB1 := (hLB_deg e he2).1 (Finset.mem_union_left _ heLo_mem)
          have h0_FB := (hFB_deg e he2).2.2 fun h => by
            rcases Finset.mem_union.mp (h hz₀) with hFo | hB
            · exact Finset.disjoint_left.mp hLold_disj_Fold (he_Lo hz₀) hFo
            · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds m hB).1; omega
          simp only [hc1, hLB1, h0_FB, Finset.card_empty] at hle; omega
        · by_cases he_Fo : e ⊆ F_old.verts
          · have heFo_mem : e ∈ F_old.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_Fo⟩
            have hc1 := (ih.coface_deg e he2).1 u hu_bag (Finset.mem_union_right _ heFo_mem)
            have hFB1 := (hFB_deg e he2).1 (Finset.mem_union_left _ heFo_mem)
            have h0_LB := (hLB_deg e he2).2.2 fun h => by
              rcases Finset.mem_union.mp (h hz₀) with hLo | hB
              · exact Finset.disjoint_left.mp hLold_disj_Fold hLo (he_Fo hz₀)
              · have := (hall_lt z₀ hz₀).2; have := (mkCircle3_verts_bounds m hB).1; omega
            simp only [hc1, h0_LB, hFB1, Finset.card_empty] at hle; omega
          · have h0_LB := (hLB_deg e he2).2.2 fun h => he_Lo fun z hz => by
              have hz_lt := (hall_lt z hz).2
              rcases Finset.mem_union.mp (h hz) with hLo | hB
              · exact hLo
              · have := (mkCircle3_verts_bounds m hB).1; omega
            have h0_FB := (hFB_deg e he2).2.2 fun h => he_Fo fun z hz => by
              have hz_lt := (hall_lt z hz).2
              rcases Finset.mem_union.mp (h hz) with hFo | hB
              · exact hFo
              · have := (mkCircle3_verts_bounds m hB).1; omega
            have hc3 := (ih.coface_deg e he2).2
            simp only [h0_LB, h0_FB, Finset.card_empty] at hle; omega
      · have h0_sc := filter_allTris_empty_of_not_bounds ih hall_lt
        rw [h0_sc, Finset.card_empty] at hle
        by_cases he_Bn : e ⊆ B_new.verts
        · have heBn_mem : e ∈ B_new.edges := Circle3.mem_edges_iff.mpr ⟨he2, he_Bn⟩
          have hLB1 := (hLB_deg e he2).1 (Finset.mem_union_right _ heBn_mem)
          have hFB1 := (hFB_deg e he2).1 (Finset.mem_union_right _ heBn_mem)
          rw [hLB1, hFB1] at hle; omega
        · by_cases hsubLB : e ⊆ L_old.verts ∪ B_new.verts
          · have h0_FB := (hFB_deg e he2).2.2 fun h => he_Bn fun z hz => by
              rcases Finset.mem_union.mp (hsubLB hz) with hLo | hB
              · rcases Finset.mem_union.mp (h hz) with hFo | hB'
                · exact (Finset.disjoint_left.mp hLold_disj_Fold hLo hFo).elim
                · exact hB'
              · exact hB
            simp only [h0_FB, Finset.card_empty] at hle; omega
          · have h0_LB := (hLB_deg e he2).2.2 hsubLB
            simp only [h0_LB, Finset.card_empty] at hle; omega


end Papers.arxiv_2603_05406

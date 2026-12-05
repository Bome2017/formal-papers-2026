module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10152.ThinRectangleLeft

/-!
# Thin-Rectangle Case 1 (Disconnecting District) and Case 2a Reduction

This module develops Stage 2 (Case 1) and the reusable Case 2a / outer-row left-contiguity lemmas
for Theorem `\label{thm:3_by_n_rectangle}` (`Connectivity_full_revision.tex:932-1009`) of
`arXiv:2606.10152v2`:

1. **Stage 2 — Case 1: Disconnecting District (`Connectivity_full_revision.tex:932-968`,
   `reachable_horizontalRows_of_exists_disconnecting`)**:
   - If some district `G ∈ P.1.parts` disconnects `Finset.univ \ G`, then either one remaining
     district is already left-contiguous (`IsLeftContiguous`, handled by Stage 1 in
     `ThinRectangleLeft`), or both remaining districts `R, B` intersect row `1`, satisfy the
     column-separation Properties 1 and 2 (`Connectivity_full_revision.tex:954-964`), and admit a
     single ReCom move on `R ∪ G` shifting `R`'s row counts to the left edge
     (`IsLeftContiguous`).
2. **Case 2 Helpers (`Connectivity_full_revision.tex:994, 1002-1009`)**:
   - `outer_row_left_contiguous_of_compl_connected`: if a connected `n`-cell district `R`
     containing `(1, 0)` has connected complement `Finset.univ \ R`, then `R ∩ row 0` and
     `R ∩ row 2` are left-contiguous.
   - `case2a_reach`: Case 2a single ReCom move on `R ∪ G` shifting `R` left in row `1` to produce
     a left-contiguous district `R'` (reducing to Stage 1).

## Main declarations

- `Papers.arxiv_2606_10152.reachable_horizontalRows_of_exists_disconnecting`
- `Papers.arxiv_2606_10152.outer_row_left_contiguous_of_compl_connected`
- `Papers.arxiv_2606_10152.case2a_reach`

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Case 1 (`Connectivity_full_revision.tex:932-968`, Figure `\label{fig:disconnect1}`):
    `reachable_horizontalRows_of_exists_disconnecting`.
  - Case 2 outer-row left-contiguity (`Connectivity_full_revision.tex:994`):
    `outer_row_left_contiguous_of_compl_connected`.
  - Case 2a (`Connectivity_full_revision.tex:1002-1009`, Figure `\label{fig:connect1}`):
    `case2a_reach`.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Stage 2 (Case 1: Disconnecting District) -/

/-- If some district `G ∈ P.1.parts` has a disconnected complement `Finset.univ \ G`, then `P`
reaches `horizontalRowDistricting n hn`. -/
theorem reachable_horizontalRows_of_exists_disconnecting {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {G : Finset (Fin 3 × Fin n)} (hG : G ∈ P.1.parts)
    (hdisc : ¬ ((rectGridGraph 3 n).induce ((Finset.univ \ G : Finset _) : Set _)).Connected) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  obtain ⟨R₀, B₀, hparts₀, _, _, _, _, _, _, _⟩ :=
    exists_other_two_parts_thin_rectangle hn P.2 hG
  have hR₀_mem : R₀ ∈ P.1.parts := by rw [hparts₀]; simp
  have hB₀_mem : B₀ ∈ P.1.parts := by rw [hparts₀]; simp
  by_cases hR₀_left : IsLeftContiguous R₀
  · exact reachable_horizontalRows_of_exists_isLeftContiguous hn hR₀_mem hR₀_left
  by_cases hB₀_left : IsLeftContiguous B₀
  · exact reachable_horizontalRows_of_exists_isLeftContiguous hn hB₀_mem hB₀_left
  have hR₀_r1 := meet_row1_of_not_isLeftContiguous hR₀_mem hR₀_left
  have hB₀_r1 := meet_row1_of_not_isLeftContiguous hB₀_mem hB₀_left
  let minCol1 (D : Finset (Fin 3 × Fin n)) (h : (D ∩ thinRectRow n 1).Nonempty) : ℕ :=
    ((D ∩ thinRectRow n 1).image fun u ↦ u.2.1).min' (h.image _)
  suffices core : ∀ (R B : Finset (Fin 3 × Fin n))
      (hr1 : (R ∩ thinRectRow n 1).Nonempty) (hb1 : (B ∩ thinRectRow n 1).Nonempty),
      P.1.parts = {G, R, B} →
      minCol1 R hr1 ≤ minCol1 B hb1 →
      ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
        P (horizontalRowDistricting n hn) by
    by_cases hle : minCol1 R₀ hR₀_r1 ≤ minCol1 B₀ hB₀_r1
    · exact core R₀ B₀ hR₀_r1 hB₀_r1 hparts₀ hle
    · refine core B₀ R₀ hB₀_r1 hR₀_r1 ?_ (by omega)
      rw [hparts₀]; ext X; simp; tauto
  intro R B hr1 hb1 hparts hle_min
  have hR_mem : R ∈ P.1.parts := by rw [hparts]; simp
  have hB_mem : B ∈ P.1.parts := by rw [hparts]; simp
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn P.2
  rw [hparts] at hcard3
  obtain ⟨hGR_ne, hGB_ne, hRB_ne⟩ := ne_of_card_triple_eq_three hcard3
  have hdGR : Disjoint G R := P.1.disjoint hG hR_mem hGR_ne
  have hdGB : Disjoint G B := P.1.disjoint hG hB_mem hGB_ne
  have hdRB : Disjoint R B := P.1.disjoint hR_mem hB_mem hRB_ne
  have huniv' : G ∪ (R ∪ B) = Finset.univ := by
    have hsup := P.1.sup_parts
    rw [hparts, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
      id_eq, id_eq, id_eq] at hsup
    exact hsup
  have hRB_sdiff : R ∪ B = Finset.univ \ G := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun h hxG ↦ h.elim (Finset.disjoint_left.mp hdGR hxG)
      (Finset.disjoint_left.mp hdGB hxG), fun hxG ↦ ?_⟩
    exact Finset.mem_union.mp ((Finset.mem_union.mp (huniv' ▸ Finset.mem_univ x)).resolve_left hxG)
  have hno_adj : ∀ u ∈ R, ∀ v ∈ B, ¬ (rectGridGraph 3 n).Adj u v :=
    fun u hu v hv hadj ↦ (hRB_sdiff.symm ▸ hdisc)
      (connected_union_of_adj_between (P.2.connected_part hR_mem) (P.2.connected_part hB_mem)
        hu hv hadj)
  obtain ⟨⟨r_a, a⟩, ha_inter, ha_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem ((R ∩ thinRectRow n 1).image fun u ↦ u.2.1) (hr1.image _))
  have hr_a : r_a = 1 := mem_thinRectRow.mp (Finset.mem_inter.mp ha_inter).2
  subst hr_a
  have haR : (1, a) ∈ R := (Finset.mem_inter.mp ha_inter).1
  have ha_eq' : a.1 = minCol1 R hr1 := ha_eq
  have ha_lt_B1 : ∀ k : Fin n, (1, k) ∈ B → a < k := fun k hkB ↦ by
    have hk_ge : minCol1 B hb1 ≤ k.1 :=
      Finset.min'_le _ k.1
        (Finset.mem_image.mpr ⟨(1, k), Finset.mem_inter.mpr ⟨hkB, by simp⟩, rfl⟩)
    have hle : a.1 ≤ k.1 := by omega
    exact lt_of_le_of_ne (Fin.le_def.mpr hle) fun h ↦ Finset.disjoint_left.mp hdRB haR (h ▸ hkB)
  have col_no_B_of_R1 : ∀ j : Fin n, (1, j) ∈ R → ∀ r : Fin 3, (r, j) ∉ B := by
    intro j hjR r hrB; fin_cases r
    · exact hno_adj (1, j) hjR (0, j) hrB (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inr rfl⟩))
    · exact Finset.disjoint_left.mp hdRB hjR hrB
    · exact hno_adj (1, j) hjR (2, j) hrB (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩))
  have col_no_R_of_B1 : ∀ k : Fin n, (1, k) ∈ B → ∀ r : Fin 3, (r, k) ∉ R := by
    intro k hkB r hrR; fin_cases r
    · exact hno_adj (0, k) hrR (1, k) hkB (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩))
    · exact Finset.disjoint_left.mp hdRB hrR hkB
    · exact hno_adj (2, k) hrR (1, k) hkB (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inr rfl⟩))
  -- Property 2 (`Connectivity_full_revision.tex:956, 960-962`):
  have prop2_R : ∀ k : Fin n, (1, k) ∈ B → ∀ u ∈ R, u.2 < k := fun k hkB ↦
    (forall_col_lt_or_forall_col_gt_of_disjoint_col
      (P.2.connected_part hR_mem) k (col_no_R_of_B1 k hkB)).resolve_right
      fun hgt ↦ not_lt_of_gt (ha_lt_B1 k hkB) (hgt (1, a) haR)
  obtain ⟨⟨r_b0, k₀⟩, hk₀_inter⟩ := hb1
  have hr_b0 : r_b0 = 1 := mem_thinRectRow.mp (Finset.mem_inter.mp hk₀_inter).2
  subst hr_b0
  have hk₀B : (1, k₀) ∈ B := (Finset.mem_inter.mp hk₀_inter).1
  have prop2_B : ∀ j : Fin n, (1, j) ∈ R → ∀ v ∈ B, j < v.2 := fun j hjR ↦
    (forall_col_lt_or_forall_col_gt_of_disjoint_col
      (P.2.connected_part hB_mem) j (col_no_B_of_R1 j hjR)).resolve_left
      fun hlt ↦ not_lt_of_gt (prop2_R k₀ hk₀B (1, j) hjR) (hlt (1, k₀) hk₀B)
  -- Property 1 (`Connectivity_full_revision.tex:955, 964`):
  have prop1 : ∀ (r : Fin 3) {cR cB : Fin n}, (r, cR) ∈ R → (r, cB) ∈ B → cR < cB := by
    intro r cR cB hcR hcB; fin_cases r
    · by_contra hnot
      have hlt : cB < cR := lt_of_le_of_ne (le_of_not_gt hnot)
        (fun h ↦ Finset.disjoint_left.mp hdRB hcR (h.symm ▸ hcB))
      obtain ⟨p⟩ := (P.2.connected_part hB_mem) ⟨(0, cB), hcB⟩ ⟨(1, k₀), hk₀B⟩
      obtain ⟨b, hb_lt, hbB⟩ := walk_exit_outer_row_left (.inl rfl)
        (Finset.disjoint_left.mp hdRB hcR) p ⟨rfl, hlt⟩ (by simp)
      exact lt_irrefl cR ((prop2_R b hbB (0, cR) hcR).trans hb_lt)
    · exact prop2_R cB hcB (1, cR) hcR
    · by_contra hnot
      have hlt : cB < cR := lt_of_le_of_ne (le_of_not_gt hnot)
        (fun h ↦ Finset.disjoint_left.mp hdRB hcR (h.symm ▸ hcB))
      obtain ⟨p⟩ := (P.2.connected_part hB_mem) ⟨(2, cB), hcB⟩ ⟨(1, k₀), hk₀B⟩
      obtain ⟨b, hb_lt, hbB⟩ := walk_exit_outer_row_left (.inr rfl)
        (Finset.disjoint_left.mp hdRB hcR) p ⟨rfl, hlt⟩ (by simp)
      exact lt_irrefl cR ((prop2_R b hbB (2, cR) hcR).trans hb_lt)
  have mem_G_or_R_or_B : ∀ x : Fin 3 × Fin n, x ∈ G ∨ x ∈ R ∨ x ∈ B := fun x ↦ by
    rcases Finset.mem_union.mp (huniv' ▸ Finset.mem_univ x) with hG1 | hRB1
    · exact .inl hG1
    · exact .inr (Finset.mem_union.mp hRB1)
  have hRG_conn : ((rectGridGraph 3 n).induce ((R ∪ G : Finset _) : Set _)).Connected := by
    obtain ⟨u₀, hu₀R⟩ := P.2.nonempty_part hR_mem
    obtain ⟨v₀, hv₀B⟩ := P.2.nonempty_part hB_mem
    obtain ⟨w⟩ := connected_rectGridGraph_of_pos (by omega) hn u₀ v₀
    obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart (R : Set (Fin 3 × Fin n)) hu₀R
      (Finset.disjoint_right.mp hdRB hv₀B)
    have hd₂_G : d.snd ∈ G := by
      rcases mem_G_or_R_or_B d.snd with hG1 | hR1 | hB1
      · exact hG1
      · exact (hd₂ hR1).elim
      · exact (hno_adj d.fst hd₁ d.snd hB1 d.adj).elim
    exact connected_union_of_adj_between (P.2.connected_part hR_mem) (P.2.connected_part hG)
      hd₁ hd₂_G d.adj
  let r₀ := rowCount R 0
  let r₁ := rowCount R 1
  let r₂ := rowCount R 2
  have hr₀_le : r₀ ≤ n := rowCount_le R 0
  have hr₁_le : r₁ ≤ n := rowCount_le R 1
  have hr₂_le : r₂ ≤ n := rowCount_le R 2
  have hr_sum : r₀ + r₁ + r₂ = n := (sum_rowCount R).trans (P.2.card_part hR_mem)
  have hr₁_pos : 0 < r₁ := Finset.card_pos.mpr hr1
  have fin3_tri : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have rowCount_R_le_of_B : ∀ (r : Fin 3) (c : Fin n), (r, c) ∈ B → rowCount R r ≤ c.1 := by
    intro r c hcB
    have hsub : R ∩ thinRectRow n r ⊆ rowSeg n r 0 c.1 := fun ⟨r', c'⟩ hy ↦ by
      obtain ⟨hyR, hyr⟩ := Finset.mem_inter.mp hy
      rw [mem_thinRectRow] at hyr; dsimp at hyr; subst r'
      exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Fin.lt_def.mp (prop1 r hyR hcB)⟩
    calc rowCount R r ≤ (rowSeg n r 0 c.1).card := Finset.card_le_card hsub
      _ = c.1 := by rw [card_rowSeg r (by omega)]; omega
  have rowCount_R_le_B1 : ∀ (r : Fin 3) (k : Fin n), (1, k) ∈ B → rowCount R r ≤ k.1 := by
    intro r k hkB
    have hsub : R ∩ thinRectRow n r ⊆ rowSeg n r 0 k.1 := fun ⟨r', c'⟩ hy ↦ by
      obtain ⟨hyR, hyr⟩ := Finset.mem_inter.mp hy
      rw [mem_thinRectRow] at hyr; dsimp at hyr; subst r'
      exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Fin.lt_def.mp (prop2_R k hkB (r, c') hyR)⟩
    calc rowCount R r ≤ (rowSeg n r 0 k.1).card := Finset.card_le_card hsub
      _ = k.1 := by rw [card_rowSeg r (by omega)]; omega
  have r₁_le_all_B : ∀ v ∈ B, r₁ ≤ v.2.1 := by
    intro v hvB
    have hsub : R ∩ thinRectRow n 1 ⊆ rowSeg n 1 0 v.2.1 := fun ⟨r', c'⟩ hy ↦ by
      obtain ⟨hyR, hyr⟩ := Finset.mem_inter.mp hy
      rw [mem_thinRectRow] at hyr; dsimp at hyr; subst r'
      exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Fin.lt_def.mp (prop2_B c' hyR v hvB)⟩
    calc r₁ ≤ (rowSeg n 1 0 v.2.1).card := Finset.card_le_card hsub
      _ = v.2.1 := by rw [card_rowSeg 1 (by omega)]; omega
  have row_no_B_at_cnt : ∀ (r : Fin 3), 0 < rowCount R r →
      ∀ (c : Fin n), c.1 ≤ rowCount R r → (r, c) ∉ B := by
    intro r hpos c hle hcB
    have hcnt_le := rowCount_R_le_of_B r c hcB
    have hsub : R ∩ thinRectRow n r ⊆ rowSeg n r 0 c.1 := fun ⟨r', c'⟩ hy ↦ by
      obtain ⟨hyR, hyr⟩ := Finset.mem_inter.mp hy; rw [mem_thinRectRow] at hyr; dsimp at hyr
      subst r'
      exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Fin.lt_def.mp (prop1 r hyR hcB)⟩
    have heq : R ∩ thinRectRow n r = rowSeg n r 0 c.1 :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [card_rowSeg r (by omega), Nat.sub_zero]
        exact hle)
    have hc_pos : 0 < c.1 := by omega
    let c_pred : Fin n := ⟨c.1 - 1, by omega⟩
    have hpred_seg : (r, c_pred) ∈ rowSeg n r 0 c.1 :=
      mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp [c_pred]; omega⟩
    rw [← heq] at hpred_seg
    have hpred_mem : (r, c_pred) ∈ R := (Finset.mem_inter.mp hpred_seg).1
    exact hno_adj _ hpred_mem (r, c) hcB
      (rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp [c_pred]; omega)⟩))
  -- Key outer-box trap exclusion: for r ∈ {0, 2}, if rowCount R r < r₁ and c.1 = r₁, (r, c) ∉ B!
  have outer_no_B_at_r₁ : ∀ (r : Fin 3), (r = 0 ∨ r = 2) → rowCount R r < r₁ →
      ∀ (c : Fin n), c.1 = r₁ → (r, c) ∉ B := by
    intro r hr hcnt_lt c hc_eq hcB
    have hsub1 : R ∩ thinRectRow n 1 ⊆ rowSeg n 1 0 c.1 := fun ⟨r', c'⟩ hy ↦ by
      obtain ⟨hyR, hyr⟩ := Finset.mem_inter.mp hy; rw [mem_thinRectRow] at hyr; dsimp at hyr
      subst r'
      exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Fin.lt_def.mp (prop2_B c' hyR (r, c) hcB)⟩
    have heq1 : R ∩ thinRectRow n 1 = rowSeg n 1 0 c.1 :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [card_rowSeg 1 (by omega), hc_eq]; rfl)
    have hcard_lt : (R ∩ thinRectRow n r).card < (rowSeg n r 0 c.1).card := by
      rw [card_rowSeg r (by omega), hc_eq]; exact hcnt_lt
    obtain ⟨x, hx_seg, hx_not_R⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hxR_full : x ∉ R := fun h ↦
      hx_not_R (Finset.mem_inter.mpr ⟨h, mem_thinRectRow.mpr (mem_rowSeg.mp hx_seg).1⟩)
    have hxB_full : x ∉ B := fun h ↦ by
      have := r₁_le_all_B x h; have := (mem_rowSeg.mp hx_seg).2.2; omega
    have hxG : x ∈ G := by
      rcases mem_G_or_R_or_B x with hG1 | hR1 | hB1
      · exact hG1
      · exact (hxR_full hR1).elim
      · exact (hxB_full hB1).elim
    have hr₁_lt_n : r₁ < n := by rw [← hc_eq]; exact c.isLt
    exact card_trap_contradiction (P.2.connected_part hG) (P.2.card_part hG)
      (by rw [card_rowSeg r (by omega), hc_eq]; exact hr₁_lt_n) hxG hx_seg
      fun u _ huK v hvG huv ↦ by
        obtain ⟨hur, _, hult⟩ := mem_rowSeg.mp huK
        rw [rectGridGraph_adj_iff] at huv
        rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq', hr1 | hr1⟩
        · have hvr : v.1 = r := hr_eq.symm.trans hur
          by_cases hv_eq : v.2 = c
          · have hv_eq_rc : v = (r, c) := Prod.ext hvr hv_eq
            exact (Finset.disjoint_left.mp hdGB hvG (hv_eq_rc ▸ hcB)).elim
          · have : v.2.1 ≠ c.1 := Fin.val_ne_of_ne hv_eq
            exact mem_rowSeg.mpr ⟨hvr, Nat.zero_le _, by omega⟩
        · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hur, Nat.zero_le _, by omega⟩
        · rcases hr with rfl | rfl
          · have hv1 : v.1 = 1 := Fin.ext (by have : (u.1 : ℕ) = 0 := congrArg Fin.val hur; omega)
            have hv_seg : v ∈ rowSeg n 1 0 c.1 := mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, hc_eq' ▸ hult⟩
            rw [← heq1] at hv_seg
            exact (Finset.disjoint_left.mp hdGR hvG (Finset.mem_inter.mp hv_seg).1).elim
          · have : (u.1 : ℕ) = 2 := congrArg Fin.val hur; have := v.1.isLt; omega
        · rcases hr with rfl | rfl
          · have : (u.1 : ℕ) = 0 := congrArg Fin.val hur; omega
          · have hv1 : v.1 = 1 := Fin.ext (by have : (u.1 : ℕ) = 2 := congrArg Fin.val hur; omega)
            have hv_seg : v ∈ rowSeg n 1 0 c.1 := mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, hc_eq' ▸ hult⟩
            rw [← heq1] at hv_seg
            exact (Finset.disjoint_left.mp hdGR hvG (Finset.mem_inter.mp hv_seg).1).elim
  let R' := rowSeg n 0 0 r₀ ∪ rowSeg n 1 0 r₁ ∪ rowSeg n 2 0 r₂
  let G' := (R ∪ G) \ R'
  have hR'_sub : R' ⊆ R ∪ G := by
    intro ⟨r, c⟩ hx
    have hxB : (r, c) ∉ B := by
      simp only [R', Finset.mem_union, mem_rowSeg] at hx
      rcases hx with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩
      · exact fun hB ↦ Nat.not_le_of_gt hlt (rowCount_R_le_of_B 0 c hB)
      · exact fun hB ↦ Nat.not_le_of_gt hlt (rowCount_R_le_of_B 1 c hB)
      · exact fun hB ↦ Nat.not_le_of_gt hlt (rowCount_R_le_of_B 2 c hB)
    rcases mem_G_or_R_or_B (r, c) with hG1 | hR1 | hB1
    · exact Finset.mem_union_right _ hG1
    · exact Finset.mem_union_left _ hR1
    · exact (hxB hB1).elim
  have hR'_conn : ((rectGridGraph 3 n).induce (R' : Set _)).Connected :=
    connected_three_rowSegs hr₀_le hr₁_le hr₂_le (.inr (.inl hr₁_pos))
      (fun _ _ ↦ hr₁_pos) (fun h0 _ ↦ by omega) (fun _ h2 ↦ by omega)
  have hR'_left : IsLeftContiguous R' := by
    intro r c₁ c₂ hle hc₂
    have hle_val : c₁.1 ≤ c₂.1 := Fin.le_def.mp hle
    simp only [R', Finset.mem_union, mem_rowSeg] at hc₂ ⊢
    rcases hc₂ with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩
    · exact .inl (.inl ⟨rfl, Nat.zero_le _, by omega⟩)
    · exact .inl (.inr ⟨rfl, Nat.zero_le _, by omega⟩)
    · exact .inr ⟨rfl, Nat.zero_le _, by omega⟩
  have hR'_card : R'.card = n := by
    have hd01 : Disjoint (rowSeg n 0 0 r₀) (rowSeg n 1 0 r₁) := by
      rw [Finset.disjoint_left]; intro x h0 h1; rw [mem_rowSeg] at h0 h1
      exact absurd (h0.1.symm.trans h1.1) (by decide)
    have hd012 : Disjoint (rowSeg n 0 0 r₀ ∪ rowSeg n 1 0 r₁) (rowSeg n 2 0 r₂) := by
      rw [Finset.disjoint_left]; intro x h01 h2
      simp only [Finset.mem_union, mem_rowSeg] at h01 h2
      rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (h.symm.trans h2.1) (by decide)
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      card_rowSeg 0 hr₀_le, card_rowSeg 1 hr₁_le, card_rowSeg 2 hr₂_le]
    dsimp only [r₀, r₁, r₂] at hr_sum ⊢
    omega
  have hRG_card : (R ∪ G).card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdGR.symm, P.2.card_part hR_mem,
      P.2.card_part hG, two_mul]
  have hG'_card : G'.card = n := by
    rw [Finset.card_sdiff_of_subset hR'_sub, hRG_card, hR'_card]; omega
  have exists_R_ge_of_gap : ∀ (r : Fin 3), (G ∩ rowSeg n r 0 (rowCount R r)).Nonempty →
      ∃ cR : Fin n, rowCount R r ≤ cR.1 ∧ (r, cR) ∈ R := by
    intro r ⟨g, hg⟩
    obtain ⟨hgG, hg_seg⟩ := Finset.mem_inter.mp hg
    have hg_not_R : g ∉ R ∩ thinRectRow n r := fun h ↦
      Finset.disjoint_left.mp hdGR hgG (Finset.mem_inter.mp h).1
    have hnot_sub : ¬ R ∩ thinRectRow n r ⊆ rowSeg n r 0 (rowCount R r) := fun hsub ↦ by
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_rowSeg r (rowCount_le R r), Nat.sub_zero]; exact le_rfl)
      exact hg_not_R (heq ▸ hg_seg)
    obtain ⟨⟨r', cR⟩, hcR_mem, hcR_not_seg⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨hcR_R, hcR_row⟩ := Finset.mem_inter.mp hcR_mem
    rw [mem_thinRectRow] at hcR_row; dsimp at hcR_row; subst r'
    refine ⟨cR, ?_, hcR_R⟩
    by_contra hlt
    exact hcR_not_seg (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
  have hsub_G_sdiff : G \ R' ⊆ G' := Finset.sdiff_subset_sdiff Finset.subset_union_right le_rfl
  have step_right_to_G : ∀ (x : Fin 3 × Fin n) (hx : x ∈ G'),
      ∃ (y : Fin 3 × Fin n) (hy : y ∈ G \ R'),
      ((rectGridGraph 3 n).induce (G' : Set _)).Reachable ⟨x, hx⟩ ⟨y, hsub_G_sdiff hy⟩ := by
    rintro ⟨r, c⟩ hxG'
    obtain ⟨hxRG, hx_not_R'⟩ := Finset.mem_sdiff.mp hxG'
    have hc_ge : rowCount R r ≤ c.1 := by
      by_contra hlt
      apply hx_not_R'
      simp only [R', Finset.mem_union, mem_rowSeg]
      rcases fin3_tri r with rfl | rfl | rfl
      · exact .inl (.inl ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
      · exact .inl (.inr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
      · exact .inr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩
    suffices walk_right : ∀ (d : ℕ) (c₀ : Fin n), n - c₀.1 ≤ d →
        rowCount R r ≤ c₀.1 → (hc₀ : (r, c₀) ∈ G') →
        ∃ (y : Fin 3 × Fin n) (hy : y ∈ G \ R'),
          ((rectGridGraph 3 n).induce (G' : Set _)).Reachable
            ⟨(r, c₀), hc₀⟩ ⟨y, hsub_G_sdiff hy⟩ from
      walk_right (n - c.1) c le_rfl hc_ge hxG'
    intro d
    induction d with
    | zero => intro c₀ hd; exfalso; have := c₀.isLt; omega
    | succ d ih =>
      intro c₀ hd hc₀_ge hc₀G'
      obtain ⟨hc₀RG, hc₀_not_R'⟩ := Finset.mem_sdiff.mp hc₀G'
      rcases Finset.mem_union.mp hc₀RG with hc₀R | hc₀G
      · have hc₀_lt_k₀ : c₀ < k₀ := prop2_R k₀ hk₀B (r, c₀) hc₀R
        let c₁ : Fin n := ⟨c₀.1 + 1, by have := Fin.lt_def.mp hc₀_lt_k₀; have := k₀.isLt; omega⟩
        have hc₁_not_B : (r, c₁) ∉ B := fun hB ↦
          hno_adj (r, c₀) hc₀R (r, c₁) hB (rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl rfl⟩))
        have hc₁_RG : (r, c₁) ∈ R ∪ G := by
          rcases mem_G_or_R_or_B (r, c₁) with hG1 | hR1 | hB1
          · exact Finset.mem_union_right _ hG1
          · exact Finset.mem_union_left _ hR1
          · exact (hc₁_not_B hB1).elim
        have hc₁_not_R' : (r, c₁) ∉ R' := fun hR' ↦ by
          simp only [R', Finset.mem_union, mem_rowSeg] at hR'
          rcases hR' with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩ <;>
            (dsimp only [c₁, r₀, r₁, r₂] at hc₀_ge hlt; omega)
        have hc₁G' : (r, c₁) ∈ G' := Finset.mem_sdiff.mpr ⟨hc₁_RG, hc₁_not_R'⟩
        have hadj : ((rectGridGraph 3 n).induce (G' : Set _)).Adj ⟨(r, c₀), hc₀G'⟩
            ⟨(r, c₁), hc₁G'⟩ := rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl rfl⟩)
        obtain ⟨y, hy, hreach⟩ := ih c₁ (by dsimp [c₁]; omega) (by dsimp [c₁]; omega) hc₁G'
        exact ⟨y, hy, hadj.reachable.trans hreach⟩
      · exact ⟨(r, c₀), Finset.mem_sdiff.mpr ⟨hc₀G, hc₀_not_R'⟩, .rfl⟩
  -- Connected collar S ⊆ G' around R':
  let gap0 : Bool := (G ∩ rowSeg n 0 0 r₀).Nonempty
  let gap2 : Bool := (G ∩ rowSeg n 2 0 r₂).Nonempty
  let e₀ : ℕ := if gap0 then r₀ + 1 else r₀
  let e₂ : ℕ := if gap2 then r₂ + 1 else r₂
  let b₀ : ℕ := if r₀ < r₁ then r₁ + 1 else e₀
  let b₂ : ℕ := if r₂ < r₁ then r₁ + 1 else e₂
  let b₁ : ℕ := max e₀ (max (r₁ + 1) e₂)
  have hr₁_lt_n : r₁ < n := by have := rowCount_R_le_B1 1 k₀ hk₀B; have := k₀.isLt; omega
  have he₀_le : e₀ ≤ n := by
    dsimp only [e₀, gap0]; split_ifs with h
    · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 0 (by simpa using h)
      have := Fin.lt_def.mp (prop2_R k₀ hk₀B (0, cR) hcR_R)
      have := k₀.isLt; dsimp only [r₀]; omega
    · exact hr₀_le
  have he₂_le : e₂ ≤ n := by
    dsimp only [e₂, gap2]; split_ifs with h
    · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 2 (by simpa using h)
      have := Fin.lt_def.mp (prop2_R k₀ hk₀B (2, cR) hcR_R)
      have := k₀.isLt; dsimp only [r₂]; omega
    · exact hr₂_le
  have hb₀_le : b₀ ≤ n := by dsimp only [b₀]; split_ifs <;> omega
  have hb₂_le : b₂ ≤ n := by dsimp only [b₂]; split_ifs <;> omega
  have hb₁_le : b₁ ≤ n := by dsimp only [b₁]; omega
  let S := rowSeg n 0 r₀ b₀ ∪ rowSeg n 1 r₁ b₁ ∪ rowSeg n 2 r₂ b₂
  have hS_conn : ((rectGridGraph 3 n).induce (S : Set _)).Connected := by
    refine connected_three_rowSegs hb₀_le hb₁_le hb₂_le (.inr (.inl (by dsimp [b₁]; omega)))
      (fun _ _ ↦ by dsimp [b₁]; omega)
      (fun h0 _ ↦ by dsimp [b₀, b₁, e₀] at h0 ⊢; split_ifs at h0 ⊢ <;> omega)
      (fun _ h2 ↦ by dsimp [b₂, b₁, e₂] at h2 ⊢; split_ifs at h2 ⊢ <;> omega)
  have hS_sub : S ⊆ G' := by
    intro ⟨r, c⟩ hxS
    have hx_not_R' : (r, c) ∉ R' := by
      simp only [S, R', Finset.mem_union, mem_rowSeg] at hxS ⊢
      rcases hxS with (⟨rfl, hge, _⟩ | ⟨rfl, hge, _⟩) | ⟨rfl, hge, _⟩ <;> omega
    have hx_not_B : (r, c) ∉ B := by
      simp only [S, Finset.mem_union, mem_rowSeg] at hxS
      rcases hxS with (⟨rfl, hge, hlt⟩ | ⟨rfl, hge, hlt⟩) | ⟨rfl, hge, hlt⟩
      · dsimp only [b₀, e₀, gap0] at hlt
        split_ifs at hlt with hr01 hg0
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hc_lt | hc_eq
          · exact fun hB ↦ by have hle := r₁_le_all_B (0, c) hB; dsimp at hle; omega
          · exact outer_no_B_at_r₁ 0 (.inl rfl) hr01 c hc_eq
        · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 0 (by simpa using hg0)
          exact fun hB ↦ by
            have := Fin.lt_def.mp (prop1 0 hcR_R hB); dsimp only [r₀] at hlt; omega
        · omega
      · intro hcB
        have hc_ge_r₀ : r₀ ≤ c.1 := rowCount_R_le_B1 0 c hcB
        have hc_ge_r₂ : r₂ ≤ c.1 := rowCount_R_le_B1 2 c hcB
        have hc_ne_r₁ : c.1 ≠ r₁ := fun heq ↦ row_no_B_at_cnt 1 hr₁_pos c (by omega) hcB
        have hlt_max : c.1 < e₀ ∨ c.1 < r₁ + 1 ∨ c.1 < e₂ := by
          dsimp only [b₁] at hlt; omega
        rcases hlt_max with hlt0 | hlt1 | hlt2
        · dsimp only [e₀, gap0] at hlt0
          split_ifs at hlt0 with hg0
          · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 0 (by simpa using hg0)
            have hlt_c := Fin.lt_def.mp (prop2_R c hcB (0, cR) hcR_R)
            dsimp at hlt_c; dsimp only [r₀] at hlt0; omega
          · omega
        · omega
        · dsimp only [e₂, gap2] at hlt2
          split_ifs at hlt2 with hg2
          · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 2 (by simpa using hg2)
            have hlt_c := Fin.lt_def.mp (prop2_R c hcB (2, cR) hcR_R)
            dsimp at hlt_c; dsimp only [r₂] at hlt2; omega
          · omega
      · dsimp only [b₂, e₂, gap2] at hlt
        split_ifs at hlt with hr21 hg2
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hc_lt | hc_eq
          · exact fun hB ↦ by have hle := r₁_le_all_B (2, c) hB; dsimp at hle; omega
          · exact outer_no_B_at_r₁ 2 (.inr rfl) hr21 c hc_eq
        · obtain ⟨cR, hcR_ge, hcR_R⟩ := exists_R_ge_of_gap 2 (by simpa using hg2)
          exact fun hB ↦ by
            have := Fin.lt_def.mp (prop1 2 hcR_R hB); dsimp only [r₂] at hlt; omega
        · omega
    have hx_RG : (r, c) ∈ R ∪ G := by
      rcases mem_G_or_R_or_B (r, c) with hG1 | hR1 | hB1
      · exact Finset.mem_union_right _ hG1
      · exact Finset.mem_union_left _ hR1
      · exact (hx_not_B hB1).elim
    exact Finset.mem_sdiff.mpr ⟨hx_RG, hx_not_R'⟩
  have hbdry : ∀ u ∈ G, u ∉ R' → ∀ w ∈ G, w ∈ R' → (rectGridGraph 3 n).Adj u w → u ∈ S := by
    rintro ⟨ru, cu⟩ huG hu_not_R' ⟨rw, cw⟩ hwG hwR' hadj
    have hu_ge : rowCount R ru ≤ cu.1 := by
      by_contra hlt; apply hu_not_R'
      simp only [R', Finset.mem_union, mem_rowSeg]
      rcases fin3_tri ru with rfl | rfl | rfl
      · exact .inl (.inl ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
      · exact .inl (.inr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
      · exact .inr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩
    have hw_lt : cw.1 < rowCount R rw := by
      simp only [R', Finset.mem_union, mem_rowSeg] at hwR'
      rcases hwR' with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩ <;> exact hlt
    have hw_gap : (G ∩ rowSeg n rw 0 (rowCount R rw)).Nonempty :=
      ⟨(rw, cw), Finset.mem_inter.mpr ⟨hwG, mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hw_lt⟩⟩⟩
    rw [rectGridGraph_adj_iff] at hadj
    dsimp only at hadj
    simp only [S, Finset.mem_union, mem_rowSeg]
    rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr_step | hr_step⟩
    · subst hr_eq; omega
    · subst hr_eq
      have hcu_eq : cu.1 = rowCount R ru := by omega
      rcases fin3_tri ru with rfl | rfl | rfl
      · have hg0 : gap0 = true := by simpa [gap0, r₀] using hw_gap
        have he₀_eq : e₀ = r₀ + 1 := by dsimp only [e₀]; rw [hg0]; rfl
        exact .inl (.inl ⟨rfl, hu_ge, by
          dsimp only [b₀]; split_ifs <;> (dsimp only [r₀] at hcu_eq he₀_eq ⊢; omega)⟩)
      · exact .inl (.inr ⟨rfl, hu_ge, by dsimp only [b₁, r₁] at hcu_eq ⊢; omega⟩)
      · have hg2 : gap2 = true := by simpa [gap2, r₂] using hw_gap
        have he₂_eq : e₂ = r₂ + 1 := by dsimp only [e₂]; rw [hg2]; rfl
        exact .inr ⟨rfl, hu_ge, by
          dsimp only [b₂]; split_ifs <;> (dsimp only [r₂] at hcu_eq he₂_eq ⊢; omega)⟩
    · have hcu_eq : cu.1 = cw.1 := congrArg Fin.val hc_eq
      rcases fin3_tri ru with rfl | rfl | rfl
      · have hrw1 : rw = 1 := Fin.ext (by change 0 + 1 = rw.1 at hr_step; omega)
        subst hrw1
        have hlt1 : cu.1 < r₁ := by dsimp only [r₁]; omega
        exact .inl (.inl ⟨rfl, hu_ge, by dsimp only [b₀]; split_ifs <;> omega⟩)
      · have hrw2 : rw = 2 := Fin.ext (by change 1 + 1 = rw.1 at hr_step; omega)
        subst hrw2
        have hg2 : gap2 = true := by simpa [gap2, r₂] using hw_gap
        have he₂_eq : e₂ = r₂ + 1 := by dsimp only [e₂]; rw [hg2]; rfl
        have hlt2 : cu.1 < e₂ := by dsimp only [r₂] at hw_lt he₂_eq; omega
        exact .inl (.inr ⟨rfl, hu_ge, by dsimp only [b₁]; omega⟩)
      · exfalso; change 2 + 1 = rw.1 at hr_step; have := rw.isLt; omega
    · have hcu_eq : cu.1 = cw.1 := congrArg Fin.val hc_eq
      rcases fin3_tri ru with rfl | rfl | rfl
      · exfalso; change rw.1 + 1 = 0 at hr_step; omega
      · have hrw0 : rw = 0 := Fin.ext (by change rw.1 + 1 = 1 at hr_step; omega)
        subst hrw0
        have hg0 : gap0 = true := by simpa [gap0, r₀] using hw_gap
        have he₀_eq : e₀ = r₀ + 1 := by dsimp only [e₀]; rw [hg0]; rfl
        have hlt0 : cu.1 < e₀ := by dsimp only [r₀] at hw_lt he₀_eq; omega
        exact .inl (.inr ⟨rfl, hu_ge, by dsimp only [b₁]; omega⟩)
      · have hrw1 : rw = 1 := Fin.ext (by change rw.1 + 1 = 2 at hr_step; omega)
        subst hrw1
        have hlt1 : cu.1 < r₁ := by dsimp only [r₁]; omega
        exact .inr ⟨rfl, hu_ge, by dsimp only [b₂]; split_ifs <;> omega⟩
  have hG'conn : ((rectGridGraph 3 n).induce (G' : Set _)).Connected := by
    have hG'_nonempty : G'.Nonempty := Finset.card_pos.mp (by rw [hG'_card]; exact hn)
    obtain ⟨x₀, hx₀⟩ := hG'_nonempty
    obtain ⟨g₀, hg₀_mem, _⟩ := step_right_to_G x₀ hx₀
    have hg₀G' : g₀ ∈ G' := hsub_G_sdiff hg₀_mem
    refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨g₀, hg₀G'⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy_mem, hxy⟩ := step_right_to_G x hx
    obtain ⟨hg₀G, hg₀R'⟩ := Finset.mem_sdiff.mp hg₀_mem
    obtain ⟨hyG, hyR'⟩ := Finset.mem_sdiff.mp hy_mem
    have hyg₀ := reachable_sdiff_via_connected_collar (P.2.connected_part hG)
      hsub_G_sdiff hS_sub hS_conn hbdry hg₀G hg₀R' hyG hyR'
    exact hyg₀.trans hxy.symm
  have hparts_RGB : P.1.parts = {R, G, B} := by
    rw [hparts]
    ext X
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  have hdisj_R'G' : Disjoint R' G' := disjoint_sdiff_self_right
  have hunion_R'G' : R' ∪ G' = R ∪ G := Finset.union_sdiff_of_subset hR'_sub
  obtain ⟨Q, hQ_parts, hreach⟩ :=
    reachable_reCom_swap_thin_rectangle hn hparts_RGB hRG_conn hdisj_R'G' hunion_R'G'
      hR'_conn hG'conn hR'_card hG'_card
  have hR'_mem_Q : R' ∈ Q.1.parts := by rw [hQ_parts]; exact Finset.mem_insert_self _ _
  exact hreach.trans (reachable_horizontalRows_of_exists_isLeftContiguous hn hR'_mem_Q hR'_left)

/-! ### 2. Outer-Row Left-Contiguity and Case 2a Reduction -/

/-- If `R` is a connected set of size `n` in `rectGridGraph 3 n` (`n ≥ 1`) containing `(1, 0)`
whose complement `Finset.univ \ R` is connected, then `R ∩ row 0` and `R ∩ row 2` are
left-contiguous. -/
theorem outer_row_left_contiguous_of_compl_connected {n : ℕ} (hn : 1 ≤ n)
    {R : Finset (Fin 3 × Fin n)}
    (hR_conn : ((rectGridGraph 3 n).induce (R : Set _)).Connected)
    (hR_card : R.card = n) (h10 : (1, ⟨0, hn⟩) ∈ R)
    (hU_conn : ((rectGridGraph 3 n).induce ((Finset.univ \ R : Finset _) : Set _)).Connected) :
    ∀ r : Fin 3, (r = 0 ∨ r = 2) →
      ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (r, c₂) ∈ R → (r, c₁) ∈ R := by
  suffices row0_lem : ∀ {D : Finset (Fin 3 × Fin n)},
      ((rectGridGraph 3 n).induce (D : Set _)).Connected → D.card = n → (1, ⟨0, hn⟩) ∈ D →
      ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected →
      ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (0, c₂) ∈ D → (0, c₁) ∈ D by
    intro r hr c₁ c₂ hle hc₂
    rcases hr with rfl | rfl
    · exact row0_lem hR_conn hR_card h10 hU_conn hle hc₂
    · let Rf := R.map (rowFlipIso n).toEquiv.toEmbedding
      have hRf_10 : (1, ⟨0, hn⟩) ∈ Rf := Finset.mem_map.mpr
        ⟨(1, ⟨0, hn⟩), h10, Prod.ext (by decide : (1 : Fin 3).rev = 1) rfl⟩
      have h0_c₁ := row0_lem (rowFlipIso_induce_connected hR_conn)
        ((Finset.card_map _).trans hR_card) hRf_10 (rowFlipIso_compl_connected hU_conn) hle
        (Finset.mem_map.mpr ⟨(2, c₂), hc₂, Prod.ext (by decide : (2 : Fin 3).rev = 0) rfl⟩)
      obtain ⟨⟨r₀, c₀⟩, hr₀, heq⟩ := Finset.mem_map.mp h0_c₁
      have hinj : (rowFlipIso n) (r₀, c₀) = (rowFlipIso n) (2, c₁) :=
        heq.trans (Prod.ext (by decide : (2 : Fin 3).rev = 0) rfl).symm
      exact ((rowFlipIso n).injective hinj : (r₀, c₀) = (2, c₁)) ▸ hr₀
  intro D hD_conn hD_card hD_10 hU_conn c₁ c₂ hle hc₂
  by_contra hc₁_not
  let S_gt := (Finset.univ : Finset (Fin n)).filter fun x ↦ c₁ < x ∧ (0, x) ∈ D
  have hS_gt_ne : S_gt.Nonempty := ⟨c₂, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_ne hle (fun h ↦ hc₁_not (h ▸ hc₂)), hc₂⟩⟩
  let c := S_gt.min' hS_gt_ne
  have hc_mem := Finset.mem_filter.mp (Finset.min'_mem S_gt hS_gt_ne)
  have hc₁_lt_c : c₁ < c := hc_mem.2.1
  have hc_in_D : (0, c) ∈ D := hc_mem.2.2
  have hc_pos : 0 < c.1 := by have := Fin.lt_def.mp hc₁_lt_c; omega
  let cp : Fin n := ⟨c.1 - 1, by have := c.isLt; omega⟩
  have hcp_not_D : (0, cp) ∉ D := by
    by_cases h_eq : cp = c₁
    · exact h_eq ▸ hc₁_not
    · intro hcp_D
      have hcp_gt : c₁ < cp := Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hc₁_lt_c; have := Fin.val_ne_of_ne h_eq; dsimp [cp] at *; omega)
      have := Fin.le_def.mp (Finset.min'_le S_gt cp
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp_gt, hcp_D⟩))
      dsimp [cp] at this; omega
  let U := Finset.univ \ D
  have hU_card : U.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hD_card]
    omega
  have hcp_U : (0, cp) ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcp_not_D⟩
  have h_ex_d : ∃ d : Fin n, cp < d ∧ (1, d) ∈ D := by
    obtain ⟨p⟩ := hD_conn ⟨(0, c), hc_in_D⟩ ⟨(1, ⟨0, hn⟩), hD_10⟩
    exact walk_exit_outer_row_right (.inl rfl) hcp_not_D p
      ⟨rfl, Fin.lt_def.mpr (by dsimp [cp]; omega)⟩ (by simp)
  let R1_gt := (Finset.univ : Finset (Fin n)).filter fun x ↦ cp < x ∧ (1, x) ∈ D
  have hR1_ne : R1_gt.Nonempty := by
    obtain ⟨d, hd1, hd2⟩ := h_ex_d; exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩⟩
  let d := R1_gt.min' hR1_ne
  have hd_mem := Finset.mem_filter.mp (Finset.min'_mem R1_gt hR1_ne)
  have hcp_lt_d : cp < d := hd_mem.2.1
  have hd_in_D : (1, d) ∈ D := hd_mem.2.2
  have hno_R1_between : ∀ x : Fin n, cp < x → x < d → (1, x) ∉ D := fun x hx1 hx2 hxD ↦
    not_lt_of_ge (Finset.min'_le R1_gt x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hxD⟩)) hx2
  have hrow0_cd : ∀ x : Fin n, c ≤ x → x ≤ d → (0, x) ∈ D := by
    intro x hcx hxd; by_contra hx_not
    have hcx_lt : c < x := lt_of_le_of_ne hcx (fun h ↦ hx_not (h ▸ hc_in_D))
    obtain ⟨p⟩ := hD_conn ⟨(0, c), hc_in_D⟩ ⟨(1, ⟨0, hn⟩), hD_10⟩
    suffices exit_box : ∀ {u v : ↥(D : Set (Fin 3 × Fin n))}
        (_ : ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Walk u v),
        (u.1.1 = 0 ∧ cp < u.1.2 ∧ u.1.2 < x) → ¬ (v.1.1 = 0 ∧ cp < v.1.2 ∧ v.1.2 < x) → False from
      exit_box p ⟨rfl, Fin.lt_def.mpr (by dsimp [cp]; omega), hcx_lt⟩ (by simp)
    intro u v q; induction q with
    | nil => exact fun h1 h2 ↦ h2 h1
    | @cons u w _ huw _ ih =>
      intro hu hv
      by_cases hw : w.1.1 = 0 ∧ cp < w.1.2 ∧ w.1.2 < x
      · exact ih hw hv
      · have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
        rw [rectGridGraph_adj_iff] at hadj
        rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
        · have hw0 : w.1.1 = 0 := hr_eq.symm.trans hu.1
          by_cases hwx : w.1.2 = x
          · exact hx_not ((Prod.ext hw0 hwx : w.1 = (0, x)) ▸ w.2)
          · exact hw ⟨hw0, Fin.lt_def.mpr (by have := Fin.lt_def.mp hu.2.1; omega),
              Fin.lt_def.mpr (by have := Fin.lt_def.mp hu.2.2; have := Fin.val_ne_of_ne hwx; omega)⟩
        · have hw0 : w.1.1 = 0 := hr_eq.symm.trans hu.1
          by_cases hwcp : w.1.2 = cp
          · exact hcp_not_D ((Prod.ext hw0 hwcp : w.1 = (0, cp)) ▸ w.2)
          · exact hw ⟨hw0, Fin.lt_def.mpr (by
                have := Fin.lt_def.mp hu.2.1; have := Fin.val_ne_of_ne hwcp; omega),
              Fin.lt_def.mpr (by have := Fin.lt_def.mp hu.2.2; omega)⟩
        · have hw1 : w.1.1 = 1 := Fin.ext (by have : u.1.1.1 = 0 := congrArg Fin.val hu.1; omega)
          exact hno_R1_between w.1.2 (hc_eq ▸ hu.2.1) (lt_of_lt_of_le (hc_eq ▸ hu.2.2) hxd)
            (hw1 ▸ w.2)
        · have : u.1.1.1 = 0 := congrArg Fin.val hu.1; omega
  have hU_row2_ex : ∃ w : Fin n, (2, w) ∈ U := by
    by_contra hnone
    have hsub_erase : U ⊆ (thinRectRow n 0 ∪ thinRectRow n 1).erase (1, ⟨0, hn⟩) := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_sdiff.mp hx).2 (heq ▸ hD_10), by
        rcases x with ⟨r, k⟩; fin_cases r
        · exact Finset.mem_union_left _ (mem_thinRectRow.mpr rfl)
        · exact Finset.mem_union_right _ (mem_thinRectRow.mpr rfl)
        · exact (hnone ⟨k, hx⟩).elim⟩
    have hd01 : Disjoint (thinRectRow n 0) (thinRectRow n 1) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      rw [mem_thinRectRow] at h0 h1; exact absurd (h0.symm.trans h1) (by decide)
    have h10_mem : ((1 : Fin 3), ⟨0, hn⟩) ∈ thinRectRow n 0 ∪ thinRectRow n 1 :=
      Finset.mem_union_right _ (mem_thinRectRow.mpr rfl)
    have hle2 := Finset.card_le_card hsub_erase
    rw [Finset.card_erase_of_mem h10_mem,
      Finset.card_union_of_disjoint hd01, card_thinRectRow, card_thinRectRow, hU_card] at hle2
    omega
  obtain ⟨w_end, hw_end⟩ := hU_row2_ex
  obtain ⟨q_full⟩ := hU_conn ⟨(0, cp), hcp_U⟩ ⟨(2, w_end), hw_end⟩
  have ex_clean_path : ∃ (z : Fin n) (hz : (2, z) ∈ U)
      (q₀ : ((rectGridGraph 3 n).induce (U : Set _)).Walk ⟨(0, cp), hcp_U⟩ ⟨(2, z), hz⟩),
      ∀ u ∈ q₀.support.dropLast, u.1.1 ≠ 2 ∧ u.1.2 < d := by
    suffices gen : ∀ (m : ℕ) {u v : ↥(U : Set (Fin 3 × Fin n))}
        (q : ((rectGridGraph 3 n).induce (U : Set _)).Walk u v),
        q.length ≤ m → u.1.1 ≠ 2 → u.1.2 < d → v.1.1 = 2 →
        ∃ (z : Fin n) (hz : (2, z) ∈ U)
          (q₀ : ((rectGridGraph 3 n).induce (U : Set _)).Walk u ⟨(2, z), hz⟩),
          ∀ w ∈ q₀.support.dropLast, w.1.1 ≠ 2 ∧ w.1.2 < d from
      gen q_full.length q_full le_rfl (by decide : (0 : Fin 3) ≠ 2) hcp_lt_d rfl
    intro m; induction m with
    | zero =>
      intro u v q hlen hu2 _ hv2
      have h0 : q.length = 0 := Nat.eq_zero_of_le_zero hlen
      cases q with
      | nil => exact (hu2 hv2).elim
      | cons _ _ => simp at h0
    | succ m ih =>
      intro u v q hlen hu2 hu_lt hv2
      cases q with
      | nil => exact (hu2 hv2).elim
      | @cons _ w _ huw q' =>
        have hlen' : q'.length ≤ m := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        by_cases hw2 : w.1.1 = 2
        · have hw_eq : w = ⟨(2, w.1.2), (Prod.ext hw2 rfl : w.1 = (2, w.1.2)) ▸ w.2⟩ :=
            Subtype.ext (Prod.ext hw2 rfl)
          refine ⟨w.1.2, (Prod.ext hw2 rfl : w.1 = (2, w.1.2)) ▸ w.2,
            SimpleGraph.Walk.cons (hw_eq ▸ huw) .nil, fun x hx ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.dropLast_cons_cons, List.dropLast_singleton, List.mem_singleton] at hx
          subst hx; exact ⟨hu2, hu_lt⟩
        · have hw_lt : w.1.2 < d := by
            have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
            rw [rectGridGraph_adj_iff] at hadj
            rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, _⟩
            · have hw_le : w.1.2.1 ≤ d.1 := by have := Fin.lt_def.mp hu_lt; omega
              rcases lt_or_eq_of_le hw_le with hlt | heq
              · exact Fin.lt_def.mpr hlt
              · exfalso
                have hwd : w.1.2 = d := Fin.ext heq
                have hw_not_D : w.1 ∉ D := (Finset.mem_sdiff.mp w.2).2
                rcases (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) u.1.1 with hu0 | hu1 | hu2'
                · have hw0 : w.1.1 = 0 := hr_eq.symm.trans hu0
                  exact hw_not_D ((Prod.ext hw0 hwd : w.1 = (0, d)) ▸ hrow0_cd d
                    (Fin.le_def.mpr (by
                      have := Fin.lt_def.mp hcp_lt_d; dsimp [cp] at *; omega)) le_rfl)
                · exact hw_not_D ((Prod.ext (hr_eq.symm.trans hu1) hwd : w.1 = (1, d)) ▸ hd_in_D)
                · exact (hu2 hu2').elim
            · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hu_lt; omega)
            · exact hc_eq ▸ hu_lt
          obtain ⟨z, hzU, q₀', hq₀'⟩ := ih q' hlen' hw2 hw_lt hv2
          refine ⟨z, hzU, SimpleGraph.Walk.cons huw q₀', fun x hx ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons,
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q₀'), List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨hu2, hu_lt⟩
          · exact hq₀' x hx'
  obtain ⟨z, hzU, q₀, hq₀⟩ := ex_clean_path
  have ex_suffix : ∃ (x₀ : Fin n) (hx₀ : (0, x₀) ∈ U)
      (q₁ : ((rectGridGraph 3 n).induce (U : Set _)).Walk ⟨(0, x₀), hx₀⟩ ⟨(2, z), hzU⟩),
      x₀ < d ∧ ∀ w ∈ q₁.support.dropLast.tail, w.1.1 = 1 := by
    suffices suf : ∀ (k : ℕ) {u : ↥(U : Set (Fin 3 × Fin n))}
        (p : ((rectGridGraph 3 n).induce (U : Set _)).Walk u ⟨(2, z), hzU⟩),
        p.length = k → (∀ w ∈ p.support.dropLast, w.1.1 ≠ 2 ∧ w.1.2 < d) →
        (∃ w ∈ p.support.dropLast, w.1.1 = 0) →
        ∃ (x₀ : Fin n) (hx₀ : (0, x₀) ∈ U)
          (q₁ : ((rectGridGraph 3 n).induce (U : Set _)).Walk ⟨(0, x₀), hx₀⟩ ⟨(2, z), hzU⟩),
          x₀ < d ∧ ∀ w ∈ q₁.support.dropLast.tail, w.1.1 = 1 by
      refine suf q₀.length q₀ rfl hq₀ ⟨⟨(0, cp), hcp_U⟩, ?_, rfl⟩
      cases q₀ with
      | @cons _ _ _ _ q' =>
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
        exact List.mem_cons_self
    intro k; induction k with
    | zero =>
      intro u p hlen _ ⟨w, hw, _⟩
      cases p with
      | nil => simp [SimpleGraph.Walk.support_nil] at hw
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro u p hlen hp hex_all
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hab p' =>
        have hp'_ne : p'.support ≠ [] := SimpleGraph.Walk.support_ne_nil p'
        have hp'_prop : ∀ w ∈ p'.support.dropLast, w.1.1 ≠ 2 ∧ w.1.2 < d := fun w hw ↦
          hp w (by
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hp'_ne]
            exact List.mem_cons_of_mem _ hw)
        by_cases hex0 : ∃ w ∈ p'.support.dropLast, w.1.1 = 0
        · exact ih p' (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega) hp'_prop hex0
        · have ha0 : u.1.1 = 0 := by
            obtain ⟨w, hw, hw0⟩ := hex_all
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hp'_ne,
              List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact hw0
            · exact (hex0 ⟨w, hw', hw0⟩).elim
          have ha_drop := hp u (by
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hp'_ne]
            exact List.mem_cons_self)
          have ha_eq : u = ⟨(0, u.1.2), (Prod.ext ha0 rfl : u.1 = (0, u.1.2)) ▸ u.2⟩ :=
            Subtype.ext (Prod.ext ha0 rfl)
          refine ⟨u.1.2, (Prod.ext ha0 rfl : u.1 = (0, u.1.2)) ▸ u.2,
            SimpleGraph.Walk.cons (ha_eq ▸ hab) p', ha_drop.2, fun w hw ↦ ?_⟩
          have hw' : w ∈ p'.support.dropLast := by
            simpa [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hp'_ne] using hw
          have := (hp'_prop w hw').1
          have : w.1.1 ≠ 0 := fun h0 ↦ hex0 ⟨w, hw', h0⟩
          have := w.1.1.isLt
          exact Fin.ext (by omega)
  obtain ⟨x₀, hx₀U, q₁, hx₀_lt_d, hq₁_mid⟩ := ex_suffix
  have hrow1_between : ∀ m : Fin n, min x₀ z ≤ m → m ≤ max x₀ z → (1, m) ∈ U := by
    cases q₁ with
    | @cons _ b _ h₀b q₂ =>
      have hq₂_ne : q₂.support ≠ [] := SimpleGraph.Walk.support_ne_nil q₂
      have hb_row1 : b.1.1 = 1 := by
        apply hq₁_mid
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hq₂_ne, List.tail_cons]
        cases q₂ with
        | nil =>
          exfalso; have hadj : (rectGridGraph 3 n).Adj (0, x₀) (2, z) := h₀b
          rw [rectGridGraph_adj_iff] at hadj
          rcases hadj with ⟨h, _⟩ | ⟨_, h | h⟩
          · exact (by decide : (0 : Fin 3) ≠ 2) h
          · change (0 : ℕ) + 1 = 2 at h; omega
          · change (2 : ℕ) + 1 = 0 at h; omega
        | @cons _ c _ _ q₃ =>
          rw [SimpleGraph.Walk.support_cons,
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
          exact List.mem_cons_self
      have hb_col : b.1.2 = x₀ := by
        have hadj : (rectGridGraph 3 n).Adj (0, x₀) b.1 := h₀b
        rw [rectGridGraph_adj_iff] at hadj
        rcases hadj with ⟨h, _⟩ | ⟨hc, _⟩
        · exact ((by decide : (0 : Fin 3) ≠ 1) (h.trans hb_row1)).elim
        · exact hc.symm
      have hq₂_mid : ∀ w ∈ q₂.support.dropLast, w.1.1 = 1 := fun w hw ↦
        hq₁_mid w (by
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hq₂_ne, List.tail_cons]
          exact hw)
      suffices mid_lem : ∀ (k : ℕ) {u : ↥(U : Set (Fin 3 × Fin n))}
          (r : ((rectGridGraph 3 n).induce (U : Set _)).Walk u ⟨(2, z), hzU⟩),
          r.length = k → u.1.1 = 1 → (∀ w ∈ r.support.dropLast, w.1.1 = 1) →
          ∀ m : Fin n, min u.1.2 z ≤ m → m ≤ max u.1.2 z → (1, m) ∈ U from
        hb_col ▸ mid_lem q₂.length q₂ rfl hb_row1 hq₂_mid
      intro k; induction k with
      | zero =>
        intro u r hlen hu1 _ _ _ _
        cases r with
        | nil => exact ((by decide : (2 : Fin 3) ≠ 1) hu1).elim
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro u r hlen hu1 hr m hm1 hm2
        cases r with
        | nil => simp at hlen
        | @cons _ b' _ hab' r' =>
          have hr'_ne : r'.support ≠ [] := SimpleGraph.Walk.support_ne_nil r'
          have hr' : ∀ w ∈ r'.support.dropLast, w.1.1 = 1 := fun w hw ↦ hr w (by
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hr'_ne]
            exact List.mem_cons_of_mem _ hw)
          cases r' with
          | nil =>
            have hadj : (rectGridGraph 3 n).Adj u.1 (2, z) := hab'
            rw [rectGridGraph_adj_iff] at hadj
            rcases hadj with ⟨h, _⟩ | ⟨hc, _⟩
            · exact ((by decide : (1 : Fin 3) ≠ 2) (hu1.symm.trans h)).elim
            · have hmz : m = z :=
                le_antisymm (by simpa [hc] using hm2) (by simpa [hc] using hm1)
              exact (Prod.ext hu1 (hc.trans hmz.symm) : u.1 = (1, m)) ▸ u.2
          | @cons _ c' _ hbc' r'' =>
            have hb'1 : b'.1.1 = 1 := hr' b' (by
              rw [SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_self)
            by_cases hm_eq : m = u.1.2
            · exact (Prod.ext hu1 hm_eq.symm : u.1 = (1, m)) ▸ u.2
            · have hadj : (rectGridGraph 3 n).Adj u.1 b'.1 := hab'
              rw [rectGridGraph_adj_iff] at hadj
              rcases hadj with ⟨_, hc1⟩ | ⟨_, h1⟩
              · refine ih (SimpleGraph.Walk.cons hbc' r'')
                  (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega) hb'1 hr' m ?_ ?_
                · rw [min_le_iff] at hm1 ⊢
                  exact hm1.imp (fun h ↦ Fin.le_def.mpr (by
                    have := Fin.le_def.mp h; have := Fin.val_ne_of_ne hm_eq; omega)) id
                · rw [le_max_iff] at hm2 ⊢
                  exact hm2.imp (fun h ↦ Fin.le_def.mpr (by
                    have := Fin.le_def.mp h; have := Fin.val_ne_of_ne hm_eq; omega)) id
              · exfalso; have : u.1.1.1 = 1 := congrArg Fin.val hu1
                have : b'.1.1.1 = 1 := congrArg Fin.val hb'1; omega
  have hx₀_lt_c : x₀ < c := by
    by_contra hge
    exact (Finset.mem_sdiff.mp hx₀U).2 (hrow0_cd x₀ (le_of_not_gt hge) (le_of_lt hx₀_lt_d))
  have hmin_pos : 0 < (min x₀ z).1 := by
    by_contra h0
    have hm0 : min x₀ z = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have h10_U := hrow1_between ⟨0, hn⟩ (by rw [hm0])
      (Fin.le_def.mpr (Nat.zero_le (max x₀ z).1))
    exact (Finset.mem_sdiff.mp h10_U).2 hD_10
  let K : Finset (Fin 3 × Fin n) := Finset.univ.filter fun u ↦
    (u.1 = 0 ∧ u.2 < x₀) ∨ (u.1 = 1 ∧ u.2 < min x₀ z) ∨ (u.1 = 2 ∧ u.2 < z)
  have h10_K : (1, ⟨0, hn⟩) ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inl ⟨rfl, Fin.lt_def.mpr hmin_pos⟩)⟩
  have hc_not_K : (0, c) ∉ K := fun hcK ↦ by
    rcases (Finset.mem_filter.mp hcK).2 with ⟨_, hlt⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact not_lt_of_gt hx₀_lt_c hlt
    · exact (by decide : (0 : Fin 3) ≠ 1) h1
    · exact (by decide : (0 : Fin 3) ≠ 2) h2
  have hsub_K := subset_of_connected_no_exit hD_conn hD_10 h10_K fun u _ huK v hvD huv ↦ by
    have hv_not_U : v ∉ U := fun hU ↦ (Finset.mem_sdiff.mp hU).2 hvD
    have hu_cond := (Finset.mem_filter.mp huK).2
    rw [rectGridGraph_adj_iff] at huv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
    · rcases hu_cond with ⟨hu0, hlt⟩ | ⟨hu1, hlt⟩ | ⟨hu2, hlt⟩
      · refine .inl ⟨hr_eq.symm.trans hu0, lt_of_le_of_ne
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; omega)) fun heq ↦
          hv_not_U ((Prod.ext (hr_eq.symm.trans hu0) heq : v = (0, x₀)) ▸ hx₀U)⟩
      · refine .inr (.inl ⟨hr_eq.symm.trans hu1, lt_of_le_of_ne
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; omega)) fun heq ↦
          hv_not_U ((Prod.ext (hr_eq.symm.trans hu1) heq : v = (1, min x₀ z)) ▸
            hrow1_between (min x₀ z) le_rfl min_le_max)⟩)
      · refine .inr (.inr ⟨hr_eq.symm.trans hu2, lt_of_le_of_ne
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; omega)) fun heq ↦
          hv_not_U ((Prod.ext (hr_eq.symm.trans hu2) heq : v = (2, z)) ▸ hzU)⟩)
    · rcases hu_cond with ⟨hu0, hlt⟩ | ⟨hu1, hlt⟩ | ⟨hu2, hlt⟩
      · exact .inl ⟨hr_eq.symm.trans hu0, Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega)⟩
      · exact .inr (.inl ⟨hr_eq.symm.trans hu1,
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega)⟩)
      · exact .inr (.inr ⟨hr_eq.symm.trans hu2,
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega)⟩)
    · rcases hu_cond with ⟨hu0, hlt⟩ | ⟨hu1, hlt⟩ | ⟨hu2, hlt⟩
      · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 0 := congrArg Fin.val hu0; omega)
        refine .inr (.inl ⟨hv1, by
          by_contra hge
          exact hv_not_U ((Prod.ext hv1 rfl : v = (1, v.2)) ▸ hrow1_between v.2
            (le_of_not_gt hge) (le_trans (le_of_lt (hc_eq ▸ hlt)) (le_max_left _ _)))⟩)
      · have hv2 : v.1 = 2 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        exact .inr (.inr ⟨hv2, hc_eq ▸ lt_of_lt_of_le hlt (min_le_right _ _)⟩)
      · exfalso; have : u.1.1 = 2 := congrArg Fin.val hu2; have := v.1.isLt; omega
    · rcases hu_cond with ⟨hu0, _⟩ | ⟨hu1, hlt⟩ | ⟨hu2, hlt⟩
      · exfalso; have : u.1.1 = 0 := congrArg Fin.val hu0; omega
      · have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        exact .inl ⟨hv0, hc_eq ▸ lt_of_lt_of_le hlt (min_le_left _ _)⟩
      · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 2 := congrArg Fin.val hu2; omega)
        refine .inr (.inl ⟨hv1, by
          by_contra hge
          exact hv_not_U ((Prod.ext hv1 rfl : v = (1, v.2)) ▸ hrow1_between v.2
            (le_of_not_gt hge) (le_trans (le_of_lt (hc_eq ▸ hlt)) (le_max_right _ _)))⟩)
  exact hc_not_K (hsub_K hc_in_D)

/-- Case 2a reduction: when `R` is left-contiguous in rows `0` and `2`, has trailing row-`1` run
`[hb, hc]` with `(0, hb) ∈ R`, `(2, hb) ∉ R`, and `B` is disjoint from `rowSeg n 1 0 hb`, a single
ReCom move on `R ∪ G` reaches a districting with a left-contiguous district and hence
`horizontalRowDistricting n hn`. -/
theorem case2a_reach {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {R G B : Finset (Fin 3 × Fin n)}
    (hparts : P.1.parts = {R, G, B})
    (h10 : (1, ⟨0, hn⟩) ∈ R)
    (hR_0 : ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (0, c₂) ∈ R → (0, c₁) ∈ R)
    (hR_2 : ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (2, c₂) ∈ R → (2, c₁) ∈ R)
    (hb : ℕ) (hc : ℕ) (hb_ge : 2 ≤ hb) (hbc : hb ≤ hc) (hc_lt : hc < n)
    (hR_seg : rowSeg n 1 hb (hc + 1) ⊆ R)
    (hR_max : ∀ k : Fin n, (1, k) ∈ R → k.1 ≤ hc)
    (hR_bm1 : (1, ⟨hb - 1, by omega⟩) ∉ R)
    (h0b : (0, ⟨hb, by omega⟩) ∈ R)
    (h2b_not : (2, ⟨hb, by omega⟩) ∉ R)
    (hnoB : Disjoint B (rowSeg n 1 0 hb)) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  have hR_mem : R ∈ P.1.parts := by rw [hparts]; simp
  have hG_mem : G ∈ P.1.parts := by rw [hparts]; simp
  have hB_mem : B ∈ P.1.parts := by rw [hparts]; simp
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn P.2
  rw [hparts] at hcard3
  obtain ⟨hRG_ne, hRB_ne, hGB_ne⟩ := ne_of_card_triple_eq_three hcard3
  have hdRG : Disjoint R G := P.1.disjoint hR_mem hG_mem hRG_ne
  have hdRB : Disjoint R B := P.1.disjoint hR_mem hB_mem hRB_ne
  have hdGB : Disjoint G B := P.1.disjoint hG_mem hB_mem hGB_ne
  obtain ⟨huniv', mem_R_G_B⟩ := three_part_union_and_mem hparts
  have hR_card := P.2.card_part hR_mem
  have hG_card := P.2.card_part hG_mem
  have hB_card := P.2.card_part hB_mem
  let r₀ := rowCount R 0
  let r₁ := rowCount R 1
  let r₂ := rowCount R 2
  have hr₀_le : r₀ ≤ n := rowCount_le R 0
  have hr₁_le : r₁ ≤ n := rowCount_le R 1
  have hr₂_le : r₂ ≤ n := rowCount_le R 2
  have hr_sum : r₀ + r₁ + r₂ = n := (sum_rowCount R).trans hR_card
  have hR_row0_eq : R ∩ thinRectRow n 0 = rowSeg n 0 0 r₀ :=
    outer_row_inter_eq_rowSeg_of_left 0 hR_0
  have hR_row2_eq : R ∩ thinRectRow n 2 = rowSeg n 2 0 r₂ :=
    outer_row_inter_eq_rowSeg_of_left 2 hR_2
  have hr₀_ge : hb + 1 ≤ r₀ := by
    have hsub : rowSeg n 0 0 (hb + 1) ⊆ R ∩ thinRectRow n 0 := fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
      exact Finset.mem_inter.mpr
        ⟨hR_0 (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) h0b, mem_thinRectRow.mpr rfl⟩
    have := Finset.card_le_card hsub
    rw [card_rowSeg 0 (by omega), Nat.sub_zero] at this; exact this
  have hr₂_le_hb : r₂ ≤ hb := by
    by_contra hgt
    have hmem : ((2 : Fin 3), ⟨hb, by omega⟩) ∈ rowSeg n 2 0 r₂ :=
      mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩
    rw [← hR_row2_eq] at hmem
    exact h2b_not (Finset.mem_inter.mp hmem).1
  have hr₁_le_hc : r₁ ≤ hc := by
    have hsub : R ∩ thinRectRow n 1 ⊆
        (rowSeg n 1 0 (hc + 1)).erase (1, ⟨hb - 1, by omega⟩) := by
      intro ⟨r, c⟩ hy
      obtain ⟨hyR, hy1⟩ := Finset.mem_inter.mp hy
      rw [mem_thinRectRow] at hy1; dsimp at hy1; subst r
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_succ_of_le (hR_max c hyR)⟩⟩
      exact hR_bm1 (heq ▸ hyR)
    have hmem_bm1 : ((1 : Fin 3), ⟨hb - 1, by omega⟩) ∈ rowSeg n 1 0 (hc + 1) :=
      mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem_bm1, card_rowSeg 1 (by omega), Nat.sub_zero] at hle
    exact hle
  have h1b_R : ((1 : Fin 3), ⟨hb, by omega⟩) ∈ R :=
    hR_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
  have hr₁_pos : 0 < r₁ := Finset.card_pos.mpr ⟨((1 : Fin 3), ⟨hb, by omega⟩),
    Finset.mem_inter.mpr ⟨h1b_R, mem_thinRectRow.mpr rfl⟩⟩
  have h1bm1_G : ((1 : Fin 3), ⟨hb - 1, by omega⟩) ∈ G := by
    rcases mem_R_G_B (1, ⟨hb - 1, by omega⟩) with hR | hG | hB
    · exact (hR_bm1 hR).elim
    · exact hG
    · exact (Finset.disjoint_left.mp hnoB hB
        (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)).elim
  have hRG_conn : ((rectGridGraph 3 n).induce ((R ∪ G : Finset _) : Set _)).Connected :=
    connected_union_of_adj_between (P.2.connected_part hR_mem) (P.2.connected_part hG_mem)
      h1b_R h1bm1_G (rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inr (by dsimp; omega)⟩))
  have hnoB_c : Disjoint B (rowSeg n 1 0 (hc + 1)) := by
    rw [Finset.disjoint_left]; intro ⟨r, k⟩ hkB hkseg
    obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hkseg
    by_cases hk_lt : k.1 < hb
    · exact Finset.disjoint_left.mp hnoB hkB (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hk_lt⟩)
    · exact Finset.disjoint_left.mp hdRB
        (hR_seg (mem_rowSeg.mpr ⟨rfl, Nat.le_of_not_lt hk_lt, hlt⟩)) hkB
  let R' := rowSeg n 0 0 r₀ ∪ rowSeg n 1 0 r₁ ∪ rowSeg n 2 0 r₂
  let G' := (R ∪ G) \ R'
  have hR'_sub : R' ⊆ R ∪ G := by
    intro ⟨r, k⟩ hx
    simp only [R', Finset.mem_union, mem_rowSeg] at hx
    rcases hx with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩
    · have hk_seg : (0, k) ∈ rowSeg n 0 0 r₀ := mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩
      rw [← hR_row0_eq] at hk_seg
      exact Finset.mem_union_left _ (Finset.mem_inter.mp hk_seg).1
    · have hk_lt_hc1 : k.1 < hc + 1 := by omega
      have hkB : ((1 : Fin 3), k) ∉ B := fun hB ↦ Finset.disjoint_left.mp hnoB_c hB
        (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hk_lt_hc1⟩)
      rcases mem_R_G_B (1, k) with hR | hG | hB
      · exact Finset.mem_union_left _ hR
      · exact Finset.mem_union_right _ hG
      · exact (hkB hB).elim
    · have hk_seg : (2, k) ∈ rowSeg n 2 0 r₂ := mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩
      rw [← hR_row2_eq] at hk_seg
      exact Finset.mem_union_left _ (Finset.mem_inter.mp hk_seg).1
  have hR'_conn : ((rectGridGraph 3 n).induce (R' : Set _)).Connected :=
    connected_three_rowSegs hr₀_le hr₁_le hr₂_le (.inr (.inl hr₁_pos))
      (fun _ _ ↦ hr₁_pos) (fun h0 _ ↦ by omega) (fun _ h2 ↦ by omega)
  have hR'_left : IsLeftContiguous R' := by
    intro r c₁ c₂ hle hc₂
    have := Fin.le_def.mp hle
    simp only [R', Finset.mem_union, mem_rowSeg] at hc₂ ⊢
    rcases hc₂ with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩
    · exact .inl (.inl ⟨rfl, Nat.zero_le _, by omega⟩)
    · exact .inl (.inr ⟨rfl, Nat.zero_le _, by omega⟩)
    · exact .inr ⟨rfl, Nat.zero_le _, by omega⟩
  have hR'_card : R'.card = n := by
    rw [card_rowSeg_triple hr₀_le hr₁_le hr₂_le]
    dsimp only [r₀, r₁, r₂] at hr_sum ⊢; omega
  have hRG_card : (R ∪ G).card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdRG, hR_card, hG_card, two_mul]
  have hG'_card : G'.card = n := by
    rw [Finset.card_sdiff_of_subset hR'_sub, hRG_card, hR'_card]; omega
  have hsub_G_sdiff : G \ R' ⊆ G' := Finset.sdiff_subset_sdiff Finset.subset_union_right le_rfl
  have hrow1_sub_G' : rowSeg n 1 r₁ (hc + 1) ⊆ G' := by
    intro ⟨r, k⟩ hk; obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hk
    refine Finset.mem_sdiff.mpr ⟨?_, fun hR' ↦ ?_⟩
    · have hkB : ((1 : Fin 3), k) ∉ B := fun hB ↦ Finset.disjoint_left.mp hnoB_c hB
        (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩)
      rcases mem_R_G_B (1, k) with hR | hG | hB
      · exact Finset.mem_union_left _ hR
      · exact Finset.mem_union_right _ hG
      · exact (hkB hB).elim
    · simp only [R', Finset.mem_union, mem_rowSeg] at hR'
      rcases hR' with (⟨h, _⟩ | ⟨_, _, hlt'⟩) | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd hlt' (Nat.not_lt_of_ge hge)
      · exact absurd h (by decide)
  have hno_B_before_G_row2 : ∀ {x y : Fin n}, r₂ ≤ x.1 → x < y → y.1 ≤ hc →
      (2, y) ∈ G → (2, x) ∉ B := by
    intro x y hx_ge hxy hy_le hyG hxB
    exact card_trap_contradiction (P.2.connected_part hB_mem) hB_card
      (K := rowSeg n 2 r₂ y.1) (by rw [card_rowSeg 2 (by omega)]; omega)
      hxB (mem_rowSeg.mpr ⟨rfl, hx_ge, Fin.lt_def.mp hxy⟩)
      fun u _ huK v hvB huv ↦ by
        obtain ⟨hu2, hu_ge, hu_lt⟩ := mem_rowSeg.mp huK
        rw [rectGridGraph_adj_iff] at huv
        rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
        · have hv2 : v.1 = 2 := hr_eq.symm.trans hu2
          by_cases hvy : v.2 = y
          · exact (Finset.disjoint_left.mp hdGB hyG ((Prod.ext hv2 hvy : v = (2, y)) ▸ hvB)).elim
          · have : u.2.1 + 1 = v.2.1 := hc1
            have : v.2.1 ≠ y.1 := Fin.val_ne_of_ne hvy
            exact mem_rowSeg.mpr ⟨hv2, by omega, by omega⟩
        · have hv2 : v.1 = 2 := hr_eq.symm.trans hu2
          refine mem_rowSeg.mpr ⟨hv2, ?_, by omega⟩
          by_contra hv_lt
          have hv_seg : v ∈ rowSeg n 2 0 r₂ := mem_rowSeg.mpr ⟨hv2, Nat.zero_le _, by omega⟩
          rw [← hR_row2_eq] at hv_seg
          exact Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hv_seg).1 hvB
        · exfalso; have : u.1.1 = 2 := congrArg Fin.val hu2; have := v.1.isLt; omega
        · exfalso
          have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 2 := congrArg Fin.val hu2; omega)
          exact Finset.disjoint_left.mp hnoB_c hvB
            (mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, by have := hc_eq ▸ hu_lt; omega⟩)
  have hG'conn : ((rectGridGraph 3 n).induce (G' : Set _)).Connected := by
    have hR_sdiff_sub : R \ R' ⊆ rowSeg n 1 r₁ (hc + 1) := by
      intro ⟨r, k⟩ hk; obtain ⟨hkR, hk_not_R'⟩ := Finset.mem_sdiff.mp hk
      fin_cases r
      · exfalso; apply hk_not_R'
        have hk_seg : ((0 : Fin 3), k) ∈ R ∩ thinRectRow n 0 :=
          Finset.mem_inter.mpr ⟨hkR, mem_thinRectRow.mpr rfl⟩
        rw [hR_row0_eq] at hk_seg
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hk_seg)
      · refine mem_rowSeg.mpr ⟨rfl, ?_, Nat.lt_succ_of_le (hR_max k hkR)⟩
        by_contra hlt; apply hk_not_R'
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩))
      · exfalso; apply hk_not_R'
        have hk_seg : ((2 : Fin 3), k) ∈ R ∩ thinRectRow n 2 :=
          Finset.mem_inter.mpr ⟨hkR, mem_thinRectRow.mpr rfl⟩
        rw [hR_row2_eq] at hk_seg
        exact Finset.mem_union_right _ hk_seg
    have hG_inter_R' : ∀ w ∈ G, w ∈ R' → w.1 = 1 ∧ w.2.1 < min r₁ hb := by
      intro ⟨r, k⟩ hwG hwR'
      simp only [R', Finset.mem_union, mem_rowSeg] at hwR'
      rcases hwR' with (⟨rfl, _, hlt⟩ | ⟨rfl, _, hlt⟩) | ⟨rfl, _, hlt⟩
      · have hk_seg : ((0 : Fin 3), k) ∈ rowSeg n 0 0 r₀ := mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩
        rw [← hR_row0_eq] at hk_seg
        exact (Finset.disjoint_left.mp hdRG (Finset.mem_inter.mp hk_seg).1 hwG).elim
      · refine ⟨rfl, lt_min hlt ?_⟩
        by_contra hge
        have hlt_hc1 : k.1 < hc + 1 := by omega
        have hkR := hR_seg (mem_rowSeg.mpr ⟨rfl, Nat.le_of_not_lt hge, hlt_hc1⟩)
        exact Finset.disjoint_left.mp hdRG hkR hwG
      · have hk_seg : ((2 : Fin 3), k) ∈ rowSeg n 2 0 r₂ := mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩
        rw [← hR_row2_eq] at hk_seg
        exact (Finset.disjoint_left.mp hdRG (Finset.mem_inter.mp hk_seg).1 hwG).elim
    suffices collar_ex : ∃ (x₂ : ℕ), x₂ ≤ hc + 1 ∧ r₂ ≤ x₂ ∧ rowSeg n 2 r₂ x₂ ⊆ G ∧
        (r₁ < hc + 1 ∧ (r₂ < x₂ → max r₁ r₂ < min (hc + 1) x₂)) ∧
        (∃ g₀ : Fin 3 × Fin n, g₀ ∈ G ∧ g₀ ∉ R' ∧
          g₀ ∈ rowSeg n 1 r₁ (hc + 1) ∪ rowSeg n 2 r₂ x₂) ∧
        (∀ u ∈ G, u ∉ R' → ∀ w ∈ G, w ∈ R' → (rectGridGraph 3 n).Adj u w →
          u ∈ rowSeg n 1 r₁ (hc + 1) ∪ rowSeg n 2 r₂ x₂) by
      obtain ⟨x₂, _, _, hx₂_G, ⟨h1_ne, hov12⟩, ⟨g₀, hg₀G, hg₀_not_R', hg₀S⟩, hbdry_S⟩ := collar_ex
      let S := rowSeg n 1 r₁ (hc + 1) ∪ rowSeg n 2 r₂ x₂
      have hS_sub : S ⊆ G' := by
        intro x hxS
        rcases Finset.mem_union.mp hxS with hx1 | hx2
        · exact hrow1_sub_G' hx1
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hx₂_G hx2), fun hxR' ↦ ?_⟩
          obtain ⟨hr2, _, hlt⟩ := mem_rowSeg.mp hx2
          simp only [R', Finset.mem_union, mem_rowSeg] at hxR'
          rcases hxR' with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, _, hlt2⟩
          · exact absurd (hr2.symm.trans h) (by decide)
          · exact absurd (hr2.symm.trans h) (by decide)
          · omega
      have hS_conn : ((rectGridGraph 3 n).induce (S : Set _)).Connected := by
        have := connected_three_rowSegs (n := n) (a₀ := 0) (b₀ := 0)
          (a₁ := r₁) (b₁ := hc + 1) (a₂ := r₂) (b₂ := x₂)
          (Nat.zero_le _) (by omega) (by omega) (.inr (.inl h1_ne))
          (fun h0 _ ↦ by omega) (fun h0 _ ↦ by omega) (fun _ h2 ↦ hov12 h2)
        have hS_eq : rowSeg n 0 0 0 ∪ rowSeg n 1 r₁ (hc + 1) ∪ rowSeg n 2 r₂ x₂ = S := by
          have he : rowSeg n 0 0 0 = ∅ := by ext u; simp [mem_rowSeg]
          rw [he, Finset.empty_union]
        rwa [← hS_eq]
      let inclSG' : (rectGridGraph 3 n).induce (S : Set _) →g
          (rectGridGraph 3 n).induce (G' : Set _) :=
        ⟨fun u ↦ ⟨u.1, hS_sub u.2⟩, fun huv ↦ huv⟩
      refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨g₀, hS_sub hg₀S⟩, ?_⟩
      rintro ⟨x, hxG'⟩
      obtain ⟨hxRG, hx_not_R'⟩ := Finset.mem_sdiff.mp hxG'
      rcases Finset.mem_union.mp hxRG with hxR | hxG
      · have hxS : x ∈ S :=
          Finset.mem_union_left _ (hR_sdiff_sub (Finset.mem_sdiff.mpr ⟨hxR, hx_not_R'⟩))
        obtain ⟨q⟩ := hS_conn ⟨g₀, hg₀S⟩ ⟨x, hxS⟩
        exact ⟨q.map inclSG'⟩
      · exact (reachable_sdiff_via_connected_collar (P.2.connected_part hG_mem)
          hsub_G_sdiff hS_sub hS_conn hbdry_S hxG hx_not_R' hg₀G hg₀_not_R').symm
    have bdry_of_row2_ub : ∀ (x₂ : ℕ),
        (∀ k : Fin n, r₂ ≤ k.1 → k.1 < min r₁ hb → (2, k) ∈ G → k.1 < x₂) →
        ∀ u ∈ G, u ∉ R' → ∀ w ∈ G, w ∈ R' → (rectGridGraph 3 n).Adj u w →
          u ∈ rowSeg n 1 r₁ (hc + 1) ∪ rowSeg n 2 r₂ x₂ := by
      intro x₂ hx₂_ub u huG hu_not_R' w hwG hwR' hadj
      obtain ⟨hw1, hw_lt⟩ := hG_inter_R' w hwG hwR'
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
      · have hu1 : u.1 = 1 := hr_eq.trans hw1
        exfalso; apply hu_not_R'
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_rowSeg.mpr ⟨hu1, Nat.zero_le _, by omega⟩))
      · have hu1 : u.1 = 1 := hr_eq.trans hw1
        exact Finset.mem_union_left _ (mem_rowSeg.mpr ⟨hu1, by
          by_contra hlt; apply hu_not_R'
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_rowSeg.mpr ⟨hu1, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)),
          by have := lt_of_lt_of_le hw_lt (min_le_left _ _); omega⟩)
      · exfalso
        have hu0 : u.1 = 0 := Fin.ext (by have : w.1.1 = 1 := congrArg Fin.val hw1; omega)
        have hlt_hb : u.2.1 < hb := hc_eq.symm ▸ lt_of_lt_of_le hw_lt (min_le_right _ _)
        have hseg0 : u ∈ rowSeg n 0 0 r₀ := mem_rowSeg.mpr ⟨hu0, Nat.zero_le _, by omega⟩
        rw [← hR_row0_eq] at hseg0
        exact Finset.disjoint_left.mp hdRG (Finset.mem_inter.mp hseg0).1 huG
      · have hu2 : u.1 = 2 := Fin.ext (by have : w.1.1 = 1 := congrArg Fin.val hw1; omega)
        have hu_ge : r₂ ≤ u.2.1 := by
          by_contra hlt; apply hu_not_R'
          exact Finset.mem_union_right _
            (mem_rowSeg.mpr ⟨hu2, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)
        exact Finset.mem_union_right _ (mem_rowSeg.mpr ⟨hu2, hu_ge,
          hx₂_ub u.2 hu_ge (hc_eq.symm ▸ hw_lt) ((Prod.ext hu2 rfl : u = (2, u.2)) ▸ huG)⟩)
    by_cases h2c_G : ((2 : Fin 3), ⟨hc, hc_lt⟩) ∈ G
    · refine ⟨hc + 1, le_rfl, by omega, ?_, ⟨by omega, fun _ ↦ by omega⟩, ?_, ?_⟩
      · intro ⟨r, k⟩ hk; obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hk
        have hlt_val : k.1 < hc + 1 := hlt
        rcases mem_R_G_B (2, k) with hR | hG | hB
        · exfalso
          have hk_seg := Finset.mem_inter.mpr ⟨hR, mem_thinRectRow.mpr rfl⟩
          rw [hR_row2_eq] at hk_seg
          exact absurd (mem_rowSeg.mp hk_seg).2.2 (by omega)
        · exact hG
        · exfalso
          by_cases hkc : k.1 = hc
          · exact Finset.disjoint_left.mp hdGB h2c_G ((Fin.ext hkc : k = ⟨hc, hc_lt⟩) ▸ hB)
          · exact hno_B_before_G_row2 hge
              (Fin.lt_def.mpr (by dsimp; omega)) le_rfl h2c_G hB
      · refine ⟨((2 : Fin 3), ⟨hc, hc_lt⟩), h2c_G, fun hR' ↦ ?_, Finset.mem_union_right _
            (mem_rowSeg.mpr ⟨rfl, hr₂_le_hb.trans hbc, by dsimp; omega⟩)⟩
        simp only [R', Finset.mem_union, mem_rowSeg] at hR'
        rcases hR' with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, _, hlt⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · have hlt_val : hc < r₂ := hlt; omega
      · exact bdry_of_row2_ub (hc + 1) fun k _ hk_lt _ ↦ by
          have := lt_of_lt_of_le hk_lt (min_le_left _ _); omega
    · have h2c_B : ((2 : Fin 3), ⟨hc, hc_lt⟩) ∈ B := by
        rcases mem_R_G_B ((2 : Fin 3), ⟨hc, hc_lt⟩) with hR | hG | hB
        · exfalso
          have hk_seg := Finset.mem_inter.mpr ⟨hR, mem_thinRectRow.mpr rfl⟩
          rw [hR_row2_eq] at hk_seg
          exact absurd (mem_rowSeg.mp hk_seg).2.2 (by dsimp; omega)
        · exact (h2c_G hG).elim
        · exact hB
      have hG_trap : G ⊆ (Finset.univ : Finset (Fin 3 × Fin n)).filter fun u ↦
          u.2.1 < hc ∧ (u.1 = 1 ∨ u.1 = 2) := by
        refine subset_of_connected_no_exit (P.2.connected_part hG_mem) h1bm1_G
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, .inl rfl⟩)
          fun u huG huK v hvG huv ↦ ?_
        obtain ⟨huc, hu12⟩ := (Finset.mem_filter.mp huK).2
        have hv_not_R : v ∉ R := Finset.disjoint_left.mp hdRG.symm hvG
        have hv_not_B : v ∉ B := Finset.disjoint_left.mp hdGB hvG
        rw [rectGridGraph_adj_iff] at huv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
        · have hvr : v.1 = u.1 := hr_eq.symm
          by_cases hvc : v.2.1 = hc
          · rcases hu12 with hu1 | hu2
            · have hv_eq : v = (1, ⟨hc, hc_lt⟩) := Prod.ext (hvr.trans hu1) (Fin.ext hvc)
              exact (hv_not_R (hv_eq ▸ hR_seg (mem_rowSeg.mpr ⟨rfl, hbc, by dsimp; omega⟩))).elim
            · exact (hv_not_B ((Prod.ext (hvr.trans hu2) (Fin.ext hvc) :
                v = (2, ⟨hc, hc_lt⟩)) ▸ h2c_B)).elim
          · exact ⟨by omega, hvr ▸ hu12⟩
        · exact ⟨by omega, hr_eq.symm ▸ hu12⟩
        · rcases hu12 with hu1 | hu2
          · exact ⟨hc_eq ▸ huc, .inr (Fin.ext (by
              have : u.1.1 = 1 := congrArg Fin.val hu1; omega))⟩
          · exfalso; have : u.1.1 = 2 := congrArg Fin.val hu2; have := v.1.isLt; omega
        · rcases hu12 with hu1 | hu2
          · exfalso
            have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
            have hu_lt_hb : u.2.1 < hb := by
              by_contra hge
              exact Finset.disjoint_left.mp hdRG
                (hR_seg (mem_rowSeg.mpr ⟨hu1, Nat.le_of_not_lt hge, by omega⟩)) huG
            have hvc : v.2.1 < r₀ := by
              have hvu : v.2.1 = u.2.1 := congrArg Fin.val hc_eq.symm
              omega
            have hv_seg : v ∈ rowSeg n 0 0 r₀ := mem_rowSeg.mpr ⟨hv0, Nat.zero_le _, hvc⟩
            rw [← hR_row0_eq] at hv_seg
            exact hv_not_R (Finset.mem_inter.mp hv_seg).1
          · exact ⟨hc_eq ▸ huc, .inl (Fin.ext (by
              have : u.1.1 = 2 := congrArg Fin.val hu2; omega))⟩
      have hG_row0_empty : (G ∩ thinRectRow n 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hxG, hx0⟩ := Finset.mem_inter.mp hx
        have := (Finset.mem_filter.mp (hG_trap hxG)).2.2
        rw [mem_thinRectRow] at hx0
        rcases this with h | h <;> exact absurd (hx0.symm.trans h) (by decide)
      let B2 := (Finset.univ : Finset (Fin n)).filter fun k ↦ r₂ ≤ k.1 ∧ k.1 ≤ hc ∧ (2, k) ∈ B
      have hB2_ne : B2.Nonempty :=
        ⟨⟨hc, hc_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂_le_hb.trans hbc, le_rfl, h2c_B⟩⟩
      let x₂_fin := B2.min' hB2_ne
      let x₂ : ℕ := x₂_fin.1
      have hx₂_mem := Finset.mem_filter.mp (B2.min'_mem hB2_ne)
      have hr₂_le_x₂ : r₂ ≤ x₂ := hx₂_mem.2.1
      have hx₂_le_hc : x₂ ≤ hc := hx₂_mem.2.2.1
      have hx₂_B : (2, x₂_fin) ∈ B := hx₂_mem.2.2.2
      have hseg2_G : rowSeg n 2 r₂ x₂ ⊆ G := by
        intro ⟨r, k⟩ hk; obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hk
        rcases mem_R_G_B (2, k) with hR | hG | hB
        · exfalso
          have hk_seg := Finset.mem_inter.mpr ⟨hR, mem_thinRectRow.mpr rfl⟩
          rw [hR_row2_eq] at hk_seg; exact absurd (mem_rowSeg.mp hk_seg).2.2 (by omega)
        · exact hG
        · exfalso
          have hle := B2.min'_le k (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hge, by dsimp only [x₂] at hlt; omega, hB⟩)
          have : x₂_fin.1 ≤ k.1 := Fin.le_def.mp hle
          dsimp only [x₂] at hlt; omega
      have hG_row2_sub : G ∩ thinRectRow n 2 ⊆ rowSeg n 2 r₂ x₂ := by
        intro ⟨r, k⟩ hk; obtain ⟨hkG, hk2⟩ := Finset.mem_inter.mp hk
        rw [mem_thinRectRow] at hk2; dsimp at hk2; subst r
        have hk_hc := (Finset.mem_filter.mp (hG_trap hkG)).2.1
        have hk_ge : r₂ ≤ k.1 := by
          by_contra hlt
          have hseg : ((2 : Fin 3), k) ∈ rowSeg n 2 0 r₂ :=
            mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩
          rw [← hR_row2_eq] at hseg
          exact Finset.disjoint_left.mp hdRG (Finset.mem_inter.mp hseg).1 hkG
        have hk_lt : k.1 < x₂ := by
          by_contra hge
          rcases lt_or_eq_of_le (Nat.le_of_not_gt hge) with hgt | heq
          · exact hno_B_before_G_row2 hr₂_le_x₂ (Fin.lt_def.mpr hgt)
              (by dsimp only at hk_hc; omega) hkG hx₂_B
          · exact Finset.disjoint_left.mp hdGB hkG
              ((Fin.ext heq.symm : k = x₂_fin) ▸ hx₂_B)
        exact mem_rowSeg.mpr ⟨rfl, hk_ge, hk_lt⟩
      have hG_row1_le : (G ∩ thinRectRow n 1).card + r₁ ≤ hc + 1 := by
        have hdisj : Disjoint (G ∩ thinRectRow n 1) (R ∩ thinRectRow n 1) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left hdRG.symm)
        have hunion_sub : (G ∩ thinRectRow n 1) ∪ (R ∩ thinRectRow n 1) ⊆
            rowSeg n 1 0 (hc + 1) := by
          intro ⟨r, k⟩ hk
          rcases Finset.mem_union.mp hk with hG1 | hR1
          · obtain ⟨hkG, hk1⟩ := Finset.mem_inter.mp hG1; rw [mem_thinRectRow] at hk1
            have hr1 : r = 1 := hk1; subst hr1
            exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _,
              Nat.lt_succ_of_le (le_of_lt (Finset.mem_filter.mp (hG_trap hkG)).2.1)⟩
          · obtain ⟨hkR, hk1⟩ := Finset.mem_inter.mp hR1; rw [mem_thinRectRow] at hk1
            have hr1 : r = 1 := hk1; subst hr1
            exact mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_succ_of_le (hR_max k hkR)⟩
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, card_rowSeg 1 (by omega), Nat.sub_zero] at hle
        exact hle
      have hr₁_ge : 1 + (hc + 1 - hb) ≤ r₁ := by
        have hsub : insert ((1 : Fin 3), ⟨0, hn⟩) (rowSeg n 1 hb (hc + 1)) ⊆
            R ∩ thinRectRow n 1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_seg
          · exact Finset.mem_inter.mpr ⟨h10, mem_thinRectRow.mpr rfl⟩
          · exact Finset.mem_inter.mpr ⟨hR_seg hx_seg, mem_thinRectRow.mpr (mem_rowSeg.mp hx_seg).1⟩
        have hnot : ((1 : Fin 3), ⟨0, hn⟩) ∉ rowSeg n 1 hb (hc + 1) := by
          intro h; obtain ⟨_, hge, _⟩ := mem_rowSeg.mp h; dsimp at hge; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, card_rowSeg 1 (by omega), ← rowCount_eq] at hle
        dsimp only [r₁]; omega
      have hG_sum : (G ∩ thinRectRow n 0).card + (G ∩ thinRectRow n 1).card +
          (G ∩ thinRectRow n 2).card = n := (sum_rowCount G).trans hG_card
      have hG_row2_le : (G ∩ thinRectRow n 2).card ≤ x₂ - r₂ := by
        have hle := Finset.card_le_card hG_row2_sub
        rw [card_rowSeg 2 (by omega)] at hle; exact hle
      have hr₁_lt_x₂ : r₁ < x₂ := by
        dsimp only [r₀, r₁, r₂] at hr_sum ⊢; omega
      have hr₂_lt_x₂ : r₂ < x₂ := by omega
      refine ⟨x₂, by omega, hr₂_le_x₂, hseg2_G, ⟨by omega, fun _ ↦ by omega⟩, ?_, ?_⟩
      · refine ⟨((2 : Fin 3), ⟨r₂, by omega⟩), hseg2_G (mem_rowSeg.mpr ⟨rfl, le_rfl, hr₂_lt_x₂⟩),
          fun hR' ↦ ?_, Finset.mem_union_right _ (mem_rowSeg.mpr ⟨rfl, le_rfl, hr₂_lt_x₂⟩)⟩
        simp only [R', Finset.mem_union, mem_rowSeg] at hR'
        rcases hR' with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, _, hlt⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
      · exact bdry_of_row2_ub x₂ fun k _ _ hkG ↦ (mem_rowSeg.mp
          (hG_row2_sub (Finset.mem_inter.mpr ⟨hkG, mem_thinRectRow.mpr rfl⟩))).2.2
  have hdisj_R'G' : Disjoint R' G' := disjoint_sdiff_self_right
  have hunion_R'G' : R' ∪ G' = R ∪ G := Finset.union_sdiff_of_subset hR'_sub
  obtain ⟨Q, hQ_parts, hreach⟩ :=
    reachable_reCom_swap_thin_rectangle hn hparts hRG_conn hdisj_R'G' hunion_R'G'
      hR'_conn hG'conn hR'_card hG'_card
  have hR'_mem_Q : R' ∈ Q.1.parts := by rw [hQ_parts]; exact Finset.mem_insert_self _ _
  exact hreach.trans (reachable_horizontalRows_of_exists_isLeftContiguous hn hR'_mem_Q hR'_left)

end Papers.arxiv_2606_10152

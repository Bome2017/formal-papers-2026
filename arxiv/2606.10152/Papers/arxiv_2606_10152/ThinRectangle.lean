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

public import Papers.arxiv_2606_10152.ThinRectangleCase1

/-!
# Connectivity of the ReCom Metagraph on `3 × n` Thin Rectangles

This module completes Section 4 (`\label{sec:thin_rectangle}`, Theorem
`\label{thm:3_by_n_rectangle}`, `Connectivity_full_revision.tex:880-1021`) of
`arXiv:2606.10152v2`, proving that for every `n : ℕ`, the ReCom metagraph
`(Combinatorics.Grid.rectGridGraph 3 n).reComMetagraph Finset.univ n` is connected
(`connected_reComMetagraph_thin_rectangle`):

1. **Stage 3 — Case 2: Every District Leaves a Connected Complement
   (`Connectivity_full_revision.tex:970-1021`,
   `reachable_horizontalRows_of_forall_compl_connected`)**:
   - If `P ≠ horizontalRowDistricting n hn`, some district occupies two vertically adjacent cells in
     column `0`; connectedness of `Finset.univ \ R` forces `R ∩ row 0` and `R ∩ row 2` to be
     left-contiguous (`outer_row_left_contiguous_of_compl_connected` in `ThinRectangleCase1`).
   - If `R` is not left-contiguous in row `1`, WLOG via `rowFlipDistricting` and relabeling
     `G ↔ B` (`Connectivity_full_revision.tex:996-998`), the trailing `R`-run `[b, c]` in row `1`
     has `(0, b) ∈ R`, `(2, b) ∉ R`, and leftmost non-`R` cell of row `1` in `G`:
     - **Case 2a (`Connectivity_full_revision.tex:1002-1009`)**: handled by `case2a_reach` in
       `ThinRectangleCase1`.
     - **Case 2b (`Connectivity_full_revision.tex:1010-1019`)**: if `B` meets `rowSeg n 1 0 b` at
       leftmost column `a < b`, connectedness of `B` forces `rowSeg n 1 a n ⊆ R ∪ B` and
       `rowSeg n 2 b n ⊆ B` (`Connectivity_full_revision.tex:1014`); a single ReCom move on
       `R ∪ B` shifting `B` right in row `1` reduces directly to Case 1 or Case 2a.
2. **Headline Theorem (`Connectivity_full_revision.tex:887-889`,
   `connected_reComMetagraph_thin_rectangle`)**:
   - Combines `n = 0` (unique empty partition `⊥` of `∅`) and `n ≥ 1` (every `P` reaches
     `horizontalRowDistricting n hn` via Case 1 or Case 2) to establish connectivity for all
     `n : ℕ`.

## Main declarations

- `Papers.arxiv_2606_10152.reachable_horizontalRows_of_forall_compl_connected`
- `Papers.arxiv_2606_10152.reachable_horizontalRowDistricting`
- `Papers.arxiv_2606_10152.connected_reComMetagraph_thin_rectangle`

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Theorem `\label{thm:3_by_n_rectangle}` (`Connectivity_full_revision.tex:887-889`):
    `connected_reComMetagraph_thin_rectangle` (paired with
    `card_parts_eq_three_of_isDistricting_thin_rectangle` in `ThinRectangleLeft`).
  - Case 2, Cases 2a & 2b (`Connectivity_full_revision.tex:970-1021`, Figure
    `\label{fig:connect1}`): `reachable_horizontalRows_of_forall_compl_connected`,
    `reachable_horizontalRowDistricting`.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Stage 3 (Case 2: Every District Leaves a Connected Complement) -/

private lemma eq_horizontalRows_of_col0_distinct {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {D₀ D₁ D₂ : Finset (Fin 3 × Fin n)}
    (hparts : P.1.parts = {D₀, D₁, D₂})
    (h00 : (0, ⟨0, hn⟩) ∈ D₀) (h10 : (1, ⟨0, hn⟩) ∈ D₁) (h20 : (2, ⟨0, hn⟩) ∈ D₂) :
    P = horizontalRowDistricting n hn := by
  have hD₀ : D₀ ∈ P.1.parts := by rw [hparts]; simp
  have hD₁ : D₁ ∈ P.1.parts := by rw [hparts]; simp
  have hD₂ : D₂ ∈ P.1.parts := by rw [hparts]; simp
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn P.2
  rw [hparts] at hcard3
  obtain ⟨h01, h02, h12⟩ := ne_of_card_triple_eq_three hcard3
  have hd01 : Disjoint D₀ D₁ := P.1.disjoint hD₀ hD₁ h01
  have hd02 : Disjoint D₀ D₂ := P.1.disjoint hD₀ hD₂ h02
  have hd12 : Disjoint D₁ D₂ := P.1.disjoint hD₁ hD₂ h12
  have hcol_prefix : ∀ k : ℕ, k < n →
      rowSeg n 0 0 (k + 1) ⊆ D₀ ∧ rowSeg n 1 0 (k + 1) ⊆ D₁ ∧ rowSeg n 2 0 (k + 1) ⊆ D₂ := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨?_, ?_, ?_⟩ <;>
        · intro ⟨r, c⟩ hx; obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
          have hc_lt1 : c.1 < 1 := hlt
          have hc0 : c = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hc_lt1)
          subst hc0; assumption
    | succ k ih =>
      intro hk1; obtain ⟨ih0, ih1, ih2⟩ := ih (by omega)
      have step_sub : ∀ (r : Fin 3) (D : Finset (Fin 3 × Fin n)),
          rowSeg n r 0 (k + 1) ⊆ D → (r, ⟨k + 1, hk1⟩) ∈ D → rowSeg n r 0 (k + 2) ⊆ D := by
        intro r D hprev hpt ⟨r', c⟩ hx; obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact hprev (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt'⟩)
        · exact (Fin.ext heq : c = ⟨k + 1, hk1⟩) ▸ hpt
      have hd₀ : ((0 : Fin 3), ⟨k + 1, hk1⟩) ∈ D₀ := by
        by_contra hnot
        exact card_trap_contradiction (P.2.connected_part hD₀) (P.2.card_part hD₀)
          (K := rowSeg n 0 0 (k + 1)) (by rw [card_rowSeg 0 (by omega)]; omega)
          h00 (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.zero_lt_succ k⟩)
          fun u _ huK v hvD₀ huv ↦ by
            obtain ⟨hu0, _, hult⟩ := mem_rowSeg.mp huK; rw [rectGridGraph_adj_iff] at huv
            rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
            · have hv0 : v.1 = 0 := hr_eq.symm.trans hu0
              by_cases hvc : v.2.1 = k + 1
              · exact (hnot ((Prod.ext hv0 (Fin.ext hvc) : v = (0, ⟨k + 1, hk1⟩)) ▸ hvD₀)).elim
              · exact mem_rowSeg.mpr ⟨hv0, Nat.zero_le _, by omega⟩
            · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hu0, Nat.zero_le _, by omega⟩
            · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 0 := congrArg Fin.val hu0; omega)
              exact (Finset.disjoint_left.mp hd01 hvD₀
                (ih1 (mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, by have := hc_eq ▸ hult; omega⟩))).elim
            · have : u.1.1 = 0 := congrArg Fin.val hu0; omega
      have hd₂ : ((2 : Fin 3), ⟨k + 1, hk1⟩) ∈ D₂ := by
        by_contra hnot
        exact card_trap_contradiction (P.2.connected_part hD₂) (P.2.card_part hD₂)
          (K := rowSeg n 2 0 (k + 1)) (by rw [card_rowSeg 2 (by omega)]; omega)
          h20 (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.zero_lt_succ k⟩)
          fun u _ huK v hvD₂ huv ↦ by
            obtain ⟨hu2, _, hult⟩ := mem_rowSeg.mp huK; rw [rectGridGraph_adj_iff] at huv
            rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
            · have hv2 : v.1 = 2 := hr_eq.symm.trans hu2
              by_cases hvc : v.2.1 = k + 1
              · exact (hnot ((Prod.ext hv2 (Fin.ext hvc) : v = (2, ⟨k + 1, hk1⟩)) ▸ hvD₂)).elim
              · exact mem_rowSeg.mpr ⟨hv2, Nat.zero_le _, by omega⟩
            · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hu2, Nat.zero_le _, by omega⟩
            · have : u.1.1 = 2 := congrArg Fin.val hu2; have := v.1.isLt; omega
            · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 2 := congrArg Fin.val hu2; omega)
              exact (Finset.disjoint_right.mp hd12 hvD₂
                (ih1 (mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, by have := hc_eq ▸ hult; omega⟩))).elim
      have hd₁ : ((1 : Fin 3), ⟨k + 1, hk1⟩) ∈ D₁ := by
        by_contra hnot
        exact card_trap_contradiction (P.2.connected_part hD₁) (P.2.card_part hD₁)
          (K := rowSeg n 1 0 (k + 1)) (by rw [card_rowSeg 1 (by omega)]; omega)
          h10 (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.zero_lt_succ k⟩)
          fun u _ huK v hvD₁ huv ↦ by
            obtain ⟨hu1, _, hult⟩ := mem_rowSeg.mp huK; rw [rectGridGraph_adj_iff] at huv
            rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
            · have hv1 : v.1 = 1 := hr_eq.symm.trans hu1
              by_cases hvc : v.2.1 = k + 1
              · exact (hnot ((Prod.ext hv1 (Fin.ext hvc) : v = (1, ⟨k + 1, hk1⟩)) ▸ hvD₁)).elim
              · exact mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, by omega⟩
            · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hu1, Nat.zero_le _, by omega⟩
            · have hv2 : v.1 = 2 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
              exact (Finset.disjoint_left.mp hd12 hvD₁
                (ih2 (mem_rowSeg.mpr ⟨hv2, Nat.zero_le _, by have := hc_eq ▸ hult; omega⟩))).elim
            · have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
              exact (Finset.disjoint_right.mp hd01 hvD₁
                (ih0 (mem_rowSeg.mpr ⟨hv0, Nat.zero_le _, by have := hc_eq ▸ hult; omega⟩))).elim
      exact ⟨step_sub 0 D₀ ih0 hd₀, step_sub 1 D₁ ih1 hd₁, step_sub 2 D₂ ih2 hd₂⟩
  obtain ⟨hs0, hs1, hs2⟩ := hcol_prefix (n - 1) (by omega)
  have hsub_row : ∀ (r : Fin 3) (D : Finset (Fin 3 × Fin n)),
      rowSeg n r 0 (n - 1 + 1) ⊆ D → thinRectRow n r ⊆ D := fun r D hsub x hx ↦
    hsub (mem_rowSeg.mpr ⟨mem_thinRectRow.mp hx, Nat.zero_le _, by have := x.2.isLt; omega⟩)
  have hD₀_eq : D₀ = thinRectRow n 0 := (Finset.eq_of_subset_of_card_le (hsub_row 0 D₀ hs0)
    (by rw [P.2.card_part hD₀, card_thinRectRow])).symm
  have hD₁_eq : D₁ = thinRectRow n 1 := (Finset.eq_of_subset_of_card_le (hsub_row 1 D₁ hs1)
    (by rw [P.2.card_part hD₁, card_thinRectRow])).symm
  have hD₂_eq : D₂ = thinRectRow n 2 := (Finset.eq_of_subset_of_card_le (hsub_row 2 D₂ hs2)
    (by rw [P.2.card_part hD₂, card_thinRectRow])).symm
  apply Subtype.ext; apply Finpartition.ext
  rw [hparts, hD₀_eq, hD₁_eq, hD₂_eq, horizontalRowDistricting_parts]

private lemma not_outer_pair_col0 {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {R : Finset (Fin 3 × Fin n)} (hR : R ∈ P.1.parts)
    (hU_conn : ((rectGridGraph 3 n).induce ((Finset.univ \ R : Finset _) : Set _)).Connected)
    (h00 : (0, ⟨0, hn⟩) ∈ R) (h20 : (2, ⟨0, hn⟩) ∈ R) (h10_not : (1, ⟨0, hn⟩) ∉ R) :
    False := by
  have hR1_ne : (R ∩ thinRectRow n 1).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hnot1 : ∀ c : Fin n, (1, c) ∉ R := fun c hc ↦ by
      have : ((1 : Fin 3), c) ∈ R ∩ thinRectRow n 1 := Finset.mem_inter.mpr ⟨hc, by simp⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    obtain ⟨p⟩ := (P.2.connected_part hR) ⟨(0, ⟨0, hn⟩), h00⟩ ⟨(2, ⟨0, hn⟩), h20⟩
    suffices stay0 : ∀ {a b : ↥(R : Set (Fin 3 × Fin n))}
        (_ : ((rectGridGraph 3 n).induce (R : Set _)).Walk a b), a.1.1 = 0 → b.1.1 = 0 from
      (by decide : (2 : Fin 3) ≠ 0) (stay0 p rfl)
    intro a b q; induction q with
    | nil => exact id
    | @cons u w _ huw _ ih =>
      intro hu0; have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hr, _⟩ | ⟨_, h1 | h1⟩
      · exact ih (hr.symm.trans hu0)
      · exact (hnot1 w.1.2 ((Fin.ext (by have : u.1.1.1 = 0 := congrArg Fin.val hu0; omega) :
          w.1.1 = 1) ▸ w.2)).elim
      · have : u.1.1.1 = 0 := congrArg Fin.val hu0; omega
  let S1 := (R ∩ thinRectRow n 1).image fun u ↦ u.2
  have hS1_ne : S1.Nonempty := hR1_ne.image _
  let j := S1.min' hS1_ne
  obtain ⟨⟨rj, cj⟩, hj_mem, hj_eq⟩ := Finset.mem_image.mp (S1.min'_mem hS1_ne)
  have hj1 : rj = 1 := mem_thinRectRow.mp (Finset.mem_inter.mp hj_mem).2
  have hjR : (1, j) ∈ R := (Prod.ext hj1 hj_eq : (rj, cj) = (1, j)) ▸ (Finset.mem_inter.mp hj_mem).1
  have hj_min : ∀ c : Fin n, (1, c) ∈ R → j ≤ c := fun c hc ↦
    S1.min'_le c (Finset.mem_image.mpr ⟨(1, c), Finset.mem_inter.mpr ⟨hc, by simp⟩, rfl⟩)
  have hj_pos : 0 < j.1 := by
    by_contra h0
    exact h10_not ((Fin.ext (Nat.eq_zero_of_not_pos h0) : j = ⟨0, hn⟩) ▸ hjR)
  have hno_R_outer : ∀ (r : Fin 3), (r = 0 ∨ r = 2) → ∀ c : Fin n, c < j → (r, c) ∈ R := by
    intro r hr c hcj; by_contra hc_not
    have hr0 : (r, ⟨0, hn⟩) ∈ R := hr.elim (fun h ↦ h ▸ h00) (fun h ↦ h ▸ h20)
    obtain ⟨p⟩ := (P.2.connected_part hR) ⟨(r, ⟨0, hn⟩), hr0⟩ ⟨(1, j), hjR⟩
    have h0_lt_c : (⟨0, hn⟩ : Fin n) < c :=
      Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le _) fun h ↦
        hc_not ((Fin.ext h.symm : c = ⟨0, hn⟩) ▸ hr0))
    obtain ⟨b, hb_lt, hbR⟩ := walk_exit_outer_row_left hr (c₀ := c) hc_not p
      ⟨rfl, h0_lt_c⟩ fun h ↦ by
        have h1 : (1 : Fin 3) = r := h.1
        rcases hr with rfl | rfl
        · exact (by decide : (1 : Fin 3) ≠ 0) h1
        · exact (by decide : (1 : Fin 3) ≠ 2) h1
    exact not_lt_of_ge (Fin.le_def.mp (hj_min b hbR)) (Fin.lt_def.mp (lt_trans hb_lt hcj))
  let U := Finset.univ \ R
  have hU_card : U.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, P.2.card_part hR]; omega
  have h10_U : (1, ⟨0, hn⟩) ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h10_not⟩
  have hK_card : (rowSeg n 1 0 j.1).card = j.1 := by
    rw [card_rowSeg 1 (by have := j.isLt; omega), Nat.sub_zero]
  have hsub_K := subset_of_connected_no_exit hU_conn h10_U
    (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hj_pos⟩)
    fun u _ huK v hvU huv ↦ by
      obtain ⟨hu1, _, hult⟩ := mem_rowSeg.mp huK
      have hvR : v ∉ R := (Finset.mem_sdiff.mp hvU).2
      rw [rectGridGraph_adj_iff] at huv
      rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
      · have hv1 : v.1 = 1 := hr_eq.symm.trans hu1
        by_cases hvj : v.2 = j
        · exact (hvR ((Prod.ext hv1 hvj : v = (1, j)) ▸ hjR)).elim
        · exact mem_rowSeg.mpr ⟨hv1, Nat.zero_le _, by have := Fin.val_ne_of_ne hvj; omega⟩
      · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hu1, Nat.zero_le _, by omega⟩
      · have hv2 : v.1 = 2 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        exact (hvR ((Prod.ext hv2 rfl : v = (2, v.2)) ▸
          hno_R_outer 2 (.inr rfl) v.2 (Fin.lt_def.mpr (hc_eq ▸ hult)))).elim
      · have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        exact (hvR ((Prod.ext hv0 rfl : v = (0, v.2)) ▸
          hno_R_outer 0 (.inl rfl) v.2 (Fin.lt_def.mpr (hc_eq ▸ hult)))).elim
  have hle := Finset.card_le_card hsub_K
  rw [hK_card, hU_card] at hle
  have := j.isLt; omega

private lemma case2_norm_row0 {n : ℕ} (hn : 1 ≤ n)
    (Q : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P})
    (R : Finset (Fin 3 × Fin n))
    (hR_mem : R ∈ Q.1.parts)
    (h10 : (1, ⟨0, hn⟩) ∈ R)
    (hR_02 : ∀ r : Fin 3, (r = 0 ∨ r = 2) → ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (r, c₂) ∈ R → (r, c₁) ∈ R)
    (hb hc : ℕ) (hb_ge : 2 ≤ hb) (hbc : hb ≤ hc) (hc_lt : hc < n)
    (hR_seg : rowSeg n 1 hb (hc + 1) ⊆ R)
    (hR_max : ∀ k : Fin n, (1, k) ∈ R → k.1 ≤ hc)
    (hR_bm1 : (1, ⟨hb - 1, by omega⟩) ∉ R)
    (h0b : (0, ⟨hb, by omega⟩) ∈ R)
    (h2b_not : (2, ⟨hb, by omega⟩) ∉ R) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      Q (horizontalRowDistricting n hn) := by
  have hR_0 : ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (0, c₂) ∈ R → (0, c₁) ∈ R := hR_02 0 (.inl rfl)
  have hR_2 : ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (2, c₂) ∈ R → (2, c₁) ∈ R := hR_02 2 (.inr rfl)
  obtain ⟨G₀, B₀, hparts₀, _, _, _, _, _, _, _⟩ :=
    exists_other_two_parts_thin_rectangle hn Q.2 hR_mem
  let not_R1 := Finset.univ.filter fun k : Fin n ↦ (1, k) ∉ R
  have hnot_R1_ne : not_R1.Nonempty :=
    ⟨⟨hb - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_bm1⟩⟩
  let m_fin := not_R1.min' hnot_R1_ne
  let m : ℕ := m_fin.1
  have hm_not_R : (1, m_fin) ∉ R :=
    (Finset.mem_filter.mp (Finset.min'_mem not_R1 hnot_R1_ne)).2
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m_fin.1 = 0 := by dsimp only [m] at h0; omega
    exact hm_not_R ((Fin.ext hm0 : m_fin = ⟨0, hn⟩) ▸ h10)
  have hm_lt_hb : m < hb := by
    have hle := Finset.min'_le not_R1 (⟨hb - 1, by omega⟩ : Fin n)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_bm1⟩)
    have hle' : m_fin.1 ≤ hb - 1 := Fin.le_def.mp hle
    dsimp only [m]; omega
  suffices with_m_in_G : ∀ (G B : Finset (Fin 3 × Fin n)),
      Q.1.parts = {R, G, B} → (1, m_fin) ∈ G →
      ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
        Q (horizontalRowDistricting n hn) by
    obtain ⟨huniv₀, _⟩ := three_part_union_and_mem hparts₀
    rcases Finset.mem_union.mp (huniv₀ ▸ Finset.mem_univ ((1 : Fin 3), m_fin)) with hRG | hB
    · rcases Finset.mem_union.mp hRG with hR' | hG'
      · exact (hm_not_R hR').elim
      · exact with_m_in_G G₀ B₀ hparts₀ hG'
    · refine with_m_in_G B₀ G₀ ?_ hB
      rw [hparts₀]; ext X
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  intro G B hparts hm_G
  by_cases hnoB : Disjoint B (rowSeg n 1 0 hb)
  · exact case2a_reach hn hparts h10 hR_0 hR_2 hb hc hb_ge hbc hc_lt
      hR_seg hR_max hR_bm1 h0b h2b_not hnoB
  have hR_mem' : R ∈ Q.1.parts := by rw [hparts]; simp
  have hG_mem : G ∈ Q.1.parts := by rw [hparts]; simp
  have hB_mem : B ∈ Q.1.parts := by rw [hparts]; simp
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn Q.2
  rw [hparts] at hcard3
  obtain ⟨hRG_ne, hRB_ne, hGB_ne⟩ := ne_of_card_triple_eq_three hcard3
  have hdRG : Disjoint R G := Q.1.disjoint hR_mem' hG_mem hRG_ne
  have hdRB : Disjoint R B := Q.1.disjoint hR_mem' hB_mem hRB_ne
  have hdGB : Disjoint G B := Q.1.disjoint hG_mem hB_mem hGB_ne
  obtain ⟨huniv', mem_R_G_B⟩ := three_part_union_and_mem hparts
  have hR_card := Q.2.card_part hR_mem'
  have hG_card := Q.2.card_part hG_mem
  have hB_card := Q.2.card_part hB_mem
  have hR_row0_eq : R ∩ thinRectRow n 0 = rowSeg n 0 0 (rowCount R 0) :=
    outer_row_inter_eq_rowSeg_of_left 0 hR_0
  have hR_row2_eq : R ∩ thinRectRow n 2 = rowSeg n 2 0 (rowCount R 2) :=
    outer_row_inter_eq_rowSeg_of_left 2 hR_2
  have hR_0_seg : rowSeg n 0 0 (hb + 1) ⊆ R := fun ⟨r, k⟩ hx ↦ by
    obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
    exact hR_0 (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) h0b
  have hR_1_m : rowSeg n 1 0 m ⊆ R := fun ⟨r, k⟩ hx ↦ by
    obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
    by_contra hk_not
    have := Fin.le_def.mp
      (Finset.min'_le not_R1 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_not⟩))
    dsimp only [m] at hlt; omega
  let B1_lt := (Finset.univ.filter fun k : Fin n ↦ k.1 < hb ∧ (1, k) ∈ B)
  have hB1_ne : B1_lt.Nonempty := by
    obtain ⟨x, hxB, hxseg⟩ := Finset.not_disjoint_iff.mp hnoB
    obtain ⟨hx1, _, hlt⟩ := mem_rowSeg.mp hxseg
    exact ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hx1 ▸ hxB⟩⟩
  let a_fin := B1_lt.min' hB1_ne
  let a : ℕ := a_fin.1
  have ha_mem := Finset.mem_filter.mp (B1_lt.min'_mem hB1_ne)
  have ha_lt_hb : a < hb := ha_mem.2.1
  have ha_B : (1, a_fin) ∈ B := ha_mem.2.2
  have hm_lt_a : m < a := by
    by_contra hle
    rcases lt_or_eq_of_le (Nat.le_of_not_gt hle) with hlt | heq
    · exact Finset.disjoint_left.mp hdRB
        (hR_1_m (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, hlt⟩)) ha_B
    · exact Finset.disjoint_left.mp hdGB hm_G
        ((Prod.ext rfl (Fin.ext heq) : ((1 : Fin 3), a_fin) = (1, m_fin)) ▸ ha_B)
  have h2b_B : (2, ⟨hb, by omega⟩) ∈ B := by
    by_contra hnot
    have h2b_G : (2, ⟨hb, by omega⟩) ∈ G := by
      rcases mem_R_G_B (2, ⟨hb, by omega⟩) with hR | hG | hB
      · exact (h2b_not hR).elim
      · exact hG
      · exact (hnot hB).elim
    have hcol_hb_noB : ∀ r : Fin 3, (r, ⟨hb, by omega⟩) ∉ B := by
      intro r hrB; fin_cases r
      · exact Finset.disjoint_left.mp hdRB h0b hrB
      · exact Finset.disjoint_left.mp hdRB
          (hR_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)) hrB
      · exact hnot hrB
    have hB_lt_hb : ∀ u ∈ B, u.2.1 < hb := fun u huB ↦
      Fin.lt_def.mp (((forall_col_lt_or_forall_col_gt_of_disjoint_col
        (Q.2.connected_part hB_mem) ⟨hb, by omega⟩ hcol_hb_noB).resolve_right
        fun hgt ↦ not_lt_of_gt (Fin.lt_def.mpr ha_lt_hb) (hgt (1, a_fin) ha_B)) u huB)
    have hB_sub_lt : B ⊆ Finset.univ.filter fun u : Fin 3 × Fin n ↦ u.2.1 < hb :=
      fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_lt_hb u hu⟩
    have hG_cols : ∀ c : ℕ, m ≤ c → c < hb →
        ∃ r : Fin 3, ∃ hc_lt : c < n, (r, ⟨c, hc_lt⟩) ∈ G := by
      intro c hmc hchb
      obtain ⟨p⟩ := (Q.2.connected_part hG_mem)
        ⟨(1, m_fin), hm_G⟩ ⟨(2, ⟨hb, by omega⟩), h2b_G⟩
      suffices cross : ∀ {u v : ↥(G : Set (Fin 3 × Fin n))}
          (_ : ((rectGridGraph 3 n).induce (G : Set _)).Walk u v),
          u.1.2.1 ≤ c → c < v.1.2.1 → ∃ w ∈ G, w.2.1 = c by
        obtain ⟨⟨rw, cw⟩, hwG, hcw⟩ := cross p hmc hchb
        exact ⟨rw, hcw ▸ cw.isLt,
          (Prod.ext rfl (Fin.ext hcw) : (rw, cw) = (rw, ⟨c, hcw ▸ cw.isLt⟩)) ▸ hwG⟩
      intro u v q; induction q with
      | nil => intro h1 h2; exfalso; omega
      | @cons x y _ hxy _ ih =>
        intro hx hy
        by_cases hxc : x.1.2.1 = c
        · exact ⟨x.1, x.2, hxc⟩
        · have hadj : (rectGridGraph 3 n).Adj x.1 y.1 := hxy
          rw [rectGridGraph_adj_iff] at hadj
          rcases hadj with ⟨_, hc1 | hc1⟩ | ⟨hc_eq, _⟩
          · exact ih (by omega) hy
          · exact ih (by omega) hy
          · exact ih (hc_eq ▸ hx) hy
    let G_cols : Finset (Fin 3 × Fin n) := (Finset.Ico m hb).attach.image fun c ↦
      let h := hG_cols c.1 (Finset.mem_Ico.mp c.2).1 (Finset.mem_Ico.mp c.2).2
      (h.choose, ⟨c.1, h.choose_spec.choose⟩)
    have hG_cols_sub : G_cols ⊆ G := by
      intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hG_cols c.1 (Finset.mem_Ico.mp c.2).1
        (Finset.mem_Ico.mp c.2).2).choose_spec.choose_spec
    have hG_cols_card : G_cols.card = hb - m := by
      have hinj : ∀ c₁ ∈ (Finset.Ico m hb).attach, ∀ c₂ ∈ (Finset.Ico m hb).attach,
          (let h₁ := hG_cols c₁.1 (Finset.mem_Ico.mp c₁.2).1 (Finset.mem_Ico.mp c₁.2).2
           let h₂ := hG_cols c₂.1 (Finset.mem_Ico.mp c₂.2).1 (Finset.mem_Ico.mp c₂.2).2
           (h₁.choose, (⟨c₁.1, h₁.choose_spec.choose⟩ : Fin n)) =
             (h₂.choose, (⟨c₂.1, h₂.choose_spec.choose⟩ : Fin n))) → c₁ = c₂ := by
        intro c₁ _ c₂ _ heq
        exact Subtype.ext (congrArg (fun x : Fin 3 × Fin n ↦ x.2.1) heq)
      rw [Finset.card_image_of_injOn (fun c₁ h₁ c₂ h₂ heq ↦ hinj c₁ h₁ c₂ h₂ heq),
        Finset.card_attach, Nat.card_Ico]
    let R_lt := rowSeg n 0 0 hb ∪ rowSeg n 1 0 m
    have hR_lt_sub : R_lt ⊆ R := Finset.union_subset (fun x hx ↦
      hR_0_seg (mem_rowSeg.mpr ⟨(mem_rowSeg.mp hx).1, Nat.zero_le _,
        by have := (mem_rowSeg.mp hx).2.2; omega⟩)) hR_1_m
    have hR_lt_card : R_lt.card = hb + m := by
      have hd01 : Disjoint (rowSeg n 0 0 hb) (rowSeg n 1 0 m) :=
        disjoint_rowSeg_ne (by decide) _ _ _ _
      rw [Finset.card_union_of_disjoint hd01, card_rowSeg 0 (by omega), card_rowSeg 1 (by omega)]
      omega
    let U_lt := Finset.univ.filter fun u : Fin 3 × Fin n ↦ 0 ≤ u.2.1 ∧ u.2.1 < hb
    have hU_lt_card : U_lt.card = 3 * hb := by
      rw [card_filter_col_ico (by omega), Nat.sub_zero]
    have hsub_all_lt : R_lt ∪ G_cols ∪ B ⊆ U_lt := by
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · intro x hx
        simp only [R_lt, Finset.mem_union, mem_rowSeg] at hx
        rcases hx with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩
      · intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, (Finset.mem_Ico.mp c.2).2⟩
      · intro u hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.zero_le _, (Finset.mem_filter.mp (hB_sub_lt hu)).2⟩
    have hd_R_G : Disjoint R_lt G_cols := hdRG.mono hR_lt_sub hG_cols_sub
    have hd_RG_B : Disjoint (R_lt ∪ G_cols) B :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hR_lt_sub hdRB,
        Finset.disjoint_of_subset_left hG_cols_sub hdGB⟩
    have hle := Finset.card_le_card hsub_all_lt
    rw [Finset.card_union_of_disjoint hd_RG_B, Finset.card_union_of_disjoint hd_R_G,
      hR_lt_card, hG_cols_card, hB_card, hU_lt_card] at hle
    omega
  have hcol_hb_noG : ∀ r : Fin 3, (r, ⟨hb, by omega⟩) ∉ G := by
    intro r hrG; fin_cases r
    · exact Finset.disjoint_left.mp hdRG h0b hrG
    · exact Finset.disjoint_left.mp hdRG
        (hR_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)) hrG
    · exact Finset.disjoint_left.mp hdGB hrG h2b_B
  have hG_lt_hb : ∀ u ∈ G, u.2.1 < hb := fun u huG ↦
    Fin.lt_def.mp (((forall_col_lt_or_forall_col_gt_of_disjoint_col
      (Q.2.connected_part hG_mem) ⟨hb, by omega⟩ hcol_hb_noG).resolve_right
      fun hgt ↦ not_lt_of_gt (Fin.lt_def.mpr hm_lt_hb) (hgt (1, m_fin) hm_G)) u huG)
  have h2_ge_hb_B : ∀ c : Fin n, hb ≤ c.1 → (2, c) ∈ B := by
    intro c hge
    rcases mem_R_G_B (2, c) with hR | hG | hB
    · exact (h2b_not (hR_2 (Fin.le_def.mpr hge) hR)).elim
    · exact (Nat.not_le_of_gt (hG_lt_hb (2, c) hG) hge).elim
    · exact hB
  have hno_G_1_ge_a : ∀ x : Fin n, a ≤ x.1 → (1, x) ∉ G := by
    intro x hx_ge hxG
    by_cases hxhb : hb ≤ x.1
    · exact Nat.not_le_of_gt (hG_lt_hb (1, x) hxG) hxhb
    replace hxhb : x.1 < hb := Nat.lt_of_not_ge hxhb
    let G1_ge := Finset.univ.filter fun c : Fin n ↦ a ≤ c.1 ∧ c.1 < hb ∧ (1, c) ∈ G
    have hG1_ne : G1_ge.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ge, hxhb, hxG⟩⟩
    let xm := G1_ge.min' hG1_ne
    have hxm_mem := Finset.mem_filter.mp (G1_ge.min'_mem hG1_ne)
    have ha_le_xm : a ≤ xm.1 := hxm_mem.2.1
    have hxm_lt_hb : xm.1 < hb := hxm_mem.2.2.1
    have hxm_G : (1, xm) ∈ G := hxm_mem.2.2.2
    have hno_G_between : ∀ y : Fin n, a ≤ y.1 → y < xm → (1, y) ∉ G := fun y hy1 hy2 hyG ↦
      not_lt_of_ge (G1_ge.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1,
        lt_trans (Fin.lt_def.mp hy2) hxm_lt_hb, hyG⟩)) hy2
    have hno_B_2_between : ∀ y : Fin n, a ≤ y.1 → y < xm → (2, y) ∉ B := by
      intro y hy1 hy2 hyB
      have hcol_y_noG : ∀ r : Fin 3, (r, y) ∉ G := by
        intro r hrG; fin_cases r
        · exact Finset.disjoint_left.mp hdRG (hR_0_seg
            (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by have := Fin.lt_def.mp hy2; dsimp; omega⟩)) hrG
        · exact hno_G_between y hy1 hy2 hrG
        · exact Finset.disjoint_left.mp hdGB hrG hyB
      have hG_split := forall_col_lt_or_forall_col_gt_of_disjoint_col
        (Q.2.connected_part hG_mem) y hcol_y_noG
      rcases hG_split with hlt | hgt
      · exact not_lt_of_gt (Fin.lt_def.mp hy2) (hlt (1, xm) hxm_G)
      · exact not_lt_of_gt (Fin.lt_def.mpr
          (by dsimp only [m] at hm_lt_a; omega : m_fin.1 < y.1))
          (Fin.lt_def.mp (hgt (1, m_fin) hm_G))
    have ha_lt_xm : a < xm.1 := lt_of_le_of_ne ha_le_xm fun heq ↦
      Finset.disjoint_left.mp hdGB hxm_G
        ((Prod.ext rfl (Fin.ext heq) : ((1 : Fin 3), a_fin) = (1, xm)) ▸ ha_B)
    exact card_trap_contradiction (Q.2.connected_part hB_mem) hB_card
      (K := rowSeg n 1 a xm.1) (by rw [card_rowSeg 1 (by have := xm.isLt; omega)]; omega)
      ha_B (mem_rowSeg.mpr ⟨rfl, le_rfl, ha_lt_xm⟩)
      fun u _ huK v hvB huv ↦ by
        obtain ⟨hu1, huge, hult⟩ := mem_rowSeg.mp huK
        rw [rectGridGraph_adj_iff] at huv
        rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
        · have hv1 : v.1 = 1 := hr_eq.symm.trans hu1
          by_cases hvxm : v.2 = xm
          · exact (Finset.disjoint_left.mp hdGB hxm_G
              ((Prod.ext hv1 hvxm : v = (1, xm)) ▸ hvB)).elim
          · exact mem_rowSeg.mpr ⟨hv1, by omega, by have := Fin.val_ne_of_ne hvxm; omega⟩
        · have hv1 : v.1 = 1 := hr_eq.symm.trans hu1
          refine mem_rowSeg.mpr ⟨hv1, ?_, by omega⟩
          by_contra hlt_a
          have hmem : v.2 ∈ B1_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hv1 ▸ hvB⟩
          have := Fin.le_def.mp (B1_lt.min'_le v.2 hmem)
          dsimp only [a] at hlt_a; omega
        · have hv2 : v.1 = 2 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
          exact (hno_B_2_between v.2 (hc_eq ▸ huge)
            (Fin.lt_def.mpr (hc_eq ▸ hult)) (hv2 ▸ hvB)).elim
        · have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
          exact (Finset.disjoint_left.mp hdRB
            (hR_0_seg (mem_rowSeg.mpr ⟨hv0, Nat.zero_le _, by have := hc_eq ▸ hult; omega⟩))
            hvB).elim
  have h2_B_mono : ∀ {x y : Fin n}, x < y → y.1 ≤ hb → (2, x) ∈ B → (2, y) ∈ B := by
    intro x y hxy hy_le hxB
    by_contra hy_not
    have hy_lt : y.1 < hb := lt_of_le_of_ne hy_le fun heq ↦
      hy_not ((Fin.ext heq : y = ⟨hb, by omega⟩) ▸ h2b_B)
    have hy_G : (2, y) ∈ G := by
      rcases mem_R_G_B (2, y) with hR | hG | hB
      · have hseg : (2, x) ∈ rowSeg n 2 0 (rowCount R 2) :=
          mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, lt_trans (Fin.lt_def.mp hxy)
            (mem_rowSeg.mp (hR_row2_eq ▸ Finset.mem_inter.mpr ⟨hR, mem_thinRectRow.mpr rfl⟩)).2.2⟩
        rw [← hR_row2_eq] at hseg
        exact (Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hseg).1 hxB).elim
      · exact hG
      · exact (hy_not hB).elim
    have hr₂_le_x : rowCount R 2 ≤ x.1 := by
      by_contra hlt
      have hseg : (2, x) ∈ rowSeg n 2 0 (rowCount R 2) :=
        mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩
      rw [← hR_row2_eq] at hseg
      exact Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hseg).1 hxB
    have hno_G_at_col_of_B2 : ∀ (c : Fin n), a ≤ c.1 → c < y → (2, c) ∈ B → False := by
      intro c hca hcy hcB
      have hcol_c_noG : ∀ r : Fin 3, (r, c) ∉ G := by
        intro r hrG; fin_cases r
        · exact Finset.disjoint_left.mp hdRG (hR_0_seg (mem_rowSeg.mpr
            ⟨rfl, Nat.zero_le _, lt_trans (Fin.lt_def.mp hcy) (by omega)⟩)) hrG
        · exact hno_G_1_ge_a c hca hrG
        · exact Finset.disjoint_left.mp hdGB hrG hcB
      have hG_split := forall_col_lt_or_forall_col_gt_of_disjoint_col
        (Q.2.connected_part hG_mem) c hcol_c_noG
      rcases hG_split with hlt | hgt
      · exact not_lt_of_gt hcy (hlt (2, y) hy_G)
      · exact not_lt_of_gt (Fin.lt_def.mpr
          (by dsimp only [m] at hm_lt_a; omega : m_fin.1 < c.1))
          (Fin.lt_def.mp (hgt (1, m_fin) hm_G))
    by_cases hxa : a ≤ x.1
    · exact hno_G_at_col_of_B2 x hxa hxy hxB
    · have hx_lt_a : x.1 < a := Nat.lt_of_not_ge hxa
      have trap_le_a : ∀ z : Fin n, x < z → z.1 ≤ a → (2, z) ∉ G := by
        intro z hxz hz_le hzG
        exact card_trap_contradiction (Q.2.connected_part hB_mem) hB_card
          (K := rowSeg n 2 (rowCount R 2) z.1)
          (by rw [card_rowSeg 2 (by have := z.isLt; omega)]; omega)
          hxB (mem_rowSeg.mpr ⟨rfl, hr₂_le_x, Fin.lt_def.mp hxz⟩)
          fun u _ huK v hvB huv ↦ by
            obtain ⟨hu2, _, hult⟩ := mem_rowSeg.mp huK
            rw [rectGridGraph_adj_iff] at huv
            rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
            · have hv2 : v.1 = 2 := hr_eq.symm.trans hu2
              by_cases hvz : v.2 = z
              · exact (Finset.disjoint_left.mp hdGB hzG
                  ((Prod.ext hv2 hvz : v = (2, z)) ▸ hvB)).elim
              · exact mem_rowSeg.mpr ⟨hv2, by
                  by_contra hv_lt
                  have hseg : v ∈ rowSeg n 2 0 (rowCount R 2) :=
                    mem_rowSeg.mpr ⟨hv2, Nat.zero_le _, Nat.lt_of_not_ge hv_lt⟩
                  rw [← hR_row2_eq] at hseg
                  exact Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hseg).1 hvB,
                  by have := Fin.val_ne_of_ne hvz; omega⟩
            · have hv2 : v.1 = 2 := hr_eq.symm.trans hu2
              refine mem_rowSeg.mpr ⟨hv2, ?_, by omega⟩
              by_contra hv_lt
              have hseg : v ∈ rowSeg n 2 0 (rowCount R 2) :=
                mem_rowSeg.mpr ⟨hv2, Nat.zero_le _, Nat.lt_of_not_ge hv_lt⟩
              rw [← hR_row2_eq] at hseg
              exact Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hseg).1 hvB
            · have : u.1.1 = 2 := congrArg Fin.val hu2; have := v.1.isLt; omega
            · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 2 := congrArg Fin.val hu2; omega)
              have hv_lt_a : v.2.1 < a := by have := hc_eq ▸ hult; omega
              have hmem : v.2 ∈ B1_lt := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hv_lt_a.trans ha_lt_hb, hv1 ▸ hvB⟩
              have := Fin.le_def.mp (B1_lt.min'_le v.2 hmem)
              dsimp only [a] at hv_lt_a; omega
      by_cases hy_le_a : y.1 ≤ a
      · exact trap_le_a y hxy hy_le_a hy_G
      · have ha_lt_y : a < y.1 := Nat.lt_of_not_ge hy_le_a
        have h2a_B : (2, a_fin) ∈ B := by
          rcases mem_R_G_B (2, a_fin) with hR | hG | hB
          · have ha_seg : (2, a_fin) ∈ rowSeg n 2 0 (rowCount R 2) :=
              hR_row2_eq ▸ Finset.mem_inter.mpr ⟨hR, mem_thinRectRow.mpr rfl⟩
            have hseg : (2, x) ∈ rowSeg n 2 0 (rowCount R 2) :=
              mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, lt_trans hx_lt_a (mem_rowSeg.mp ha_seg).2.2⟩
            rw [← hR_row2_eq] at hseg
            exact (Finset.disjoint_left.mp hdRB (Finset.mem_inter.mp hseg).1 hxB).elim
          · exact (trap_le_a a_fin (Fin.lt_def.mpr hx_lt_a) le_rfl hG).elim
          · exact hB
        exact hno_G_at_col_of_B2 a_fin le_rfl (Fin.lt_def.mpr ha_lt_y) h2a_B
  let b₁ : ℕ := rowCount B 1
  have hb₁_le : b₁ ≤ n := rowCount_le B 1
  have hB_row1_sub : B ∩ thinRectRow n 1 ⊆ (rowSeg n 1 a n).erase (1, ⟨hb, by omega⟩) := by
    intro ⟨r, c⟩ hx
    obtain ⟨hxB, hx1⟩ := Finset.mem_inter.mp hx; rw [mem_thinRectRow] at hx1; dsimp at hx1; subst r
    refine Finset.mem_erase.mpr ⟨fun heq ↦ Finset.disjoint_left.mp hdRB
      (hR_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)) (heq ▸ hxB), ?_⟩
    refine mem_rowSeg.mpr ⟨rfl, ?_, c.isLt⟩
    by_contra hlt
    have hmem : c ∈ B1_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp at hlt; omega, hxB⟩
    have := Fin.le_def.mp (B1_lt.min'_le c hmem)
    dsimp only [a] at hlt; omega
  have h1b_mem_seg : ((1 : Fin 3), ⟨hb, by omega⟩) ∈ rowSeg n 1 a n :=
    mem_rowSeg.mpr ⟨rfl, le_of_lt ha_lt_hb, by omega⟩
  have hb₁_ub : a + 1 ≤ n - b₁ := by
    have hle := Finset.card_le_card hB_row1_sub
    rw [Finset.card_erase_of_mem h1b_mem_seg, card_rowSeg 1 le_rfl, ← rowCount_eq] at hle
    dsimp only [b₁]; omega
  have hB1_tail : rowSeg n 1 (hc + 1) n ⊆ B := fun ⟨r, c⟩ hx ↦ by
    obtain ⟨rfl, hge, _⟩ := mem_rowSeg.mp hx
    dsimp at hge
    rcases mem_R_G_B (1, c) with hR | hG | hB
    · exact absurd (hR_max c hR) (by omega)
    · exact (hno_G_1_ge_a c (by omega) hG).elim
    · exact hB
  have hb₁_lb : n - b₁ ≤ hc := by
    have hsub : insert ((1 : Fin 3), a_fin) (rowSeg n 1 (hc + 1) n) ⊆ B ∩ thinRectRow n 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨ha_B, mem_thinRectRow.mpr rfl⟩
      · exact Finset.mem_inter.mpr ⟨hB1_tail hx', mem_thinRectRow.mpr (mem_rowSeg.mp hx').1⟩
    have hnot : ((1 : Fin 3), a_fin) ∉ rowSeg n 1 (hc + 1) n := by
      intro h; obtain ⟨_, hge, _⟩ := mem_rowSeg.mp h; dsimp only [a] at hge; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, card_rowSeg 1 le_rfl, ← rowCount_eq] at hle
    dsimp only [b₁]; omega
  have hno_G_ge_a : ∀ c : Fin n, a ≤ c.1 → (1, c) ∈ R ∪ B := fun c hc_ge ↦ by
    rcases mem_R_G_B (1, c) with hR | hG | hB
    · exact Finset.mem_union_left _ hR
    · exact (hno_G_1_ge_a c hc_ge hG).elim
    · exact Finset.mem_union_right _ hB
  let B' := (B \ thinRectRow n 1) ∪ rowSeg n 1 (n - b₁) n
  let R' := (R ∪ B) \ B'
  have hB'_sub : B' ⊆ R ∪ B := by
    refine Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_right) ?_
    intro ⟨r, c⟩ hx; obtain ⟨rfl, hge, _⟩ := mem_rowSeg.mp hx; dsimp at hge
    exact hno_G_ge_a c (by omega)
  have h1b_R : ((1 : Fin 3), ⟨hb, by omega⟩) ∈ R :=
    hR_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
  have hRB_conn : ((rectGridGraph 3 n).induce ((R ∪ B : Finset _) : Set _)).Connected :=
    connected_union_of_adj_between (Q.2.connected_part hR_mem') (Q.2.connected_part hB_mem)
      h1b_R h2b_B (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩))
  have hB'_card : B'.card = n := by
    have hdisj : Disjoint (B \ thinRectRow n 1) (rowSeg n 1 (n - b₁) n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (mem_thinRectRow.mpr (mem_rowSeg.mp hx2).1)
    have hB_split : (B \ thinRectRow n 1).card + b₁ = n := by
      have hu : (B \ thinRectRow n 1) ∪ (B ∩ thinRectRow n 1) = B := Finset.sdiff_union_inter _ _
      have hd : Disjoint (B \ thinRectRow n 1) (B ∩ thinRectRow n 1) :=
        Finset.disjoint_sdiff_inter _ _
      have hcard_sum : (B \ thinRectRow n 1).card + (B ∩ thinRectRow n 1).card = B.card := by
        rw [← Finset.card_union_of_disjoint hd, hu]
      dsimp only [b₁]; rw [rowCount_eq]; omega
    rw [Finset.card_union_of_disjoint hdisj, card_rowSeg 1 le_rfl]
    omega
  have hRB_card : (R ∪ B).card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdRB, hR_card, hB_card, two_mul]
  have hR'_card : R'.card = n := by
    rw [Finset.card_sdiff_of_subset hB'_sub, hRB_card, hB'_card]; omega
  have hB'_conn : ((rectGridGraph 3 n).induce (B' : Set _)).Connected := by
    let S_B := rowSeg n 1 (n - b₁) n ∪ rowSeg n 2 hb n
    have hS_B_sub : S_B ⊆ B' := by
      refine Finset.union_subset Finset.subset_union_right ?_
      intro ⟨r, c⟩ hx; obtain ⟨rfl, hge, _⟩ := mem_rowSeg.mp hx
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2_ge_hb_B c hge, by simp⟩)
    have hS_B_conn : ((rectGridGraph 3 n).induce (S_B : Set _)).Connected := by
      have := connected_three_rowSegs (n := n) (a₀ := 0) (b₀ := 0) (a₁ := n - b₁) (b₁ := n)
        (a₂ := hb) (b₂ := n) (Nat.zero_le _) le_rfl le_rfl (.inr (.inl (by omega)))
        (fun h0 _ ↦ by omega) (fun h0 _ ↦ by omega) (fun _ _ ↦ by omega)
      have he : rowSeg n 0 0 0 ∪ rowSeg n 1 (n - b₁) n ∪ rowSeg n 2 hb n = S_B := by
        have h0 : rowSeg n 0 0 0 = ∅ := by ext u; simp [mem_rowSeg]
        rw [h0, Finset.empty_union]
      rwa [← he]
    let inclSB : (rectGridGraph 3 n).induce (S_B : Set _) →g
        (rectGridGraph 3 n).induce (B' : Set _) :=
      ⟨fun u ↦ ⟨u.1, hS_B_sub u.2⟩, fun huv ↦ huv⟩
    have h2b_S_B : ((2 : Fin 3), ⟨hb, by omega⟩) ∈ S_B :=
      Finset.mem_union_right _ (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
    refine connected_iff_exists_forall_reachable _ |>.mpr
      ⟨⟨(2, ⟨hb, by omega⟩), hS_B_sub h2b_S_B⟩, ?_⟩
    rintro ⟨⟨r, c⟩, hxB'⟩
    have reach_S_B : ∀ {y : Fin 3 × Fin n} (hy : y ∈ S_B),
        ((rectGridGraph 3 n).induce (B' : Set _)).Reachable
          ⟨y, hS_B_sub hy⟩ ⟨(2, ⟨hb, by omega⟩), hS_B_sub h2b_S_B⟩ := by
      intro y hy; obtain ⟨q⟩ := hS_B_conn ⟨y, hy⟩ ⟨(2, ⟨hb, by omega⟩), h2b_S_B⟩
      exact ⟨q.map inclSB⟩
    rcases Finset.mem_union.mp hxB' with hx_sdiff | hx_seg1
    · obtain ⟨hxB, hx_not1⟩ := Finset.mem_sdiff.mp hx_sdiff
      rw [mem_thinRectRow] at hx_not1
      fin_cases r
      · obtain ⟨q⟩ := (Q.2.connected_part hB_mem) ⟨(0, c), hxB⟩ ⟨(2, ⟨hb, by omega⟩), h2b_B⟩
        suffices exit0 : ∀ {u v : ↥(B : Set (Fin 3 × Fin n))}
            (_ : ((rectGridGraph 3 n).induce (B : Set _)).Walk u v),
            v = ⟨(2, ⟨hb, by omega⟩), h2b_B⟩ → u.1.1 = 0 → ∀ hu' : u.1 ∈ B',
            ((rectGridGraph 3 n).induce (B' : Set _)).Reachable
              ⟨u.1, hu'⟩ ⟨(2, ⟨hb, by omega⟩), hS_B_sub h2b_S_B⟩ from
          (exit0 q rfl rfl hxB').symm
        intro u v p
        induction p with
        | nil => intro hv h; subst hv; exact absurd h (by decide : (2 : Fin 3) ≠ 0)
        | @cons x y _ hxy _ ih =>
          intro hv hx0 hxB'
          have hxc_ge : hb + 1 ≤ x.1.2.1 := by
            by_contra hlt
            exact Finset.disjoint_left.mp hdRB
              (hR_0_seg (mem_rowSeg.mpr ⟨hx0, Nat.zero_le _, Nat.lt_of_not_ge hlt⟩)) x.2
          by_cases hy0 : y.1.1 = 0
          · have hyB' : y.1 ∈ B' := Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨y.2, by simp [hy0]⟩)
            have hadj : ((rectGridGraph 3 n).induce (B' : Set _)).Adj
                ⟨x.1, hxB'⟩ ⟨y.1, hyB'⟩ := hxy
            exact hadj.reachable.trans (ih hv hy0 hyB')
          · have hadj : (rectGridGraph 3 n).Adj x.1 y.1 := hxy
            rw [rectGridGraph_adj_iff] at hadj
            rcases hadj with ⟨hr_eq, _⟩ | ⟨hc_eq, hr1 | hr1⟩
            · exact (hy0 (hr_eq.symm.trans hx0)).elim
            · have hy1 : y.1.1 = 1 :=
                Fin.ext (by have : x.1.1.1 = 0 := congrArg Fin.val hx0; omega)
              have hy_gt_hc : hc < y.1.2.1 := by
                by_contra hle
                have hseg : y.1 ∈ rowSeg n 1 hb (hc + 1) := mem_rowSeg.mpr
                  ⟨hy1, by have := hc_eq ▸ hxc_ge; omega, Nat.lt_succ_of_le (Nat.le_of_not_gt hle)⟩
                exact Finset.disjoint_left.mp hdRB (hR_seg hseg) y.2
              have hyS : y.1 ∈ S_B := Finset.mem_union_left _
                (mem_rowSeg.mpr ⟨hy1, by omega, y.1.2.isLt⟩)
              have hadj' : ((rectGridGraph 3 n).induce (B' : Set _)).Adj
                  ⟨x.1, hxB'⟩ ⟨y.1, hS_B_sub hyS⟩ := hxy
              exact hadj'.reachable.trans (reach_S_B hyS)
            · have : x.1.1.1 = 0 := congrArg Fin.val hx0; omega
      · exact (hx_not1 rfl).elim
      · by_cases hge_hb : hb ≤ c.1
        · have h2c : ((2 : Fin 3), c) ∈ S_B :=
            Finset.mem_union_right _ (mem_rowSeg.mpr ⟨rfl, hge_hb, c.isLt⟩)
          exact (reach_S_B h2c).symm
        · have hsub : ∀ k (hk : k < n), c.1 ≤ k → k ≤ hb → (2, ⟨k, hk⟩) ∈ B' := by
            intro k hk hck hkhb
            refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, by simp⟩)
            rcases lt_or_eq_of_le hck with hlt | heq
            · exact h2_B_mono (Fin.lt_def.mpr hlt) hkhb hxB
            · exact (Fin.ext heq : c = ⟨k, hk⟩) ▸ hxB
          exact (reachable_in_rowSeg (n := n) (D := B') (r := 2)
            (c₁ := c.1) (c₂ := hb) (by omega) (by omega) hsub).symm
    · exact (reach_S_B (Finset.mem_union_left _ hx_seg1)).symm
  have hR'_conn : ((rectGridGraph 3 n).induce (R' : Set _)).Connected := by
    have h00_R : ((0 : Fin 3), ⟨0, hn⟩) ∈ R :=
      hR_0_seg (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)
    have h00_R' : ((0 : Fin 3), ⟨0, hn⟩) ∈ R' := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h00_R, ?_⟩
      simp [B', Finset.disjoint_left.mp hdRB h00_R]
    have h10_R' : ((1 : Fin 3), ⟨0, hn⟩) ∈ R' := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h10, ?_⟩
      simp [B', Nat.not_le_of_gt (by omega : 0 < n - b₁)]
    have hrow0_sub_R' : rowSeg n 0 0 (hb + 1) ⊆ R' := fun ⟨r, c⟩ hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hR_0_seg hx), fun hB' ↦ by
        simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg] at hB'
        rcases hB' with ⟨hB, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hdRB (hR_0_seg hx) hB
        · exact absurd ((mem_rowSeg.mp hx).1.symm.trans h1) (by decide)⟩
    have h0_reach : ∀ {c : Fin n} (hcR' : (0, c) ∈ R'),
        ((rectGridGraph 3 n).induce (R' : Set _)).Reachable
          ⟨(0, ⟨0, hn⟩), h00_R'⟩ ⟨(0, c), hcR'⟩ := by
      intro c hcR'
      obtain ⟨hcRB, hc_not_B'⟩ := Finset.mem_sdiff.mp hcR'
      have hcR : (0, c) ∈ R := by
        rcases Finset.mem_union.mp hcRB with hR | hB
        · exact hR
        · exfalso; apply hc_not_B'
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hB, by simp⟩)
      have hsub : ∀ k (hk : k < n), 0 ≤ k → k ≤ c.1 → (0, ⟨k, hk⟩) ∈ R' := by
        intro k hk _ hkc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hR_0 (Fin.le_def.mpr hkc) hcR), ?_⟩
        intro hB'
        simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg] at hB'
        rcases hB' with ⟨hB, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hdRB (hR_0 (Fin.le_def.mpr hkc) hcR) hB
        · exact (by decide : (0 : Fin 3) ≠ 1) h1
      exact reachable_in_rowSeg (n := n) (D := R') (r := 0) (Nat.zero_le _) c.isLt hsub
    refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨(0, ⟨0, hn⟩), h00_R'⟩, ?_⟩
    rintro ⟨⟨r, c⟩, hxR'⟩
    obtain ⟨hxRB, hx_not_B'⟩ := Finset.mem_sdiff.mp hxR'
    fin_cases r
    · exact h0_reach hxR'
    · have hc_lt : c.1 < n - b₁ := by
        by_contra hge
        exact hx_not_B' (Finset.mem_union_right _
          (mem_rowSeg.mpr ⟨rfl, Nat.le_of_not_gt hge, c.isLt⟩))
      by_cases hchb : c.1 ≤ hb
      · have h0c_R' : (0, c) ∈ R' :=
          hrow0_sub_R' (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)
        have hadj : ((rectGridGraph 3 n).induce (R' : Set _)).Adj
            ⟨(0, c), h0c_R'⟩ ⟨(1, c), hxR'⟩ :=
          rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
        exact (h0_reach h0c_R').trans hadj.reachable
      · have hsub1 : ∀ k (hk : k < n), hb ≤ k → k ≤ c.1 → (1, ⟨k, hk⟩) ∈ R' := by
          intro k hk hge hkc
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (hR_seg (mem_rowSeg.mpr ⟨rfl, hge, by dsimp; omega⟩)), ?_⟩
          intro hB'
          simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg] at hB'
          rcases hB' with ⟨_, hnot⟩ | ⟨_, hge', _⟩
          · exact hnot trivial
          · omega
        have h0b_R' : (0, ⟨hb, by omega⟩) ∈ R' :=
          hrow0_sub_R' (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)
        have h1b_R' : (1, ⟨hb, by omega⟩) ∈ R' := hsub1 hb (by omega) le_rfl (by omega)
        have hwalk := reachable_in_rowSeg (n := n) (D := R') (r := 1) (c₁ := hb) (c₂ := c.1)
          (by omega) c.isLt hsub1
        have hadj : ((rectGridGraph 3 n).induce (R' : Set _)).Adj
            ⟨(0, ⟨hb, by omega⟩), h0b_R'⟩ ⟨(1, ⟨hb, by omega⟩), h1b_R'⟩ :=
          rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
        exact (h0_reach h0b_R').trans (hadj.reachable.trans hwalk)
    · have hcR : (2, c) ∈ R := by
        rcases Finset.mem_union.mp hxRB with hR | hB
        · exact hR
        · exfalso; apply hx_not_B'
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hB, by simp⟩)
      have hsub2 : ∀ k (hk : k < n), 0 ≤ k → k ≤ c.1 → (2, ⟨k, hk⟩) ∈ R' := by
        intro k hk _ hkc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hR_2 (Fin.le_def.mpr hkc) hcR), ?_⟩
        intro hB'
        simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg] at hB'
        rcases hB' with ⟨hB, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hdRB (hR_2 (Fin.le_def.mpr hkc) hcR) hB
        · exact (by decide : (2 : Fin 3) ≠ 1) h1
      have h20_R' : (2, ⟨0, hn⟩) ∈ R' := hsub2 0 hn le_rfl (Nat.zero_le _)
      have hwalk := reachable_in_rowSeg (n := n) (D := R') (r := 2) (Nat.zero_le _) c.isLt hsub2
      have hadj01 : ((rectGridGraph 3 n).induce (R' : Set _)).Adj
          ⟨(0, ⟨0, hn⟩), h00_R'⟩ ⟨(1, ⟨0, hn⟩), h10_R'⟩ :=
        rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
      have hadj12 : ((rectGridGraph 3 n).induce (R' : Set _)).Adj
          ⟨(1, ⟨0, hn⟩), h10_R'⟩ ⟨(2, ⟨0, hn⟩), h20_R'⟩ :=
        rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
      exact hadj01.reachable.trans (hadj12.reachable.trans hwalk)
  have hparts_RBG : Q.1.parts = {R, B, G} := by
    rw [hparts]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  have hdisj_R'B' : Disjoint R' B' := disjoint_sdiff_self_left
  have hunion_R'B' : R' ∪ B' = R ∪ B := Finset.sdiff_union_of_subset hB'_sub
  obtain ⟨Q₁, hQ₁_parts, hreach₁⟩ :=
    reachable_reCom_swap_thin_rectangle hn hparts_RBG hRB_conn hdisj_R'B' hunion_R'B'
      hR'_conn hB'_conn hR'_card hB'_card
  refine hreach₁.trans ?_
  by_cases hdisc : ∃ D ∈ Q₁.1.parts,
      ¬ ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected
  · obtain ⟨D, hD, hD_disc⟩ := hdisc
    exact reachable_horizontalRows_of_exists_disconnecting hn hD hD_disc
  have hQ₁_compl : ∀ D ∈ Q₁.1.parts,
      ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected := fun D hD ↦ by
    by_contra hnot; exact hdisc ⟨D, hD, hnot⟩
  have hR'_mem_Q₁ : R' ∈ Q₁.1.parts := by rw [hQ₁_parts]; exact Finset.mem_insert_self _ _
  have h10_R' : (1, ⟨0, hn⟩) ∈ R' := Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ h10, by simp [B', Nat.not_le_of_gt (by omega : 0 < n - b₁)]⟩
  have hR'_02 := outer_row_left_contiguous_of_compl_connected hn (Q₁.2.connected_part hR'_mem_Q₁)
    (Q₁.2.card_part hR'_mem_Q₁) h10_R' (hQ₁_compl R' hR'_mem_Q₁)
  have hc_new : n - b₁ - 1 < n := by omega
  have h1_n1_R' : (1, ⟨n - b₁ - 1, hc_new⟩) ∈ R' := by
    refine Finset.mem_sdiff.mpr ⟨hno_G_ge_a ⟨n - b₁ - 1, hc_new⟩ (by dsimp; omega), ?_⟩
    simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg]
    rintro (⟨_, h⟩ | ⟨_, hge, _⟩)
    · exact h trivial
    · omega
  let hc' := n - b₁ - 1
  let B_set' := (Finset.range (hc' + 1)).filter fun k ↦ rowSeg n 1 k (hc' + 1) ⊆ R'
  have hB_set'_ne : B_set'.Nonempty := ⟨hc', Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self hc'), fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hx
      exact (Fin.ext (by dsimp at hge hlt ⊢; omega) : c = ⟨hc', hc_new⟩) ▸ h1_n1_R'⟩⟩
  let hb' : ℕ := B_set'.min' hB_set'_ne
  have hb'_mem := Finset.mem_filter.mp (B_set'.min'_mem hB_set'_ne)
  have hb'c' : hb' ≤ hc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'_mem.1)
  have hR'_seg : rowSeg n 1 hb' (hc' + 1) ⊆ R' := hb'_mem.2
  have hm_not_R' : (1, m_fin) ∉ R' := fun h ↦ by
    have hRG1 : (1, m_fin) ∈ R ∪ B := (Finset.mem_sdiff.mp h).1
    rcases Finset.mem_union.mp hRG1 with hR1 | hB1
    · exact hm_not_R hR1
    · exact Finset.disjoint_left.mp hdGB hm_G hB1
  have hhb'_ge_m1 : m + 1 ≤ hb' := by
    by_contra hlt
    exact hm_not_R' (hR'_seg (mem_rowSeg.mpr ⟨rfl, by dsimp; omega, by dsimp [hc']; omega⟩))
  have hhb'_ge2 : 2 ≤ hb' := by omega
  have hR'_max : ∀ k : Fin n, (1, k) ∈ R' → k.1 ≤ hc' := fun k hk ↦ by
    by_contra hgt
    have hkB' : (1, k) ∈ B' := Finset.mem_union_right _
      (mem_rowSeg.mpr ⟨rfl, by dsimp [hc'] at hgt ⊢; omega, k.isLt⟩)
    exact (Finset.mem_sdiff.mp hk).2 hkB'
  have hR'_bm1 : (1, ⟨hb' - 1, by omega⟩) ∉ R' := by
    intro hbm1
    have hmem : hb' - 1 ∈ B_set' := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fun ⟨r, c⟩ hx ↦ by
        obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hx
        by_cases heq : c.1 = hb' - 1
        · exact (Fin.ext heq : c = ⟨hb' - 1, by omega⟩) ▸ hbm1
        · exact hR'_seg (mem_rowSeg.mpr ⟨rfl, by dsimp at hge ⊢; omega, hlt⟩)⟩
    have := B_set'.min'_le (hb' - 1) hmem; omega
  have hhb'_le_a : hb' ≤ a := by
    refine Nat.le_of_not_lt fun hgt ↦ ?_
    have hsub : rowSeg n 1 a (hc' + 1) ⊆ R' := fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hx
      refine Finset.mem_sdiff.mpr ⟨hno_G_ge_a c hge, ?_⟩
      simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg]
      rintro (⟨_, h⟩ | ⟨_, hge', _⟩)
      · exact h trivial
      · dsimp only [hc'] at hlt; omega
    have hmem : a ∈ B_set' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩
    have := B_set'.min'_le a hmem; omega
  have h0b'_R' : (0, ⟨hb', by omega⟩) ∈ R' := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
      (hR_0_seg (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)), ?_⟩
    simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg]
    rintro (⟨hB, _⟩ | ⟨h, _⟩)
    · exact Finset.disjoint_left.mp hdRB
        (hR_0_seg (mem_rowSeg.mpr ⟨rfl, Nat.zero_le _, by dsimp; omega⟩)) hB
    · exact (by decide : (0 : Fin 3) ≠ 1) h
  have h2b'_not_R' : (2, ⟨hb', by omega⟩) ∉ R' := by
    intro h2b'
    have hcol_hb'_R' : ∀ r : Fin 3, (r, ⟨hb', by omega⟩) ∈ R' := fun r ↦ by
      fin_cases r
      · exact h0b'_R'
      · exact hR'_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
      · exact h2b'
    have hcol_no_U : ∀ r : Fin 3, (r, ⟨hb', by omega⟩) ∉ Finset.univ \ R' := fun r hrU ↦
      (Finset.mem_sdiff.mp hrU).2 (hcol_hb'_R' r)
    have h1_nb_U : ((1 : Fin 3), ⟨n - b₁, by omega⟩) ∈ Finset.univ \ R' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hR' ↦
        not_le_of_gt (by dsimp [hc']; omega : hc' < (⟨n - b₁, by omega⟩ : Fin n).1)
          (hR'_max ⟨n - b₁, by omega⟩ hR')⟩
    have hm_U : ((1 : Fin 3), m_fin) ∈ Finset.univ \ R' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm_not_R'⟩
    rcases forall_col_lt_or_forall_col_gt_of_disjoint_col
      (hQ₁_compl R' hR'_mem_Q₁) ⟨hb', by omega⟩ hcol_no_U with hlt | hgt
    · have := Fin.lt_def.mp (hlt _ h1_nb_U); dsimp at this; omega
    · have := Fin.lt_def.mp (hgt _ hm_U); dsimp at this; omega
  have hnoB'_seg : Disjoint B' (rowSeg n 1 0 hb') := by
    rw [Finset.disjoint_left]; intro ⟨r, c⟩ hxB' hxseg
    obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hxseg
    simp only [B', Finset.mem_union, Finset.mem_sdiff, mem_thinRectRow, mem_rowSeg] at hxB'
    rcases hxB' with ⟨_, h⟩ | ⟨_, hge, _⟩
    · exact h trivial
    · dsimp at hlt; omega
  have hQ₁_parts' : Q₁.1.parts = {R', G, B'} := by
    rw [hQ₁_parts]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  exact case2a_reach hn hQ₁_parts' h10_R' (hR'_02 0 (.inl rfl)) (hR'_02 2 (.inr rfl))
    hb' hc' hhb'_ge2 hb'c' hc_new hR'_seg hR'_max hR'_bm1 h0b'_R' h2b'_not_R' hnoB'_seg

/-- If every district `D ∈ P.1.parts` has a connected complement `Finset.univ \ D`, then `P`
reaches `horizontalRowDistricting n hn`. -/
theorem reachable_horizontalRows_of_forall_compl_connected {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    (hcompl : ∀ D ∈ P.1.parts,
      ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  by_cases hAlready : P = horizontalRowDistricting n hn
  · rw [hAlready]
  suffices from_col0 : ∀ (Q : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
        (rectGridGraph 3 n).IsDistricting Finset.univ n P}),
      (∀ D ∈ Q.1.parts,
        ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected) →
      (∃ R ∈ Q.1.parts, (1, ⟨0, hn⟩) ∈ R ∧ ((0, ⟨0, hn⟩) ∈ R ∨ (2, ⟨0, hn⟩) ∈ R)) →
      ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
        Q (horizontalRowDistricting n hn) by
    obtain ⟨D₀, hD₀, h00⟩ := P.1.exists_mem (Finset.mem_univ ((0 : Fin 3), ⟨0, hn⟩))
    obtain ⟨D₁, hD₁, h10⟩ := P.1.exists_mem (Finset.mem_univ ((1 : Fin 3), ⟨0, hn⟩))
    obtain ⟨D₂, hD₂, h20⟩ := P.1.exists_mem (Finset.mem_univ ((2 : Fin 3), ⟨0, hn⟩))
    by_cases h01 : D₀ = D₁
    · exact from_col0 P hcompl ⟨D₁, hD₁, h10, .inl (h01 ▸ h00)⟩
    by_cases h12 : D₁ = D₂
    · exact from_col0 P hcompl ⟨D₁, hD₁, h10, .inr (h12 ▸ h20)⟩
    by_cases h02 : D₀ = D₂
    · exact (not_outer_pair_col0 hn hD₀ (hcompl D₀ hD₀) h00 (h02 ▸ h20)
        fun h10' ↦ h01 (P.1.eq_of_mem_parts hD₀ hD₁ h10' h10)).elim
    · exfalso; apply hAlready
      have hsub : ({D₀, D₁, D₂} : Finset _) ⊆ P.1.parts := by
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      have hcard_le : ({D₀, D₁, D₂} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h ↦ h12 (Finset.mem_singleton.mp h)
        · simp [h01, h02]
      have hparts := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_parts_eq_three_of_isDistricting_thin_rectangle hn P.2, hcard_le])
      exact eq_horizontalRows_of_col0_distinct hn hparts.symm h00 h10 h20
  intro Q hQ_compl ⟨R₀, hR₀_mem, hR₀_10, hR₀_outer⟩
  by_cases hR₀_left : IsLeftContiguous R₀
  · exact reachable_horizontalRows_of_exists_isLeftContiguous hn hR₀_mem hR₀_left
  have hR₀_02 := outer_row_left_contiguous_of_compl_connected hn (Q.2.connected_part hR₀_mem)
    (Q.2.card_part hR₀_mem) hR₀_10 (hQ_compl R₀ hR₀_mem)
  have h1_nonleft : ∃ c₁ c₂ : Fin n, c₁ ≤ c₂ ∧ (1, c₂) ∈ R₀ ∧ (1, c₁) ∉ R₀ := by
    by_contra hall; apply hR₀_left; intro r c₁ c₂ hle hc₂
    fin_cases r
    · exact hR₀_02 0 (.inl rfl) hle hc₂
    · by_contra hc₁; exact hall ⟨c₁, c₂, hle, hc₂, hc₁⟩
    · exact hR₀_02 2 (.inr rfl) hle hc₂
  let R1_cols := (R₀ ∩ thinRectRow n 1).image fun u ↦ u.2.1
  have hR1_ne : R1_cols.Nonempty := ⟨0, Finset.mem_image.mpr
    ⟨(1, ⟨0, hn⟩), Finset.mem_inter.mpr ⟨hR₀_10, mem_thinRectRow.mpr rfl⟩, rfl⟩⟩
  let hc : ℕ := R1_cols.max' hR1_ne
  obtain ⟨⟨rhc, chc⟩, hchc_inter, hchc_eq⟩ := Finset.mem_image.mp (R1_cols.max'_mem hR1_ne)
  have rhc_eq : rhc = 1 := mem_thinRectRow.mp (Finset.mem_inter.mp hchc_inter).2
  have hc_lt : hc < n := by change chc.1 = hc at hchc_eq; rw [← hchc_eq]; exact chc.isLt
  have h1c_R₀ : ((1 : Fin 3), ⟨hc, hc_lt⟩) ∈ R₀ :=
    (Prod.ext rhc_eq (Fin.ext hchc_eq) : (rhc, chc) = (1, ⟨hc, hc_lt⟩)) ▸
      (Finset.mem_inter.mp hchc_inter).1
  have hR₀_max : ∀ k : Fin n, (1, k) ∈ R₀ → k.1 ≤ hc := fun k hk ↦
    R1_cols.le_max' k.1 (Finset.mem_image.mpr
      ⟨(1, k), Finset.mem_inter.mpr ⟨hk, mem_thinRectRow.mpr rfl⟩, rfl⟩)
  let B_set := (Finset.range (hc + 1)).filter fun k ↦ rowSeg n 1 k (hc + 1) ⊆ R₀
  have hB_set_ne : B_set.Nonempty := ⟨hc, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self hc), fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hx
      have hge' : hc ≤ c.1 := hge
      have hlt' : c.1 < hc + 1 := hlt
      have heq : c = ⟨hc, hc_lt⟩ := Fin.ext (by dsimp; omega)
      exact heq ▸ h1c_R₀⟩⟩
  let hb : ℕ := B_set.min' hB_set_ne
  have hb_mem := Finset.mem_filter.mp (B_set.min'_mem hB_set_ne)
  have hbc : hb ≤ hc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_mem.1)
  have hR₀_seg : rowSeg n 1 hb (hc + 1) ⊆ R₀ := hb_mem.2
  have hhb_ge2 : 2 ≤ hb := by
    by_contra hlt2
    obtain ⟨c₁, c₂, hle, hc₂, hc₁_not⟩ := h1_nonleft
    have hc₂_le : c₂.1 ≤ hc := hR₀_max c₂ hc₂
    have hhb_pos : 0 < hb := by
      by_contra h0
      have hb0 : hb = 0 := by omega
      exact hc₁_not (hR₀_seg (mem_rowSeg.mpr ⟨rfl, by dsimp; omega, by
        have := Fin.le_def.mp hle; dsimp; omega⟩))
    have hb1 : hb = 1 := by omega
    rcases Nat.eq_zero_or_pos c₁.1 with hc₁0 | hc₁_pos
    · exact hc₁_not ((Fin.ext hc₁0 : c₁ = ⟨0, hn⟩) ▸ hR₀_10)
    · exact hc₁_not (hR₀_seg (mem_rowSeg.mpr ⟨rfl, by dsimp; omega, by
        have := Fin.le_def.mp hle; dsimp; omega⟩))
  have hR₀_bm1 : (1, ⟨hb - 1, by omega⟩) ∉ R₀ := by
    intro hbm1
    have hmem : hb - 1 ∈ B_set := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fun ⟨r, c⟩ hx ↦ by
        obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hx
        by_cases heq : c.1 = hb - 1
        · exact (Fin.ext heq : c = ⟨hb - 1, by omega⟩) ▸ hbm1
        · exact hR₀_seg (mem_rowSeg.mpr ⟨rfl, by dsimp at hge ⊢; omega, hlt⟩)⟩
    have := B_set.min'_le (hb - 1) hmem; omega
  have h0b_or_2b : (0, ⟨hb, by omega⟩) ∈ R₀ ∨ (2, ⟨hb, by omega⟩) ∈ R₀ := by
    by_contra hneither; obtain ⟨h0b_not, h2b_not⟩ := not_or.mp hneither
    have hR₀_0_lt_hb : ∀ k : Fin n, (0, k) ∈ R₀ → k.1 < hb := fun k hk ↦ by
      by_contra hge
      exact h0b_not (hR₀_02 0 (.inl rfl) (Fin.le_def.mpr (Nat.le_of_not_lt hge)) hk)
    have hR₀_2_lt_hb : ∀ k : Fin n, (2, k) ∈ R₀ → k.1 < hb := fun k hk ↦ by
      by_contra hge
      exact h2b_not (hR₀_02 2 (.inr rfl) (Fin.le_def.mpr (Nat.le_of_not_lt hge)) hk)
    have hsub : R₀ ⊆ rowSeg n 1 hb (hc + 1) := by
      refine subset_of_connected_no_exit (Q.2.connected_part hR₀_mem) h1c_R₀
        (mem_rowSeg.mpr ⟨rfl, hbc, Nat.lt_succ_self hc⟩) fun u _ huK v hvR₀ huv ↦ ?_
      obtain ⟨hu1, huge, hult⟩ := mem_rowSeg.mp huK; rw [rectGridGraph_adj_iff] at huv
      rcases huv with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
      · exact mem_rowSeg.mpr ⟨hr_eq.symm.trans hu1, by omega,
          Nat.lt_succ_of_le (hR₀_max v.2 ((hr_eq.symm.trans hu1) ▸ hvR₀))⟩
      · have hv1 : v.1 = 1 := hr_eq.symm.trans hu1
        refine mem_rowSeg.mpr ⟨hv1, ?_, by omega⟩
        by_contra hlt_hb
        exact hR₀_bm1 ((Prod.ext hv1 (Fin.ext (by dsimp; omega)) :
          v = (1, ⟨hb - 1, by omega⟩)) ▸ hvR₀)
      · have hv2 : v.1 = 2 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        have := hR₀_2_lt_hb v.2 (hv2 ▸ hvR₀); have := hc_eq ▸ huge; omega
      · have hv0 : v.1 = 0 := Fin.ext (by have : u.1.1 = 1 := congrArg Fin.val hu1; omega)
        have := hR₀_0_lt_hb v.2 (hv0 ▸ hvR₀); have := hc_eq ▸ huge; omega
    have := (mem_rowSeg.mp (hsub hR₀_10)).2.1; dsimp at this; omega
  have hnot_both_0b_2b : ¬ ((0, ⟨hb, by omega⟩) ∈ R₀ ∧ (2, ⟨hb, by omega⟩) ∈ R₀) := by
    rintro ⟨h0b, h2b⟩
    have h0_sub : rowSeg n 0 0 (hb + 1) ⊆ R₀ := fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
      exact hR₀_02 0 (.inl rfl) (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) h0b
    have h2_sub : rowSeg n 2 0 (hb + 1) ⊆ R₀ := fun ⟨r, c⟩ hx ↦ by
      obtain ⟨rfl, _, hlt⟩ := mem_rowSeg.mp hx
      exact hR₀_02 2 (.inr rfl) (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) h2b
    have hR₀_card := Q.2.card_part hR₀_mem
    have hdisj_col : ∀ r : Fin 3, (r, ⟨hb, by omega⟩) ∉ Finset.univ \ R₀ := by
      intro r hrU; rw [Finset.mem_sdiff] at hrU; apply hrU.2
      fin_cases r
      · exact h0b
      · exact hR₀_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
      · exact h2b
    rcases forall_col_lt_or_forall_col_gt_of_disjoint_col (hQ_compl R₀ hR₀_mem)
        ⟨hb, by omega⟩ hdisj_col with hlt | hgt
    · let S_hi := Finset.univ.filter fun u : Fin 3 × Fin n ↦ hb + 1 ≤ u.2.1 ∧ u.2.1 < n
      have hS_hi_sub : S_hi ⊆ R₀ := fun u hu ↦ by
        by_contra huR
        have h1 := Fin.lt_def.mp (hlt u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huR⟩))
        have h2 := (Finset.mem_filter.mp hu).2.1
        dsimp at h1; omega
      let S_lo := rowSeg n 0 0 (hb + 1) ∪ rowSeg n 2 0 (hb + 1) ∪
        insert ((1 : Fin 3), ⟨0, hn⟩) ({((1 : Fin 3), ⟨hb, by omega⟩)} : Finset (Fin 3 × Fin n))
      have hS_lo_sub : S_lo ⊆ R₀ := by
        refine Finset.union_subset (Finset.union_subset h0_sub h2_sub) ?_
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hR₀_10
        · exact hR₀_seg (mem_rowSeg.mpr ⟨rfl, le_rfl, by dsimp; omega⟩)
      have hdisj_lohi : Disjoint S_lo S_hi := by
        rw [Finset.disjoint_left]; intro u hlo hhi
        have hgt_u := (Finset.mem_filter.mp hhi).2.1
        simp only [S_lo, Finset.mem_union, mem_rowSeg, Finset.mem_insert,
          Finset.mem_singleton] at hlo
        rcases hlo with (⟨_, _, hlt⟩ | ⟨_, _, hlt⟩) | (rfl | rfl)
        · omega
        · omega
        · dsimp at hgt_u; omega
        · dsimp at hgt_u; omega
      have hS_lo_card : S_lo.card = 2 * hb + 4 := by
        have hd02 : Disjoint (rowSeg n 0 0 (hb + 1)) (rowSeg n 2 0 (hb + 1)) :=
          disjoint_rowSeg_ne (by decide) _ _ _ _
        have hd021 : Disjoint (rowSeg n 0 0 (hb + 1) ∪ rowSeg n 2 0 (hb + 1))
            (insert ((1 : Fin 3), ⟨0, hn⟩)
              ({((1 : Fin 3), ⟨hb, by omega⟩)} : Finset (Fin 3 × Fin n))) := by
          rw [Finset.disjoint_left]; intro x h02 h1
          simp only [Finset.mem_union, mem_rowSeg, Finset.mem_insert,
            Finset.mem_singleton] at h02 h1
          rcases h02 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h1 with rfl | rfl
          · exact (by decide : (1 : Fin 3) ≠ 0) hx
          · exact (by decide : (1 : Fin 3) ≠ 0) hx
          · exact (by decide : (1 : Fin 3) ≠ 2) hx
          · exact (by decide : (1 : Fin 3) ≠ 2) hx
        have hne_10_1b : ((1 : Fin 3), ⟨0, hn⟩) ∉
            ({((1 : Fin 3), ⟨hb, by omega⟩)} : Finset (Fin 3 × Fin n)) := by
          simp only [Finset.mem_singleton]; intro h
          have := congrArg (fun x : Fin 3 × Fin n ↦ x.2.1) h; dsimp at this; omega
        rw [Finset.card_union_of_disjoint hd021, Finset.card_union_of_disjoint hd02,
          Finset.card_insert_of_notMem hne_10_1b, Finset.card_singleton,
          card_rowSeg 0 (by omega), card_rowSeg 2 (by omega)]
        omega
      have hle := Finset.card_le_card (Finset.union_subset hS_lo_sub hS_hi_sub)
      rw [Finset.card_union_of_disjoint hdisj_lohi, hS_lo_card,
        card_filter_col_ico le_rfl, hR₀_card] at hle
      omega
    · have h1bm1_U : ((1 : Fin 3), ⟨hb - 1, by omega⟩) ∈ Finset.univ \ R₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hR₀_bm1⟩
      have := Fin.lt_def.mp (hgt _ h1bm1_U); dsimp at this; omega
  rcases h0b_or_2b with h0b | h2b
  · exact case2_norm_row0 hn Q R₀ hR₀_mem hR₀_10 hR₀_02 hb hc hhb_ge2 hbc hc_lt
      hR₀_seg hR₀_max hR₀_bm1 h0b fun h2b ↦ hnot_both_0b_2b ⟨h0b, h2b⟩
  · refine reachable_horizontalRows_of_rowFlip ?_
    let Rf := R₀.map (rowFlipIso n).toEquiv.toEmbedding
    have hRf_mem : Rf ∈ (rowFlipDistricting Q).1.parts := by
      rw [mapUnivReComIso_parts]; exact Finset.mem_map.mpr ⟨R₀, hR₀_mem, rfl⟩
    have hRf_10 : (1, ⟨0, hn⟩) ∈ Rf := Finset.mem_map.mpr
      ⟨(1, ⟨0, hn⟩), hR₀_10, Prod.ext (by decide : (1 : Fin 3).rev = 1) rfl⟩
    have hRf_02 : ∀ r : Fin 3, (r = 0 ∨ r = 2) →
        ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (r, c₂) ∈ Rf → (r, c₁) ∈ Rf := by
      intro r hr c₁ c₂ hle hc₂
      obtain ⟨⟨r', c'⟩, hr', heq⟩ := Finset.mem_map.mp hc₂
      change (r'.rev, c') = (r, c₂) at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq; subst h2
      have hr'02 : r' = 0 ∨ r' = 2 := by
        rcases hr with rfl | rfl
        · right; exact Fin.rev_eq_iff.mp h1 |>.trans (by decide)
        · left; exact Fin.rev_eq_iff.mp h1 |>.trans (by decide)
      exact Finset.mem_map.mpr ⟨(r', c₁), hR₀_02 r' hr'02 hle hr', Prod.ext h1 rfl⟩
    have hRf_seg : rowSeg n 1 hb (hc + 1) ⊆ Rf := fun ⟨r, k⟩ hk ↦ by
      obtain ⟨rfl, hge, hlt⟩ := mem_rowSeg.mp hk
      exact Finset.mem_map.mpr ⟨(1, k), hR₀_seg (mem_rowSeg.mpr ⟨rfl, hge, hlt⟩),
        Prod.ext (by decide : (1 : Fin 3).rev = 1) rfl⟩
    have hRf_max : ∀ k : Fin n, (1, k) ∈ Rf → k.1 ≤ hc := fun k hk ↦ by
      obtain ⟨⟨r', c'⟩, hr', heq⟩ := Finset.mem_map.mp hk
      change (r'.rev, c') = ((1 : Fin 3), k) at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq; subst h2
      exact hR₀_max c' ((Fin.rev_eq_iff.mp h1 |>.trans (by decide) : r' = 1) ▸ hr')
    have hRf_bm1 : (1, ⟨hb - 1, by omega⟩) ∉ Rf := fun h ↦ by
      obtain ⟨⟨r', c'⟩, hr', heq⟩ := Finset.mem_map.mp h
      change (r'.rev, c') = ((1 : Fin 3), ⟨hb - 1, by omega⟩) at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hr1 : r' = 1 := (Fin.rev_eq_iff.mp h1).trans (by decide)
      exact hR₀_bm1 ((Prod.ext hr1 h2 : (r', c') = (1, ⟨hb - 1, by omega⟩)) ▸ hr')
    have hRf_0b : (0, ⟨hb, by omega⟩) ∈ Rf := Finset.mem_map.mpr
      ⟨(2, ⟨hb, by omega⟩), h2b, Prod.ext (by decide : (2 : Fin 3).rev = 0) rfl⟩
    have hRf_2b_not : (2, ⟨hb, by omega⟩) ∉ Rf := fun h ↦ by
      obtain ⟨⟨r', c'⟩, hr', heq⟩ := Finset.mem_map.mp h
      change (r'.rev, c') = ((2 : Fin 3), ⟨hb, by omega⟩) at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hr0 : r' = 0 := (Fin.rev_eq_iff.mp h1).trans (by decide)
      have h0b : (0, ⟨hb, by omega⟩) ∈ R₀ :=
        (Prod.ext hr0 h2 : (r', c') = (0, ⟨hb, by omega⟩)) ▸ hr'
      exact hnot_both_0b_2b ⟨h0b, h2b⟩
    exact case2_norm_row0 hn (rowFlipDistricting Q) Rf hRf_mem hRf_10 hRf_02 hb hc
      hhb_ge2 hbc hc_lt hRf_seg hRf_max hRf_bm1 hRf_0b hRf_2b_not

/-! ### 2. Headline Connectivity Theorem for `3 × n` Thin Rectangles -/

/-- Every `n`-districting of the `3 × n` rectangular grid (`n ≥ 1`) reaches the canonical
horizontal-row districting `horizontalRowDistricting n hn` in the ReCom metagraph. -/
theorem reachable_horizontalRowDistricting {n : ℕ} (hn : 1 ≤ n)
    (P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  by_cases hdisc : ∃ G ∈ P.1.parts,
      ¬ ((rectGridGraph 3 n).induce ((Finset.univ \ G : Finset _) : Set _)).Connected
  · obtain ⟨G, hG, hGdisc⟩ := hdisc
    exact reachable_horizontalRows_of_exists_disconnecting hn hG hGdisc
  · refine reachable_horizontalRows_of_forall_compl_connected hn fun D hD ↦ ?_
    by_contra hnot
    exact hdisc ⟨D, hD, hnot⟩

/-- For every `n : ℕ`, the ReCom metagraph on `n`-districtings of the `3 × n` rectangular grid
`Combinatorics.Grid.rectGridGraph 3 n` is connected. -/
theorem connected_reComMetagraph_thin_rectangle (n : ℕ) :
    ((Combinatorics.Grid.rectGridGraph 3 n).reComMetagraph Finset.univ n).Connected := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : (rectGridGraph 3 0).IsDistricting Finset.univ 0 ⊥ := by
      intro D hD
      obtain ⟨x, _⟩ :=
        (⊥ : Finpartition (Finset.univ : Finset (Fin 3 × Fin 0))).nonempty_of_mem_parts hD
      exact Fin.elim0 x.2
    refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨⊥, hbot⟩, ?_⟩
    rintro ⟨P, _⟩
    have hP : P = ⊥ := by
      apply Finpartition.ext
      ext D
      constructor
      · intro hD; obtain ⟨x, _⟩ := P.nonempty_of_mem_parts hD; exact Fin.elim0 x.2
      · intro hD
        obtain ⟨x, _⟩ :=
          (⊥ : Finpartition (Finset.univ : Finset (Fin 3 × Fin 0))).nonempty_of_mem_parts hD
        exact Fin.elim0 x.2
    subst hP; exact .rfl
  · refine connected_iff_exists_forall_reachable _ |>.mpr ⟨horizontalRowDistricting n hn, ?_⟩
    intro P
    exact (reachable_horizontalRowDistricting hn P).symm

end Papers.arxiv_2606_10152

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

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.Districting.Locking

/-!
# Thin-Rectangle Symmetries and Left-Contiguous District Reduction

This module develops the symmetry automorphisms, canonical horizontal-row target districting,
row-interval connectedness helpers, and Stage 1 of the proof of Theorem
`\label{thm:3_by_n_rectangle}` (`Connectivity_full_revision.tex:880-928`) in `arXiv:2606.10152v2`:

1. **Symmetry automorphisms (`rowFlipIso`, `colFlipIso`) and canonical horizontal rows
   (`horizontalRowDistricting`)**:
   - Vertical reflection `(r, c) ↦ (2 - r, c)` and horizontal reflection `(r, c) ↦ (r, n - 1 - c)`
     on `Combinatorics.Grid.rectGridGraph 3 n`, lifting via `SimpleGraph.reComMetagraphIso` so all
     symmetric WLOG steps in `Connectivity_full_revision.tex:896, 934, 972, 998` transfer
     reachability directly.
   - `card_parts_eq_three_of_isDistricting_thin_rectangle`: for `n ≥ 1`, every `n`-districting of
     `Fin 3 × Fin n` has `P.parts.card = 3`.
   - `horizontalRowDistricting n hn`: the canonical `3`-row districting `{{r} ×ˢ univ | r : Fin 3}`,
     fixed by both `rowFlipIso` and `colFlipIso`.
2. **Stage 1 (`Connectivity_full_revision.tex:896-928`,
   `reachable_horizontalRows_of_exists_isLeftContiguous`)**:
   - Any `n`-districting containing a left-contiguous district `R` reaches
     `horizontalRowDistricting n hn` in at most three ReCom moves (splitting `univ \ R` into
     longer-outer-row + middle-prefix `G'` and shorter-outer-row + middle-suffix `B'`, extracting
     `thinRectRow n 0` from `R ∪ G'`, and using `connected_reComMetagraph_two_districts` on
     `univ \ thinRectRow n 0`).

## Main declarations

- `Papers.arxiv_2606_10152.card_parts_eq_three_of_isDistricting_thin_rectangle`
- `Papers.arxiv_2606_10152.thinRectRow`, `Papers.arxiv_2606_10152.horizontalRowDistricting`
- `Papers.arxiv_2606_10152.rowFlipIso`, `Papers.arxiv_2606_10152.colFlipIso`,
  `Papers.arxiv_2606_10152.rowFlipDistricting`, `Papers.arxiv_2606_10152.colFlipDistricting`
- `Papers.arxiv_2606_10152.IsLeftContiguous`, `Papers.arxiv_2606_10152.IsRightContiguous`
- `Papers.arxiv_2606_10152.reachable_horizontalRows_of_exists_isLeftContiguous`

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Section 4 (`\label{sec:thin_rectangle}`, `Connectivity_full_revision.tex:887-928`):
    - District count and target row configuration (`Connectivity_full_revision.tex:887-894`):
      `card_parts_eq_three_of_isDistricting_thin_rectangle`, `horizontalRowDistricting`.
    - Left-contiguous reduction (`Connectivity_full_revision.tex:896-928`, Figures
      `\label{fig:left_contig1}` and `\label{fig:left_contig2}`): `IsLeftContiguous`,
      `reachable_horizontalRows_of_exists_isLeftContiguous`.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Grid Symmetries, District Count, and Canonical Horizontal Rows -/

/-- Every `n`-districting of the `3 × n` rectangular grid `rectGridGraph 3 n` (`n ≥ 1`) consists
of `3` districts (`Connectivity_full_revision.tex:887-889`). -/
theorem card_parts_eq_three_of_isDistricting_thin_rectangle {n : ℕ} (hn : 1 ≤ n)
    {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n))}
    (hP : (rectGridGraph 3 n).IsDistricting Finset.univ n P) :
    P.parts.card = 3 := by
  have hmul := hP.card_parts_mul
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul

/-- Horizontal row `r` (`{r} ×ˢ Finset.univ`) of `Fin 3 × Fin n`. -/
def thinRectRow (n : ℕ) (r : Fin 3) : Finset (Fin 3 × Fin n) :=
  ({r} : Finset (Fin 3)) ×ˢ Finset.univ

@[simp]
theorem mem_thinRectRow {n : ℕ} {r : Fin 3} {u : Fin 3 × Fin n} :
    u ∈ thinRectRow n r ↔ u.1 = r := by
  rcases u with ⟨r', c⟩
  simp [thinRectRow, eq_comm]

@[simp]
theorem card_thinRectRow (n : ℕ) (r : Fin 3) : (thinRectRow n r).card = n := by
  simp [thinRectRow]

/-- Row segment `{(r, c) | lo ≤ c < hi}` in `Fin 3 × Fin n`. -/
def rowSeg (n : ℕ) (r : Fin 3) (lo hi : ℕ) : Finset (Fin 3 × Fin n) :=
  (thinRectRow n r).filter fun u ↦ lo ≤ u.2.1 ∧ u.2.1 < hi

@[simp]
theorem mem_rowSeg {n : ℕ} {r : Fin 3} {lo hi : ℕ} {u : Fin 3 × Fin n} :
    u ∈ rowSeg n r lo hi ↔ u.1 = r ∧ lo ≤ u.2.1 ∧ u.2.1 < hi := by
  simp [rowSeg]

theorem card_rowSeg {n : ℕ} (r : Fin 3) {lo hi : ℕ} (hhi : hi ≤ n) :
    (rowSeg n r lo hi).card = hi - lo := by
  by_cases hle : lo ≤ hi
  · have heq : (rowSeg n r lo hi).card = (Finset.Ico lo hi).card := by
      refine Finset.card_bij (fun u _ ↦ u.2.1) ?_ ?_ ?_
      · intro u hu; rw [mem_rowSeg] at hu; exact Finset.mem_Ico.mpr ⟨hu.2.1, hu.2.2⟩
      · intro u₁ hu₁ u₂ hu₂ hval
        rw [mem_rowSeg] at hu₁ hu₂
        exact Prod.ext (hu₁.1.trans hu₂.1.symm) (Fin.ext hval)
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨(r, ⟨k, by omega⟩), by simp [hk.1, hk.2], rfl⟩
    rw [heq, Nat.card_Ico]
  · have hempty : rowSeg n r lo hi = ∅ := by
      ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.card_empty]; omega

/-- Vertical reflection `(r, c) ↦ (2 - r, c)` as a graph automorphism of `rectGridGraph 3 n`. -/
@[expose] def rowFlipIso (n : ℕ) : rectGridGraph 3 n ≃g rectGridGraph 3 n where
  toFun u := (u.1.rev, u.2)
  invFun u := (u.1.rev, u.2)
  left_inv u := Prod.ext (Fin.rev_rev u.1) rfl
  right_inv u := Prod.ext (Fin.rev_rev u.1) rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, Fin.val_rev]
    have hu := u.1.isLt; have hv := v.1.isLt
    omega

@[simp]
theorem rowFlipIso_apply {n : ℕ} (u : Fin 3 × Fin n) :
    rowFlipIso n u = (u.1.rev, u.2) := by rfl

@[simp]
theorem rowFlipIso_symm (n : ℕ) : (rowFlipIso n).symm = rowFlipIso n := by rfl

/-- Horizontal reflection `(r, c) ↦ (r, n - 1 - c)` as a graph automorphism of
`rectGridGraph 3 n`. -/
@[expose] def colFlipIso (n : ℕ) : rectGridGraph 3 n ≃g rectGridGraph 3 n where
  toFun u := (u.1, u.2.rev)
  invFun u := (u.1, u.2.rev)
  left_inv u := Prod.ext rfl (Fin.rev_rev u.2)
  right_inv u := Prod.ext rfl (Fin.rev_rev u.2)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, Fin.val_rev]
    have hu := u.2.isLt; have hv := v.2.isLt
    omega

@[simp]
theorem colFlipIso_apply {n : ℕ} (u : Fin 3 × Fin n) :
    colFlipIso n u = (u.1, u.2.rev) := by rfl

@[simp]
theorem colFlipIso_symm (n : ℕ) : (colFlipIso n).symm = colFlipIso n := by rfl

/-- Lift a graph automorphism `φ : rectGridGraph 3 n ≃g rectGridGraph 3 n` to an automorphism of
`(rectGridGraph 3 n).reComMetagraph Finset.univ n`. -/
def mapUnivReComIso {n : ℕ} (φ : rectGridGraph 3 n ≃g rectGridGraph 3 n) :
    (rectGridGraph 3 n).reComMetagraph Finset.univ n ≃g
      (rectGridGraph 3 n).reComMetagraph Finset.univ n := by
  have huniv : (Finset.univ : Finset (Fin 3 × Fin n)).map φ.toEquiv.toEmbedding = Finset.univ :=
    Finset.map_univ_equiv φ.toEquiv
  exact (reComMetagraphIso φ Finset.univ n).trans
    { toFun := fun P ↦ ⟨P.1.copy huniv, fun D hD ↦ by
        rw [Finpartition.copy_parts] at hD
        simpa only [huniv] using P.2 D hD⟩
      invFun := fun P ↦ ⟨P.1.copy huniv.symm, fun D hD ↦ by
        rw [Finpartition.copy_parts] at hD
        simpa only [huniv] using P.2 D hD⟩
      left_inv := fun P ↦ Subtype.ext (Finpartition.ext (by simp))
      right_inv := fun P ↦ Subtype.ext (Finpartition.ext (by simp))
      map_rel_iff' := by
        intro P₁ P₂
        have hne_iff : P₁.1.copy huniv ≠ P₂.1.copy huniv ↔ P₁.1 ≠ P₂.1 :=
          not_congr ⟨fun h ↦ Finpartition.ext (by
            simpa only [Finpartition.copy_parts] using congrArg Finpartition.parts h),
            fun h ↦ Finpartition.ext (by simp [h])⟩
        simp only [Equiv.coe_fn_mk, reComMetagraph_adj, isReComStep_def,
          Finpartition.copy_parts, hne_iff] }

@[simp]
theorem mapUnivReComIso_parts {n : ℕ} (φ : rectGridGraph 3 n ≃g rectGridGraph 3 n)
    (P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}) :
    (mapUnivReComIso φ P).1.parts =
      P.1.parts.map (Finset.mapEmbedding φ.toEquiv.toEmbedding).toEmbedding := by rfl

/-- Action of `rowFlipIso` on `n`-districtings of `Fin 3 × Fin n`. -/
abbrev rowFlipDistricting {n : ℕ} := mapUnivReComIso (rowFlipIso n)

/-- Action of `colFlipIso` on `n`-districtings of `Fin 3 × Fin n`. -/
abbrev colFlipDistricting {n : ℕ} := mapUnivReComIso (colFlipIso n)

/-! ### 2. Connectedness of Row Segments and Canonical Horizontal Row Districting -/

lemma reachable_in_rowSeg {n : ℕ} {D : Finset (Fin 3 × Fin n)} {r : Fin 3}
    {c₁ c₂ : ℕ} (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ < n)
    (hsub : ∀ c : ℕ, (hc : c < n) → c₁ ≤ c → c ≤ c₂ → (r, ⟨c, hc⟩) ∈ D) :
    ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Reachable
      ⟨(r, ⟨c₁, by omega⟩), hsub c₁ (by omega) le_rfl hc₁⟩
      ⟨(r, ⟨c₂, hc₂⟩), hsub c₂ hc₂ hc₁ le_rfl⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, c₂ = c₁ + k := ⟨c₂ - c₁, by omega⟩
  induction k with
  | zero => exact .rfl
  | succ k ih =>
    have hk_lt : c₁ + k < n := by omega
    have hprev := ih (Nat.le_add_right c₁ k) hk_lt
      (fun c hc hlo hhi ↦ hsub c hc hlo (by omega))
    have hadj : ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Adj
        ⟨(r, ⟨c₁ + k, hk_lt⟩), hsub (c₁ + k) hk_lt (Nat.le_add_right _ _) (by omega)⟩
        ⟨(r, ⟨c₁ + (k + 1), hc₂⟩), hsub (c₁ + (k + 1)) hc₂ (Nat.le_add_right _ _) le_rfl⟩ := by
      change (rectGridGraph 3 n).Adj (r, ⟨c₁ + k, hk_lt⟩) (r, ⟨c₁ + (k + 1), hc₂⟩)
      rw [rectGridGraph_adj_iff]
      exact .inl ⟨rfl, .inl (by simp [Nat.add_assoc])⟩
    exact hprev.trans hadj.reachable

/-- Any nonempty contiguous row segment `rowSeg n r lo hi` (`lo < hi ≤ n`) induces a connected
subgraph of `rectGridGraph 3 n`. -/
theorem connected_induce_rowSeg {n : ℕ} (r : Fin 3) {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ n) :
    ((rectGridGraph 3 n).induce
      ((rowSeg n r lo hi : Finset _) : Set (Fin 3 × Fin n))).Connected := by
  have hmem₀ : (r, ⟨lo, by omega⟩) ∈ rowSeg n r lo hi := by simp [hlo]
  refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨(r, ⟨lo, by omega⟩), hmem₀⟩, ?_⟩
  rintro ⟨⟨r', c⟩, hu⟩
  have hu' := mem_rowSeg.mp hu
  dsimp only at hu'
  rcases hu' with ⟨rfl, hle, _⟩
  exact reachable_in_rowSeg hle c.isLt (fun k _ hk1 hk2 ↦ by simp; omega)

theorem connected_induce_thinRectRow {n : ℕ} (hn : 1 ≤ n) (r : Fin 3) :
    ((rectGridGraph 3 n).induce
      ((thinRectRow n r : Finset _) : Set (Fin 3 × Fin n))).Connected := by
  have heq : thinRectRow n r = rowSeg n r 0 n := by ext u; simp [u.2.isLt]
  rw [heq]
  exact connected_induce_rowSeg r (by omega) le_rfl

private lemma disjoint_thinRectRow {n : ℕ} {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    Disjoint (thinRectRow n r₁) (thinRectRow n r₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  exact hne ((mem_thinRectRow.mp h1).symm.trans (mem_thinRectRow.mp h2))

/-- Canonical `3`-row districting `{{r} ×ˢ univ | r : Fin 3}` of `Fin 3 × Fin n` for `n ≥ 1`
(`Connectivity_full_revision.tex:894`). -/
def horizontalRowDistricting (n : ℕ) (hn : 1 ≤ n) :
    {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P} :=
  ⟨{ parts := {thinRectRow n 0, thinRectRow n 1, thinRectRow n 2}
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       intro A hA B hB hAB
       simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
         Set.mem_singleton_iff] at hA hB
       change Disjoint A B
       rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
         first | exact (hAB rfl).elim | exact disjoint_thinRectRow (by decide)
     sup_parts := by
       ext ⟨r, c⟩
       simp only [Finset.sup_insert, Finset.sup_singleton, id_eq,
         Finset.mem_union, mem_thinRectRow, Finset.mem_univ, iff_true]
       fin_cases r <;> simp
     bot_notMem := by
       simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
       rintro (h | h | h) <;>
         { have hc : (∅ : Finset (Fin 3 × Fin n)).card = n := h ▸ card_thinRectRow n _
           simp at hc; omega } },
   by
     intro D hD
     simp only [Finset.mem_insert, Finset.mem_singleton] at hD
     rcases hD with rfl | rfl | rfl <;>
       exact ⟨connected_induce_thinRectRow hn _, card_thinRectRow n _⟩⟩

@[simp]
theorem horizontalRowDistricting_parts (n : ℕ) (hn : 1 ≤ n) :
    (horizontalRowDistricting n hn).1.parts =
      {thinRectRow n 0, thinRectRow n 1, thinRectRow n 2} := by rfl

private lemma map_rowFlip_thinRectRow (n : ℕ) (r : Fin 3) :
    (thinRectRow n r).map (rowFlipIso n).toEquiv.toEmbedding = thinRectRow n r.rev := by
  ext ⟨r', c⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_thinRectRow]
  constructor
  · rintro ⟨⟨r₀, c₀⟩, hr₀, heq⟩
    change (r₀.rev, c₀) = (r', c) at heq
    obtain ⟨h1, _⟩ := Prod.mk.inj heq
    dsimp only at hr₀
    rw [← h1, hr₀]
  · intro hr'
    refine ⟨(r'.rev, c), ?_, Prod.ext (Fin.rev_rev r') rfl⟩
    dsimp only
    rw [hr', Fin.rev_rev]

private lemma map_colFlip_thinRectRow (n : ℕ) (r : Fin 3) :
    (thinRectRow n r).map (colFlipIso n).toEquiv.toEmbedding = thinRectRow n r := by
  ext ⟨r', c⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_thinRectRow]
  constructor
  · rintro ⟨⟨r₀, c₀⟩, hr₀, heq⟩
    change (r₀, c₀.rev) = (r', c) at heq
    obtain ⟨h1, _⟩ := Prod.mk.inj heq
    exact h1.symm.trans hr₀
  · intro hr'
    exact ⟨(r', c.rev), hr', Prod.ext rfl (Fin.rev_rev c)⟩

@[simp]
theorem rowFlipDistricting_horizontalRows (n : ℕ) (hn : 1 ≤ n) :
    rowFlipDistricting (horizontalRowDistricting n hn) = horizontalRowDistricting n hn := by
  apply Subtype.ext; apply Finpartition.ext
  ext D
  simp only [mapUnivReComIso_parts, horizontalRowDistricting_parts, Finset.mem_map,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_insert,
    Finset.mem_singleton]
  have r0 : (0 : Fin 3).rev = 2 := by decide
  have r1 : (1 : Fin 3).rev = 1 := by decide
  have r2 : (2 : Fin 3).rev = 0 := by decide
  constructor
  · rintro ⟨A, rfl | rfl | rfl, rfl⟩
    · rw [map_rowFlip_thinRectRow, r0]; exact .inr (.inr rfl)
    · rw [map_rowFlip_thinRectRow, r1]; exact .inr (.inl rfl)
    · rw [map_rowFlip_thinRectRow, r2]; exact .inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨thinRectRow n 2, .inr (.inr rfl), by rw [map_rowFlip_thinRectRow, r2]⟩
    · exact ⟨thinRectRow n 1, .inr (.inl rfl), by rw [map_rowFlip_thinRectRow, r1]⟩
    · exact ⟨thinRectRow n 0, .inl rfl, by rw [map_rowFlip_thinRectRow, r0]⟩

@[simp]
theorem colFlipDistricting_horizontalRows (n : ℕ) (hn : 1 ≤ n) :
    colFlipDistricting (horizontalRowDistricting n hn) = horizontalRowDistricting n hn := by
  apply Subtype.ext; apply Finpartition.ext
  ext D
  simp only [mapUnivReComIso_parts, horizontalRowDistricting_parts, Finset.mem_map,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨A, rfl | rfl | rfl, rfl⟩ <;> rw [map_colFlip_thinRectRow] <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨thinRectRow n 0, .inl rfl, map_colFlip_thinRectRow n 0⟩
    · exact ⟨thinRectRow n 1, .inr (.inl rfl), map_colFlip_thinRectRow n 1⟩
    · exact ⟨thinRectRow n 2, .inr (.inr rfl), map_colFlip_thinRectRow n 2⟩

lemma reachable_horizontalRows_of_rowFlip {n : ℕ} {hn : 1 ≤ n}
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    (h : ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      (rowFlipDistricting P) (horizontalRowDistricting n hn)) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  obtain ⟨w⟩ := h
  have h1 : rowFlipDistricting.symm.toHom (rowFlipDistricting P) = P :=
    rowFlipDistricting.symm_apply_apply P
  have h2 : rowFlipDistricting.symm.toHom (horizontalRowDistricting n hn) =
      horizontalRowDistricting n hn :=
    rowFlipDistricting.symm_apply_eq.mpr (rowFlipDistricting_horizontalRows n hn).symm
  exact ⟨(w.map rowFlipDistricting.symm.toHom).copy h1 h2⟩

lemma reachable_horizontalRows_of_colFlip {n : ℕ} {hn : 1 ≤ n}
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    (h : ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      (colFlipDistricting P) (horizontalRowDistricting n hn)) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  obtain ⟨w⟩ := h
  have h1 : colFlipDistricting.symm.toHom (colFlipDistricting P) = P :=
    colFlipDistricting.symm_apply_apply P
  have h2 : colFlipDistricting.symm.toHom (horizontalRowDistricting n hn) =
      horizontalRowDistricting n hn :=
    colFlipDistricting.symm_apply_eq.mpr (colFlipDistricting_horizontalRows n hn).symm
  exact ⟨(w.map colFlipDistricting.symm.toHom).copy h1 h2⟩

/-! ### 3. General 3-District ReCom Step Constructor and Row-Interval Connectedness -/

/-- Construct a `3`-part `Finpartition` of `Finset.univ` from three pairwise disjoint nonempty
finsets whose union is `Finset.univ`. -/
def mkThreePartPartition {n : ℕ} (A B C : Finset (Fin 3 × Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) where
  parts := {A, B, C}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact (hXY rfl).elim
    · exact hdAB
    · exact hdAC
    · exact hdAB.symm
    · exact (hXY rfl).elim
    · exact hdBC
    · exact hdAC.symm
    · exact hdBC.symm
    · exact (hXY rfl).elim
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq, id_eq]
    change A ∪ (B ∪ C) = Finset.univ
    rw [← Finset.union_assoc, hunion]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hA.ne_empty rfl
    · exact hB.ne_empty rfl
    · exact hC.ne_empty rfl

@[simp]
theorem mkThreePartPartition_parts {n : ℕ} (A B C : Finset (Fin 3 × Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ) :
    (mkThreePartPartition A B C hA hB hC hdAB hdAC hdBC hunion).parts = {A, B, C} := by rfl

lemma ne_of_card_triple_eq_three {α : Type*} [DecidableEq α] {A B C : α}
    (h : ({A, B, C} : Finset α).card = 3) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun hbc ↦ ?_⟩
  · subst hab
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self A _)] at h
    have hle := Finset.card_insert_le A {C}
    rw [Finset.card_singleton] at hle; omega
  · subst hac
    have hm : A ∈ ({B, A} : Finset α) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self A)
    change (insert A ({B, A} : Finset α)).card = 3 at h
    rw [Finset.insert_eq_of_mem hm] at h
    have hle := Finset.card_insert_le B {A}
    rw [Finset.card_singleton] at hle; omega
  · subst hbc
    have h2 : ({B, B} : Finset α) = {B} := Finset.insert_eq_of_mem (Finset.mem_singleton_self B)
    change (insert A ({B, B} : Finset α)).card = 3 at h
    rw [h2] at h
    have hle := Finset.card_insert_le A {B}
    rw [Finset.card_singleton] at hle; omega

/-- Extract the three pairwise distinct, pairwise disjoint parts of `P` once one part `R ∈ P.parts`
is chosen. -/
lemma exists_other_two_parts_thin_rectangle {n : ℕ} (hn : 1 ≤ n)
    {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n))}
    (hP : (rectGridGraph 3 n).IsDistricting Finset.univ n P)
    {R : Finset (Fin 3 × Fin n)} (hR : R ∈ P.parts) :
    ∃ G B : Finset (Fin 3 × Fin n),
      P.parts = {R, G, B} ∧ R ≠ G ∧ R ≠ B ∧ G ≠ B ∧
      Disjoint R G ∧ Disjoint R B ∧ Disjoint G B ∧
      R ∪ G ∪ B = Finset.univ := by
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn hP
  have hcard2 : (P.parts.erase R).card = 2 := by
    rw [Finset.card_erase_of_mem hR, hcard3]
  obtain ⟨G, B, hGB, herase⟩ := Finset.card_eq_two.mp hcard2
  have hG_er : G ∈ P.parts.erase R := by rw [herase]; simp
  have hB_er : B ∈ P.parts.erase R := by rw [herase]; simp
  have hRG : R ≠ G := (Finset.mem_erase.mp hG_er).1.symm
  have hRB : R ≠ B := (Finset.mem_erase.mp hB_er).1.symm
  have hG : G ∈ P.parts := Finset.mem_of_mem_erase hG_er
  have hB : B ∈ P.parts := Finset.mem_of_mem_erase hB_er
  have hparts : P.parts = {R, G, B} := by
    rw [← Finset.insert_erase hR, herase]
  have hunion : R ∪ G ∪ B = Finset.univ := by
    have hsup := P.sup_parts
    rw [hparts, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
      id_eq, id_eq, id_eq] at hsup
    change R ∪ (G ∪ B) = Finset.univ at hsup
    rwa [← Finset.union_assoc] at hsup
  exact ⟨G, B, hparts, hRG, hRB, hGB, P.disjoint hR hG hRG, P.disjoint hR hB hRB,
    P.disjoint hG hB hGB, hunion⟩

/-- Reachability (in `0` or `1` ReCom steps) when replacing two parts `D₁, D₂` of a `3`-part
districting `{D₁, D₂, F}` whose union `D₁ ∪ D₂` is connected by a new connected balanced
bipartition `D₁', D₂'` of `D₁ ∪ D₂`. -/
lemma reachable_reCom_swap_thin_rectangle {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {D₁ D₂ F D₁' D₂' : Finset (Fin 3 × Fin n)}
    (hparts : P.1.parts = {D₁, D₂, F})
    (hUconn : ((rectGridGraph 3 n).induce ((D₁ ∪ D₂ : Finset _) : Set _)).Connected)
    (hdisj' : Disjoint D₁' D₂')
    (hunion' : D₁' ∪ D₂' = D₁ ∪ D₂)
    (hconn₁' : ((rectGridGraph 3 n).induce (D₁' : Set _)).Connected)
    (hconn₂' : ((rectGridGraph 3 n).induce (D₂' : Set _)).Connected)
    (hc₁' : D₁'.card = n) (hc₂' : D₂'.card = n) :
    ∃ Q : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
        (rectGridGraph 3 n).IsDistricting Finset.univ n P},
      Q.1.parts = {D₁', D₂', F} ∧
      ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable P Q := by
  have hcard3 := card_parts_eq_three_of_isDistricting_thin_rectangle hn P.2
  rw [hparts] at hcard3
  obtain ⟨h12, h1F, h2F⟩ := ne_of_card_triple_eq_three hcard3
  have hD₁ : D₁ ∈ P.1.parts := by rw [hparts]; simp
  have hD₂ : D₂ ∈ P.1.parts := by rw [hparts]; simp
  have hF : F ∈ P.1.parts := by rw [hparts]; simp
  have hdisj_UF : Disjoint (D₁ ∪ D₂) F :=
    Finset.disjoint_union_left.mpr ⟨P.1.disjoint hD₁ hF h1F, P.1.disjoint hD₂ hF h2F⟩
  rw [← hunion'] at hdisj_UF
  obtain ⟨hd₁F, hd₂F⟩ := Finset.disjoint_union_left.mp hdisj_UF
  have huniv : D₁' ∪ D₂' ∪ F = Finset.univ := by
    rw [hunion']
    have hsup := P.1.sup_parts
    rw [hparts, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
      id_eq, id_eq, id_eq] at hsup
    change D₁ ∪ (D₂ ∪ F) = Finset.univ at hsup
    rwa [← Finset.union_assoc] at hsup
  obtain ⟨⟨x₁, hx₁⟩⟩ := hconn₁'.nonempty
  obtain ⟨⟨x₂, hx₂⟩⟩ := hconn₂'.nonempty
  let Q₀ := mkThreePartPartition D₁' D₂' F ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (P.2.nonempty_part hF)
    hdisj' hd₁F hd₂F huniv
  have hQ₀ : (rectGridGraph 3 n).IsDistricting Finset.univ n Q₀ := by
    intro D hD
    change D ∈ ({D₁', D₂', F} : Finset _) at hD
    rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact ⟨hconn₁', hc₁'⟩
    · rcases Finset.mem_insert.mp hD' with rfl | hD''
      · exact ⟨hconn₂', hc₂'⟩
      · rw [Finset.mem_singleton.mp hD'']; exact P.2 F hF
  let Q : {P // (rectGridGraph 3 n).IsDistricting Finset.univ n P} := ⟨Q₀, hQ₀⟩
  refine ⟨Q, rfl, ?_⟩
  by_cases hPQ : P = Q
  · rw [hPQ]
  · refine Adj.reachable (reComMetagraph_adj_iff.mpr ⟨hPQ, D₁, hD₁, D₂, hD₂, h12,
      exists_adj_between_of_union_connected hUconn (P.1.disjoint hD₁ hD₂ h12)
        (P.2.nonempty_part hD₁) (P.2.nonempty_part hD₂),
      D₁', D₂', hdisj', hunion', hconn₁', hconn₂', hc₁', hc₂', ?_⟩)
    have herase : ((P.1.parts.erase D₁).erase D₂) = {F} := by
      rw [hparts]
      ext X
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hX2, hX1, rfl | rfl | rfl⟩
        · exact (hX1 rfl).elim
        · exact (hX2 rfl).elim
        · rfl
      · rintro rfl
        exact ⟨h2F.symm, h1F.symm, .inr (.inr rfl)⟩
    rw [herase]
    rfl

/-! ### 4. Left/Right Contiguity and Stage 1
(`Connectivity_full_revision.tex:896-928`) -/

/-- A subset `D ⊆ Fin 3 × Fin n` is *left-contiguous* (`Connectivity_full_revision.tex:896`) if
in every row `r`, whenever `(r, c₂) ∈ D` and `c₁ ≤ c₂`, we also have `(r, c₁) ∈ D`. -/
@[expose] def IsLeftContiguous {n : ℕ} (D : Finset (Fin 3 × Fin n)) : Prop :=
  ∀ (r : Fin 3) {c₁ c₂ : Fin n}, c₁ ≤ c₂ → (r, c₂) ∈ D → (r, c₁) ∈ D

/-- A subset `D ⊆ Fin 3 × Fin n` is *right-contiguous* if in every row `r`, whenever
`(r, c₁) ∈ D` and `c₁ ≤ c₂`, we also have `(r, c₂) ∈ D`. -/
@[expose] def IsRightContiguous {n : ℕ} (D : Finset (Fin 3 × Fin n)) : Prop :=
  ∀ (r : Fin 3) {c₁ c₂ : Fin n}, c₁ ≤ c₂ → (r, c₁) ∈ D → (r, c₂) ∈ D

/-- Count of cells of `D` in row `r`. -/
@[expose] def rowCount {n : ℕ} (D : Finset (Fin 3 × Fin n)) (r : Fin 3) : ℕ :=
  (D ∩ thinRectRow n r).card

lemma sum_rowCount {n : ℕ} (D : Finset (Fin 3 × Fin n)) :
    rowCount D 0 + rowCount D 1 + rowCount D 2 = D.card := by
  have hpart : D = (D ∩ thinRectRow n 0) ∪ (D ∩ thinRectRow n 1) ∪ (D ∩ thinRectRow n 2) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_union, Finset.mem_inter, mem_thinRectRow]
    fin_cases r <;> simp
  have hd01 : Disjoint (D ∩ thinRectRow n 0) (D ∩ thinRectRow n 1) := by
    rw [Finset.disjoint_left]; intro u h0 h1
    simp only [Finset.mem_inter, mem_thinRectRow] at h0 h1
    exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hd012 : Disjoint ((D ∩ thinRectRow n 0) ∪ (D ∩ thinRectRow n 1)) (D ∩ thinRectRow n 2) := by
    rw [Finset.disjoint_left]; intro u h01 h2
    simp only [Finset.mem_union, Finset.mem_inter, mem_thinRectRow] at h01 h2
    rcases h01 with ⟨_, h0⟩ | ⟨_, h1⟩
    · exact absurd (h0.symm.trans h2.2) (by decide)
    · exact absurd (h1.symm.trans h2.2) (by decide)
  calc rowCount D 0 + rowCount D 1 + rowCount D 2
      = ((D ∩ thinRectRow n 0) ∪ (D ∩ thinRectRow n 1)).card + (D ∩ thinRectRow n 2).card := by
          rw [Finset.card_union_of_disjoint hd01]; rfl
    _ = D.card := by rw [← Finset.card_union_of_disjoint hd012, ← hpart]

lemma rowCount_le {n : ℕ} (D : Finset (Fin 3 × Fin n)) (r : Fin 3) :
    rowCount D r ≤ n := by
  calc (D ∩ thinRectRow n r).card ≤ (thinRectRow n r).card :=
        Finset.card_le_card Finset.inter_subset_right
    _ = n := card_thinRectRow n r

lemma row_inter_eq_rowSeg_of_isLeftContiguous {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hD : IsLeftContiguous D) (r : Fin 3) :
    D ∩ thinRectRow n r = rowSeg n r 0 (rowCount D r) := by
  by_cases hne : (D ∩ thinRectRow n r).Nonempty
  · let S := (D ∩ thinRectRow n r).image fun u ↦ u.2.1
    have hSne : S.Nonempty := hne.image _
    obtain ⟨⟨r₀, c_max⟩, hc_max_mem, hm_eq⟩ := Finset.mem_image.mp (S.max'_mem hSne)
    have hr₀ : r₀ = r := mem_thinRectRow.mp (Finset.mem_inter.mp hc_max_mem).2
    have hc_max_D : (r, c_max) ∈ D := hr₀ ▸ (Finset.mem_inter.mp hc_max_mem).1
    have heq_seg : D ∩ thinRectRow n r = rowSeg n r 0 (c_max.1 + 1) := by
      ext ⟨r', c⟩
      simp only [Finset.mem_inter, mem_thinRectRow, mem_rowSeg, Nat.zero_le, true_and]
      refine ⟨fun ⟨hcD, hr'⟩ ↦ ⟨hr', ?_⟩, fun ⟨hr', hlt⟩ ↦ ⟨?_, hr'⟩⟩
      · have hcS : c.1 ∈ S := Finset.mem_image.mpr ⟨(r, c), by simp [hr' ▸ hcD], rfl⟩
        have hle : c.1 ≤ S.max' hSne := S.le_max' c.1 hcS
        dsimp only at hm_eq; omega
      · exact hr'.symm ▸ hD r (Fin.le_def.mpr (by omega)) hc_max_D
    have hcnt : rowCount D r = c_max.1 + 1 := by
      rw [rowCount, heq_seg, card_rowSeg r (by have := c_max.isLt; omega)]; omega
    rw [hcnt, heq_seg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcnt : rowCount D r = 0 := by rw [rowCount, hne, Finset.card_empty]
    rw [hne, hcnt]
    ext u; simp

lemma row_inter_eq_rowSeg_of_isRightContiguous {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hD : IsRightContiguous D) (r : Fin 3) :
    D ∩ thinRectRow n r = rowSeg n r (n - rowCount D r) n := by
  by_cases hne : (D ∩ thinRectRow n r).Nonempty
  · let S := (D ∩ thinRectRow n r).image fun u ↦ u.2.1
    have hSne : S.Nonempty := hne.image _
    obtain ⟨⟨r₀, c_min⟩, hc_min_mem, hm_eq⟩ := Finset.mem_image.mp (S.min'_mem hSne)
    have hr₀ : r₀ = r := mem_thinRectRow.mp (Finset.mem_inter.mp hc_min_mem).2
    have hc_min_D : (r, c_min) ∈ D := hr₀ ▸ (Finset.mem_inter.mp hc_min_mem).1
    have heq_seg : D ∩ thinRectRow n r = rowSeg n r c_min.1 n := by
      ext ⟨r', c⟩
      simp only [Finset.mem_inter, mem_thinRectRow, mem_rowSeg, c.isLt, and_true]
      refine ⟨fun ⟨hcD, hr'⟩ ↦ ⟨hr', ?_⟩, fun ⟨hr', hle⟩ ↦ ⟨?_, hr'⟩⟩
      · have hle' := S.min'_le c.1 (Finset.mem_image.mpr ⟨(r, c), by simp [hr' ▸ hcD], rfl⟩)
        dsimp only at hm_eq; omega
      · exact hr'.symm ▸ hD r (Fin.le_def.mpr hle) hc_min_D
    have hcnt : rowCount D r = n - c_min.1 := by
      rw [rowCount, heq_seg, card_rowSeg r le_rfl]
    have hsub : n - rowCount D r = c_min.1 := by have := c_min.isLt; omega
    rw [hsub, heq_seg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcnt : rowCount D r = 0 := by rw [rowCount, hne, Finset.card_empty]
    rw [hne, hcnt, Nat.sub_zero]
    ext u; simp [Nat.not_le_of_gt u.2.isLt]

lemma isRightContiguous_compl_of_isLeftContiguous {n : ℕ} {R : Finset (Fin 3 × Fin n)}
    (hR : IsLeftContiguous R) :
    IsRightContiguous (Finset.univ \ R) := by
  intro r c₁ c₂ hle hc₁
  rw [Finset.mem_sdiff] at hc₁ ⊢
  exact ⟨Finset.mem_univ _, fun hc₂ ↦ hc₁.2 (hR r hle hc₂)⟩

lemma isLeftContiguous_map_rowFlip {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hD : IsLeftContiguous D) :
    IsLeftContiguous (D.map (rowFlipIso n).toEquiv.toEmbedding) := by
  intro r c₁ c₂ hle hc₂
  simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hc₂ ⊢
  obtain ⟨⟨r₀, c₀⟩, hr₀, heq⟩ := hc₂
  change (r₀.rev, c₀) = (r, c₂) at heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  subst h2
  exact ⟨(r₀, c₁), hD r₀ hle hr₀, Prod.ext h1 rfl⟩

/-- Connectedness criterion for a `3`-row union of horizontal segments
`rowSeg n 0 a₀ b₀ ∪ rowSeg n 1 a₁ b₁ ∪ rowSeg n 2 a₂ b₂`. -/
lemma connected_three_rowSegs {n : ℕ} {a₀ b₀ a₁ b₁ a₂ b₂ : ℕ}
    (hb₀ : b₀ ≤ n) (hb₁ : b₁ ≤ n) (hb₂ : b₂ ≤ n)
    (hne : a₀ < b₀ ∨ a₁ < b₁ ∨ a₂ < b₂)
    (hno_gap : a₀ < b₀ → a₂ < b₂ → a₁ < b₁)
    (hov01 : a₀ < b₀ → a₁ < b₁ → max a₀ a₁ < min b₀ b₁)
    (hov12 : a₁ < b₁ → a₂ < b₂ → max a₁ a₂ < min b₁ b₂) :
    ((rectGridGraph 3 n).induce
      (((rowSeg n 0 a₀ b₀ ∪ rowSeg n 1 a₁ b₁ ∪ rowSeg n 2 a₂ b₂) : Finset _) :
        Set (Fin 3 × Fin n))).Connected := by
  have adj01 : ∀ c (hc : c < n),
      (rectGridGraph 3 n).Adj (0, ⟨c, hc⟩) (1, ⟨c, hc⟩) := fun c hc ↦ by
    rw [rectGridGraph_adj_iff]; exact .inr ⟨rfl, .inl rfl⟩
  have adj12 : ∀ c (hc : c < n),
      (rectGridGraph 3 n).Adj (1, ⟨c, hc⟩) (2, ⟨c, hc⟩) := fun c hc ↦ by
    rw [rectGridGraph_adj_iff]; exact .inr ⟨rfl, .inl rfl⟩
  by_cases h1 : a₁ < b₁
  · have hS1 : ((rectGridGraph 3 n).induce ((rowSeg n 1 a₁ b₁ : Finset _) : Set _)).Connected :=
      connected_induce_rowSeg 1 h1 hb₁
    have h01 : ((rectGridGraph 3 n).induce
        (((rowSeg n 0 a₀ b₀ ∪ rowSeg n 1 a₁ b₁) : Finset _) : Set _)).Connected := by
      by_cases h0 : a₀ < b₀
      · let c := max a₀ a₁
        have hc_lt : c < min b₀ b₁ := hov01 h0 h1
        have hc_n : c < n := by omega
        exact connected_union_of_adj_between (connected_induce_rowSeg 0 h0 hb₀) hS1
          (by simp [c]; omega) (by simp [c]; omega) (adj01 c hc_n)
      · have he0 : rowSeg n 0 a₀ b₀ = ∅ := by
          ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
        rw [he0, Finset.empty_union]; exact hS1
    by_cases h2 : a₂ < b₂
    · let c := max a₁ a₂
      have hc_lt : c < min b₁ b₂ := hov12 h1 h2
      have hc_n : c < n := by omega
      exact connected_union_of_adj_between h01 (connected_induce_rowSeg 2 h2 hb₂)
        (Finset.mem_union_right _ (by simp [c]; omega)) (by simp [c]; omega) (adj12 c hc_n)
    · have he2 : rowSeg n 2 a₂ b₂ = ∅ := by
        ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
      rw [he2, Finset.union_empty]; exact h01
  · have he1 : rowSeg n 1 a₁ b₁ = ∅ := by
      ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
    rcases hne with h0 | h1' | h2
    · have he2 : rowSeg n 2 a₂ b₂ = ∅ := by
        have := mt (hno_gap h0) h1
        ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
      rw [he1, he2, Finset.union_empty, Finset.union_empty]
      exact connected_induce_rowSeg 0 h0 hb₀
    · exact (h1 h1').elim
    · have he0 : rowSeg n 0 a₀ b₀ = ∅ := by
        have : ¬ a₀ < b₀ := fun h0 ↦ h1 (hno_gap h0 h2)
        ext u; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
      rw [he0, he1, Finset.union_empty, Finset.empty_union]
      exact connected_induce_rowSeg 2 h2 hb₂

lemma decompose_rows {n : ℕ} (D : Finset (Fin 3 × Fin n)) :
    D = (D ∩ thinRectRow n 0) ∪ (D ∩ thinRectRow n 1) ∪ (D ∩ thinRectRow n 2) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_inter, mem_thinRectRow]
  fin_cases r <;> simp

/-- If one row `thinRectRow n 0` is already a part of `P`, then `P` reaches
`horizontalRowDistricting n hn` in at most one ReCom move (`Connectivity_full_revision.tex:913`). -/
theorem reachable_horizontalRows_of_row0_mem {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    (hrow0 : thinRectRow n 0 ∈ P.1.parts) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  let F : Finset (Finset (Fin 3 × Fin n)) := {thinRectRow n 0}
  have hFP : F ⊆ P.1.parts := Finset.singleton_subset_iff.mpr hrow0
  have hFH : F ⊆ (horizontalRowDistricting n hn).1.parts := by simp [F]
  refine reachable_insert_fixed_parts F hFP hFH ?_
  have hcard : ((Finset.univ : Finset (Fin 3 × Fin n)) \ F.biUnion id).card = 2 * n := by
    have hbi : F.biUnion id = thinRectRow n 0 := by simp [F]
    rw [hbi, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      card_thinRectRow]
    omega
  exact (connected_reComMetagraph_two_districts hcard
    ⟨restrictDistricting P F hFP⟩).preconnected _ _

/-- Core Stage 1 lemma under the symmetry-normalized assumption
`rowCount (Finset.univ \ R) 2 ≤ rowCount (Finset.univ \ R) 0`. -/
private lemma reachable_horizontalRows_of_isLeftContiguous_ge {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {R : Finset (Fin 3 × Fin n)} (hR : R ∈ P.1.parts) (hRleft : IsLeftContiguous R)
    (hge : rowCount (Finset.univ \ R) 2 ≤ rowCount (Finset.univ \ R) 0) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  by_cases hAlready : P = horizontalRowDistricting n hn
  · rw [hAlready]
  obtain ⟨G, B, hparts, hRG, hRB, hGB, hdRG, hdRB, hdGB, huniv⟩ :=
    exists_other_two_parts_thin_rectangle hn P.2 hR
  by_cases hRrow1 : R = thinRectRow n 1
  · exfalso
    apply hAlready
    have hGB_sub : G ∪ B = thinRectRow n 0 ∪ thinRectRow n 2 := by
      ext ⟨r, c⟩
      have hu : (r, c) ∈ R ∪ G ∪ B := huniv ▸ Finset.mem_univ _
      rw [hRrow1] at hu hdRG hdRB
      simp only [Finset.mem_union, mem_thinRectRow] at hu ⊢
      fin_cases r
      · refine ⟨fun _ ↦ .inl rfl, fun _ ↦ ?_⟩
        rcases hu with (h | h) | h
        · exact absurd h (by decide)
        · exact .inl h
        · exact .inr h
      · refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h1 ↦ absurd h1 (by decide))
          (fun h2 ↦ absurd h2 (by decide))⟩
        rcases h with hG | hB
        · exact (Finset.disjoint_right.mp hdRG hG (by simp)).elim
        · exact (Finset.disjoint_right.mp hdRB hB (by simp)).elim
      · refine ⟨fun _ ↦ .inr rfl, fun _ ↦ ?_⟩
        rcases hu with (h | h) | h
        · exact absurd h (by decide)
        · exact .inl h
        · exact .inr h
    have no_cross : ∀ u ∈ thinRectRow n 0, ∀ v ∈ thinRectRow n 2,
        ¬ (rectGridGraph 3 n).Adj u v := by
      intro u hu v hv hadj
      rw [mem_thinRectRow] at hu hv
      rw [rectGridGraph_adj, rectGridDist_def, hu, hv] at hadj
      have : ((0 : Fin 3) : ℤ) = 0 ∧ ((2 : Fin 3) : ℤ) = 2 := ⟨rfl, rfl⟩
      omega
    obtain ⟨x, hxG⟩ := P.2.nonempty_part (by rw [hparts]; simp : G ∈ P.1.parts)
    have hx02 : x ∈ thinRectRow n 0 ∪ thinRectRow n 2 := hGB_sub ▸ Finset.mem_union_left B hxG
    have walk_stays : ∀ {D X Y : Finset (Fin 3 × Fin n)},
        ((rectGridGraph 3 n).induce (D : Set _)).Connected → D ⊆ X ∪ Y →
        (∀ u ∈ X, ∀ v ∈ Y, ¬ (rectGridGraph 3 n).Adj u v) → x ∈ D → x ∈ X → D ⊆ X := by
      intro D X Y hconn hsub hno hxD hxX y hyD
      obtain ⟨p⟩ := hconn ⟨x, hxD⟩ ⟨y, hyD⟩
      suffices key : ∀ {a b : ↥(D : Set _)} (q : ((rectGridGraph 3 n).induce (D : Set _)).Walk a b),
          a.1 ∈ X → b.1 ∈ X from key p hxX
      intro _ _ q; induction q with
      | nil => exact id
      | @cons a w _ haw _ ih =>
        exact fun ha ↦ ih ((Finset.mem_union.mp (hsub w.2)).resolve_right
          fun hwY ↦ hno a.1 ha w.1 hwY haw)
    have hGconn := P.2.connected_part (by rw [hparts]; simp : G ∈ P.1.parts)
    have hGcard := P.2.card_part (by rw [hparts]; simp : G ∈ P.1.parts)
    have hd02 : Disjoint (thinRectRow n 0) (thinRectRow n 2) := disjoint_thinRectRow (by decide)
    rcases Finset.mem_union.mp hx02 with hx0 | hx2
    · have hG0 : G = thinRectRow n 0 := Finset.eq_of_subset_of_card_le
        (walk_stays hGconn (hGB_sub ▸ Finset.subset_union_left) no_cross hxG hx0)
        (by rw [hGcard, card_thinRectRow])
      have hB2 : B = thinRectRow n 2 := by
        rw [← Finset.union_sdiff_cancel_left hdGB, hGB_sub, hG0,
          Finset.union_sdiff_cancel_left hd02]
      apply Subtype.ext; apply Finpartition.ext
      rw [hparts, hRrow1, hG0, hB2, horizontalRowDistricting_parts]
      ext X; simp; tauto
    · have hG2 : G = thinRectRow n 2 := Finset.eq_of_subset_of_card_le
        (walk_stays hGconn (by rw [Finset.union_comm]; exact hGB_sub ▸ Finset.subset_union_left)
          (fun u hu v hv h ↦ no_cross v hv u hu h.symm) hxG hx2)
        (by rw [hGcard, card_thinRectRow])
      have hB0 : B = thinRectRow n 0 := by
        rw [← Finset.union_sdiff_cancel_left hdGB, hGB_sub, hG2,
          Finset.union_sdiff_cancel_right hd02]
      apply Subtype.ext; apply Finpartition.ext
      rw [hparts, hRrow1, hG2, hB0, horizontalRowDistricting_parts]
      ext X; simp; tauto
  let U := G ∪ B
  have hU_eq : U = Finset.univ \ R := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun h hxR ↦ h.elim (Finset.disjoint_left.mp hdRG hxR)
      (Finset.disjoint_left.mp hdRB hxR), fun hxR ↦ ?_⟩
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with hxRG | hxB
    · exact .inl ((Finset.mem_union.mp hxRG).resolve_left hxR)
    · exact .inr hxB
  have hUright : IsRightContiguous U := hU_eq ▸ isRightContiguous_compl_of_isLeftContiguous hRleft
  have hUcard : U.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdGB,
      P.2.card_part (by rw [hparts]; simp), P.2.card_part (by rw [hparts]; simp), two_mul]
  set u₀ := rowCount U 0
  set u₁ := rowCount U 1
  set u₂ := rowCount U 2
  have hu_sum : u₀ + u₁ + u₂ = 2 * n := hUcard ▸ sum_rowCount U
  have hu₀_le : u₀ ≤ n := rowCount_le U 0
  have hu₁_le : u₁ ≤ n := rowCount_le U 1
  have hu₂_le : u₂ ≤ n := rowCount_le U 2
  have hge' : u₂ ≤ u₀ := by simpa only [u₀, u₂, hU_eq] using hge
  have hu₁_pos : 0 < u₁ := by
    by_contra hu₁0
    have hu₁_eq : u₁ = 0 := by omega
    have hRcard : R.card = n := P.2.card_part hR
    have hrow1_sub : thinRectRow n 1 ⊆ R := by
      intro x hx1
      by_contra hxR
      have hxU : x ∈ U ∩ thinRectRow n 1 := Finset.mem_inter.mpr
        ⟨hU_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxR⟩, hx1⟩
      have hpos : 0 < (U ∩ thinRectRow n 1).card := Finset.card_pos.mpr ⟨x, hxU⟩
      exact absurd hu₁_eq (by dsimp only [u₁, rowCount]; omega)
    exact hRrow1 (Finset.eq_of_subset_of_card_le hrow1_sub (by rw [hRcard, card_thinRectRow])).symm
  have hU_decomp :
      U = rowSeg n 0 (n - u₀) n ∪ rowSeg n 1 (n - u₁) n ∪ rowSeg n 2 (n - u₂) n := by
    conv_lhs => rw [decompose_rows U]
    rw [row_inter_eq_rowSeg_of_isRightContiguous hUright 0,
      row_inter_eq_rowSeg_of_isRightContiguous hUright 1,
      row_inter_eq_rowSeg_of_isRightContiguous hUright 2]
  have hUconn : ((rectGridGraph 3 n).induce (U : Set _)).Connected := by
    rw [hU_decomp]
    exact connected_three_rowSegs le_rfl le_rfl le_rfl
      (.inr (.inl (by omega))) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
  have hu₀_pos : 0 < u₀ := by omega
  let G' := rowSeg n 0 (n - u₀) n ∪ rowSeg n 1 (n - u₁) u₂ ∪ rowSeg n 2 0 0
  let B' := rowSeg n 0 0 0 ∪ rowSeg n 1 u₂ n ∪ rowSeg n 2 (n - u₂) n
  have hrowSeg_empty : ∀ r k, rowSeg n r k k = ∅ := fun r k ↦ by
    ext x; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
  -- Connectedness of R prevents u₁ = n unless R is a single outer row (u₀ = n since u₀ > 0).
  have hu₁_lt_or_u₀_eq_n : u₁ < n ∨ u₀ = n := by
    by_contra hnot
    obtain ⟨hu₁_ge, hu₀_ne⟩ := not_or.mp hnot
    replace hu₁_ge : n ≤ u₁ := Nat.le_of_not_lt hu₁_ge
    have hU1 : U ∩ thinRectRow n 1 = thinRectRow n 1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [card_thinRectRow]; exact hu₁_ge)
    have hno1 : ∀ x ∈ R, x.1 ≠ 1 := fun x hxR hx1 ↦ by
      have hx1_mem : x ∈ thinRectRow n 1 := mem_thinRectRow.mpr hx1
      rw [← hU1] at hx1_mem
      exact (Finset.mem_sdiff.mp (hU_eq ▸ (Finset.mem_inter.mp hx1_mem).1)).2 hxR
    have hR_cnt0 : (R ∩ thinRectRow n 0).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have hsub0 : thinRectRow n 0 ⊆ U ∩ thinRectRow n 0 := fun x hx ↦ by
        refine Finset.mem_inter.mpr ⟨hU_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hx⟩
        intro hxR; have : x ∈ R ∩ thinRectRow n 0 := Finset.mem_inter.mpr ⟨hxR, hx⟩
        rw [h0] at this; exact Finset.notMem_empty x this
      have := Finset.card_le_card hsub0
      rw [card_thinRectRow] at this
      exact hu₀_ne (by dsimp only [u₀, rowCount] at hu₀_le ⊢; omega)
    have hR_cnt2 : (R ∩ thinRectRow n 2).Nonempty := by
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      have hR_sub0 : R ⊆ thinRectRow n 0 := fun x hxR ↦ by
        rcases x with ⟨r, c⟩; fin_cases r
        · simp
        · exact (hno1 (1, c) hxR rfl).elim
        · exfalso
          have : ((2 : Fin 3), c) ∈ R ∩ thinRectRow n 2 := Finset.mem_inter.mpr ⟨hxR, by simp⟩
          rw [h2] at this; exact Finset.notMem_empty _ this
      have hR_eq0 : R = thinRectRow n 0 :=
        Finset.eq_of_subset_of_card_le hR_sub0 (by rw [P.2.card_part hR, card_thinRectRow])
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₀_pos
      obtain ⟨hyU, hy0⟩ := Finset.mem_inter.mp hy
      exact (Finset.mem_sdiff.mp (hU_eq ▸ hyU)).2 (hR_eq0 ▸ hy0)
    obtain ⟨x₀, hx₀⟩ := hR_cnt0
    obtain ⟨x₂, hx₂⟩ := hR_cnt2
    obtain ⟨p⟩ := (P.2.connected_part hR) ⟨x₀, (Finset.mem_inter.mp hx₀).1⟩
      ⟨x₂, (Finset.mem_inter.mp hx₂).1⟩
    suffices stay0 : ∀ {a b : ↥(R : Set (Fin 3 × Fin n))}
        (_ : ((rectGridGraph 3 n).induce (R : Set (Fin 3 × Fin n))).Walk a b),
        a.1.1 = 0 → b.1.1 = 0 by
      have h0 := stay0 p (mem_thinRectRow.mp (Finset.mem_inter.mp hx₀).2)
      have h2 := mem_thinRectRow.mp (Finset.mem_inter.mp hx₂).2
      exact absurd (h0.symm.trans h2) (by decide)
    intro a b q
    induction q with
    | nil => exact id
    | @cons u w _ huw _ ih =>
      intro hu0
      have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hr_eq, _⟩ | ⟨_, hr1 | hr1⟩
      · exact ih (hr_eq.symm.trans hu0)
      · exfalso
        apply hno1 w.1 w.2
        exact Fin.ext (by have : (u.1.1 : ℕ) = 0 := congrArg Fin.val hu0; omega)
      · have : (u.1.1 : ℕ) = 0 := congrArg Fin.val hu0; omega
  have hG'conn : ((rectGridGraph 3 n).induce (G' : Set _)).Connected := by
    refine connected_three_rowSegs le_rfl hu₂_le (by omega) (.inl (by omega))
      (fun _ h2 ↦ by omega)
      (fun _ h1 ↦ by rcases hu₁_lt_or_u₀_eq_n with hlt | heq <;> omega)
      (fun _ h2 ↦ by omega)
  have hB'conn : ((rectGridGraph 3 n).induce (B' : Set _)).Connected := by
    refine connected_three_rowSegs (by omega) le_rfl le_rfl ?_ (fun h0 _ ↦ by omega)
      (fun h0 _ ↦ by omega)
      (fun h1 h2 ↦ by rcases hu₁_lt_or_u₀_eq_n with hlt | heq <;> omega)
    by_cases hu₂_lt : u₂ < n
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))
  have hdisj_G'B' : Disjoint G' B' := by
    rw [Finset.disjoint_left]
    intro ⟨r, c⟩ h1 h2
    simp only [G', B', hrowSeg_empty, Finset.union_empty, Finset.empty_union,
      Finset.mem_union, mem_rowSeg] at h1 h2
    rcases h1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · omega
    · exact absurd h (by decide)
  have hunion_G'B' : G' ∪ B' = U := by
    rw [hU_decomp]
    ext ⟨r, c⟩
    simp only [G', B', hrowSeg_empty, Finset.union_empty, Finset.empty_union,
      Finset.mem_union, mem_rowSeg]
    fin_cases r
    · simp
    · constructor
      · rintro ((⟨h, _, _⟩ | ⟨_, h1, h2⟩) | (⟨_, h1, h2⟩ | ⟨h, _, _⟩))
        · exact absurd h (by decide)
        · exact .inl (.inr ⟨rfl, h1, by omega⟩)
        · exact .inl (.inr ⟨rfl, by omega, h2⟩)
        · exact absurd h (by decide)
      · rintro ((⟨h, _, _⟩ | ⟨_, h1, h2⟩) | ⟨h, _, _⟩)
        · exact absurd h (by decide)
        · by_cases hlt : c.1 < u₂
          · exact .inl (.inr ⟨rfl, h1, hlt⟩)
          · exact .inr (.inl ⟨rfl, by omega, h2⟩)
        · exact absurd h (by decide)
    · simp
  have hcG' : G'.card = n := by
    have hd : Disjoint (rowSeg n 0 (n - u₀) n) (rowSeg n 1 (n - u₁) u₂) := by
      rw [Finset.disjoint_left]; intro x h0 h1; rw [mem_rowSeg] at h0 h1
      exact absurd (h0.1.symm.trans h1.1) (by decide)
    simp only [G', hrowSeg_empty, Finset.union_empty]
    rw [Finset.card_union_of_disjoint hd, card_rowSeg 0 le_rfl, card_rowSeg 1 hu₂_le]
    omega
  have hcB' : B'.card = n := by
    have hd : Disjoint (rowSeg n 1 u₂ n) (rowSeg n 2 (n - u₂) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_rowSeg] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    simp only [B', hrowSeg_empty, Finset.empty_union]
    rw [Finset.card_union_of_disjoint hd, card_rowSeg 1 le_rfl, card_rowSeg 2 le_rfl]
    omega
  have hparts_GBR : P.1.parts = {G, B, R} := by
    rw [hparts]
    ext X
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  obtain ⟨Q₁, hQ₁_parts, hreach₁⟩ :=
    reachable_reCom_swap_thin_rectangle hn hparts_GBR hUconn hdisj_G'B' hunion_G'B'
      hG'conn hB'conn hcG' hcB'
  by_cases hrow0_Q₁ : thinRectRow n 0 ∈ Q₁.1.parts
  · exact hreach₁.trans (reachable_horizontalRows_of_row0_mem hn hrow0_Q₁)
  have hu₀_lt : u₀ < n := by
    by_contra h_eq
    have hu₀_n : u₀ = n := by omega
    have hG'_row0 : G' = thinRectRow n 0 := by
      have he1 : rowSeg n 1 (n - u₁) u₂ = ∅ := by
        ext x; simp only [mem_rowSeg, Finset.notMem_empty, iff_false]; omega
      simp only [G', hu₀_n, Nat.sub_self, he1, hrowSeg_empty, Finset.union_empty]
      ext x; simp [x.2.isLt]
    exact hrow0_Q₁ (by rw [hQ₁_parts, ← hG'_row0]; simp)
  have hR_cnt : ∀ r, rowCount R r = n - rowCount U r := fun r ↦ by
    have hpart_r : thinRectRow n r = (R ∩ thinRectRow n r) ∪ (U ∩ thinRectRow n r) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, mem_thinRectRow, hU_eq, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun hr ↦ if hxR : x ∈ R then .inl ⟨hxR, hr⟩ else .inr ⟨hxR, hr⟩,
        fun h ↦ h.elim And.right And.right⟩
    have hd_r : Disjoint (R ∩ thinRectRow n r) (U ∩ thinRectRow n r) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hU_eq ▸ (Finset.mem_inter.mp hx2).1)).2
        (Finset.mem_inter.mp hx1).1
    have hcard_r : n = rowCount R r + rowCount U r := by
      rw [rowCount, rowCount, ← Finset.card_union_of_disjoint hd_r, ← hpart_r, card_thinRectRow]
    omega
  have hR_decomp : R = rowSeg n 0 0 (n - u₀) ∪ rowSeg n 1 0 (n - u₁) ∪ rowSeg n 2 0 (n - u₂) := by
    conv_lhs => rw [decompose_rows R]
    rw [row_inter_eq_rowSeg_of_isLeftContiguous hRleft 0,
      row_inter_eq_rowSeg_of_isLeftContiguous hRleft 1,
      row_inter_eq_rowSeg_of_isLeftContiguous hRleft 2,
      hR_cnt 0, hR_cnt 1, hR_cnt 2]
  have hRG'_eq : R ∪ G' =
      rowSeg n 0 0 n ∪ rowSeg n 1 0 u₂ ∪ rowSeg n 2 0 (n - u₂) := by
    rw [hR_decomp]
    ext ⟨r, c⟩
    simp only [G', hrowSeg_empty, Finset.union_empty, Finset.mem_union, mem_rowSeg,
      Nat.zero_le, true_and]
    fin_cases r
    · constructor
      · intro _; exact .inl (.inl ⟨rfl, c.isLt⟩)
      · intro _
        by_cases hlt : c.1 < n - u₀
        · exact .inl (.inl (.inl ⟨rfl, hlt⟩))
        · exact .inr (.inl ⟨rfl, by omega, c.isLt⟩)
    · constructor
      · rintro (((⟨h, _⟩ | ⟨_, h2⟩) | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, _, h2⟩))
        · exact absurd h (by decide)
        · exact .inl (.inr ⟨rfl, by omega⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact .inl (.inr ⟨rfl, h2⟩)
      · rintro ((⟨h, _⟩ | ⟨_, h2⟩) | ⟨h, _⟩)
        · exact absurd h (by decide)
        · by_cases hlt : c.1 < n - u₁
          · exact .inl (.inl (.inr ⟨rfl, hlt⟩))
          · exact .inr (.inr ⟨rfl, by omega, h2⟩)
        · exact absurd h (by decide)
    · simp
  have hu₂_pos : 0 < u₂ := by omega
  have hRG'conn : ((rectGridGraph 3 n).induce ((R ∪ G' : Finset _) : Set _)).Connected := by
    rw [hRG'_eq]
    exact connected_three_rowSegs le_rfl hu₂_le (by omega)
      (.inl (by omega)) (fun _ _ ↦ hu₂_pos) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
  let R' := rowSeg n 0 0 0 ∪ rowSeg n 1 0 u₂ ∪ rowSeg n 2 0 (n - u₂)
  have hR'conn : ((rectGridGraph 3 n).induce (R' : Set _)).Connected :=
    connected_three_rowSegs (by omega) hu₂_le (by omega)
      (.inr (.inl hu₂_pos)) (fun h0 _ ↦ by omega) (fun h0 _ ↦ by omega) (fun _ _ ↦ by omega)
  have hdisj_row0_R' : Disjoint (thinRectRow n 0) R' := by
    rw [Finset.disjoint_left]
    intro ⟨r, c⟩ h0 hR'
    simp only [R', hrowSeg_empty, Finset.empty_union, Finset.mem_union, mem_rowSeg,
      mem_thinRectRow] at h0 hR'
    rcases hR' with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h0] at h <;> exact absurd h (by decide)
  have hunion_row0_R' : thinRectRow n 0 ∪ R' = R ∪ G' := by
    rw [hRG'_eq]
    ext ⟨r, c⟩
    simp only [R', hrowSeg_empty, Finset.empty_union, Finset.mem_union, mem_rowSeg,
      mem_thinRectRow, Nat.zero_le, true_and]
    fin_cases r <;> simp [c.isLt]
  have hcR' : R'.card = n := by
    have hd : Disjoint (rowSeg n 1 0 u₂) (rowSeg n 2 0 (n - u₂)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_rowSeg] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    simp only [R', hrowSeg_empty, Finset.empty_union]
    rw [Finset.card_union_of_disjoint hd, card_rowSeg 1 hu₂_le, card_rowSeg 2 (by omega)]
    omega
  have hQ₁_parts' : Q₁.1.parts = {R, G', B'} := by
    rw [hQ₁_parts]
    ext X
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  obtain ⟨Q₂, hQ₂_parts, hreach₂⟩ :=
    reachable_reCom_swap_thin_rectangle hn hQ₁_parts' hRG'conn hdisj_row0_R' hunion_row0_R'
      (connected_induce_thinRectRow hn 0) hR'conn (card_thinRectRow n 0) hcR'
  have hrow0_Q₂ : thinRectRow n 0 ∈ Q₂.1.parts := by
    rw [hQ₂_parts]; exact Finset.mem_insert_self _ _
  exact hreach₁.trans (hreach₂.trans (reachable_horizontalRows_of_row0_mem hn hrow0_Q₂))

/-- **Stage 1 (`Connectivity_full_revision.tex:896-928`)**: any `n`-districting of
`rectGridGraph 3 n` (`n ≥ 1`) containing a left-contiguous district reaches
`horizontalRowDistricting n hn`. -/
theorem reachable_horizontalRows_of_exists_isLeftContiguous {n : ℕ} (hn : 1 ≤ n)
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {R : Finset (Fin 3 × Fin n)} (hR : R ∈ P.1.parts) (hRleft : IsLeftContiguous R) :
    ((rectGridGraph 3 n).reComMetagraph Finset.univ n).Reachable
      P (horizontalRowDistricting n hn) := by
  by_cases hge : rowCount (Finset.univ \ R) 2 ≤ rowCount (Finset.univ \ R) 0
  · exact reachable_horizontalRows_of_isLeftContiguous_ge hn hR hRleft hge
  · refine reachable_horizontalRows_of_rowFlip ?_
    let Rf := R.map (rowFlipIso n).toEquiv.toEmbedding
    have hRf_mem : Rf ∈ (rowFlipDistricting P).1.parts := by
      rw [mapUnivReComIso_parts]; exact Finset.mem_map.mpr ⟨R, hR, rfl⟩
    have hRf_left : IsLeftContiguous Rf := isLeftContiguous_map_rowFlip hRleft
    have hcnt_flip : ∀ r : Fin 3,
        rowCount (Finset.univ \ Rf) r = rowCount (Finset.univ \ R) r.rev := fun r ↦ by
      dsimp only [rowCount]
      refine Finset.card_bij (fun u _ ↦ rowFlipIso n u) ?_ ?_ ?_
      · intro ⟨r', c⟩ hu
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_thinRectRow, Rf, Finset.mem_map, Equiv.coe_toEmbedding] at hu ⊢
        refine ⟨fun hxR ↦ hu.1 ⟨(r'.rev, c), hxR, Prod.ext (Fin.rev_rev r') rfl⟩, ?_⟩
        rw [rowFlipIso_apply, hu.2]
      · intro u₁ _ u₂ _ h; exact (rowFlipIso n).injective h
      · intro ⟨r', c⟩ hu
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_thinRectRow] at hu
        refine ⟨(r'.rev, c), ?_, Prod.ext (Fin.rev_rev r') rfl⟩
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_thinRectRow, Rf, Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨?_, by rw [hu.2, Fin.rev_rev]⟩
        rintro ⟨⟨r₀, c₀⟩, hr₀, heq⟩
        change (r₀.rev, c₀) = (r'.rev, c) at heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        subst h2
        have hr₀_eq : r₀ = r' := by simpa only [Fin.rev_rev] using congrArg Fin.rev h1
        subst hr₀_eq
        exact hu.1 hr₀
    have hge_flip : rowCount (Finset.univ \ Rf) 2 ≤ rowCount (Finset.univ \ Rf) 0 := by
      rw [hcnt_flip 2, hcnt_flip 0]
      have r2 : (2 : Fin 3).rev = 0 := by decide
      have r0 : (0 : Fin 3).rev = 2 := by decide
      rw [r2, r0]; omega
    exact reachable_horizontalRows_of_isLeftContiguous_ge hn hRf_mem hRf_left hge_flip

/-! ### 5. Grid Pocket, Barrier, and Contiguity Helpers for Stages 2 and 3 -/

lemma rowCount_eq {n : ℕ} (D : Finset (Fin 3 × Fin n)) (r : Fin 3) :
    rowCount D r = (D ∩ thinRectRow n r).card := by rfl

lemma disjoint_rowSeg_ne {n : ℕ} {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) (a₁ b₁ a₂ b₂ : ℕ) :
    Disjoint (rowSeg n r₁ a₁ b₁) (rowSeg n r₂ a₂ b₂) := by
  rw [Finset.disjoint_left]; intro _ h1 h2
  exact hne ((mem_rowSeg.mp h1).1.symm.trans (mem_rowSeg.mp h2).1)

lemma rowFlipIso_induce_connected {n : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : ((rectGridGraph 3 n).induce (S : Set _)).Connected) :
    ((rectGridGraph 3 n).induce
      ((S.map (rowFlipIso n).toEquiv.toEmbedding : Finset _) : Set _)).Connected :=
  (induceMapIso (rowFlipIso n) S).connected_iff.mp hS

lemma rowFlipIso_compl_connected {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hU : ((rectGridGraph 3 n).induce ((Finset.univ \ D : Finset _) : Set _)).Connected) :
    ((rectGridGraph 3 n).induce
      ((Finset.univ \ D.map (rowFlipIso n).toEquiv.toEmbedding : Finset _) : Set _)).Connected := by
  have heq : (Finset.univ \ D.map (rowFlipIso n).toEquiv.toEmbedding : Finset (Fin 3 × Fin n)) =
      (Finset.univ \ D).map (rowFlipIso n).toEquiv.toEmbedding := by
    ext ⟨r, c⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hnot
      exact ⟨(r.rev, c), fun hD ↦ hnot ⟨(r.rev, c), hD, Prod.ext (Fin.rev_rev r) rfl⟩,
        Prod.ext (Fin.rev_rev r) rfl⟩
    · intro hx hD
      obtain ⟨u, hu, heq₁⟩ := hx
      obtain ⟨v, hv, heq₂⟩ := hD
      exact hu ((rowFlipIso n).injective (heq₁.trans heq₂.symm) ▸ hv)
  rw [heq]
  exact rowFlipIso_induce_connected hU

/-- Closed-subset trap lemma: if `D` is connected, `x ∈ D ∩ K`, and no edge of `rectGridGraph 3 n`
joins `K ∩ D` to `D \ K`, then `D ⊆ K`. -/
lemma subset_of_connected_no_exit {n : ℕ} {D K : Finset (Fin 3 × Fin n)}
    (hD : ((rectGridGraph 3 n).induce (D : Set _)).Connected)
    {x : Fin 3 × Fin n} (hxD : x ∈ D) (hxK : x ∈ K)
    (hclosed : ∀ u ∈ D, u ∈ K → ∀ v ∈ D, (rectGridGraph 3 n).Adj u v → v ∈ K) :
    D ⊆ K := by
  intro y hyD
  obtain ⟨p⟩ := hD ⟨x, hxD⟩ ⟨y, hyD⟩
  suffices walk_in : ∀ {a b : ↥(D : Set (Fin 3 × Fin n))}
      (_ : ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Walk a b),
      a.1 ∈ K → b.1 ∈ K from
    walk_in p hxK
  intro a b q
  induction q with
  | nil => exact id
  | @cons u w _ huw _ ih => exact fun huK ↦ ih (hclosed u.1 u.2 huK w.1 w.2 huw)

/-- Cardinality trap contradiction: if a connected set `D` of size `n` contains `x ∈ K` and cannot
exit `K`, yet `K.card < n`, contradiction. -/
lemma card_trap_contradiction {n : ℕ} {D K : Finset (Fin 3 × Fin n)}
    (hD : ((rectGridGraph 3 n).induce (D : Set _)).Connected)
    (hDcard : D.card = n) (hKlt : K.card < n)
    {x : Fin 3 × Fin n} (hxD : x ∈ D) (hxK : x ∈ K)
    (hclosed : ∀ u ∈ D, u ∈ K → ∀ v ∈ D, (rectGridGraph 3 n).Adj u v → v ∈ K) : False := by
  have hle := Finset.card_le_card (subset_of_connected_no_exit hD hxD hxK hclosed)
  omega

/-- General subgraph detour lemma: if `G` is connected, `G \ R' ⊆ G'`, `S ⊆ G'` is connected, and
every vertex of `G \ R'` adjacent to `G ∩ R'` belongs to `S`, then any two vertices of `G \ R'`
are reachable from one another inside `G'`. -/
lemma reachable_sdiff_via_connected_collar {n : ℕ}
    {G R' G' S : Finset (Fin 3 × Fin n)}
    (hG : ((rectGridGraph 3 n).induce (G : Set _)).Connected)
    (hsub_sdiff : G \ R' ⊆ G')
    (hS_sub : S ⊆ G')
    (hS_conn : ((rectGridGraph 3 n).induce (S : Set _)).Connected)
    (hbdry : ∀ u ∈ G, u ∉ R' → ∀ w ∈ G, w ∈ R' → (rectGridGraph 3 n).Adj u w → u ∈ S)
    {x y : Fin 3 × Fin n} (hxG : x ∈ G) (hxR' : x ∉ R') (hyG : y ∈ G) (hyR' : y ∉ R') :
    ((rectGridGraph 3 n).induce (G' : Set _)).Reachable
      ⟨x, hsub_sdiff (Finset.mem_sdiff.mpr ⟨hxG, hxR'⟩)⟩
      ⟨y, hsub_sdiff (Finset.mem_sdiff.mpr ⟨hyG, hyR'⟩)⟩ := by
  let inclSG' : (rectGridGraph 3 n).induce (S : Set _) →g
      (rectGridGraph 3 n).induce (G' : Set _) :=
    ⟨fun u ↦ ⟨u.1, hS_sub u.2⟩, fun huv ↦ huv⟩
  have reach_in_S : ∀ {a b : Fin 3 × Fin n} (ha : a ∈ S) (hb : b ∈ S),
      ((rectGridGraph 3 n).induce (G' : Set _)).Reachable ⟨a, hS_sub ha⟩ ⟨b, hS_sub hb⟩ := by
    intro a b ha hb
    obtain ⟨q⟩ := hS_conn ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨q.map inclSG'⟩
  obtain ⟨p⟩ := hG ⟨x, hxG⟩ ⟨y, hyG⟩
  suffices walk_lem : ∀ {a b : ↥(G : Set (Fin 3 × Fin n))}
      (_ : ((rectGridGraph 3 n).induce (G : Set (Fin 3 × Fin n))).Walk a b) (hbR' : b.1 ∉ R'),
      ((a.1 ∉ R' → ∀ ha : a.1 ∈ G',
          ((rectGridGraph 3 n).induce (G' : Set _)).Reachable
            ⟨a.1, ha⟩ ⟨b.1, hsub_sdiff (Finset.mem_sdiff.mpr ⟨b.2, hbR'⟩)⟩) ∧
       (a.1 ∈ R' → ∃ (s : Fin 3 × Fin n) (hs : s ∈ S),
          ((rectGridGraph 3 n).induce (G' : Set _)).Reachable
            ⟨s, hS_sub hs⟩ ⟨b.1, hsub_sdiff (Finset.mem_sdiff.mpr ⟨b.2, hbR'⟩)⟩)) from
    (walk_lem p hyR').1 hxR' _
  intro a b q hbR'
  induction q with
  | nil => exact ⟨fun _ _ ↦ .rfl, fun haR' ↦ (hbR' haR').elim⟩
  | @cons u w _ huw _ ih =>
    obtain ⟨ih_out, ih_in⟩ := ih hbR'
    refine ⟨fun huR' huG' ↦ ?_, fun huR' ↦ ?_⟩
    · by_cases hwR' : w.1 ∈ R'
      · have huS : u.1 ∈ S := hbdry u.1 u.2 huR' w.1 w.2 hwR' huw
        obtain ⟨s, hsS, hs_reach⟩ := ih_in hwR'
        exact (reach_in_S huS hsS).trans hs_reach
      · have hwG' : w.1 ∈ G' := hsub_sdiff (Finset.mem_sdiff.mpr ⟨w.2, hwR'⟩)
        have hadj' : ((rectGridGraph 3 n).induce (G' : Set _)).Adj ⟨u.1, huG'⟩ ⟨w.1, hwG'⟩ := huw
        exact hadj'.reachable.trans (ih_out hwR' hwG')
    · by_cases hwR' : w.1 ∈ R'
      · exact ih_in hwR'
      · have hwS : w.1 ∈ S := hbdry w.1 w.2 hwR' u.1 u.2 huR' huw.symm
        exact ⟨w.1, hwS, ih_out hwR' (hS_sub hwS)⟩

/-- Column-barrier lemma (`Connectivity_full_revision.tex:960`): in `rectGridGraph 3 n`, if a
connected induced subgraph `D` avoids column `k`, then all of `D` lies strictly left or strictly
right of `k`. -/
lemma forall_col_lt_or_forall_col_gt_of_disjoint_col {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hD : ((rectGridGraph 3 n).induce (D : Set _)).Connected)
    (k : Fin n) (hk : ∀ r : Fin 3, (r, k) ∉ D) :
    (∀ u ∈ D, u.2 < k) ∨ (∀ u ∈ D, k < u.2) := by
  obtain ⟨⟨u₀, hu₀⟩⟩ := hD.nonempty
  have hne₀ : u₀.2 ≠ k := fun h ↦ hk u₀.1 (h ▸ hu₀)
  rcases lt_or_gt_of_ne hne₀ with hlt | hgt
  · left
    intro y hy
    have hK := subset_of_connected_no_exit hD hu₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      (K := Finset.univ.filter fun u ↦ u.2 < k) fun u _ huK v hvD huv ↦ by
        rw [Finset.mem_filter] at huK ⊢
        have hvk_val : (v.2 : ℕ) ≠ k.1 := Fin.val_ne_of_ne (fun h ↦ hk v.1 (h ▸ hvD))
        rw [rectGridGraph_adj_iff] at huv
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases huv with ⟨_, h1 | h1⟩ | ⟨_, _⟩ <;>
          exact Fin.lt_def.mpr (by have := Fin.lt_def.mp huK.2; omega)
    exact (Finset.mem_filter.mp (hK hy)).2
  · right
    intro y hy
    have hK := subset_of_connected_no_exit hD hu₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      (K := Finset.univ.filter fun u ↦ k < u.2) fun u _ huK v hvD huv ↦ by
        rw [Finset.mem_filter] at huK ⊢
        have hvk_val : (v.2 : ℕ) ≠ k.1 := Fin.val_ne_of_ne (fun h ↦ hk v.1 (h ▸ hvD))
        rw [rectGridGraph_adj_iff] at huv
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases huv with ⟨_, h1 | h1⟩ | ⟨_, _⟩ <;>
          exact Fin.lt_def.mpr (by have := Fin.lt_def.mp huK.2; omega)
    exact (Finset.mem_filter.mp (hK hy)).2

/-- Outer-row left-pocket exit lemma: a walk in `D` from `(r, c₁)` (`r ∈ {0, 2}`, `c₁ < c₀`) to
a vertex outside `{(r, c) | c < c₀}` when `(r, c₀) ∉ D` visits `(1, b) ∈ D` for some `b < c₀`. -/
lemma walk_exit_outer_row_left {n : ℕ} {D : Finset (Fin 3 × Fin n)} {r : Fin 3}
    (hr : r = 0 ∨ r = 2) {c₀ : Fin n} (hc₀_not : (r, c₀) ∉ D)
    {x y : ↥(D : Set (Fin 3 × Fin n))}
    (q : ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Walk x y)
    (hx : x.1.1 = r ∧ x.1.2 < c₀) (hy : ¬ (y.1.1 = r ∧ y.1.2 < c₀)) :
    ∃ b : Fin n, b < c₀ ∧ (1, b) ∈ D := by
  induction q with
  | nil => exact (hy hx).elim
  | @cons u w _ huw _ ih =>
    by_cases hw : w.1.1 = r ∧ w.1.2 < c₀
    · exact ih hw hy
    · have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
      · have hw_eq : w.1 = (r, c₀) := Prod.ext (hr_eq.symm.trans hx.1)
          (Fin.ext (by have := Fin.lt_def.mp hx.2; dsimp at hc1 ⊢; omega))
        exact (hc₀_not (hw_eq ▸ w.2)).elim
      · exact (hw ⟨hr_eq.symm.trans hx.1,
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hx.2; omega)⟩).elim
      · rcases hr with rfl | rfl
        · have hw1 : w.1.1 = 1 := Fin.ext (by have : u.1.1.1 = 0 := congrArg Fin.val hx.1; omega)
          exact ⟨w.1.2, hc_eq ▸ hx.2, hw1 ▸ w.2⟩
        · have : u.1.1.1 = 2 := congrArg Fin.val hx.1; have := w.1.1.isLt; omega
      · rcases hr with rfl | rfl
        · have : u.1.1.1 = 0 := congrArg Fin.val hx.1; omega
        · have hw1 : w.1.1 = 1 := Fin.ext (by have : u.1.1.1 = 2 := congrArg Fin.val hx.1; omega)
          exact ⟨w.1.2, hc_eq ▸ hx.2, hw1 ▸ w.2⟩

/-- Outer-row right-pocket exit lemma: a walk in `D` from `(r, c₁)` (`r ∈ {0, 2}`, `c₀ < c₁`) to
a vertex outside `{(r, c) | c₀ < c}` when `(r, c₀) ∉ D` visits `(1, d) ∈ D` for some `c₀ < d`. -/
lemma walk_exit_outer_row_right {n : ℕ} {D : Finset (Fin 3 × Fin n)} {r : Fin 3}
    (hr : r = 0 ∨ r = 2) {c₀ : Fin n} (hc₀_not : (r, c₀) ∉ D)
    {x y : ↥(D : Set (Fin 3 × Fin n))}
    (q : ((rectGridGraph 3 n).induce (D : Set (Fin 3 × Fin n))).Walk x y)
    (hx : x.1.1 = r ∧ c₀ < x.1.2) (hy : ¬ (y.1.1 = r ∧ c₀ < y.1.2)) :
    ∃ d : Fin n, c₀ < d ∧ (1, d) ∈ D := by
  induction q with
  | nil => exact (hy hx).elim
  | @cons u w _ huw _ ih =>
    by_cases hw : w.1.1 = r ∧ c₀ < w.1.2
    · exact ih hw hy
    · have hadj : (rectGridGraph 3 n).Adj u.1 w.1 := huw
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hr_eq, hc1 | hc1⟩ | ⟨hc_eq, hr1 | hr1⟩
      · exact (hw ⟨hr_eq.symm.trans hx.1,
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hx.2; omega)⟩).elim
      · have hw_eq : w.1 = (r, c₀) := Prod.ext (hr_eq.symm.trans hx.1)
          (Fin.ext (by have := Fin.lt_def.mp hx.2; dsimp at hc1 ⊢; omega))
        exact (hc₀_not (hw_eq ▸ w.2)).elim
      · rcases hr with rfl | rfl
        · have hw1 : w.1.1 = 1 := Fin.ext (by have : u.1.1.1 = 0 := congrArg Fin.val hx.1; omega)
          exact ⟨w.1.2, hc_eq ▸ hx.2, hw1 ▸ w.2⟩
        · have : u.1.1.1 = 2 := congrArg Fin.val hx.1; have := w.1.1.isLt; omega
      · rcases hr with rfl | rfl
        · have : u.1.1.1 = 0 := congrArg Fin.val hx.1; omega
        · have hw1 : w.1.1 = 1 := Fin.ext (by have : u.1.1.1 = 2 := congrArg Fin.val hx.1; omega)
          exact ⟨w.1.2, hc_eq ▸ hx.2, hw1 ▸ w.2⟩

/-- Any part `D ∈ P.1.parts` disjoint from row `1` equals `thinRectRow n 0` or `thinRectRow n 2`,
hence is automatically left-contiguous. -/
lemma meet_row1_of_not_isLeftContiguous {n : ℕ}
    {P : {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n)) //
      (rectGridGraph 3 n).IsDistricting Finset.univ n P}}
    {D : Finset (Fin 3 × Fin n)} (hD : D ∈ P.1.parts) (hnotL : ¬ IsLeftContiguous D) :
    (D ∩ thinRectRow n 1).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hnot1 : ∀ c : Fin n, (1, c) ∉ D := fun c hc ↦ by
    have : ((1 : Fin 3), c) ∈ D ∩ thinRectRow n 1 := Finset.mem_inter.mpr ⟨hc, by simp⟩
    rw [hempty] at this; exact Finset.notMem_empty _ this
  obtain ⟨⟨r₀, c₀⟩, hxD⟩ := P.2.nonempty_part hD
  have hsub : D ⊆ thinRectRow n r₀ := subset_of_connected_no_exit (P.2.connected_part hD) hxD
    (by simp) fun u _ huK v hvD huv ↦ by
      rw [mem_thinRectRow] at huK ⊢
      rw [rectGridGraph_adj_iff] at huv
      rcases huv with ⟨hr_eq, _⟩ | ⟨_, hr1 | hr1⟩
      · exact hr_eq.symm.trans huK
      · fin_cases r₀
        · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 0 := congrArg Fin.val huK; omega)
          exact (hnot1 v.2 (hv1 ▸ hvD)).elim
        · exact (hnot1 c₀ hxD).elim
        · have : u.1.1 = 2 := congrArg Fin.val huK; have := v.1.isLt; omega
      · fin_cases r₀
        · have : u.1.1 = 0 := congrArg Fin.val huK; omega
        · exact (hnot1 c₀ hxD).elim
        · have hv1 : v.1 = 1 := Fin.ext (by have : u.1.1 = 2 := congrArg Fin.val huK; omega)
          exact (hnot1 v.2 (hv1 ▸ hvD)).elim
  have hDeq : D = thinRectRow n r₀ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [P.2.card_part hD, card_thinRectRow])
  exact hnotL (by rw [hDeq]; intro r _ _ _ h; simpa using h)

lemma outer_row_inter_eq_rowSeg_of_left {n : ℕ} {R : Finset (Fin 3 × Fin n)}
    (r : Fin 3) (hR_r : ∀ ⦃c₁ c₂ : Fin n⦄, c₁ ≤ c₂ → (r, c₂) ∈ R → (r, c₁) ∈ R) :
    R ∩ thinRectRow n r = rowSeg n r 0 (rowCount R r) := by
  by_cases hne : (R ∩ thinRectRow n r).Nonempty
  · have hmax : ∃ c_max : Fin n, (r, c_max) ∈ R ∧ ∀ c : Fin n, (r, c) ∈ R → c ≤ c_max := by
      let S := (R ∩ thinRectRow n r).image fun u ↦ u.2
      let c_max := S.max' (hne.image _)
      have hc_mem : c_max ∈ S := S.max'_mem (hne.image _)
      obtain ⟨⟨r₀, c₀⟩, hu, hce⟩ := Finset.mem_image.mp hc_mem
      have hr₀ : r₀ = r := mem_thinRectRow.mp (Finset.mem_inter.mp hu).2
      refine ⟨c_max, (hce ▸ hr₀ ▸ (Finset.mem_inter.mp hu).1), fun c hcR ↦ ?_⟩
      exact S.le_max' c (Finset.mem_image.mpr ⟨(r, c), Finset.mem_inter.mpr
        ⟨hcR, mem_thinRectRow.mpr rfl⟩, rfl⟩)
    obtain ⟨c_max, hc_max_R, hc_le⟩ := hmax
    have heq_seg : R ∩ thinRectRow n r = rowSeg n r 0 (c_max.1 + 1) := by
      ext ⟨r', c⟩
      simp only [Finset.mem_inter, mem_thinRectRow, mem_rowSeg, Nat.zero_le, true_and]
      exact ⟨fun ⟨hcR, hr'⟩ ↦ ⟨hr', Nat.lt_succ_of_le (Fin.le_def.mp (hc_le c (hr' ▸ hcR)))⟩,
        fun ⟨hr', hlt⟩ ↦ ⟨hr'.symm ▸ hR_r (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) hc_max_R, hr'⟩⟩
    have hcnt : rowCount R r = c_max.1 + 1 := by
      rw [rowCount, heq_seg, card_rowSeg r (by have := c_max.isLt; omega)]; omega
    rw [hcnt, heq_seg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcnt : rowCount R r = 0 := by rw [rowCount, hne, Finset.card_empty]
    rw [hne, hcnt]; ext u; simp

lemma card_filter_col_ico {n : ℕ} {lo hi : ℕ} (hhi : hi ≤ n) :
    (Finset.univ.filter fun u : Fin 3 × Fin n ↦ lo ≤ u.2.1 ∧ u.2.1 < hi).card =
      3 * (hi - lo) := by
  have hbi : (Finset.univ.filter fun u : Fin 3 × Fin n ↦ lo ≤ u.2.1 ∧ u.2.1 < hi) =
      Finset.univ ×ˢ (Finset.univ.filter fun c : Fin n ↦ lo ≤ c.1 ∧ c.1 < hi) := by
    ext ⟨r, c⟩; simp
  rw [hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hcard : (Finset.univ.filter fun c : Fin n ↦ lo ≤ c.1 ∧ c.1 < hi).card =
      (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun c _ ↦ c.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro c hc; rw [Finset.mem_filter] at hc; exact Finset.mem_Ico.mpr hc.2
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hcard, Nat.card_Ico]

lemma card_rowSeg_triple {n : ℕ} {a₀ b₀ a₁ b₁ a₂ b₂ : ℕ}
    (h₀ : b₀ ≤ n) (h₁ : b₁ ≤ n) (h₂ : b₂ ≤ n) :
    (rowSeg n 0 a₀ b₀ ∪ rowSeg n 1 a₁ b₁ ∪ rowSeg n 2 a₂ b₂).card =
      (b₀ - a₀) + (b₁ - a₁) + (b₂ - a₂) := by
  have hd01 := disjoint_rowSeg_ne (n := n) (by decide : (0 : Fin 3) ≠ 1) a₀ b₀ a₁ b₁
  have hd012 : Disjoint (rowSeg n 0 a₀ b₀ ∪ rowSeg n 1 a₁ b₁) (rowSeg n 2 a₂ b₂) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_rowSeg_ne (by decide) _ _ _ _, disjoint_rowSeg_ne (by decide) _ _ _ _⟩
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    card_rowSeg 0 h₀, card_rowSeg 1 h₁, card_rowSeg 2 h₂]

lemma three_part_union_and_mem {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin n))}
    {A B C : Finset (Fin 3 × Fin n)} (hparts : P.parts = {A, B, C}) :
    A ∪ B ∪ C = Finset.univ ∧ ∀ x : Fin 3 × Fin n, x ∈ A ∨ x ∈ B ∨ x ∈ C := by
  have huniv : A ∪ B ∪ C = Finset.univ := by
    have hsup := P.sup_parts
    rw [hparts, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
      id_eq, id_eq, id_eq] at hsup
    change A ∪ (B ∪ C) = Finset.univ at hsup
    rwa [← Finset.union_assoc] at hsup
  refine ⟨huniv, fun x ↦ ?_⟩
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with hAB | hC
  · rcases Finset.mem_union.mp hAB with hA | hB
    · exact .inl hA
    · exact .inr (.inl hB)
  · exact .inr (.inr hC)

end Papers.arxiv_2606_10152

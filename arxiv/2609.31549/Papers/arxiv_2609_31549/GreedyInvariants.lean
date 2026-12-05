module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Greedy
public import Papers.arxiv_2609_31549.Observations

/-!
# Stage 1 Invariants, Simple `3`-Coloring, and General `3`-Colorability

This module establishes the Stage 1 invariant lemma (`\label{lem:inv_greedy}` `(X1)`–`(X3)`)
for the greedy initial coloring `greedyColoring`, builds an intended-domain `Fin 7` witness
leaving a monochromatic `(3, 4)`-edge, formalizes the modulo-`3` switch-incrementing coloring
`modThreeColoring`, and proves unconditional proper `3`-colorability of every `r`-shift-chain
(`2 ≤ r`) over an arbitrary linear order.

## Main declarations

- **Stage 1 invariant lemma (`(X1)`–`(X3)`) and `Fin 7` witness**:
  - `Papers.arxiv_2609_31549.greedyColoring_isWellSpread_two`: `(X1)` `2`-well-spreadness of
    `greedyColoring hr hH` for every `r ≥ 2`.
  - `Papers.arxiv_2609_31549.greedyWall_succ_eq_wallBefore_last`,
    `Papers.arxiv_2609_31549.greedyWall_succ_eq_wallBefore_three`,
    `Papers.arxiv_2609_31549.greedyWall_eq_wallBefore_three`,
    `Papers.arxiv_2609_31549.vertexLtWall_one_greedyWall_succ`: `(X2)` endpoint identity when
    an edge contains two consecutive greedy walls, plus its `4`-uniform and Stage 2 consequences.
  - `Papers.arxiv_2609_31549.isPosEdge_two_of_mem_mono_greedyColoring`,
    `Papers.arxiv_2609_31549.not_isPosEdge_greedyColoring_of_ne_two`,
    `Papers.arxiv_2609_31549.not_isPosEdge_zero_greedyColoring`,
    `Papers.arxiv_2609_31549.not_isPosEdge_one_greedyColoring`: `(X3)` classification of
    monochromatic edges in `greedyColoring` as `(3, 4)`-edges only.
  - `Papers.arxiv_2609_31549.exists_shiftChain_posEdge_two_greedy_fin_seven`: `Fin 7`
    `4`-shift-chain witness with `greedyStepCount = 2` and a monochromatic `(3, 4)`-edge.
- **Simple `3`-coloring and general `3`-colorability (`2 ≤ r`)**:
  - `Papers.arxiv_2609_31549.modThreeColoring`,
    `Papers.arxiv_2609_31549.modThreeColoring_zero`,
    `Papers.arxiv_2609_31549.modThreeColoring_succ`,
    `Papers.arxiv_2609_31549.modThreeColoring_eq_iff`,
    `Papers.arxiv_2609_31549.isProperColoring_modThree_greedySwitches`: modulo-`3`
    switch-incrementing coloring and properness on finite `2`-shift-chains.
  - `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_three`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_three`: unconditional
    proper `3`-colorability of all `r`-shift-chains (`2 ≤ r`).

## Source correspondence

Coverage of `main.tex`:
- Stage 1 invariant lemma:
  `Papers.arxiv_2609_31549.greedyColoring_isWellSpread_two`,
  `Papers.arxiv_2609_31549.greedyWall_succ_eq_wallBefore_last`,
  `Papers.arxiv_2609_31549.greedyWall_succ_eq_wallBefore_three`,
  `Papers.arxiv_2609_31549.vertexLtWall_one_greedyWall_succ`,
  `Papers.arxiv_2609_31549.isPosEdge_two_of_mem_mono_greedyColoring`,
  `Papers.arxiv_2609_31549.not_isPosEdge_zero_greedyColoring`,
  `Papers.arxiv_2609_31549.not_isPosEdge_one_greedyColoring`.
- Simple greedy `3`-coloring algorithm and general `3`-colorability
  (`\label{sect:shift_chain_obs}` and `\label{sect:proof}`):
  `Papers.arxiv_2609_31549.modThreeColoring`,
  `Papers.arxiv_2609_31549.modThreeColoring_zero`,
  `Papers.arxiv_2609_31549.modThreeColoring_succ`,
  `Papers.arxiv_2609_31549.modThreeColoring_eq_iff`,
  `Papers.arxiv_2609_31549.isProperColoring_modThree_greedySwitches`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_three`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)
open scoped Finset

/-! ### Stage 1 invariant lemma (`(X1)`, `(X2)`, `(X3)`) -/

section GreedyInvariants

/-- **Stage 1 invariant `(X1)`.** On any `r`-shift-chain `H` (`2 ≤ r`), the initial greedy
coloring `greedyColoring hr hH` is `2`-well-spread (`1 ≤ switchCount c_0 f ≤ 2` for every
`f ∈ H.edges`). -/
theorem greedyColoring_isWellSpread_two {r n : ℕ} {H : UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) :
    IsWellSpread H (greedyColoring hr hH) 2 := by
  rw [isWellSpread_def]; intro f hf
  let hf_card : #f = r := H.edge_card f hf
  let f₀ := f.orderEmbOfFin hf_card ⟨0, by omega⟩
  let f_last := f.orderEmbOfFin hf_card ⟨r - 1, by omega⟩
  let s := greedyStepCount hr hH
  constructor
  · let I := (Finset.Icc 0 s).filter fun i ↦ WallLtVertex (greedyWall hr hH i) f_last
    have h0I : 0 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩, by simp [wallLtVertex_bot]⟩
    let i := I.max' ⟨0, h0I⟩
    have hiI : i ∈ I := I.max'_mem ⟨0, h0I⟩
    have his : i ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiI).1).2
    have hxi_last : WallLtVertex (greedyWall hr hH i) f_last := (Finset.mem_filter.mp hiI).2
    have hnot_lt : ¬ WallLtEdge (greedyWall hr hH i) f := fun hlt ↦ by
      have hi_lt : i < s := (edgesAfterWall_greedyWall_nonempty_iff hr hH).mp
        ⟨f, mem_edgesAfterWall_iff.mpr ⟨hf, hlt⟩⟩
      have he_le_f := (greedyEdge_le hr hH hi_lt hlt hf).orderEmbOfFin_le ⟨r - 1, by omega⟩
      have hxi1_last : WallLtVertex (greedyWall hr hH (i + 1)) f_last := by
        rw [greedyWall_succ_eq hr hH hi_lt]; exact (wallLtVertex_wallBefore _).trans_le he_le_f
      have hi1I : i + 1 ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_lt⟩, hxi1_last⟩
      have hmax : i + 1 ≤ i := I.le_max' (i + 1) hi1I; omega
    have hf₀_lt : VertexLtWall f₀ (greedyWall hr hH i) := not_wallLtVertex.mp fun h ↦
      hnot_lt ((wallLtEdge_iff_orderEmbOfFin hf_card (by omega)).mpr h)
    have hcont : EdgeContainsWall f (greedyWall hr hH i) :=
      (edgeContainsWall_iff_orderEmbOfFin hf_card (by omega)).mpr ⟨hf₀_lt, hxi_last⟩
    have hmem_sw : greedyWall hr hH i ∈ edgeSwitches (greedyColoring hr hH) f := by
      rw [mem_edgeSwitches_iff, switchesOfColoring_greedyColoring]
      exact ⟨greedyWall_mem_greedySwitches hr hH
        (one_le_of_edgeContainsWall_greedyWall hr hH hcont) his, hcont⟩
    rw [switchCount_def]; exact Finset.one_le_card.mpr ⟨greedyWall hr hH i, hmem_sw⟩
  · by_contra hgt
    obtain ⟨a, b, _, hbs, hJ_eq, _, hsc⟩ := exists_icc_edgeSwitches_greedyColoring hr hH f
    have hab2 : a + 2 ≤ b := by omega
    have hmem_icc : ∀ k, a ≤ k → k ≤ b → EdgeContainsWall f (greedyWall hr hH k) :=
      fun k hak hkb ↦ by
        have hk : k ∈ (Finset.Icc 1 s).filter
            (fun i ↦ EdgeContainsWall f (greedyWall hr hH i)) :=
          hJ_eq.symm ▸ Finset.mem_Icc.mpr ⟨hak, hkb⟩
        exact (Finset.mem_filter.mp hk).2
    have ha_lt : a < s := by omega
    let e := greedyEdge hr hH ha_lt
    have he : e ∈ H.edges := greedyEdge_mem_edges hr hH ha_lt
    let he_card : #e = r := H.edge_card e he
    have hf₀_lt_e₀ : f₀ < e.orderEmbOfFin he_card ⟨0, by omega⟩ :=
      (((edgeContainsWall_iff_orderEmbOfFin hf_card (by omega)).mp
        (hmem_icc a le_rfl (by omega))).1).lt_of_wallLtVertex
          ((wallLtEdge_iff_orderEmbOfFin he_card (by omega)).mp
            (wallLtEdge_greedyEdge hr hH ha_lt))
    have hxa1_lt_xa2 : greedyWall hr hH (a + 1) < greedyWall hr hH (a + 2) :=
      greedyWall_lt_greedyWall hr hH (Nat.lt_succ_self _) (hab2.trans hbs)
    rw [greedyWall_succ_eq hr hH ha_lt, wallBefore_lt_iff_vertexLtWall] at hxa1_lt_xa2
    have helast_lt_flast : e.orderEmbOfFin he_card ⟨r - 1, by omega⟩ < f_last :=
      hxa1_lt_xa2.lt_of_wallLtVertex
        ((edgeContainsWall_iff_orderEmbOfFin hf_card (by omega)).mp
          (hmem_icc (a + 2) (by omega) hab2)).2
    rcases hH.edgeLe_or_edgeLe hf he with hfe | hef
    · exact not_le_of_gt helast_lt_flast (hfe.orderEmbOfFin_le ⟨r - 1, by omega⟩)
    · exact not_le_of_gt hf₀_lt_e₀ (hef.orderEmbOfFin_le ⟨0, by omega⟩)

/-- **Stage 1 invariant `(X2)` (general `r ≥ 2`).** If an edge `f ∈ H.edges` of an `r`-shift-chain
`H` contains both `greedyWall hr hH i` and `greedyWall hr hH (i + 1)` for `i + 1 ≤ s`, then
`greedyWall hr hH (i + 1)` equals the wall immediately preceding the last vertex `f_{r - 1}` of
`f`. -/
theorem greedyWall_succ_eq_wallBefore_last {r n : ℕ} {H : UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} (hf : f ∈ H.edges)
    {i : ℕ} (his : i + 1 ≤ greedyStepCount hr hH)
    (hxi : EdgeContainsWall f (greedyWall hr hH i))
    (hxi1 : EdgeContainsWall f (greedyWall hr hH (i + 1))) :
    greedyWall hr hH (i + 1) =
      wallBefore (f.orderEmbOfFin (H.edge_card f hf) ⟨r - 1, by omega⟩) := by
  have hi_lt : i < greedyStepCount hr hH := Nat.lt_of_succ_le his
  let e := greedyEdge hr hH hi_lt
  have he : e ∈ H.edges := greedyEdge_mem_edges hr hH hi_lt
  let he_card : #e = r := H.edge_card e he; let hf_card : #f = r := H.edge_card f hf
  have hf₀_lt : VertexLtWall (f.orderEmbOfFin hf_card ⟨0, by omega⟩) (greedyWall hr hH i) :=
    ((edgeContainsWall_iff_orderEmbOfFin hf_card (by omega)).mp hxi).1
  have hxi_lt_e₀ :
      WallLtVertex (greedyWall hr hH i) (e.orderEmbOfFin he_card ⟨0, by omega⟩) :=
    (wallLtEdge_iff_orderEmbOfFin he_card (by omega)).mp (wallLtEdge_greedyEdge hr hH hi_lt)
  have hflast_le_elast :
      f.orderEmbOfFin hf_card ⟨r - 1, by omega⟩ ≤ e.orderEmbOfFin he_card ⟨r - 1, by omega⟩ :=
    (hH.edgeLt_of_orderEmbOfFin_lt hf he
      (hf₀_lt.lt_of_wallLtVertex hxi_lt_e₀)).edgeLe.orderEmbOfFin_le ⟨r - 1, by omega⟩
  have hxi1_eq := greedyWall_succ_eq hr hH hi_lt
  have hxi1_last : WallLtVertex (greedyWall hr hH (i + 1))
      (f.orderEmbOfFin hf_card ⟨r - 1, by omega⟩) :=
    ((edgeContainsWall_iff_orderEmbOfFin hf_card (by omega)).mp hxi1).2
  rw [hxi1_eq, wallLtVertex_iff_le_wallBefore, wallBefore_le_wallBefore] at hxi1_last
  rw [hxi1_eq, le_antisymm hxi1_last hflast_le_elast]

/-- **Stage 1 invariant `(X2)` specialized to `4`-shift-chains.** If an edge `f ∈ H.edges` of a
`4`-shift-chain `H` contains both `greedyWall (by decide) hH i` and
`greedyWall (by decide) hH (i + 1)` with `i + 1 ≤ greedyStepCount (by decide) hH`, then
`greedyWall (by decide) hH (i + 1) = wallBefore (f.orderEmbOfFin (H.edge_card f hf) 3)`. -/
theorem greedyWall_succ_eq_wallBefore_three {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} (hf : f ∈ H.edges) {i : ℕ}
    (his : i + 1 ≤ greedyStepCount (by decide) hH)
    (hxi : EdgeContainsWall f (greedyWall (by decide) hH i))
    (hxi1 : EdgeContainsWall f (greedyWall (by decide) hH (i + 1))) :
    greedyWall (by decide) hH (i + 1) = wallBefore (f.orderEmbOfFin (H.edge_card f hf) 3) :=
  greedyWall_succ_eq_wallBefore_last (by decide) hH hf his hxi hxi1

/-- Index-shifted endpoint variant of `(X2)` for `4`-shift-chains: if `1 ≤ i ≤ greedyStepCount`,
`f₀ < greedyWall (by decide) hH (i - 1)`, and `greedyWall (by decide) hH i < f₃`, then
`greedyWall (by decide) hH i = wallBefore f₃`. -/
theorem greedyWall_eq_wallBefore_three {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} (hf : f ∈ H.edges) {i : ℕ}
    (hi1 : 1 ≤ i) (his : i ≤ greedyStepCount (by decide) hH)
    (hf₀ : VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 0)
      (greedyWall (by decide) hH (i - 1)))
    (hf₃ : WallLtVertex (greedyWall (by decide) hH i)
      (f.orderEmbOfFin (H.edge_card f hf) 3)) :
    greedyWall (by decide) hH i = wallBefore (f.orderEmbOfFin (H.edge_card f hf) 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hlt : greedyWall (by decide) hH k < greedyWall (by decide) hH (k + 1) :=
    greedyWall_lt_greedyWall (by decide) hH (Nat.lt_succ_self k) his
  have hcont_k : EdgeContainsWall f (greedyWall (by decide) hH k) :=
    (edgeContainsWall_iff_four (H.edge_card f hf)).mpr ⟨hf₀, hf₃.of_le_left hlt.le⟩
  have hcont_k1 : EdgeContainsWall f (greedyWall (by decide) hH (k + 1)) :=
    (edgeContainsWall_iff_four (H.edge_card f hf)).mpr ⟨hf₀.trans_le hlt.le, hf₃⟩
  exact greedyWall_succ_eq_wallBefore_three hH hf his hcont_k hcont_k1

/-- Consequence of `(X2)` on a `4`-shift-chain: if `f ∈ H.edges` has `f₀ < x_j` and
`j + 1 ≤ greedyStepCount (by decide) hH`, then `f₁ < x_{j + 1}`. -/
theorem vertexLtWall_one_greedyWall_succ {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} (hf : f ∈ H.edges) {j : ℕ}
    (hjs : j + 1 ≤ greedyStepCount (by decide) hH)
    (hf₀ : VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 0)
      (greedyWall (by decide) hH j)) :
    VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 1)
      (greedyWall (by decide) hH (j + 1)) := by
  let hc4 := H.edge_card f hf
  by_contra hnot
  have hlt1 : WallLtVertex (greedyWall (by decide) hH (j + 1)) (f.orderEmbOfFin hc4 1) :=
    not_vertexLtWall.mp hnot
  have hf13 : f.orderEmbOfFin hc4 1 < f.orderEmbOfFin hc4 3 :=
    (f.orderEmbOfFin hc4).strictMono (by decide)
  have hlt3 : WallLtVertex (greedyWall (by decide) hH (j + 1)) (f.orderEmbOfFin hc4 3) :=
    hlt1.trans_le hf13.le
  have hxj_lt : greedyWall (by decide) hH j < greedyWall (by decide) hH (j + 1) :=
    greedyWall_lt_greedyWall (by decide) hH (Nat.lt_succ_self j) hjs
  have hcont_j : EdgeContainsWall f (greedyWall (by decide) hH j) :=
    (edgeContainsWall_iff_four hc4).mpr ⟨hf₀, hlt3.of_le_left hxj_lt.le⟩
  have hcont_j1 : EdgeContainsWall f (greedyWall (by decide) hH (j + 1)) :=
    (edgeContainsWall_iff_four hc4).mpr ⟨hf₀.trans_le hxj_lt.le, hlt3⟩
  rw [greedyWall_succ_eq_wallBefore_three hH hf hjs hcont_j hcont_j1,
    wallLtVertex_iff_le_wallBefore, wallBefore_le_wallBefore] at hlt1
  exact not_le_of_gt hf13 hlt1

/-- **Stage 1 invariant `(X3)`.** On any `4`-shift-chain `H`, every monochromatic hyperedge in
`greedyColoring (by decide) hH` is a `(3, 4)`-edge (`p = 2`). -/
theorem isPosEdge_two_of_mem_mono_greedyColoring {n : ℕ}
    {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)}
    (hf : f ∈ monochromaticEdges H (greedyColoring (by decide) hH)) :
    IsPosEdge H (greedyColoring (by decide) hH) 2 f := by
  have hws3 : IsWellSpread H (greedyColoring (by decide) hH) 3 :=
    (greedyColoring_isWellSpread_two (by decide) hH).mono (by decide)
  obtain ⟨p, hp, -⟩ := existsUnique_isPosEdge_of_isWellSpread_three hws3 hf
  have hf_edges : f ∈ H.edges := hp.mem_edges
  obtain ⟨i, ⟨_, his, hsw⟩, -⟩ :=
    existsUnique_pair_of_switchCount_greedy_eq_two (by decide) hH hp.switchCount_eq_two
  have hmem_i : greedyWall (by decide) hH i ∈ edgeSwitches (greedyColoring (by decide) hH) f := by
    rw [hsw]; exact Finset.mem_insert_self _ _
  have hmem_i1 :
      greedyWall (by decide) hH (i + 1) ∈ edgeSwitches (greedyColoring (by decide) hH) f := by
    rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hxi1_eq := greedyWall_succ_eq_wallBefore_three hH hf_edges his
    (mem_edgeSwitches_iff.mp hmem_i).2 (mem_edgeSwitches_iff.mp hmem_i1).2
  have hp_wall : HasPosition f (H.edge_card f hf_edges) p
      (wallBefore (f.orderEmbOfFin (H.edge_card f hf_edges) 3)) :=
    hxi1_eq ▸ hp.2.2.2 _ hmem_i1
  obtain rfl : p = 2 := hp_wall.eq_of_hasPosition
    (hasPosition_wallBefore_succ (H.edge_card f hf_edges) 2)
  exact hp

/-- In `greedyColoring (by decide) hH` on a `4`-shift-chain `H`, no hyperedge is a `p`-position
monochromatic edge for any `p ≠ 2`. -/
theorem not_isPosEdge_greedyColoring_of_ne_two {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {p : Fin 3} (hp : p ≠ 2) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (greedyColoring (by decide) hH) p f := fun hf ↦
  hp (hf.eq_of_isPosEdge
    (isPosEdge_two_of_mem_mono_greedyColoring hH hf.mem_monochromaticEdges))

/-- Stage 1 produces no `(1, 2)`-edges (`p = 0`) on any `4`-shift-chain. -/
theorem not_isPosEdge_zero_greedyColoring {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (greedyColoring (by decide) hH) 0 f :=
  not_isPosEdge_greedyColoring_of_ne_two hH (by decide) f

/-- Stage 1 produces no `(2, 3)`-edges (`p = 1`) on any `4`-shift-chain. -/
theorem not_isPosEdge_one_greedyColoring {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (greedyColoring (by decide) hH) 1 f :=
  not_isPosEdge_greedyColoring_of_ne_two hH (by decide) f

private lemma orderEmbOfFin_quad_apply {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hc4 : #({a, b, c, d} : Finset (Fin n)) = 4) (i : Fin 4) :
    ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hc4 i =
      match i with | 0 => a | 1 => b | 2 => c | 3 => d := by
  let g : Fin 4 → Fin n := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hg : g = ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hc4 :=
    Finset.orderEmbOfFin_unique hc4 (fun k ↦ by fin_cases k <;> simp [g]) fun j k hjk ↦ by
      fin_cases j <;> fin_cases k <;>
        simp_all [g, hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd]
  exact (congrFun hg i).symm

private lemma greedyWall_succ_eq_of_eq_minEdge {r n : ℕ}
    {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) {i : ℕ}
    (hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty) {e : Finset (Fin n)} (he : #e = r)
    (hmin : hH.minEdge (edgesAfterWall H (greedyWall hr hH i))
      (edgesAfterWall_subset_edges H _) hne = e) :
    greedyWall hr hH (i + 1) = wallBefore (e.orderEmbOfFin he ⟨r - 1, by omega⟩) := by
  have hob : ∀ {a b : Finset (Fin n)} (ha : #a = r) (hb : #b = r), a = b →
      a.orderEmbOfFin ha ⟨r - 1, by omega⟩ = b.orderEmbOfFin hb ⟨r - 1, by omega⟩ := by
    rintro a _ ha hb rfl; rfl
  rw [greedyWall_succ_def, dite_eq_left hne]
  exact congrArg wallBefore (hob _ he hmin)

/-- **Intended-domain non-vacuity witness for Stage 1.** On `Fin 7`, the `4`-shift-chain
`{{0, 1, 2, 3}, {0, 1, 2, 6}, {3, 4, 5, 6}}` runs for `greedyStepCount = 2` greedy steps and
leaves `{0, 1, 2, 6}` as a monochromatic `(3, 4)`-edge in `greedyColoring`, witnessing that
Stage 2 is genuinely needed after Stage 1. -/
theorem exists_shiftChain_posEdge_two_greedy_fin_seven :
    ∃ (H : UniformHypergraph 4 (Fin 7)) (hH : UniformChain.IsShiftChain H)
      (f : Finset (Fin 7)),
      greedyStepCount (by decide) hH = 2 ∧
      f ∈ monochromaticEdges H (greedyColoring (by decide) hH) ∧
      IsPosEdge H (greedyColoring (by decide) hH) 2 f := by
  let E : Finset (Finset (Fin 7)) := {{0, 1, 2, 3}, {0, 1, 2, 6}, {3, 4, 5, 6}}
  have hc₀ : #({0, 1, 2, 3} : Finset (Fin 7)) = 4 := by decide
  have hc₁ : #({0, 1, 2, 6} : Finset (Fin 7)) = 4 := by decide
  have hc₂ : #({3, 4, 5, 6} : Finset (Fin 7)) = 4 := by decide
  have hu₀ := orderEmbOfFin_quad_apply (a := (0 : Fin 7)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) hc₀
  have hu₁ := orderEmbOfFin_quad_apply (a := (0 : Fin 7)) (b := 1) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) hc₁
  have hu₂ := orderEmbOfFin_quad_apply (a := (3 : Fin 7)) (b := 4) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) hc₂
  have h01 : UniformChain.EdgeLe {0, 1, 2, 3} {0, 1, 2, 6} hc₀ hc₁ :=
    UniformChain.edgeLe_iff.mpr fun i ↦ by rw [hu₀ i, hu₁ i]; fin_cases i <;> decide
  have h12 : UniformChain.EdgeLe {0, 1, 2, 6} {3, 4, 5, 6} hc₁ hc₂ :=
    UniformChain.edgeLe_iff.mpr fun i ↦ by rw [hu₁ i, hu₂ i]; fin_cases i <;> decide
  let H : UniformHypergraph 4 (Fin 7) :=
    { edges := E
      edge_card := by
        simp only [E, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨hc₀, hc₁, hc₂⟩ }
  have hHE : H.edges = E := rfl
  have hH : UniformChain.IsShiftChain H := UniformChain.isShiftChain_iff.mpr fun a ha b hb ↦ by
    simp only [hHE, E, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    exacts [Or.inl (UniformChain.EdgeLe.refl _ _), Or.inl h01,
      Or.inl (h01.trans h12), Or.inr h01, Or.inl (UniformChain.EdgeLe.refl _ _),
      Or.inl h12, Or.inr (h01.trans h12), Or.inr h12,
      Or.inl (UniformChain.EdgeLe.refl _ _)]
  have hw0 : edgesAfterWall H ⊥ = H.edges := edgesAfterWall_bot_of_one_le H (by decide)
  have hne0 : (edgesAfterWall H (greedyWall (by decide) hH 0)).Nonempty := by
    rw [greedyWall_zero, hw0, hHE]; exact ⟨{0, 1, 2, 3}, by simp [E]⟩
  have hmin0 : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH 0))
      (edgesAfterWall_subset_edges H _) hne0 = {0, 1, 2, 3} := by
    symm
    refine hH.eq_minEdge_of_mem_of_le _ _ hne0 (by rw [greedyWall_zero, hw0, hHE]; simp [E])
      fun g hg ↦ ?_
    rw [greedyWall_zero, hw0, hHE] at hg
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    exacts [UniformChain.EdgeLe.refl _ _, h01, h01.trans h12]
  have hx1 : greedyWall (by decide) hH 1 = wallBefore 3 :=
    (greedyWall_succ_eq_of_eq_minEdge (by decide) hH hne0 hc₀ hmin0).trans
      (congrArg wallBefore (hu₀ 3))
  have hw1 : edgesAfterWall H (wallBefore 3) = {{3, 4, 5, 6}} := by
    rw [edgesAfterWall_def, hHE]
    simp only [E, Finset.filter_insert, Finset.filter_singleton]
    decide
  have hset1 : edgesAfterWall H (greedyWall (by decide) hH 1) = {{3, 4, 5, 6}} := by rw [hx1, hw1]
  have hne1 : (edgesAfterWall H (greedyWall (by decide) hH 1)).Nonempty :=
    hset1.symm ▸ Finset.singleton_nonempty _
  have hmin1 : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH 1))
      (edgesAfterWall_subset_edges H _) hne1 = {3, 4, 5, 6} :=
    Finset.mem_singleton.mp (hset1.subset (hH.minEdge_mem _ _ hne1))
  have hx2 : greedyWall (by decide) hH 2 = wallBefore 6 :=
    (greedyWall_succ_eq_of_eq_minEdge (by decide) hH hne1 hc₂ hmin1).trans
      (congrArg wallBefore (hu₂ 3))
  have hw2 : edgesAfterWall H (greedyWall (by decide) hH 2) = ∅ := by
    rw [hx2, edgesAfterWall_def, hHE]
    simp only [E, Finset.filter_insert, Finset.filter_singleton]
    decide
  have hs : greedyStepCount (by decide) hH = 2 := le_antisymm
    ((edgesAfterWall_greedyWall_eq_empty_iff (by decide) hH).mp hw2)
    ((edgesAfterWall_greedyWall_nonempty_iff (by decide) hH).mp hne1)
  have hsw : greedySwitches (by decide) hH = {wallBefore 3, wallBefore 6} := by
    have hicc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [greedySwitches_def, hs, hicc, Finset.image_insert, Finset.image_singleton, hx1, hx2]
  have hf_mono : ({0, 1, 2, 6} : Finset (Fin 7)) ∈
      monochromaticEdges H (greedyColoring (by decide) hH) := by
    rw [mem_monochromaticEdges_iff, hHE, greedyColoring_def, hsw, isMonochromatic_def]
    refine ⟨by simp [E], fun u hu v hv ↦ ?_⟩
    revert u v; decide
  exact ⟨H, hH, {0, 1, 2, 6}, hs, hf_mono,
    isPosEdge_two_of_mem_mono_greedyColoring hH hf_mono⟩

end GreedyInvariants

/-! ### Simple `3`-coloring algorithm on `Fin n` -/

section ModThreeColoring

variable {n : ℕ}

/-- Modulo-`3` switch-incrementing coloring `\overline{c} : Fin n → Fin 3` associated to a wall
finset `S`: vertex `v` receives the residue modulo `3` of the number of interior walls of `S`
strictly preceding `v`. -/
@[expose]
def modThreeColoring (S : Finset (Wall n)) (v : Fin n) : Fin 3 :=
  ⟨#((S.filter Wall.IsInterior).filter (WallLtVertex · v)) % 3, Nat.mod_lt _ (by decide)⟩

lemma modThreeColoring_def (S : Finset (Wall n)) (v : Fin n) :
    modThreeColoring S v =
      ⟨#((S.filter Wall.IsInterior).filter (WallLtVertex · v)) % 3, Nat.mod_lt _ (by decide)⟩ :=
  rfl

@[simp]
theorem val_modThreeColoring (S : Finset (Wall n)) (v : Fin n) :
    (modThreeColoring S v).val =
      #((S.filter Wall.IsInterior).filter (WallLtVertex · v)) % 3 := rfl

/-- The first vertex `⟨0, hn⟩` always receives color `0 : Fin 3` under `modThreeColoring S`. -/
@[simp]
theorem modThreeColoring_zero (hn : 1 ≤ n) (S : Finset (Wall n)) :
    modThreeColoring S ⟨0, hn⟩ = 0 := by
  have hemp : ((S.filter Wall.IsInterior).filter (WallLtVertex · ⟨0, hn⟩)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Wall.isInterior_iff_val, wallLtVertex_def,
      Finset.notMem_empty, iff_false]
    omega
  ext; simp [hemp]

/-- **Vertex-by-vertex recurrence of `modThreeColoring`.** For consecutive vertices
`u.val + 1 = v.val`, `modThreeColoring S v` increments `modThreeColoring S u` by `+ 1` in `Fin 3`
if `wallBefore v ∈ S`, and equals `modThreeColoring S u` otherwise. -/
theorem modThreeColoring_succ (S : Finset (Wall n)) {u v : Fin n} (huv : u.val + 1 = v.val) :
    modThreeColoring S v =
      if wallBefore v ∈ S then modThreeColoring S u + 1 else modThreeColoring S u := by
  let A := S.filter Wall.IsInterior
  let Fu := A.filter (WallLtVertex · u); let Fv := A.filter (WallLtVertex · v)
  have hv_int : (wallBefore v).IsInterior := isInterior_wallBefore_iff.mpr (by omega)
  have hnotFu : wallBefore v ∉ Fu := by
    simp only [Fu, Finset.mem_filter, wallLtVertex_def, val_wallBefore_val]; omega
  have hsplit : ∀ x : Wall n, WallLtVertex x v ↔ WallLtVertex x u ∨ x = wallBefore v := fun x ↦ by
    simp only [wallLtVertex_def, Wall.ext_iff, Fin.ext_iff, val_wallBefore_val]; omega
  by_cases hmem : wallBefore v ∈ S
  · have hmemA : wallBefore v ∈ A := Finset.mem_filter.mpr ⟨hmem, hv_int⟩
    have hFv : Fv = insert (wallBefore v) Fu := by
      ext x; simp only [Fv, Fu, Finset.mem_filter, Finset.mem_insert, hsplit]
      exact ⟨fun ⟨hxA, hxu⟩ ↦ hxu.elim (fun hx ↦ Or.inr ⟨hxA, hx⟩) Or.inl,
        fun hx ↦ hx.elim (fun hxeq ↦ ⟨hxeq ▸ hmemA, Or.inr hxeq⟩)
          fun ⟨hxA, hxu⟩ ↦ ⟨hxA, Or.inl hxu⟩⟩
    simp only [hmem, ↓reduceIte]; ext
    change #Fv % 3 = ((#Fu % 3) + 1) % 3
    rw [hFv, Finset.card_insert_of_notMem hnotFu]; omega
  · have hnotA : wallBefore v ∉ A := fun h ↦ hmem (Finset.mem_filter.mp h).1
    have hFv : Fv = Fu := by
      ext x; simp only [Fv, Fu, Finset.mem_filter, hsplit]
      exact ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxA, hxu.resolve_right fun hxeq ↦ hnotA (hxeq ▸ hxA)⟩,
        fun ⟨hxA, hxu⟩ ↦ ⟨hxA, Or.inl hxu⟩⟩
    simp only [hmem, ↓reduceIte]; ext; change #Fv % 3 = #Fu % 3; rw [hFv]

/-- **Modulo-`3` switch-count congruence characterization.** For `u ≤ v` in `Fin n`,
`modThreeColoring S u = modThreeColoring S v` holds if and only if the number of interior walls of
`S` strictly between `u` and `v` is divisible by `3`. -/
theorem modThreeColoring_eq_iff (S : Finset (Wall n)) {u v : Fin n} (huv : u ≤ v) :
    modThreeColoring S u = modThreeColoring S v ↔
      3 ∣ #((S.filter Wall.IsInterior).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x v) := by
  let A := S.filter Wall.IsInterior
  let Fu := A.filter (WallLtVertex · u); let Fv := A.filter (WallLtVertex · v)
  let Fuv := A.filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x v
  have hdisj : Disjoint Fu Fuv := Finset.disjoint_left.mpr fun x hxu hxuv ↦
    not_vertexLtWall.mpr (Finset.mem_filter.mp hxu).2 (Finset.mem_filter.mp hxuv).2.1
  have hunion : Fu ∪ Fuv = Fv := by
    ext x; simp only [Fu, Fuv, Fv, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (fun ⟨hxA, hxu⟩ ↦ ⟨hxA, hxu.trans_le huv⟩)
        fun ⟨hxA, _, hxv⟩ ↦ ⟨hxA, hxv⟩,
      fun ⟨hxA, hxv⟩ ↦ (vertexLtWall_or_wallLtVertex u x).elim
        (fun hux ↦ Or.inr ⟨hxA, hux, hxv⟩) fun hxu ↦ Or.inl ⟨hxA, hxu⟩⟩
  have hcard : #Fv = #Fu + #Fuv := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [Fin.ext_iff, val_modThreeColoring, val_modThreeColoring, Nat.dvd_iff_mod_eq_zero]
  change #Fu % 3 = #Fv % 3 ↔ #Fuv % 3 = 0
  rw [hcard]; omega

/-- **Proper `3`-coloring of finite `2`-shift-chains via Stage 1 switches.** For every
`2`-shift-chain `H` on `Fin n`, `modThreeColoring (greedySwitches (by decide) hH)` is a proper
`3`-coloring of `H.toHypergraph`. -/
theorem isProperColoring_modThree_greedySwitches {n : ℕ}
    {H : UniformHypergraph 2 (Fin n)} (hH : UniformChain.IsShiftChain H) :
    H.toHypergraph.IsProperColoring (modThreeColoring (greedySwitches (by decide) hH)) := by
  rw [Hypergraph.isProperColoring_def, UniformHypergraph.toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  let he_card : #e = 2 := H.edge_card e he
  let u := e.orderEmbOfFin he_card 0; let v := e.orderEmbOfFin he_card 1
  have huv : u ≤ v := (e.orderEmbOfFin he_card).monotone (by decide)
  refine ⟨u, e.orderEmbOfFin_mem he_card 0, v, e.orderEmbOfFin_mem he_card 1, fun hcol ↦ ?_⟩
  have hdvd := (modThreeColoring_eq_iff (greedySwitches (by decide) hH) huv).mp hcol
  have hfilt : ((greedySwitches (by decide) hH).filter Wall.IsInterior).filter
      (fun x ↦ VertexLtWall u x ∧ WallLtVertex x v) =
      (greedySwitches (by decide) hH).filter (EdgeContainsWall e) := by
    rw [Finset.filter_true_of_mem fun _ hx ↦ isInterior_of_mem_greedySwitches (by decide) hH hx]
    ext x; simp only [Finset.mem_filter, edgeContainsWall_iff_orderEmbOfFin he_card (by decide)]
    rfl
  rw [hfilt, ← switchCount_coloringOfSwitches, ← greedyColoring_def,
    Nat.dvd_iff_mod_eq_zero] at hdvd
  have hws := greedyColoring_isWellSpread_two (by decide) hH
  rw [isWellSpread_def] at hws
  have ⟨hge, hle⟩ := hws e he
  omega

end ModThreeColoring

/-! ### Unconditional `3`-colorability of general `r`-shift-chains (`2 ≤ r`) -/

namespace SetChain

private lemma isColorable_three_of_two {V : Type*} [LinearOrder V] {H : Hypergraph V}
    (hH : IsShiftChain H 2) : IsColorable H 3 :=
  isColorable_of_forall_fin (by decide) (fun _ _ H₀ hH₀ ↦ isColorable_iff.mpr
    ⟨modThreeColoring (greedySwitches (by decide) hH₀),
      isProperColoring_modThree_greedySwitches hH₀⟩) hH

/-- **Every `r`-shift-chain (`2 ≤ r`) over a linear order is properly `3`-colorable.** -/
theorem IsShiftChain.isColorable_three {V : Type*} [LinearOrder V] {H : Hypergraph V} {r : ℕ}
    (hH : IsShiftChain H r) (hr : 2 ≤ r) : IsColorable H 3 :=
  hH.isColorable_of_le hr fun _ h₀ ↦ isColorable_three_of_two h₀

end SetChain

namespace UniformChain

/-- **Every `r`-shift-chain (`2 ≤ r`) on `TauCeti.UniformHypergraph` over a linear order is
properly `3`-colorable.** -/
theorem IsShiftChain.isColorable_three {V : Type*} [LinearOrder V] {r : ℕ}
    {H : UniformHypergraph r V} (hH : IsShiftChain H) (hr : 2 ≤ r) :
    IsColorable H.toHypergraph 3 :=
  (isShiftChain_toHypergraph_iff.mpr hH).isColorable_three hr

end UniformChain

end Papers.arxiv_2609_31549

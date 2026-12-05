module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.GreedyInvariants

/-!
# Stage 2 Retreat Algorithm and Invariants `(Y1)`–`(Y2)`

Formalizes Stage 2 of the shift-chain 2-coloring algorithm (`posTwoEdges`, `retreatNext`,
`retreatWall`, `retreatSwitches`, `retreatColoring`, `retreatActiveEdge`, `retreatActiveIdx`),
proves the Stage 2 active-step pre-update ordering relations, and establishes invariants `(Y1)`
and `(Y2)` of `\label{lem:inv_34_retreat}` across all `t : ℕ`, together with wall monotonicity
and interiority. Invariants `(Y3)`–`(Y6)` and termination (`t₁^* < n`) are formalized in
`Papers.arxiv_2609_31549.RetreatTermination`.

## Main declarations

- **Stage 2 definitions and active step**:
  - `Papers.arxiv_2609_31549.posTwoEdges`, `Papers.arxiv_2609_31549.retreatNext`,
    `Papers.arxiv_2609_31549.retreatWall`, `Papers.arxiv_2609_31549.retreatSwitches`,
    `Papers.arxiv_2609_31549.retreatColoring`: `(3, 4)`-edge filter, one-step retreat update,
    `t`-indexed Stage 2 wall sequence `y_j(t)`, switch finset `Y(t)`, and coloring `c_t`.
  - `Papers.arxiv_2609_31549.retreatActiveEdge`,
    `Papers.arxiv_2609_31549.retreatActiveIdx`: maximal `(3, 4)`-edge `e(t)` and active
    switch index `i(t) ∈ [1, s - 1]` when `(3, 4)`-edges remain at step `t`.
- **Stage 2 invariants `(Y1)`–`(Y2)` and wall order API**:
  - `Papers.arxiv_2609_31549.retreatColoring_isWellSpread_two`,
    `Papers.arxiv_2609_31549.greedyWall_lt_retreatWall_le`: invariants `(Y1)` and `(Y2)`.
  - `Papers.arxiv_2609_31549.retreatWall_lt_retreatWall`,
    `Papers.arxiv_2609_31549.retreatWall_mono`,
    `Papers.arxiv_2609_31549.retreatActive_pre_order`: wall monotonicity and pre-update order.

## Source correspondence

Coverage of `main.tex`:
- Stage 2 retreat construction: `Papers.arxiv_2609_31549.posTwoEdges`,
  `Papers.arxiv_2609_31549.retreatNext`, `Papers.arxiv_2609_31549.retreatWall`,
  `Papers.arxiv_2609_31549.retreatSwitches`, `Papers.arxiv_2609_31549.retreatColoring`,
  `Papers.arxiv_2609_31549.retreatActiveEdge`, `Papers.arxiv_2609_31549.retreatActiveIdx`,
  `Papers.arxiv_2609_31549.retreatActive_pre_order`.
- Stage 2 invariants `(Y1)`–`(Y2)` (`\label{lem:inv_34_retreat}`,
  `\label{cond:inv_retreat_2blocks}`–`\label{cond:inv_retreat_xyx}`):
  `Papers.arxiv_2609_31549.retreatColoring_isWellSpread_two`,
  `Papers.arxiv_2609_31549.greedyWall_lt_retreatWall_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31549

open TauCeti (UniformHypergraph)
open scoped Finset

/-! ### Stage 2 definitions: `(3, 4)`-edges, retreat step, and active edge/index -/

section Stage2Defs

variable {n : ℕ}

/-- The finset of hyperedges of `H` that are `(3, 4)`-edges (`p = 2`) under `c`. -/
@[expose]
def posTwoEdges (H : UniformHypergraph 4 (Fin n)) (c : Fin n → Bool) :
    Finset (Finset (Fin n)) := H.edges.filter (IsPosEdge H c 2)

lemma posTwoEdges_def (H : UniformHypergraph 4 (Fin n)) (c : Fin n → Bool) :
    posTwoEdges H c = H.edges.filter (IsPosEdge H c 2) := rfl

@[simp, grind =]
theorem mem_posTwoEdges_iff {H : UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {e : Finset (Fin n)} : e ∈ posTwoEdges H c ↔ IsPosEdge H c 2 e := by
  rw [posTwoEdges_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_edges, h⟩⟩

theorem posTwoEdges_subset_edges (H : UniformHypergraph 4 (Fin n)) (c : Fin n → Bool) :
    posTwoEdges H c ⊆ H.edges := Finset.filter_subset _ _

/-- One-step Stage 2 update: pushes back the left switch `y_i` of the maximal `(3, 4)`-edge `e`
to `e₂⁻`, or leaves `y` unchanged if no `(3, 4)`-edges exist. -/
@[expose]
noncomputable def retreatNext (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (y : ℕ → Wall n) : ℕ → Wall n :=
  let s := greedyStepCount (by decide) hH
  let c := coloringOfSwitches ((Finset.Icc 1 s).image y)
  let E34 := posTwoEdges H c
  if hne : E34.Nonempty then
    let e := hH.maxEdge E34 (posTwoEdges_subset_edges H c) hne
    let he := (mem_posTwoEdges_iff.mp (hH.maxEdge_mem E34 _ hne)).1
    let J := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall e (y j)
    if hJ : J.Nonempty then
      let i := J.min' hJ
      fun j ↦ if j = i then wallBefore (e.orderEmbOfFin (H.edge_card e he) 2) else y j
    else y
  else y

lemma retreatNext_def (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (y : ℕ → Wall n) :
    retreatNext H hH y =
      let s := greedyStepCount (by decide) hH
      let c := coloringOfSwitches ((Finset.Icc 1 s).image y)
      let E34 := posTwoEdges H c
      if hne : E34.Nonempty then
        let e := hH.maxEdge E34 (posTwoEdges_subset_edges H c) hne
        let he := (mem_posTwoEdges_iff.mp (hH.maxEdge_mem E34 _ hne)).1
        let J := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall e (y j)
        if hJ : J.Nonempty then
          let i := J.min' hJ
          fun j ↦ if j = i then wallBefore (e.orderEmbOfFin (H.edge_card e he) 2) else y j
        else y
      else y := rfl

/-- Stage 2 wall sequence `y_j(t)`, initialized to `greedyWall` on `j ≤ s` and `⊤` above `s`. -/
@[expose]
noncomputable def retreatWall (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) : ℕ → ℕ → Wall n
  | 0 => fun j ↦ if j ≤ greedyStepCount (by decide) hH then greedyWall (by decide) hH j else ⊤
  | t + 1 => retreatNext H hH (retreatWall H hH t)

theorem retreatWall_zero (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (j : ℕ) : retreatWall H hH 0 j =
      if j ≤ greedyStepCount (by decide) hH then greedyWall (by decide) hH j else ⊤ := rfl

theorem retreatWall_succ (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) : retreatWall H hH (t + 1) = retreatNext H hH (retreatWall H hH t) := rfl

/-- Stage 2 switch finset `Y(t) = {y_1(t), …, y_s(t)}`. -/
@[expose]
noncomputable def retreatSwitches (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ) : Finset (Wall n) :=
  (Finset.Icc 1 (greedyStepCount (by decide) hH)).image (retreatWall H hH t)

lemma retreatSwitches_def (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) : retreatSwitches H hH t =
      (Finset.Icc 1 (greedyStepCount (by decide) hH)).image (retreatWall H hH t) := rfl

@[simp, grind =]
theorem mem_retreatSwitches_iff {H : UniformHypergraph 4 (Fin n)}
    {hH : UniformChain.IsShiftChain H} {t : ℕ} {x : Wall n} :
    x ∈ retreatSwitches H hH t ↔
      ∃ j, (1 ≤ j ∧ j ≤ greedyStepCount (by decide) hH) ∧ retreatWall H hH t j = x := by
  simp [retreatSwitches_def]

/-- Stage 2 two-coloring `c_t = coloringOfSwitches (retreatSwitches H hH t)`. -/
@[expose]
noncomputable def retreatColoring (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ) : Fin n → Bool :=
  coloringOfSwitches (retreatSwitches H hH t)

lemma retreatColoring_def (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) : retreatColoring H hH t = coloringOfSwitches (retreatSwitches H hH t) := rfl

@[simp]
theorem retreatSwitches_zero (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) :
    retreatSwitches H hH 0 = greedySwitches (by decide) hH := by
  ext x; simp only [mem_retreatSwitches_iff, mem_greedySwitches_iff]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [retreatWall_zero, ite_eq_left hj.2]

@[simp]
theorem retreatColoring_zero (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) :
    retreatColoring H hH 0 = greedyColoring (by decide) hH := by
  rw [retreatColoring_def, retreatSwitches_zero, greedyColoring_def]

/-- Maximal `(3, 4)`-edge `e(t)` in `retreatColoring H hH t` when `(3, 4)`-edges remain. -/
@[expose]
noncomputable def retreatActiveEdge (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) : Finset (Fin n) :=
  hH.maxEdge (posTwoEdges H (retreatColoring H hH t)) (posTwoEdges_subset_edges H _) hne

lemma retreatActiveEdge_def (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatActiveEdge H hH t hne =
      hH.maxEdge (posTwoEdges H (retreatColoring H hH t)) (posTwoEdges_subset_edges H _) hne :=
  rfl

theorem retreatActiveEdge_mem_posTwoEdges (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatActiveEdge H hH t hne ∈ posTwoEdges H (retreatColoring H hH t) :=
  hH.maxEdge_mem _ _ hne

theorem retreatActiveEdge_isPosEdge (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    IsPosEdge H (retreatColoring H hH t) 2 (retreatActiveEdge H hH t hne) :=
  mem_posTwoEdges_iff.mp (retreatActiveEdge_mem_posTwoEdges H hH t hne)

theorem retreatActiveEdge_mem_edges (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatActiveEdge H hH t hne ∈ H.edges :=
  (retreatActiveEdge_isPosEdge H hH t hne).mem_edges

@[simp]
theorem card_retreatActiveEdge (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    #(retreatActiveEdge H hH t hne) = 4 :=
  H.edge_card _ (retreatActiveEdge_mem_edges H hH t hne)

theorem le_retreatActiveEdge (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) {f : Finset (Fin n)}
    (hf : f ∈ posTwoEdges H (retreatColoring H hH t)) :
    UniformChain.EdgeLe f (retreatActiveEdge H hH t hne)
      (H.edge_card f (posTwoEdges_subset_edges H _ hf)) (card_retreatActiveEdge H hH t hne) :=
  hH.le_maxEdge _ _ hne hf

theorem retreatActiveIdx_nonempty (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    ((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
      fun j ↦ EdgeContainsWall (retreatActiveEdge H hH t hne)
        (retreatWall H hH t j)).Nonempty := by
  have hsc : #(edgeSwitches (retreatColoring H hH t) (retreatActiveEdge H hH t hne)) = 2 :=
    (retreatActiveEdge_isPosEdge H hH t hne).switchCount_eq_two
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hsc ▸ Nat.zero_lt_two)
  rw [retreatColoring_def, edgeSwitches_coloringOfSwitches, retreatSwitches_def,
    Finset.filter_image] at hw
  obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hw; exact ⟨j, hj⟩

/-- Active switch index `i(t) ∈ [1, s]` at step `t`: least index in `Finset.Icc 1 s` whose
Stage 2 wall is contained in `retreatActiveEdge H hH t hne`. -/
@[expose]
noncomputable def retreatActiveIdx (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) : ℕ :=
  ((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
    fun j ↦ EdgeContainsWall (retreatActiveEdge H hH t hne) (retreatWall H hH t j)).min'
      (retreatActiveIdx_nonempty H hH t hne)

lemma retreatActiveIdx_def (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatActiveIdx H hH t hne =
      ((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
        fun j ↦ EdgeContainsWall (retreatActiveEdge H hH t hne) (retreatWall H hH t j)).min'
          (retreatActiveIdx_nonempty H hH t hne) := rfl

theorem retreatWall_succ_of_eq_empty (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hemp : posTwoEdges H (retreatColoring H hH t) = ∅) :
    retreatWall H hH (t + 1) = retreatWall H hH t := by
  rw [retreatWall_succ, retreatNext_def]
  exact dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hemp)

theorem retreatWall_succ_of_nonempty (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatWall H hH (t + 1) = fun j ↦
      if j = retreatActiveIdx H hH t hne then
        wallBefore ((retreatActiveEdge H hH t hne).orderEmbOfFin
          (card_retreatActiveEdge H hH t hne) 2)
      else retreatWall H hH t j := by
  rw [retreatWall_succ, retreatNext_def]; dsimp only
  split_ifs with h1 h2
  · rfl
  · exact absurd (retreatActiveIdx_nonempty H hH t hne) h2
  · exact absurd hne h1

theorem retreatWall_succ_activeIdx (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne) =
      wallBefore ((retreatActiveEdge H hH t hne).orderEmbOfFin
        (card_retreatActiveEdge H hH t hne) 2) := by
  rw [retreatWall_succ_of_nonempty H hH hne]; exact ite_eq_left rfl

theorem retreatWall_succ_ne_activeIdx (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) {j : ℕ}
    (hj : j ≠ retreatActiveIdx H hH t hne) :
    retreatWall H hH (t + 1) j = retreatWall H hH t j := by
  rw [retreatWall_succ_of_nonempty H hH hne]; exact ite_eq_right hj

theorem retreatWall_zero_idx (H : UniformHypergraph 4 (Fin n)) (hH : UniformChain.IsShiftChain H)
    (t : ℕ) : retreatWall H hH t 0 = ⊥ := by
  induction t with
  | zero => simp [retreatWall_zero]
  | succ t ih =>
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · have hi1 : 1 ≤ retreatActiveIdx H hH t hne :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
      rw [retreatWall_succ_ne_activeIdx H hH hne (by omega), ih]
    · rw [retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne), ih]

theorem retreatWall_gt_stepCount (H : UniformHypergraph 4 (Fin n))
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {j : ℕ} (hj : greedyStepCount (by decide) hH < j) :
    retreatWall H hH t j = ⊤ := by
  induction t with
  | zero => rw [retreatWall_zero, ite_eq_right (by omega)]
  | succ t ih =>
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · have his : retreatActiveIdx H hH t hne ≤ greedyStepCount (by decide) hH :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2
      rw [retreatWall_succ_ne_activeIdx H hH hne (by omega), ih]
    · rw [retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne), ih]

end Stage2Defs

/-! ### Stage 2 invariant induction (`(Y1)`–`(Y2)`) and active-step pre-order -/

section Stage2Invariants

variable {n : ℕ} {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H)

private def Y2Prop (t : ℕ) : Prop :=
  ∀ {j : ℕ}, 1 ≤ j → j ≤ greedyStepCount (by decide) hH →
    greedyWall (by decide) hH (j - 1) < retreatWall H hH t j ∧
      retreatWall H hH t j ≤ greedyWall (by decide) hH j

private lemma not_edgeContainsWall_lt_of_left {f : Finset (Fin n)} (hc4 : #f = 4) {w : Wall n}
    (hn : ¬ EdgeContainsWall f w) (h3 : WallLtVertex w (f.orderEmbOfFin hc4 3)) :
    WallLtVertex w (f.orderEmbOfFin hc4 0) := by
  rcases (not_edgeContainsWall_iff (Finset.card_pos.mp (by rw [hc4]; decide))).mp hn with h | h
  · exact (wallLtEdge_iff_four hc4).mp h
  · exact absurd (((edgeLtWall_iff_four hc4).mp h).lt_of_wallLtVertex h3) (lt_irrefl _)

private lemma not_edgeContainsWall_gt_of_right {f : Finset (Fin n)} (hc4 : #f = 4) {w : Wall n}
    (hn : ¬ EdgeContainsWall f w) (h0 : VertexLtWall (f.orderEmbOfFin hc4 0) w) :
    VertexLtWall (f.orderEmbOfFin hc4 3) w := by
  rcases (not_edgeContainsWall_iff (Finset.card_pos.mp (by rw [hc4]; decide))).mp hn with h | h
  · exact absurd ((wallLtEdge_iff_four hc4).mp h) (not_wallLtVertex.mpr h0)
  · exact (edgeLtWall_iff_four hc4).mp h

private lemma isInterior_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) {j : ℕ} (hj1 : 1 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH) : (retreatWall H hH t j).IsInterior :=
  ⟨bot_le.trans_lt (hy2 hj1 hjs).1,
    (hy2 hj1 hjs).2.trans_lt (isInterior_greedyWall (by decide) hH hj1 hjs).2⟩

private lemma wall_lt_succ_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) {j : ℕ}
    (hj : j < greedyStepCount (by decide) hH) :
    retreatWall H hH t j < retreatWall H hH t (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [retreatWall_zero_idx]; exact (isInterior_of_y2 hH hy2 le_rfl hj).1
  · exact (hy2 hj1 hj.le).2.trans_lt (hy2 (by omega) hj).1

private lemma wall_lt_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) {j k : ℕ} (hjk : j < k)
    (hks : k ≤ greedyStepCount (by decide) hH) :
    retreatWall H hH t j < retreatWall H hH t k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  induction d with
  | zero => exact wall_lt_succ_of_y2 hH hy2 (by omega)
  | succ d ih =>
    have h1 : retreatWall H hH t j < retreatWall H hH t (j + (d + 1)) := ih (by omega) (by omega)
    have h2 := wall_lt_succ_of_y2 hH hy2 (by omega : j + d + 1 < greedyStepCount (by decide) hH)
    exact h1.trans (by simpa [Nat.add_assoc] using h2)

private lemma wall_le_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) {j k : ℕ} (hjk : j ≤ k)
    (hks : k ≤ greedyStepCount (by decide) hH) :
    retreatWall H hH t j ≤ retreatWall H hH t k :=
  (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (wall_lt_of_y2 hH hy2 hlt hks).le

private lemma injOn_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) :
    Set.InjOn (retreatWall H hH t) (Finset.Icc 1 (greedyStepCount (by decide) hH) : Set ℕ) := by
  intro a ha b hb heq; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact (ne_of_lt (wall_lt_of_y2 hH hy2 h hb.2) heq).elim
  · rfl
  · exact (ne_of_gt (wall_lt_of_y2 hH hy2 h ha.2) heq).elim

private lemma edgeSwitches_retreat_eq_filter (t : ℕ) (f : Finset (Fin n)) :
    edgeSwitches (retreatColoring H hH t) f =
      ((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
        fun j ↦ EdgeContainsWall f (retreatWall H hH t j)).image (retreatWall H hH t) := by
  rw [retreatColoring_def, edgeSwitches_coloringOfSwitches, retreatSwitches_def,
    Finset.filter_image]

private lemma switchCount_retreat_eq_card {t : ℕ} (hy2 : Y2Prop hH t) (f : Finset (Fin n)) :
    switchCount (retreatColoring H hH t) f =
      #((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
        fun j ↦ EdgeContainsWall f (retreatWall H hH t j)) := by
  rw [switchCount_def, edgeSwitches_retreat_eq_filter]
  exact Finset.card_image_of_injOn ((injOn_of_y2 hH hy2).mono (Finset.filter_subset _ _))

private lemma eq_or_eq_of_edgeSwitches_pair {t : ℕ} (hy2 : Y2Prop hH t) {f : Finset (Fin n)}
    {a b k : ℕ} (ha1 : 1 ≤ a) (has : a ≤ greedyStepCount (by decide) hH)
    (hb1 : 1 ≤ b) (hbs : b ≤ greedyStepCount (by decide) hH)
    (hk1 : 1 ≤ k) (hks : k ≤ greedyStepCount (by decide) hH)
    (hsw : edgeSwitches (retreatColoring H hH t) f =
      {retreatWall H hH t a, retreatWall H hH t b})
    (hc : EdgeContainsWall f (retreatWall H hH t k)) : k = a ∨ k = b := by
  have hmem : retreatWall H hH t k ∈
      ({retreatWall H hH t a, retreatWall H hH t b} : Finset (Wall n)) := by
    rw [← hsw, edgeSwitches_retreat_eq_filter]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hks⟩, hc⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hinj := injOn_of_y2 hH hy2
  exact hmem.imp
    (hinj (Finset.mem_Icc.mpr ⟨hk1, hks⟩) (Finset.mem_Icc.mpr ⟨ha1, has⟩))
    (hinj (Finset.mem_Icc.mpr ⟨hk1, hks⟩) (Finset.mem_Icc.mpr ⟨hb1, hbs⟩))

private lemma existsUnique_pair_of_y2 {t : ℕ} (hy2 : Y2Prop hH t) {f : Finset (Fin n)}
    (hsc : switchCount (retreatColoring H hH t) f = 2) :
    ∃! i : ℕ, 1 ≤ i ∧ i + 1 ≤ greedyStepCount (by decide) hH ∧
      edgeSwitches (retreatColoring H hH t) f =
        {retreatWall H hH t i, retreatWall H hH t (i + 1)} := by
  let s := greedyStepCount (by decide) hH
  let J := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall f (retreatWall H hH t j)
  have hcardJ : #J = 2 := by rw [← switchCount_retreat_eq_card hH hy2 f, hsc]
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  let a := J.min' hJne; let b := J.max' hJne
  have haJ := J.min'_mem hJne; have hbJ := J.max'_mem hJne
  have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp haJ).1
  have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hbJ).1
  have hJ_icc : J = Finset.Icc a b := by
    ext j; simp only [J, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hj ↦ ⟨J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj.1, hj.2⟩),
        J.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj.1, hj.2⟩)⟩,
      fun ⟨haj, hjb⟩ ↦ ⟨⟨by omega, by omega⟩, edgeContainsWall_of_le_of_le
        (Finset.mem_filter.mp haJ).2 (Finset.mem_filter.mp hbJ).2
        (wall_le_of_y2 hH hy2 haj (by omega)) (wall_le_of_y2 hH hy2 hjb hb_icc.2)⟩⟩
  have hba : b = a + 1 := by
    have : #(Finset.Icc a b) = 2 := hJ_icc ▸ hcardJ; rw [Nat.card_Icc] at this; omega
  have hpair : J = {a, a + 1} := by
    rw [hJ_icc, hba]; ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have ha_sw : edgeSwitches (retreatColoring H hH t) f =
      {retreatWall H hH t a, retreatWall H hH t (a + 1)} := by
    rw [edgeSwitches_retreat_eq_filter]; change J.image (retreatWall H hH t) = _
    rw [hpair, Finset.image_insert, Finset.image_singleton]
  refine ⟨a, ⟨ha_icc.1, by omega, ha_sw⟩, fun j ⟨hj1, hjs, hj_sw⟩ ↦ ?_⟩
  rcases eq_or_eq_of_edgeSwitches_pair hH hy2 ha_icc.1 (by omega) (by omega) (by omega)
    hj1 (by omega) ha_sw (mem_edgeSwitches_iff.mp (hj_sw ▸ Finset.mem_insert_self _ _)).2
    with hja | _
  · exact hja
  · rcases eq_or_eq_of_edgeSwitches_pair hH hy2 ha_icc.1 (by omega) (by omega) (by omega)
      (by omega) hjs ha_sw
      (mem_edgeSwitches_iff.mp (hj_sw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      with _ | _ <;> omega

private lemma active_pre_order_of_y2 {t : ℕ} (hy2 : Y2Prop hH t)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    let s := greedyStepCount (by decide) hH
    let e := retreatActiveEdge H hH t hne
    let i := retreatActiveIdx H hH t hne
    let he_card := card_retreatActiveEdge H hH t hne
    (1 ≤ i ∧ i + 1 ≤ s) ∧
    edgeSwitches (retreatColoring H hH t) e = {retreatWall H hH t i, retreatWall H hH t (i + 1)} ∧
    WallLtVertex (retreatWall H hH t (i - 1)) (e.orderEmbOfFin he_card 0) ∧
    VertexLtWall (e.orderEmbOfFin he_card 2) (retreatWall H hH t i) ∧
    retreatWall H hH t i < retreatWall H hH t (i + 1) ∧
    WallLtVertex (retreatWall H hH t (i + 1)) (e.orderEmbOfFin he_card 3) ∧
    VertexLtWall (e.orderEmbOfFin he_card 3) (retreatWall H hH t (i + 2)) := by
  intro s e i he_card
  have he := retreatActiveEdge_isPosEdge H hH t hne
  obtain ⟨a, ⟨ha1, has, ha_sw⟩, -⟩ := existsUnique_pair_of_y2 hH hy2 he.switchCount_eq_two
  let J := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall e (retreatWall H hH t j)
  have haJ : a ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
    (mem_edgeSwitches_iff.mp (ha_sw ▸ Finset.mem_insert_self _ _)).2⟩
  have hia : i = a := le_antisymm (J.min'_le a haJ) (by
    obtain ⟨hi_icc, hi_cont⟩ :=
      Finset.mem_filter.mp (J.min'_mem (retreatActiveIdx_nonempty H hH t hne))
    have hi_bounds := Finset.mem_Icc.mp hi_icc
    have hcases := eq_or_eq_of_edgeSwitches_pair hH hy2 ha1 (by omega) (by omega) has
      hi_bounds.1 hi_bounds.2 ha_sw hi_cont
    rw [← retreatActiveIdx_def] at hcases; rcases hcases with h | h <;> omega)
  have hi1 : 1 ≤ i := hia ▸ ha1; have his : i + 1 ≤ s := hia ▸ has
  have hi_sw : edgeSwitches (retreatColoring H hH t) e =
      {retreatWall H hH t i, retreatWall H hH t (i + 1)} := hia ▸ ha_sw
  have hmem_i : retreatWall H hH t i ∈ edgeSwitches (retreatColoring H hH t) e :=
    hi_sw ▸ Finset.mem_insert_self _ _
  have hpos_i := he.hasPosition_of_mem hmem_i
  have hpos_i1 := he.hasPosition_of_mem
    (hi_sw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨⟨hi1, his⟩, hi_sw, ?_, hpos_i.1,
    wall_lt_of_y2 hH hy2 (Nat.lt_succ_self i) his, hpos_i1.2, ?_⟩
  · rcases Nat.lt_or_eq_of_le hi1 with hi2 | _
    · exact not_edgeContainsWall_lt_of_left he_card (fun hc ↦
        not_lt_of_ge (J.min'_le (i - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩)) (by omega : i - 1 < i))
        (hpos_i.2.of_le_left (wall_lt_of_y2 hH hy2 (by omega : i - 1 < i) (by omega)).le)
    · have hi_sub : i - 1 = 0 := by omega
      rw [hi_sub, retreatWall_zero_idx]; exact wallLtVertex_bot _
  · rcases Nat.lt_or_eq_of_le his with his_lt | _
    · exact not_edgeContainsWall_gt_of_right he_card (fun hc ↦ by
        rcases eq_or_eq_of_edgeSwitches_pair hH hy2 hi1 (by omega) (by omega) his
          (by omega) (by omega) hi_sw hc with _ | _ <;> omega)
        (((edgeContainsWall_iff_four he_card).mp (mem_edgeSwitches_iff.mp hmem_i).2).1.trans_le
          (wall_lt_of_y2 hH hy2 (by omega : i < i + 2) (by omega)).le)
    · rw [retreatWall_gt_stepCount H hH t (by omega : s < i + 2)]; exact vertexLtWall_top _

private lemma greedy_prev_lt_active {t : ℕ} (hy2 : Y2Prop hH t)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    let e := retreatActiveEdge H hH t hne
    let i := retreatActiveIdx H hH t hne
    WallLtVertex (greedyWall (by decide) hH (i - 1))
      (e.orderEmbOfFin (card_retreatActiveEdge H hH t hne) 0) := by
  have hpre := active_pre_order_of_y2 hH hy2 hne
  rcases Nat.lt_or_eq_of_le hpre.1.1 with hi2 | _
  · by_contra hnot
    have hxi_lt_yi1 := (hy2 (by omega) hpre.1.2).1
    have heq := greedyWall_eq_wallBefore_three hH (retreatActiveEdge_mem_edges H hH t hne)
      hpre.1.1 (by omega) (not_wallLtVertex.mp hnot) (hpre.2.2.2.2.2.1.of_le_left hxi_lt_yi1.le)
    exact ne_of_lt (hxi_lt_yi1.trans_le (wallLtVertex_iff_le_wallBefore.mp hpre.2.2.2.2.2.1))
      heq
  · have hi_sub : retreatActiveIdx H hH t hne - 1 = 0 := by omega
    change WallLtVertex (greedyWall (by decide) hH (retreatActiveIdx H hH t hne - 1)) _
    rw [hi_sub, greedyWall_zero]; exact wallLtVertex_bot _

private lemma retreat_step_y2 {t : ℕ} (hy2 : Y2Prop hH t)
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    Y2Prop hH (t + 1) ∧
      retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne) <
        retreatWall H hH t (retreatActiveIdx H hH t hne) := by
  have hpre := active_pre_order_of_y2 hH hy2 hne
  have hx_lt := greedy_prev_lt_active hH hy2 hne
  have hlt_yi : retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne) <
      retreatWall H hH t (retreatActiveIdx H hH t hne) := by
    rw [retreatWall_succ_activeIdx H hH hne, wallBefore_lt_iff_vertexLtWall]; exact hpre.2.2.2.1
  refine ⟨fun {j} hj1 hjs ↦ ?_, hlt_yi⟩
  by_cases hji : j = retreatActiveIdx H hH t hne
  · have hlow : greedyWall (by decide) hH (j - 1) < retreatWall H hH (t + 1) j := by
      rw [hji, retreatWall_succ_activeIdx H hH hne]
      exact (wallLtVertex_iff_le_wallBefore.mp hx_lt).trans_lt (wallBefore_lt_wallBefore.mpr
        (((retreatActiveEdge H hH t hne).orderEmbOfFin
          (card_retreatActiveEdge H hH t hne)).strictMono (by decide : (0 : Fin 4) < 2)))
    exact ⟨hlow, (hji ▸ hlt_yi).le.trans (hy2 hj1 hjs).2⟩
  · rw [retreatWall_succ_ne_activeIdx H hH hne hji]; exact hy2 hj1 hjs

private lemma retreat_step_y1 {t : ℕ} (hy1 : IsWellSpread H (retreatColoring H hH t) 2)
    (hy2 : Y2Prop hH t) (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty)
    (hy2' : Y2Prop hH (t + 1))
    (hlt_yi : retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne) <
      retreatWall H hH t (retreatActiveIdx H hH t hne)) :
    IsWellSpread H (retreatColoring H hH (t + 1)) 2 := by
  let s := greedyStepCount (by decide) hH
  let e := retreatActiveEdge H hH t hne
  let i := retreatActiveIdx H hH t hne
  let he_card := card_retreatActiveEdge H hH t hne
  have hpre := active_pre_order_of_y2 hH hy2 hne
  have hx_lt := greedy_prev_lt_active hH hy2 hne
  rw [isWellSpread_def]; intro f hf
  let hf_card := H.edge_card f hf
  let J := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall f (retreatWall H hH t j)
  let J' := (Finset.Icc 1 s).filter fun j ↦ EdgeContainsWall f (retreatWall H hH (t + 1) j)
  have hsc : switchCount (retreatColoring H hH t) f = #J := switchCount_retreat_eq_card hH hy2 f
  have hsc' : switchCount (retreatColoring H hH (t + 1)) f = #J' :=
    switchCount_retreat_eq_card hH hy2' f
  constructor
  · by_contra hlt1
    have hJ'_emp : J' = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [← hsc]; exact (hy1 f hf).1)
    have hki : k = i := by
      by_contra hne_i; exact (hJ'_emp ▸ Finset.notMem_empty k) (by
        simp only [J', Finset.mem_filter, retreatWall_succ_ne_activeIdx H hH hne hne_i]
        exact Finset.mem_filter.mp hk)
    have hi_cont : EdgeContainsWall f (retreatWall H hH t i) := hki ▸ (Finset.mem_filter.mp hk).2
    have hwl' := not_edgeContainsWall_lt_of_left hf_card (fun hc ↦
      (hJ'_emp ▸ Finset.notMem_empty i)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpre.1.1, by omega⟩, hc⟩))
      (((edgeContainsWall_iff_four hf_card).mp hi_cont).2.of_le_left hlt_yi.le)
    have he0_lt_y' : VertexLtWall (e.orderEmbOfFin he_card 0) (retreatWall H hH (t + 1) i) := by
      rw [retreatWall_succ_activeIdx H hH hne, ← wallBefore_lt_iff_vertexLtWall,
        wallBefore_lt_wallBefore]
      exact (e.orderEmbOfFin he_card).strictMono (by decide : (0 : Fin 4) < 2)
    have hf3_lt_yi1 := not_edgeContainsWall_gt_of_right hf_card (fun hc ↦
      (hJ'_emp ▸ Finset.notMem_empty (i + 1)) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hpre.1.2⟩,
          by rw [retreatWall_succ_ne_activeIdx H hH hne (by omega)]; exact hc⟩))
      (((edgeContainsWall_iff_four hf_card).mp hi_cont).1.trans_le hpre.2.2.2.2.1.le)
    rcases hH.edgeLe_or_edgeLe (retreatActiveEdge_mem_edges H hH t hne) hf with hef | hfe
    · exact not_le_of_gt (hf3_lt_yi1.lt_of_wallLtVertex hpre.2.2.2.2.2.1)
        (hef.orderEmbOfFin_le 3)
    · exact not_le_of_gt (he0_lt_y'.lt_of_wallLtVertex hwl') (hfe.orderEmbOfFin_le 0)
  · by_contra hgt2
    have hcardJ : #J ≤ 2 := by rw [← hsc]; exact (hy1 f hf).2
    have hsub_of : (i ∈ J' → i ∈ J) → J' ⊆ J := fun himp k hk ↦ by
      by_cases hki : k = i
      · exact hki ▸ himp (hki ▸ hk)
      · simp only [J, Finset.mem_filter]; rw [← retreatWall_succ_ne_activeIdx H hH hne hki]
        exact Finset.mem_filter.mp hk
    have hi_J' : i ∈ J' := by
      by_contra hni; exact absurd ((Finset.card_le_card (hsub_of fun h ↦ absurd h hni)).trans
        hcardJ) (by omega)
    have hi_nJ : i ∉ J := fun hiJ ↦
      absurd ((Finset.card_le_card (hsub_of fun _ ↦ hiJ)).trans hcardJ) (by omega)
    have hf3_lt_yi := not_edgeContainsWall_gt_of_right hf_card
      (fun hc ↦ hi_nJ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpre.1.1, by omega⟩, hc⟩))
      (((edgeContainsWall_iff_four hf_card).mp (Finset.mem_filter.mp hi_J').2).1.trans_le
        hlt_yi.le)
    have hk_le_i : ∀ k ∈ J', k ≤ i := fun k hk ↦ by
      by_contra hlt
      have hy_lt : retreatWall H hH t i < retreatWall H hH (t + 1) k := by
        rw [retreatWall_succ_ne_activeIdx H hH hne (by omega)]
        exact wall_lt_of_y2 hH hy2 (Nat.lt_of_not_ge hlt)
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      exact absurd (hf3_lt_yi.lt_of_wallLtVertex
        (((edgeContainsWall_iff_four hf_card).mp (Finset.mem_filter.mp hk).2).2.of_le_left
          hy_lt.le)) (lt_irrefl _)
    have hJ'ne : J'.Nonempty := Finset.card_pos.mp (by omega)
    let a := J'.min' hJ'ne
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (J'.min'_mem hJ'ne)).1).1
    have hcard_icc : #J' ≤ #(Finset.Icc a i) := Finset.card_le_card fun k hk ↦
      Finset.mem_Icc.mpr ⟨J'.min'_le k hk, hk_le_i k hk⟩
    rw [Nat.card_Icc] at hcard_icc
    have hi2_cont : EdgeContainsWall f (retreatWall H hH t (i - 2)) := by
      have hc' := edgeContainsWall_of_le_of_le (Finset.mem_filter.mp (J'.min'_mem hJ'ne)).2
        (Finset.mem_filter.mp hi_J').2 (wall_le_of_y2 hH hy2' (by omega) (by omega : i - 2 ≤ s))
        (wall_le_of_y2 hH hy2' (by omega) (by omega : i ≤ s))
      rwa [retreatWall_succ_ne_activeIdx H hH hne (by omega)] at hc'
    have hxi1_lt_yi' : greedyWall (by decide) hH (i - 1) < retreatWall H hH (t + 1) i := by
      rw [retreatWall_succ_activeIdx H hH hne]
      exact (wallLtVertex_iff_le_wallBefore.mp hx_lt).trans_lt (wallBefore_lt_wallBefore.mpr
        ((e.orderEmbOfFin he_card).strictMono (by decide : (0 : Fin 4) < 2)))
    have hyi'_f3 := ((edgeContainsWall_iff_four hf_card).mp (Finset.mem_filter.mp hi_J').2).2
    have hf0_lt_xi2 : VertexLtWall (f.orderEmbOfFin hf_card 0)
        (greedyWall (by decide) hH (i - 2)) :=
      ((edgeContainsWall_iff_four hf_card).mp hi2_cont).1.trans_le
        (hy2 (by omega) (by omega : i - 2 ≤ s)).2
    have hxi2_lt_xi1 :=
      greedyWall_lt_greedyWall (by decide) hH (by omega : i - 2 < i - 1) (by omega)
    have hidx : (i - 2) + 1 = i - 1 := by omega
    have heq := greedyWall_succ_eq_wallBefore_three hH hf (by omega : (i - 2) + 1 ≤ s)
      ((edgeContainsWall_iff_four hf_card).mpr
        ⟨hf0_lt_xi2, hyi'_f3.of_le_left (hxi2_lt_xi1.le.trans hxi1_lt_yi'.le)⟩)
      (by rw [hidx]; exact ((edgeContainsWall_iff_four hf_card).mpr
        ⟨hf0_lt_xi2.trans_le hxi2_lt_xi1.le, hyi'_f3.of_le_left hxi1_lt_yi'.le⟩))
    rw [hidx] at heq
    exact ne_of_lt (hxi1_lt_yi'.trans_le (wallLtVertex_iff_le_wallBefore.mp hyi'_f3)) heq

private lemma retreat_invariants_y1_y2 (t : ℕ) :
    IsWellSpread H (retreatColoring H hH t) 2 ∧ Y2Prop hH t := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [retreatColoring_zero]; exact greedyColoring_isWellSpread_two (by decide) hH
    · intro j hj1 hjs; rw [retreatWall_zero, ite_eq_left hjs]
      exact ⟨greedyWall_lt_greedyWall (by decide) hH (by omega) hjs, le_rfl⟩
  | succ t ih =>
    rcases ih with ⟨hy1, hy2⟩
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · obtain ⟨hy2', hlt_yi⟩ := retreat_step_y2 hH hy2 hne
      exact ⟨retreat_step_y1 hH hy1 hy2 hne hy2' hlt_yi, hy2'⟩
    · have hw := retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hc : retreatColoring H hH (t + 1) = retreatColoring H hH t := by
        simp only [retreatColoring_def, retreatSwitches_def, hw]
      exact ⟨hc ▸ hy1, fun hj1 hjs ↦ by rw [hw]; exact hy2 hj1 hjs⟩

end Stage2Invariants

/-! ### Public Stage 2 invariants `(Y1)`–`(Y2)`, order properties, and active-step theorems -/

section Stage2Exports

variable {n : ℕ}

/-- **Stage 2 invariant `(Y1)`.** `retreatColoring H hH t` is `2`-well-spread for every `t`. -/
theorem retreatColoring_isWellSpread_two {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) :
    IsWellSpread H (retreatColoring H hH t) 2 := (retreat_invariants_y1_y2 hH t).1

/-- **Stage 2 invariant `(Y2)`.** `x_{j - 1} < y_j(t) ≤ x_j` for all `1 ≤ j ≤ s` and `t`. -/
theorem greedyWall_lt_retreatWall_le {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH) :
    greedyWall (by decide) hH (j - 1) < retreatWall H hH t j ∧
      retreatWall H hH t j ≤ greedyWall (by decide) hH j :=
  (retreat_invariants_y1_y2 hH t).2 hj1 hjs

theorem isInterior_retreatWall {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH) : (retreatWall H hH t j).IsInterior :=
  isInterior_of_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hj1 hjs

@[simp]
theorem switchesOfColoring_retreatColoring {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) :
    switchesOfColoring (retreatColoring H hH t) = retreatSwitches H hH t := by
  rw [retreatColoring_def]
  exact switchesOfColoring_coloringOfSwitches_of_isInterior fun _ hx ↦ by
    obtain ⟨j, ⟨hj1, hjs⟩, rfl⟩ := mem_retreatSwitches_iff.mp hx
    exact isInterior_retreatWall hH t hj1 hjs

theorem retreatWall_lt_of_le_stepCount {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {j k : ℕ} (hjk : j < k)
    (hks : k ≤ greedyStepCount (by decide) hH) :
    retreatWall H hH t j < retreatWall H hH t k :=
  wall_lt_of_y2 hH (fun hm1 hms ↦ greedyWall_lt_retreatWall_le hH t hm1 hms) hjk hks

theorem retreatWall_lt_retreatWall {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (hn : 1 ≤ n) (t : ℕ) {j k : ℕ} (hjk : j < k)
    (hks : k ≤ greedyStepCount (by decide) hH + 1) :
    retreatWall H hH t j < retreatWall H hH t k := by
  rcases Nat.lt_or_eq_of_le hks with hlt | rfl
  · exact retreatWall_lt_of_le_stepCount hH t hjk (Nat.lt_succ_iff.mp hlt)
  · rw [retreatWall_gt_stepCount H hH t (Nat.lt_succ_self _)]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [retreatWall_zero_idx, Wall.lt_iff_val_val, Wall.val_bot_val, Wall.val_top_val]; exact hn
    · exact (isInterior_retreatWall hH t hj1 (by omega)).2

theorem retreatWall_le_retreatWall {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    retreatWall H hH t j ≤ retreatWall H hH t k := by
  rcases le_or_gt k (greedyStepCount (by decide) hH) with hks | hks
  · exact (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (retreatWall_lt_of_le_stepCount hH t hlt hks).le
  · rw [retreatWall_gt_stepCount H hH t hks]; exact le_top

theorem retreatWall_mono {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H)
    (t : ℕ) : Monotone (retreatWall H hH t) := fun _ _ hjk ↦ retreatWall_le_retreatWall hH t hjk

theorem existsUnique_pair_switchCount_retreat_eq_two {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {f : Finset (Fin n)}
    (hsc : switchCount (retreatColoring H hH t) f = 2) :
    ∃! i : ℕ, 1 ≤ i ∧ i + 1 ≤ greedyStepCount (by decide) hH ∧
      edgeSwitches (retreatColoring H hH t) f =
        {retreatWall H hH t i, retreatWall H hH t (i + 1)} :=
  existsUnique_pair_of_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hsc

theorem retreatActiveIdx_bounds {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    1 ≤ retreatActiveIdx H hH t hne ∧
      retreatActiveIdx H hH t hne + 1 ≤ greedyStepCount (by decide) hH :=
  (active_pre_order_of_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hne).1

theorem edgeSwitches_retreatActiveEdge {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    edgeSwitches (retreatColoring H hH t) (retreatActiveEdge H hH t hne) =
      {retreatWall H hH t (retreatActiveIdx H hH t hne),
        retreatWall H hH t (retreatActiveIdx H hH t hne + 1)} :=
  (active_pre_order_of_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hne).2.1

/-- Pre-update order chain `(eqn:inv_34retreat_pre_order)`:
`y_{i - 1}(t) < e₀ < e₂ < y_i(t) < y_{i + 1}(t) < e₃ < y_{i + 2}(t)`. -/
theorem retreatActive_pre_order {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    let e := retreatActiveEdge H hH t hne
    let i := retreatActiveIdx H hH t hne
    let he_card := card_retreatActiveEdge H hH t hne
    WallLtVertex (retreatWall H hH t (i - 1)) (e.orderEmbOfFin he_card 0) ∧
    VertexLtWall (e.orderEmbOfFin he_card 2) (retreatWall H hH t i) ∧
    retreatWall H hH t i < retreatWall H hH t (i + 1) ∧
    WallLtVertex (retreatWall H hH t (i + 1)) (e.orderEmbOfFin he_card 3) ∧
    VertexLtWall (e.orderEmbOfFin he_card 3) (retreatWall H hH t (i + 2)) :=
  (active_pre_order_of_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hne).2.2

theorem retreatWall_succ_activeIdx_lt {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne) <
      retreatWall H hH t (retreatActiveIdx H hH t hne) :=
  (retreat_step_y2 hH (fun hk1 hks ↦ greedyWall_lt_retreatWall_le hH t hk1 hks) hne).2

theorem retreatWall_antitone_time {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t j : ℕ) :
    retreatWall H hH (t + 1) j ≤ retreatWall H hH t j := by
  by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
  · by_cases hji : j = retreatActiveIdx H hH t hne
    · rw [hji]; exact (retreatWall_succ_activeIdx_lt hH hne).le
    · rw [retreatWall_succ_ne_activeIdx H hH hne hji]
  · rw [retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)]

/-- Post-update order chain `(eqn:inv_34retreat_order)`:
`y_{i - 1}(t + 1) < e₀ < e₁ < y_i(t + 1) < e₂ < y_{i + 1}(t + 1) < e₃ < y_{i + 2}(t + 1)`. -/
theorem retreatActive_post_order {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    let e := retreatActiveEdge H hH t hne
    let i := retreatActiveIdx H hH t hne
    let he_card := card_retreatActiveEdge H hH t hne
    WallLtVertex (retreatWall H hH (t + 1) (i - 1)) (e.orderEmbOfFin he_card 0) ∧
    VertexLtWall (e.orderEmbOfFin he_card 1) (retreatWall H hH (t + 1) i) ∧
    WallLtVertex (retreatWall H hH (t + 1) i) (e.orderEmbOfFin he_card 2) ∧
    VertexLtWall (e.orderEmbOfFin he_card 2) (retreatWall H hH (t + 1) (i + 1)) ∧
    WallLtVertex (retreatWall H hH (t + 1) (i + 1)) (e.orderEmbOfFin he_card 3) ∧
    VertexLtWall (e.orderEmbOfFin he_card 3) (retreatWall H hH (t + 1) (i + 2)) := by
  intro e i he_card
  have hbounds := retreatActiveIdx_bounds hH hne
  have hpre := retreatActive_pre_order hH hne
  rw [retreatWall_succ_ne_activeIdx H hH hne (by omega : i - 1 ≠ i),
    retreatWall_succ_ne_activeIdx H hH hne (by omega : i + 1 ≠ i),
    retreatWall_succ_ne_activeIdx H hH hne (by omega : i + 2 ≠ i)]
  refine ⟨hpre.1, ?_, ?_, ?_, hpre.2.2.2.1, hpre.2.2.2.2⟩
  · rw [retreatWall_succ_activeIdx H hH hne, ← wallBefore_lt_iff_vertexLtWall,
      wallBefore_lt_wallBefore]
    exact (e.orderEmbOfFin he_card).strictMono (by decide : (1 : Fin 4) < 2)
  · rw [retreatWall_succ_activeIdx H hH hne]; exact wallLtVertex_wallBefore _
  · exact (wallBefore_lt_iff_vertexLtWall.mp (retreatWall_succ_activeIdx H hH hne ▸
      retreatWall_succ_activeIdx_lt hH hne)).trans_le hpre.2.2.1.le

end Stage2Exports

end Papers.arxiv_2609_31549

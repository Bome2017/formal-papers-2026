module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Retreat

/-!
# Stage 2 Invariants `(Y3)`–`(Y6)` and Termination (`t₁^* < n`)

Completes the proof of `\label{lem:inv_34_retreat}` (`(Y3)`–`(Y5)` for all `t : ℕ`), proves
strict monotonicity of active edges `e(t + 1) <_E e(t)`, antitonicity of active indices
`i(t + 1) ≤ i(t)`, and strict decrease of active walls `y_{i(t + 1)}(t + 2) < y_{i(t)}(t + 1)`
to establish termination `t₁^* ≤ n - 1` (`t₁^* < n` when `1 ≤ n`), and exports `(Y1)`–`(Y6)` on
the terminal Stage 2 coloring `retreatFinalColoring`.

## Main declarations

- **Stage 2 invariants `(Y3)`–`(Y5)`**:
  - `Papers.arxiv_2609_31549.vertexLtWall_one_retreatWall_succ`,
    `Papers.arxiv_2609_31549.not_isPosEdge_zero_retreatColoring`,
    `Papers.arxiv_2609_31549.isPosEdge_one_retreatColoring_spec`: invariants `(Y3)`–`(Y5)`.
- **Stage 2 termination (`t₁^* < n`)**:
  - `Papers.arxiv_2609_31549.retreatActiveEdge_lt`,
    `Papers.arxiv_2609_31549.retreatActiveIdx_le`,
    `Papers.arxiv_2609_31549.retreatWall_activeIdx_lt`: strict decrease of active edges,
    antitonicity of active indices, and strict decrease of active walls.
  - `Papers.arxiv_2609_31549.retreatStepCount`, `Papers.arxiv_2609_31549.retreatStepCount_le`,
    `Papers.arxiv_2609_31549.retreatStepCount_lt`: Stage 2 step count `t₁^*` and `t₁^* < n`.
- **Terminal Stage 2 coloring `c_Y` and invariant `(Y6)`**:
  - `Papers.arxiv_2609_31549.retreatFinalWall`,
    `Papers.arxiv_2609_31549.retreatFinalSwitches`,
    `Papers.arxiv_2609_31549.retreatFinalColoring`: terminal Stage 2 wall sequence, switch
    finset `Y`, and coloring `c_Y`.
  - `Papers.arxiv_2609_31549.isPosEdge_one_of_mem_mono_retreatFinal`,
    `Papers.arxiv_2609_31549.not_isPosEdge_two_retreatFinal`: invariant `(Y6)` (all
    monochromatic edges in `c_Y` are `(2, 3)`-edges).

## Source correspondence

Coverage of `main.tex`:
- Invariants `(Y3)`–`(Y5)` (`\label{lem:inv_34_retreat}`,
  `\label{cond:inv_retreat_12stop}`–`\label{cond:inv_retreat_23structure}`):
  `Papers.arxiv_2609_31549.vertexLtWall_one_retreatWall_succ`,
  `Papers.arxiv_2609_31549.not_isPosEdge_zero_retreatColoring`,
  `Papers.arxiv_2609_31549.isPosEdge_one_retreatColoring_spec`.
- Termination `t₁^* < n` and invariant `(Y6)`:
  `Papers.arxiv_2609_31549.retreatActiveEdge_lt`,
  `Papers.arxiv_2609_31549.retreatActiveIdx_le`,
  `Papers.arxiv_2609_31549.retreatWall_activeIdx_lt`,
  `Papers.arxiv_2609_31549.retreatStepCount`, `Papers.arxiv_2609_31549.retreatStepCount_lt`,
  `Papers.arxiv_2609_31549.isPosEdge_one_of_mem_mono_retreatFinal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31549

open TauCeti (UniformHypergraph)
open scoped Finset

/-! ### Stage 2 invariants `(Y3)`–`(Y5)` -/

section Stage2Y3Y5

variable {n : ℕ}

private lemma not_edgeContainsWall_gt_of_right' {f : Finset (Fin n)} (hc4 : #f = 4) {w : Wall n}
    (hn : ¬ EdgeContainsWall f w) (h0 : VertexLtWall (f.orderEmbOfFin hc4 0) w) :
    VertexLtWall (f.orderEmbOfFin hc4 3) w := by
  rcases (not_edgeContainsWall_iff (Finset.card_pos.mp (by rw [hc4]; decide))).mp hn with h | h
  · exact absurd ((wallLtEdge_iff_four hc4).mp h) (not_wallLtVertex.mpr h0)
  · exact (edgeLtWall_iff_four hc4).mp h

private lemma greedy_prev_lt_active_edge {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty) :
    let e := retreatActiveEdge H hH t hne
    let i := retreatActiveIdx H hH t hne
    WallLtVertex (greedyWall (by decide) hH (i - 1))
      (e.orderEmbOfFin (card_retreatActiveEdge H hH t hne) 0) := by
  have hbounds := retreatActiveIdx_bounds hH hne
  have hpre := retreatActive_pre_order hH hne
  rcases Nat.lt_or_eq_of_le hbounds.1 with hi2 | _
  · by_contra hnot
    have hxi_lt_yi1 := (greedyWall_lt_retreatWall_le hH t (by omega) hbounds.2).1
    have heq := greedyWall_eq_wallBefore_three hH (retreatActiveEdge_mem_edges H hH t hne)
      hbounds.1 (by omega) (not_wallLtVertex.mp hnot)
      (hpre.2.2.2.1.of_le_left hxi_lt_yi1.le)
    exact ne_of_lt (hxi_lt_yi1.trans_le (wallLtVertex_iff_le_wallBefore.mp hpre.2.2.2.1)) heq
  · have hi_sub : retreatActiveIdx H hH t hne - 1 = 0 := by omega
    change WallLtVertex (greedyWall (by decide) hH (retreatActiveIdx H hH t hne - 1)) _
    rw [hi_sub, greedyWall_zero]; exact wallLtVertex_bot _

private lemma isPosEdge_of_two_hasPosition_retreat {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {f : Finset (Fin n)} (hf : f ∈ H.edges)
    {p : Fin 3} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hks : k ≤ greedyStepCount (by decide) hH)
    (hpj : HasPosition f (H.edge_card f hf) p (retreatWall H hH t j))
    (hpk : HasPosition f (H.edge_card f hf) p (retreatWall H hH t k)) :
    IsPosEdge H (retreatColoring H hH t) p f ∧
      edgeSwitches (retreatColoring H hH t) f = {retreatWall H hH t j, retreatWall H hH t k} := by
  have hlt := retreatWall_lt_of_le_stepCount hH t hjk hks
  have hj_mem : retreatWall H hH t j ∈ edgeSwitches (retreatColoring H hH t) f := by
    rw [retreatColoring_def, edgeSwitches_coloringOfSwitches, retreatSwitches_def]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, by omega⟩), hpj.edgeContainsWall⟩
  have hk_mem : retreatWall H hH t k ∈ edgeSwitches (retreatColoring H hH t) f := by
    rw [retreatColoring_def, edgeSwitches_coloringOfSwitches, retreatSwitches_def]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hks⟩), hpk.edgeContainsWall⟩
  have heq : edgeSwitches (retreatColoring H hH t) f =
      {retreatWall H hH t j, retreatWall H hH t k} :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hlt.ne, ← switchCount_def]
          exact (retreatColoring_isWellSpread_two hH t f hf).2)).symm
  refine ⟨isPosEdge_iff_switchCount_eq_two.mpr ⟨hf, by rw [switchCount_def, heq,
    Finset.card_pair hlt.ne], fun x hx ↦ ?_⟩, heq⟩
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption

/-- **Stage 2 invariant `(Y3)`.** If `f ∈ H.edges` satisfies `f₀ < x_j` for
`1 ≤ j ≤ greedyStepCount (by decide) hH`, then `f₁ < y_{j + 1}(t)` for every `t : ℕ`. -/
theorem vertexLtWall_one_retreatWall_succ {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {f : Finset (Fin n)} (hf : f ∈ H.edges) {j : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ greedyStepCount (by decide) hH)
    (hf0 : VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 0) (greedyWall (by decide) hH j)) :
    VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 1) (retreatWall H hH t (j + 1)) := by
  induction t generalizing j with
  | zero =>
    rw [retreatWall_zero]
    by_cases hj1s : j + 1 ≤ greedyStepCount (by decide) hH
    · rw [ite_eq_left hj1s]; exact vertexLtWall_one_greedyWall_succ hH hf hj1s hf0
    · rw [ite_eq_right hj1s]; exact vertexLtWall_top _
  | succ t ih =>
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · by_cases hji : j + 1 = retreatActiveIdx H hH t hne
      · have hjeq : j = retreatActiveIdx H hH t hne - 1 := by omega
        have hx_lt : WallLtVertex (greedyWall (by decide) hH j)
            ((retreatActiveEdge H hH t hne).orderEmbOfFin
              (card_retreatActiveEdge H hH t hne) 0) :=
          hjeq ▸ greedy_prev_lt_active_edge hH hne
        have hf1_le := (hH.edgeLt_of_orderEmbOfFin_lt hf (retreatActiveEdge_mem_edges H hH t hne)
          (hf0.lt_of_wallLtVertex hx_lt)).edgeLe.orderEmbOfFin_le 1
        rw [hji, retreatWall_succ_activeIdx H hH hne, ← wallBefore_lt_iff_vertexLtWall,
          wallBefore_lt_wallBefore]
        exact hf1_le.trans_lt
          (((retreatActiveEdge H hH t hne).orderEmbOfFin
            (card_retreatActiveEdge H hH t hne)).strictMono (by decide : (1 : Fin 4) < 2))
      · rw [retreatWall_succ_ne_activeIdx H hH hne hji]; exact ih hj1 hjs hf0
    · rw [retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)]
      exact ih hj1 hjs hf0

/-- **Stage 2 invariant `(Y4)`.** For every `t : ℕ`, `retreatColoring H hH t` has no
`(1, 2)`-edges (`p = 0`). -/
theorem not_isPosEdge_zero_retreatColoring {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (retreatColoring H hH t) 0 f := by
  induction t generalizing f with
  | zero => rw [retreatColoring_zero]; exact not_isPosEdge_zero_greedyColoring hH f
  | succ t ih =>
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · intro hf
      let e := retreatActiveEdge H hH t hne
      let i := retreatActiveIdx H hH t hne
      have hpre := retreatActive_pre_order hH hne
      obtain ⟨j, ⟨hj1, hjs, hj_sw⟩, -⟩ :=
        existsUnique_pair_switchCount_retreat_eq_two hH (t + 1) hf.switchCount_eq_two
      have hp_j := hf.hasPosition_of_mem (hj_sw ▸ Finset.mem_insert_self _ _)
      have hp_j1 := hf.hasPosition_of_mem
        (hj_sw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hji : j + 1 = i
      · have hj_eq : j = i - 1 := by omega
        rw [retreatWall_succ_ne_activeIdx H hH hne (by omega), hj_eq] at hp_j
        rw [hji, retreatWall_succ_activeIdx H hH hne, hasPosition_def,
          wallLtVertex_iff_le_wallBefore, wallBefore_le_wallBefore] at hp_j1
        have he1_f1 := ((e.orderEmbOfFin (card_retreatActiveEdge H hH t hne)).strictMono
          (by decide : (1 : Fin 4) < 2)).trans_le hp_j1.2
        rcases hH.edgeLe_or_edgeLe hf.mem_edges (retreatActiveEdge_mem_edges H hH t hne)
          with hfe | hef
        · exact not_le_of_gt he1_f1 (hfe.orderEmbOfFin_le 1)
        · exact not_le_of_gt (hp_j.1.lt_of_wallLtVertex hpre.1) (hef.orderEmbOfFin_le 0)
      · have hj1_eq := retreatWall_succ_ne_activeIdx H hH hne hji
        have hj_le := retreatWall_antitone_time hH t j
        have hlt_j := retreatWall_lt_of_le_stepCount hH t (Nat.lt_succ_self j) hjs
        exact ih f (isPosEdge_of_two_hasPosition_retreat hH t hf.mem_edges hj1
          (Nat.lt_succ_self j) hjs ⟨hp_j.1.trans_le hj_le, (hj1_eq ▸ hp_j1.2).of_le_left hlt_j.le⟩
          ⟨hp_j.1.trans_le (hj_le.trans hlt_j.le), hj1_eq ▸ hp_j1.2⟩).1
    · have hw := retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hc : retreatColoring H hH (t + 1) = retreatColoring H hH t := by
        simp only [retreatColoring_def, retreatSwitches_def, hw]
      rw [hc]; exact ih f

/-- **Stage 2 invariant `(Y5)`.** If `f` is a `(2, 3)`-edge in `retreatColoring H hH t` with
switches `y_{j - 1}(t)` and `y_j(t)` (`2 ≤ j ≤ s`), then `f₂⁻ = y_j(t) < x_j` and there exists
`g ∈ H.edges` with `y_j(t) = g₂⁻` and `y_{j + 1}(t) < g₃`. -/
theorem isPosEdge_one_retreatColoring_spec {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (t : ℕ) {f : Finset (Fin n)}
    (hf : IsPosEdge H (retreatColoring H hH t) 1 f) {j : ℕ} (hj2 : 2 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH)
    (hsw : edgeSwitches (retreatColoring H hH t) f =
      {retreatWall H hH t (j - 1), retreatWall H hH t j}) :
    wallBefore (f.orderEmbOfFin (H.edge_card f hf.mem_edges) 2) = retreatWall H hH t j ∧
      retreatWall H hH t j < greedyWall (by decide) hH j ∧
      ∃ (g : Finset (Fin n)) (hg : g ∈ H.edges),
        retreatWall H hH t j = wallBefore (g.orderEmbOfFin (H.edge_card g hg) 2) ∧
        WallLtVertex (retreatWall H hH t (j + 1)) (g.orderEmbOfFin (H.edge_card g hg) 3) := by
  induction t generalizing f j with
  | zero =>
    rw [retreatColoring_zero] at hf; exact (not_isPosEdge_one_greedyColoring hH f hf).elim
  | succ t ih =>
    by_cases hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty
    · let e := retreatActiveEdge H hH t hne
      let i := retreatActiveIdx H hH t hne
      have hbounds := retreatActiveIdx_bounds hH hne
      have hpre := retreatActive_pre_order hH hne
      have hp_j1 := hf.hasPosition_of_mem (hsw ▸ Finset.mem_insert_self _ _)
      have hmem_j : retreatWall H hH (t + 1) j ∈ edgeSwitches (retreatColoring H hH (t + 1)) f :=
        hsw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hp_j := hf.hasPosition_of_mem hmem_j
      by_cases hji : j = i
      · have hsucc_eq : retreatWall H hH (t + 1) j =
            wallBefore (e.orderEmbOfFin (card_retreatActiveEdge H hH t hne) 2) :=
          hji ▸ retreatWall_succ_activeIdx H hH hne
        have hj1_s : j + 1 ≤ greedyStepCount (by decide) hH := hji ▸ hbounds.2
        have he2_le_f2 : e.orderEmbOfFin (card_retreatActiveEdge H hH t hne) 2 ≤
            f.orderEmbOfFin (H.edge_card f hf.mem_edges) 2 := by
          have hle := wallLtVertex_iff_le_wallBefore.mp hp_j.2
          rwa [hsucc_eq, wallBefore_le_wallBefore] at hle
        have hi1_ncont : ¬ EdgeContainsWall f (retreatWall H hH (t + 1) (j + 1)) := fun hc ↦ by
          have hmem : retreatWall H hH (t + 1) (j + 1) ∈
              ({retreatWall H hH (t + 1) (j - 1),
                retreatWall H hH (t + 1) j} : Finset (Wall n)) := by
            rw [← hsw, retreatColoring_def, edgeSwitches_coloringOfSwitches, retreatSwitches_def,
              Finset.filter_image]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hj1_s⟩, hc⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact ne_of_gt (retreatWall_lt_of_le_stepCount hH (t + 1) (by omega) hj1_s) h
          · exact ne_of_gt
              (retreatWall_lt_of_le_stepCount hH (t + 1) (Nat.lt_succ_self j) hj1_s) h
        have hf3_lt_yi1 :=
          not_edgeContainsWall_gt_of_right' (H.edge_card f hf.mem_edges) hi1_ncont
            (((edgeContainsWall_iff_four (H.edge_card f hf.mem_edges)).mp
              (mem_edgeSwitches_iff.mp hmem_j).2).1.trans_le
              (retreatWall_lt_of_le_stepCount hH (t + 1) (Nat.lt_succ_self j) hj1_s).le)
        rw [retreatWall_succ_ne_activeIdx H hH hne (by omega)] at hf3_lt_yi1
        have hf2_le_e2 := (hH.edgeLt_of_orderEmbOfFin_lt hf.mem_edges
          (retreatActiveEdge_mem_edges H hH t hne)
          (hf3_lt_yi1.lt_of_wallLtVertex (hji ▸ hpre.2.2.2.1))).edgeLe.orderEmbOfFin_le 2
        have hlt_j : retreatWall H hH (t + 1) j < retreatWall H hH t j := by
          rw [hji]; exact retreatWall_succ_activeIdx_lt hH hne
        refine ⟨?_, hlt_j.trans_le (greedyWall_lt_retreatWall_le hH t (by omega) hjs).2, e,
          retreatActiveEdge_mem_edges H hH t hne, hsucc_eq, ?_⟩
        · rw [le_antisymm hf2_le_e2 he2_le_f2, hsucc_eq]
        · rw [retreatWall_succ_ne_activeIdx H hH hne (by omega), hji]; exact hpre.2.2.2.1
      · by_cases hji1 : j - 1 = i
        · have hy_j := retreatWall_succ_ne_activeIdx H hH hne hji
          have hlt_i := retreatWall_lt_of_le_stepCount hH t (by omega : i < j) hjs
          have hlt_yi := retreatWall_succ_activeIdx_lt hH hne
          obtain ⟨hpf, _⟩ := isPosEdge_of_two_hasPosition_retreat hH t hf.mem_edges hbounds.1
            (by omega : i < j) hjs
            ⟨(hji1 ▸ hp_j1.1).trans_le hlt_yi.le, (hy_j ▸ hp_j.2).of_le_left hlt_i.le⟩
            ⟨(hji1 ▸ hp_j1.1).trans_le (hlt_yi.le.trans hlt_i.le), hy_j ▸ hp_j.2⟩
          obtain ⟨hf2, hxj, g, hg, hyg, hwg⟩ := ih hpf hj2 hjs (by rwa [hji1])
          refine ⟨hy_j.symm ▸ hf2, hy_j.symm ▸ hxj, g, hg, hy_j.symm ▸ hyg, ?_⟩
          rw [retreatWall_succ_ne_activeIdx H hH hne (by omega)]; exact hwg
        · have hy_j := retreatWall_succ_ne_activeIdx H hH hne hji
          obtain ⟨hpf, hswf⟩ := isPosEdge_of_two_hasPosition_retreat hH t hf.mem_edges (by omega)
            (by omega : j - 1 < j) hjs (retreatWall_succ_ne_activeIdx H hH hne hji1 ▸ hp_j1)
            (hy_j ▸ hp_j)
          obtain ⟨hf2, hxj, g, hg, hyg, hwg⟩ := ih hpf hj2 hjs hswf
          exact ⟨hy_j.symm ▸ hf2, hy_j.symm ▸ hxj, g, hg, hy_j.symm ▸ hyg,
            hwg.of_le_left (retreatWall_antitone_time hH t (j + 1))⟩
    · have hw := retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hc : retreatColoring H hH (t + 1) = retreatColoring H hH t := by
        simp only [retreatColoring_def, retreatSwitches_def, hw]
      rw [hw]; exact ih (hc ▸ hf) hj2 hjs (by rwa [← hc, ← hw])

end Stage2Y3Y5

/-! ### Stage 2 termination (`t₁^* < n`) and terminal coloring `(Y6)` -/

section Stage2Termination

variable {n : ℕ}

/-- If `(3, 4)`-edges remain at step `t + 1`, then `(3, 4)`-edges also remained at step `t`. -/
theorem posTwoEdges_nonempty_of_succ {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne1 : (posTwoEdges H (retreatColoring H hH (t + 1))).Nonempty) :
    (posTwoEdges H (retreatColoring H hH t)).Nonempty := by
  by_contra hnot
  have hw := retreatWall_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have hc : retreatColoring H hH (t + 1) = retreatColoring H hH t := by
    simp only [retreatColoring_def, retreatSwitches_def, hw]
  exact hnot (hc ▸ hne1)

private lemma orderEmbOfFin_apply_congr {e₁ e₂ : Finset (Fin n)} (h : e₁ = e₂)
    (h₁ : #e₁ = 4) (h₂ : #e₂ = 4) (idx : Fin 4) :
    e₁.orderEmbOfFin h₁ idx = e₂.orderEmbOfFin h₂ idx := by
  subst h; rfl

/-- Strict decrease of active `(3, 4)`-edges `e(t + 1) <_E e(t)` across consecutive active
Stage 2 steps. -/
theorem retreatActiveEdge_lt {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne1 : (posTwoEdges H (retreatColoring H hH (t + 1))).Nonempty) :
    UniformChain.EdgeLt (retreatActiveEdge H hH (t + 1) hne1)
      (retreatActiveEdge H hH t (posTwoEdges_nonempty_of_succ hH hne1))
      (card_retreatActiveEdge H hH (t + 1) hne1)
      (card_retreatActiveEdge H hH t (posTwoEdges_nonempty_of_succ hH hne1)) := by
  let hne := posTwoEdges_nonempty_of_succ hH hne1
  let e := retreatActiveEdge H hH t hne
  let f := retreatActiveEdge H hH (t + 1) hne1
  let i := retreatActiveIdx H hH t hne
  have hbounds := retreatActiveIdx_bounds hH hne
  have hpost := retreatActive_post_order hH hne
  have hf_pos := retreatActiveEdge_isPosEdge H hH (t + 1) hne1
  rcases hH.edgeLe_or_edgeLe (retreatActiveEdge_mem_edges H hH (t + 1) hne1)
    (retreatActiveEdge_mem_edges H hH t hne) with hfe | hef
  · rw [UniformChain.edgeLt_iff]
    refine ⟨hfe, fun hfeq ↦ ?_⟩
    obtain ⟨k, ⟨hk1, hks, hksw⟩, -⟩ :=
      existsUnique_pair_switchCount_retreat_eq_two hH (t + 1) hf_pos.switchCount_eq_two
    have hmem_k : retreatWall H hH (t + 1) k ∈
        edgeSwitches (retreatColoring H hH (t + 1)) f := by
      rw [hksw]; exact Finset.mem_insert_self _ _
    have hmem_k1 : retreatWall H hH (t + 1) (k + 1) ∈
        edgeSwitches (retreatColoring H hH (t + 1)) f := by
      rw [hksw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcongr2 := orderEmbOfFin_apply_congr hfeq
      (card_retreatActiveEdge H hH (t + 1) hne1)
      (card_retreatActiveEdge H hH t hne) (Fin.castSucc 2)
    have hf2_yk := (hf_pos.hasPosition_of_mem hmem_k).1
    rw [hcongr2] at hf2_yk
    have hlt_ik : retreatWall H hH (t + 1) i < retreatWall H hH (t + 1) k :=
      hpost.2.2.1.lt_of_vertexLtWall hf2_yk
    have hik : i < k := by
      by_contra hle; exact not_lt_of_ge (retreatWall_mono hH (t + 1) (Nat.not_lt.mp hle)) hlt_ik
    have hk1_e3 := ((edgeContainsWall_iff_four (card_retreatActiveEdge H hH (t + 1) hne1)).mp
      (mem_edgeSwitches_iff.mp hmem_k1).2).2
    have hcontra := hpost.2.2.2.2.2.lt_of_wallLtVertex
      (hk1_e3.of_le_left (retreatWall_mono hH (t + 1) (by omega : i + 2 ≤ k + 1)))
    exact ne_of_lt hcontra (orderEmbOfFin_apply_congr hfeq.symm _ _ 3)
  · exfalso
    obtain ⟨k, ⟨hk1, hks, hksw⟩, -⟩ :=
      existsUnique_pair_switchCount_retreat_eq_two hH (t + 1) hf_pos.switchCount_eq_two
    have hmem_k : retreatWall H hH (t + 1) k ∈
        edgeSwitches (retreatColoring H hH (t + 1)) f := by
      rw [hksw]; exact Finset.mem_insert_self _ _
    have hmem_k1 : retreatWall H hH (t + 1) (k + 1) ∈
        edgeSwitches (retreatColoring H hH (t + 1)) f := by
      rw [hksw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp_k := hf_pos.hasPosition_of_mem hmem_k
    have hp_k1 := hf_pos.hasPosition_of_mem hmem_k1
    have hlt_ik : retreatWall H hH (t + 1) i < retreatWall H hH (t + 1) k :=
      (hpost.2.2.1.trans_le (hef.orderEmbOfFin_le 2)).lt_of_vertexLtWall hp_k.1
    have hik : i < k := by
      by_contra hle; exact not_lt_of_ge (retreatWall_mono hH (t + 1) (Nat.not_lt.mp hle)) hlt_ik
    have hfk : f ∈ posTwoEdges H (retreatColoring H hH t) := mem_posTwoEdges_iff.mpr
      (isPosEdge_of_two_hasPosition_retreat hH t (retreatActiveEdge_mem_edges H hH (t + 1) hne1)
        hk1 (Nat.lt_succ_self k) hks
        (retreatWall_succ_ne_activeIdx H hH hne (by omega : k ≠ i) ▸ hp_k)
        (retreatWall_succ_ne_activeIdx H hH hne (by omega : k + 1 ≠ i) ▸ hp_k1)).1
    have hfe : UniformChain.EdgeLe f e _ _ := le_retreatActiveEdge H hH t hne hfk
    have hfeq : f = e := UniformChain.EdgeLe.antisymm hfe hef
    have hk1_e3 := ((edgeContainsWall_iff_four (card_retreatActiveEdge H hH (t + 1) hne1)).mp
      (mem_edgeSwitches_iff.mp hmem_k1).2).2
    have hcontra := hpost.2.2.2.2.2.lt_of_wallLtVertex
      (hk1_e3.of_le_left (retreatWall_mono hH (t + 1) (by omega : i + 2 ≤ k + 1)))
    exact ne_of_lt hcontra (orderEmbOfFin_apply_congr hfeq.symm _ _ 3)

/-- Antitonicity of active switch indices `i(t + 1) ≤ i(t)`. -/
theorem retreatActiveIdx_le {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne1 : (posTwoEdges H (retreatColoring H hH (t + 1))).Nonempty) :
    retreatActiveIdx H hH (t + 1) hne1 ≤
      retreatActiveIdx H hH t (posTwoEdges_nonempty_of_succ hH hne1) := by
  by_contra hlt
  let hne := posTwoEdges_nonempty_of_succ hH hne1
  have hpost := retreatActive_post_order hH hne
  have hpre1 := retreatActive_pre_order hH hne1
  have hmono := retreatWall_mono hH (t + 1) (by omega : retreatActiveIdx H hH t hne + 2 ≤
    retreatActiveIdx H hH (t + 1) hne1 + 1)
  have he3_lt := (hpost.2.2.2.2.2.trans_le hmono).lt_of_wallLtVertex hpre1.2.2.2.1
  exact not_le_of_gt he3_lt ((retreatActiveEdge_lt hH hne1).edgeLe.orderEmbOfFin_le 3)

/-- Strict decrease of active walls `y_{i(t + 1)}(t + 2) < y_{i(t)}(t + 1)` across consecutive
active Stage 2 steps. -/
theorem retreatWall_activeIdx_lt {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne1 : (posTwoEdges H (retreatColoring H hH (t + 1))).Nonempty) :
    retreatWall H hH (t + 2) (retreatActiveIdx H hH (t + 1) hne1) <
      retreatWall H hH (t + 1) (retreatActiveIdx H hH t (posTwoEdges_nonempty_of_succ hH hne1)) :=
  (retreatWall_succ_activeIdx_lt hH hne1).trans_le
    (retreatWall_mono hH (t + 1) (retreatActiveIdx_le hH hne1))

private lemma posTwoEdges_nonempty_of_add {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    ∀ (k t : ℕ), (posTwoEdges H (retreatColoring H hH (t + k))).Nonempty →
      (posTwoEdges H (retreatColoring H hH t)).Nonempty
  | 0, _, hne => by simpa using hne
  | k + 1, t, hne => posTwoEdges_nonempty_of_add hH k t (posTwoEdges_nonempty_of_succ hH hne)

private lemma retreatActiveWall_backward {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    ∀ (k t : ℕ) (hne : (posTwoEdges H (retreatColoring H hH (t + k))).Nonempty),
      ∃ w : Wall n, w.IsInterior ∧ k + 1 ≤ w.val.val ∧
        w ≤ retreatWall H hH (t + 1)
          (retreatActiveIdx H hH t (posTwoEdges_nonempty_of_add hH k t hne))
  | 0, t, hne => by
    have hb := retreatActiveIdx_bounds hH (posTwoEdges_nonempty_of_add hH 0 t hne)
    have hint := isInterior_retreatWall hH (t + 1) hb.1 (by omega)
    refine ⟨retreatWall H hH (t + 1)
      (retreatActiveIdx H hH t (posTwoEdges_nonempty_of_add hH 0 t hne)), hint, ?_, le_rfl⟩
    have hbot := hint.1; rw [Wall.lt_iff_val_val, Wall.val_bot_val] at hbot; omega
  | k + 1, t, hne => by
    have hne_s : (posTwoEdges H (retreatColoring H hH ((t + 1) + k))).Nonempty := by
      have hassoc : t + (k + 1) = (t + 1) + k := by omega
      exact hassoc ▸ hne
    obtain ⟨w, _, hw_val, hw_le⟩ := retreatActiveWall_backward hH k (t + 1) hne_s
    have hne_t := posTwoEdges_nonempty_of_add hH (k + 1) t hne
    have hb := retreatActiveIdx_bounds hH hne_t
    have hint := isInterior_retreatWall hH (t + 1) hb.1 (by omega)
    refine ⟨retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne_t), hint, ?_, le_rfl⟩
    have hne1 := posTwoEdges_nonempty_of_add hH k (t + 1) hne_s
    have hlt := hw_le.trans_lt (retreatWall_activeIdx_lt hH hne1)
    rw [Wall.lt_iff_val_val] at hlt
    change w.val.val < (retreatWall H hH (t + 1) (retreatActiveIdx H hH t hne_t)).val.val at hlt
    omega

/-- For every `t ≥ n - 1`, no `(3, 4)`-edges remain in `retreatColoring H hH t`. -/
theorem posTwoEdges_eq_empty_of_le {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ} (ht : n - 1 ≤ t) :
    posTwoEdges H (retreatColoring H hH t) = ∅ := by
  by_contra hemp
  have hneT : (posTwoEdges H (retreatColoring H hH (0 + t))).Nonempty := by
    rw [Nat.zero_add]; exact Finset.nonempty_iff_ne_empty.mpr hemp
  obtain ⟨w, hint, hw_val, _⟩ := retreatActiveWall_backward hH t 0 hneT
  have htop := hint.2; rw [Wall.lt_iff_val_val, Wall.val_top_val] at htop
  omega

/-- Stage 2 terminates within `n - 1` steps: there exists `t ≤ n - 1` with no `(3, 4)`-edges. -/
theorem exists_posTwoEdges_retreatColoring_eq_empty {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    ∃ t, posTwoEdges H (retreatColoring H hH t) = ∅ :=
  ⟨n - 1, posTwoEdges_eq_empty_of_le hH le_rfl⟩

/-- Stage 2 termination step count `t₁^*`: the least `t : ℕ` at which `c_t` has no
`(3, 4)`-edges. -/
@[expose]
noncomputable def retreatStepCount {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) : ℕ :=
  Nat.find (exists_posTwoEdges_retreatColoring_eq_empty hH)

lemma retreatStepCount_def {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) :
    retreatStepCount hH = Nat.find (exists_posTwoEdges_retreatColoring_eq_empty hH) := rfl

theorem retreatStepCount_le {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) :
    retreatStepCount hH ≤ n - 1 :=
  Nat.find_min' _ (posTwoEdges_eq_empty_of_le hH le_rfl)

/-- **Stage 2 termination bound.** When `1 ≤ n`, `t₁^* < n`. -/
theorem retreatStepCount_lt {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H)
    (hn : 1 ≤ n) : retreatStepCount hH < n :=
  lt_of_le_of_lt (retreatStepCount_le hH) (by omega)

theorem posTwoEdges_retreatStepCount_eq_empty {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    posTwoEdges H (retreatColoring H hH (retreatStepCount hH)) = ∅ :=
  Nat.find_spec (exists_posTwoEdges_retreatColoring_eq_empty hH)

theorem posTwoEdges_retreatColoring_eq_empty_iff {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ} :
    posTwoEdges H (retreatColoring H hH t) = ∅ ↔ retreatStepCount hH ≤ t := by
  refine ⟨fun h ↦ Nat.find_min' _ h, fun hle ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using posTwoEdges_retreatStepCount_eq_empty hH
  | succ d ih =>
    have hw := retreatWall_succ_of_eq_empty H hH (ih (by omega))
    have hc : retreatColoring H hH (retreatStepCount hH + d + 1) =
        retreatColoring H hH (retreatStepCount hH + d) := by
      simp only [retreatColoring_def, retreatSwitches_def, hw]
    rw [← Nat.add_assoc, hc]; exact ih (by omega)

theorem posTwoEdges_retreatColoring_nonempty_iff {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ} :
    (posTwoEdges H (retreatColoring H hH t)).Nonempty ↔ t < retreatStepCount hH := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, posTwoEdges_retreatColoring_eq_empty_iff hH, not_le]

theorem retreatWall_eq_of_retreatStepCount_le {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {t : ℕ} (ht : retreatStepCount hH ≤ t) :
    retreatWall H hH t = retreatWall H hH (retreatStepCount hH) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, retreatWall_succ_of_eq_empty H hH
      ((posTwoEdges_retreatColoring_eq_empty_iff hH).mpr (by omega)), ih (by omega)]

end Stage2Termination

/-! ### Terminal Stage 2 walls, switches, coloring `c_Y`, and `(Y1)`–`(Y6)` -/

section Stage2Final

variable {n : ℕ}

/-- Terminal Stage 2 wall sequence `y_j = y_j(t₁^*)`. -/
@[expose]
noncomputable def retreatFinalWall {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) : ℕ → Wall n :=
  retreatWall H hH (retreatStepCount hH)

/-- Terminal Stage 2 switch finset `Y = Y(t₁^*)`. -/
@[expose]
noncomputable def retreatFinalSwitches {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) : Finset (Wall n) :=
  retreatSwitches H hH (retreatStepCount hH)

/-- Terminal Stage 2 two-coloring `c_Y = c_{t₁^*}`. -/
@[expose]
noncomputable def retreatFinalColoring {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) : Fin n → Bool :=
  retreatColoring H hH (retreatStepCount hH)

lemma retreatFinalWall_def {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) :
    retreatFinalWall hH = retreatWall H hH (retreatStepCount hH) := rfl

lemma retreatFinalSwitches_def {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    retreatFinalSwitches hH = retreatSwitches H hH (retreatStepCount hH) := rfl

lemma retreatFinalColoring_def {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    retreatFinalColoring hH = retreatColoring H hH (retreatStepCount hH) := rfl

@[simp]
theorem switchesOfColoring_retreatFinal {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) :
    switchesOfColoring (retreatFinalColoring hH) = retreatFinalSwitches hH :=
  switchesOfColoring_retreatColoring hH (retreatStepCount hH)

/-- Terminal `(Y1)`: `c_Y` is `2`-well-spread on `H`. -/
theorem retreatFinalColoring_isWellSpread_two {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) : IsWellSpread H (retreatFinalColoring hH) 2 :=
  retreatColoring_isWellSpread_two hH (retreatStepCount hH)

/-- Terminal `(Y2)`: `x_{j - 1} < y_j ≤ x_j` for all `1 ≤ j ≤ s`. -/
theorem greedyWall_lt_retreatFinalWall_le {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {j : ℕ} (hj1 : 1 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH) :
    greedyWall (by decide) hH (j - 1) < retreatFinalWall hH j ∧
      retreatFinalWall hH j ≤ greedyWall (by decide) hH j :=
  greedyWall_lt_retreatWall_le hH (retreatStepCount hH) hj1 hjs

/-- Terminal `(Y3)`: if `f₀ < x_j` for `1 ≤ j ≤ s`, then `f₁ < y_{j + 1}`. -/
theorem vertexLtWall_one_retreatFinalWall_succ {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} (hf : f ∈ H.edges) {j : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ greedyStepCount (by decide) hH)
    (hf0 : VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 0) (greedyWall (by decide) hH j)) :
    VertexLtWall (f.orderEmbOfFin (H.edge_card f hf) 1) (retreatFinalWall hH (j + 1)) :=
  vertexLtWall_one_retreatWall_succ hH (retreatStepCount hH) hf hj1 hjs hf0

/-- Terminal `(Y4)`: `c_Y` has no `(1, 2)`-edges (`p = 0`). -/
theorem not_isPosEdge_zero_retreatFinal {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (retreatFinalColoring hH) 0 f :=
  not_isPosEdge_zero_retreatColoring hH (retreatStepCount hH) f

/-- Terminal `(Y5)`: every `(2, 3)`-edge `f` in `c_Y` with switches `y_{j - 1}, y_j`
(`2 ≤ j ≤ s`) satisfies `f₂⁻ = y_j < x_j` and admits `g ∈ H.edges` with `y_j = g₂⁻` and
`y_{j + 1} < g₃`. -/
theorem isPosEdge_one_retreatFinal_spec {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)}
    (hf : IsPosEdge H (retreatFinalColoring hH) 1 f) {j : ℕ} (hj2 : 2 ≤ j)
    (hjs : j ≤ greedyStepCount (by decide) hH)
    (hsw : edgeSwitches (retreatFinalColoring hH) f =
      {retreatFinalWall hH (j - 1), retreatFinalWall hH j}) :
    wallBefore (f.orderEmbOfFin (H.edge_card f hf.mem_edges) 2) = retreatFinalWall hH j ∧
      retreatFinalWall hH j < greedyWall (by decide) hH j ∧
      ∃ (g : Finset (Fin n)) (hg : g ∈ H.edges),
        retreatFinalWall hH j = wallBefore (g.orderEmbOfFin (H.edge_card g hg) 2) ∧
        WallLtVertex (retreatFinalWall hH (j + 1)) (g.orderEmbOfFin (H.edge_card g hg) 3) :=
  isPosEdge_one_retreatColoring_spec hH (retreatStepCount hH) hf hj2 hjs hsw

/-- `c_Y` has no `(3, 4)`-edges (`p = 2`). -/
theorem not_isPosEdge_two_retreatFinal {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    ¬ IsPosEdge H (retreatFinalColoring hH) 2 f := by
  rw [retreatFinalColoring_def, ← mem_posTwoEdges_iff, posTwoEdges_retreatStepCount_eq_empty hH]
  exact Finset.notMem_empty f

/-- **Stage 2 invariant `(Y6)`.** Every monochromatic
hyperedge in the terminal Stage 2 coloring `c_Y` is a `(2, 3)`-edge (`p = 1`). -/
theorem isPosEdge_one_of_mem_mono_retreatFinal {H : UniformHypergraph 4 (Fin n)}
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)}
    (hf : f ∈ monochromaticEdges H (retreatFinalColoring hH)) :
    IsPosEdge H (retreatFinalColoring hH) 1 f := by
  obtain ⟨p, hp, -⟩ := existsUnique_isPosEdge_of_isWellSpread_three
    ((retreatFinalColoring_isWellSpread_two hH).mono (by decide)) hf
  fin_cases p
  · exact absurd hp (not_isPosEdge_zero_retreatFinal hH f)
  · exact hp
  · exact absurd hp (not_isPosEdge_two_retreatFinal hH f)

end Stage2Final

end Papers.arxiv_2609_31549

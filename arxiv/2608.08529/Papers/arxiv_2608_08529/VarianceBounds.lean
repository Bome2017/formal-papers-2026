module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.VertexDeletionVariance

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Variance Bounds for Maximum-Weight Spanning Trees of BRGGs

This module completes the proof of **Theorem 2** (`\label{thm_var_est}`, `\eqref{sigma_loc_exp}`)
of Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge
Weights* (`arXiv:2608.08529v1`).

Combining the Efron–Stein decomposition (`variance_maxTreeWeight_le_efronStein`) and Step 1
(`vertex_step_per_coord_le`) from `VarianceDecomposition` and `VertexDeletionVariance` with
**Step 2 (`I_wt`)** (single-edge deletion `tauRemEdge`, connectivity of
`deleteEdge (brggGraph r ω.1 ω.2.1) e₀.1` on `eventNice`, `integral_tree_sq_sum_le`, and
`integral_edge_sq_le_const_mul_weightQuantile_sq`), we prove Theorem 2 for all `s > 2`
(`thm_var_est_of_two_lt`) and in the paper's `s > 3` regime (`thm_var_est`).

## Main declarations

* `Papers.arxiv_2608_08529.sum_integral_sub_tauRemEdge_sq_le`: Step 2 edge-deletion Efron–Stein
  contribution bound (`I_wt`).
* `Papers.arxiv_2608_08529.thm_var_est_of_two_lt`: variance bound for `maxTreeWeight r` valid for
  all tail exponents `2 < s`.
* `Papers.arxiv_2608_08529.thm_var_est`: **Theorem 2** (`\label{thm_var_est}`,
  `\eqref{sigma_loc_exp}`) for `3 < s`.

## Source correspondence

* Section 2 proof of Theorem 2 (`\label{thm_var_est}`, `\eqref{sigma_loc_exp}`, Step 2
  `\eqref{madai_ax}`–`\eqref{i_one_est_ax}`, `max_wt_mst15.tex:653-658,829-903`):
  `sum_integral_sub_tauRemEdge_sq_le`, `thm_var_est_of_two_lt`, `thm_var_est`.

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### Step 2 (`I_wt`): Edge-Deletion Variance Bound -/

section EdgeDeletionStep

private def edgeEndSet {n : ℕ} (e₀ : EdgeIdx n) : Set (Fin n) := {v | v ∈ e₀.1}

private lemma mem_edgeEndSet {n : ℕ} {e₀ : EdgeIdx n} {v : Fin n} :
    v ∈ edgeEndSet e₀ ↔ v ∈ e₀.1 := Iff.rfl

private lemma ncard_edgeEndSet_le {n : ℕ} (e₀ : EdgeIdx n) : (edgeEndSet e₀).ncard ≤ 2 := by
  change ({v : Fin n | v ∈ e₀.1} : Set (Fin n)).ncard ≤ 2
  refine Sym2.ind (fun a b ↦ ?_) e₀.1
  have heq : {v : Fin n | v ∈ s(a, b)} = {a, b} := by ext v; simp [Sym2.mem_iff]
  rw [heq]
  exact (Set.ncard_insert_le a {b}).trans (by simp)

private lemma card_filter_mem_sym2_ne_le_one {n : ℕ} (e : Sym2 (Fin n)) {u : Fin n}
    (hu : u ∈ e) :
    (Finset.univ.filter fun v : Fin n ↦ v ∈ e ∧ v ≠ u).card ≤ 1 := by
  revert hu
  refine Sym2.ind (fun a b hu ↦ ?_) e
  simp only [Sym2.mem_iff] at hu
  have hsub : (Finset.univ.filter fun v : Fin n ↦ v ∈ s(a, b) ∧ v ≠ u) ⊆
      {if u = a then b else a} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
      Finset.mem_singleton] at hv ⊢
    rcases hv with ⟨rfl | rfl, hvu⟩ <;> rcases hu with rfl | rfl
    · exact False.elim (hvu rfl)
    · simp [hvu.symm]
    · simp
    · exact False.elim (hvu rfl)
  exact (Finset.card_le_card hsub).trans (by simp)

private noncomputable def eventNice {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (e₀ : EdgeIdx n) : Set (BRGGSample n) :=
  eventTot r hr0 hr1 ε₁ ε₂ ∅ ∩ eventTot r hr0 hr1 ε₁ ε₂ (edgeEndSet e₀) ∩ eventNei r p ε₁ ε₂

private noncomputable def eventNiceXZ {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (e₀ : EdgeIdx n) : Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  eventTotXZ r hr0 hr1 ε₁ ε₂ ∅ ∩ eventTotXZ r hr0 hr1 ε₁ ε₂ (edgeEndSet e₀) ∩
    eventNeiXZ r p ε₁ ε₂

private lemma eventNice_eq_preimage_xz {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (e₀ : EdgeIdx n) :
    eventNice r p hr0 hr1 ε₁ ε₂ e₀ =
      {ω : BRGGSample n | (ω.1, ω.2.1) ∈ eventNiceXZ r p hr0 hr1 ε₁ ε₂ e₀} := by
  ext ω
  simp only [eventNice, eventNiceXZ, Set.mem_inter_iff, Set.mem_ofPred_eq,
    eventTot_eq_preimage_xz, eventNei_def, eventNeiXZ_def]

private lemma measurableSet_eventNice_xz {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (e₀ : EdgeIdx n) :
    MeasurableSet (eventNiceXZ (n := n) r p hr0 hr1 ε₁ ε₂ e₀) :=
  ((measurableSet_eventTot_xz r hr0 hr1 ε₁ ε₂ ∅).inter
    (measurableSet_eventTot_xz r hr0 hr1 ε₁ ε₂ (edgeEndSet e₀))).inter
    (measurableSet_eventNei_xz n r p ε₁ ε₂)

private lemma measurableSet_eventNice {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (e₀ : EdgeIdx n) :
    MeasurableSet (eventNice (n := n) r p hr0 hr1 ε₁ ε₂ e₀) := by
  rw [eventNice_eq_preimage_xz]
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurableSet_eventNice_xz r p hr0 hr1 ε₁ ε₂ e₀)

private lemma connected_deleteEdge_of_mem_eventNice {n : ℕ} {r p : ℝ}
    {hr0 : 0 < r} {hr1 : r < 1} {ε₁ ε₂ : ℝ} {e₀ : EdgeIdx n} {ω : BRGGSample n}
    (hω : ω ∈ eventNice r p hr0 hr1 ε₁ ε₂ e₀)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 4) :
    (deleteEdge (brggGraph r ω.1 ω.2.1) e₀.1).Connected := by
  classical
  let G := brggGraph r ω.1 ω.2.1
  let H := deleteEdge G e₀.1
  let Vdel := edgeEndSet e₀
  have hGdel : (vertexDeletedGraph r ω.1 ω.2.1 Vdel).Connected :=
    connected_of_mem_eventTot hω.1.2
  have : Nonempty {v : Fin n // v ∉ Vdel} := hGdel.nonempty
  let w₀ : {v : Fin n // v ∉ Vdel} := Classical.arbitrary _
  have : Nonempty (Fin n) := ⟨w₀.1⟩
  let φ : vertexDeletedGraph r ω.1 ω.2.1 Vdel →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ by
        rw [vertexDeletedGraph_def, SimpleGraph.comap_adj] at hab
        exact (deleteEdge_adj G e₀.1 a.1 b.1).mpr
          ⟨hab, fun heq ↦ a.2 (mem_edgeEndSet.mpr (heq ▸ Sym2.mem_mk_left a.1 b.1))⟩ }
  have hreach : ∀ u : Fin n, H.Reachable w₀.1 u := by
    intro u
    by_cases hu : u ∈ Vdel
    · have hdeg_u : 2 ≤ (G.neighborFinset u).card := by
        have h1 : ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r ω.1 ω.2.1 u : ℝ) :=
          ((mem_eventNei r p ε₁ ε₂ ω).mp hω.2 |>.2 u).1
        have h2 : 2 ≤ vertexDegree r ω.1 ω.2.1 u := by exact_mod_cast hdeg2.trans h1
        rw [vertexDegree_def] at h2; dsimp only at h2
        exact h2.trans_eq (congr_arg Finset.card (Finset.ext fun _ ↦ by simp [G]))
      have hbad_le := card_filter_mem_sym2_ne_le_one e₀.1 hu
      have hne_sub :
          ¬ (G.neighborFinset u ⊆ Finset.univ.filter fun v : Fin n ↦ v ∈ e₀.1 ∧ v ≠ u) :=
        fun hsub ↦ by have := (Finset.card_le_card hsub).trans hbad_le; omega
      obtain ⟨v, hvN, hv_bad⟩ := Finset.not_subset.mp hne_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv_bad
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      have hv_ne : v ∉ Vdel := fun hv_in ↦ huv.ne' (hv_bad hv_in)
      have hH_adj : H.Adj u v := (deleteEdge_adj G e₀.1 u v).mpr
        ⟨huv, fun heq ↦ hv_ne (mem_edgeEndSet.mpr (heq ▸ Sym2.mem_mk_right u v))⟩
      exact ((hGdel.preconnected w₀ ⟨v, hv_ne⟩).map φ).trans hH_adj.symm.reachable
    · exact (hGdel.preconnected w₀ ⟨u, hu⟩).map φ
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma sum_eventNice_sq_sub_tauRemEdge_le {n : ℕ} {r p : ℝ}
    {hr0 : 0 < r} {hr1 : r < 1} {ε₁ ε₂ y : ℝ} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) (hy : 0 ≤ y)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 4) :
    ∑ e₀ : EdgeIdx n,
        (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
          (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω ≤
      4 * (n : ℝ) * y ^ 2 +
        (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
         ∑ e : EdgeIdx n,
           if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then
             (ω.2.2 e) ^ 2 else 0) := by
  classical
  by_cases hG : (brggGraph r ω.1 ω.2.1).Connected
  · obtain ⟨T, hT, hTG, hTwt⟩ :=
      exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected hG (edgeWeight ω.2.2)
    have hw0 : ∀ e ∈ (brggGraph r ω.1 ω.2.1).edgeSet, 0 ≤ edgeWeight ω.2.2 e :=
      fun e _ ↦ edgeWeight_nonneg hW e
    have hterm : ∀ e₀ : EdgeIdx n,
        (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
          (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω ≤
          if e₀.1 ∈ T.edgeSet then (ω.2.2 e₀) ^ 2 else 0 := by
      intro e₀
      by_cases hω : ω ∈ eventNice r p hr0 hr1 ε₁ ε₂ e₀
      · rw [Set.indicator_of_mem hω]
        have hdel := connected_deleteEdge_of_mem_eventNice hω hdeg2
        have habs := abs_sub_maxSpanningTreeWeight_deleteEdge_le e₀.1 hdel hw0 hT hTG hTwt
        rw [← maxTreeWeight_def, ← tauRemEdge_def, edgeWeight_coe] at habs
        have habs' : |maxTreeWeight r ω - tauRemEdge r e₀ ω| ≤
            if e₀.1 ∈ T.edgeSet then ω.2.2 e₀ else 0 := by convert habs
        have hsq : (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ≤
            (if e₀.1 ∈ T.edgeSet then ω.2.2 e₀ else 0) ^ 2 := by
          nlinarith [abs_nonneg (maxTreeWeight r ω - tauRemEdge r e₀ ω),
            sq_abs (maxTreeWeight r ω - tauRemEdge r e₀ ω), habs']
        refine hsq.trans_eq ?_
        by_cases he : e₀.1 ∈ T.edgeSet <;> simp [he]
      · rw [Set.indicator_of_notMem hω]
        split_ifs <;> positivity
    have hsum1 := Finset.sum_le_sum fun e₀ (_ : e₀ ∈ Finset.univ) ↦ hterm e₀
    have hsum2 := sum_tree_sq_le_four_mul_add_sum_heavy hT hTG hW hy
    refine hsum1.trans ?_
    convert hsum2 using 2
  · have h0 : ∀ e₀ : EdgeIdx n, ω ∉ eventNice r p hr0 hr1 ε₁ ε₂ e₀ := fun e₀ hω ↦
      hG (brggGraph_connected_of_mem_eventTot_empty hω.1.1)
    have hlhs : ∑ e₀ : EdgeIdx n, (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
        (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω = 0 :=
      Finset.sum_eq_zero fun e₀ _ ↦ Set.indicator_of_notMem (h0 e₀) _
    rw [hlhs]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity)

private lemma measureReal_compl_inter_three_le {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (A B C : Set α) :
    μ.real (A ∩ B ∩ C)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ := by
  have hsub : (A ∩ B ∩ C)ᶜ ⊆ Aᶜ ∪ Bᶜ ∪ Cᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · by_cases hb : x ∈ B
      · by_cases hc : x ∈ C
        · exact False.elim (hx ⟨⟨ha, hb⟩, hc⟩)
        · exact Or.inr hc
      · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl ha)
  have h0 := measureReal_mono hsub (measure_ne_top μ _)
  have h1 := measureReal_union_le (Aᶜ ∪ Bᶜ) Cᶜ (μ := μ)
  have h2 := measureReal_union_le Aᶜ Bᶜ (μ := μ)
  linarith

/-- Total edge-deletion Efron–Stein variance contribution bound (`I_wt`, `\eqref{i_one_est_ax}`).
-/
theorem sum_integral_sub_tauRemEdge_sq_le {n : ℕ} {r p ε₁ ε₂ C_min : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hmem_wt : MemLp (maxTreeWeight (n := n) r) 2 (brggMeasure n p μX μW))
    (hmem_rem : ∀ e₀ : EdgeIdx n, MemLp (tauRemEdge (n := n) r e₀) 2 (brggMeasure n p μX μW))
    {D_wt K_W2 : ℝ} (hK_W2_nn : 0 ≤ K_W2)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 4)
    (hCmin_tot : ∀ Vdel : Set (Fin n), Vdel.ncard ≤ 2 →
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ≤
        Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))
    (hCmin_nei : (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))
    (hW2_le : ∫ w, w ^ 2 ∂μW ≤ K_W2 * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2)
    (h_n5_exp : (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) ≤ 1)
    (h_tree_int : ∫ ω, (4 * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 +
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
          2 * weightQuantile μW ((n : ℝ) * r ^ 2 * p) ≤ ω.2.2 e
        then (ω.2.2 e) ^ 2 else 0) ∂(brggMeasure n p μX μW) ≤
      D_wt * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2) :
    ∑ e₀ : EdgeIdx n, ∫ ω, (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2
      ∂(brggMeasure n p μX μW) ≤
      (D_wt + 3 * K_W2) * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
  classical
  let P := brggMeasure n p μX μW
  let y := weightQuantile μW ((n : ℝ) * r ^ 2 * p)
  have hint_diff : ∀ e₀ : EdgeIdx n,
      Integrable (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) P := fun e₀ ↦
    (memLp_two_iff_integrable_sq (hmem_wt.sub (hmem_rem e₀)).aestronglyMeasurable).1
      (hmem_wt.sub (hmem_rem e₀))
  have hsum_ind : (∑ e₀ : EdgeIdx n, ∫ ω, (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P) =
      (∫ ω, (∑ e₀ : EdgeIdx n, (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
          (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω) ∂P) +
        ∑ e₀ : EdgeIdx n, ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
          (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P := by
    have hsplit : ∀ e₀ : EdgeIdx n,
        ∫ ω, (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P =
          (∫ ω, (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
            (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω ∂P) +
          ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
            (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P := fun e₀ ↦ by
      rw [← integral_add_compl (measurableSet_eventNice r p hr0 hr1 ε₁ ε₂ e₀) (hint_diff e₀),
        integral_indicator (measurableSet_eventNice r p hr0 hr1 ε₁ ε₂ e₀)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun e₀ _ ↦
      (hint_diff e₀).indicator (measurableSet_eventNice r p hr0 hr1 ε₁ ε₂ e₀)]
  have h_rhs_int : Integrable (fun ω : BRGGSample n ↦ 4 * (n : ℝ) * y ^ 2 +
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then
        (ω.2.2 e) ^ 2 else 0) P := by
    refine (integrable_const _).add (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ ?_)
    have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hset : MeasurableSet {ω : BRGGSample n |
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e} :=
      (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_le measurable_const hw)
    have heq : (fun ω : BRGGSample n ↦ let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2 else 0) =
        fun ω ↦ if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then
          (ω.2.2 e) ^ 2 else 0 :=
      funext fun ω ↦ by
        by_cases h1 : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet <;>
          by_cases h2 : 2 * y ≤ ω.2.2 e <;> simp [h1, h2]
    refine (integrable_coord_sq n p μX μW hsq e).mono ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [heq]; exact (Measurable.ite hset (hw.pow_const 2) measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs <;> simp [sq_nonneg]
  have hgood_int : Integrable (fun ω : BRGGSample n ↦ ∑ e₀ : EdgeIdx n,
      (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
        (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e₀ _ ↦
      (hint_diff e₀).indicator (measurableSet_eventNice r p hr0 hr1 ε₁ ε₂ e₀)
  have hgood_le : ∫ ω, (∑ e₀ : EdgeIdx n, (eventNice r p hr0 hr1 ε₁ ε₂ e₀).indicator
      (fun ω ↦ (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2) ω) ∂P ≤ D_wt * (n : ℝ) * y ^ 2 := by
    refine (integral_mono_ae hgood_int h_rhs_int ?_).trans h_tree_int
    filter_upwards [ae_forall_pos_edgeWeight n p μX μW hpos] with ω hW
    exact sum_eventNice_sq_sub_tauRemEdge_le (fun e ↦ (hW e).le) (weightQuantile_nonneg _ _) hdeg2
  have hbad_e : ∀ e₀ : EdgeIdx n,
      ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
        (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P ≤
        (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) := by
    intro e₀
    have h_le_Φ : ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
        (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P ≤
        ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ, edgeCountMulSumSq r ω ∂P := by
      refine setIntegral_mono_ae_restrict (hint_diff e₀).integrableOn
        (integrable_edgeCountMulSumSq (n := n) (r := r) (p := p) (μX := μX) hsq).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (ae_forall_pos_edgeWeight n p μX μW hpos)] with ω hW
      have hW0 : ∀ e, 0 ≤ ω.2.2 e := fun e ↦ (hW e).le
      exact sq_sub_le_edgeCountMulSumSq hW0 (maxTreeWeight_nonneg hW0)
        (maxTreeWeight_le_graphWeight hW0) (tauRemEdge_nonneg hW0) (tauRemEdge_le_graphWeight hW0)
    have h_xz := integral_edgeCountMulSumSq_on_xz_compl_le (n := n) (r := r) (p := p)
      (μX := μX) hsq (measurableSet_eventNice_xz r p hr0 hr1 ε₁ ε₂ e₀)
    rw [← eventNice_eq_preimage_xz] at h_xz
    have hunion := measureReal_compl_inter_three_le P
      (eventTot r hr0 hr1 ε₁ ε₂ ∅) (eventTot r hr0 hr1 ε₁ ε₂ (edgeEndSet e₀))
      (eventNei r p ε₁ ε₂)
    have hP_le : P.real (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ ≤
        3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) := by
      have h0 := hCmin_tot ∅ (by simp)
      have h1 := hCmin_tot (edgeEndSet e₀) (ncard_edgeEndSet_le e₀)
      change P.real (eventTot r hr0 hr1 ε₁ ε₂ ∅ ∩ eventTot r hr0 hr1 ε₁ ε₂ (edgeEndSet e₀) ∩
        eventNei r p ε₁ ε₂)ᶜ ≤ _
      linarith
    have hW2_nn : 0 ≤ ∫ w, w ^ 2 ∂μW := integral_nonneg fun _ ↦ sq_nonneg _
    exact h_le_Φ.trans (h_xz.trans (mul_le_mul_of_nonneg_left hP_le (by positivity)))
  have hcard_le : (Fintype.card (EdgeIdx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edgeIdx, Nat.choose_two_right]
    exact_mod_cast (Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1]) :
      n * (n - 1) / 2 ≤ n ^ 2)
  have hbad_sum : ∑ e₀ : EdgeIdx n, ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
      (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P ≤ 3 * K_W2 * (n : ℝ) * y ^ 2 := by
    calc
      ∑ e₀ : EdgeIdx n, ∫ ω in (eventNice r p hr0 hr1 ε₁ ε₂ e₀)ᶜ,
          (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂P
        ≤ ∑ _e₀ : EdgeIdx n, (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) *
            (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) :=
            Finset.sum_le_sum fun e₀ _ ↦ hbad_e e₀
      _ = (Fintype.card (EdgeIdx n) : ℝ) *
            ((n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))) := by
            simp
      _ ≤ (n : ℝ) ^ 2 *
            ((n : ℝ) ^ 4 * (K_W2 * y ^ 2) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))) := by
            refine mul_le_mul hcard_le ?_ (by positivity) (sq_nonneg _)
            gcongr
      _ = 3 * K_W2 * ((n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) * (n : ℝ) * y ^ 2 := by
            ring
      _ ≤ 3 * K_W2 * 1 * (n : ℝ) * y ^ 2 := by gcongr
      _ = 3 * K_W2 * (n : ℝ) * y ^ 2 := by ring
  linarith

end EdgeDeletionStep

/-! ### Main Variance Bound (`thm_var_est`) -/

section MainTheorem

/-- Generalization of Theorem 2 (`\label{thm_var_est}`, `\eqref{sigma_loc_exp}`) valid for all
tail exponents `2 < s`. -/
theorem thm_var_est_of_two_lt {ε₁ ε₂ C x₀ s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {L : ℝ}, 0 < L →
      ∀ {s₁ : ℝ}, 2 < s₁ → s₁ < s →
      Var[maxTreeWeight r; brggMeasure n p μX μW] ≤
        γ * (n : ℝ) *
          (((n : ℝ) * r ^ 2 * p) ^ 2 *
              (L ^ 2 + (n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L +
                (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) +
            (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p) +
            (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2) := by
  have hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW := hreg.integrable_sq hpos hs
  obtain ⟨W2, hW2_eq⟩ : ∃ W2 : ℝ, W2 = ∫ w, w ^ 2 ∂μW := ⟨_, rfl⟩
  obtain ⟨C_tot, hC_tot, M_tot, _, N_tot, htot⟩ :=
    exists_const_measureReal_compl_eventTot_le hε₁ hε₂
  obtain ⟨C_nei, hC_nei, M_nei, _, N_nei, hnei⟩ :=
    exists_const_measureReal_compl_eventNei_le hε₁
  obtain ⟨D_ec2, hD_ec2, D0_ec2, hD0_ec2, M_ec2, _, N_ec2, hec2⟩ :=
    integral_edgeCount_sq_le (ε₂ := ε₂) hε₁
  obtain ⟨D_ec3, hD_ec3, D0_ec3, hD0_ec3, M_ec3, _, N_ec3, hec3⟩ :=
    integral_edgeCount_cube_le (ε₂ := ε₂) hε₁
  obtain ⟨K_tail, _, htail_Ioi⟩ := hreg.setIntegral_sq_Ioi_le hs
  obtain ⟨K_W2, hK_W2, Z₀, _, hW2_q⟩ :=
    integral_edge_sq_le_const_mul_weightQuantile_sq hs hpos hreg
  obtain ⟨D_wt, _, M_wt, _, htree⟩ := integral_tree_sq_sum_le hε₁ hε₂ hs hpos hreg
  obtain ⟨C_min, hC_min_eq⟩ : ∃ C_min : ℝ, C_min = min C_tot (min C_nei (min D0_ec2 D0_ec3)) :=
    ⟨_, rfl⟩
  have hC_min : 0 < C_min := by
    rw [hC_min_eq]; exact lt_min hC_tot (lt_min hC_nei (lt_min hD0_ec2 hD0_ec3))
  have hC_min_le : C_min ≤ C_tot ∧ C_min ≤ C_nei ∧ C_min ≤ D0_ec2 ∧ C_min ≤ D0_ec3 := by
    rw [hC_min_eq]; exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let N_all : ℕ := max N_tot (max N_nei (max N_ec2 N_ec3))
  let M_req : ℝ := max (max M_tot M_nei) (max (max M_ec2 M_ec3) (max M_wt (5 / C_min)))
  let Z_req : ℝ := max (max (N_all : ℝ) Z₀) (8 / ε₁)
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : ℝ, γ =
      max (max (max (64 * ε₂ ^ 2) (max (D_ec2 * K_tail) (D_ec3 * W2)))
        (max (5 * W2) (D_wt + 3 * K_W2))) (max C_min⁻¹ (max M_req (Z_req / Real.log 2))) :=
    ⟨_, rfl⟩
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]
    exact (inv_pos.mpr hC_min).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have h64 : 64 * ε₂ ^ 2 ≤ γ := by
    rw [hγ_eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h_ec2_c : D_ec2 * K_tail ≤ γ := by
    rw [hγ_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have h_ec3_c : D_ec3 * W2 ≤ γ := by
    rw [hγ_eq]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have h5W : 5 * W2 ≤ γ := by
    rw [hγ_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hDwt_c : D_wt + 3 * K_W2 ≤ γ := by
    rw [hγ_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hγinv_le : γ⁻¹ ≤ C_min := (inv_le_comm₀ hγ_pos hC_min).mpr (by
    rw [hγ_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
  refine ⟨γ, hγ_pos, ?_⟩
  intro n hn μX hX r p hr0 hr1 hp0 hp1 M hM hnrp L hL s₁ hs₁_lo hs₁_hi
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_cast]
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hM_nn : 0 ≤ M := (hγ_pos.trans hM).le
  have hnrp_lt_n : (n : ℝ) * r ^ 2 * p < (n : ℝ) := by
    have hr2 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
    have hr2p : r ^ 2 * p < 1 := by nlinarith only [hr2, hp0, hp1]
    nlinarith only [hr2p, hn_pos]
  have hZ_le_nrp : Z_req ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : Z_req / Real.log 2 ≤ M := by
      have hle : Z_req / Real.log 2 ≤ γ := by
        rw [hγ_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact hle.trans hM.le
    have h2 : Z_req = (Z_req / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    exact h2.symm ▸ (mul_le_mul h1 hlog_ge hlog2_pos.le hM_nn).trans hnrp
  have hN_le : N_all ≤ n := by
    have h1 : (N_all : ℝ) ≤ (n : ℝ) * r ^ 2 * p :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hZ_le_nrp
    exact_mod_cast (h1.trans_lt hnrp_lt_n).le
  have hZ0_le : Z₀ ≤ (n : ℝ) * r ^ 2 * p :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hZ_le_nrp
  have hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 4 := by
    have h1 : 8 / ε₁ ≤ (n : ℝ) * r ^ 2 * p := (le_max_right _ _).trans hZ_le_nrp
    have h2 : 8 ≤ ε₁ * ((n : ℝ) * r ^ 2 * p) := (div_le_iff₀ hε₁).mp h1 |>.trans_eq (mul_comm _ _)
    linarith only [h2]
  have hM_req : M_req ≤ M := by
    have hle : M_req ≤ γ := by
      rw [hγ_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact hle.trans hM.le
  have hM_tot_le : M_tot ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM_req
  have hM_nei_le : M_nei ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM_req
  have hM_ec2_le : M_ec2 ≤ M :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_req)
  have hM_ec3_le : M_ec3 ≤ M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_req)
  have hM_wt_le : M_wt ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM_req)
  have hM_5_le : 5 / C_min ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM_req)
  have h_n5_exp : (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) ≤ 1 := by
    have h5log : 5 * Real.log (n : ℝ) ≤ C_min * (n : ℝ) * r ^ 2 * p := by
      have h1 : 5 ≤ C_min * M := (div_le_iff₀ hC_min).mp hM_5_le |>.trans_eq (mul_comm _ _)
      have h2 := mul_le_mul_of_nonneg_left hnrp hC_min.le
      nlinarith only [h1, h2, hlog2_pos, hlog_ge]
    have hpow : (n : ℝ) ^ 5 ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) := by
      calc
        (n : ℝ) ^ 5 = Real.exp (5 * Real.log (n : ℝ)) := by
            rw [show (5 : ℝ) * Real.log (n : ℝ) = ((5 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
        _ ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) := Real.exp_le_exp.mpr h5log
    calc
      (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)
        ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hnrp_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
  have hexp_le : ∀ {c : ℝ}, C_min ≤ c →
      Real.exp (-c * (n : ℝ) * r ^ 2 * p) ≤ Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p) := fun hc ↦
    Real.exp_le_exp.mpr (by nlinarith only [hc, hγinv_le, hnrp_nn])
  have htot_min : ∀ Vdel : Set (Fin n), Vdel.ncard ≤ 2 →
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ≤
        Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) :=
    fun Vdel hV ↦
      (htot (le_trans (le_max_left _ _) hN_le) hX hr0 hr1 hp0 hp1 hM_tot_le hnrp hV).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hC_min_le.1, hnrp_nn]))
  have hnei_min : (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) :=
    (hnei (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN_le) hX hr0 hr1 hp0 hp1
      hM_nei_le hnrp).trans (Real.exp_le_exp.mpr (by nlinarith only [hC_min_le.2.1, hnrp_nn]))
  have hmem_wt : MemLp (maxTreeWeight (n := n) r) 2 (brggMeasure n p μX μW) :=
    memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_maxTreeWeight n r) fun ω hW ↦
      ⟨maxTreeWeight_nonneg hW, maxTreeWeight_le_sum_edgeWeight hW⟩
  have hmem_v : ∀ u : Fin n, MemLp (tauRemVertex (n := n) r u) 2 (brggMeasure n p μX μW) :=
    fun u ↦ memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_tauRemVertex n r u) fun ω hW ↦
      ⟨tauRemVertex_nonneg hW,
        (tauRemVertex_le_graphWeight hW).trans (graphWeight_le_sum_edgeWeight hW)⟩
  have hmem_e : ∀ e₀ : EdgeIdx n, MemLp (tauRemEdge (n := n) r e₀) 2 (brggMeasure n p μX μW) :=
    fun e₀ ↦ memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_tauRemEdge n r e₀) fun ω hW ↦
      ⟨tauRemEdge_nonneg hW,
        (tauRemEdge_le_graphWeight hW).trans (graphWeight_le_sum_edgeWeight hW)⟩
  have hes := variance_maxTreeWeight_le_efronStein (n := n) (r := r) (p := p) (μX := μX)
    hs hpos hreg
  have hexp_all : ∀ u : Fin n,
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ {u})ᶜ +
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ ∅)ᶜ +
      (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      3 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p) := fun u ↦ by
    have h0 := (htot_min ∅ (by simp)).trans (hexp_le le_rfl)
    have hu := (htot_min {u} ((Set.ncard_singleton u).le.trans (by norm_num))).trans
      (hexp_le le_rfl)
    have hn' := hnei_min.trans (hexp_le le_rfl)
    linarith only [h0, hu, hn']
  have hec2_u := hec2 (μW := μW)
    (le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_le)
    hX hr0 hr1 hp0 hp1 hM_ec2_le hnrp
  have hec3_u := hec3 (μW := μW)
    (le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_le)
    hX hr0 hr1 hp0 hp1 hM_ec3_le hnrp
  have hloc_sum : ∑ u : Fin n,
      ∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂(brggMeasure n p μX μW) ≤
      γ * (n : ℝ) * (((n : ℝ) * r ^ 2 * p) ^ 2 *
          (L ^ 2 + (n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L +
            (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) +
        (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by
    have hloc_u : ∀ u : Fin n,
        ∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂(brggMeasure n p μX μW) ≤
        γ * (((n : ℝ) * r ^ 2 * p) ^ 2 *
            (L ^ 2 + (n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L +
              (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) +
          (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := fun u ↦
      vertex_step_per_coord_le hr0 hr1 hL hε₁ hε₂ hn hp0 hpos hsq hW2_eq hmem_wt hmem_v
        hD_ec2.le hec2_u hec3_u (htail_Ioi L hL s₁ ⟨hs₁_lo, hs₁_hi⟩)
        (hexp_le hC_min_le.2.2.1) (hexp_le hC_min_le.2.2.2) h64 h_ec2_c h_ec3_c h5W (hexp_all u)
    refine (Finset.sum_le_sum fun u _ ↦ hloc_u u).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hwt_sum : ∑ e₀ : EdgeIdx n,
      ∫ ω, (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂(brggMeasure n p μX μW) ≤
      γ * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
    have hstep2 := sum_integral_sub_tauRemEdge_sq_le hr0 hr1 hpos hsq hmem_wt hmem_e hK_W2.le
      hdeg2 htot_min hnei_min (hW2_q hZ0_le) h_n5_exp
      (htree hn hX hr0 hr1 hp0 hp1 hM_wt_le hnrp)
    exact hstep2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDwt_c hn_pos.le) (sq_nonneg _))
  exact (hes.trans (add_le_add hloc_sum hwt_sum)).trans_eq (by ring)

/-- Variance bound for `maxTreeWeight r` (**Theorem 2**,
`\eqref{sigma_loc_exp}`) for all tail exponents `s > 3`. -/
theorem thm_var_est {ε₁ ε₂ C x₀ s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 3 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {L : ℝ}, 0 < L →
      ∀ {s₁ : ℝ}, 2 < s₁ → s₁ < s →
      Var[maxTreeWeight r; brggMeasure n p μX μW] ≤
        γ * (n : ℝ) *
          (((n : ℝ) * r ^ 2 * p) ^ 2 *
              (L ^ 2 + (n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L +
                (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) +
            (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p) +
            (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2) :=
  thm_var_est_of_two_lt hε₁ hε₂ (by linarith) hpos hreg

end MainTheorem

end Papers.arxiv_2608_08529

end

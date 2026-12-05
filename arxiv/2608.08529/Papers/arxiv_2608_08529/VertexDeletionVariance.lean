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

public import Papers.arxiv_2608_08529.VarianceDecomposition

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Vertex-Deletion Variance Bound (`I_loc`) for Theorem 2

This module formalizes **Step 1 (`I_loc`)** of the proof of Theorem 2 (`\label{thm_var_est}`,
`\eqref{sigma_loc_exp}`) in Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric
Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`, `max_wt_mst15.tex:716-826`).

Specifically, combining the leave-one-vertex-out spanning-tree weight proxy `tauRemVertex`, the
edge-weight truncation event `eventWt r L`, the cell-connectivity and degree events `eventTot` and
`eventNei`, and the uniform ray second-moment bound `IsTailRegular.setIntegral_sq_Ioi_le`, we
bound `∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂(brggMeasure n p μX μW)` for each
vertex `u : Fin n`.

## Main declarations

* `Papers.arxiv_2608_08529.integral_sub_tauRemVertex_sq_le`: raw per-vertex Efron–Stein
  contribution bound splitting over `eventTot`, `eventNei`, and `eventWt`.
* `Papers.arxiv_2608_08529.vertex_step_per_coord_le`: consolidated per-vertex `I_loc` bound
  matching the vertex-location term in Theorem 2 (`\eqref{sigma_loc_exp}`).

## Source correspondence

* Section 2 proof of Theorem 2, Step 1 (`\eqref{gest_ax}`–`\eqref{i_loc_est_tot}`,
  `max_wt_mst15.tex:716-826`): `integral_sub_tauRemVertex_sq_le`, `vertex_step_per_coord_le`.

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### Step 1 (`I_loc`): Vertex-Deletion Variance Bound -/

section VertexDeletionStep

private lemma integral_brggW_eval_sq_indicator_gt (n : ℕ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (e : EdgeIdx n) (L : ℝ) :
    ∫ W : EdgeIdx n → ℝ, (Set.Ioi L).indicator (fun w ↦ w ^ 2) (W e) ∂(brggWMeasure n μW) =
      ∫ w in Set.Ioi L, w ^ 2 ∂μW := by
  have mp := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
  have hm : Measurable fun w : ℝ ↦ (Set.Ioi L).indicator (fun w ↦ w ^ 2) w :=
    (continuous_pow 2).measurable.indicator measurableSet_Ioi
  rw [brggWMeasure_def]
  have h := integral_map (φ := Function.eval e) (μ := Measure.pi fun _ : EdgeIdx n ↦ μW)
    mp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [mp.map_eq, integral_indicator measurableSet_Ioi] at h; exact h.symm

private lemma integral_brggW_eval_sq_mul_indicator_gt {n : ℕ} (μW : Measure ℝ)
    [IsProbabilityMeasure μW] {e f : EdgeIdx n} (hne : e ≠ f) (L : ℝ) :
    ∫ W : EdgeIdx n → ℝ,
        (W e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (W f) ∂(brggWMeasure n μW) =
      (∫ w, w ^ 2 ∂μW) * ccdf μW L := by
  have hind_all : iIndepFun (fun i (W : EdgeIdx n → ℝ) ↦ W i) (brggWMeasure n μW) := by
    rw [brggWMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hm1 : Measurable (fun w : ℝ ↦ w ^ 2) := (continuous_pow 2).measurable
  have hm2 : Measurable (fun w : ℝ ↦ (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) w) :=
    measurable_const.indicator measurableSet_Ioi
  have hmul := (hind_all.indepFun hne).integral_fun_comp_mul_comp
    (measurable_pi_apply e).aemeasurable (measurable_pi_apply f).aemeasurable
    hm1.aestronglyMeasurable hm2.aestronglyMeasurable
  have hI2 : ∫ W : EdgeIdx n → ℝ, (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (W f)
      ∂(brggWMeasure n μW) = ccdf μW L := by
    have mpf := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) f
    rw [brggWMeasure_def]
    have h := integral_map (φ := Function.eval f) (μ := Measure.pi fun _ : EdgeIdx n ↦ μW)
      mpf.measurable.aemeasurable hm2.aestronglyMeasurable
    rw [mpf.map_eq, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
      ← ccdf_def] at h
    exact h.symm
  rw [hmul, integral_brggW_eval_sq n μW e, hI2]

private def eventWt {n : ℕ} (r L : ℝ) : Set (BRGGSample n) :=
  {ω | ∀ e : EdgeIdx n, e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet → ω.2.2 e ≤ L}

private lemma measurableSet_eventWt (n : ℕ) (r L : ℝ) :
    MeasurableSet (eventWt (n := n) r L) := by
  have heq : eventWt (n := n) r L = ⋂ e : EdgeIdx n,
      ({ω : BRGGSample n | e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet})ᶜ ∪
        {ω : BRGGSample n | ω.2.2 e ≤ L} := by
    ext ω; simp only [eventWt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    exact forall_congr' fun e ↦ imp_iff_not_or
  rw [heq]
  exact MeasurableSet.iInter fun e ↦ (measurableSet_mem_brggGraph_edgeSet r e).compl.union
    (measurableSet_le ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))
      measurable_const)

private lemma sq_sub_tauRemVertex_le_of_mem_good {n : ℕ} {r p ε₁ ε₂ L : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hL : 0 ≤ L) (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    {u : Fin n} {ω : BRGGSample n} (hW : ∀ e, 0 ≤ ω.2.2 e)
    (h_tot_u : ω ∈ eventTot r hr0 hr1 ε₁ ε₂ {u}) (h_tot_0 : ω ∈ eventTot r hr0 hr1 ε₁ ε₂ ∅)
    (h_nei : ω ∈ eventNei r p ε₁ ε₂) (h_wt : ω ∈ eventWt r L) :
    (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ≤
      64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 := by
  classical
  have hG_conn := brggGraph_connected_of_mem_eventTot_empty h_tot_0
  have hGu_conn := connected_of_mem_eventTot h_tot_u
  have hw_bnd : ∀ e ∈ (brggGraph r ω.1 ω.2.1).edgeSet,
      0 ≤ edgeWeight ω.2.2 e ∧ edgeWeight ω.2.2 e ≤ L := by
    intro e he
    let e' : EdgeIdx n := ⟨e, (brggGraph r ω.1 ω.2.1).not_isDiag_of_mem_edgeSet he⟩
    rw [edgeWeight_coe ω.2.2 e']; exact ⟨hW e', h_wt e' he⟩
  have hlo : tauRemVertex r u ω ≤ maxTreeWeight r ω := by
    rw [tauRemVertex_def, maxTreeWeight_def, vertexDeletedGraph_def]
    exact maxSpanningTreeWeight_induce_compl_singleton_le u hG_conn hGu_conn
      fun e he ↦ (hw_bnd e he).1
  have hhi : maxTreeWeight r ω ≤ tauRemVertex r u ω +
      (((brggGraph r ω.1 ω.2.1).neighborSet u).ncard : ℝ) * L := by
    rw [tauRemVertex_def, maxTreeWeight_def, vertexDeletedGraph_def]
    exact maxSpanningTreeWeight_le_induce_compl_singleton_add u hG_conn hGu_conn hL hw_bnd
  have hdeg_eq : ((brggGraph r ω.1 ω.2.1).neighborSet u).ncard = vertexDegree r ω.1 ω.2.1 u := by
    rw [vertexDegree_def]; dsimp only
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.ncard_neighborSet]
  have hdeg_le : (vertexDegree r ω.1 ω.2.1 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p :=
    ((mem_eventNei r p ε₁ ε₂ ω).mp h_nei |>.2 u).2
  have hdiff_le : maxTreeWeight r ω - tauRemVertex r u ω ≤ 8 * ε₂ * ((n : ℝ) * r ^ 2 * p) * L := by
    rw [hdeg_eq] at hhi; have h1 := mul_le_mul_of_nonneg_right hdeg_le hL; linarith
  have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
  have hsq : (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ≤
      (8 * ε₂ * ((n : ℝ) * r ^ 2 * p) * L) ^ 2 := sq_le_sq' (by linarith) hdiff_le
  linarith [show (8 * ε₂ * ((n : ℝ) * r ^ 2 * p) * L) ^ 2 =
    64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 by ring]

private lemma integral_edgeCount_pow_eq_xz {n : ℕ} (k : ℕ) (r p : ℝ)
    (μX : Measure Point2) [IsProbabilityMeasure μX]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    ∫ ω : BRGGSample n, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k ∂(brggMeasure n p μX μW) =
      ∫ xz, (edgeCount r xz.1 xz.2 : ℝ) ^ k ∂(brggXZMeasure n p μX) := by
  have h := integral_xz_mul_weight n p μX μW
    (fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ) ^ k) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h

private lemma integrable_indicator_xz_edgeCount {n : ℕ} {r p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {S : Set ((Fin n → Point2) × (EdgeIdx n → Bool))} (hSm : MeasurableSet S) :
    Integrable (S.indicator fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)) (brggXZMeasure n p μX) := by
  refine Integrable.of_bound
    ((measurable_edgeCount_xz_real n r).indicator hSm).aestronglyMeasurable ((n : ℝ) ^ 2)
    (ae_of_all _ fun xz ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)]
  by_cases hxz : xz ∈ S
  · rw [Set.indicator_of_mem hxz]; exact_mod_cast edgeCount_le_sq r xz.1 xz.2
  · rw [Set.indicator_of_notMem hxz]; positivity

private lemma integrable_indicator_xz_mul_weight_sq {n : ℕ} {r p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    {S : Set ((Fin n → Point2) × (EdgeIdx n → Bool))} (hSm : MeasurableSet S)
    (e : EdgeIdx n) {g : (EdgeIdx n → ℝ) → ℝ} (hg_m : Measurable g)
    (hg_b : ∀ W, 0 ≤ g W ∧ g W ≤ (W e) ^ 2) :
    Integrable (fun ω : BRGGSample n ↦
      S.indicator (fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)) (ω.1, ω.2.1) * g ω.2.2)
      (brggMeasure n p μX μW) := by
  have hm1 : Measurable fun ω : BRGGSample n ↦
      S.indicator (fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)) (ω.1, ω.2.1) :=
    ((measurable_edgeCount_xz_real n r).indicator hSm).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine ((integrable_coord_sq n p μX μW hsq e).const_mul ((n : ℝ) ^ 2)).mono
    (hm1.mul (hg_m.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h1_0 := Set.indicator_nonneg (s := S) (f := fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (ω.1, ω.2.1)
  have h1_le : S.indicator (fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)) (ω.1, ω.2.1) ≤ (n : ℝ) ^ 2 := by
    by_cases hω : (ω.1, ω.2.1) ∈ S
    · rw [Set.indicator_of_mem hω]; exact_mod_cast edgeCount_le_sq r ω.1 ω.2.1
    · rw [Set.indicator_of_notMem hω]; positivity
  have h2 := hg_b ω.2.2
  rw [Real.norm_of_nonneg (mul_nonneg h1_0 h2.1),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_mul h1_le h2.2 h2.1 (sq_nonneg _)

private lemma integral_on_eventWt_compl_le {n : ℕ} {r p L : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) :
    let P := brggMeasure n p μX μW
    ∫ ω in (eventWt r L)ᶜ, edgeCountMulSumSq r ω ∂P ≤
      (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂P) * (∫ w in Set.Ioi L, w ^ 2 ∂μW) +
        (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂P) * ((∫ w, w ^ 2 ∂μW) * ccdf μW L) := by
  classical
  intro P
  let P_xz := brggXZMeasure n p μX
  let ind1 (e : EdgeIdx n) : (Fin n → Point2) × (EdgeIdx n → Bool) → ℝ :=
    (edgeInXZ r e).indicator fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)
  let ind2 (e f : EdgeIdx n) : (Fin n → Point2) × (EdgeIdx n → Bool) → ℝ :=
    (edgeInXZ r e ∩ edgeInXZ r f).indicator fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)
  let Ψ₁ : BRGGSample n → ℝ := fun ω ↦ ∑ e : EdgeIdx n,
    ind1 e (ω.1, ω.2.1) * (Set.Ioi L).indicator (fun w ↦ w ^ 2) (ω.2.2 e)
  let Ψ₂ : BRGGSample n → ℝ := fun ω ↦ ∑ e : EdgeIdx n, ∑ f ∈ Finset.univ.filter (· ≠ e),
    ind2 e f (ω.1, ω.2.1) * ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f))
  have hint_t1 : ∀ e : EdgeIdx n, Integrable (fun ω : BRGGSample n ↦
      ind1 e (ω.1, ω.2.1) * (Set.Ioi L).indicator (fun w ↦ w ^ 2) (ω.2.2 e)) P := fun e ↦
    integrable_indicator_xz_mul_weight_sq hsq (measurableSet_edgeInXZ r e) e
      (((continuous_pow 2).measurable.indicator measurableSet_Ioi).comp (measurable_pi_apply e))
      fun W ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _,
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) _⟩
  have hint_t2 : ∀ e f : EdgeIdx n, Integrable (fun ω : BRGGSample n ↦
      ind2 e f (ω.1, ω.2.1) *
        ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f))) P := fun e f ↦
    integrable_indicator_xz_mul_weight_sq hsq
      ((measurableSet_edgeInXZ r e).inter (measurableSet_edgeInXZ r f))
      e (((measurable_pi_apply e).pow_const 2).mul
        ((measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply f)))
      fun W ↦ ⟨mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), by
        change (W e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (W f) ≤ (W e) ^ 2
        have h : (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (W f) ≤ 1 :=
          Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        nlinarith [sq_nonneg (W e)]⟩
  have hΨ₁_int : Integrable Ψ₁ P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hint_t1 e
  have hΨ₂_int : Integrable Ψ₂ P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
      MeasureTheory.integrable_finsetSum _ fun f _ ↦ hint_t2 e f
  have hind1_nn : ∀ e xz, 0 ≤ ind1 e xz :=
    fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _
  have hind2_nn : ∀ e f xz, 0 ≤ ind2 e f xz :=
    fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _
  have h_pt : ∀ ω : BRGGSample n,
      ((eventWt r L)ᶜ).indicator (edgeCountMulSumSq r) ω ≤ Ψ₁ ω + Ψ₂ ω := by
    intro ω
    have ht1_nn : ∀ e, 0 ≤ ind1 e (ω.1, ω.2.1) *
        (Set.Ioi L).indicator (fun w ↦ w ^ 2) (ω.2.2 e) := fun e ↦
      mul_nonneg (hind1_nn e _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    have ht2_nn : ∀ e, 0 ≤ ∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f (ω.1, ω.2.1) *
        ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f)) := fun e ↦
      Finset.sum_nonneg fun f _ ↦ mul_nonneg (hind2_nn e f _)
        (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    by_cases hω : ω ∈ eventWt r L
    · rw [Set.indicator_of_notMem (not_not.mpr hω)]
      exact add_nonneg (Finset.sum_nonneg fun e _ ↦ ht1_nn e) (Finset.sum_nonneg fun e _ ↦ ht2_nn e)
    · rw [Set.indicator_of_mem hω]
      simp only [eventWt, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨f₀, hf₀G, hf₀L⟩ := hω
      have hΦ_eq : edgeCountMulSumSq r ω = ∑ e : EdgeIdx n,
          if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then
            (edgeCount r ω.1 ω.2.1 : ℝ) * (ω.2.2 e) ^ 2 else 0 := by
        rw [edgeCountMulSumSq_def]; dsimp only; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [hΦ_eq]; dsimp only [Ψ₁, Ψ₂]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases heG : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet
      · rw [ite_eq_left heG]
        by_cases hef : f₀ = e
        · subst hef
          have h1 : ind1 f₀ (ω.1, ω.2.1) * (Set.Ioi L).indicator (fun w ↦ w ^ 2) (ω.2.2 f₀) =
              (edgeCount r ω.1 ω.2.1 : ℝ) * (ω.2.2 f₀) ^ 2 := by
            simp [ind1, heG, Set.indicator_of_mem (Set.mem_Ioi.mpr hf₀L)]
          linarith [ht2_nn f₀]
        · have hf₀_mem : f₀ ∈ Finset.univ.filter (· ≠ e) := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hef⟩
          have hsingle := Finset.single_le_sum (f := fun f : EdgeIdx n ↦ ind2 e f (ω.1, ω.2.1) *
              ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f)))
            (fun f _ ↦ mul_nonneg (hind2_nn e f _)
              (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))) hf₀_mem
          have hf₀_val : ind2 e f₀ (ω.1, ω.2.1) *
              ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f₀)) =
              (edgeCount r ω.1 ω.2.1 : ℝ) * (ω.2.2 e) ^ 2 := by
            simp [ind2, heG, hf₀G, Set.indicator_of_mem (Set.mem_Ioi.mpr hf₀L)]
          linarith [ht1_nn e]
      · rw [ite_eq_right heG]; exact add_nonneg (ht1_nn e) (ht2_nn e)
  have hmono : ∫ ω in (eventWt r L)ᶜ, edgeCountMulSumSq r ω ∂P ≤
      (∫ ω, Ψ₁ ω ∂P) + ∫ ω, Ψ₂ ω ∂P := by
    rw [← integral_indicator (measurableSet_eventWt n r L).compl]
    exact (integral_mono ((integrable_edgeCountMulSumSq hsq).indicator
      (measurableSet_eventWt n r L).compl) (hΨ₁_int.add hΨ₂_int) h_pt).trans_eq
      (integral_add hΨ₁_int hΨ₂_int)
  have hI1 : ∫ ω, Ψ₁ ω ∂P =
      (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂P) * (∫ w in Set.Ioi L, w ^ 2 ∂μW) := by
    dsimp only [Ψ₁]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_t1 e]
    have hterm : ∀ e : EdgeIdx n, ∫ ω : BRGGSample n, ind1 e (ω.1, ω.2.1) *
        (Set.Ioi L).indicator (fun w ↦ w ^ 2) (ω.2.2 e) ∂P =
        (∫ xz, ind1 e xz ∂P_xz) * ∫ w in Set.Ioi L, w ^ 2 ∂μW := fun e ↦ by
      rw [integral_xz_mul_weight n p μX μW (ind1 e)
        (fun W ↦ (Set.Ioi L).indicator (fun w ↦ w ^ 2) (W e)),
        integral_brggW_eval_sq_indicator_gt n μW e L]
    have hsum_eq1 : (∑ e : EdgeIdx n, ∫ xz, ind1 e xz ∂P_xz) =
        ∫ xz, (∑ e : EdgeIdx n, ind1 e xz) ∂P_xz :=
      (MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦
        integrable_indicator_xz_edgeCount (n := n) (r := r) (p := p) (μX := μX)
          (measurableSet_edgeInXZ r e)).symm
    simp_rw [hterm, ← Finset.sum_mul]
    rw [hsum_eq1, integral_edgeCount_pow_eq_xz 2 r p μX μW]
    congr 2; ext xz
    have hrew : ∀ e : EdgeIdx n, ind1 e xz =
        (edgeInXZ r e).indicator (fun _ ↦ (1 : ℝ)) xz * (edgeCount r xz.1 xz.2 : ℝ) :=
      fun e ↦ by by_cases he : xz ∈ edgeInXZ r e <;> simp [ind1, he]
    simp_rw [hrew, ← Finset.sum_mul, sum_edgeInXZ_indicator_eq_edgeCount, sq]
  have hint_xz2 : ∀ e f : EdgeIdx n, Integrable (ind2 e f) P_xz := fun e f ↦
    integrable_indicator_xz_edgeCount ((measurableSet_edgeInXZ r e).inter
      (measurableSet_edgeInXZ r f))
  have hI2 : ∫ ω, Ψ₂ ω ∂P ≤
      (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂P) * ((∫ w, w ^ 2 ∂μW) * ccdf μW L) := by
    dsimp only [Ψ₂]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      fun e _ ↦ MeasureTheory.integrable_finsetSum _ fun f _ ↦ hint_t2 e f]
    have hinner : ∀ e : EdgeIdx n,
        ∫ ω, (∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f (ω.1, ω.2.1) *
          ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f))) ∂P =
          (∫ xz, (∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f xz) ∂P_xz) *
            ((∫ w, w ^ 2 ∂μW) * ccdf μW L) := fun e ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ hint_t2 e f]
      have hterm : ∀ f ∈ Finset.univ.filter (· ≠ e),
          ∫ ω : BRGGSample n, ind2 e f (ω.1, ω.2.1) *
            ((ω.2.2 e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (ω.2.2 f)) ∂P =
            (∫ xz, ind2 e f xz ∂P_xz) * ((∫ w, w ^ 2 ∂μW) * ccdf μW L) := fun f hf ↦ by
        rw [integral_xz_mul_weight n p μX μW (ind2 e f)
          (fun W ↦ (W e) ^ 2 * (Set.Ioi L).indicator (fun _ ↦ (1 : ℝ)) (W f)),
          integral_brggW_eval_sq_mul_indicator_gt μW (Finset.mem_filter.mp hf).2.symm L]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        ← MeasureTheory.integral_finsetSum _ fun f _ ↦ hint_xz2 e f]
    have h_xz_le : ∫ xz, (∑ e : EdgeIdx n, ∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f xz) ∂P_xz ≤
        ∫ xz, (edgeCount r xz.1 xz.2 : ℝ) ^ 3 ∂P_xz := by
      refine integral_mono (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
        MeasureTheory.integrable_finsetSum _ fun f _ ↦ hint_xz2 e f)
        (Integrable.of_bound ((measurable_edgeCount_xz_real n r).pow_const 3).aestronglyMeasurable
          (((n : ℝ) ^ 2) ^ 3) (ae_of_all _ fun xz ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast edgeCount_le_sq r xz.1 xz.2) 3)) fun xz ↦ ?_
      have hsub : (∑ e : EdgeIdx n, ∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f xz) ≤
          ∑ e : EdgeIdx n, ∑ f : EdgeIdx n, ind2 e f xz :=
        Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun f _ _ ↦ hind2_nn e f xz
      have hrew : ∀ e f : EdgeIdx n, ind2 e f xz =
          (edgeInXZ r e).indicator (fun _ ↦ (1 : ℝ)) xz *
            ((edgeInXZ r f).indicator (fun _ ↦ (1 : ℝ)) xz * (edgeCount r xz.1 xz.2 : ℝ)) :=
        fun e f ↦ by
          by_cases he : xz ∈ edgeInXZ r e <;> by_cases hf : xz ∈ edgeInXZ r f <;>
            simp [ind2, he, hf]
      refine hsub.trans_eq ?_
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_edgeInXZ_indicator_eq_edgeCount]
      ring
    have hsum_eq : (∑ e : EdgeIdx n, ∫ xz, (∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f xz) ∂P_xz) =
        ∫ xz, (∑ e : EdgeIdx n, ∑ f ∈ Finset.univ.filter (· ≠ e), ind2 e f xz) ∂P_xz :=
      (MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦
        MeasureTheory.integrable_finsetSum (Finset.univ.filter (· ≠ e)) fun f _ ↦
          hint_xz2 e f).symm
    simp_rw [hinner, ← Finset.sum_mul]
    rw [hsum_eq, integral_edgeCount_pow_eq_xz 3 r p μX μW]
    exact mul_le_mul_of_nonneg_right h_xz_le
      (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (ccdf_nonneg _ _))
  linarith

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

/-- Per-vertex leave-one-out squared-difference integral bound splitting over `eventTot`,
`eventNei`, and `eventWt r L`. -/
theorem integral_sub_tauRemVertex_sq_le {n : ℕ} {r p ε₁ ε₂ L : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hL : 0 < L) (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hmem_wt : MemLp (maxTreeWeight (n := n) r) 2 (brggMeasure n p μX μW))
    (hmem_rem : ∀ u : Fin n, MemLp (tauRemVertex (n := n) r u) 2 (brggMeasure n p μX μW))
    (u : Fin n) :
    let P := brggMeasure n p μX μW
    ∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂P ≤
      64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 +
        (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) *
          (P.real (eventTot r hr0 hr1 ε₁ ε₂ {u})ᶜ +
           P.real (eventTot r hr0 hr1 ε₁ ε₂ ∅)ᶜ + P.real (eventNei r p ε₁ ε₂)ᶜ) +
        (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂P) * (∫ w in Set.Ioi L, w ^ 2 ∂μW) +
        (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂P) * ((∫ w, w ^ 2 ∂μW) * ccdf μW L) := by
  classical
  intro P
  let E_all1 := eventTot r hr0 hr1 ε₁ ε₂ {u} ∩ eventTot r hr0 hr1 ε₁ ε₂ ∅ ∩ eventNei r p ε₁ ε₂
  let E_all1_xz := eventTotXZ (n := n) r hr0 hr1 ε₁ ε₂ {u} ∩
    eventTotXZ (n := n) r hr0 hr1 ε₁ ε₂ ∅ ∩ eventNeiXZ (n := n) r p ε₁ ε₂
  let E_all := E_all1 ∩ eventWt r L
  have hE_all1_xz_m : MeasurableSet E_all1_xz :=
    ((measurableSet_eventTot_xz r hr0 hr1 ε₁ ε₂ {u}).inter
      (measurableSet_eventTot_xz r hr0 hr1 ε₁ ε₂ ∅)).inter
      (measurableSet_eventNei_xz n r p ε₁ ε₂)
  have hE_all1_eq : E_all1 = {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_all1_xz} := by
    ext ω; simp only [E_all1, E_all1_xz, Set.mem_inter_iff, Set.mem_ofPred_eq,
      eventTot_eq_preimage_xz, eventNei_def, eventNeiXZ_def]
  have hE_all1_m : MeasurableSet E_all1 := by
    rw [hE_all1_eq]; exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hE_all1_xz_m
  have hE_all_m : MeasurableSet E_all := hE_all1_m.inter (measurableSet_eventWt n r L)
  have hdiff_L2 : MemLp (fun ω ↦ maxTreeWeight r ω - tauRemVertex r u ω) 2 P :=
    hmem_wt.sub (hmem_rem u)
  have hint_diff : Integrable (fun ω ↦ (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).1 hdiff_L2
  rw [← integral_add_compl hE_all_m hint_diff]
  have h_good : ∫ ω in E_all, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂P ≤
      64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 := by
    have hae : ∀ᵐ ω ∂P.restrict E_all, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ≤
        64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_forall_pos_edgeWeight n p μX μW hpos),
        ae_restrict_mem hE_all_m] with ω hW hω
      exact sq_sub_tauRemVertex_le_of_mem_good hr0 hr1 hL.le hε₁ hε₂
        (fun e ↦ (hW e).le) hω.1.1.1 hω.1.1.2 hω.1.2 hω.2
    have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
    calc
      ∫ ω in E_all, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂P
        ≤ ∫ _ω in E_all, 64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 ∂P :=
          setIntegral_mono_ae_restrict hint_diff.integrableOn (integrable_const _).integrableOn hae
      _ = P.real E_all * (64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2) := by
          simp [Measure.real, smul_eq_mul]
      _ ≤ 1 * (64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = 64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 := one_mul _
  have hΦ_int := integrable_edgeCountMulSumSq (n := n) (r := r) (p := p) (μX := μX) hsq
  have h_bad_le_Φ : ∫ ω in E_allᶜ, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂P ≤
      ∫ ω in E_allᶜ, edgeCountMulSumSq r ω ∂P := by
    refine setIntegral_mono_ae_restrict hint_diff.integrableOn hΦ_int.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (ae_forall_pos_edgeWeight n p μX μW hpos)] with ω hW
    have hW0 : ∀ e, 0 ≤ ω.2.2 e := fun e ↦ (hW e).le
    exact sq_sub_le_edgeCountMulSumSq hW0 (maxTreeWeight_nonneg hW0)
      (maxTreeWeight_le_graphWeight hW0) (tauRemVertex_nonneg hW0) (tauRemVertex_le_graphWeight hW0)
  have h_split_Φ : ∫ ω in E_allᶜ, edgeCountMulSumSq r ω ∂P ≤
      (∫ ω in E_all1ᶜ, edgeCountMulSumSq r ω ∂P) +
        ∫ ω in (eventWt r L)ᶜ, edgeCountMulSumSq r ω ∂P := by
    rw [← integral_indicator hE_all_m.compl, ← integral_indicator hE_all1_m.compl,
      ← integral_indicator (measurableSet_eventWt n r L).compl,
      ← integral_add (hΦ_int.indicator hE_all1_m.compl)
        (hΦ_int.indicator (measurableSet_eventWt n r L).compl)]
    refine integral_mono (hΦ_int.indicator hE_all_m.compl)
      ((hΦ_int.indicator hE_all1_m.compl).add
        (hΦ_int.indicator (measurableSet_eventWt n r L).compl)) fun ω ↦ ?_
    have hnn := edgeCountMulSumSq_nonneg r ω
    by_cases h1 : ω ∈ E_all1 <;> by_cases h2 : ω ∈ eventWt r L <;> simp [E_all, h1, h2, hnn]
  have h_xz_compl := integral_edgeCountMulSumSq_on_xz_compl_le (n := n) (r := r) (p := p)
    (μX := μX) hsq hE_all1_xz_m
  rw [← hE_all1_eq] at h_xz_compl
  have hunion := measureReal_compl_inter_three_le P
    (eventTot r hr0 hr1 ε₁ ε₂ {u}) (eventTot r hr0 hr1 ε₁ ε₂ ∅) (eventNei r p ε₁ ε₂)
  have h_all1_compl : ∫ ω in E_all1ᶜ, edgeCountMulSumSq r ω ∂P ≤
      (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) *
        (P.real (eventTot r hr0 hr1 ε₁ ε₂ {u})ᶜ +
         P.real (eventTot r hr0 hr1 ε₁ ε₂ ∅)ᶜ + P.real (eventNei r p ε₁ ε₂)ᶜ) :=
    h_xz_compl.trans (mul_le_mul_of_nonneg_left hunion
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
  have h_wt_compl := integral_on_eventWt_compl_le (n := n) (r := r) (p := p) (L := L)
    (μX := μX) hsq
  linarith

/-- Consolidated per-vertex variance contribution bound (`I_loc`, `\eqref{i_loc_est_tot}`). -/
theorem vertex_step_per_coord_le {n : ℕ} {r p ε₁ ε₂ L s₁ γ W2 D_ec2 D0_ec2 D_ec3 D0_ec3
    K_tail : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hL : 0 < L) (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    (hn : 2 ≤ n) (hp0 : 0 < p) {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) (hW2_eq : W2 = ∫ w, w ^ 2 ∂μW)
    (hmem_wt : MemLp (maxTreeWeight (n := n) r) 2 (brggMeasure n p μX μW))
    (hmem_v : ∀ u : Fin n, MemLp (tauRemVertex (n := n) r u) 2 (brggMeasure n p μX μW))
    (hD_ec2 : 0 ≤ D_ec2)
    (hec2_u : ∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂(brggMeasure n p μX μW) ≤
      D_ec2 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 +
        (n : ℝ) ^ 4 * Real.exp (-D0_ec2 * (n : ℝ) * r ^ 2 * p))
    (hec3_u : ∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂(brggMeasure n p μX μW) ≤
      D_ec3 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 +
        (n : ℝ) ^ 6 * Real.exp (-D0_ec3 * (n : ℝ) * r ^ 2 * p))
    (hIoi_tail : ∫ w in Set.Ioi L, w ^ 2 ∂μW ≤ K_tail * (ccdf μW L) ^ (1 - 2 / s₁))
    (hexp2 : Real.exp (-D0_ec2 * (n : ℝ) * r ^ 2 * p) ≤ Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p))
    (hexp3 : Real.exp (-D0_ec3 * (n : ℝ) * r ^ 2 * p) ≤ Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p))
    (h64 : 64 * ε₂ ^ 2 ≤ γ) (h_ec2_c : D_ec2 * K_tail ≤ γ) (h_ec3_c : D_ec3 * W2 ≤ γ)
    (h5W : 5 * W2 ≤ γ) {u : Fin n}
    (hexp_all : (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ {u})ᶜ +
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ ∅)ᶜ +
      (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      3 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) :
    ∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂(brggMeasure n p μX μW) ≤
      γ * (((n : ℝ) * r ^ 2 * p) ^ 2 *
          (L ^ 2 + (n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L +
            (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) +
        (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by
  have hbase := integral_sub_tauRemVertex_sq_le hr0 hr1 hL hε₁ hε₂ hpos hsq hmem_wt hmem_v u
  rw [← hW2_eq] at hbase
  have hW2_nn : 0 ≤ W2 := hW2_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hIoi_W2 : ∫ w in Set.Ioi L, w ^ 2 ∂μW ≤ W2 :=
    hW2_eq ▸ setIntegral_le_integral hsq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hIoi_nn : 0 ≤ ∫ w in Set.Ioi L, w ^ 2 ∂μW :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4_le_n6 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_compl_term : (n : ℝ) ^ 4 * W2 *
      ((brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ {u})ᶜ +
       (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ ∅)ᶜ +
       (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ) ≤
      3 * W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by
    calc
      (n : ℝ) ^ 4 * W2 * _ ≤ (n : ℝ) ^ 6 * W2 * (3 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn4_le_n6 hW2_nn) hexp_all
            (by positivity) (by positivity)
      _ = 3 * W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by ring
  have h_ec2_term : (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂(brggMeasure n p μX μW)) *
      (∫ w in Set.Ioi L, w ^ 2 ∂μW) ≤
      (D_ec2 * K_tail) * (((n : ℝ) * r ^ 2 * p) ^ 2 * (n : ℝ) ^ 2 *
        (ccdf μW L) ^ (1 - 2 / s₁)) +
        W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by
    have hmul := mul_le_mul_of_nonneg_right hec2_u hIoi_nn
    have h1 : D_ec2 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 * (∫ w in Set.Ioi L, w ^ 2 ∂μW) ≤
        (D_ec2 * K_tail) * (((n : ℝ) * r ^ 2 * p) ^ 2 * (n : ℝ) ^ 2 *
          (ccdf μW L) ^ (1 - 2 / s₁)) :=
      (mul_le_mul_of_nonneg_left hIoi_tail (by positivity)).trans_eq (by ring)
    have h2 : (n : ℝ) ^ 4 * Real.exp (-D0_ec2 * (n : ℝ) * r ^ 2 * p) *
          (∫ w in Set.Ioi L, w ^ 2 ∂μW) ≤
        W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) :=
      (mul_le_mul (mul_le_mul hn4_le_n6 hexp2 (Real.exp_nonneg _) (by positivity))
        hIoi_W2 hIoi_nn (by positivity)).trans_eq (by ring)
    linarith only [hmul, h1, h2]
  have h_ec3_term : (∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂(brggMeasure n p μX μW)) *
      (W2 * ccdf μW L) ≤
      (D_ec3 * W2) * (((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L)) +
        W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) := by
    have hmul := mul_le_mul_of_nonneg_right hec3_u (mul_nonneg hW2_nn (ccdf_nonneg μW L))
    have h1 : D_ec3 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 * (W2 * ccdf μW L) =
        (D_ec3 * W2) * (((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L)) := by
      ring
    have h2 : (n : ℝ) ^ 6 * Real.exp (-D0_ec3 * (n : ℝ) * r ^ 2 * p) * (W2 * ccdf μW L) ≤
        W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp3 (by positivity))
        (mul_le_mul_of_nonneg_left (ccdf_le_one μW L) hW2_nn)
        (mul_nonneg hW2_nn (ccdf_nonneg μW L)) (by positivity)).trans_eq (by ring)
    linarith only [hmul, h1, h2]
  have hcc_nn : 0 ≤ (ccdf μW L) ^ (1 - 2 / s₁) := Real.rpow_nonneg (ccdf_nonneg _ _) _
  have h1 : 64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 ≤
      γ * (((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2) := by
    rw [show 64 * ε₂ ^ 2 * ((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2 =
      (64 * ε₂ ^ 2) * (((n : ℝ) * r ^ 2 * p) ^ 2 * L ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right h64 (by positivity)
  have h2 : (D_ec2 * K_tail) * (((n : ℝ) * r ^ 2 * p) ^ 2 * (n : ℝ) ^ 2 *
        (ccdf μW L) ^ (1 - 2 / s₁)) ≤
      γ * (((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁))) := by
    rw [show ((n : ℝ) * r ^ 2 * p) ^ 2 * (n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁) =
      ((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 2 * (ccdf μW L) ^ (1 - 2 / s₁)) by ring]
    exact mul_le_mul_of_nonneg_right h_ec2_c (by positivity)
  have h3 : (D_ec3 * W2) * (((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L)) ≤
      γ * (((n : ℝ) * r ^ 2 * p) ^ 2 * ((n : ℝ) ^ 4 * r ^ 2 * p * ccdf μW L)) :=
    mul_le_mul_of_nonneg_right h_ec3_c
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (ccdf_nonneg _ _)))
  have h4 : 5 * W2 * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) ≤
      γ * ((n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r ^ 2 * p)) :=
    mul_le_mul_of_nonneg_right h5W (by positivity)
  linarith only [hbase, h_compl_term, h_ec2_term, h_ec3_term, h1, h2, h3, h4]

end VertexDeletionStep

end Papers.arxiv_2608_08529

end

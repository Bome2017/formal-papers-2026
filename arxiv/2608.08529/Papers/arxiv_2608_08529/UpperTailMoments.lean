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

public import Papers.arxiv_2608_08529.DegreeConcentration

import Mathlib.Analysis.PSeries

/-!
# Edge Splitting, Quantile Thresholds, and Dyadic Tail Moment Bounds

This module formalizes the deterministic edge-splitting and dyadic-binning bounds
(`\eqref{tau_later}`), the uniform quantile threshold lemma handling both bounded-support and
unbounded-tail edge-weight distributions, dyadic ray moment bounds (`s > 2`), and the
squared-weight tree majorant bound (`integral_tree_sq_sum_le`) from Section 2 of Ghurumuruhan
Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.badEdgeCount`, `Papers.arxiv_2608_08529.heavyEdgeCount`,
  `Papers.arxiv_2608_08529.measurable_badEdgeCount`,
  `Papers.arxiv_2608_08529.measurable_heavyEdgeCount`,
  `Papers.arxiv_2608_08529.sum_tree_sq_le_four_mul_add_sum_heavy`,
  `Papers.arxiv_2608_08529.maxTreeWeight_le_two_mul_add_sum_heavy`,
  `Papers.arxiv_2608_08529.maxTreeWeight_le_binned_sum`: edge-splitting and dyadic-binning
  bounds (`\eqref{tau_later}`).
* `Papers.arxiv_2608_08529.exists_quantile_threshold`,
  `Papers.arxiv_2608_08529.setIntegral_Ici_id_le_of_tail_bound`,
  `Papers.arxiv_2608_08529.setIntegral_Ici_sq_le_of_tail_bound`,
  `Papers.arxiv_2608_08529.exists_const_integral_sq_le_mul_weightQuantile_sq`,
  `Papers.arxiv_2608_08529.integral_edge_sq_le_const_mul_weightQuantile_sq`: quantile threshold
  and dyadic ray moment bounds for `s > 2`.
* `Papers.arxiv_2608_08529.integral_tree_sq_sum_le`: squared-weight expectation majorant bound
  for `s > 2`.

## Source correspondence

* Section 2 proof of Theorem 1(b) (`\eqref{tau_later}`, tail quantile bounds):
  `badEdgeCount`, `heavyEdgeCount`, `maxTreeWeight_le_binned_sum`, `exists_quantile_threshold`,
  `setIntegral_Ici_id_le_of_tail_bound`.
* Section 2 proof of Theorem 2 (`I_{wt}` squared-weight majorant):
  `sum_tree_sq_le_four_mul_add_sum_heavy`, `integral_edge_sq_le_const_mul_weightQuantile_sq`,
  `integral_tree_sq_sum_le`.

## Formalization Notes

* In the proof of Theorem 1(b), the source text assumes `H(2) / 2 ≤ 2 * H(n * r^2 * p)` and
  `2 * x_0 ≤ H(n * r^2 * p)` without checking compactly supported weight laws whose support ends
  at or below `2 * x_0`; `exists_quantile_threshold` handles both bounded-support (`ccdf = 0` at
  `2 * x_0`) and unbounded-tail weight laws uniformly via `Z_0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Deterministic Edge-Splitting and Binning -/

section EdgeSplitting

/-- Number of `j`-bad edges in `brggGraph r ω.1 ω.2.1` whose weight lies in
`[2 * j * y, 2 * (j + 1) * y)`. -/
@[expose] noncomputable def badEdgeCount {n : ℕ} (r y : ℝ) (j : ℕ) (ω : BRGGSample n) : ℕ :=
  let _ := Classical.decPred fun e : EdgeIdx n ↦
    e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
      2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y
  (Finset.univ.filter fun e : EdgeIdx n ↦
    e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
      2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y).card

/-- Definitional unfolding of `badEdgeCount`. -/
theorem badEdgeCount_def {n : ℕ} (r y : ℝ) (j : ℕ) (ω : BRGGSample n) :
    badEdgeCount r y j ω =
      let _ := Classical.decPred fun e : EdgeIdx n ↦
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
          2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y
      (Finset.univ.filter fun e : EdgeIdx n ↦
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
          2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y).card :=
  rfl

/-- Number of heavy edges in `brggGraph r ω.1 ω.2.1` with weight at least `thresh`. -/
@[expose] noncomputable def heavyEdgeCount {n : ℕ} (r thresh : ℝ) (ω : BRGGSample n) : ℕ :=
  let _ := Classical.decPred fun e : EdgeIdx n ↦
    e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e
  (Finset.univ.filter fun e : EdgeIdx n ↦
    e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e).card

/-- Definitional unfolding of `heavyEdgeCount`. -/
theorem heavyEdgeCount_def {n : ℕ} (r thresh : ℝ) (ω : BRGGSample n) :
    heavyEdgeCount r thresh ω =
      let _ := Classical.decPred fun e : EdgeIdx n ↦
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e
      (Finset.univ.filter fun e : EdgeIdx n ↦
        e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e).card :=
  rfl

lemma measurableSet_mem_brggGraph_edgeSet_xz {n : ℕ} (r : ℝ) (e : EdgeIdx n) :
    MeasurableSet {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet} :=
  measurable_brggGraph n r (t := {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet}) trivial

lemma measurableSet_mem_brggGraph_edgeSet {n : ℕ} (r : ℝ) (e : EdgeIdx n) :
    MeasurableSet {ω : BRGGSample n | e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet} :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurableSet_mem_brggGraph_edgeSet_xz r e)

/-- `badEdgeCount r y j` is measurable on `BRGGSample n`. -/
theorem measurable_badEdgeCount (n : ℕ) (r y : ℝ) (j : ℕ) :
    Measurable (badEdgeCount (n := n) r y j) := by
  classical
  have heq : badEdgeCount (n := n) r y j = fun ω : BRGGSample n ↦
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
            2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y then
          (1 : ℕ)
        else 0 := by
    ext ω
    rw [badEdgeCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hm : MeasurableSet {ω : BRGGSample n |
      e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
        2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y} :=
    (measurableSet_mem_brggGraph_edgeSet r e).inter
      ((measurableSet_le measurable_const hw).inter (measurableSet_lt hw measurable_const))
  exact Measurable.ite hm measurable_const measurable_const

/-- `heavyEdgeCount r thresh` is measurable on `BRGGSample n`. -/
theorem measurable_heavyEdgeCount (n : ℕ) (r thresh : ℝ) :
    Measurable (heavyEdgeCount (n := n) r thresh) := by
  classical
  have heq : heavyEdgeCount (n := n) r thresh = fun ω : BRGGSample n ↦
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e then (1 : ℕ) else 0 := by
    ext ω
    rw [heavyEdgeCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hm : MeasurableSet {ω : BRGGSample n |
      e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ thresh ≤ ω.2.2 e} :=
    (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_le measurable_const hw)
  exact Measurable.ite hm measurable_const measurable_const

section ClassicalEdgeSplitting

private lemma sum_ite_edgeSet_le_of_le_of_card_le {n : ℕ} {H G : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    (hcard : (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ H.edgeSet).card ≤ n)
    {f W : EdgeIdx n → ℝ} (hf : ∀ e, 0 ≤ f e) {thresh bound : ℝ} (hbound0 : 0 ≤ bound)
    (hf_le : ∀ e, W e < thresh → f e ≤ bound) :
    ∑ e : EdgeIdx n, (if e.1 ∈ H.edgeSet then f e else 0) ≤
      (n : ℝ) * bound +
        ∑ e : EdgeIdx n, if e.1 ∈ G.edgeSet ∧ thresh ≤ W e then f e else 0 := by
  classical
  have hsplit : ∑ e : EdgeIdx n, (if e.1 ∈ H.edgeSet then f e else 0) =
      (∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet ∧ W e < thresh then f e else 0) +
        (∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet ∧ thresh ≤ W e then f e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hH : e.1 ∈ H.edgeSet
    · by_cases hW : W e < thresh
      · simp [hH, hW, not_le.mpr hW]
      · have hle : thresh ≤ W e := not_lt.mp hW
        simp [hH, hW, hle]
    · simp [hH]
  have h1 : (∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet ∧ W e < thresh then f e else 0) ≤
      (n : ℝ) * bound := by
    calc
      (∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet ∧ W e < thresh then f e else 0)
        ≤ ∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet then bound else 0 := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            by_cases hH : e.1 ∈ H.edgeSet
            · by_cases hW : W e < thresh
              · simp [hH, hW, hf_le e hW]
              · simp [hH, hW, hbound0]
            · simp [hH]
      _ = ((Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ H.edgeSet).card : ℝ) * bound := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * bound :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hbound0
  have h2 : (∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet ∧ thresh ≤ W e then f e else 0) ≤
      ∑ e : EdgeIdx n, if e.1 ∈ G.edgeSet ∧ thresh ≤ W e then f e else 0 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hH : e.1 ∈ H.edgeSet
    · have hG : e.1 ∈ G.edgeSet := edgeSet_mono hHG hH
      by_cases hW : thresh ≤ W e <;> simp [hH, hG, hW]
    · by_cases hW : thresh ≤ W e <;> by_cases hG : e.1 ∈ G.edgeSet <;>
        simp [hH, hG, hW, hf e]
  linarith

private lemma card_filter_edgeIdx_le_of_isTree {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ T.edgeSet).card ≤ n := by
  classical
  have hbij :
      (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ T.edgeSet).card ≤ T.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun e he ↦ T.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have htree := hT.card_edgeFinset
  rw [Fintype.card_fin] at htree
  omega

/-- Unconditional edge-splitting bound for the squared edge weights of any spanning tree
`T ≤ brggGraph r ω.1 ω.2.1`. -/
theorem sum_tree_sq_le_four_mul_add_sum_heavy {n : ℕ} {r y : ℝ} {ω : BRGGSample n}
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hTG : T ≤ brggGraph r ω.1 ω.2.1)
    (hW : ∀ e, 0 ≤ ω.2.2 e) (hy : 0 ≤ y) :
    (let _ := Classical.decRel T.Adj
     ∑ e : EdgeIdx n, (if e.1 ∈ T.edgeSet then (ω.2.2 e) ^ 2 else 0)) ≤
      4 * (n : ℝ) * y ^ 2 +
        (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
         ∑ e : EdgeIdx n,
           if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2
           else 0) := by
  classical
  let _ := Classical.decRel T.Adj
  let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
  have h := sum_ite_edgeSet_le_of_le_of_card_le hTG (card_filter_edgeIdx_le_of_isTree hT)
    (fun e ↦ sq_nonneg (ω.2.2 e)) (thresh := 2 * y) (bound := 4 * y ^ 2) (by positivity)
    fun e hlt ↦ by
      have habs : |ω.2.2 e| ≤ |2 * y| := by
        rw [abs_of_nonneg (hW e), abs_of_nonneg (mul_nonneg zero_le_two hy)]
        exact hlt.le
      have hsq : (ω.2.2 e) ^ 2 ≤ (2 * y) ^ 2 := sq_le_sq.mpr habs
      linarith [show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
  have hmul : (n : ℝ) * (4 * y ^ 2) = 4 * (n : ℝ) * y ^ 2 := by ring
  linarith [h]

/-- Unconditional edge-splitting bound for `maxTreeWeight r ω`. -/
theorem maxTreeWeight_le_two_mul_add_sum_heavy {n : ℕ} {r y : ℝ} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) (hy : 0 ≤ y) :
    maxTreeWeight r ω ≤
      2 * (n : ℝ) * y +
        (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
         ∑ e : EdgeIdx n,
           if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then ω.2.2 e else 0) := by
  classical
  let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
  by_cases hn : n ≤ 1
  · have h0 : maxTreeWeight r ω = 0 := by
      rw [maxTreeWeight_def]
      exact maxSpanningTreeWeight_eq_zero_of_subsingleton _ _ (by simpa using hn)
    have hsum_nn : 0 ≤ ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then ω.2.2 e else 0 :=
      Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hW e; exact le_rfl]
    have h2ny : 0 ≤ 2 * (n : ℝ) * y := by positivity
    linarith
  · have hn1 : 1 < n := not_le.mp hn
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let G := brggGraph r ω.1 ω.2.1
    obtain ⟨C₀, hC₀⟩ := exists_isLargestComponent G
    obtain ⟨T₀, hT₀G, hT₀⟩ := C₀.connected_toSimpleGraph.exists_isTree_le
    let S : Set ℝ := {x : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
      isLargestComponent G C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
        x = graphWeight (T.map (Function.Embedding.subtype _)) (edgeWeight ω.2.2)}
    have hS_ne : S.Nonempty :=
      ⟨graphWeight (T₀.map (Function.Embedding.subtype _)) (edgeWeight ω.2.2),
        C₀, T₀, hC₀, hT₀, hT₀G, rfl⟩
    rw [maxTreeWeight_def, maxSpanningTreeWeight_def]
    refine csSup_le hS_ne ?_
    rintro x ⟨C, T, _, hT, hTG, rfl⟩
    let H := T.map (Function.Embedding.subtype _)
    have hHG : H ≤ G := map_le_iff_le_comap.mpr hTG
    have hgw : graphWeight H (edgeWeight ω.2.2) =
        ∑ e : EdgeIdx n, if e.1 ∈ H.edgeSet then ω.2.2 e else 0 := by
      rw [graphWeight_eq_sum_edgeFinset]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (e : EdgeIdx n) _ ↦ e.1)
        (fun e he ↦ H.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ?_)
        (fun e _ ↦ (edgeWeight_coe ω.2.2 e).symm)
      have heH : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
      exact ⟨⟨e, H.not_isDiag_of_mem_edgeSet heH⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heH⟩, rfl⟩
    have hcard_H : (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ H.edgeSet).card ≤ n := by
      have hcard_sub : (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ H.edgeSet).card ≤
          (T.edgeFinset.image (Sym2.map Subtype.val)).card := by
        refine Finset.card_le_card_of_injOn (fun e ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
        intro e he
        have heH : e.1 ∈ H.edgeSet := (Finset.mem_filter.mp he).2
        induction he_val : e.1 using Sym2.ind with | _ a b =>
        have hadj : H.Adj a b := by
          rw [← mem_edgeSet, ← he_val]
          exact heH
        obtain ⟨a', b', hab', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ?_
        exact ⟨s(a', b'), T.mem_edgeFinset.mpr hab',
          (Sym2.map_mk Subtype.val a' b').trans he_val.symm⟩
      have himg := Finset.card_image_le (s := T.edgeFinset) (f := Sym2.map Subtype.val)
      have htree := hT.card_edgeFinset
      have hle_n : Fintype.card C.supp ≤ n :=
        (Fintype.card_le_of_injective (Subtype.val : C.supp → Fin n)
          Subtype.coe_injective).trans_eq (Fintype.card_fin n)
      omega
    let _ := Classical.decRel H.Adj
    have hsplit := sum_ite_edgeSet_le_of_le_of_card_le hHG (by convert hcard_H) hW
      (thresh := 2 * y) (bound := 2 * y) (by positivity) fun _ hlt ↦ hlt.le
    rw [hgw]
    refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_) (hsplit.trans_eq ?_)
    · by_cases h : e.1 ∈ H.edgeSet <;> simp [h]
    · rw [show (n : ℝ) * (2 * y) = 2 * (n : ℝ) * y by ring]

end ClassicalEdgeSplitting

/-- Deterministic binned upper bound (`\eqref{tau_later}`): when all weights are nonnegative and
every open edge of `brggGraph r ω.1 ω.2.1` has weight at most `2 * z`, `maxTreeWeight r ω` is
bounded by `2 * n * y`, the weighted `badEdgeCount` sum for `1 ≤ j ≤ w_cut`, and `2 * z` times
`heavyEdgeCount` above `2 * (w_cut + 1) * y`. -/
theorem maxTreeWeight_le_binned_sum {n : ℕ} {r y z : ℝ} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) (hy : 0 ≤ y)
    (hz : ∀ e : EdgeIdx n, e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet → ω.2.2 e ≤ 2 * z)
    (w_cut : ℕ) :
    maxTreeWeight r ω ≤
      2 * (n : ℝ) * y +
        4 * y * ∑ j ∈ Finset.Icc 1 w_cut, (j : ℝ) * (badEdgeCount r y j ω : ℝ) +
          2 * z * (heavyEdgeCount r (2 * ((w_cut : ℝ) + 1) * y) ω : ℝ) := by
  classical
  have hsplit := maxTreeWeight_le_two_mul_add_sum_heavy (r := r) (y := y) hW hy
  let G := brggGraph r ω.1 ω.2.1
  have hbad_rew :
      4 * y * ∑ j ∈ Finset.Icc 1 w_cut, (j : ℝ) * (badEdgeCount r y j ω : ℝ) =
        ∑ e : EdgeIdx n, ∑ j ∈ Finset.Icc 1 w_cut,
          if e.1 ∈ G.edgeSet ∧ 2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y
          then 4 * (j : ℝ) * y else 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 w_cut,
        4 * y * ((j : ℝ) * (badEdgeCount r y j ω : ℝ)) =
          ∑ e : EdgeIdx n,
            if e.1 ∈ G.edgeSet ∧ 2 * (j : ℝ) * y ≤ ω.2.2 e ∧
                ω.2.2 e < 2 * ((j : ℝ) + 1) * y
            then 4 * (j : ℝ) * y else 0 := by
      intro j _
      rw [badEdgeCount_def, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hcond : e.1 ∈ G.edgeSet ∧ 2 * (j : ℝ) * y ≤ ω.2.2 e ∧
          ω.2.2 e < 2 * ((j : ℝ) + 1) * y
      · simp [G, hcond]; ring
      · simp [G, hcond]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hheavy_rew :
      2 * z * (heavyEdgeCount r (2 * ((w_cut : ℝ) + 1) * y) ω : ℝ) =
        ∑ e : EdgeIdx n,
          if e.1 ∈ G.edgeSet ∧ 2 * ((w_cut : ℝ) + 1) * y ≤ ω.2.2 e then 2 * z else 0 := by
    rw [heavyEdgeCount_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hcond : e.1 ∈ G.edgeSet ∧ 2 * ((w_cut : ℝ) + 1) * y ≤ ω.2.2 e
    · simp [G, hcond]
    · simp [G, hcond]
  have hsum_le :
      (∑ e : EdgeIdx n, if e.1 ∈ G.edgeSet ∧ 2 * y ≤ ω.2.2 e then ω.2.2 e else 0) ≤
        4 * y * ∑ j ∈ Finset.Icc 1 w_cut, (j : ℝ) * (badEdgeCount r y j ω : ℝ) +
          2 * z * (heavyEdgeCount r (2 * ((w_cut : ℝ) + 1) * y) ω : ℝ) := by
    rw [hbad_rew, hheavy_rew, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hbin_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 w_cut,
        if e.1 ∈ G.edgeSet ∧ 2 * (j : ℝ) * y ≤ ω.2.2 e ∧ ω.2.2 e < 2 * ((j : ℝ) + 1) * y
        then 4 * (j : ℝ) * y else 0 :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    have hheavy_nn : 0 ≤ if e.1 ∈ G.edgeSet ∧ 2 * ((w_cut : ℝ) + 1) * y ≤ ω.2.2 e
        then 2 * z else 0 := by
      split_ifs with hcond
      · exact (hW e).trans (hz e hcond.1)
      · exact le_rfl
    by_cases hcond : e.1 ∈ G.edgeSet ∧ 2 * y ≤ ω.2.2 e
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hcond).elim)]
      by_cases hcut : 2 * ((w_cut : ℝ) + 1) * y ≤ ω.2.2 e
      · have hhz : (if e.1 ∈ G.edgeSet ∧ 2 * ((w_cut : ℝ) + 1) * y ≤ ω.2.2 e
            then 2 * z else 0) = 2 * z :=
          ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hcond.1, hcut⟩).elim)
        rw [hhz]
        linarith [hz e hcond.1]
      · push Not at hcut
        have hy_pos : 0 < y := by
          by_contra hy0
          have hy_eq : y = 0 := le_antisymm (not_lt.mp hy0) hy
          rw [hy_eq, mul_zero] at hcut
          linarith [hW e]
        let j₀ : ℕ := Nat.floor (ω.2.2 e / (2 * y))
        have hj₀_ge1 : 1 ≤ j₀ := by
          refine Nat.le_floor ?_
          rw [Nat.cast_one, one_le_div (by positivity)]
          exact hcond.2
        have hj₀_le : j₀ ≤ w_cut := by
          have hlt : Nat.floor (ω.2.2 e / (2 * y)) < w_cut + 1 := by
            rw [Nat.floor_lt (div_nonneg (hW e) (by positivity))]
            rw [div_lt_iff₀ (by positivity)]
            push_cast
            linarith
          omega
        have hj₀_mem : j₀ ∈ Finset.Icc 1 w_cut := Finset.mem_Icc.mpr ⟨hj₀_ge1, hj₀_le⟩
        have hj₀_lo : 2 * (j₀ : ℝ) * y ≤ ω.2.2 e := by
          have hfl : (j₀ : ℝ) ≤ ω.2.2 e / (2 * y) :=
            Nat.floor_le (div_nonneg (hW e) (by positivity))
          rw [le_div_iff₀ (by positivity)] at hfl
          linarith
        have hj₀_hi : ω.2.2 e < 2 * ((j₀ : ℝ) + 1) * y := by
          have hfl : ω.2.2 e / (2 * y) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ (by positivity)] at hfl
          linarith
        have hj₀_term : ω.2.2 e ≤
            if e.1 ∈ G.edgeSet ∧ 2 * (j₀ : ℝ) * y ≤ ω.2.2 e ∧
                ω.2.2 e < 2 * ((j₀ : ℝ) + 1) * y
            then 4 * (j₀ : ℝ) * y else 0 := by
          rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hcond.1, hj₀_lo, hj₀_hi⟩).elim)]
          have hj1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀_ge1
          nlinarith
        have hsingle := Finset.single_le_sum
          (f := fun j : ℕ ↦ if e.1 ∈ G.edgeSet ∧ 2 * (j : ℝ) * y ≤ ω.2.2 e ∧
              ω.2.2 e < 2 * ((j : ℝ) + 1) * y then 4 * (j : ℝ) * y else 0)
          (fun j _ ↦ by split_ifs <;> positivity) hj₀_mem
        linarith
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (hcond hc).elim)]
      linarith
  linarith

end EdgeSplitting

/-! ### 2. Quantile Threshold Lemma and Dyadic Tail Moment Bounds -/

section QuantileAndTailMoments

/-- Uniform quantile threshold lemma: for any `(C, x₀, s)`-tail-regular probability measure `μW`
supported on `(0, ∞)`, there exists `Z₀ ≥ 2` such that for all `z ≥ Z₀` and all `j ≥ 1`:
1. `μW.real (Set.Ici (2 * j * weightQuantile μW z)) ≤ C / (j ^ s * z)`;
2. for `z ≤ ζ ≤ u * z` (`u ≥ 1`),
   `weightQuantile μW ζ ≤ (3 / 2) * ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) * weightQuantile μW z`.
Works uniformly both when `ccdf μW (2 * x₀) = 0` (bounded support) and when `0 < ccdf μW (2 * x₀)`.
-/
theorem exists_quantile_threshold {C x₀ s : ℝ} (hC : 0 < C) (hx₀ : 0 < x₀) (hs : 0 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ Z₀ ≥ (2 : ℝ), ∀ {z : ℝ}, Z₀ ≤ z →
      (∀ j : ℕ, 1 ≤ j →
        μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW z)) ≤ C / ((j : ℝ) ^ s * z)) ∧
      (∀ {ζ : ℝ}, z ≤ ζ → ∀ {u : ℝ}, 1 ≤ u → ζ ≤ u * z →
        weightQuantile μW ζ ≤ (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) *
          weightQuantile μW z) := by
  by_cases hccdf0 : ccdf μW (2 * x₀) = 0
  · let S_pos : Set ℝ := {x : ℝ | 0 < ccdf μW x}
    let δ : ℝ := weightQuantile μW 2 / 2
    have hδ_pos : 0 < δ := half_pos (weightQuantile_pos_of_one_lt μW hpos one_lt_two)
    have hδ_mem : δ ∈ S_pos := by
      have hinv := inv_le_ccdf_half_weightQuantile μW hpos one_lt_two
      exact lt_of_lt_of_le (by norm_num) hinv
    have hS_ne : S_pos.Nonempty := ⟨δ, hδ_mem⟩
    have hS_bdd : BddAbove S_pos := by
      refine ⟨2 * x₀, fun x hx ↦ le_of_not_gt fun hgt ↦ ?_⟩
      have hle := (ccdf_antitone μW hgt.le).trans_eq hccdf0
      exact hx.not_ge hle
    let M_w : ℝ := sSup S_pos
    have hMw_pos : 0 < M_w := hδ_pos.trans_le (le_csSup hS_bdd hδ_mem)
    have hMw_le : M_w ≤ 2 * x₀ := csSup_le hS_ne fun x hx ↦ le_of_not_gt fun hgt ↦
      hx.not_ge ((ccdf_antitone μW hgt.le).trans_eq hccdf0)
    obtain ⟨x_lo, hx_lo_mem, hx_lo_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (show (2 / 3 : ℝ) * M_w < M_w by linarith)
    have hccdf_lo_pos : 0 < ccdf μW ((2 / 3 : ℝ) * M_w) :=
      hx_lo_mem.trans_le (ccdf_antitone μW hx_lo_gt.le)
    let Z₀ : ℝ := (ccdf μW ((2 / 3 : ℝ) * M_w))⁻¹ + 2
    have hZ₀_ge2 : (2 : ℝ) ≤ Z₀ := by
      have hinv_pos : 0 < (ccdf μW ((2 / 3 : ℝ) * M_w))⁻¹ := inv_pos.mpr hccdf_lo_pos
      dsimp [Z₀]
      linarith
    refine ⟨Z₀, hZ₀_ge2, ?_⟩
    intro z hz
    have hz_pos : 0 < z := by linarith
    have hz_gt : (ccdf μW ((2 / 3 : ℝ) * M_w))⁻¹ < z := by dsimp [Z₀] at hz; linarith
    have hinv_lt : z⁻¹ < ccdf μW ((2 / 3 : ℝ) * M_w) :=
      (inv_lt_comm₀ hz_pos hccdf_lo_pos).mpr hz_gt
    have hy_ge : (2 / 3 : ℝ) * M_w ≤ weightQuantile μW z := by
      have hmem : (2 / 3 : ℝ) * M_w ∈ {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} :=
        ⟨by positivity, hinv_lt.le⟩
      have hbdd : BddAbove {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} := by
        refine ⟨2 * x₀, fun x hx ↦ ?_⟩
        exact (le_csSup hS_bdd (lt_of_lt_of_le (inv_pos.mpr hz_pos) hx.2)).trans hMw_le
      rw [weightQuantile_def]
      exact le_csSup hbdd hmem
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have h2jy_gt : M_w < 2 * (j : ℝ) * weightQuantile μW z := by
        have h1 : M_w < (4 / 3 : ℝ) * M_w := by linarith
        have h2 : (4 / 3 : ℝ) * M_w ≤ 2 * weightQuantile μW z := by linarith
        have h3 : 2 * weightQuantile μW z ≤ 2 * (j : ℝ) * weightQuantile μW z := by
          nlinarith [weightQuantile_nonneg μW z]
        linarith
      let m : ℝ := (M_w + 2 * (j : ℝ) * weightQuantile μW z) / 2
      have hMm : M_w < m := by dsimp [m]; linarith
      have hm_lt : m < 2 * (j : ℝ) * weightQuantile μW z := by dsimp [m]; linarith
      have hccdf_m0 : ccdf μW m ≤ 0 := by
        by_contra hpos_m
        push Not at hpos_m
        exact (le_csSup hS_bdd hpos_m).not_gt hMm
      have hIci0 : μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW z)) ≤ 0 :=
        (measureReal_Ici_le_ccdf_of_lt μW hm_lt).trans hccdf_m0
      exact hIci0.trans (by positivity)
    · intro ζ hζ u hu _
      have hζ_pos : 0 < ζ := hz_pos.trans_le hζ
      have hq_le_Mw : weightQuantile μW ζ ≤ M_w := by
        rw [weightQuantile_def]
        by_cases hne : {x : ℝ | 0 < x ∧ ζ⁻¹ ≤ ccdf μW x}.Nonempty
        · refine csSup_le hne fun x hx ↦ le_csSup hS_bdd ?_
          exact lt_of_lt_of_le (inv_pos.mpr hζ_pos) hx.2
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
          exact hMw_pos.le
      have hC1 : (1 : ℝ) ≤ (C + 1) ^ (1 / s) + 1 := by
        have : 0 ≤ (C + 1) ^ (1 / s) := by positivity
        linarith
      have hu1 : (1 : ℝ) ≤ u ^ (1 / s) := Real.one_le_rpow hu (one_div_pos.mpr hs).le
      have hcoef : (1 : ℝ) ≤ ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) := by nlinarith
      have hy_nn : 0 ≤ weightQuantile μW z := weightQuantile_nonneg μW z
      calc
        weightQuantile μW ζ ≤ M_w := hq_le_Mw
        _ ≤ (3 / 2 : ℝ) * weightQuantile μW z := by linarith
        _ ≤ (3 / 2 : ℝ) * (((C + 1) ^ (1 / s) + 1) * u ^ (1 / s)) * weightQuantile μW z := by
            nlinarith
        _ = (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) * weightQuantile μW z := by ring
  · have hccdf_pos : 0 < ccdf μW (2 * x₀) :=
      lt_of_le_of_ne (ccdf_nonneg _ _) (Ne.symm hccdf0)
    let Z₀ : ℝ := max 2 ((ccdf μW (2 * x₀))⁻¹ + 1)
    refine ⟨Z₀, le_max_left _ _, ?_⟩
    intro z hz
    have hz_ge2 : (2 : ℝ) ≤ z := (le_max_left _ _).trans hz
    have hz_pos : 0 < z := by linarith
    have hz_gt : (ccdf μW (2 * x₀))⁻¹ < z := by
      have := (le_max_right (2 : ℝ) ((ccdf μW (2 * x₀))⁻¹ + 1)).trans hz
      linarith
    have hinv_lt : z⁻¹ < ccdf μW (2 * x₀) := (inv_lt_comm₀ hz_pos hccdf_pos).mpr hz_gt
    have h2x0_le : 2 * x₀ ≤ weightQuantile μW z := by
      have hmem : 2 * x₀ ∈ {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} := ⟨by positivity, hinv_lt.le⟩
      have hbdd : BddAbove {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((tendsto_ccdf_atTop μW).eventually (eventually_lt_nhds (inv_pos.mpr hz_pos)))
        exact ⟨M, fun x hx ↦ le_of_not_gt fun hMx ↦ (hM x hMx.le).not_ge hx.2⟩
      rw [weightQuantile_def]
      exact le_csSup hbdd hmem
    have hy_pos : 0 < weightQuantile μW z := (by positivity : 0 < 2 * x₀).trans_le h2x0_le
    have h32_gt : x₀ < (3 / 2 : ℝ) * weightQuantile μW z := by linarith
    have hy_lt_32 : weightQuantile μW z < (3 / 2 : ℝ) * weightQuantile μW z := by linarith
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have ha1 : 1 < (5 / 4 : ℝ) * (j : ℝ) := by linarith
      have hmul_lt : ((5 / 4 : ℝ) * (j : ℝ)) * ((3 / 2 : ℝ) * weightQuantile μW z) <
          2 * (j : ℝ) * weightQuantile μW z := by
        nlinarith
      have hmeas := measureReal_Ici_le_ccdf_of_lt μW hmul_lt
      have htail := hreg.ccdf_mul_le ha1 h32_gt
      have hccdf_lt := ccdf_lt_inv_of_weightQuantile_lt μW hz_pos hy_lt_32
      have hpow_le : (j : ℝ) ^ s ≤ ((5 / 4 : ℝ) * (j : ℝ)) ^ s :=
        Real.rpow_le_rpow hj0.le (by linarith) hs.le
      have hdiv_le : C / ((5 / 4 : ℝ) * (j : ℝ)) ^ s ≤ C / (j : ℝ) ^ s :=
        div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hj0 s) hpow_le
      have h1 :
          (C / ((5 / 4 : ℝ) * (j : ℝ)) ^ s) * ccdf μW ((3 / 2 : ℝ) * weightQuantile μW z) ≤
          (C / (j : ℝ) ^ s) * z⁻¹ :=
        mul_le_mul hdiv_le hccdf_lt.le (ccdf_nonneg _ _) (by positivity)
      have h2 : (C / (j : ℝ) ^ s) * z⁻¹ = C / ((j : ℝ) ^ s * z) := by field_simp
      exact hmeas.trans (htail.trans (h1.trans_eq h2))
    · intro ζ hζ u hu hζu
      have hζ_pos : 0 < ζ := hz_pos.trans_le hζ
      have hu_pos : 0 < u := by linarith
      let a : ℝ := ((C + 1) * u) ^ (1 / s) + 1
      have ha_gt1 : 1 < a := by
        have : 0 < ((C + 1) * u) ^ (1 / s) := by positivity
        dsimp [a]
        linarith
      have ha_pow : (C + 1) * u < a ^ s := by
        have hlt : ((C + 1) * u) ^ (1 / s) < a := by dsimp [a]; linarith
        have hpow := Real.rpow_lt_rpow (by positivity) hlt hs
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
      have hCa_lt : C / a ^ s < 1 / u := by
        have h1 : C / a ^ s < C / ((C + 1) * u) :=
          div_lt_div_of_pos_left hC (by positivity) ha_pow
        have h2 : C / ((C + 1) * u) < (C + 1) / ((C + 1) * u) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have h3 : (C + 1) / ((C + 1) * u) = 1 / u := by field_simp
        linarith
      have htail := hreg.ccdf_mul_le ha_gt1 h32_gt
      have hccdf_lt := ccdf_lt_inv_of_weightQuantile_lt μW hz_pos hy_lt_32
      have hccdf_a : ccdf μW (a * ((3 / 2 : ℝ) * weightQuantile μW z)) < ζ⁻¹ := by
        have h1 :
            (C / a ^ s) * ccdf μW ((3 / 2 : ℝ) * weightQuantile μW z) ≤ (C / a ^ s) * z⁻¹ :=
          mul_le_mul_of_nonneg_left hccdf_lt.le (by positivity)
        have h2 : (C / a ^ s) * z⁻¹ < (1 / u) * z⁻¹ :=
          mul_lt_mul_of_pos_right hCa_lt (inv_pos.mpr hz_pos)
        have h3 : (1 / u) * z⁻¹ ≤ ζ⁻¹ := by
          rw [one_div, ← mul_inv, mul_comm u z]
          exact inv_anti₀ hζ_pos (by linarith)
        exact htail.trans_lt (h1.trans_lt (h2.trans_le h3))
      have hq_le : weightQuantile μW ζ ≤ a * ((3 / 2 : ℝ) * weightQuantile μW z) := by
        by_contra hgt
        push Not at hgt
        have hx_pos : 0 < a * ((3 / 2 : ℝ) * weightQuantile μW z) := by positivity
        exact hccdf_a.not_ge (inv_le_ccdf_of_lt_weightQuantile μW hx_pos hgt)
      have ha_le : a ≤ ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) := by
        dsimp [a]
        rw [Real.mul_rpow (by linarith) hu_pos.le]
        have hu1 : 1 ≤ u ^ (1 / s) := Real.one_le_rpow hu (one_div_pos.mpr hs).le
        linarith
      calc
        weightQuantile μW ζ ≤ a * ((3 / 2 : ℝ) * weightQuantile μW z) := hq_le
        _ ≤ (((C + 1) ^ (1 / s) + 1) * u ^ (1 / s)) * ((3 / 2 : ℝ) * weightQuantile μW z) :=
            mul_le_mul_of_nonneg_right ha_le (by positivity)
        _ = (3 / 2 : ℝ) * ((C + 1) ^ (1 / s) + 1) * u ^ (1 / s) * weightQuantile μW z := by ring

private lemma ici_subset_dyadic_iUnion {M : ℝ} (hM : 0 < M) :
    Set.Ici M ⊆ ⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M) := by
  classical
  intro w hw
  have hwM : M ≤ w := hw
  have hex : ∃ m : ℕ, w < (2 : ℝ) ^ m * M := by
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_gt_atTop (w / M)) |>.exists
    exact ⟨m, (div_lt_iff₀ hM).mp hm⟩
  let m : ℕ := Nat.find hex
  have hm_spec : w < (2 : ℝ) ^ m * M := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hm_spec
    exact hm_spec.not_ge hwM
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rw [hk] at hm_spec
  have hk_le : (2 : ℝ) ^ k * M ≤ w :=
    le_of_not_gt (Nat.find_min hex (show k < m by rw [hk]; exact Nat.lt_succ_self k))
  exact Set.mem_iUnion.mpr ⟨k, hk_le, hm_spec⟩

lemma setIntegral_Ici_pow_le_of_tail_bound {μW : Measure ℝ} [IsFiniteMeasure μW]
    {C s y z : ℝ} (hC : 0 < C) (hy : 0 < y) (hz : 0 < z)
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * y)) ≤ C / ((j : ℝ) ^ s * z))
    (m : ℕ) (hms : (m : ℝ) < s)
    (hint : Integrable (fun w : ℝ ↦ w ^ m) μW)
    (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∫ w in Set.Ici (2 * y), w ^ m ∂μW ≤
      (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) * y ^ m / z := by
  let M : ℝ := 2 * y
  have hM0 : 0 < M := by positivity
  let r : ℝ := (2 : ℝ) ^ m / (2 : ℝ) ^ s
  have hr_nn : 0 ≤ r := by positivity
  have h2m_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr h2m_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let A : ℝ := 4 ^ m * C * y ^ m / z
  have hA_nn : 0 ≤ A := by positivity
  have hterm : ∀ k : ℕ,
      ∫⁻ w in Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M), ENNReal.ofReal (w ^ m) ∂μW ≤
        ENNReal.ofReal (A * r ^ k) := by
    intro k
    have hupper : ∀ w ∈ Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
        ENNReal.ofReal (w ^ m) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ m) := by
      intro w hw
      have hw0 : 0 ≤ w := le_trans (by positivity) hw.1
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hw0 hw.2.le m)
    have h1 : ∫⁻ w in Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
        ENNReal.ofReal (w ^ m) ∂μW ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ m) *
          μW (Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) := by
      refine (setLIntegral_mono' measurableSet_Ico hupper).trans ?_
      rw [setLIntegral_const]
    have hmeas_le : μW (Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) ≤
        ENNReal.ofReal (C / (((2 : ℝ) ^ k) ^ s * z)) := by
      have hsub : Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M) ⊆
          Set.Ici (2 * ((2 ^ k : ℕ) : ℝ) * y) := by
        intro w hw
        have heq : 2 * ((2 ^ k : ℕ) : ℝ) * y = (2 : ℝ) ^ k * M := by
          push_cast; dsimp [M]; ring
        rw [heq]
        exact hw.1
      have htail_k := htail (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
      have hcast : (((2 ^ k : ℕ) : ℝ) ^ s) = ((2 : ℝ) ^ k) ^ s := by push_cast; rfl
      rw [hcast] at htail_k
      calc
        μW (Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M))
          ≤ μW (Set.Ici (2 * ((2 ^ k : ℕ) : ℝ) * y)) := measure_mono hsub
        _ = ENNReal.ofReal (μW.real (Set.Ici (2 * ((2 ^ k : ℕ) : ℝ) * y))) :=
            (ofReal_measureReal (measure_ne_top μW _)).symm
        _ ≤ ENNReal.ofReal (C / (((2 : ℝ) ^ k) ^ s * z)) := ENNReal.ofReal_le_ofReal htail_k
    have h2 : ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ m) *
        μW (Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ m * (C / (((2 : ℝ) ^ k) ^ s * z))) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by positivity) m)]
      gcongr
    have halg : ((2 : ℝ) ^ (k + 1) * M) ^ m * (C / (((2 : ℝ) ^ k) ^ s * z)) = A * r ^ k := by
      have hpow_eq : ((2 : ℝ) ^ (k + 1) * M) ^ m = 4 ^ m * ((2 : ℝ) ^ m) ^ k * y ^ m := by
        have hM_eq : (2 : ℝ) ^ (k + 1) * M = 4 * (2 : ℝ) ^ k * y := by
          dsimp [M]; rw [pow_succ]; ring
        rw [hM_eq, mul_pow, mul_pow, ← pow_mul, mul_comm k m, pow_mul]
      have hden_eq : ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ s) ^ k := by
        calc
          ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ (k : ℝ)) ^ s := by rw [Real.rpow_natCast]
          _ = (2 : ℝ) ^ ((k : ℝ) * s) := by rw [← Real.rpow_mul (by positivity)]
          _ = (2 : ℝ) ^ (s * (k : ℝ)) := by rw [mul_comm]
          _ = ((2 : ℝ) ^ s) ^ (k : ℝ) := by rw [Real.rpow_mul (by positivity)]
          _ = ((2 : ℝ) ^ s) ^ k := by rw [Real.rpow_natCast]
      rw [hpow_eq, hden_eq]
      dsimp [A, r]
      rw [div_pow]
      field_simp [hy.ne', hz.ne']
    exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal halg.le))
  have hsum_eq : ∑' k : ℕ, ENNReal.ofReal (A * r ^ k) =
      ENNReal.ofReal ((4 ^ m * C / (1 - r)) * y ^ m / z) := by
    have hsumm : Summable (fun k : ℕ ↦ A * r ^ k) :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left A
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one hr_nn hr_lt]
    congr 1
    dsimp [A]
    ring
  have hlint : ∫⁻ w in Set.Ici (2 * y), ENNReal.ofReal (w ^ m) ∂μW ≤
      ENNReal.ofReal ((4 ^ m * C / (1 - r)) * y ^ m / z) := by
    calc
      ∫⁻ w in Set.Ici M, ENNReal.ofReal (w ^ m) ∂μW
        ≤ ∫⁻ w in ⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
            ENNReal.ofReal (w ^ m) ∂μW := lintegral_mono_set (ici_subset_dyadic_iUnion hM0)
      _ ≤ ∑' k : ℕ, ∫⁻ w in Set.Ico ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
            ENNReal.ofReal (w ^ m) ∂μW := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * r ^ k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal ((4 ^ m * C / (1 - r)) * y ^ m / z) := hsum_eq
  have hint_eq : ∫ w in Set.Ici (2 * y), w ^ m ∂μW =
      (∫⁻ w in Set.Ici (2 * y), ENNReal.ofReal (w ^ m) ∂μW).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ hint.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae hpos] with w hw
    exact pow_nonneg hw.le m
  rw [hint_eq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- Dyadic ray first-moment bound for `s > 2` under a closed-ray quantile tail bound. -/
theorem setIntegral_Ici_id_le_of_tail_bound {μW : Measure ℝ} [IsFiniteMeasure μW]
    {C s y z : ℝ} (hC : 0 < C) (hs : 2 < s) (hy : 0 < y) (hz : 0 < z)
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * y)) ≤ C / ((j : ℝ) ^ s * z))
    (hint : Integrable id μW) (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∫ w in Set.Ici (2 * y), w ∂μW ≤ (4 * C / (1 - 2 / (2 : ℝ) ^ s)) * y / z := by
  have hint1 : Integrable (fun w : ℝ ↦ w ^ 1) μW :=
    hint.congr (ae_of_all _ fun w ↦ (pow_one w).symm)
  have h := setIntegral_Ici_pow_le_of_tail_bound hC hy hz htail 1
    (by norm_num; linarith) hint1 hpos
  simpa only [pow_one] using h

/-- Dyadic ray second-moment bound for `s > 2` under a closed-ray quantile tail bound. -/
theorem setIntegral_Ici_sq_le_of_tail_bound {μW : Measure ℝ} [IsFiniteMeasure μW]
    {C s y z : ℝ} (hC : 0 < C) (hs : 2 < s) (hy : 0 < y) (hz : 0 < z)
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * y)) ≤ C / ((j : ℝ) ^ s * z))
    (hint : Integrable (fun w : ℝ ↦ w ^ 2) μW) (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∫ w in Set.Ici (2 * y), w ^ 2 ∂μW ≤ (16 * C / (1 - 4 / (2 : ℝ) ^ s)) * y ^ 2 / z := by
  have h := setIntegral_Ici_pow_le_of_tail_bound hC hy hz htail 2
    (by norm_num; linarith) hint hpos
  norm_num at h
  exact h

lemma integral_pow_le_of_tail_bound {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {C s y z : ℝ} (hC : 0 < C) (hy : 0 < y) (hz : 2 ≤ z)
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * y)) ≤ C / ((j : ℝ) ^ s * z))
    (m : ℕ) (hms : (m : ℝ) < s)
    (hint : Integrable (fun w : ℝ ↦ w ^ m) μW)
    (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∫ w, w ^ m ∂μW ≤
      (2 ^ m + (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) / 2) * y ^ m := by
  have htail_int :=
    setIntegral_Ici_pow_le_of_tail_bound hC hy (by linarith) htail m hms hint hpos
  have h2m_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms
  have h1r_pos : 0 < 1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr h2m_lt)
  have hcompl_le : ∫ w in (Set.Ici (2 * y))ᶜ, w ^ m ∂μW ≤ (2 * y) ^ m := by
    have hint_c : IntegrableOn (fun w : ℝ ↦ w ^ m) (Set.Ici (2 * y))ᶜ μW := hint.integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ (2 * y) ^ m) (Set.Ici (2 * y))ᶜ μW :=
      (integrable_const ((2 * y) ^ m)).integrableOn
    have hae : ∀ᵐ w ∂μW.restrict (Set.Ici (2 * y))ᶜ, w ^ m ≤ (2 * y) ^ m := by
      filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem measurableSet_Ici.compl]
        with w hw0 hwc
      have hlt : w < 2 * y := not_le.mp hwc
      exact pow_le_pow_left₀ hw0.le hlt.le m
    have h1 : ∫ w in (Set.Ici (2 * y))ᶜ, w ^ m ∂μW ≤
        ∫ _w in (Set.Ici (2 * y))ᶜ, (2 * y) ^ m ∂μW :=
      setIntegral_mono_ae_restrict hint_c hconst hae
    have h2 : ∫ _w in (Set.Ici (2 * y))ᶜ, (2 * y) ^ m ∂μW =
        μW.real (Set.Ici (2 * y))ᶜ * (2 * y) ^ m := by
      simp [Measure.real, smul_eq_mul]
    have h3 : μW.real (Set.Ici (2 * y))ᶜ * (2 * y) ^ m ≤ 1 * (2 * y) ^ m :=
      mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
    linarith
  have hdiv2 : (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) * y ^ m / z ≤
      ((4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) / 2) * y ^ m := by
    have hnum_nn : 0 ≤ (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) * y ^ m := by positivity
    calc
      (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) * y ^ m / z
        ≤ (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) * y ^ m / 2 :=
            div_le_div_of_nonneg_left hnum_nn (by norm_num) hz
      _ = ((4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) / 2) * y ^ m := by ring
  have hsplit := integral_add_compl (s := Set.Ici (2 * y)) measurableSet_Ici hint
  rw [show (2 * y) ^ m = (2 : ℝ) ^ m * y ^ m from mul_pow 2 y m] at hcompl_le
  linarith

/-- Uniform second-moment bound in terms of `weightQuantile μW z` (`z ≥ Z₀`): the constant
`K > 0` depends only on `C` and `s`. -/
theorem exists_const_integral_sq_le_mul_weightQuantile_sq {C x₀ s : ℝ}
    (hC : 0 < C) (hx₀ : 0 < x₀) (hs : 2 < s) :
    ∃ K > 0, ∀ {μW : Measure ℝ} [IsProbabilityMeasure μW],
      (∀ᵐ w ∂μW, 0 < w) → IsTailRegular μW C x₀ s →
      ∃ Z₀ ≥ (2 : ℝ), ∀ {z : ℝ}, Z₀ ≤ z →
        ∫ w, w ^ 2 ∂μW ≤ K * (weightQuantile μW z) ^ 2 := by
  let K : ℝ := 4 + (16 * C / (1 - 4 / (2 : ℝ) ^ s)) / 2
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ s := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
  have h1r_pos : 0 < 1 - 4 / (2 : ℝ) ^ s := sub_pos.mpr ((div_lt_one (by positivity)).mpr h4_lt)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro μW _ hpos hreg
  obtain ⟨Z₀, hZ₀, hthresh⟩ := exists_quantile_threshold hC hx₀ (by linarith) hpos hreg
  refine ⟨Z₀, hZ₀, ?_⟩
  intro z hz
  have hz2 : 2 ≤ z := hZ₀.trans hz
  have hy_pos : 0 < weightQuantile μW z :=
    weightQuantile_pos_of_one_lt μW hpos (by linarith)
  have hsq := integral_pow_le_of_tail_bound hC hy_pos hz2 (hthresh hz).1 2
    (by norm_num; linarith) (hreg.integrable_sq hpos hs) hpos
  norm_num at hsq
  exact hsq

/-- Second-moment upper bound `∫ w, w^2 ∂μW ≤ K * (weightQuantile μW z)^2` for `z ≥ Z₀`
(supporting Theorem 2 Step 2). -/
theorem integral_edge_sq_le_const_mul_weightQuantile_sq {C x₀ s : ℝ} (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ K > 0, ∃ Z₀ ≥ (2 : ℝ), ∀ {z : ℝ}, Z₀ ≤ z →
      ∫ w, w ^ 2 ∂μW ≤ K * (weightQuantile μW z) ^ 2 := by
  obtain ⟨K, hK, h⟩ :=
    exists_const_integral_sq_le_mul_weightQuantile_sq hreg.C_pos hreg.x₀_pos hs
  obtain ⟨Z₀, hZ₀, hz⟩ := h hpos hreg
  exact ⟨K, hK, Z₀, hZ₀, hz⟩

end QuantileAndTailMoments

/-! ### 3. Edge-Split Moment Bounds and Squared-Weight Tree Majorant -/

section ExpectationBounds

/-- `edgeCount r X Z` equals the cardinality of the filtered `EdgeIdx n` finset of open edges. -/
theorem card_filter_edgeSet_eq_edgeCount {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) [DecidablePred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet] :
    (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet).card =
      edgeCount r X Z := by
  classical
  rw [edgeCount_eq_edgeFinset_card]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ (brggGraph r X Z).mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
  have heG : e ∈ (brggGraph r X Z).edgeSet := (brggGraph r X Z).mem_edgeFinset.mp he
  exact ⟨⟨e, (brggGraph r X Z).not_isDiag_of_mem_edgeSet heG⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩

private lemma sum_edges_eventNei_le {n : ℕ} {r p ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    (hnrp : 0 ≤ (n : ℝ) * r ^ 2 * p)
    {μX : Measure Point2} [IsProbabilityMeasure μX] :
    let P_xz := brggXZMeasure n p μX
    let E_nei_xz := eventNeiXZ (n := n) r p ε₁ ε₂
    ∑ e : EdgeIdx n, P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) ≤
      4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p) := by
  intro P_xz E_nei_xz
  classical
  have hE_nei_xz_m : MeasurableSet E_nei_xz := measurableSet_eventNei_xz n r p ε₁ ε₂
  have hterm_int : ∀ e : EdgeIdx n,
      P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) =
        ∫ xz, E_nei_xz.indicator
          (fun xz ↦ if e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet then (1 : ℝ) else 0) xz ∂P_xz := by
    intro e
    have he_m : MeasurableSet
        (E_nei_xz ∩ {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
          e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) :=
      hE_nei_xz_m.inter (measurableSet_mem_brggGraph_edgeSet_xz r e)
    rw [← mul_one (P_xz.real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) he_m]
    congr 1
    ext xz
    by_cases h1 : xz ∈ E_nei_xz <;>
      by_cases h2 : e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet <;> simp [h1, h2]
  have hint_e : ∀ e : EdgeIdx n, Integrable (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
      E_nei_xz.indicator
        (fun xz ↦ if e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet then (1 : ℝ) else 0) xz) P_xz := by
    intro e
    refine Integrable.of_bound ((Measurable.ite (measurableSet_mem_brggGraph_edgeSet_xz r e)
      measurable_const measurable_const).indicator hE_nei_xz_m).aestronglyMeasurable 1
      (ae_of_all _ fun xz ↦ ?_)
    by_cases h1 : xz ∈ E_nei_xz <;>
      by_cases h2 : e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet <;> simp [h1, h2]
  simp_rw [hterm_int]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
  have hsum_xz : (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ ∑ e : EdgeIdx n,
      E_nei_xz.indicator
        (fun xz ↦ if e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet then (1 : ℝ) else 0) xz) =
      E_nei_xz.indicator (fun xz ↦ (edgeCount r xz.1 xz.2 : ℝ)) := by
    ext xz
    by_cases hxz : xz ∈ E_nei_xz
    · simp only [Set.indicator_of_mem hxz]
      rw [← card_filter_edgeSet_eq_edgeCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> norm_num
    · simp [hxz]
  rw [hsum_xz, integral_indicator hE_nei_xz_m]
  have hmono_int : Integrable (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
      (edgeCount r xz.1 xz.2 : ℝ)) P_xz := by
    have hbound : ∀ xz : (Fin n → Point2) × (EdgeIdx n → Bool),
        ‖(edgeCount r xz.1 xz.2 : ℝ)‖ ≤ (n : ℝ) ^ 2 := fun xz ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast edgeCount_le_sq r xz.1 xz.2
    have hm_ec : Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
        (edgeCount r xz.1 xz.2 : ℝ) := by
      have heq_ec : (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
          (edgeCount r xz.1 xz.2 : ℝ)) = fun xz ↦ ∑ e : EdgeIdx n,
            if e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet then (1 : ℝ) else 0 := by
        ext xz
        rw [← card_filter_edgeSet_eq_edgeCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> norm_num
      rw [heq_ec]
      refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
      exact Measurable.ite (measurableSet_mem_brggGraph_edgeSet_xz r e)
        measurable_const measurable_const
    exact Integrable.of_bound hm_ec.aestronglyMeasurable ((n : ℝ) ^ 2) (ae_of_all _ hbound)
  have hmono : ∫ xz in E_nei_xz, (edgeCount r xz.1 xz.2 : ℝ) ∂P_xz ≤
      ∫ _xz in E_nei_xz, 4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p) ∂P_xz := by
    refine setIntegral_mono_on hmono_int.integrableOn (integrable_const _).integrableOn
      hE_nei_xz_m fun xz hxz ↦ ?_
    have hmem : (xz.1, xz.2, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventNei (n := n) r p ε₁ ε₂ := hxz
    exact (edgeCount_le_of_mem_eventNei hmem).trans_eq (by ring)
  have hconst : ∫ _xz in E_nei_xz, 4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p) ∂P_xz =
      P_xz.real E_nei_xz * (4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p)) := by
    simp [Measure.real, smul_eq_mul]
  have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
  have hprod_nn : 0 ≤ 4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p) := by
    have : 0 ≤ 4 * ε₂ * (n : ℝ) := by positivity
    exact mul_nonneg this hnrp
  calc
    ∫ xz in E_nei_xz, (edgeCount r xz.1 xz.2 : ℝ) ∂P_xz
      ≤ P_xz.real E_nei_xz * (4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p)) :=
          hmono.trans_eq hconst
    _ ≤ 1 * (4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p)) :=
        mul_le_mul_of_nonneg_right measureReal_le_one hprod_nn
    _ = 4 * ε₂ * (n : ℝ) * ((n : ℝ) * r ^ 2 * p) := one_mul _

lemma integral_edge_split_pow_le_of_threshold
    {ε₁ ε₂ C s : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hC : 0 < C)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {n : ℕ} {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ}
    (htail : ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p))) ≤
        C / ((j : ℝ) ^ s * ((n : ℝ) * r ^ 2 * p)))
    (hz2 : 2 ≤ (n : ℝ) * r ^ 2 * p)
    (hnei_bound :
      ((n : ℝ) ^ 2) * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤ (n : ℝ))
    (m : ℕ) (hms : (m : ℝ) < s)
    (hint : Integrable (fun w : ℝ ↦ w ^ m) μW) :
    let y : ℝ := weightQuantile μW ((n : ℝ) * r ^ 2 * p)
    ∫ ω, (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m else 0)
        ∂(brggMeasure n p μX μW) ≤
      (4 * ε₂ * (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) +
        (2 ^ m + (4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)) / 2)) * (n : ℝ) * y ^ m := by
  intro y
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  let P := brggMeasure n p μX μW
  let P_xz := brggXZMeasure n p μX
  let z : ℝ := (n : ℝ) * r ^ 2 * p
  have hz_pos : 0 < z := by dsimp [z]; linarith
  have hy_pos : 0 < y := weightQuantile_pos_of_one_lt μW hpos (by dsimp [y, z] at *; linarith)
  have h2m_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms
  have h1r_pos : 0 < 1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr h2m_lt)
  let K_m : ℝ := 4 ^ m * C / (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ s)
  have hK_m_nn : 0 ≤ K_m := by positivity
  let S_m : BRGGSample n → ℝ := fun ω ↦
    let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
    ∑ e : EdgeIdx n,
      if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m else 0
  have hae_pos_e : ∀ e : EdgeIdx n, ∀ᵐ ω ∂P, 0 < ω.2.2 e := by
    intro e
    rw [ae_iff]
    change P {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0
    rw [← measureReal_eq_zero_iff (measure_ne_top P _)]
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    have hpre2 : (MeasurableEquiv.prodAssoc.symm :
        BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
        (Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ)) =
        {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
      ext ω
      change ((ω.1, ω.2.1), ω.2.2) ∈ Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) ↔
        ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
    have h0 : μW (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hpos
    rw [measureReal_def, ← hpre2,
      mp.measure_preimage
        (MeasurableSet.univ.prod
          ((measurable_pi_apply e) measurableSet_Ioi.compl)).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul, brggWMeasure_def,
      (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).measure_preimage
        measurableSet_Ioi.compl.nullMeasurableSet, h0, ENNReal.toReal_zero]
  have hint_coord_pow :
      ∀ e : EdgeIdx n, Integrable (fun ω : BRGGSample n ↦ (ω.2.2 e) ^ m) P := by
    intro e
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    rw [brggWMeasure_def] at mp
    have mp_e := (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
      ((MeasureTheory.measurePreserving_snd).comp mp)
    exact (mp_e.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hm_term : ∀ e : EdgeIdx n, Measurable fun ω : BRGGSample n ↦
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m else 0 := by
    intro e
    have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hset : MeasurableSet
        {ω : BRGGSample n | e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e} :=
      (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_le measurable_const hw)
    have heq : (fun ω : BRGGSample n ↦ let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m
        else 0) = fun ω ↦ if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e
        then (ω.2.2 e) ^ m else 0 :=
      funext fun ω ↦ by
        by_cases h1 : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet <;>
          by_cases h2 : 2 * y ≤ ω.2.2 e <;> simp [h1, h2]
    rw [heq]
    exact Measurable.ite hset (hw.pow_const m) measurable_const
  have hint_term : ∀ e : EdgeIdx n, Integrable (fun ω : BRGGSample n ↦
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m
      else 0) P := by
    intro e
    refine (hint_coord_pow e).mono (hm_term e).aestronglyMeasurable ?_
    filter_upwards [hae_pos_e e] with ω hw
    have hpow0 : 0 ≤ (ω.2.2 e) ^ m := pow_nonneg hw.le m
    rw [Real.norm_of_nonneg hpow0]
    by_cases hc : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e
    · simp [hc, Real.norm_of_nonneg hpow0]
    · simp [hc, hpow0]
  have hint_S : Integrable S_m P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hint_term e
  let E_nei := eventNei (n := n) r p ε₁ ε₂
  let E_nei_xz := eventNeiXZ (n := n) r p ε₁ ε₂
  have hE_nei_m : MeasurableSet E_nei := measurableSet_eventNei n r p ε₁ ε₂
  have hE_nei_xz_m : MeasurableSet E_nei_xz := measurableSet_eventNei_xz n r p ε₁ ε₂
  rw [← integral_add_compl hE_nei_m hint_S]
  have h_on_nei : ∫ ω in E_nei, S_m ω ∂P ≤ 4 * ε₂ * K_m * (n : ℝ) * y ^ m := by
    have h_pt (e : EdgeIdx n) (ω : BRGGSample n) :
        Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
            (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
          (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω =
        if ω ∈ E_nei ∧ e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then
          (ω.2.2 e) ^ m
        else 0 := by
      rw [Set.indicator_apply, Set.indicator_apply]
      change (if (ω.1, ω.2.1) ∈ E_nei_xz ∧ e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then
          if 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m else 0
        else 0) = _
      have hiff : (ω.1, ω.2.1) ∈ E_nei_xz ↔ ω ∈ E_nei := Iff.rfl
      by_cases h1 : ω ∈ E_nei <;> by_cases h2 : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet <;>
        by_cases h3 : 2 * y ≤ ω.2.2 e <;> simp [hiff, h1, h2, h3]
    have hS_ind : ∫ ω in E_nei, S_m ω ∂P =
        ∑ e : EdgeIdx n, ∫ ω, Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
            (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
          (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω ∂P := by
      have h1 : ∫ ω in E_nei, S_m ω ∂P = ∫ ω, E_nei.indicator S_m ω ∂P :=
        (integral_indicator hE_nei_m).symm
      rw [h1]
      have hrew : E_nei.indicator S_m = fun ω ↦ ∑ e : EdgeIdx n,
          Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
              (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
            (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω := by
        ext ω
        simp_rw [h_pt]
        by_cases hω : ω ∈ E_nei
        · rw [Set.indicator_of_mem hω]
          dsimp only [S_m]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp [hω]
        · rw [Set.indicator_of_notMem hω]
          symm
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          simp [hω]
      rw [hrew, MeasureTheory.integral_finsetSum]
      intro e _
      have heq_e : (fun ω : BRGGSample n ↦
          Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
              (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
            (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω) =
          Set.indicator E_nei (fun ω ↦
            let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
            if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ m
            else 0) := by
        ext ω
        rw [h_pt]
        by_cases hω : ω ∈ E_nei <;> simp [hω]
      change Integrable (fun ω : BRGGSample n ↦
        Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
            (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
          (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω) P
      rw [heq_e]
      exact (hint_term e).indicator hE_nei_m
    have hfactor : ∀ e : EdgeIdx n,
        ∫ ω, Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈
            (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})}
          (fun ω ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (ω.2.2 e)) ω ∂P =
          P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) *
            ∫ w in Set.Ici (2 * y), w ^ m ∂μW := by
      intro e
      have he_m : MeasurableSet
          (E_nei_xz ∩ {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
            e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) :=
        hE_nei_xz_m.inter (measurableSet_mem_brggGraph_edgeSet_xz r e)
      rw [integral_indicator_xz_mul_weight n p μX μW he_m
        (g := fun W : EdgeIdx n → ℝ ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) (W e))]
      congr 1
      have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
      have hg_m : Measurable fun w : ℝ ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) w :=
        (measurable_id.pow_const m).indicator measurableSet_Ici
      change ∫ W, (fun w : ℝ ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ m) w) (W e)
          ∂(brggWMeasure n μW) =
        ∫ w in Set.Ici (2 * y), w ^ m ∂μW
      rw [brggWMeasure_def,
        ← integral_map (measurable_pi_apply e).aemeasurable hg_m.aestronglyMeasurable,
        mp_e.map_eq, integral_indicator measurableSet_Ici]
    have htail_bound :=
      setIntegral_Ici_pow_le_of_tail_bound hC hy_pos hz_pos htail m hms hint hpos
    have htail_nn : 0 ≤ ∫ w in Set.Ici (2 * y), w ^ m ∂μW := by
      refine setIntegral_nonneg measurableSet_Ici fun w hw ↦ ?_
      have hw0 : 0 ≤ w := le_trans (by positivity) hw
      exact pow_nonneg hw0 m
    have hsum_edges :
        ∑ e : EdgeIdx n, P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) ≤
          4 * ε₂ * (n : ℝ) * z :=
      sum_edges_eventNei_le hε₁ hε₂ hz_pos.le
    have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
    calc
      ∫ ω in E_nei, S_m ω ∂P
        = ∑ e : EdgeIdx n,
            P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}) *
              ∫ w in Set.Ici (2 * y), w ^ m ∂μW := by
          rw [hS_ind]
          exact Finset.sum_congr rfl fun e _ ↦ hfactor e
      _ = (∑ e : EdgeIdx n,
            P_xz.real (E_nei_xz ∩ {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet})) *
              ∫ w in Set.Ici (2 * y), w ^ m ∂μW := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * ε₂ * (n : ℝ) * z) * (K_m * y ^ m / z) :=
          mul_le_mul hsum_edges htail_bound htail_nn (by positivity)
      _ = 4 * ε₂ * K_m * (n : ℝ) * y ^ m := by
          field_simp [hz_pos.ne']
  have h_on_compl : ∫ ω in E_neiᶜ, S_m ω ∂P ≤ (2 ^ m + K_m / 2) * (n : ℝ) * y ^ m := by
    have hpow_int := integral_pow_le_of_tail_bound hC hy_pos hz2 htail m hms hint hpos
    have h_ae_le : ∀ᵐ ω ∂P.restrict E_neiᶜ, S_m ω ≤ ∑ e : EdgeIdx n, (ω.2.2 e) ^ m := by
      have hae_all : ∀ᵐ ω ∂P, ∀ e : EdgeIdx n, 0 < ω.2.2 e := ae_all_iff.mpr hae_pos_e
      filter_upwards [ae_restrict_of_ae hae_all] with ω hω
      dsimp only [S_m]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hc : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e
      · simp [hc]
      · simp [hc, pow_nonneg (hω e).le m]
    have hhint_sum : Integrable (fun ω : BRGGSample n ↦ ∑ e : EdgeIdx n, (ω.2.2 e) ^ m) P :=
      MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hint_coord_pow e
    have hmono := setIntegral_mono_ae_restrict hint_S.integrableOn hhint_sum.integrableOn h_ae_le
    have hsum_compl : ∫ ω in E_neiᶜ, (∑ e : EdgeIdx n, (ω.2.2 e) ^ m) ∂P =
        ((Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ) * ∫ w, w ^ m ∂μW := by
      rw [← integral_indicator hE_nei_m.compl]
      have hrew : E_neiᶜ.indicator (fun ω : BRGGSample n ↦ ∑ e : EdgeIdx n, (ω.2.2 e) ^ m) =
          fun ω ↦ ∑ e : EdgeIdx n, Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_nei_xzᶜ}
            (fun ω ↦ (ω.2.2 e) ^ m) ω := by
        ext ω
        by_cases hω : ω ∈ E_nei
        · have hω_not : ω ∉ {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_nei_xzᶜ} :=
            fun hc ↦ hc hω
          rw [Set.indicator_of_notMem (show ω ∉ E_neiᶜ from not_not.mpr hω)]
          symm
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          exact Set.indicator_of_notMem hω_not _
        · have hω_mem : ω ∈ {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_nei_xzᶜ} := hω
          rw [Set.indicator_of_mem hω]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          exact (Set.indicator_of_mem hω_mem (fun ω : BRGGSample n ↦ (ω.2.2 e) ^ m)).symm
      rw [hrew, MeasureTheory.integral_finsetSum]
      · have hfac : ∀ e : EdgeIdx n,
            ∫ ω, Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_nei_xzᶜ}
              (fun ω ↦ (ω.2.2 e) ^ m) ω ∂P = P_xz.real E_nei_xzᶜ * ∫ w, w ^ m ∂μW := by
          intro e
          rw [integral_indicator_xz_mul_weight n p μX μW hE_nei_xz_m.compl
            (g := fun W : EdgeIdx n → ℝ ↦ (W e) ^ m)]
          congr 1
          have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
          rw [brggWMeasure_def]
          have hmap := integral_map (φ := Function.eval e)
            (μ := Measure.pi fun _ : EdgeIdx n ↦ μW)
            mp_e.measurable.aemeasurable (continuous_pow m).measurable.aestronglyMeasurable
          rw [mp_e.map_eq] at hmap
          exact hmap.symm
        have hpre_c : P.real E_neiᶜ = P_xz.real E_nei_xzᶜ :=
          brggMeasure_real_preimage_xz n p μX μW hE_nei_xz_m.compl
        simp_rw [hfac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hpre_c]
        ring
      · intro e _
        exact (hint_coord_pow e).indicator hE_nei_m.compl
    have hcard_le : (Fintype.card (EdgeIdx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [card_edgeIdx, Nat.choose_two_right]
      exact_mod_cast (Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1]) :
        n * (n - 1) / 2 ≤ n ^ 2)
    have hpow_nn : 0 ≤ ∫ w, w ^ m ∂μW :=
      integral_nonneg_of_ae (hpos.mono fun _ hw ↦ pow_nonneg hw.le m)
    have hpref_le : (Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ ≤ (n : ℝ) := by
      have h1 : (Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ ≤
          (n : ℝ) ^ 2 * P.real E_neiᶜ :=
        mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg
      exact h1.trans hnei_bound
    calc
      ∫ ω in E_neiᶜ, S_m ω ∂P
        ≤ ((Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ) * ∫ w, w ^ m ∂μW :=
          hmono.trans_eq hsum_compl
      _ ≤ (n : ℝ) * ((2 ^ m + K_m / 2) * y ^ m) :=
          mul_le_mul hpref_le hpow_int hpow_nn (Nat.cast_nonneg n)
      _ = (2 ^ m + K_m / 2) * (n : ℝ) * y ^ m := by ring
  linarith

/-- Squared-weight majorant expectation bound (`𝔼[∑_{e ∈ T} W(e)²] ≤ D * n * H(n r² p)²`)
valid for all `s > 2`. -/
theorem integral_tree_sq_sum_le {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hreg : IsTailRegular μW C x₀ s) :
    ∃ D > 0, ∃ M₀ ≥ (1 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∫ ω, (4 * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 +
        let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
            2 * weightQuantile μW ((n : ℝ) * r ^ 2 * p) ≤ ω.2.2 e
          then (ω.2.2 e) ^ 2 else 0) ∂(brggMeasure n p μX μW) ≤
        D * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
  classical
  have hC := hreg.C_pos
  have hx₀ := hreg.x₀_pos
  obtain ⟨Z₀, hZ₀, hthresh⟩ := exists_quantile_threshold hC hx₀ (by linarith) hpos hreg
  obtain ⟨C₁, hC₁, M₁, hM₁, N₁, hnei⟩ := exists_const_measureReal_compl_eventNei_le hε₁
  let K₂ : ℝ := 16 * C / (1 - 4 / (2 : ℝ) ^ s)
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ s := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
  have h1r_pos : 0 < 1 - 4 / (2 : ℝ) ^ s := sub_pos.mpr ((div_lt_one (by positivity)).mpr h4_lt)
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  let D : ℝ := 4 + (4 * ε₂ * K₂ + (4 + K₂ / 2))
  let M₀ : ℝ := max M₁ (max (2 / C₁) (max ((N₁ : ℝ) / Real.log 2) (Z₀ / Real.log 2)))
  have hM₀_ge1 : 1 ≤ M₀ := hM₁.trans (le_max_left _ _)
  refine ⟨D, by dsimp [D]; positivity, M₀, hM₀_ge1, ?_⟩
  intro n hn μX hX r p hr0 hr1 hp0 hp1 M hM hnrp
  have hM_nn : 0 ≤ M := (by linarith : (0 : ℝ) ≤ M)
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hr2p_lt1 : r ^ 2 * p < 1 := by nlinarith [mul_le_of_le_one_right hr0.le hr1.le]
  have hnrp_lt_n : (n : ℝ) * r ^ 2 * p < (n : ℝ) := by nlinarith
  have hM_N1 : (N₁ : ℝ) / Real.log 2 ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hnN1 : N₁ ≤ n := by
    have h1 : (N₁ : ℝ) = ((N₁ : ℝ) / Real.log 2) * Real.log 2 := by
      field_simp [hlog2_pos.ne']
    have h2 : ((N₁ : ℝ) / Real.log 2) * Real.log 2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hM_N1 hlog_ge hlog2_pos.le hM_nn
    have h3 : (N₁ : ℝ) < (n : ℝ) := h1.trans_lt ((h2.trans hnrp).trans_lt hnrp_lt_n)
    exact_mod_cast h3.le
  have hM_Z0 : Z₀ / Real.log 2 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hz_ge_Z0 : Z₀ ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : Z₀ = (Z₀ / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    have h2 : (Z₀ / Real.log 2) * Real.log 2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hM_Z0 hlog_ge hlog2_pos.le hM_nn
    exact h1.trans_le (h2.trans hnrp)
  have hM_M1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM_C1 : 2 / C₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hnei_est := hnei (μW := μW) hnN1 hX hr0 hr1 hp0 hp1 hM_M1 hnrp
  have hnei_bound :
      (n : ℝ) ^ 2 * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤ (n : ℝ) := by
    have hlog2 : 2 * Real.log (n : ℝ) ≤ C₁ * (n : ℝ) * r ^ 2 * p := by
      have h1 : 2 ≤ C₁ * M := (div_le_iff₀ hC₁).mp hM_C1 |>.trans_eq (mul_comm M C₁)
      have h2 : C₁ * (M * Real.log (n : ℝ)) ≤ C₁ * ((n : ℝ) * r ^ 2 * p) :=
        mul_le_mul_of_nonneg_left hnrp hC₁.le
      nlinarith [hlog2_pos.trans_le hlog_ge]
    have hexp_le : Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc
        Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p)
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    calc
      (n : ℝ) ^ 2 * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ
        ≤ (n : ℝ) ^ 2 * Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) :=
            mul_le_mul_of_nonneg_left hnei_est (by positivity)
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
      _ ≤ (n : ℝ) := by linarith
  have hsplit := integral_edge_split_pow_le_of_threshold hε₁ hε₂ hC hpos hX
    (hthresh hz_ge_Z0).1 (hZ₀.trans hz_ge_Z0) hnei_bound 2 (by norm_num; exact hs)
    (hreg.integrable_sq hpos hs)
  norm_num only at hsplit
  let P := brggMeasure n p μX μW
  let y : ℝ := weightQuantile μW ((n : ℝ) * r ^ 2 * p)
  have hint_sum : Integrable (fun ω : BRGGSample n ↦
      let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n,
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2 else 0)
      P := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ ?_
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    rw [brggWMeasure_def] at mp
    have mp_e := (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
      ((MeasureTheory.measurePreserving_snd).comp mp)
    have hint_e : Integrable (fun ω : BRGGSample n ↦ (ω.2.2 e) ^ 2) P :=
      (mp_e.integrable_comp (hreg.integrable_sq hpos hs).aestronglyMeasurable).mpr
        (hreg.integrable_sq hpos hs)
    have hw : Measurable fun ω : BRGGSample n ↦ ω.2.2 e :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hset : MeasurableSet
        {ω : BRGGSample n | e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e} :=
      (measurableSet_mem_brggGraph_edgeSet r e).inter (measurableSet_le measurable_const hw)
    have hm_ite : Measurable fun ω : BRGGSample n ↦
        let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
        if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2
        else 0 := by
      have heq : (fun ω : BRGGSample n ↦ let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
          if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2
          else 0) = fun ω ↦ if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧ 2 * y ≤ ω.2.2 e
          then (ω.2.2 e) ^ 2 else 0 :=
        funext fun ω ↦ by
          by_cases h1 : e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet <;>
            by_cases h2 : 2 * y ≤ ω.2.2 e <;> simp [h1, h2]
      rw [heq]
      exact Measurable.ite hset (hw.pow_const 2) measurable_const
    refine hint_e.mono hm_ite.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [Real.norm_eq_abs, abs_zero]
      exact norm_nonneg _
  rw [integral_add (integrable_const _) hint_sum, integral_const, smul_eq_mul,
    probReal_univ, one_mul]
  change 4 * (n : ℝ) * y ^ 2 + _ ≤ _
  have hsplit' : ∫ ω, (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet ∧
        2 * y ≤ ω.2.2 e then (ω.2.2 e) ^ 2 else 0) ∂P ≤
      (4 * ε₂ * K₂ + (4 + K₂ / 2)) * (n : ℝ) * y ^ 2 := by
    dsimp [K₂]
    linarith [hsplit]
  dsimp [D]
  linarith

end ExpectationBounds

end Papers.arxiv_2608_08529

end

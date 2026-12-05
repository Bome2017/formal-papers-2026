module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.FoldBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-Barrier Comparison and Generic Branch-Sum Mode Counts

Equal-barrier reference branch `equalBarrierBranch`, critical-height comparison Lemma 5,
first-group and second-group branch bounds, joint three-branch bound, and unshifted
permutation-invariant obtuse and acute generic branch-count bounds for Rintaro Okahara and Kei
Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes* (`arXiv:2610.15369`,
`Four_Modes_arXiv_HTMLfix.tex`).

## Main declarations

* `Papers.arxiv_2610_15369.equalBarrierBranch`, `Papers.arxiv_2610_15369.equalBarrierEndpoint`,
  `Papers.arxiv_2610_15369.upperBranchSum_zero_lt_equalBarrierEndpoint_of_deriv_eq_zero`,
  `Papers.arxiv_2610_15369.equalBarrierEndpoint_lt_upperBranchSum_one_of_three_zeros`: equal-
  barrier
  critical-height comparison (Lemma 5).
* `Papers.arxiv_2610_15369.first_group_branch_bound`,
  `Papers.arxiv_2610_15369.second_group_branch_bound`,
  `Papers.arxiv_2610_15369.joint_three_branch_bound`: ordered branch-count bounds.
* `Papers.arxiv_2610_15369.ηMin`, `Papers.arxiv_2610_15369.mZero`,
  `Papers.arxiv_2610_15369.mUpper`,
  `Papers.arxiv_2610_15369.obtuse_generic_branch_bound`,
  `Papers.arxiv_2610_15369.acute_generic_branch_bound`: unshifted permutation-invariant obtuse and
  acute
  generic branch-count bounds.

## Source correspondence

* Section 4 `\label{eq:firstgroup}`, `\label{eq:secondgroup}` (lines 616–640), Section 5
  `\label{sec:comparison}`,
  `\label{eq:jointthree}` (lines 683–774), Appendix C (lines 1400–1474): all declarations in this
  module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Equal-barrier comparison and joint three-branch bound -/

section EqualBarrierAndJointBounds

/-- Equal-barrier reference branch
$S_1^{\mathrm{eq}}(\lambda) = a_0^{-1} U(-\lambda) + a_1^{-1} L(-\lambda) + p_2^-(\lambda)$. -/
noncomputable def equalBarrierBranch (a w : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  (a 0)⁻¹ * upperBranch (-lam) + (a 1)⁻¹ * lowerBranch (-lam) + coordLower (a 2) (w 2) lam

theorem equalBarrierBranch_def (a w : Fin 3 → ℝ) (lam : ℝ) :
    equalBarrierBranch a w lam =
      (a 0)⁻¹ * upperBranch (-lam) + (a 1)⁻¹ * lowerBranch (-lam) +
        coordLower (a 2) (w 2) lam := rfl

/-- Equal-barrier reference endpoint $V_0 = a_0^{-1} + a_1^{-1} + p_2^-(0)$. -/
noncomputable def equalBarrierEndpoint (a w : Fin 3 → ℝ) : ℝ :=
  (a 0)⁻¹ + (a 1)⁻¹ + coordLower (a 2) (w 2) 0

theorem equalBarrierEndpoint_def (a w : Fin 3 → ℝ) :
    equalBarrierEndpoint a w = (a 0)⁻¹ + (a 1)⁻¹ + coordLower (a 2) (w 2) 0 := rfl

private lemma exists_weight_coordBarrier_zero {a : ℝ} (ha : 0 < a) :
    ∃ w₀ > 0, coordBarrier a w₀ = 0 := by
  refine ⟨a⁻¹ * Real.exp (a / 2 - 1), mul_pos (inv_pos.mpr ha) (Real.exp_pos _), ?_⟩
  rw [coordBarrier_def, one_div, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    Real.log_inv, Real.log_exp]; ring

private lemma two_zeros_between_downward_crossings {f : ℝ → ℝ}
    (hf : ∀ x < 0, DifferentiableAt ℝ f x) (hf' : ∀ x < 0, ContinuousAt (deriv f) x)
    {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx₂0 : x₂ < 0)
    (hfx₁ : f x₁ = 1) (hdx₁ : deriv f x₁ < 0) (hfx₂ : f x₂ = 1) (hdx₂ : deriv f x₂ < 0) :
    ∃ z₁ z₂ : ℝ, x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ deriv f z₁ = 0 ∧ deriv f z₂ = 0 ∧ 1 < f z₂ := by
  have hex_pos : ∃ y ∈ Ioo x₁ x₂, 0 < deriv f y := by
    by_contra! hall
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
      (fun y hy ↦ (hf y (hy.2.trans_lt hx₂0)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf y ((interior_subset hy).2.trans_lt hx₂0)).differentiableWithinAt)
      fun y hy ↦ hall y (by rwa [interior_Icc] at hy)
    obtain ⟨y, hy, hfy⟩ := exists_lt_right_of_deriv_neg h12 (hf x₁ (h12.trans hx₂0)) hdx₁
    linarith [hanti ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr h12.le) hy.2.le]
  obtain ⟨y, hy_Ioo, hy_pos⟩ := hex_pos
  obtain ⟨u₂, hu₂_Ioo, hfu₂⟩ := exists_gt_left_of_deriv_neg hy_Ioo.2 (hf x₂ hx₂0) hdx₂
  obtain ⟨z₂, hz₂_Icc, hz₂_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u₂, hu₂_Ioo.1.le, hu₂_Ioo.2.le⟩
    (fun z hz ↦ (hf z (hz.2.trans_lt hx₂0)).continuousAt.continuousWithinAt)
  have hz₂_gt1 : 1 < f z₂ :=
    (hfx₂ ▸ hfu₂).trans_le (hz₂_max ⟨hu₂_Ioo.1.le, hu₂_Ioo.2.le⟩)
  have hz₂_lt_x₂ : z₂ < x₂ := hz₂_Icc.2.lt_of_ne fun h ↦ by subst h; linarith
  have hz₂_gt_y : y < z₂ := hz₂_Icc.1.lt_of_ne' fun h_eq ↦ by
    obtain ⟨v, hv, hfv⟩ := exists_gt_right_of_deriv_pos hy_Ioo.2 (hf y (hy_Ioo.2.trans hx₂0)) hy_pos
    have hmax_v : f v ≤ f y := h_eq ▸ hz₂_max ⟨hv.1.le, hv.2.le⟩; linarith
  have hz₂_zero := (hz₂_max.isLocalMax (Icc_mem_nhds hz₂_gt_y hz₂_lt_x₂)).deriv_eq_zero
  obtain ⟨z₁, hz₁_Icc, hz₁_zero⟩ := intermediate_value_Icc hy_Ioo.1.le
    (fun z hz ↦ (hf' z (hz.2.trans_lt (hy_Ioo.2.trans hx₂b_aux))).continuousWithinAt)
    ⟨hdx₁.le, hy_pos.le⟩
  exact ⟨z₁, z₂, hz₁_Icc.1.lt_of_ne' (fun h ↦ by subst h; linarith),
    (hz₁_Icc.2.lt_of_ne fun h ↦ by subst h; linarith).trans hz₂_gt_y,
    hz₂_lt_x₂, hz₁_zero, hz₂_zero, hz₂_gt1⟩
where
  hx₂b_aux := hx₂0

private lemma exists_three_ordered_of_two_lt_ncard {s : Set ℝ} (hfin : s.Finite)
    (h3 : 3 ≤ s.ncard) : ∃ a b c : ℝ, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a < b ∧ b < c := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).mp (by omega)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3' | h3'
  · exact ⟨x, y, z, hx, hy, hz, h1, h3'⟩
  · exact ⟨x, z, y, hx, hz, hy, h2, h3'⟩
  · linarith
  · exact ⟨z, x, y, hz, hx, hy, h2, h1⟩
  · exact ⟨y, x, z, hy, hx, hz, h1, h2⟩
  · linarith
  · exact ⟨y, z, x, hy, hz, hx, h3', h2⟩
  · exact ⟨z, y, x, hz, hy, hx, h3', h1⟩

private lemma exists_three_ordered_of_infinite {s : Set ℝ} (hinf : s.Infinite) :
    ∃ a b c : ℝ, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a < b ∧ b < c := by
  obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq 3
  have ht_ncard : (t : Set ℝ).ncard = 3 := by rw [Set.ncard_coe_finset, ht_card]
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ :=
    exists_three_ordered_of_two_lt_ncard (Finset.finite_toSet t) (by omega)
  exact ⟨a, b, c, ht_sub ha, ht_sub hb, ht_sub hc, hab, hbc⟩

private lemma ncard_four_ge (z₁ z₂ z₃ z₄ : ℝ) (h12 : z₁ < z₂) (h23 : z₂ < z₃) (h34 : z₃ < z₄)
    {S : Set ℝ} (hfin : S.Finite) (hcard : S.ncard ≤ 3)
    (hz1 : z₁ ∈ S) (hz2 : z₂ ∈ S) (hz3 : z₃ ∈ S) (hz4 : z₄ ∈ S) : False := by
  have hsub : ({z₁, z₂, z₃, z₄} : Set ℝ) ⊆ S := by
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have hcard4 : ({z₁, z₂, z₃, z₄} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by
          simp only [mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨by linarith, by linarith, by linarith⟩),
      Set.ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨by linarith, by linarith⟩),
      Set.ncard_insert_of_notMem (by simp only [mem_singleton_iff]; linarith), Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub hfin; omega

/-- **Lemma 5, part 1**: in the ordered setup $\eta_0 = 0 < \eta_1$ with
$a_0, a_1 > 0$, $a_0^{-1} < a_1^{-1}$, and coordinate $2$ satisfying either $a_2 > 0$ with
$\eta_1 < \eta_2$ or $a_2 < 0$ with $0 < \mathrm{gramCyclicSum}\,a$, every stationary point
$\lambda < 0$ of `upperBranchSum a w 0` satisfies
`upperBranchSum a w 0 lam < equalBarrierEndpoint a w`. -/
theorem upperBranchSum_zero_lt_equalBarrierEndpoint_of_deriv_eq_zero {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha2_ne : a 2 ≠ 0)
    (hgram : 0 < gramCyclicSum a)
    (hη0 : coordBarrier (a 0) (w 0) = 0) (hη1 : 0 < coordBarrier (a 1) (w 1))
    (hη2 : 0 < a 2 → coordBarrier (a 1) (w 1) < coordBarrier (a 2) (w 2))
    (hα : (a 0)⁻¹ < (a 1)⁻¹)
    {lam : ℝ} (hlam : lam < 0) (h0 : deriv (upperBranchSum a w 0) lam = 0) :
    upperBranchSum a w 0 lam < equalBarrierEndpoint a w := by
  obtain ⟨w₁, hw₁_pos, hη₁_zero⟩ := exists_weight_coordBarrier_zero ha1
  let wEq : Fin 3 → ℝ := fun r ↦ if r = 1 then w₁ else w r
  have hwEq_pos : ∀ r, 0 < wEq r := fun r ↦ by
    dsimp [wEq]; split_ifs <;> [exact hw₁_pos; exact hw r]
  have hηEq2 : 0 < a 2 → 0 < coordBarrier (a 2) (wEq 2) := fun h2 ↦ hη1.trans (hη2 h2)
  have hSeq_eq : ∀ x, upperBranchSum a wEq 0 x = equalBarrierBranch a w x := fun x ↦ by
    rw [upperBranchSum_def, lowerComplementSum_def, fin3_sum_erase_eq, otherIndices_zero,
      equalBarrierBranch_def, show wEq 0 = w 0 from rfl, show wEq 1 = w₁ from rfl,
      show wEq 2 = w 2 from rfl, coordUpper_def, hη0, zero_sub,
      coordLower_of_pos ha1, hη₁_zero, zero_sub, add_assoc]
  have hSeq_zero : upperBranchSum a wEq 0 0 = equalBarrierEndpoint a w := by
    rw [hSeq_eq, equalBarrierBranch_def, equalBarrierEndpoint_def, neg_zero,
      upperBranch_zero, lowerBranch_zero, mul_one, mul_one]
  have hdomEq : ∀ x < 0, ∀ r ≠ (0 : Fin 3), 0 < a r → x < coordBarrier (a r) (wEq r) := by
    intro x hx r hr0 har; fin_cases r
    · contradiction
    · change x < coordBarrier (a 1) w₁; rwa [hη₁_zero]
    · exact hx.trans (hηEq2 har)
  obtain ⟨zEq, ⟨⟨hzEq_neg, hzEq_gt⟩, hzEq_B⟩, hzEq_uniq⟩ :=
    existsUnique_foldCurve_eq_of_barrier_zero (a := a) (w := wEq) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) ha0 (fun r _ ↦ hwEq_pos r) hgram ha1 ha2_ne
      hη₁_zero hηEq2 hα le_rfl
  have hzEq_deriv0 : deriv (upperBranchSum a wEq 0) zEq = 0 :=
    ((deriv_upperBranchSum_eq_zero_iff_foldCurve ha0 (fun r _ ↦ hwEq_pos r)
      (hdomEq zEq hzEq_neg)).mpr ⟨hzEq_gt, hzEq_B.trans hη0.symm⟩).2
  have huniq_zero : ∀ x < 0, deriv (upperBranchSum a wEq 0) x = 0 → x = zEq := fun x hx hdx ↦ by
    obtain ⟨hgt_x, hB_x⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve ha0
      (fun r _ ↦ hwEq_pos r) (hdomEq x hx)).mp ⟨hη0 ▸ hx, hdx⟩
    exact hzEq_uniq x ⟨⟨hx, hgt_x⟩, hB_x.trans hη0⟩
  have hSeq'_top : Tendsto (deriv (upperBranchSum a wEq 0)) (𝓝[<] 0) atTop := by
    have hρ2_cont : ContinuousAt (coordSlopeLower (a 2) (w 2)) 0 := by
      rcases lt_or_gt_of_ne ha2_ne with ha2_neg | ha2_pos
      · exact (hasDerivAt_coordSlopeLower_of_nonpos ha2_neg.le (hw 2) 0).continuousAt
      · exact (hasDerivAt_coordSlopeLower_of_pos ha2_pos (hηEq2 ha2_pos)).continuousAt
    refine ((tendsto_lower_sub_upper_slope_nhdsLT_zero hα).atTop_add
      (hρ2_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    rw [(hasDerivAt_upperBranchSum ha0 (fun r _ ↦ hwEq_pos r) (hη0 ▸ hx) (hdomEq x hx)).deriv,
      (hasDerivAt_lowerComplementSum (a := a) (w := wEq) (i := 0) (fun r _ ↦ hwEq_pos r)
        (hdomEq x hx)).deriv, fin3_sum_erase_eq, otherIndices_zero,
      show wEq 0 = w 0 from rfl, show wEq 1 = w₁ from rfl, show wEq 2 = w 2 from rfl,
      coordSlopeUpper_eq ha0 (hη0 ▸ hx), coordSlopeLower_of_pos ha1, hη0, hη₁_zero, zero_sub]
    ring
  have hSeq'_pos_gt : ∀ x ∈ Ioo zEq 0, 0 < deriv (upperBranchSum a wEq 0) x := by
    obtain ⟨p, hp_Ioo, hp_pos⟩ := (nhdsLT_neBot (0 : ℝ)).nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsLT hzEq_neg) (hSeq'_top.eventually_gt_atTop 0))
    intro x hx; by_contra! hle
    rcases lt_or_eq_of_le hle with hneg_x | h0_x
    · have hcont : ContinuousOn (deriv (upperBranchSum a wEq 0)) (Icc (min x p) (max x p)) :=
        fun y hy ↦ (hasDerivAt_deriv_upperBranchSum ha0 (fun r _ ↦ hwEq_pos r)
          (hη0 ▸ hy.2.trans_lt (max_lt hx.2 hp_Ioo.2))
          (hdomEq y (hy.2.trans_lt (max_lt hx.2 hp_Ioo.2)))).continuousAt.continuousWithinAt
      rcases le_total x p with hxp | hpx
      · obtain ⟨u, hu_Icc, hu0⟩ := intermediate_value_Icc hxp
          (by simpa [min_eq_left hxp, max_eq_right hxp] using hcont) ⟨hneg_x.le, hp_pos.le⟩
        exact (hx.1.trans_le hu_Icc.1).ne' (huniq_zero u (hu_Icc.2.trans_lt hp_Ioo.2) hu0)
      · obtain ⟨u, hu_Icc, hu0⟩ := intermediate_value_Icc' hpx
          (by simpa [min_eq_right hpx, max_eq_left hpx] using hcont) ⟨hneg_x.le, hp_pos.le⟩
        exact (hp_Ioo.1.trans_le hu_Icc.1).ne' (huniq_zero u (hu_Icc.2.trans_lt hx.2) hu0)
    · exact hx.1.ne' (huniq_zero x hx.2 h0_x)
  have hSeq'_neg_lt : ∀ x < zEq, deriv (upperBranchSum a wEq 0) x < 0 := by
    have hbot := tendsto_deriv_upperBranchSum_atBot (a := a) (i := 0) ha0 (fun r _ ↦ hwEq_pos r)
    obtain ⟨q, hq_lt, hq_neg⟩ := ((eventually_lt_atBot zEq).and
      (hbot.eventually (Iio_mem_nhds (neg_neg_of_pos (inv_pos.mpr ha0))))).exists
    intro x hx; by_contra! hge
    rcases lt_or_eq_of_le hge with hpos_x | h0_x
    · have hcont : ContinuousOn (deriv (upperBranchSum a wEq 0)) (Icc (min q x) (max q x)) :=
        fun y hy ↦ (hasDerivAt_deriv_upperBranchSum ha0 (fun r _ ↦ hwEq_pos r)
          (hη0 ▸ hy.2.trans_lt ((max_lt hq_lt hx).trans hzEq_neg))
          (hdomEq y (hy.2.trans_lt
            ((max_lt hq_lt hx).trans hzEq_neg)))).continuousAt.continuousWithinAt
      rcases le_total q x with hqx | hxq
      · obtain ⟨u, hu_Icc, hu0⟩ := intermediate_value_Icc hqx
          (by simpa [min_eq_left hqx, max_eq_right hqx] using hcont) ⟨hq_neg.le, hpos_x.le⟩
        exact (hu_Icc.2.trans_lt hx).ne (huniq_zero u ((hu_Icc.2.trans_lt hx).trans hzEq_neg) hu0)
      · obtain ⟨u, hu_Icc, hu0⟩ := intermediate_value_Icc' hxq
          (by simpa [min_eq_right hxq, max_eq_left hxq] using hcont) ⟨hq_neg.le, hpos_x.le⟩
        exact (hu_Icc.2.trans_lt hq_lt).ne
          (huniq_zero u ((hu_Icc.2.trans_lt hq_lt).trans hzEq_neg) hu0)
    · exact hx.ne (huniq_zero x (hx.trans hzEq_neg) h0_x.symm)
  have hdom_w : ∀ r ≠ (0 : Fin 3), 0 < a r → lam < coordBarrier (a r) (w r) := by
    intro r hr0 har; fin_cases r
    · contradiction
    · exact hlam.trans hη1
    · exact hlam.trans (hη1.trans (hη2 har))
  have hS_lt_Seq : upperBranchSum a w 0 lam < upperBranchSum a wEq 0 lam := by
    rw [hSeq_eq, equalBarrierBranch_def, upperBranchSum_def, lowerComplementSum_def,
      fin3_sum_erase_eq, otherIndices_zero, coordUpper_def, hη0, zero_sub, coordLower_of_pos ha1,
      add_assoc]
    have hL_lt := strictAntiOn_lowerBranch (neg_pos.mpr hlam).le
      (sub_pos.mpr (hlam.trans hη1)).le (by linarith)
    linarith [mul_lt_mul_of_pos_left hL_lt (inv_pos.mpr ha1)]
  have hS'_lt_Seq' : deriv (upperBranchSum a w 0) lam < deriv (upperBranchSum a wEq 0) lam := by
    rw [(hasDerivAt_upperBranchSum ha0 (fun r _ ↦ hw r) (hη0 ▸ hlam) hdom_w).deriv,
      (hasDerivAt_lowerComplementSum (fun r _ ↦ hw r) hdom_w).deriv,
      (hasDerivAt_upperBranchSum ha0 (fun r _ ↦ hwEq_pos r) (hη0 ▸ hlam) (hdomEq lam hlam)).deriv,
      (hasDerivAt_lowerComplementSum (fun r _ ↦ hwEq_pos r) (hdomEq lam hlam)).deriv,
      fin3_sum_erase_eq, fin3_sum_erase_eq, otherIndices_zero,
      show wEq 0 = w 0 from rfl, show wEq 1 = w₁ from rfl, show wEq 2 = w 2 from rfl,
      coordSlopeLower_of_pos ha1, coordSlopeLower_of_pos ha1, hη₁_zero, zero_sub]
    have hratio_lt := strictAntiOn_lowerBranch_div_one_sub (neg_pos.mpr hlam)
      (sub_pos.mpr (hlam.trans hη1)) (by linarith)
    linarith [mul_lt_mul_of_pos_left hratio_lt (inv_pos.mpr ha1)]
  have hSeq'_lam_pos : 0 < deriv (upperBranchSum a wEq 0) lam := by linarith
  have hzEq_lt_lam : zEq < lam := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · linarith [hSeq'_neg_lt lam hlt]
    · linarith [hzEq_deriv0]
  have hmono_Seq : StrictMonoOn (upperBranchSum a wEq 0) (Icc zEq 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc zEq 0)
      (continuous_upperBranchSum (fun r _ ↦ hwEq_pos r)).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact hSeq'_pos_gt x hx
  have hSeq_lt_V0 : upperBranchSum a wEq 0 lam < equalBarrierEndpoint a w := by
    rw [← hSeq_zero]
    exact hmono_Seq ⟨hzEq_lt_lam.le, hlam.le⟩ (right_mem_Icc.mpr hzEq_neg.le) hlam
  exact hS_lt_Seq.trans hSeq_lt_V0

/-- **Lemma 5, part 2**: whenever `upperBranchSum a w 1` has three
stationary points $z_1 < z_2 < z_3 < 0$, its height at $z_3$ exceeds `equalBarrierEndpoint a w`. -/
theorem equalBarrierEndpoint_lt_upperBranchSum_one_of_three_zeros {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha2_ne : a 2 ≠ 0)
    (hgram : 0 < gramCyclicSum a)
    (hη0 : coordBarrier (a 0) (w 0) = 0) (hη1 : 0 < coordBarrier (a 1) (w 1))
    (hη2 : 0 < a 2 → coordBarrier (a 1) (w 1) < coordBarrier (a 2) (w 2))
    {z₁ z₂ z₃ : ℝ} (h12 : z₁ < z₂) (h23 : z₂ < z₃) (hz₃0 : z₃ < 0)
    (hd₁ : deriv (upperBranchSum a w 1) z₁ = 0) (hd₂ : deriv (upperBranchSum a w 1) z₂ = 0)
    (hd₃ : deriv (upperBranchSum a w 1) z₃ = 0) :
    equalBarrierEndpoint a w < upperBranchSum a w 1 z₃ := by
  have hk02 : 0 < a 2 → coordBarrier (a 0) (w 0) < coordBarrier (a 2) (w 2) :=
    hη0.symm ▸ fun h2 ↦ hη1.trans (hη2 h2)
  obtain ⟨lamMin, hlamMin_lt, _, hfold_eq⟩ := exists_foldDomain_eq_Ioo (a := a) (w := w)
    (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) ha1
    (fun r _ ↦ hw r) ha0 hk02
  obtain ⟨hode, hβ⟩ := lowerPair_ode_and_delta_of_ordered (a := a) (w := w) (i := 1) (j := 0)
    (k := 2) (by decide) (by decide) (by decide) ha1 (fun r _ ↦ hw r) hgram ha0 ha2_ne hk02
  have hB_U := foldCurve_sign_on_U (a := a) (w := w) (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide) ha1 (fun r _ ↦ hw r) hk02 hfold_eq
  rw [hη0] at hlamMin_lt hfold_eq hode hβ hB_U
  have hdom1 : ∀ x < 0, ∀ r ≠ (1 : Fin 3), 0 < a r → x < coordBarrier (a r) (w r) :=
    fun x hx ↦ pair_dom_of_mem_erase (by decide) (hη0.symm ▸ hx) fun h2 ↦
      hx.trans (hη1.trans (hη2 h2))
  let U := Ioo lamMin 0
  have hmem_U : ∀ z < 0, deriv (upperBranchSum a w 1) z = 0 →
      z ∈ U ∧ foldCurve a w 1 z = coordBarrier (a 1) (w 1) := fun z hz0 hdz ↦ by
    obtain ⟨hgt, hB⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve ha1 (fun r _ ↦ hw r)
      (hdom1 z hz0)).mp ⟨hz0.trans hη1, hdz⟩
    exact ⟨(Set.ext_iff.mp hfold_eq z).mp ⟨hz0, hgt⟩, hB⟩
  obtain ⟨hz₁U, hBz₁⟩ := hmem_U z₁ (h12.trans (h23.trans hz₃0)) hd₁
  obtain ⟨hz₂U, hBz₂⟩ := hmem_U z₂ (h23.trans hz₃0) hd₂
  obtain ⟨hz₃U, hBz₃⟩ := hmem_U z₃ hz₃0 hd₃
  obtain ⟨_, hright⟩ := lowerPairK_lt_and_deriv_neg_of_three_solutions isOpen_Ioo
    (hode.mono fun _ hx ↦ hx.2) (fun x hx ↦ hβ x hx.2) hB_U hz₁U hz₂U hz₃U h12 h23 hBz₁ hBz₂ hBz₃
  have hH_anti : StrictAntiOn (foldCriticalHeight a w 1) (Ico z₃ 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico z₃ 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx_fold : x < 0 ∧ (a 1)⁻¹ < deriv (lowerComplementSum a w 1) x :=
        (Set.ext_iff.mp hfold_eq x).mpr ⟨hz₃U.1.trans_le hx.1, hx.2⟩
      exact (hasDerivAt_foldCriticalHeight ha1 (fun r _ ↦ hw r)
        (hdom1 x hx.2) hx_fold.2).continuousAt.continuousWithinAt
    · rw [interior_Ico] at hx
      have hxU : x ∈ U := ⟨hz₃U.1.trans hx.1, hx.2⟩
      have hx_fold : x < 0 ∧ (a 1)⁻¹ < deriv (lowerComplementSum a w 1) x :=
        (Set.ext_iff.mp hfold_eq x).mpr hxU
      rw [(hasDerivAt_foldCriticalHeight ha1 (fun r _ ↦ hw r) (hdom1 x hx.2) hx_fold.2).deriv]
      exact mul_neg_of_pos_of_neg (deriv_lowerComplementSum_pos (fun r _ ↦ hw r) (hdom1 x hx.2))
        (hright x hxU hx.1.le).2
  have hH_lim : Tendsto (foldCriticalHeight a w 1) (𝓝[<] 0) (𝓝 (equalBarrierEndpoint a w)) := by
    have hG2_lim : Tendsto (lowerComplementSum a w 1) (𝓝[<] 0)
        (𝓝 ((a 0)⁻¹ + coordLower (a 2) (w 2) 0)) := by
      have hc := ((continuous_lowerComplementSum (a := a) (w := w) (i := 1)
        (fun r _ ↦ hw r)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
      have hval : lowerComplementSum a w 1 0 = (a 0)⁻¹ + coordLower (a 2) (w 2) 0 := by
        rw [lowerComplementSum_def, fin3_sum_erase_eq, otherIndices_one,
          ← hη0, coordLower_coordBarrier ha0, add_comm]
      rwa [hval] at hc
    have hG2'_top := tendsto_deriv_lowerComplementSum_nhdsLT (a := a) (w := w)
      (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (fun r _ ↦ hw r) ha0 hk02
    rw [hη0] at hG2'_top
    have hUB_one := tendsto_quot_sub_const_one hG2'_top (a 1)⁻¹
    rw [show equalBarrierEndpoint a w = ((a 0)⁻¹ + coordLower (a 2) (w 2) 0) + (a 1)⁻¹ * 1 by
      rw [equalBarrierEndpoint_def]; ring]
    exact (hG2_lim.add (hUB_one.const_mul (a 1)⁻¹)).congr
      fun x ↦ (foldCriticalHeight_def a w 1 x).symm
  rw [upperBranchSum_eq_foldCriticalHeight_of_deriv_eq_zero ha1 (fun r _ ↦ hw r)
    (hz₃0.trans hη1) (hdom1 z₃ hz₃0) hd₃]
  let mid := z₃ / 2
  have hmid_gt : z₃ < mid := by dsimp [mid]; linarith
  have hmid_neg : mid < 0 := by dsimp [mid]; linarith
  have hlt_mid := hH_anti ⟨le_rfl, hz₃0⟩ ⟨hmid_gt.le, hmid_neg⟩ hmid_gt
  have hle_V0 : equalBarrierEndpoint a w ≤ foldCriticalHeight a w 1 mid := by
    by_contra! hgt_V0
    obtain ⟨y, hy_Ioo, hy_gt⟩ := (nhdsLT_neBot (0 : ℝ)).nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsLT hmid_neg) (hH_lim.eventually (Ioi_mem_nhds hgt_V0)))
    have hlt_y := hH_anti ⟨hmid_gt.le, hmid_neg⟩ ⟨(hmid_gt.trans hy_Ioo.1).le, hy_Ioo.2⟩ hy_Ioo.1
    change foldCriticalHeight a w 1 mid < foldCriticalHeight a w 1 y at hy_gt; linarith
  exact hle_V0.trans_lt hlt_mid

private lemma downward_crossing_bounds_of_ncard_zeros_le_three {f : ℝ → ℝ}
    (hf : ∀ x < 0, DifferentiableAt ℝ f x) (hf' : ∀ x < 0, ContinuousAt (deriv f) x)
    (hfin0 : { x : ℝ | x < 0 ∧ deriv f x = 0 }.Finite)
    (hcard0 : { x : ℝ | x < 0 ∧ deriv f x = 0 }.ncard ≤ 3) :
    let M := { x : ℝ | x < 0 ∧ f x = 1 ∧ deriv f x < 0 }
    M.Finite ∧ M.ncard ≤ 2 ∧
    (M.ncard = 2 → ∃ x₁ x₂ z₁ z₂ : ℝ, x₁ ∈ M ∧ x₂ ∈ M ∧
      x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ deriv f z₁ = 0 ∧ deriv f z₂ = 0 ∧ 1 < f z₂) := by
  intro M
  have hno_three : ∀ x₁ ∈ M, ∀ x₂ ∈ M, ∀ x₃ ∈ M, x₁ < x₂ → x₂ < x₃ → False := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h23
    obtain ⟨z₁, z₂, _, hz₁₂, hz₂x₂, hdz₁, hdz₂, _⟩ :=
      two_zeros_between_downward_crossings hf hf' h12 hx₂.1 hx₁.2.1 hx₁.2.2 hx₂.2.1 hx₂.2.2
    obtain ⟨z₃, z₄, hx₂z₃, hz₃₄, hz₄x₃, hdz₃, hdz₄, _⟩ :=
      two_zeros_between_downward_crossings hf hf' h23 hx₃.1 hx₂.2.1 hx₂.2.2 hx₃.2.1 hx₃.2.2
    exact ncard_four_ge z₁ z₂ z₃ z₄ hz₁₂ (hz₂x₂.trans hx₂z₃) hz₃₄ hfin0 hcard0
      ⟨(hz₁₂.trans hz₂x₂).trans hx₂.1, hdz₁⟩ ⟨hz₂x₂.trans hx₂.1, hdz₂⟩
      ⟨(hz₃₄.trans hz₄x₃).trans hx₃.1, hdz₃⟩ ⟨hz₄x₃.trans hx₃.1, hdz₄⟩
  have hM_fin : M.Finite := by
    by_contra hinf
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_ordered_of_infinite hinf
    exact hno_three a ha b hb c hc hab hbc
  have hM_le2 : M.ncard ≤ 2 := by
    by_contra! hgt2
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ :=
      exists_three_ordered_of_two_lt_ncard hM_fin (by omega)
    exact hno_three a ha b hb c hc hab hbc
  refine ⟨hM_fin, hM_le2, fun hcard2 ↦ ?_⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := (Set.one_lt_ncard_iff hM_fin).mp (by omega)
  rcases lt_or_gt_of_ne hne with h12 | h21
  · obtain ⟨z₁, z₂, hx₁z₁, hz₁₂, hz₂x₂, hdz₁, hdz₂, hfz₂⟩ :=
      two_zeros_between_downward_crossings hf hf' h12 hx₂.1 hx₁.2.1 hx₁.2.2 hx₂.2.1 hx₂.2.2
    exact ⟨x₁, x₂, z₁, z₂, hx₁, hx₂, hx₁z₁, hz₁₂, hz₂x₂, hdz₁, hdz₂, hfz₂⟩
  · obtain ⟨z₁, z₂, hx₂z₁, hz₁₂, hz₂x₁, hdz₁, hdz₂, hfz₂⟩ :=
      two_zeros_between_downward_crossings hf hf' h21 hx₁.1 hx₂.2.1 hx₂.2.2 hx₁.2.1 hx₁.2.2
    exact ⟨x₂, x₁, z₁, z₂, hx₂, hx₁, hx₂z₁, hz₁₂, hz₂x₁, hdz₁, hdz₂, hfz₂⟩

/-- **First-group bound** (`\eqref{eq:firstgroup}`): in the ordered setup $\eta_0 = 0 < \eta_1$ with
$S_0(0) \ne 1$, both $m_0$ and $m_1$ are finite, $m_0 + m_1 \le 2$, and $m_0 + m_1 = 2$ forces a
stationary point $z < 0$ of $S_0^{\mathrm{up}}$ with $1 < S_0^{\mathrm{up}}(z)$. -/
theorem first_group_branch_bound {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha2_ne : a 2 ≠ 0)
    (hgram : 0 < gramCyclicSum a)
    (hη0 : coordBarrier (a 0) (w 0) = 0) (hη1 : 0 < coordBarrier (a 1) (w 1))
    (hη2 : 0 < a 2 → coordBarrier (a 1) (w 1) < coordBarrier (a 2) (w 2))
    (hjunc : allLowerSum a w 0 ≠ 1) :
    let M₀ := { lam : ℝ | lam < 0 ∧ allLowerSum a w lam = 1 }
    let M₁ := { lam : ℝ | lam < 0 ∧ upperBranchSum a w 0 lam = 1 ∧
      deriv (upperBranchSum a w 0) lam < 0 }
    M₀.Finite ∧ M₁.Finite ∧ M₀.ncard + M₁.ncard ≤ 2 ∧
    (M₀.ncard + M₁.ncard = 2 → ∃ z < 0, deriv (upperBranchSum a w 0) z = 0 ∧
      1 < upperBranchSum a w 0 z) := by
  intro M₀ M₁
  have hdom_all : ∀ x ≤ (0 : ℝ), ∀ r, 0 < a r → x ≤ coordBarrier (a r) (w r) := by
    intro x hx r har; fin_cases r
    · exact hη0 ▸ hx
    · exact hx.trans hη1.le
    · exact hx.trans (hη1.trans (hη2 har)).le
  have hM₀_sub : M₀.Subsingleton := fun x hx y hy ↦
    allLowerSum_eq_one_subsingleton hw ⟨hdom_all x hx.1.le, hx.2⟩ ⟨hdom_all y hy.1.le, hy.2⟩
  have hM₀_fin := hM₀_sub.finite
  have hM₀_le1 := (Set.ncard_le_one hM₀_fin).mpr hM₀_sub
  have hdom0 : ∀ x < 0, ∀ r ≠ (0 : Fin 3), 0 < a r → x < coordBarrier (a r) (w r) :=
    fun x hx ↦ pair_dom_of_mem_erase (by decide) (hx.trans hη1) fun h2 ↦
      hx.trans (hη1.trans (hη2 h2))
  have hf : ∀ x < 0, DifferentiableAt ℝ (upperBranchSum a w 0) x := fun x hx ↦
    (hasDerivAt_upperBranchSum ha0 (fun r _ ↦ hw r) (hη0 ▸ hx) (hdom0 x hx)).differentiableAt
  have hf' : ∀ x < 0, ContinuousAt (deriv (upperBranchSum a w 0)) x := fun x hx ↦
    (hasDerivAt_deriv_upperBranchSum ha0 (fun r _ ↦ hw r) (hη0 ▸ hx) (hdom0 x hx)).continuousAt
  obtain ⟨hfin_z0, hcard_z0⟩ := finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero
    (a := a) (w := w) (i := 0) ha0 (fun r _ ↦ hw r) hgram
    (fun r hr0 ↦ by fin_cases r <;> [contradiction; exact ha1.ne'; exact ha2_ne])
    ⟨1, by decide, ha1⟩
    (fun j k hj0 hk0 hjk haj hak ↦ by
      fin_cases j <;> fin_cases k <;> (try contradiction)
      · exact (hη2 hak).ne
      · exact (hη2 haj).ne')
  have hzeros_eq : { x : ℝ | x < 0 ∧ deriv (upperBranchSum a w 0) x = 0 } =
      { lam : ℝ | lam < coordBarrier (a 0) (w 0) ∧
        (∀ r ≠ 0, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
        deriv (upperBranchSum a w 0) lam = 0 } := by
    ext x; simp only [Set.mem_ofPred_eq, hη0]
    exact ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, hdom0 x hx, hd⟩, fun ⟨hx, _, hd⟩ ↦ ⟨hx, hd⟩⟩
  rw [← hzeros_eq] at hfin_z0 hcard_z0
  obtain ⟨hM₁_fin, hM₁_le2, hM₁_eq2⟩ :=
    downward_crossing_bounds_of_ncard_zeros_le_three hf hf' hfin_z0 hcard_z0
  rcases lt_or_gt_of_ne hjunc with hS0_lt | hS0_gt
  · have hM₀_empty : M₀ = ∅ := by
      ext x; simp only [M₀, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx0, hx1⟩
      linarith [strictMonoOn_allLowerSum hw (hdom_all x hx0.le) (hdom_all 0 le_rfl) hx0]
    have hc0 : M₀.ncard = 0 := by rw [hM₀_empty, Set.ncard_empty]
    have hle2 : M₀.ncard + M₁.ncard ≤ 2 := by rw [hc0, zero_add]; exact hM₁_le2
    refine ⟨hM₀_fin, hM₁_fin, hle2, fun hsum ↦ ?_⟩
    have hcM1 : M₁.ncard = 2 := by rw [← Nat.zero_add M₁.ncard, ← hc0]; exact hsum
    obtain ⟨_, x₂, _, z₂, _, hx₂, _, _, hz₂x₂, _, hdz₂, hfz₂⟩ := hM₁_eq2 hcM1
    exact ⟨z₂, hz₂x₂.trans hx₂.1, hdz₂, hfz₂⟩
  · have hM₀_nonempty : M₀.Nonempty := by
      obtain ⟨u, hu_lt0, hu_lt1⟩ := ((eventually_lt_atBot (0 : ℝ)).and
        ((tendsto_allLowerSum_atBot (a := a) hw).eventually (Iio_mem_nhds zero_lt_one))).exists
      obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc hu_lt0.le
        (continuous_allLowerSum hw).continuousOn ⟨hu_lt1.le, hS0_gt.le⟩
      exact ⟨x, hx_Icc.2.lt_of_ne fun h ↦ by subst h; linarith, hx_eq⟩
    have hc0 : M₀.ncard = 1 := le_antisymm hM₀_le1 ((Set.ncard_pos hM₀_fin).mpr hM₀_nonempty)
    have hS1_zero : upperBranchSum a w 0 0 = allLowerSum a w 0 := by
      simpa [hη0] using upperBranchSum_coordBarrier (a := a) (w := w) ha0
    have hS1'_bot : Tendsto (deriv (upperBranchSum a w 0)) (𝓝[<] 0) atBot := by
      have hu_bot := tendsto_coordSlopeUpper_nhdsLT_coordBarrier ha0 (w 0)
      rw [hη0] at hu_bot
      have hG_cont : ContinuousAt (deriv (lowerComplementSum a w 0)) 0 :=
        (hasDerivAt_deriv_lowerComplementSum (fun r _ ↦ hw r)
          (by intro r hr0 har; fin_cases r <;>
            [contradiction; exact hη1; exact hη1.trans (hη2 har)])).continuousAt
      refine (hu_bot.atBot_add (hG_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      exact ((hasDerivAt_upperBranchSum ha0 (fun r _ ↦ hw r) (hη0 ▸ hy)
        (hdom0 y hy)).deriv).symm
    have hev_neg := hS1'_bot.eventually_lt_atBot 0
    rw [eventually_nhdsWithin_iff] at hev_neg
    obtain ⟨p_end, _, hpq_0, hpq_neg⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev_neg
    have hex_after : ∀ x₁ ∈ M₁, ∃ z₃ z₄ : ℝ,
        x₁ < z₃ ∧ z₃ < z₄ ∧ z₄ < 0 ∧ deriv (upperBranchSum a w 0) z₃ = 0 ∧
        deriv (upperBranchSum a w 0) z₄ = 0 ∧ 1 < upperBranchSum a w 0 z₄ := by
      intro x₁ hx₁
      let u_end := max x₁ p_end / 2
      have hu_neg : u_end < 0 := by have := max_lt hx₁.1 hpq_0.1; dsimp [u_end]; linarith
      have hu_gt_x₁ : x₁ < u_end := by
        have := le_max_left x₁ p_end; have := max_lt hx₁.1 hpq_0.1; dsimp [u_end]; linarith
      have hu_gt_p : p_end < u_end := by
        have := le_max_right x₁ p_end; have := max_lt hx₁.1 hpq_0.1; dsimp [u_end]; linarith
      have hanti_end : StrictAntiOn (upperBranchSum a w 0) (Icc u_end 0) :=
        strictAntiOn_of_deriv_neg (convex_Icc u_end 0)
          (continuous_upperBranchSum (fun r _ ↦ hw r)).continuousOn fun y hy ↦ by
            rw [interior_Icc] at hy; exact hpq_neg ⟨hu_gt_p.trans hy.1, hy.2.trans hpq_0.2⟩ hy.2
      have hfu_gt0 : upperBranchSum a w 0 0 < upperBranchSum a w 0 u_end :=
        hanti_end (left_mem_Icc.mpr hu_neg.le) (right_mem_Icc.mpr hu_neg.le) hu_neg
      obtain ⟨z₄, hz₄_Icc, hz₄_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨u_end, hu_gt_x₁.le, hu_neg.le⟩
        (continuous_upperBranchSum (fun r _ ↦ hw r)).continuousOn
      have hz₄_gt1 : 1 < upperBranchSum a w 0 z₄ :=
        hS0_gt.trans (hS1_zero ▸ hfu_gt0.trans_le (hz₄_max ⟨hu_gt_x₁.le, hu_neg.le⟩))
      have hz₄_gt_x₁ : x₁ < z₄ := hz₄_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith [hx₁.2.1]
      have hz₄_lt_0 : z₄ < 0 := hz₄_Icc.2.lt_of_ne fun h ↦ by
        have hle : upperBranchSum a w 0 u_end ≤ upperBranchSum a w 0 0 :=
          h ▸ hz₄_max ⟨hu_gt_x₁.le, hu_neg.le⟩
        linarith
      have hz₄_zero := (hz₄_max.isLocalMax (Icc_mem_nhds hz₄_gt_x₁ hz₄_lt_0)).deriv_eq_zero
      have hex_pos : ∃ y ∈ Ioo x₁ z₄, 0 < deriv (upperBranchSum a w 0) y := by
        by_contra! hall_le
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x₁ z₄)
          (continuous_upperBranchSum (fun r _ ↦ hw r)).continuousOn
          (fun y hy ↦ (hf y ((interior_subset hy).2.trans_lt hz₄_lt_0)).differentiableWithinAt)
          fun y hy ↦ hall_le y (by rwa [interior_Icc] at hy)
        linarith [hanti (left_mem_Icc.mpr hz₄_gt_x₁.le) (right_mem_Icc.mpr hz₄_gt_x₁.le)
          hz₄_gt_x₁.le, hx₁.2.1]
      obtain ⟨y, hy_Ioo, hy_pos⟩ := hex_pos
      obtain ⟨z₃, hz₃_Icc, hz₃_zero⟩ := intermediate_value_Icc hy_Ioo.1.le
        (fun t ht ↦ (hf' t (ht.2.trans_lt (hy_Ioo.2.trans hz₄_lt_0))).continuousWithinAt)
        ⟨hx₁.2.2.le, hy_pos.le⟩
      exact ⟨z₃, z₄, hz₃_Icc.1.lt_of_ne' (fun h ↦ by subst h; linarith [hx₁.2.2]),
        (hz₃_Icc.2.lt_of_ne fun h ↦ by subst h; linarith).trans hy_Ioo.2,
        hz₄_lt_0, hz₃_zero, hz₄_zero, hz₄_gt1⟩
    have hM₁_le1 : M₁.ncard ≤ 1 := by
      by_contra! hgt1
      obtain ⟨_, x₂, z₁, z₂, _, hx₂, _, hz₁₂, hz₂x₂, hdz₁, hdz₂, _⟩ :=
        hM₁_eq2 (le_antisymm hM₁_le2 hgt1)
      obtain ⟨z₃, z₄, hx₂z₃, hz₃₄, hz₄0, hdz₃, hdz₄, _⟩ := hex_after x₂ hx₂
      exact ncard_four_ge z₁ z₂ z₃ z₄ hz₁₂ (hz₂x₂.trans hx₂z₃) hz₃₄ hfin_z0 hcard_z0
        ⟨(hz₁₂.trans hz₂x₂).trans hx₂.1, hdz₁⟩ ⟨hz₂x₂.trans hx₂.1, hdz₂⟩
        ⟨hz₃₄.trans hz₄0, hdz₃⟩ ⟨hz₄0, hdz₄⟩
    have hle2 : M₀.ncard + M₁.ncard ≤ 2 := by rw [hc0]; exact Nat.add_le_add_left hM₁_le1 1
    refine ⟨hM₀_fin, hM₁_fin, hle2, fun hsum ↦ ?_⟩
    have hcM1 : M₁.ncard = 1 := by have h1 : 1 + M₁.ncard = 2 := hc0 ▸ hsum; omega
    obtain ⟨x₁, hx₁⟩ := (Set.ncard_pos hM₁_fin).mp (by rw [hcM1]; omega)
    obtain ⟨_, z₄, _, _, hz₄0, _, hdz₄, hfz₄⟩ := hex_after x₁ hx₁
    exact ⟨z₄, hz₄0, hdz₄, hfz₄⟩

/-- **Second-group bound** (`\eqref{eq:secondgroup}`): in the ordered setup $\eta_0 = 0 < \eta_1$,
the downward-crossing set $M_2$ is finite with `ncard ≤ 2`, improved to `ncard ≤ 1` when
`(a 1)⁻¹ < (a 0)⁻¹`; when `ncard = 2`, $S_1^{\mathrm{up}}$ has three stationary points
$z_1 < z_2 < z_3 < 0$ with $S_1^{\mathrm{up}}(z_3) < 1$. -/
theorem second_group_branch_bound {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha2_ne : a 2 ≠ 0)
    (hgram : 0 < gramCyclicSum a)
    (hη0 : coordBarrier (a 0) (w 0) = 0) (hη1 : 0 < coordBarrier (a 1) (w 1))
    (hη2 : 0 < a 2 → coordBarrier (a 1) (w 1) < coordBarrier (a 2) (w 2)) :
    let M₂ := { lam : ℝ | lam < 0 ∧ upperBranchSum a w 1 lam = 1 ∧
      deriv (upperBranchSum a w 1) lam < 0 }
    M₂.Finite ∧ M₂.ncard ≤ 2 ∧
    ((a 1)⁻¹ < (a 0)⁻¹ → M₂.ncard ≤ 1) ∧
    (M₂.ncard = 2 → ∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧ z₃ < 0 ∧
      deriv (upperBranchSum a w 1) z₁ = 0 ∧ deriv (upperBranchSum a w 1) z₂ = 0 ∧
      deriv (upperBranchSum a w 1) z₃ = 0 ∧ upperBranchSum a w 1 z₃ < 1) := by
  intro M₂
  have hdom1 : ∀ x < 0, ∀ r ≠ (1 : Fin 3), 0 < a r → x < coordBarrier (a r) (w r) :=
    fun x hx ↦ pair_dom_of_mem_erase (by decide) (hη0.symm ▸ hx) fun h2 ↦
      hx.trans (hη1.trans (hη2 h2))
  have hf : ∀ x < 0, DifferentiableAt ℝ (upperBranchSum a w 1) x := fun x hx ↦
    (hasDerivAt_upperBranchSum ha1 (fun r _ ↦ hw r) (hx.trans hη1) (hdom1 x hx)).differentiableAt
  have hf' : ∀ x < 0, ContinuousAt (deriv (upperBranchSum a w 1)) x := fun x hx ↦
    (hasDerivAt_deriv_upperBranchSum ha1 (fun r _ ↦ hw r) (hx.trans hη1) (hdom1 x hx)).continuousAt
  obtain ⟨hfin_z1, hcard_z1⟩ := finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero
    (a := a) (w := w) (i := 1) ha1 (fun r _ ↦ hw r) hgram
    (fun r hr1 ↦ by fin_cases r <;> [exact ha0.ne'; contradiction; exact ha2_ne])
    ⟨0, by decide, ha0⟩
    (fun j k hj1 hk1 hjk haj hak ↦ by
      fin_cases j <;> fin_cases k <;> (try contradiction)
      · exact (hη0.symm ▸ hη1.trans (hη2 hak)).ne
      · exact (hη0.symm ▸ hη1.trans (hη2 haj)).ne')
  have hzeros_eq : { x : ℝ | x < 0 ∧ deriv (upperBranchSum a w 1) x = 0 } =
      { lam : ℝ | lam < coordBarrier (a 1) (w 1) ∧
        (∀ r ≠ 1, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
        deriv (upperBranchSum a w 1) lam = 0 } := by
    ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hd⟩ ↦ ⟨hx.trans hη1, hdom1 x hx, hd⟩,
      fun ⟨_, hdom, hd⟩ ↦ ⟨hη0 ▸ hdom 0 (by decide) ha0, hd⟩⟩
  rw [← hzeros_eq] at hfin_z1 hcard_z1
  obtain ⟨hM₂_fin, hM₂_le2, hM₂_eq2⟩ :=
    downward_crossing_bounds_of_ncard_zeros_le_three hf hf' hfin_z1 hcard_z1
  refine ⟨hM₂_fin, hM₂_le2, fun hα10 ↦ ?_, fun hcard2 ↦ ?_⟩
  · by_contra! hgt1
    obtain ⟨_, _, z₁, z₂, _, hx₂, _, hz₁₂, hz₂x₂, hdz₁, hdz₂, _⟩ :=
      hM₂_eq2 (le_antisymm hM₂_le2 hgt1)
    obtain ⟨_, _, hz₀_uniq⟩ := existsUnique_foldCurve_eq_of_barrier_zero (a := a) (w := w)
      (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) ha1
      (fun r _ ↦ hw r) hgram ha0 ha2_ne hη0 (fun h2 ↦ hη1.trans (hη2 h2)) hα10 hη1.le
    have hz₁0 := (hz₁₂.trans hz₂x₂).trans hx₂.1
    have hz₂0 := hz₂x₂.trans hx₂.1
    obtain ⟨hgt₁, hB₁⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve ha1 (fun r _ ↦ hw r)
      (hdom1 z₁ hz₁0)).mp ⟨hz₁0.trans hη1, hdz₁⟩
    obtain ⟨hgt₂, hB₂⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve ha1 (fun r _ ↦ hw r)
      (hdom1 z₂ hz₂0)).mp ⟨hz₂0.trans hη1, hdz₂⟩
    linarith [hz₀_uniq z₁ ⟨⟨hz₁0, hgt₁⟩, hB₁⟩, hz₀_uniq z₂ ⟨⟨hz₂0, hgt₂⟩, hB₂⟩]
  · obtain ⟨_, x₂, z₁, z₂, _, hx₂, _, hz₁₂, hz₂x₂, hdz₁, hdz₂, _⟩ := hM₂_eq2 hcard2
    have hS2'_top : Tendsto (deriv (upperBranchSum a w 1)) (𝓝[<] 0) atTop := by
      have hG'_top := tendsto_deriv_lowerComplementSum_nhdsLT (a := a) (w := w)
        (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (fun r _ ↦ hw r) ha0
        (by rw [hη0]; exact fun h2 ↦ hη1.trans (hη2 h2))
      rw [hη0] at hG'_top
      have hu_cont : ContinuousAt (coordSlopeUpper (a 1) (w 1)) 0 :=
        (hasDerivAt_coordSlopeUpper ha1 hη1).continuousAt
      refine ((hu_cont.tendsto.mono_left nhdsWithin_le_nhds).add_atTop hG'_top).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      exact ((hasDerivAt_upperBranchSum ha1 (fun r _ ↦ hw r) (hy.trans hη1)
        (hdom1 y hy)).deriv).symm
    have hev_pos := hS2'_top.eventually_gt_atTop 0
    rw [eventually_nhdsWithin_iff] at hev_pos
    obtain ⟨p_end, _, hpq_0, hpq_pos⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev_pos
    let u_end := max x₂ p_end / 2
    have hu_neg : u_end < 0 := by have := max_lt hx₂.1 hpq_0.1; dsimp [u_end]; linarith
    have hu_gt_x₂ : x₂ < u_end := by
      have := le_max_left x₂ p_end; have := max_lt hx₂.1 hpq_0.1; dsimp [u_end]; linarith
    have hu_gt_p : p_end < u_end := by
      have := le_max_right x₂ p_end; have := max_lt hx₂.1 hpq_0.1; dsimp [u_end]; linarith
    obtain ⟨w_pt, hw_Ioo, hfw⟩ := exists_lt_right_of_deriv_neg hu_gt_x₂ (hf x₂ hx₂.1) hx₂.2.2
    obtain ⟨z₃, hz₃_Icc, hz₃_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨w_pt, hw_Ioo.1.le, hw_Ioo.2.le⟩ (continuous_upperBranchSum (fun r _ ↦ hw r)).continuousOn
    have hz₃_lt1 : upperBranchSum a w 1 z₃ < 1 :=
      (hz₃_min ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩).trans_lt (hx₂.2.1 ▸ hfw)
    have hz₃_gt_x₂ : x₂ < z₃ := hz₃_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith [hx₂.2.1]
    have hz₃_lt_u : z₃ < u_end := hz₃_Icc.2.lt_of_ne fun h ↦ by
      obtain ⟨v, hv, hfv⟩ := exists_lt_left_of_deriv_pos hu_gt_x₂ (hf u_end hu_neg)
        (hpq_pos ⟨hu_gt_p, hu_neg.trans hpq_0.2⟩ hu_neg)
      have hmin_v : upperBranchSum a w 1 u_end ≤ upperBranchSum a w 1 v :=
        h ▸ hz₃_min ⟨hv.1.le, hv.2.le⟩
      linarith
    exact ⟨z₁, z₂, z₃, hz₁₂, hz₂x₂.trans hz₃_gt_x₂, hz₃_lt_u.trans hu_neg, hdz₁, hdz₂,
      (hz₃_min.isLocalMin (Icc_mem_nhds hz₃_gt_x₂ hz₃_lt_u)).deriv_eq_zero, hz₃_lt1⟩

/-- **Joint three-branch bound** (`\eqref{eq:jointthree}`): in the ordered generic setup
$\eta_0 = 0 < \eta_1$ with $a_0 \ne a_1$ and $S_0(0) \ne 1$, $m_0 + m_1 + m_2 \le 3$. -/
theorem joint_three_branch_bound {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha2_ne : a 2 ≠ 0)
    (ha01 : a 0 ≠ a 1) (hgram : 0 < gramCyclicSum a)
    (hη0 : coordBarrier (a 0) (w 0) = 0) (hη1 : 0 < coordBarrier (a 1) (w 1))
    (hη2 : 0 < a 2 → coordBarrier (a 1) (w 1) < coordBarrier (a 2) (w 2))
    (hjunc : allLowerSum a w 0 ≠ 1) :
    let M₀ := { lam : ℝ | lam < 0 ∧ allLowerSum a w lam = 1 }
    let M₁ := { lam : ℝ | lam < 0 ∧ upperBranchSum a w 0 lam = 1 ∧
      deriv (upperBranchSum a w 0) lam < 0 }
    let M₂ := { lam : ℝ | lam < 0 ∧ upperBranchSum a w 1 lam = 1 ∧
      deriv (upperBranchSum a w 1) lam < 0 }
    M₀.Finite ∧ M₁.Finite ∧ M₂.Finite ∧ M₀.ncard + M₁.ncard + M₂.ncard ≤ 3 := by
  intro M₀ M₁ M₂
  obtain ⟨hM₀_fin, hM₁_fin, h01_le2, h01_eq2⟩ :=
    first_group_branch_bound hw ha0 ha1 ha2_ne hgram hη0 hη1 hη2 hjunc
  obtain ⟨hM₂_fin, hM₂_le2, hM₂_lt, hM₂_eq2⟩ :=
    second_group_branch_bound hw ha0 ha1 ha2_ne hgram hη0 hη1 hη2
  refine ⟨hM₀_fin, hM₁_fin, hM₂_fin, ?_⟩
  have hinv_ne : (a 0)⁻¹ ≠ (a 1)⁻¹ := fun h ↦ ha01 (inv_injective h)
  rcases lt_or_gt_of_ne hinv_ne with hα01 | hα10
  · by_contra! hgt3
    have h01_eq : M₀.ncard + M₁.ncard = 2 := by
      have : M₀.ncard + M₁.ncard ≤ 2 := h01_le2
      have : M₂.ncard ≤ 2 := hM₂_le2
      omega
    have h2_eq : M₂.ncard = 2 := by
      have : M₀.ncard + M₁.ncard ≤ 2 := h01_le2
      have : M₂.ncard ≤ 2 := hM₂_le2
      omega
    obtain ⟨z, hz0, hdz, hfz_gt1⟩ := h01_eq2 h01_eq
    obtain ⟨z₁, z₂, z₃, h12, h23, hz₃0, hd₁, hd₂, hd₃, hfz₃_lt1⟩ := hM₂_eq2 h2_eq
    have hlt_V0 := upperBranchSum_zero_lt_equalBarrierEndpoint_of_deriv_eq_zero
      hw ha0 ha1 ha2_ne hgram hη0 hη1 hη2 hα01 hz0 hdz
    have hV0_lt := equalBarrierEndpoint_lt_upperBranchSum_one_of_three_zeros
      hw ha0 ha1 ha2_ne hgram hη0 hη1 hη2 h12 h23 hz₃0 hd₁ hd₂ hd₃
    linarith
  · have h2_le1 : M₂.ncard ≤ 1 := hM₂_lt hα10
    have h01_le : M₀.ncard + M₁.ncard ≤ 2 := h01_le2
    omega

end EqualBarrierAndJointBounds

/-! ### 2. Unshifted permutation-invariant generic branch-count bounds -/

section GenericBranchCounts

/-- Minimum coordinate barrier $\eta_{\min}$ among positive coefficients $a_r > 0$. -/
noncomputable def ηMin (a w : Fin 3 → ℝ) (hpos : ∃ r, 0 < a r) : ℝ :=
  (Finset.univ.filter (fun r ↦ 0 < a r)).inf'
    (let ⟨r, hr⟩ := hpos; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
    (fun r ↦ coordBarrier (a r) (w r))

theorem ηMin_def (a w : Fin 3 → ℝ) (hpos : ∃ r, 0 < a r) :
    ηMin a w hpos = (Finset.univ.filter (fun r ↦ 0 < a r)).inf'
      (let ⟨r, hr⟩ := hpos; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
      (fun r ↦ coordBarrier (a r) (w r)) := rfl

@[simp]
theorem ηMin_congr_proof (a w : Fin 3 → ℝ) (h₁ h₂ : ∃ r, 0 < a r) :
    ηMin a w h₁ = ηMin a w h₂ := rfl

theorem exists_pos_of_obtuse {a : Fin 3 → ℝ}
    (hobt : ∃ k, a k < 0 ∧ ∀ r ≠ k, 0 < a r) : ∃ r, 0 < a r := by
  obtain ⟨k, _, hpos⟩ := hobt
  exact ⟨(otherIndices k).1, hpos _ (distinct_of_otherIndices k).1.symm⟩

theorem ηMin_le {a w : Fin 3 → ℝ} (hpos : ∃ r, 0 < a r) {r : Fin 3} (har : 0 < a r) :
    ηMin a w hpos ≤ coordBarrier (a r) (w r) :=
  Finset.inf'_le (fun r ↦ coordBarrier (a r) (w r))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩)

theorem exists_eq_ηMin (a w : Fin 3 → ℝ) (hpos : ∃ r, 0 < a r) :
    ∃ r, 0 < a r ∧ coordBarrier (a r) (w r) = ηMin a w hpos := by
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_inf'
    (let ⟨r, hr⟩ := hpos; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
    (fun r ↦ coordBarrier (a r) (w r))
  exact ⟨r, (Finset.mem_filter.mp hr_mem).2, hr_eq.symm⟩

/-- All-lower downward-crossing set $m_0$ below $\eta$. -/
def mZero (a w : Fin 3 → ℝ) (η : ℝ) : Set ℝ := { lam : ℝ | lam < η ∧ allLowerSum a w lam = 1 }

theorem mZero_def (a w : Fin 3 → ℝ) (η : ℝ) :
    mZero a w η = { lam : ℝ | lam < η ∧ allLowerSum a w lam = 1 } := rfl

/-- Upper-branch downward-crossing set $m_r$ below $\eta$. -/
noncomputable def mUpper (a w : Fin 3 → ℝ) (r : Fin 3) (η : ℝ) : Set ℝ :=
  { lam : ℝ | lam < η ∧ upperBranchSum a w r lam = 1 ∧ deriv (upperBranchSum a w r) lam < 0 }

theorem mUpper_def (a w : Fin 3 → ℝ) (r : Fin 3) (η : ℝ) : mUpper a w r η =
    { lam : ℝ | lam < η ∧ upperBranchSum a w r lam = 1 ∧
      deriv (upperBranchSum a w r) lam < 0 } := rfl

private lemma coordBarrier_mul_exp {a w : ℝ} (ha : a ≠ 0) (hw : 0 < w) (c : ℝ) :
    coordBarrier a (w * Real.exp c) = coordBarrier a w - c := by
  rw [coordBarrier_def, coordBarrier_def, one_div, one_div, Real.log_inv, Real.log_inv,
    show a * (w * Real.exp c) = (a * w) * Real.exp c by ring,
    Real.log_mul (mul_ne_zero ha hw.ne') (Real.exp_ne_zero c), Real.log_exp]; ring

private lemma coordLower_mul_exp {a w : ℝ} (hw : 0 < w) (c lam : ℝ) :
    coordLower a (w * Real.exp c) (lam - c) = coordLower a w lam := by
  rcases lt_or_ge 0 a with ha | ha
  · rw [coordLower_of_pos ha, coordLower_of_pos ha, coordBarrier_mul_exp ha.ne' hw c]; ring_nf
  · have hpos := coordLower_pos (a := a) (w := w) hw lam
    have hsp := coordLower_spec_of_nonpos ha hw lam
    refine ((coord_eq_iff_of_nonpos ha (mul_pos hw (Real.exp_pos c))).mp ⟨hpos, ?_⟩).symm
    rw [div_mul_eq_div_div, Real.log_div (div_pos hpos hw).ne' (Real.exp_ne_zero c), Real.log_exp]
    linarith

private lemma coordUpper_mul_exp {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (c lam : ℝ) :
    coordUpper a (w * Real.exp c) (lam - c) = coordUpper a w lam := by
  rw [coordUpper_def, coordUpper_def, coordBarrier_mul_exp ha.ne' hw c]; ring_nf

private lemma allLowerSum_shift {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) (c lam : ℝ) :
    allLowerSum a (fun r ↦ w r * Real.exp c) (lam - c) = allLowerSum a w lam := by
  simp only [allLowerSum_def, coordLower_mul_exp (hw _)]

private lemma upperBranchSum_shift {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) {r : Fin 3}
    (har : 0 < a r) (c lam : ℝ) :
    upperBranchSum a (fun k ↦ w k * Real.exp c) r (lam - c) = upperBranchSum a w r lam := by
  rw [upperBranchSum_def, upperBranchSum_def, lowerComplementSum_def, lowerComplementSum_def,
    coordUpper_mul_exp har (hw r)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ coordLower_mul_exp (hw j) c lam

private lemma deriv_upperBranchSum_shift {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) {r : Fin 3}
    (har : 0 < a r) (c lam : ℝ) :
    deriv (upperBranchSum a (fun k ↦ w k * Real.exp c) r) (lam - c) =
      deriv (upperBranchSum a w r) lam := by
  have heq : (fun x ↦ upperBranchSum a (fun k ↦ w k * Real.exp c) r (x - c)) =
      upperBranchSum a w r := funext (upperBranchSum_shift hw har c)
  rw [← heq]
  exact (deriv_comp_sub_const (upperBranchSum a (fun k ↦ w k * Real.exp c) r) c lam).symm

private lemma allLowerSum_perm (σ : Equiv.Perm (Fin 3)) (a w : Fin 3 → ℝ) (lam : ℝ) :
    allLowerSum (a ∘ σ) (w ∘ σ) lam = allLowerSum a w lam := by
  rw [allLowerSum_def, allLowerSum_def]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma upperBranchSum_perm (σ : Equiv.Perm (Fin 3)) (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    upperBranchSum (a ∘ σ) (w ∘ σ) i lam = upperBranchSum a w (σ i) lam := by
  rw [upperBranchSum_def, upperBranchSum_def, lowerComplementSum_def, lowerComplementSum_def]
  congr 1
  obtain ⟨h1, h2, h3⟩ := distinct_of_otherIndices i
  have h1' : σ i ≠ σ (otherIndices i).1 := σ.injective.ne h1
  have h2' : σ i ≠ σ (otherIndices i).2 := σ.injective.ne h2
  have h3' : σ (otherIndices i).1 ≠ σ (otherIndices i).2 := σ.injective.ne h3
  rw [fin3_sum_erase_eq, fin3_erase_eq_of_distinct h1' h2' h3', Finset.sum_pair h3']; rfl

private lemma deriv_upperBranchSum_perm (σ : Equiv.Perm (Fin 3)) (a w : Fin 3 → ℝ)
    (i : Fin 3) (lam : ℝ) :
    deriv (upperBranchSum (a ∘ σ) (w ∘ σ) i) lam = deriv (upperBranchSum a w (σ i)) lam := by
  rw [show upperBranchSum (a ∘ σ) (w ∘ σ) i = upperBranchSum a w (σ i) from
    funext (upperBranchSum_perm σ a w i)]

private lemma gramCyclicSum_perm_equiv (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    gramCyclicSum (a ∘ σ) = gramCyclicSum a := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rw [gramCyclicSum_apply, gramCyclicSum_perm3 h01 h02 h12]; rfl

private lemma mZero_shift_eq (a : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) (η : ℝ) :
    mZero a (fun r ↦ w r * Real.exp η) 0 = (fun x ↦ x - η) '' mZero a w η := by
  ext y; simp only [mZero_def, Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hy0, hsum⟩ ↦ ⟨y + η, ⟨by linarith, ?_⟩, by ring⟩, ?_⟩
  · have h := (allLowerSum_shift (a := a) hw η (y + η)).symm
    rwa [add_sub_cancel_right, hsum] at h
  · rintro ⟨x, ⟨hxη, hsum⟩, rfl⟩; exact ⟨by linarith, (allLowerSum_shift hw η x).trans hsum⟩

private lemma mUpper_shift_eq (a : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) {r : Fin 3}
    (har : 0 < a r) (η : ℝ) :
    mUpper a (fun k ↦ w k * Real.exp η) r 0 = (fun x ↦ x - η) '' mUpper a w r η := by
  ext y; simp only [mUpper_def, Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hy0, hsum, hd⟩ ↦ ⟨y + η, ⟨by linarith, ?_, ?_⟩, by ring⟩, ?_⟩
  · have h := (upperBranchSum_shift (a := a) hw har η (y + η)).symm
    rwa [add_sub_cancel_right, hsum] at h
  · have h := (deriv_upperBranchSum_shift (a := a) hw har η (y + η)).symm
    rw [add_sub_cancel_right] at h; rwa [h]
  · rintro ⟨x, ⟨hxη, hsum, hd⟩, rfl⟩
    exact ⟨by linarith, (upperBranchSum_shift hw har η x).trans hsum,
      (deriv_upperBranchSum_shift hw har η x).symm ▸ hd⟩

private lemma mk_perm3 (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = x ∧ σ 1 = y ∧ σ 2 = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> (try contradiction)
  · exact ⟨Equiv.refl _, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2, rfl, rfl, rfl⟩

private lemma exists_perm_of_obtuse {a w : Fin 3 → ℝ}
    (hobt : ∃ k, a k < 0 ∧ ∀ r ≠ k, 0 < a r)
    (hgen : ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      a i ≠ a j ∧ coordBarrier (a i) (w i) ≠ coordBarrier (a j) (w j)) :
    ∃ σ : Equiv.Perm (Fin 3), 0 < (a ∘ σ) 0 ∧ 0 < (a ∘ σ) 1 ∧ (a ∘ σ) 2 < 0 ∧
      (a ∘ σ) 0 ≠ (a ∘ σ) 1 ∧
      coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0) < coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1) := by
  obtain ⟨k, hk_neg, hpos⟩ := hobt
  let p := (otherIndices k).1; let q := (otherIndices k).2
  obtain ⟨hkp, hkq, hpq⟩ := distinct_of_otherIndices k
  have hap := hpos p hkp.symm; have haq := hpos q hkq.symm
  obtain ⟨hpq_a, hpq_η⟩ := hgen p q hpq hap haq
  rcases lt_or_gt_of_ne hpq_η with hη | hη
  · obtain ⟨σ, h0, h1, h2⟩ := mk_perm3 p q k hpq hkp.symm hkq.symm
    refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.comp_apply, h0, h1, h2]
    exacts [hap, haq, hk_neg, hpq_a, hη]
  · obtain ⟨σ, h0, h1, h2⟩ := mk_perm3 q p k hpq.symm hkq.symm hkp.symm
    refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.comp_apply, h0, h1, h2]
    exacts [haq, hap, hk_neg, hpq_a.symm, hη]

private lemma exists_perm_of_acute {a w : Fin 3 → ℝ}
    (hinj_a : Function.Injective a)
    (hinj_η : Function.Injective (fun r ↦ coordBarrier (a r) (w r))) :
    ∃ σ : Equiv.Perm (Fin 3), (a ∘ σ) 0 ≠ (a ∘ σ) 1 ∧
      coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0) < coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1) ∧
      coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1) < coordBarrier ((a ∘ σ) 2) ((w ∘ σ) 2) := by
  let η : Fin 3 → ℝ := fun r ↦ coordBarrier (a r) (w r)
  have hlt : ∀ x y : Fin 3, x ≠ y → η x < η y ∨ η y < η x := fun x y hxy ↦
    lt_or_gt_of_ne (hinj_η.ne hxy)
  have h01 := hlt 0 1 (by decide); have h02 := hlt 0 2 (by decide); have h12 := hlt 1 2 (by decide)
  rcases h01 with h01 | h10 <;> rcases h02 with h02 | h20 <;> rcases h12 with h12 | h21
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 0 1 2 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h01, h12]
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 0 2 1 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h02, h21]
  · linarith
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 2 0 1 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h20, h01]
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 1 0 2 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h10, h02]
  · linarith
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 1 2 0 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h12, h20]
  · obtain ⟨σ, s0, s1, s2⟩ := mk_perm3 2 1 0 (by decide) (by decide) (by decide)
    refine ⟨σ, hinj_a.ne (by rw [s0, s1]; decide), ?_, ?_⟩ <;>
      simp only [Function.comp_apply, s0, s1, s2]; exacts [h21, h10]

private lemma shift_mZero_finite_and_ncard {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r)
    (σ : Equiv.Perm (Fin 3)) (η_min : ℝ)
    (hfin : (mZero (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) 0).Finite) :
    (mZero a w η_min).Finite ∧ (mZero a w η_min).ncard =
      (mZero (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) 0).ncard := by
  have him := mZero_shift_eq (a ∘ σ) (fun r ↦ hw (σ r)) η_min
  have hperm : mZero (a ∘ σ) (w ∘ σ) η_min = mZero a w η_min := by
    ext x; simp only [mZero_def, Set.mem_ofPred_eq, allLowerSum_perm]
  change mZero (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) 0 =
    (fun x ↦ x - η_min) '' mZero (a ∘ σ) (w ∘ σ) η_min at him
  rw [hperm] at him
  exact ⟨(Set.finite_image_iff sub_left_injective.injOn).mp (him ▸ hfin),
    by rw [him, Set.ncard_image_of_injective _ sub_left_injective]⟩

private lemma shift_mUpper_finite_and_ncard {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r)
    (σ : Equiv.Perm (Fin 3)) {i : Fin 3} (hai : 0 < a (σ i)) (η_min : ℝ)
    (hfin : (mUpper (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) i 0).Finite) :
    (mUpper a w (σ i) η_min).Finite ∧ (mUpper a w (σ i) η_min).ncard =
      (mUpper (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) i 0).ncard := by
  have him := mUpper_shift_eq (a ∘ σ) (fun r ↦ hw (σ r)) (r := i) hai η_min
  have hperm : mUpper (a ∘ σ) (w ∘ σ) i η_min = mUpper a w (σ i) η_min := by
    ext x; simp only [mUpper_def, Set.mem_ofPred_eq, upperBranchSum_perm, deriv_upperBranchSum_perm]
  change mUpper (a ∘ σ) (fun r ↦ (w ∘ σ) r * Real.exp η_min) i 0 =
    (fun x ↦ x - η_min) '' mUpper (a ∘ σ) (w ∘ σ) i η_min at him
  rw [hperm] at him
  exact ⟨(Set.finite_image_iff sub_left_injective.injOn).mp (him ▸ hfin),
    by rw [him, Set.ncard_image_of_injective _ sub_left_injective]⟩

/-- **Unshifted obtuse generic branch-count bound**: in the obtuse generic regime with one
negative coefficient $a_k < 0$ and two positive coefficients $a_i, a_j > 0$
($0 < \mathrm{gramCyclicSum}\,a$), distinct $a_i \ne a_j$ and distinct barriers $\eta_i \ne \eta_j$
for the positive coordinates, and non-junction $S_0(\eta_{\min}) \ne 1$, all crossing sets below
$\eta_{\min}$ are finite and
`mZero.ncard + ∑ r ∈ univ.filter (0 < a ·), (mUpper r).ncard ≤ 3`. -/
theorem obtuse_generic_branch_bound {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (hgram : 0 < gramCyclicSum a)
    (hobt : ∃ k, a k < 0 ∧ ∀ r ≠ k, 0 < a r)
    (hgen : ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      a i ≠ a j ∧ coordBarrier (a i) (w i) ≠ coordBarrier (a j) (w j))
    (hjunc : allLowerSum a w (ηMin a w (exists_pos_of_obtuse hobt)) ≠ 1) :
    let η_min := ηMin a w (exists_pos_of_obtuse hobt)
    (mZero a w η_min).Finite ∧ (∀ r, 0 < a r → (mUpper a w r η_min).Finite) ∧
      (mZero a w η_min).ncard +
        ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < a r), (mUpper a w r η_min).ncard ≤ 3 := by
  intro η_min
  let hpos := exists_pos_of_obtuse hobt
  obtain ⟨σ, ha0, ha1, ha2, ha01, hη01⟩ := exists_perm_of_obtuse hobt hgen
  have hηmin_eq : η_min = coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0) := by
    apply le_antisymm (ηMin_le hpos ha0)
    obtain ⟨r, har, hr_eq⟩ := exists_eq_ηMin a w hpos; rw [← hr_eq]
    obtain ⟨y, rfl⟩ := σ.surjective r
    fin_cases y <;> [exact le_rfl; exact hη01.le; exact absurd har ha2.not_gt]
  let w' : Fin 3 → ℝ := fun r ↦ (w ∘ σ) r * Real.exp η_min
  have hw' : ∀ r, 0 < w' r := fun r ↦ mul_pos (hw (σ r)) (Real.exp_pos η_min)
  have hη'0 : coordBarrier ((a ∘ σ) 0) (w' 0) = 0 := by
    change coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0 * Real.exp η_min) = 0
    rw [coordBarrier_mul_exp (a := (a ∘ σ) 0) (w := (w ∘ σ) 0) ha0.ne' (hw (σ 0)) η_min,
      ← hηmin_eq, sub_self]
  have hη'1 : 0 < coordBarrier ((a ∘ σ) 1) (w' 1) := by
    change 0 < coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1 * Real.exp η_min)
    rw [coordBarrier_mul_exp (a := (a ∘ σ) 1) (w := (w ∘ σ) 1) ha1.ne' (hw (σ 1)) η_min,
      hηmin_eq]; exact sub_pos.mpr hη01
  have hη'2 : 0 < (a ∘ σ) 2 →
      coordBarrier ((a ∘ σ) 1) (w' 1) < coordBarrier ((a ∘ σ) 2) (w' 2) :=
    fun h ↦ (ha2.not_gt h).elim
  have hjunc' : allLowerSum (a ∘ σ) w' 0 ≠ 1 := by
    have h1 := allLowerSum_shift (a := a ∘ σ) (fun r ↦ hw (σ r)) η_min η_min
    rw [sub_self] at h1
    change allLowerSum (a ∘ σ) w' 0 = allLowerSum (a ∘ σ) (w ∘ σ) η_min at h1
    rwa [h1, allLowerSum_perm]
  obtain ⟨hM₀_fin, hM₁_fin, hM₂_fin, hbound⟩ := joint_three_branch_bound hw' ha0 ha1 ha2.ne ha01
    (by rwa [gramCyclicSum_perm_equiv]) hη'0 hη'1 hη'2 hjunc'
  obtain ⟨hfin0, hcard0⟩ := shift_mZero_finite_and_ncard hw σ η_min hM₀_fin
  obtain ⟨hfin_u0, hcard_u0⟩ := shift_mUpper_finite_and_ncard hw σ ha0 η_min hM₁_fin
  obtain ⟨hfin_u1, hcard_u1⟩ := shift_mUpper_finite_and_ncard hw σ ha1 η_min hM₂_fin
  have hfilt : Finset.univ.filter (fun r ↦ 0 < a r) = {σ 0, σ 1} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨y, rfl⟩ := σ.surjective r; fin_cases y
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha0⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ha1⟩
    · refine ⟨fun h ↦ (ha2.not_gt h).elim, ?_⟩
      rintro (h | h) <;> [exact absurd (σ.injective h) (by decide);
        exact absurd (σ.injective h) (by decide)]
  refine ⟨hfin0, fun r har ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp (hfilt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩) with
      rfl | hr1
    · exact hfin_u0
    · rw [Finset.mem_singleton.mp hr1]; exact hfin_u1
  · rw [hfilt, Finset.sum_pair (σ.injective.ne (by decide)), hcard0, hcard_u0, hcard_u1]
    change (mZero (a ∘ σ) w' 0).ncard +
      ((mUpper (a ∘ σ) w' 0 0).ncard + (mUpper (a ∘ σ) w' 1 0).ncard) ≤ 3
    rw [← add_assoc]; exact hbound

/-- **Unshifted acute generic branch-count bound**: in the acute generic regime ($a_r > 0$,
$w_r > 0$, injective coefficients $a$ and barriers $\eta$, and non-junction
$S_0(\eta_{\min}) \ne 1$), all crossing sets below $\eta_{\min}$ are finite and
`mZero.ncard + ∑ r : Fin 3, (mUpper r).ncard ≤ 4`. -/
theorem acute_generic_branch_bound {a w : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (ha : ∀ r, 0 < a r)
    (hinj_a : Function.Injective a)
    (hinj_η : Function.Injective (fun r ↦ coordBarrier (a r) (w r)))
    (hjunc : allLowerSum a w (ηMin a w ⟨0, ha 0⟩) ≠ 1) :
    let η_min := ηMin a w ⟨0, ha 0⟩
    (mZero a w η_min).Finite ∧ (∀ r, (mUpper a w r η_min).Finite) ∧
      (mZero a w η_min).ncard + ∑ r : Fin 3, (mUpper a w r η_min).ncard ≤ 4 := by
  intro η_min
  obtain ⟨σ, ha01, hη01, hη12⟩ := exists_perm_of_acute hinj_a hinj_η
  have hηmin_eq : η_min = coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0) := by
    apply le_antisymm (ηMin_le ⟨0, ha 0⟩ (ha (σ 0)))
    obtain ⟨r, _, hr_eq⟩ := exists_eq_ηMin a w ⟨0, ha 0⟩; rw [← hr_eq]
    obtain ⟨y, rfl⟩ := σ.surjective r
    fin_cases y <;> [exact le_rfl; exact hη01.le; exact (hη01.trans hη12).le]
  let w' : Fin 3 → ℝ := fun r ↦ (w ∘ σ) r * Real.exp η_min
  have hw' : ∀ r, 0 < w' r := fun r ↦ mul_pos (hw (σ r)) (Real.exp_pos η_min)
  have hη'0 : coordBarrier ((a ∘ σ) 0) (w' 0) = 0 := by
    change coordBarrier ((a ∘ σ) 0) ((w ∘ σ) 0 * Real.exp η_min) = 0
    rw [coordBarrier_mul_exp (a := (a ∘ σ) 0) (w := (w ∘ σ) 0) (ha (σ 0)).ne' (hw (σ 0)) η_min,
      ← hηmin_eq, sub_self]
  have hη'1 : 0 < coordBarrier ((a ∘ σ) 1) (w' 1) := by
    change 0 < coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1 * Real.exp η_min)
    rw [coordBarrier_mul_exp (a := (a ∘ σ) 1) (w := (w ∘ σ) 1) (ha (σ 1)).ne' (hw (σ 1)) η_min,
      hηmin_eq]; exact sub_pos.mpr hη01
  have hη'2 : 0 < (a ∘ σ) 2 →
      coordBarrier ((a ∘ σ) 1) (w' 1) < coordBarrier ((a ∘ σ) 2) (w' 2) := fun _ ↦ by
    change coordBarrier ((a ∘ σ) 1) ((w ∘ σ) 1 * Real.exp η_min) <
      coordBarrier ((a ∘ σ) 2) ((w ∘ σ) 2 * Real.exp η_min)
    rw [coordBarrier_mul_exp (a := (a ∘ σ) 1) (w := (w ∘ σ) 1) (ha (σ 1)).ne' (hw (σ 1)) η_min,
      coordBarrier_mul_exp (a := (a ∘ σ) 2) (w := (w ∘ σ) 2) (ha (σ 2)).ne' (hw (σ 2)) η_min]
    exact sub_lt_sub_right hη12 _
  have hgram' : 0 < gramCyclicSum (a ∘ σ) := by
    rw [gramCyclicSum_apply]
    exact add_pos (add_pos (mul_pos (ha _) (ha _)) (mul_pos (ha _) (ha _))) (mul_pos (ha _) (ha _))
  have hjunc' : allLowerSum (a ∘ σ) w' 0 ≠ 1 := by
    have h1 := allLowerSum_shift (a := a ∘ σ) (fun r ↦ hw (σ r)) η_min η_min
    rw [sub_self] at h1
    change allLowerSum (a ∘ σ) w' 0 = allLowerSum (a ∘ σ) (w ∘ σ) η_min at h1
    rwa [h1, allLowerSum_perm]
  obtain ⟨hM₀_fin, hM₁_fin, hM₂_fin, hbound⟩ := joint_three_branch_bound hw' (ha (σ 0)) (ha (σ 1))
    (ha (σ 2)).ne' ha01 hgram' hη'0 hη'1 hη'2 hjunc'
  have hmax2 : ∀ j ≠ (2 : Fin 3),
      coordBarrier ((a ∘ σ) j) ((w ∘ σ) j) < coordBarrier ((a ∘ σ) 2) ((w ∘ σ) 2) := by
    intro j hj2; fin_cases j <;> [exact hη01.trans hη12; exact hη12; contradiction]
  obtain ⟨_, _, hM₃_fin, hM₃_le1⟩ :=
    last_acute_branch_bounds (fun r ↦ ha (σ r)) (fun r ↦ hw (σ r)) hmax2
  have hmin_low : min (coordBarrier ((a ∘ σ) (otherIndices 2).1) ((w ∘ σ) (otherIndices 2).1))
      (coordBarrier ((a ∘ σ) (otherIndices 2).2) ((w ∘ σ) (otherIndices 2).2)) = η_min := by
    rw [otherIndices_two, hηmin_eq, min_eq_left hη01.le]
  have hm3_eq : mUpper a w (σ 2) η_min = { lam : ℝ | lam < min
      (coordBarrier (a (σ (otherIndices 2).1)) (w (σ (otherIndices 2).1)))
      (coordBarrier (a (σ (otherIndices 2).2)) (w (σ (otherIndices 2).2))) ∧
      upperBranchSum (fun r ↦ a (σ r)) (fun r ↦ w (σ r)) 2 lam = 1 ∧
      deriv (upperBranchSum (fun r ↦ a (σ r)) (fun r ↦ w (σ r)) 2) lam < 0 } := by
    change mUpper a w (σ 2) η_min = { lam : ℝ | lam < min
      (coordBarrier ((a ∘ σ) (otherIndices 2).1) ((w ∘ σ) (otherIndices 2).1))
      (coordBarrier ((a ∘ σ) (otherIndices 2).2) ((w ∘ σ) (otherIndices 2).2)) ∧
      upperBranchSum (a ∘ σ) (w ∘ σ) 2 lam = 1 ∧
      deriv (upperBranchSum (a ∘ σ) (w ∘ σ) 2) lam < 0 }
    ext x; simp only [mUpper_def, Set.mem_ofPred_eq, hmin_low, upperBranchSum_perm,
      deriv_upperBranchSum_perm]
  rw [← hm3_eq] at hM₃_fin hM₃_le1
  obtain ⟨hfin0, hcard0⟩ := shift_mZero_finite_and_ncard hw σ η_min hM₀_fin
  obtain ⟨hfin_u0, hcard_u0⟩ := shift_mUpper_finite_and_ncard hw σ (ha (σ 0)) η_min hM₁_fin
  obtain ⟨hfin_u1, hcard_u1⟩ := shift_mUpper_finite_and_ncard hw σ (ha (σ 1)) η_min hM₂_fin
  refine ⟨hfin0, fun r ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := σ.surjective r
    fin_cases y <;> [exact hfin_u0; exact hfin_u1; exact hM₃_fin]
  · have hsum_perm : ∑ r : Fin 3, (mUpper a w r η_min).ncard =
        (mUpper a w (σ 0) η_min).ncard + (mUpper a w (σ 1) η_min).ncard +
          (mUpper a w (σ 2) η_min).ncard := by
      rw [← Fintype.sum_equiv σ (fun y ↦ (mUpper a w (σ y) η_min).ncard)
          (fun r ↦ (mUpper a w r η_min).ncard) (fun _ ↦ rfl), Fin.sum_univ_three]
    have hbound' : (mZero (a ∘ σ) w' 0).ncard + (mUpper (a ∘ σ) w' 0 0).ncard +
        (mUpper (a ∘ σ) w' 1 0).ncard ≤ 3 := hbound
    change (mZero a w η_min).ncard + ∑ r, (mUpper a w r η_min).ncard ≤ 4
    rw [hsum_perm, hcard0, hcard_u0, hcard_u1]
    change (mZero (a ∘ σ) w' 0).ncard +
      ((mUpper (a ∘ σ) w' 0 0).ncard + (mUpper (a ∘ σ) w' 1 0).ncard +
        (mUpper a w (σ 2) η_min).ncard) ≤ 4
    omega

end GenericBranchCounts

end Papers.arxiv_2610_15369

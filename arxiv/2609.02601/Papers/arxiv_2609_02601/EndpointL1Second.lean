/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_02601.Basic
public import Papers.arxiv_2609_02601.DifferentialIdentities
public import Papers.arxiv_2609_02601.LogLogSobolev
public import Papers.arxiv_2609_02601.RecipLogLogPureSecond
public import Papers.arxiv_2609_02601.RecipLogLogWeakDeriv
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2609_02601.AnnulusGreen
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Local.Locality

/-!
# Universal Calderón–Zygmund counterexample `v = (log(-log|f|²))⁻¹` at `p = 1` (Theorem 1.5)

Formalization of the sharp failure of `W^{2,p}_{loc}` regularity for every `p > 1` near `Z(f)` in
**Theorem 1.5(4)** (`recipLogLogV_not_memWkpLoc_snd_gt_one`), the full bundled statement
`theorem_endpoint_L1_v` of `arXiv:2609.02601`, and the sign-display
counterexample `errata_logLogU_first_deriv_sign_counterexample` for the proof display in Section 3.

## Main declarations

* `Papers.arxiv_2609_02601.recipLogLogV_not_memWkpLoc_snd_gt_one`: **Theorem 1.5(4)** failure
  of `W^{2,p}_{loc}` regularity near `Z(f)` for every `p > 1`.
* `Papers.arxiv_2609_02601.theorem_endpoint_L1_v`: bundled **Theorem 1.5** combining parts (1)–(4).
* `Papers.arxiv_2609_02601.errata_logLogU_first_deriv_sign_counterexample`: concrete witness
  for the proof-display sign discrepancy of `∂_z u` at lines 1220 and 1484.

## Source correspondence

* Theorem 1.5 (`\label{th:maintheorem2}`, lines 344–367 and 1820–2150) of `arXiv:2609.02601`:
  `recipLogLogV_not_memWkpLoc_snd_gt_one` and `theorem_endpoint_L1_v`.

## Formalization Notes

See `README.md#formalization-notes` regarding the extraneous minus sign in the proof display of
`∂_z u` and `∂_z̄ u`
(lines 1219–1221 and 1484 of `arXiv:2609.02601`).
-/

public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace Papers.arxiv_2609_02601

section Helpers

private lemma exists_ne_zero_of_ne {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf_nc : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) : ∃ z ∈ Ω, f z ≠ 0 := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hf_nc
  by_cases h1 : f z₁ = 0
  · exact ⟨z₂, hz₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨z₁, hz₁, h1⟩

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero)]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ < 2 * 2 := mul_lt_mul h2 h2.le (Real.exp_pos _) (by norm_num)
    _ = 4 := by norm_num

private lemma exp_neg_four_lt_exp_neg_exp_one :
    Real.exp (-4) < Real.exp (-Real.exp 1) := by
  refine Real.exp_lt_exp.mpr ?_
  linarith [exp_one_lt_four]

private lemma rpow_add_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hle : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hp1 : (a + b) ^ q ≤ (2 * max a b) ^ q :=
    Real.rpow_le_rpow (add_nonneg ha hb) hle hq
  have hp2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left hba]
      linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := hp1
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hp2 (by positivity)

end Helpers

section SecondOrderFailure

/-- **Theorem 1.5(4) sharpness**: `v = (log(-log|f|²))⁻¹ ∉ W^{2,p}_{loc}(V)` for every `p > 1`
on any open subset `V ⊆ Ω` intersecting `Z(f)`. -/
theorem recipLogLogV_not_memWkpLoc_snd_gt_one {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) {p : ℝ≥0∞} (hp : 1 < p)
    {V : Opens ℂ} (hVΩ : (V : Set ℂ) ⊆ Ω) (hV_zero : ∃ a ∈ (V : Set ℂ), f a = 0) :
    ¬ TauCeti.MemWkpLoc p V 2 (recipLogLogV f) := by
  intro hv_w
  let q₀ : ℝ≥0∞ := min p (ENNReal.ofReal (3 / 2))
  have hq₀_gt_one : 1 < q₀ := by
    refine lt_min hp ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hq₀_le_two : q₀ ≤ 2 := by
    refine (min_le_right _ _).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hq₀_top : q₀ ≠ ⊤ := (min_le_right _ _ |>.trans_lt (ENNReal.ofReal_lt_top)).ne
  have hq₀_zero : q₀ ≠ 0 := (lt_trans zero_lt_one hq₀_gt_one).ne'
  let q : ℝ := q₀.toReal
  have h1_lt_q : 1 < q := by
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq₀_top).mpr hq₀_gt_one
    simpa [q] using h1
  have hq_nn : 0 ≤ q := by linarith
  have hq₀_w : TauCeti.MemWkpLoc q₀ V 2 (recipLogLogV f) :=
    hv_w.mono_exponent (min_le_left _ _)
  have hfan := hf.analyticOnNhd hΩo
  obtain ⟨a, haV, hfa⟩ := hV_zero
  have haΩ : a ∈ Ω := hVΩ haV
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds haΩ)
  have hcb_sub : Metric.closedBall a (r_cmp / 2) ⊆ Ω := fun z hz ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall a (r_cmp / 2)) hcb_sub
  obtain ⟨hm_pos, hntop⟩ := hord a haΩ hfa
  obtain ⟨r₀, e, hr₀_pos, hr₀_exp, _, ha_eq, he_subV, he_tgt, _, hesa, hpow, huniq, _,
      ⟨c₁, c₂, hc₁, hc₁c₂, _, hds_bd⟩, hK_cmp, hK_sub⟩ :=
    exists_local_normalForm_ball hΩo hf haΩ hfa hm_pos hntop (V.isOpen.mem_nhds haV)
  let B : Opens ℂ := ⟨e.source, e.open_source⟩
  have hB_Ω : (B : Set ℂ) ⊆ Ω := he_subV.trans hVΩ
  have hv2_B : TauCeti.MemWkpLoc q₀ B 2 (fun z ↦ (recipLogLogV f z : ℂ)) :=
    (memWkpLoc_ofReal_iff q₀ B 2 (recipLogLogV f)).mpr (hq₀_w.mono he_subV)
  have hv_C2 : ContDiffOn ℝ 2 (fun z ↦ (recipLogLogV f z : ℂ)) ((B : Set ℂ) \ {a}) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (recipLogLogV_contDiffOn_of_ne_zero (B.isOpen.sdiff isClosed_singleton)
        (hf.mono (sdiff_subset.trans hB_Ω)) (fun z hz h0 ↦ hz.2 ((huniq z hz.1).mp h0))
        (fun z hz ↦ hbd z (hB_Ω hz.1)))
  have h2_loc := memLpLoc_second_fderiv_of_memWkpLoc (measure_singleton a) hv2_B hv_C2
    isClosed_singleton
  let K : Set ℂ := e.symm '' Metric.closedBall 0 (r₀ / 2)
  let B_half : Set ℂ := e.symm '' Metric.ball 0 (r₀ / 2)
  have hball_half_sub : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.closedBall 0 (r₀ / 2) :=
    Metric.ball_subset_closedBall
  have hball_half_in : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀_pos.le)
  have hB_open : IsOpen B_half := by
    have h_eq : B_half = e.source ∩ e ⁻¹' Metric.ball 0 (r₀ / 2) := by
      ext z; simp only [B_half, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw
        exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hw⟩
      · rintro ⟨hz, hez⟩
        exact ⟨e z, hez, e.left_inv hz⟩
    rw [h_eq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hmem_K2 : MemLp (fderiv ℝ (fderiv ℝ (fun z ↦ (recipLogLogV f z : ℂ)))) q₀
      (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 h2_loc K hK_sub hK_cmp
  have hmem_B2 : MemLp (fderiv ℝ (fderiv ℝ (fun z ↦ (recipLogLogV f z : ℂ)))) q₀
      (volume.restrict B_half) :=
    hmem_K2.mono_measure (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl)
  have hint_d2 : IntegrableOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ (recipLogLogV f y : ℂ))) z‖ ^ q)
      B_half :=
    hmem_B2.integrable_norm_rpow hq₀_zero hq₀_top
  have hB_src : B_half ⊆ e.source := fun z hz ↦ hK_sub (Set.image_mono hball_half_sub hz)
  have hB_half_Ω : B_half ⊆ Ω := hB_src.trans he_subV |>.trans hVΩ
  have hcont_punc : ContinuousOn (recipLogLogVPureSecond f) (B_half \ {a}) := by
    let B₀ : Opens ℂ := ⟨B_half \ {a}, hB_open.sdiff isClosed_singleton⟩
    have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) B₀ :=
      recipLogLogV_contDiffOn_of_ne_zero B₀.isOpen (hf.mono (sdiff_subset.trans hB_half_Ω))
        (fun z hz h0 ↦ hz.2 ((huniq z (hB_src hz.1)).mp h0))
        (fun z hz ↦ hbd z (hB_half_Ω hz.1))
    have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ (fun y ↦ (recipLogLogV f y : ℂ)))) B₀ :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hv2).fderiv_of_isOpen B₀.isOpen (m := 1)
        (by norm_num)).continuousOn_fderiv_of_isOpen B₀.isOpen le_rfl
    have hcomp (v w : ℂ) : ContinuousOn
        (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y v) z w) B₀ := by
      refine ((hD2.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ w) B₀)).clm_apply
          (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ v) B₀)).congr fun z hz ↦ ?_
      have hv_at : ContDiffAt ℝ 2 (fun t ↦ (recipLogLogV f t : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (recipLogLogV_contDiffAt_of_ne_zero (hfan z (hB_half_Ω hz.1))
            (fun h0 ↦ hz.2 ((huniq z (hB_src hz.1)).mp h0)) (hbd z (hB_half_Ω hz.1)))
      have hDu : DifferentiableAt ℝ (fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ))) z :=
        (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact TauCeti.fderiv_clm_apply_const_apply hDu v w
    have heq : ContinuousOn (fun z ↦
        (4 : ℂ)⁻¹ * (fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y 1) z 1 -
          I * fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y I) z 1 -
          I * fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y 1) z I +
          I * I * fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y I) z I)) B₀ :=
      ((((hcomp 1 1).sub (continuousOn_const.mul (hcomp I 1))).sub
        (continuousOn_const.mul (hcomp 1 I))).add
        (continuousOn_const.mul (hcomp I I))).const_mul _
    refine heq.congr fun z hz ↦ ?_
    have hz_ne0 : f z ≠ 0 := fun h0 ↦ hz.2 ((huniq z (hB_src hz.1)).mp h0)
    have hv_at : ContDiffAt ℝ 2 (fun t ↦ (recipLogLogV f t : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (recipLogLogV_contDiffAt_of_ne_zero (hfan z (hB_half_Ω hz.1)) hz_ne0
          (hbd z (hB_half_Ω hz.1)))
    have h1w : ∀ w, TauCeti.wirtingerDeriv (fun t ↦ (recipLogLogV f t : ℂ)) w 1 =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w 1 -
          I * fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w I) := fun w ↦ by
      rw [TauCeti.wirtingerDeriv_apply, show (I • (1 : ℂ)) = I by simp, smul_eq_mul, smul_eq_mul]
    have hd_at (v : ℂ) : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y v) z :=
      ((hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const v)
    have hfd2 (x : ℂ) : fderiv ℝ
        (fun w ↦ TauCeti.wirtingerDeriv (fun t ↦ (recipLogLogV f t : ℂ)) w 1) z x =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y 1) z x -
          I * fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) y I) z x) := by
      have h := (((hd_at 1).hasFDerivAt.sub ((hd_at I).hasFDerivAt.const_mul I)).const_mul
        (2 : ℂ)⁻¹).fderiv
      change fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w 1 -
        I * fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w I)) z = _ at h
      rw [show (fun w ↦ TauCeti.wirtingerDeriv (fun t ↦ (recipLogLogV f t : ℂ)) w 1) =
          fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w 1 -
            I * fderiv ℝ (fun t ↦ (recipLogLogV f t : ℂ)) w I) from funext h1w, h]
      simp
    dsimp only
    rw [← second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan z (hB_half_Ω hz.1)) hz_ne0
        (hbd z (hB_half_Ω hz.1)),
      TauCeti.wirtingerDeriv_apply, show (I • (1 : ℂ)) = I by simp, smul_eq_mul, smul_eq_mul,
      hfd2 1, hfd2 I]
    ring
  have h2z_int : IntegrableOn (fun z ↦ ‖recipLogLogVPureSecond f z‖ ^ q) B_half := by
    have hvol_eq : volume.restrict B_half = volume.restrict (B_half \ {a}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hz
      by_cases hzb : z ∈ B_half <;> simp [hzb, show z ≠ a from hz]
    have haes : AEStronglyMeasurable (fun z ↦ ‖recipLogLogVPureSecond f z‖ ^ q)
        (volume.restrict B_half) := by
      rw [hvol_eq]
      exact (hcont_punc.norm.rpow_const fun _ _ ↦ Or.inr hq_nn).aestronglyMeasurable
        (hB_open.sdiff isClosed_singleton).measurableSet
    refine hint_d2.mono' haes ?_
    rw [ae_restrict_iff' hB_open.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hza hzB
    have hz_src : z ∈ e.source := hB_src hzB
    have hz_ne0 : f z ≠ 0 := fun h0 ↦ hza ((huniq z hz_src).mp h0)
    have hv_C2z : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV f y : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (recipLogLogV_contDiffAt_of_ne_zero (hfan z (hB_Ω hz_src)) hz_ne0 (hbd z (hB_Ω hz_src)))
    have hle := norm_wirtingerDeriv_wirtingerDeriv_le hv_C2z
    rw [second_wirtingerDeriv_recipLogLogV_of_ne_zero (hfan z (hB_Ω hz_src)) hz_ne0
      (hbd z (hB_Ω hz_src))] at hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hle hq_nn
  have h1z_int : IntegrableOn (fun z ↦ ‖recipLogLogVDeriv f z‖ ^ q) B_half := by
    have hdv := (recipLogLogVDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).mono_exponent hq₀_le_two
    have hdv_ball : MemLp (recipLogLogVDeriv f) q₀ (volume.restrict B_half) :=
      (TauCeti.memLpLoc_iff.1 hdv K (hK_sub.trans hB_Ω) hK_cmp).mono_measure
        (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl)
    exact hdv_ball.integrable_norm_rpow hq₀_zero hq₀_top
  have hvol_w : volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2)) =
      volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
    by_cases hwb : w ∈ Metric.ball (0 : ℂ) (r₀ / 2) <;> simp [hwb, show w ≠ 0 from hw]
  have h2z_w : IntegrableOn (fun w ↦ ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn (fun z ↦ ‖recipLogLogVPureSecond f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at h2z_int
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at h2z_int
    have haes : AEStronglyMeasurable (fun w ↦ ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q)
        (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
      rw [hvol_w]
      have hcont_symm : ContinuousOn (fun w : ℂ ↦ e.symm w)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := fun w hw ↦
        (hesa w (hball_half_in hw.1)).continuousAt.continuousWithinAt
      have hmaps : MapsTo (fun w : ℂ ↦ e.symm w)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) (B_half \ {a}) := fun w hw ↦
        ⟨⟨w, hw.1, rfl⟩, fun heq ↦ hw.2 (by
          have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
          simpa [e.right_inv hwt, ha_eq] using congrArg e heq)⟩
      have hcont_w : ContinuousOn (fun w ↦ ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) :=
        ((hcont_punc.comp hcont_symm hmaps).norm.rpow_const fun _ _ ↦ Or.inr hq_nn)
      exact hcont_w.aestronglyMeasurable (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine (h2z_int.norm.const_mul (c₁ ^ 2)⁻¹).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 :=
      pow_le_pow_left₀ hc₁.le (hds_bd w (hball_half_in hwb)).1 2
    calc ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q
        = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q) := by
          field_simp [hc₁.ne']
      _ ≤ (c₁ ^ 2)⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q) := by
          gcongr
  have h1z_w : IntegrableOn (fun w ↦ ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn (fun z ↦ ‖recipLogLogVDeriv f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at h1z_int
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at h1z_int
    have haes : AEStronglyMeasurable (fun w ↦ ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)
        (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
      rw [hvol_w]
      have hcont_w : ContinuousOn (fun w ↦ ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
        intro w hw
        have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
        have hz_src : e.symm w ∈ e.source := e.map_target hwt
        have hz_ne0 : f (e.symm w) ≠ 0 := fun h0 ↦ hw.2 (by
          simpa [e.right_inv hwt, ha_eq] using congrArg e ((huniq _ hz_src).mp h0))
        have hv_C2 : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV f y : ℂ)) (e.symm w) :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp (e.symm w)
            (recipLogLogV_contDiffAt_of_ne_zero (hfan _ (he_subV hz_src |> hVΩ)) hz_ne0
              (hbd _ (he_subV hz_src |> hVΩ)))
        have hev_fd : (fun y ↦ recipLogLogVDeriv f (e.symm y)) =ᶠ[𝓝 w]
            fun y ↦ TauCeti.wirtingerDeriv (fun z ↦ (recipLogLogV f z : ℂ)) (e.symm y) 1 := by
          filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
            ⟨hball_half_in hw.1, hw.2⟩] with y hy
          have hyt : y ∈ e.target := he_tgt ▸ hy.1
          have hy_src : e.symm y ∈ e.source := e.map_target hyt
          have hy_ne0 : f (e.symm y) ≠ 0 := fun h0 ↦ hy.2 (by
            simpa [e.right_inv hyt, ha_eq] using congrArg e ((huniq _ hy_src).mp h0))
          exact (wirtingerDeriv_recipLogLogV_of_ne_zero (hfan _ (hVΩ (he_subV hy_src))) hy_ne0
            (hbd _ (hVΩ (he_subV hy_src)))).symm
        have hcont_v1 : ContinuousAt (fun z ↦
            TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1) (e.symm w) := by
          have hconj := (hv_C2.conjWirtingerDeriv_apply (m := 1) le_rfl 1).continuousAt
          have hfd := ((hv_C2.fderiv_right (m := 1) (by norm_num)).clm_apply
            (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℂ ↦ (1 : ℂ)) (e.symm w))).continuousAt
          have heq : (fun z ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1) =
              fun z ↦ fderiv ℝ (fun y ↦ (recipLogLogV f y : ℂ)) z 1 -
                TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) z 1 :=
            funext fun z ↦ eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
              (g := fun y ↦ (recipLogLogV f y : ℂ)) (x := z) 1)
          rw [heq]; exact hfd.sub hconj
        have hc_eq : ContinuousAt (fun y ↦ recipLogLogVDeriv f (e.symm y)) w :=
          ContinuousAt.congr (hcont_v1.comp (hesa w (hball_half_in hw.1)).continuousAt) hev_fd.symm
        exact (hc_eq.norm.rpow_const (Or.inr hq_nn)).continuousWithinAt
      exact hcont_w.aestronglyMeasurable (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine (h1z_int.norm.const_mul (c₁ ^ 2)⁻¹).mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun w hwb ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 :=
      pow_le_pow_left₀ hc₁.le (hds_bd w (hball_half_in hwb)).1 2
    calc ‖recipLogLogVDeriv f (e.symm w)‖ ^ q
        = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q) := by
          field_simp [hc₁.ne']
      _ ≤ (c₁ ^ 2)⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q) := by
          gcongr
  have hcb_sub_r0 : Metric.closedBall (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) (r₀ / 2)).exists_bound_of_continuousOn
    (hesa.deriv.deriv.continuousOn.mono hcb_sub_r0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans
    (hM₂ 0 (Metric.mem_closedBall_self (half_pos hr₀_pos).le))
  let m : ℕ := analyticOrderNatAt f a
  let pmon : ℂ → ℂ := fun t ↦ t ^ m
  have hp_int : IntegrableOn (fun w ↦ ‖recipLogLogVPureSecond pmon w‖ ^ q)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have hmaj : IntegrableOn (fun w ↦
        (2 * c₂ ^ 2) ^ q * ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q +
          (2 * M₂) ^ q * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)
        (Metric.ball (0 : ℂ) (r₀ / 2)) :=
      (h2z_w.const_mul _).add (h1z_w.const_mul _)
    have haes : AEStronglyMeasurable (fun w ↦ ‖recipLogLogVPureSecond pmon w‖ ^ q)
        (volume.restrict (Metric.ball (0 : ℂ) (r₀ / 2))) := by
      rw [hvol_w]
      have hcont_p : ContinuousOn (fun w ↦ ‖recipLogLogVPureSecond pmon w‖ ^ q)
          (Metric.ball (0 : ℂ) (r₀ / 2) \ {0}) := by
        intro w hw
        have hpm_ne : pmon w ≠ 0 := pow_ne_zero m hw.2
        have hpm_bd : ‖pmon w‖ < 1 / 10 := by
          have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hw.1
          have hz_src : e.symm w ∈ e.source := e.map_target hwt
          rw [show pmon w = f (e.symm w) from by
            dsimp only [pmon]; rw [hpow _ hz_src, e.right_inv hwt]]
          exact hbd _ (hVΩ (he_subV hz_src))
        have hp_anal : AnalyticAt ℂ pmon w := analyticAt_id.pow m
        have hp_C2 : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV pmon y : ℂ)) w :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp w
            (recipLogLogV_contDiffAt_of_ne_zero hp_anal hpm_ne hpm_bd)
        have hev_p : (fun y ↦ recipLogLogVPureSecond pmon y) =ᶠ[𝓝 w]
            fun y ↦ TauCeti.wirtingerDeriv
              (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) y 1 := by
          have hlt : ∀ᶠ y in 𝓝 w, ‖pmon y‖ < 1 / 10 :=
            hp_anal.continuousAt.norm.eventually (gt_mem_nhds hpm_bd)
          filter_upwards [hp_anal.eventually_analyticAt, hp_anal.continuousAt.eventually_ne hpm_ne,
            hlt] with y hy hynz hybd
          exact (second_wirtingerDeriv_recipLogLogV_of_ne_zero hy hynz hybd).symm
        have h1_c : ContDiffAt ℝ 1
            (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) w := by
          have hconj := hp_C2.conjWirtingerDeriv_apply (m := 1) le_rfl 1
          have hfd := (hp_C2.fderiv_right (m := 1) (by norm_num)).clm_apply
            (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℂ ↦ (1 : ℂ)) w)
          have heq : (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) =
              fun t ↦ fderiv ℝ (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1 -
                TauCeti.conjWirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1 :=
            funext fun t ↦ eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
              (g := fun s ↦ (recipLogLogV pmon s : ℂ)) (x := t) 1)
          rw [heq]; exact hfd.sub hconj
        have h2_c : ContinuousAt
            (fun y ↦ TauCeti.wirtingerDeriv
              (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) y 1) w := by
          have hconj := (h1_c.conjWirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
          have hfd := ((h1_c.fderiv_right (m := 0) (by simp)).clm_apply
            (contDiffAt_const : ContDiffAt ℝ 0 (fun _ : ℂ ↦ (1 : ℂ)) w)).continuousAt
          have heq2 : (fun y ↦ TauCeti.wirtingerDeriv
                (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) y 1) =
              fun y ↦ fderiv ℝ
                (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) y 1 -
                TauCeti.conjWirtingerDeriv
                  (fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1) y 1 :=
            funext fun y ↦ eq_sub_of_add_eq (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
              (g := fun t ↦ TauCeti.wirtingerDeriv (fun s ↦ (recipLogLogV pmon s : ℂ)) t 1)
              (x := y) 1)
          rw [heq2]; exact hfd.sub hconj
        exact ((h2_c.congr hev_p.symm).norm.rpow_const (Or.inr hq_nn)).continuousWithinAt
      exact hcont_p.aestronglyMeasurable (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine hmaj.mono' haes ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    have hw_r0 : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hball_half_in hwb, hw0⟩
    have hid := recipLogLogVPureSecond_comp_symm_identity hΩo hf ha_eq
      (he_subV.trans hVΩ) he_tgt hesa hpow huniq hbd hw_r0
    have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₁c₂
    have hc2_sq : ‖deriv e.symm w‖ ^ 2 ≤ c₂ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hds_bd w (hball_half_in hwb)).2 2
    have hnorm_le : ‖recipLogLogVPureSecond pmon w‖ ≤
        c₂ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖ +
          M₂ * ‖recipLogLogVDeriv f (e.symm w)‖ := by
      dsimp only [pmon, m]
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hc2_sq (norm_nonneg _)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM₂ w (Metric.ball_subset_closedBall hwb)) (norm_nonneg _)
    have hrpow : ‖recipLogLogVPureSecond pmon w‖ ^ q ≤
        (c₂ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖ +
          M₂ * ‖recipLogLogVDeriv f (e.symm w)‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq_nn
    have hpow2 := rpow_add_le_two_rpow_mul
      (a := c₂ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖)
      (b := M₂ * ‖recipLogLogVDeriv f (e.symm w)‖)
      (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (mul_nonneg hM₂_nn (norm_nonneg _)) hq_nn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖recipLogLogVPureSecond pmon w‖ ^ q
        ≤ 2 ^ q * ((c₂ ^ 2 * ‖recipLogLogVPureSecond f (e.symm w)‖) ^ q +
            (M₂ * ‖recipLogLogVDeriv f (e.symm w)‖) ^ q) := hrpow.trans hpow2
      _ = 2 ^ q * ((c₂ ^ 2) ^ q * ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q +
            M₂ ^ q * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q) := by
          rw [Real.mul_rpow (sq_nonneg _) (norm_nonneg _), Real.mul_rpow hM₂_nn (norm_nonneg _)]
      _ = (2 * c₂ ^ 2) ^ q * ‖recipLogLogVPureSecond f (e.symm w)‖ ^ q +
            (2 * M₂) ^ q * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.mul_rpow (by norm_num) hM₂_nn]; ring
  let r₁ : ℝ := min (r₀ / 2) (Real.exp (-4))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀_pos) (Real.exp_pos _)
  have hr₁_le_half : r₁ ≤ r₀ / 2 := min_le_left _ _
  have hr₁_le_exp4 : r₁ ≤ Real.exp (-4) := min_le_right _ _
  have hp_int_r1 : IntegrableOn (fun w ↦ ‖recipLogLogVPureSecond pmon w‖ ^ q)
      (Metric.ball (0 : ℂ) r₁) :=
    hp_int.mono_set (Metric.ball_subset_ball hr₁_le_half)
  let Km : ℝ := Real.log (2 * (m : ℝ)) + 1
  have hm_ge : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    linarith
  have hKm_ge : 1 ≤ Km := by linarith [Real.log_nonneg hm_ge]
  have hKm_pos : 0 < Km := by linarith
  let C₀ : ℝ := (4 * Km ^ 2) ^ (-q)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) (-q)
  have hrad_int : IntegrableOn
      (fun w : ℂ ↦ (‖w‖ ^ (2 * q) * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹)
      (Metric.ball (0 : ℂ) r₁) := by
    have hmeas : Measurable (fun w : ℂ ↦
        (‖w‖ ^ (2 * q) * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹) :=
      ((((continuous_norm.measurable.pow_const (2 * q)).mul
          ((continuous_abs.measurable.comp (Real.measurable_log.comp
            continuous_norm.measurable)).pow_const q)).mul
        ((Real.measurable_log.comp (measurable_neg.comp
          (Real.measurable_log.comp continuous_norm.measurable))).pow_const (2 * q)))).inv
    refine (hp_int_r1.const_mul C₀⁻¹).mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwn_exp4 : ‖w‖ < Real.exp (-4) :=
      (dist_zero_right w ▸ Metric.mem_ball.mp hwb).trans_le hr₁_le_exp4
    have hwn_exp1 : ‖w‖ < Real.exp (-Real.exp 1) :=
      hwn_exp4.trans exp_neg_four_lt_exp_neg_exp_one
    have hlog_lt4 : Real.log ‖w‖ < -4 := (Real.log_lt_iff_lt_exp hwn_pos).mpr hwn_exp4
    have h1_lt_ll : 1 < Real.log (-Real.log ‖w‖) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [exp_one_lt_four]
    have hll_pos : 0 < Real.log (-Real.log ‖w‖) := by linarith
    have hLsq_abs : 8 < |Real.log (‖w‖ ^ 2)| := by
      rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos,
        abs_of_neg (by linarith : Real.log ‖w‖ < 0)]
      linarith
    have hu_eq : logLogU pmon w = Real.log (2 * (m : ℝ)) + Real.log (-Real.log ‖w‖) := by
      have hnorm_sq : ‖pmon w‖ ^ 2 = ‖w‖ ^ (2 * m) := by
        simp only [pmon, norm_pow, ← pow_mul, mul_comm m 2]
      have hlog_sq : Real.log (‖pmon w‖ ^ 2) = (2 * (m : ℝ)) * Real.log ‖w‖ := by
        rw [hnorm_sq, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [logLogU_def, hlog_sq,
        show -(2 * (m : ℝ) * Real.log ‖w‖) = (2 * (m : ℝ)) * (-Real.log ‖w‖) by ring,
        Real.log_mul (by positivity) (by linarith)]
    have hu_ge : 1 < logLogU pmon w := by linarith [Real.log_nonneg hm_ge]
    have hu_le : logLogU pmon w ≤ Km * Real.log (-Real.log ‖w‖) := by
      rw [hu_eq]
      dsimp only [Km]
      nlinarith
    have hfac_ge : (1 / 2 : ℝ) ≤ ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
        2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ := by
      have h1 : ‖(Real.log (‖w‖ ^ 2) : ℂ)⁻¹‖ ≤ 1 / 8 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have h2 : ‖2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans hu_ge)]
        have hden : 8 ≤ |Real.log (‖w‖ ^ 2)| * logLogU pmon w := by
          calc (8 : ℝ) = 8 * 1 := by ring
            _ ≤ |Real.log (‖w‖ ^ 2)| * logLogU pmon w :=
                mul_le_mul hLsq_abs.le hu_ge.le zero_le_one (by linarith)
        have hinv : (|Real.log (‖w‖ ^ 2)| * logLogU pmon w)⁻¹ ≤ 1 / 8 :=
          inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith
      have hrev : ‖(1 : ℂ)‖ -
            ‖(Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
              2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ ≤
          ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
            2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ := by
        simpa only [add_assoc, norm_neg, sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ)
          (-((Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
            2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹))
      have htri : ‖(Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
            2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ ≤ 1 / 8 + 1 / 4 :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
      rw [norm_one] at hrev
      linarith
    have hpow_eq : recipLogLogVPureSecond pmon w =
        (w ^ 2 * (Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ) ^ 2)⁻¹ *
          (1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
            2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹) :=
      recipLogLogVPureSecond_pow_eq hm_pos hw0 hwn_exp1
    have hpow_norm : (4 * Km ^ 2 *
          (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ≤
        ‖recipLogLogVPureSecond pmon w‖ := by
      rw [hpow_eq, norm_mul, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hu_ge),
        show |Real.log (‖w‖ ^ 2)| = 2 * |Real.log ‖w‖| from by
          rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]]
      have hden_le : ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU pmon w) ^ 2 ≤
          2 * Km ^ 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2) := by
        have hll_sq : (logLogU pmon w) ^ 2 ≤ (Km * Real.log (-Real.log ‖w‖)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hu_le 2
        calc ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU pmon w) ^ 2
            ≤ ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (Km * Real.log (-Real.log ‖w‖)) ^ 2 := by gcongr
          _ = 2 * Km ^ 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2) := by ring
      have hpos_lhs : 0 < ‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU pmon w) ^ 2 := by
        positivity [hwn_pos, abs_pos.mpr (by linarith : Real.log ‖w‖ ≠ 0), hu_ge]
      have hinv_ge : (2 * Km ^ 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| *
            (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ≤
          (‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU pmon w) ^ 2)⁻¹ :=
        inv_anti₀ hpos_lhs hden_le
      calc (4 * Km ^ 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹
          = (2 * Km ^ 2 * (‖w‖ ^ 2 * |Real.log ‖w‖| *
              (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ * (1 / 2) := by ring
        _ ≤ (‖w‖ ^ 2 * (2 * |Real.log ‖w‖|) * (logLogU pmon w) ^ 2)⁻¹ *
              ‖1 + (Real.log (‖w‖ ^ 2) : ℂ)⁻¹ +
                2 * ((Real.log (‖w‖ ^ 2) : ℂ) * (logLogU pmon w : ℂ))⁻¹‖ :=
            mul_le_mul hinv_ge hfac_ge (by positivity) (by positivity)
    have hrpow_ge : (4 * Km ^ 2 *
          (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ^ q ≤
        ‖recipLogLogVPureSecond pmon w‖ ^ q :=
      Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hpow_norm hq_nn
    have hsplit : (4 * Km ^ 2 *
          (‖w‖ ^ 2 * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ^ q =
        C₀ * (‖w‖ ^ (2 * q) * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹ := by
      rw [Real.inv_rpow (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (sq_nonneg _),
        Real.mul_rpow (sq_nonneg _) (abs_nonneg _),
        ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_natCast (Real.log (-Real.log ‖w‖)) 2, ← Real.rpow_mul hll_pos.le,
        Nat.cast_ofNat, mul_comm 2 q, mul_inv, ← Real.rpow_neg (by positivity)]
    rw [Real.norm_of_nonneg (by positivity)]
    calc (‖w‖ ^ (2 * q) * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹
        = C₀⁻¹ * (C₀ * (‖w‖ ^ (2 * q) * |Real.log ‖w‖| ^ q *
            (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹) := by field_simp [hC₀_pos.ne']
      _ ≤ C₀⁻¹ * ‖recipLogLogVPureSecond pmon w‖ ^ q := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left hrpow_ge (inv_nonneg.mpr hC₀_pos.le)
  have hrad_meas : Measurable (fun r : ℝ ↦
      (r ^ (2 * q) * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹) :=
    (((measurable_id.pow_const (2 * q)).mul
        ((continuous_abs.measurable.comp Real.measurable_log).pow_const q)).mul
      ((Real.measurable_log.comp (measurable_neg.comp Real.measurable_log)).pow_const
        (2 * q))).inv
  rw [integrableOn_ball_radial_iff (g := fun r : ℝ ↦
      (r ^ (2 * q) * |Real.log r| ^ q *
        (Real.log (-Real.log r)) ^ (2 * q))⁻¹) hrad_meas] at hrad_int
  let rad : ℝ → ℝ := fun r ↦
    (r ^ (1 + (2 * q - 2)) * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹
  have hrad_eq : EqOn (fun r : ℝ ↦
      r * (r ^ (2 * q) * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹) rad
      (Ioo 0 r₁) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    simp only [rad, show 1 + (2 * q - 2) = 2 * q - 1 by ring, Real.rpow_sub hr0, Real.rpow_one]
    field_simp [hr0.ne']
  exact not_integrableOn_Ioo_rpow_mul_log (r₀ := r₁) (α := 2 * q - 2) (β := q) (γ := 2 * q)
    hr₁_pos (by linarith) (hrad_int.congr_fun hrad_eq measurableSet_Ioo)

end SecondOrderFailure

section MainTheorem

/-- **Theorem 1.5**: Universal Calderón–Zygmund counterexample at the
endpoint `p = 1` via the reciprocal profile `v = (log(-log|f|²))⁻¹` (`0` on `Z(f)`).
1. `v ∈ C(Ω)`, `v ∈ L^∞(Ω)`, `v ∈ W^{1,2}_{loc}(Ω)`, while `v ∉ W^{1,p}_{loc}` near `Z(f)`
   for every `p > 2`.
2. `g_v = Δ v` (`0` on `Z(f)`) belongs to `L¹_{loc}(Ω)`.
3. `Δ v = g_v` holds in the sense of distributions on `Ω`.
4. `v ∈ W^{2,1}_{loc}(Ω)`, while `v ∉ W^{2,p}_{loc}` near `Z(f)` for every `p > 1`. -/
theorem theorem_endpoint_L1_v {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω)
    (hf_nc : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) (hf_zero : ∃ a ∈ Ω, f a = 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    ContinuousOn (recipLogLogV f) Ω ∧
      MemLp (recipLogLogV f) ⊤ (volume.restrict Ω) ∧
      TauCeti.MemWkpLoc 2 Ω 1 (recipLogLogV f) ∧
      (∀ {p : ℝ≥0∞}, 2 < p → ∀ {V : Opens ℂ}, (V : Set ℂ) ⊆ Ω →
        (∃ a ∈ (V : Set ℂ), f a = 0) → ¬ TauCeti.MemWkpLoc p V 1 (recipLogLogV f)) ∧
      (∀ {p : ℝ≥0∞}, 2 < p → ¬ TauCeti.MemWkpLoc p Ω 1 (recipLogLogV f)) ∧
      TauCeti.MemLpLoc 1 Ω (recipLogLogG f) ∧
      HasWeakLaplacianOn ⟨Ω, hΩo⟩ (recipLogLogV f) (recipLogLogG f) ∧
      TauCeti.MemWkpLoc 1 Ω 2 (recipLogLogV f) ∧
      (∀ {p : ℝ≥0∞}, 1 < p → ∀ {V : Opens ℂ}, (V : Set ℂ) ⊆ Ω →
        (∃ a ∈ (V : Set ℂ), f a = 0) → ¬ TauCeti.MemWkpLoc p V 2 (recipLogLogV f)) ∧
      (∀ {p : ℝ≥0∞}, 1 < p → ¬ TauCeti.MemWkpLoc p Ω 2 (recipLogLogV f)) :=
  have hf_nz := exists_ne_zero_of_ne hf_nc
  ⟨recipLogLogV_continuousOn hΩo hf hbd,
    recipLogLogV_memLp_top hΩo hf hbd,
    recipLogLogV_memWkpLoc_two hΩo hΩc hf hf_nz hbd,
    fun {_p} hp {_V} hVΩ hV_zero ↦
      recipLogLogV_not_memWkpLoc_gt_two hΩo hΩc hf hf_nz hbd hp hVΩ hV_zero,
    fun {_p} hp ↦ recipLogLogV_not_memWkpLoc_gt_two hΩo hΩc hf hf_nz hbd hp
      (V := ⟨Ω, hΩo⟩) Subset.rfl hf_zero,
    recipLogLogG_memLpLoc_one hΩo hΩc hf hf_nz hbd,
    recipLogLogV_hasWeakLaplacianOn hΩc hf hf_nz hbd,
    recipLogLogV_memWkpLoc_one_two hΩo hΩc hf hf_nz hbd,
    fun {_p} hp {_V} hVΩ hV_zero ↦
      recipLogLogV_not_memWkpLoc_snd_gt_one hΩo hΩc hf hf_nz hbd hp hVΩ hV_zero,
    fun {_p} hp ↦ recipLogLogV_not_memWkpLoc_snd_gt_one hΩo hΩc hf hf_nz hbd hp
      (V := ⟨Ω, hΩo⟩) Subset.rfl hf_zero⟩

/-- Joint non-vacuity witness for `theorem_endpoint_L1_v` on `f = id` and
`Ω = Metric.ball 0 (1 / 20)`. -/
theorem endpoint_L1_v_witness :
    ContinuousOn (recipLogLogV id) (Metric.ball (0 : ℂ) (1 / 20)) ∧
      MemLp (recipLogLogV id) ⊤ (volume.restrict (Metric.ball (0 : ℂ) (1 / 20))) ∧
      TauCeti.MemWkpLoc 2 (Metric.ball (0 : ℂ) (1 / 20)) 1 (recipLogLogV id) ∧
      (∀ {p : ℝ≥0∞}, 2 < p →
        ¬ TauCeti.MemWkpLoc p (Metric.ball (0 : ℂ) (1 / 20)) 1 (recipLogLogV id)) ∧
      TauCeti.MemLpLoc 1 (Metric.ball (0 : ℂ) (1 / 20)) (recipLogLogG id) ∧
      HasWeakLaplacianOn ⟨Metric.ball (0 : ℂ) (1 / 20), Metric.isOpen_ball⟩
        (recipLogLogV id) (recipLogLogG id) ∧
      TauCeti.MemWkpLoc 1 (Metric.ball (0 : ℂ) (1 / 20)) 2 (recipLogLogV id) ∧
      (∀ {p : ℝ≥0∞}, 1 < p →
        ¬ TauCeti.MemWkpLoc p (Metric.ball (0 : ℂ) (1 / 20)) 2 (recipLogLogV id)) := by
  have h := theorem_endpoint_L1_v (f := id) (Ω := Metric.ball (0 : ℂ) (1 / 20))
    Metric.isOpen_ball (convex_ball (0 : ℂ) (1 / 20)).isPreconnected
    differentiableOn_id
    ⟨0, Metric.mem_ball_self (by norm_num), 1 / 40,
      Metric.mem_ball.mpr (by norm_num), by norm_num⟩
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
    fun z hz ↦ by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hz).trans (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Counterexample witnessing the sign error in the proof display of `∂_z u` at lines 1220 and
1484 of `arXiv:2609.02601`: under all standing hypotheses of Section 3 (`f = id`,
`Ω = Metric.ball 0 (1 / 20)`), at `z = 1 / 40 ∈ Ω \ Z(f)` we have
`∂_z u(z) ≠ -(f'(z) / (f(z) log|f(z)|²))` (matching `(eq:u-first-derivatives)` at line 1088). -/
theorem errata_logLogU_first_deriv_sign_counterexample :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) (1 / 20)
    let f : ℂ → ℂ := id
    let z : ℂ := 1 / 40
    IsOpen Ω ∧ IsPreconnected Ω ∧ DifferentiableOn ℂ f Ω ∧
      (∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) ∧ (∃ a ∈ Ω, f a = 0) ∧
      (∀ w ∈ Ω, ‖f w‖ < 1 / 10) ∧ z ∈ Ω ∧ f z ≠ 0 ∧
      TauCeti.wirtingerDeriv (fun w ↦ (logLogU f w : ℂ)) z 1 ≠
        -(deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ))) := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) (1 / 20)).isPreconnected,
    differentiableOn_id,
    ⟨0, Metric.mem_ball_self (by norm_num), 1 / 40, Metric.mem_ball.mpr (by norm_num), by norm_num⟩,
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩,
    fun w hw ↦ by simpa [dist_zero_right] using (Metric.mem_ball.mp hw).trans (by norm_num),
    Metric.mem_ball.mpr (by norm_num), by norm_num, ?_⟩
  have hpos :
      TauCeti.wirtingerDeriv (fun w ↦ (logLogU id w : ℂ)) ((1 : ℂ) / 40) 1 =
        deriv id ((1 : ℂ) / 40) /
          (((1 : ℂ) / 40) * (Real.log (‖(1 : ℂ) / 40‖ ^ 2) : ℂ)) := by
    rw [wirtingerDeriv_logLogU_of_ne_zero analyticAt_id (by norm_num) (by norm_num),
      logLogUDeriv_of_ne_zero (by norm_num)]
    rfl
  rw [hpos]
  intro heq
  simp only [id_eq, deriv_id'] at heq ⊢
  have hlog : (Real.log (‖(1 : ℂ) / 40‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_norm_sq_ne_zero (by norm_num) (by norm_num))
  have hne : (1 : ℂ) / (((1 : ℂ) / 40) * (Real.log (‖(1 : ℂ) / 40‖ ^ 2) : ℂ)) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hlog)
  have h2 : (2 : ℂ) * ((1 : ℂ) / (((1 : ℂ) / 40) * (Real.log (‖(1 : ℂ) / 40‖ ^ 2) : ℂ))) = 0 := by
    calc (2 : ℂ) * _ = _ + _ := by ring
      _ = 0 := eq_neg_iff_add_eq_zero.mp heq
  exact hne ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end MainTheorem

end Papers.arxiv_2609_02601

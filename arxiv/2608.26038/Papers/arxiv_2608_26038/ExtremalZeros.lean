module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.EquilibriumIdentification

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.PlanarHarmonic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2608_26038.HermiteBounds
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Semicircle.PDF

/-!
# Zero Convergence of Asymptotically Weighted-Extremal Polynomials

Formalizes Part (b) of Theorem `\label{thm:Saff-Totik-specialized}`
(`\label{eq:weighted-asymptotic-extremality}`) of Feng and Yao (`arXiv:2608.26038`, Section 4):
if a sequence of monic polynomials `M_{N+1}` of degree `N + 1` satisfies
`lim_{N → ∞} ‖w^{N+1} M_{N+1}‖_ℝ^{1/(N+1)} = e^{-1/2}` for the Gaussian weight `w(x) = e^{-x^2/4}`,
then their normalized zero-counting measures `ν_{M_{N+1}}` converge weakly in
`ProbabilityMeasure ℂ` to the pushforward of the standard semicircle law `μ_sc` onto the real axis.

## Main declarations

* `Papers.«arxiv-2608.26038».tendsto_normZeroCountingMeasure_of_weighted_extremal`:
  weak convergence `ν_{M_{N+1}} → (Complex.ofReal)_# μ_sc` in `ProbabilityMeasure ℂ`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 4 (`\subsection{Distribution of zeros}`, Theorem `\label{thm:Saff-Totik-specialized}`,
Part (b)).

-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2608_26038

private lemma harmonicOnNhd_logPotential_compl_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hμ : μ (Set.Icc (-R) R)ᶜ = 0) :
    HarmonicOnNhd (logPotential μ) (Complex.ofReal '' Set.Icc (-R) R)ᶜ := by
  let U : Set ℂ := (Complex.ofReal '' Set.Icc (-R) R)ᶜ
  have hU : IsOpen U := (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hdist {K : Set ℂ} (hK : IsCompact K)
      (hdisj : Disjoint K (Complex.ofReal '' Set.Icc (-R) R)) :
      ∃ δ > 0, ∀ z ∈ K, ∀ t ∈ Set.Icc (-R) R, δ ≤ ‖z - (t : ℂ)‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
    obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, ht₀⟩, hmin⟩ :=
      (hK.prod (isCompact_Icc (a := -R) (b := R))).exists_isMinOn
        (hKne.prod ⟨(0 : ℝ), ⟨by linarith only [hR], hR⟩⟩)
        (by fun_prop : Continuous fun p : ℂ × ℝ ↦ ‖p.1 - (p.2 : ℂ)‖).continuousOn
    have hne : z₀ ≠ (t₀ : ℂ) := fun h ↦ Set.disjoint_left.mp hdisj hz₀ ⟨t₀, ht₀, h.symm⟩
    exact ⟨‖z₀ - (t₀ : ℂ)‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne),
      fun z hz t ht ↦ isMinOn_iff.mp hmin (z, t) ⟨hz, ht⟩⟩
  have hcont : ContinuousOn (logPotential μ) U := by
    rw [funext (logPotential_def μ)]
    intro z₀ hz₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    have hcb := (closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨δ, hδ, hδle⟩ := hdist (isCompact_closedBall z₀ (r / 2))
      (Set.subset_compl_iff_disjoint_right.mp hcb)
    let M : ℝ := max |Real.log δ| |Real.log (‖z₀‖ + r / 2 + R)|
    refine (continuousAt_of_dominated (bound := fun _ : ℝ ↦ M)
      (Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun t : ℝ ↦
        -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable)
      ?_ (integrable_const M) ?_).continuousWithinAt
    · filter_upwards [closedBall_mem_nhds z₀ (half_pos hr)] with z hz
      filter_upwards [ae_iff.mpr hμ] with t ht
      have hlow : δ ≤ ‖z - (t : ℂ)‖ := hδle z hz t ht
      have hz' : ‖z - z₀‖ ≤ r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hz
      have ht' : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
      have hhigh : ‖z - (t : ℂ)‖ ≤ ‖z₀‖ + r / 2 + R := by
        have hns := norm_sub_norm_le z z₀
        have htri := norm_sub_le z (t : ℂ)
        linarith only [hz', ht', hns, htri]
      rw [Real.norm_eq_abs, abs_neg, abs_le]
      exact ⟨by linarith [Real.log_le_log hδ hlow, neg_abs_le (Real.log δ),
          le_max_left |Real.log δ| |Real.log (‖z₀‖ + r / 2 + R)|],
        by linarith [Real.log_le_log (hδ.trans_le hlow) hhigh,
          le_abs_self (Real.log (‖z₀‖ + r / 2 + R)),
          le_max_right |Real.log δ| |Real.log (‖z₀‖ + r / 2 + R)|]⟩
    · filter_upwards [ae_iff.mpr hμ] with t ht
      have hne : z₀ ≠ (t : ℂ) := fun h ↦ hz₀ ⟨t, ht, h.symm⟩
      exact ((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun z : ℂ ↦ ‖z - (t : ℂ)‖) z₀).log
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).neg
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) hU hcont fun z₀ hz₀ ↦ ?_
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  refine (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hr₀)) fun r hr ↦ ?_).frequently
  have hcb_sub : closedBall z₀ r ⊆ U :=
    (closedBall_subset_ball (hr.2.trans (half_lt_self hr₀))).trans hball0
  obtain ⟨δ, hδ, hδle⟩ := hdist (isCompact_closedBall z₀ r)
    (Set.subset_compl_iff_disjoint_right.mp hcb_sub)
  let B : ℝ := max |Real.log δ| |Real.log (‖z₀‖ + r + R)|
  let k : ℂ × ℝ → ℝ := fun p ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖
  have hprod_int : Integrable k ((volume.restrict (ball z₀ r)).prod μ) := by
    have hfin1 : IsFiniteMeasure (volume.restrict (ball z₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hsupp_prod : ((volume.restrict (ball z₀ r)).prod μ)
        ((closedBall z₀ r ×ˢ Set.Icc (-R) R)ᶜ) = 0 := by
      refine measure_mono_null (t := (closedBall z₀ r)ᶜ ×ˢ Set.univ ∪
          Set.univ ×ˢ (Set.Icc (-R) R)ᶜ) (fun p hp ↦ ?_) (measure_union_null ?_ ?_)
      · rcases not_and_or.mp hp with h1 | h2
        · exact Or.inl ⟨h1, Set.mem_univ _⟩
        · exact Or.inr ⟨Set.mem_univ _, h2⟩
      · rw [Measure.prod_prod, Measure.restrict_apply measurableSet_closedBall.compl]
        have hemp : (closedBall z₀ r)ᶜ ∩ ball z₀ r = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy ↦ hy.1 (ball_subset_closedBall hy.2)
        simp [hemp]
      · rw [Measure.prod_prod, hμ, mul_zero]
    refine Integrable.of_bound (by fun_prop : Measurable k).aestronglyMeasurable B ?_
    filter_upwards [ae_iff.mpr hsupp_prod] with p ⟨hp1, hp2⟩
    have hlow : δ ≤ ‖p.1 - (p.2 : ℂ)‖ := hδle p.1 hp1 p.2 hp2
    have hp1' : ‖p.1‖ ≤ ‖z₀‖ + r := by
      have hd : ‖p.1 - z₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hp1
      linarith [norm_sub_norm_le p.1 z₀]
    have hp2' : ‖(p.2 : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hp2
    have hhigh : ‖p.1 - (p.2 : ℂ)‖ ≤ ‖z₀‖ + r + R :=
      (norm_sub_le _ _).trans (by linarith only [hp1', hp2'])
    rw [Real.norm_eq_abs]; dsimp only [k]; rw [abs_neg, abs_le]
    exact ⟨by linarith [Real.log_le_log hδ hlow, neg_abs_le (Real.log δ),
        le_max_left |Real.log δ| |Real.log (‖z₀‖ + r + R)|],
      by linarith [Real.log_le_log (hδ.trans_le hlow) hhigh,
        le_abs_self (Real.log (‖z₀‖ + r + R)),
        le_max_right |Real.log δ| |Real.log (‖z₀‖ + r + R)|]⟩
  rw [setAverage_eq, smul_eq_mul]
  simp_rw [logPotential_def]
  change (volume.real (ball z₀ r))⁻¹ * ∫ y in ball z₀ r, ∫ t : ℝ, k (y, t) ∂μ = _
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with t ht
  rw [← smul_eq_mul, ← setAverage_eq]
  have hharm : HarmonicOnNhd (fun y : ℂ ↦ -Real.log ‖y - (t : ℂ)‖) (closedBall z₀ r) :=
    ((TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
      Complex.finrank_real_complex (t : ℂ)).mono fun y hy hyt ↦
        hcb_sub hy ⟨t, ht, hyt.symm⟩).neg
  exact hharm.setAverage_ball_eq hr.1

private lemma isPreconnected_compl_ofReal_Icc4 :
    IsPreconnected ((Complex.ofReal '' Set.Icc (-4 : ℝ) 4)ᶜ) := by
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  let U₂ : Set ℂ := {z : ℂ | z.im < 0}
  let U₃ : Set ℂ := {z : ℂ | z.re < -4}
  let U₄ : Set ℂ := {z : ℂ | 4 < z.re}
  have hU₁ : IsPreconnected U₁ :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hU₂ : IsPreconnected U₂ :=
    (convex_halfSpace_lt Complex.imLm.isLinear 0).isPreconnected
  have hU₃ : IsPreconnected U₃ :=
    (convex_halfSpace_lt Complex.reLm.isLinear (-4)).isPreconnected
  have hU₄ : IsPreconnected U₄ :=
    (convex_halfSpace_gt Complex.reLm.isLinear 4).isPreconnected
  have hcov : ((Complex.ofReal '' Set.Icc (-4 : ℝ) 4)ᶜ) = U₁ ∪ U₃ ∪ U₄ ∪ U₂ := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_Icc, Set.mem_union,
      Set.mem_ofPred, U₁, U₂, U₃, U₄]
    constructor
    · intro hz
      rcases lt_trichotomy z.im 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · rcases lt_or_ge z.re (-4) with hr1 | hr1
        · exact Or.inl (Or.inl (Or.inr hr1))
        · rcases lt_or_ge 4 z.re with hr2 | hr2
          · exact Or.inl (Or.inr hr2)
          · exact False.elim (hz ⟨z.re, ⟨hr1, hr2⟩, Complex.ext rfl heq.symm⟩)
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((h1 | h3) | h4) | h2) ⟨t, ht, rfl⟩
      · simp at h1
      · simp at h3; linarith [ht.1]
      · simp at h4; linarith [ht.2]
      · simp at h2
  rw [hcov]
  refine (((hU₁.union (-5 + Complex.I) (by simp [U₁]) (by simp [U₃]; norm_num) hU₃).union
    (5 + Complex.I) (Or.inl (by simp [U₁])) (by simp [U₄]; norm_num) hU₄).union
    (-5 - Complex.I) (Or.inl (Or.inr (by simp [U₃]; norm_num))) (by simp [U₂]) hU₂)

private lemma logPotential_bounds_of_supp_Icc4 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-4 : ℝ) 4)ᶜ = 0) {z : ℂ} (hz : 10 < ‖z‖) :
    -Real.log (‖z‖ + 4) ≤ logPotential μ z ∧ logPotential μ z ≤ -Real.log (‖z‖ - 4) := by
  have hnot : z ∉ Complex.ofReal '' Set.Icc (-4 : ℝ) 4 := by
    rintro ⟨t, ht, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [abs_le.mpr ht]
  have hint : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht ↦ (((ContinuousAt.norm (by fun_prop) :
        ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
          (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            hnot ⟨t, ht, h.symm⟩)).ne').neg).continuousWithinAt)
    refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C ?_
    filter_upwards [ae_iff.mpr hμ] with t ht using hC t ht
  rw [logPotential_def]
  constructor
  · have hc : -Real.log (‖z‖ + 4) = ∫ _t : ℝ, -Real.log (‖z‖ + 4) ∂μ := by simp
    rw [hc]
    refine integral_mono_ae (integrable_const _) hint ?_
    filter_upwards [ae_iff.mpr hμ] with t ht
    have ht4 : ‖(t : ℂ)‖ ≤ 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    have hle : ‖z - (t : ℂ)‖ ≤ ‖z‖ + 4 := by linarith [norm_sub_le z (t : ℂ)]
    have hpos : 0 < ‖z - (t : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hnot ⟨t, ht, h.symm⟩)
    exact neg_le_neg (Real.log_le_log hpos hle)
  · have hc : -Real.log (‖z‖ - 4) = ∫ _t : ℝ, -Real.log (‖z‖ - 4) ∂μ := by simp
    rw [hc]
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [ae_iff.mpr hμ] with t ht
    have ht4 : ‖(t : ℂ)‖ ≤ 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    have hge : ‖z‖ - 4 ≤ ‖z - (t : ℂ)‖ := by linarith [norm_sub_norm_le z (t : ℂ)]
    exact neg_le_neg (Real.log_le_log (by linarith) hge)

private lemma logPotential_stdSemicircle_le_logPotential_of_supp_Icc4
    {ν : ProbabilityMeasure ℝ} (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hbound : ∀ (a b : ℝ), -2 ≤ a → a < b → b ≤ 2 →
      (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|) ∂(ν : Measure ℝ) ≤
        (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2))
    {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-4 : ℝ) 4) :
    logPotential (stdSemicircle : Measure ℝ) z ≤ logPotential (ν : Measure ℝ) z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := exists_clampedLogPotential_ge_on_Icc hν_supp hbound (half_pos hε)
  let c₀ : ℝ := Real.exp (ε / 2)
  have hc₀ : 1 < c₀ := Real.one_lt_exp_iff.mpr (half_pos hε)
  let R : ℝ := max (max 11 (‖z‖ + 1)) (4 * (c₀ + 1) / (c₀ - 1) + 5)
  have hR11 : 11 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRz : ‖z‖ < R := by
    have h1 : ‖z‖ + 1 ≤ max 11 (‖z‖ + 1) := le_max_right _ _
    have h2 : max 11 (‖z‖ + 1) ≤ R := le_max_left _ _
    linarith only [h1, h2]
  have hRlog : Real.log ((R + 4) / (R - 4)) ≤ ε / 2 := by
    have hR_bound : 4 * (c₀ + 1) / (c₀ - 1) + 4 < R := by
      linarith [le_max_right (max 11 (‖z‖ + 1)) (4 * (c₀ + 1) / (c₀ - 1) + 5)]
    have hdiv : (R + 4) / (R - 4) ≤ c₀ := by
      rw [div_le_iff₀ (by linarith)]
      have hlt4 : 4 * (c₀ + 1) / (c₀ - 1) < R - 4 := by linarith
      have hmul := (div_lt_iff₀ (sub_pos.mpr hc₀)).mp hlt4
      linarith
    calc Real.log ((R + 4) / (R - 4)) ≤ Real.log c₀ :=
          Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv
      _ = ε / 2 := Real.log_exp _
  let K2 : Set ℂ := Complex.ofReal '' Set.Icc (-2 : ℝ) 2
  have hK2_closed : IsClosed K2 := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  let V : Set ℂ := ball (0 : ℂ) R \ K2
  have hV_open : IsOpen V := isOpen_ball.sdiff hK2_closed
  have hV_bdd : Bornology.IsBounded V := Metric.isBounded_ball.subset Set.sdiff_subset
  let u : ℂ → ℝ := logPotential (stdSemicircle : Measure ℝ)
  let w : ℂ → ℝ := fun y : ℂ ↦ clampedLogPotential (ν : Measure ℝ) M y + ε / 2
  have hsc_supp : (stdSemicircle : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 :=
    measure_mono_null
      (Set.compl_subset_compl.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      stdSemicircle_compl_Icc_two
  have hu_sub : TauCeti.SubharmonicOn u V :=
    (harmonicOnNhd_logPotential_compl_Icc (by norm_num : (0 : ℝ) ≤ 2)
      stdSemicircle_compl_Icc_two).subharmonicOn.mono fun _ hy ↦ hy.2
  have hw_neg_sub : TauCeti.SubharmonicOn (-w) V := by
    have hneg_eq : (-w) = (fun y : ℂ ↦ -clampedLogPotential (ν : Measure ℝ) M y) +
        fun _ : ℂ ↦ -(ε / 2) := by
      ext y; dsimp only [w, Pi.add_apply, Pi.neg_apply]; ring
    rw [hneg_eq]
    refine ⟨((continuous_clampedLogPotential (by norm_num : (0 : ℝ) ≤ 4) hν_supp M).neg.add
      continuous_const).continuousOn, fun y _ ↦ ?_⟩
    have hsub0 := (subharmonicOn_neg_clampedLogPotential (by norm_num : (0 : ℝ) ≤ 4) hν_supp M).2
      y (Set.mem_univ y)
    refine (hsub0.and_eventually self_mem_nhdsWithin).mp (Eventually.of_forall fun r ⟨hr, hr0⟩ ↦ ?_)
    have hc_clamp : Continuous fun x : ℂ ↦ -clampedLogPotential (ν : Measure ℝ) M x :=
      (continuous_clampedLogPotential (by norm_num : (0 : ℝ) ≤ 4) hν_supp M).neg
    have hf_int : IntegrableOn (fun x : ℂ ↦ -clampedLogPotential (ν : Measure ℝ) M x)
        (ball y r) volume :=
      (hc_clamp.continuousOn.integrableOn_compact
        (isCompact_closedBall y r)).mono_set ball_subset_closedBall
    have hc_int : IntegrableOn (fun _ : ℂ ↦ -(ε / 2)) (ball y r) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h_avg : (⨍ x in ball y r, (-clampedLogPotential (ν : Measure ℝ) M x + -(ε / 2))) =
        (⨍ x in ball y r, -clampedLogPotential (ν : Measure ℝ) M x) + -(ε / 2) := by
      rw [show (fun x : ℂ ↦ -clampedLogPotential (ν : Measure ℝ) M x + -(ε / 2)) =
        (fun x ↦ -clampedLogPotential (ν : Measure ℝ) M x) + (fun _ ↦ -(ε / 2)) from rfl,
        setAverage_add hf_int hc_int,
        setAverage_const (measure_ball_pos volume y hr0).ne' measure_ball_lt_top.ne]
    change -clampedLogPotential (ν : Measure ℝ) M y + -(ε / 2) ≤
      ⨍ x in ball y r, (-clampedLogPotential (ν : Measure ℝ) M x + -(ε / 2))
    linarith only [hr, h_avg]
  have hfront : ∀ y ∈ frontier V, u y ≤ w y := by
    intro y hy
    by_cases hyK : y ∈ K2
    · rcases hyK with ⟨x, hx, rfl⟩
      dsimp only [u, w]
      rw [logPotential_stdSemicircle_of_mem_Icc hx]
      linarith [hM x hx]
    · have hy_cb : y ∈ closedBall (0 : ℂ) R :=
        closure_ball_subset_closedBall (closure_mono Set.sdiff_subset hy.1)
      have hy_nb : y ∉ ball (0 : ℂ) R := fun hb ↦
        hy.2 (by rw [hV_open.interior_eq]; exact ⟨hb, hyK⟩)
      have hny : ‖y‖ = R := le_antisymm (by simpa using hy_cb) (not_lt.mp (by simpa using hy_nb))
      have hu_hi := (logPotential_bounds_of_supp_Icc4 hsc_supp (by linarith : 10 < ‖y‖)).2
      have hw_lo : -Real.log (R + 4) ≤ clampedLogPotential (ν : Measure ℝ) M y := by
        have hc : -Real.log (R + 4) = ∫ _t : ℝ, -Real.log (R + 4) ∂(ν : Measure ℝ) := by simp
        rw [hc, clampedLogPotential_def]
        refine integral_mono_ae (integrable_const _)
          (integrable_neg_log_max_exp hν_supp M y) ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        have ht4 : ‖(t : ℂ)‖ ≤ 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
        have hge1 : 1 ≤ ‖y - (t : ℂ)‖ := by linarith [norm_sub_norm_le y (t : ℂ)]
        have hexp1 : Real.exp (-(M : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
        rw [max_eq_right (hexp1.trans hge1)]
        exact neg_le_neg (Real.log_le_log (by linarith) (by linarith [norm_sub_le y (t : ℂ)]))
      have hlog_sub : -Real.log (R - 4) - (-Real.log (R + 4)) = Real.log ((R + 4) / (R - 4)) := by
        rw [Real.log_div (by linarith) (by linarith)]; ring
      dsimp only [u, w]
      rw [hny] at hu_hi
      linarith
  have hz2 : z ∉ K2 := fun ⟨t, ht, h⟩ ↦ hz ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩
  have hzV : z ∈ closure V := subset_closure ⟨by simpa using hRz, hz2⟩
  have hle_z := TauCeti.SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg
    hV_open hV_bdd hu_sub continuous_logPotential_stdSemicircle.continuousOn
    hw_neg_sub ((continuous_clampedLogPotential (by norm_num : (0 : ℝ) ≤ 4) hν_supp M).add
      continuous_const).continuousOn hfront z hzV
  have hclamp_le : clampedLogPotential (ν : Measure ℝ) M z ≤ logPotential (ν : Measure ℝ) z := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht ↦ (((ContinuousAt.norm (by fun_prop) :
        ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
          (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            hz ⟨t, ht, h.symm⟩)).ne').neg).continuousWithinAt)
    have hint_z : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) (ν : Measure ℝ) :=
      Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
        -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C
        (by filter_upwards [ae_iff.mpr hν_supp] with t ht using hC t ht)
    rw [clampedLogPotential_def, logPotential_def]
    refine integral_mono_ae (integrable_neg_log_max_exp hν_supp M z) hint_z ?_
    filter_upwards [ae_iff.mpr hν_supp] with t ht
    have hpos : 0 < ‖z - (t : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz ⟨t, ht, h.symm⟩)
    exact neg_le_neg (Real.log_le_log hpos (le_max_right _ _))
  dsimp only [u, w] at hle_z; linarith

private lemma logPotential_eq_stdSemicircle_on_compl_Icc4
    {ν : ProbabilityMeasure ℝ} (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hbound : ∀ (a b : ℝ), -2 ≤ a → a < b → b ≤ 2 →
      (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|) ∂(ν : Measure ℝ) ≤
        (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2)) :
    ∀ z ∈ (Complex.ofReal '' Set.Icc (-4 : ℝ) 4)ᶜ,
      logPotential (ν : Measure ℝ) z = logPotential (stdSemicircle : Measure ℝ) z := by
  let U₄ : Set ℂ := (Complex.ofReal '' Set.Icc (-4 : ℝ) 4)ᶜ
  have hU₄_open : IsOpen U₄ := (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hsc_supp : (stdSemicircle : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 :=
    measure_mono_null
      (Set.compl_subset_compl.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      stdSemicircle_compl_Icc_two
  let d : ℂ → ℝ :=
    fun z ↦ logPotential (ν : Measure ℝ) z - logPotential (stdSemicircle : Measure ℝ) z
  have hd_harm : HarmonicOnNhd d U₄ :=
    (harmonicOnNhd_logPotential_compl_Icc (by norm_num : (0 : ℝ) ≤ 4) hν_supp).sub
      (harmonicOnNhd_logPotential_compl_Icc (by norm_num : (0 : ℝ) ≤ 4) hsc_supp)
  have hd_nonneg : ∀ z ∈ U₄, 0 ≤ d z := fun z hz ↦ by
    linarith [logPotential_stdSemicircle_le_logPotential_of_supp_Icc4 hν_supp hbound hz]
  let B₀ : Set ℂ := ball (0 : ℂ) (1 / 10)
  let B₀_punct : Set ℂ := B₀ \ {0}
  have hinv_maps : Set.MapsTo (fun w : ℂ ↦ w⁻¹) B₀_punct U₄ := by
    rintro w ⟨hw_ball, hw_ne⟩ ⟨t, ht, h_eq⟩
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hnw_lt : ‖w‖ < 1 / 10 := by simpa [B₀] using hw_ball
    have h10 : 10 < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by positivity) hnw_pos]; linarith
    dsimp only at h_eq
    rw [← h_eq, Complex.norm_real, Real.norm_eq_abs] at h10
    linarith [abs_le.mpr ht]
  have hd_inv_harm : HarmonicOnNhd (d ∘ fun w : ℂ ↦ w⁻¹) B₀_punct :=
    Complex.Uniformization.harmonicOnNhd_comp_analyticOnNhd hd_harm
      (fun w hw ↦ (analyticAt_id.inv hw.2)) hinv_maps
  have hd_inv_bdd : ∃ B : ℝ, ∀ w ∈ B₀_punct, |(d ∘ fun w : ℂ ↦ w⁻¹) w| ≤ B := by
    refine ⟨Real.log (14 / 6), fun w hw ↦ ?_⟩
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hnw_lt : ‖w‖ < 1 / 10 := by simpa [B₀] using hw.1
    have h10 : 10 < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by positivity) hnw_pos]; linarith
    have hnn : 0 ≤ d w⁻¹ := hd_nonneg w⁻¹ (hinv_maps hw)
    have hhi1 := (logPotential_bounds_of_supp_Icc4 hν_supp h10).2
    have hlo2 := (logPotential_bounds_of_supp_Icc4 hsc_supp h10).1
    have hdiv_le : (‖w⁻¹‖ + 4) / (‖w⁻¹‖ - 4) ≤ 14 / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hlog_le : -Real.log (‖w⁻¹‖ - 4) - (-Real.log (‖w⁻¹‖ + 4)) ≤ Real.log (14 / 6) := by
      rw [show -Real.log (‖w⁻¹‖ - 4) - (-Real.log (‖w⁻¹‖ + 4)) =
        Real.log ((‖w⁻¹‖ + 4) / (‖w⁻¹‖ - 4)) by
          rw [Real.log_div (by linarith) (by linarith)]; ring]
      exact Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv_le
    dsimp only [Function.comp_def, d] at *
    rw [abs_of_nonneg hnn]; linarith
  obtain ⟨v, hv_harm, hv_eq⟩ :=
    Complex.Uniformization.harmonicOnNhd_removable_singularity (by norm_num : (0 : ℝ) < 1 / 10)
      hd_inv_harm hd_inv_bdd
  have hv_lim0 : Tendsto (fun w : ℂ ↦ d w⁻¹) (𝓝[≠] 0) (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let c₀ : ℝ := Real.exp ε
    have hc₀ : 1 < c₀ := Real.one_lt_exp_iff.mpr hε
    let R₀ : ℝ := max 11 (4 * (c₀ + 1) / (c₀ - 1) + 5)
    have hR₀_pos : 0 < R₀ := by positivity
    filter_upwards [inter_mem_nhdsWithin {0}ᶜ
      (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR₀_pos))] with w ⟨hw_ne, hw_ball⟩
    have hw_lt : ‖w‖ < R₀⁻¹ := by simpa using hw_ball
    have hR_lt : R₀ < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hR₀_pos (norm_pos_iff.mpr hw_ne)]
      exact hw_lt
    have h10 : 10 < ‖w⁻¹‖ := by
      linarith [le_max_left 11 (4 * (c₀ + 1) / (c₀ - 1) + 5), hR_lt]
    have hnn : 0 ≤ d w⁻¹ := hd_nonneg w⁻¹ (by
      rintro ⟨t, ht, h_eq⟩; rw [← h_eq, Complex.norm_real, Real.norm_eq_abs] at h10
      linarith [abs_le.mpr ht])
    have hhi1 := (logPotential_bounds_of_supp_Icc4 hν_supp h10).2
    have hlo2 := (logPotential_bounds_of_supp_Icc4 hsc_supp h10).1
    have hdiv_lt : (‖w⁻¹‖ + 4) / (‖w⁻¹‖ - 4) < c₀ := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 4 * (c₀ + 1) / (c₀ - 1) < ‖w⁻¹‖ - 4 := by
        linarith [lt_of_le_of_lt (le_max_right 11 (4 * (c₀ + 1) / (c₀ - 1) + 5)) hR_lt]
      have hmul := (div_lt_iff₀ (sub_pos.mpr hc₀)).mp h1
      linarith
    have hlog_lt : d w⁻¹ < ε := by
      have hsub_eq : d w⁻¹ ≤ Real.log ((‖w⁻¹‖ + 4) / (‖w⁻¹‖ - 4)) := by
        rw [Real.log_div (by linarith) (by linarith)]; dsimp only [d]; linarith
      exact hsub_eq.trans_lt ((Real.log_lt_log (div_pos (by linarith) (by linarith))
        hdiv_lt).trans_eq (Real.log_exp ε))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hlog_lt
  have hv0 : v 0 = 0 := by
    have hv_cont0 : ContinuousAt v 0 :=
      (hv_harm 0 (Metric.mem_ball_self (by norm_num))).1.continuousAt
    have hv_nhds : Tendsto v (𝓝[≠] 0) (nhds (v 0)) := hv_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hv_nhds' : Tendsto v (𝓝[≠] 0) (nhds 0) := by
      refine hv_lim0.congr' ?_
      filter_upwards [inter_mem_nhdsWithin {0}ᶜ
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10))] with w hw
      exact (hv_eq ⟨hw.2, hw.1⟩).symm
    exact tendsto_nhds_unique hv_nhds hv_nhds'
  have hv_nonneg : ∀ w ∈ B₀, 0 ≤ v w := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, hv0]
    · rw [hv_eq ⟨hw, hw0⟩]; exact hd_nonneg w⁻¹ (hinv_maps ⟨hw, hw0⟩)
  have hv_zero : EqOn v 0 B₀ :=
    TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen isOpen_ball
      (by simp [B₀]) (convex_ball (0 : ℂ) (1 / 10)).isPreconnected hv_harm hv_nonneg hv0
  have hd_11 : d 11 = 0 := by
    have hmem : ((11 : ℂ)⁻¹) ∈ B₀_punct :=
      ⟨by simp [B₀]; norm_num, inv_ne_zero (by norm_num)⟩
    have h1 := hv_zero hmem.1
    rw [hv_eq hmem] at h1
    simpa [Function.comp_def] using h1
  have hd_zero : EqOn d 0 U₄ :=
    TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen hU₄_open
      (by rintro ⟨t, ht, h⟩; have := congrArg Complex.re h; simp at this; linarith [ht.2])
      isPreconnected_compl_ofReal_Icc4 hd_harm hd_nonneg hd_11
  intro z hz
  exact sub_eq_zero.mp (hd_zero hz)

private lemma hasDerivAt_logPotential_im {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-4 : ℝ) 4)ᶜ = 0) (x : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ logPotential μ ((x : ℂ) + Complex.I * (y : ℂ)))
      (-(resolventTransform μ ((x : ℂ) + Complex.I * (y₀ : ℂ))).im) y₀ := by
  let F : ℝ → ℝ → ℝ := fun y t ↦ -Real.log ‖(x : ℂ) + Complex.I * (y : ℂ) - (t : ℂ)‖
  let F' : ℝ → ℝ → ℝ := fun y t ↦ -y / ((t - x) ^ 2 + y ^ 2)
  have hnorm_sq (y t : ℝ) :
      ‖(x : ℂ) + Complex.I * (y : ℂ) - (t : ℂ)‖ ^ 2 = (t - x) ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, one_mul, mul_zero, zero_add]
    ring
  have hderiv_pt (y t : ℝ) (hy : 0 < y) : HasDerivAt (fun s : ℝ ↦ F s t) (F' y t) y := by
    have hden_pos : 0 < (t - x) ^ 2 + y ^ 2 := by positivity
    have hFeq : (fun s : ℝ ↦ F s t) =
        fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((t - x) ^ 2 + s ^ 2) := by
      ext s; dsimp only [F]
      rw [← hnorm_sq s t, Real.log_pow]; push_cast; ring
    rw [hFeq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (t - x) ^ 2 + s ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add ((t - x) ^ 2))
    refine ((hd1.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp only [F']; field_simp [hden_pos.ne']
  let s : Set ℝ := Set.Ioo (y₀ / 2) (y₀ + 1)
  have hs : s ∈ 𝓝 y₀ := Ioo_mem_nhds (half_lt_self hy₀) (by linarith)
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y ↦ (by fun_prop : Measurable fun t : ℝ ↦ F y t).aestronglyMeasurable
  let B₀ : ℝ := max |Real.log (y₀ / 2)| |Real.log (|x| + y₀ + 4)|
  have hF_int : Integrable (F y₀) μ := by
    refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦ F y₀ t).aestronglyMeasurable
      B₀ ?_
    filter_upwards [ae_iff.mpr hμ] with t ht
    have hge : y₀ ≤ ‖(x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)‖ := by
      have him : ((x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)).im = y₀ := by simp
      calc y₀ = |((x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)).im| := by rw [him, abs_of_pos hy₀]
        _ ≤ ‖(x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)‖ := abs_im_le_norm _
    have hle : ‖(x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)‖ ≤ |x| + y₀ + 4 := by
      calc ‖(x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)‖
          ≤ ‖(x : ℂ)‖ + ‖Complex.I * (y₀ : ℂ)‖ + ‖(t : ℂ)‖ :=
            (norm_sub_le _ _).trans (by linarith [norm_add_le (x : ℂ) (Complex.I * (y₀ : ℂ))])
        _ ≤ |x| + y₀ + 4 := by
            simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
              abs_of_pos hy₀]
            linarith [abs_le.mpr ht]
    rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_neg, abs_le]
    exact ⟨by
        have hge2 : y₀ / 2 ≤ ‖(x : ℂ) + Complex.I * (y₀ : ℂ) - (t : ℂ)‖ := by linarith
        linarith [Real.log_le_log (half_pos hy₀) hge2, neg_abs_le (Real.log (y₀ / 2)),
          le_max_left |Real.log (y₀ / 2)| |Real.log (|x| + y₀ + 4)|],
      by
        linarith [Real.log_le_log (hy₀.trans_le hge) hle,
          le_abs_self (Real.log (|x| + y₀ + 4)),
          le_max_right |Real.log (y₀ / 2)| |Real.log (|x| + y₀ + 4)|]⟩
  have hF'_meas : AEStronglyMeasurable (F' y₀) μ :=
    (by fun_prop : Measurable fun t : ℝ ↦ F' y₀ t).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖F' y t‖ ≤ (y₀ / 2)⁻¹ := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hy_pos : 0 < y := lt_trans (half_pos hy₀) hy.1
    rw [Real.norm_eq_abs]; dsimp only [F']
    rw [abs_div, abs_neg, abs_of_pos hy_pos, abs_of_pos (by positivity : 0 < (t - x) ^ 2 + y ^ 2),
      div_le_iff₀ (by positivity), mul_comm]
    have hy_sq : y ^ 2 ≤ (t - x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (t - x)]
    have h1 : y * (y₀ / 2) ≤ y ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hy.1.le hy_pos.le
    calc y = (y * (y₀ / 2)) * (y₀ / 2)⁻¹ := by field_simp [(half_pos hy₀).ne']
      _ ≤ ((t - x) ^ 2 + y ^ 2) * (y₀ / 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (h1.trans hy_sq) (by positivity)
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (fun r : ℝ ↦ F r t) (F' y t) y :=
    Eventually.of_forall fun t y hy ↦ hderiv_pt y t (lt_trans (half_pos hy₀) hy.1)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    hs hF_meas hF_int hF'_meas h_bound (integrable_const _) hdiff).2
  have hval : (∫ t : ℝ, F' y₀ t ∂μ) =
      -(resolventTransform μ ((x : ℂ) + Complex.I * (y₀ : ℂ))).im := by
    rw [MeasureTheory.im_resolventTransform, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F']
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.add_re, Complex.mul_re,
      sub_zero, add_zero]
    ring
  dsimp only [F] at hmain
  simp_rw [← logPotential_def] at hmain
  rwa [hval] at hmain

private lemma eq_stdSemicircle_of_subseq_limit
    {M : ℕ → Polynomial ℂ} (hMonic : ∀ N, (M (N + 1)).Monic)
    (hdeg : ∀ N, (M (N + 1)).natDegree = N + 1)
    (hext : Filter.Tendsto
      (fun N : ℕ ↦ weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure ℝ}
    (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hconv : Tendsto (fun k : ℕ ↦ (normZeroCountingMeasure (M (φ k + 1))
      (by rw [hdeg]; positivity)).map projReal4) atTop (nhds ν)) :
    ν = stdSemicircle := by
  have hbound := intervalAverage_potential_bound_of_subseq hMonic hdeg hext hφ hν_supp hconv
  have hpot_eq := logPotential_eq_stdSemicircle_on_compl_Icc4 hν_supp hbound
  have hsc_supp : (stdSemicircle : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 :=
    measure_mono_null
      (Set.compl_subset_compl.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      stdSemicircle_compl_Icc_two
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.Measure.ext_of_im_resolventTransform fun z hz ↦ ?_
  have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hd1 := hasDerivAt_logPotential_im hν_supp z.re hz
  have hd2 := hasDerivAt_logPotential_im hsc_supp z.re hz
  have hev_eq : (fun y : ℝ ↦ logPotential (ν : Measure ℝ) ((z.re : ℂ) + Complex.I * (y : ℂ))) =ᶠ[
      𝓝 z.im] fun y : ℝ ↦
        logPotential (stdSemicircle : Measure ℝ) ((z.re : ℂ) + Complex.I * (y : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hz] with y (hy : 0 < y)
    refine hpot_eq _ ?_
    rintro ⟨t, _, ht_eq⟩
    have him := congrArg Complex.im ht_eq
    simp at him; linarith
  have hderiv_eq := (hd1.congr_of_eventuallyEq hev_eq.symm).unique hd2
  rw [hz_eq] at hderiv_eq
  linarith

/-! ### Step 4: Full convergence `ν_{M_{N+1}} → (Complex.ofReal)_# μ_sc` -/

private lemma tendsto_map_projReal4_stdSemicircle
    {M : ℕ → Polynomial ℂ} (hMonic : ∀ N : ℕ, (M (N + 1)).Monic)
    (hdeg : ∀ N : ℕ, (M (N + 1)).natDegree = N + 1)
    (hext : Filter.Tendsto
      (fun N : ℕ ↦ weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ))))) :
    Filter.Tendsto
      (fun N : ℕ ↦ (normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity)).map projReal4)
      Filter.atTop (nhds stdSemicircle) := by
  let μtilde : ℕ → ProbabilityMeasure ℝ := fun N ↦
    (normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity)).map projReal4
  have hsupp_all : ∀ N : ℕ, (μtilde N : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 := by
    intro N; dsimp only [μtilde]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_projReal4.measurable
      measurableSet_Icc.compl]
    have hemp : projReal4 ⁻¹' (Set.Icc (-4 : ℝ) 4)ᶜ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact projReal4_mem_Icc z
    simp [hemp]
  have htight :
      IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range μtilde} := by
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Set.Icc (-4 : ℝ) 4, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    simp [hsupp_all N]
  have hcomp : IsCompact (closure (Set.range μtilde)) :=
    isCompact_closure_of_isTightMeasureSet htight
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ, _, hψ_sub⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hmem : ∀ k : ℕ, μtilde (ns (ψ k)) ∈ closure (Set.range μtilde) := fun k ↦
    subset_closure ⟨ns (ψ k), rfl⟩
  obtain ⟨ν, _, ρ, hρ_mono, hρ_lim⟩ := hcomp.tendsto_subseq hmem
  let φ : ℕ → ℕ := fun k ↦ ns (ψ (ρ k))
  have hφ_mono : StrictMono φ := fun a b hab ↦ hψ_sub (hρ_mono hab)
  have hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 := by
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ_lim
      (isClosed_Icc (a := (-4 : ℝ)) (b := 4)).isOpen_compl
    dsimp only [Function.comp_def] at hliminf
    have hzero : liminf (fun i : ℕ ↦ (μtilde (ns (ψ (ρ i))) : Measure ℝ)
        (Set.Icc (-4 : ℝ) 4)ᶜ) atTop = 0 := by
      simp_rw [hsupp_all]
      exact liminf_const 0
    rw [hzero] at hliminf
    exact nonpos_iff_eq_zero.mp hliminf
  have hν_eq : ν = stdSemicircle :=
    eq_stdSemicircle_of_subseq_limit hMonic hdeg hext hφ_mono hν_supp hρ_lim
  refine ⟨ψ ∘ ρ, ?_⟩
  simpa [Function.comp_def, hν_eq] using hρ_lim

private lemma tendsto_integral_log_excess_zero
    {M : ℕ → Polynomial ℂ} (hMonic : ∀ N : ℕ, (M (N + 1)).Monic)
    (hdeg : ∀ N : ℕ, (M (N + 1)).natDegree = N + 1)
    (hext : Filter.Tendsto
      (fun N : ℕ ↦ weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ))))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ z : ℂ, Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)
        ∂(normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  have hproj_lim := tendsto_map_projReal4_stdSemicircle hMonic hdeg hext
  have hlog_ext : Tendsto (fun N : ℕ ↦
      Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹)))
      atTop (nhds (-(1 / 2 : ℝ))) := by
    have h1 := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto).comp hext
    rwa [Real.log_exp] at h1
  let U_sc_R : ℝ → ℝ := fun t ↦ -logPotential (stdSemicircle : Measure ℝ) (t : ℂ)
  have hU_cont : Continuous U_sc_R :=
    (continuous_logPotential_stdSemicircle.comp Complex.continuous_ofReal).neg
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hU_cont.continuousOn
  let B : ℝ := max 1 B₀
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  let Φ_sc : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ max (-B) (min B (U_sc_R t)), by fun_prop⟩ (2 * B) fun t₁ t₂ ↦ by
      have hbd (t : ℝ) : |max (-B) (min B (U_sc_R t))| ≤ B := by
        rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]; change |max (-B) (min B (U_sc_R t₁)) - max (-B) (min B (U_sc_R t₂))| ≤ _
      linarith [abs_sub (max (-B) (min B (U_sc_R t₁))) (max (-B) (min B (U_sc_R t₂))),
        hbd t₁, hbd t₂]
  have hΦ_eq {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 4) : Φ_sc t = U_sc_R t := by
    change max (-B) (min B (U_sc_R t)) = U_sc_R t
    have htB : |U_sc_R t| ≤ B := (hB₀ t ht).trans (le_max_right _ _)
    rw [min_eq_right (abs_le.mp htB).2, max_eq_right (abs_le.mp htB).1]
  have hsc_supp : (stdSemicircle : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0 :=
    measure_mono_null
      (Set.compl_subset_compl.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      stdSemicircle_compl_Icc_two
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2 / 4) (stdSemicircle : Measure ℝ) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / 4).continuousOn.integrableOn_compact
      isCompact_Icc |>.integrable_of_ae_notMem_eq_zero (by
        filter_upwards [ae_iff.mpr stdSemicircle_compl_Icc_two] with x hx hnot
        exact (hnot hx).elim)
  have hU_lim : Tendsto (fun N : ℕ ↦
      ∫ z : ℂ, U_sc_R (projReal4 z)
        ∂(normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ))
      atTop (nhds ((∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ)) - 1 / 2)) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hproj_lim) Φ_sc
    have hsc_eq : (∫ t : ℝ, Φ_sc t ∂(stdSemicircle : Measure ℝ)) =
        (∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ)) - 1 / 2 := by
      have h1 : (∫ t : ℝ, Φ_sc t ∂(stdSemicircle : Measure ℝ)) =
          ∫ t : ℝ, U_sc_R t ∂(stdSemicircle : Measure ℝ) :=
        integral_congr_ae (by filter_upwards [ae_iff.mpr hsc_supp] with t ht using hΦ_eq ht)
      have h2 : (∫ t : ℝ, U_sc_R t ∂(stdSemicircle : Measure ℝ)) =
          ∫ x : ℝ, (x ^ 2 / 4 - 1 / 2) ∂(stdSemicircle : Measure ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr stdSemicircle_compl_Icc_two] with x hx
        dsimp only [U_sc_R]; rw [logPotential_stdSemicircle_of_mem_Icc hx]; ring
      rw [h1, h2, integral_sub hint_x2 (integrable_const _), integral_const]
      simp
    rw [hsc_eq] at ht
    refine ht.congr fun N ↦ ?_
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map continuous_projReal4.aemeasurable Φ_sc.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ hΦ_eq (projReal4_mem_Icc z))
  let upper : ℕ → ℝ := fun N ↦ 2 * (((∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ)) +
      Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))) -
    ∫ z : ℂ, U_sc_R (projReal4 z)
      ∂(normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ))
  have hupper_lim : Tendsto upper atTop (nhds 0) := by
    have h1 := ((hlog_ext.const_add
      (∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ))).sub hU_lim).const_mul 2
    convert h1 using 2; ring
  refine squeeze_zero (fun N ↦ integral_nonneg fun z ↦
    Real.log_nonneg (by linarith [show 0 ≤ ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 by positivity]))
    (fun N ↦ ?_) hupper_lim
  have hdegN : 0 < (M (N + 1)).natDegree := by rw [hdeg N]; positivity
  let μN : Measure ℂ := (normZeroCountingMeasure (M (N + 1)) hdegN : Measure ℂ)
  have hlog_proj_int (w : ℂ) :
      Integrable (fun x : ℝ ↦ Real.log |x - projReal4 w|) (stdSemicircle : Measure ℝ) := by
    have heq : (fun x : ℝ ↦ Real.log |x - projReal4 w|) =
        fun x : ℝ ↦ Real.log ‖(x : ℂ) - (projReal4 w : ℂ)‖ := by
      ext x; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]; exact integrable_log_norm_sub_stdSemicircle (projReal4 w : ℂ)
  have hg_diff_meas : Measurable (fun z : ℂ ↦
      ∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
        ∂(stdSemicircle : Measure ℝ)) := by
    have heq : (fun z : ℂ ↦ ∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
        ∂(stdSemicircle : Measure ℝ)) =
        fun z : ℂ ↦ -logPotential (stdSemicircle : Measure ℝ) z +
          logPotential (stdSemicircle : Measure ℝ) (projReal4 z : ℂ) := by
      ext z
      have hI1 : (∫ x : ℝ, Real.log ‖(x : ℂ) - z‖ ∂(stdSemicircle : Measure ℝ)) =
          -logPotential (stdSemicircle : Measure ℝ) z := by
        rw [logPotential_def, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [norm_sub_rev, neg_neg]
      have hI2 : (∫ x : ℝ, Real.log |x - projReal4 z| ∂(stdSemicircle : Measure ℝ)) =
          -logPotential (stdSemicircle : Measure ℝ) (projReal4 z : ℂ) := by
        rw [logPotential_def, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          neg_neg]
      rw [integral_sub (integrable_log_norm_sub_stdSemicircle z) (hlog_proj_int z), hI1, hI2]
      ring
    rw [heq]
    exact (continuous_logPotential_stdSemicircle.neg.add
      (continuous_logPotential_stdSemicircle.comp
        (Complex.continuous_ofReal.comp continuous_projReal4))).measurable
  have h1 : (∫ z : ℂ, (1 / 2 : ℝ) * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) ∂μN) ≤
      ∫ z : ℂ, (∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
        ∂(stdSemicircle : Measure ℝ)) ∂μN := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [show 0 ≤ ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 by positivity]))) ?_
      (Eventually.of_forall fun z ↦ log_excess_projReal4 z)
    refine Integrable.of_bound hg_diff_meas.aestronglyMeasurable
      ((M (N + 1)).roots.map fun w ↦ |∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ - Real.log |x - projReal4 w|)
        ∂(stdSemicircle : Measure ℝ)|).sum ?_
    rw [ae_iff]
    dsimp only [μN]
    rw [coe_normZeroCountingMeasure, smul_apply, zeroCountingMeasure_def, smul_eq_mul]
    suffices h0 : ((M (N + 1)).roots.map Measure.dirac).sum
        {z : ℂ | ¬‖∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
          ∂(stdSemicircle : Measure ℝ)‖ ≤
          ((M (N + 1)).roots.map fun w ↦ |∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ -
            Real.log |x - projReal4 w|) ∂(stdSemicircle : Measure ℝ)|).sum} = 0 by
      rw [h0, mul_zero]
    have hnn_sum : ∀ r : Multiset ℂ, 0 ≤ (r.map fun w ↦ |∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ -
        Real.log |x - projReal4 w|) ∂(stdSemicircle : Measure ℝ)|).sum := fun r ↦ by
      induction r using Multiset.induction_on with
      | empty => simp
      | cons c q ihq => rw [Multiset.map_cons, Multiset.sum_cons]; linarith [abs_nonneg (∫ x : ℝ,
          (Real.log ‖(x : ℂ) - c‖ - Real.log |x - projReal4 c|) ∂(stdSemicircle : Measure ℝ))]
    induction (M (N + 1)).roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hms : MeasurableSet {z : ℂ | ¬‖∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ -
          Real.log |x - projReal4 z|) ∂(stdSemicircle : Measure ℝ)‖ ≤
          |∫ x : ℝ, (Real.log ‖(x : ℂ) - a‖ - Real.log |x - projReal4 a|)
            ∂(stdSemicircle : Measure ℝ)| + (s.map fun w ↦ |∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ -
            Real.log |x - projReal4 w|) ∂(stdSemicircle : Measure ℝ)|).sum} :=
        (measurableSet_le hg_diff_meas.norm measurable_const).compl
      rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Multiset.map_cons, Multiset.sum_cons,
        Measure.dirac_apply' a hms, Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred, not_not, Real.norm_eq_abs]; linarith [hnn_sum s]), zero_add]
      refine measure_mono_null (fun w hw ↦ ?_) ih
      simp only [Set.mem_ofPred, not_le] at hw ⊢; linarith [abs_nonneg (∫ x : ℝ,
        (Real.log ‖(x : ℂ) - a‖ - Real.log |x - projReal4 a|) ∂(stdSemicircle : Measure ℝ))]
  have hint_sum (s : Multiset ℂ) :
      Integrable (fun x : ℝ ↦ (s.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum)
        (stdSemicircle : Measure ℝ) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b q ihq =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (integrable_log_norm_sub_stdSemicircle b).add ihq
  have h2 : (∫ z : ℂ, (∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
        ∂(stdSemicircle : Measure ℝ)) ∂μN) =
      (∫ x : ℝ, ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum
        ∂(stdSemicircle : Measure ℝ)) -
      ∫ z : ℂ, U_sc_R (projReal4 z) ∂μN := by
    have hsplit_z : (∫ z : ℂ, (∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
          ∂(stdSemicircle : Measure ℝ)) ∂μN) =
        ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦
          ∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ - Real.log |x - projReal4 w|)
            ∂(stdSemicircle : Measure ℝ)).sum := by
      rw [integral_normZeroCountingMeasure_eq hdegN hg_diff_meas, hdeg N]; push_cast; rfl
    rw [hsplit_z]
    have hmult : ∀ s : Multiset ℂ,
        (s.map fun w ↦ ∫ x : ℝ, (Real.log ‖(x : ℂ) - w‖ - Real.log |x - projReal4 w|)
          ∂(stdSemicircle : Measure ℝ)).sum =
        (∫ x : ℝ, (s.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum ∂(stdSemicircle : Measure ℝ)) -
          (s.map fun w ↦ U_sc_R (projReal4 w)).sum := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons a r ih =>
        have hU_a : (∫ x : ℝ, Real.log |x - projReal4 a| ∂(stdSemicircle : Measure ℝ)) =
            U_sc_R (projReal4 a) := by
          dsimp only [U_sc_R]; rw [logPotential_def, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, neg_neg]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [integral_sub (integrable_log_norm_sub_stdSemicircle a) (hlog_proj_int a), hU_a, ih,
          integral_add (integrable_log_norm_sub_stdSemicircle a) (hint_sum r)]
        ring
    rw [hmult, mul_sub, ← integral_const_mul,
      integral_normZeroCountingMeasure_eq hdegN (g := fun z ↦ U_sc_R (projReal4 z))
        (hU_cont.comp continuous_projReal4).measurable, hdeg N]
    push_cast; rfl
  have h3 : (∫ x : ℝ, ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum
        ∂(stdSemicircle : Measure ℝ)) ≤
      (∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ)) +
        Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) := by
    have hnoatom : ∀ᵐ x : ℝ ∂(stdSemicircle : Measure ℝ), ∀ w ∈ (M (N + 1)).roots, (x : ℂ) ≠ w := by
      rw [ae_iff]
      refine measure_mono_null (t := ↑(((M (N + 1)).roots.map Complex.re).toFinset))
        (fun x hx ↦ ?_) ?_
      · simp only [Set.mem_ofPred, not_forall, not_not] at hx
        obtain ⟨w, hw, hw_eq⟩ := hx
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨w, hw, by simpa using congrArg Complex.re hw_eq.symm⟩))
      · rw [stdSemicircle_def, semicircleReal_def,
          Measure.map_apply (by fun_prop) (Finset.countable_toSet _).measurableSet]
        refine Set.Countable.measure_zero ?_ semicircleMeasure
        exact (Finset.countable_toSet _).preimage fun a b hab ↦ by simpa using hab
    have hint_lhs : Integrable (fun x : ℝ ↦ ((N + 1 : ℝ)⁻¹) *
        ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum)
        (stdSemicircle : Measure ℝ) := (hint_sum _).const_mul _
    have hrhs_eq : (∫ x : ℝ, (x ^ 2 / 4 + Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^
          (((N + 1 : ℕ) : ℝ)⁻¹))) ∂(stdSemicircle : Measure ℝ)) =
        (∫ x : ℝ, x ^ 2 / 4 ∂(stdSemicircle : Measure ℝ)) +
          Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) := by
      rw [integral_add hint_x2 (integrable_const _), integral_const]; simp
    rw [← hrhs_eq]
    refine integral_mono_ae hint_lhs (hint_x2.add (integrable_const _)) ?_
    filter_upwards [hnoatom] with x hno_root
    have hlog_eval := integral_log_norm_normZeroCountingMeasure (hMonic N) hdegN hno_root
    rw [integral_normZeroCountingMeasure_eq hdegN (by fun_prop), hdeg N] at hlog_eval
    push_cast at hlog_eval
    have hN1_pos : (0 : ℝ) < N + 1 := by positivity
    have hpt_x := (weightedSupNorm_bounds_of_natDegree_le hCpos hC
      (by omega : 1 ≤ N + 1) (hdeg N).le).2 x
    have heval_pos : 0 < ‖(M (N + 1)).eval (x : ℂ)‖ := by
      rw [(IsAlgClosed.splits (M (N + 1))).eval_eq_prod_roots_of_monic (hMonic N) (x : ℂ)]
      refine norm_pos_iff.mpr (Multiset.prod_ne_zero fun h0 ↦ ?_)
      rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
      exact sub_ne_zero.mpr (hno_root a ha) ha0
    have hsup_pos : 0 < weightedSupNorm (N + 1) (M (N + 1)) := lt_of_lt_of_le (by positivity) hpt_x
    change ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum ≤
      x ^ 2 / 4 + Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
    rw [hlog_eval, Real.rpow_def_of_pos hsup_pos, Real.log_exp]
    have hlog1 := Real.log_le_log (by positivity) hpt_x
    rw [Real.log_mul heval_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
    have hmul := mul_le_mul_of_nonneg_left hlog1 (inv_nonneg.mpr hN1_pos.le)
    push_cast at hmul ⊢
    nlinarith [inv_mul_cancel₀ hN1_pos.ne']
  rw [integral_const_mul] at h1
  dsimp only [upper]
  linarith

/-- **Zero distribution of weighted asymptotically extremal monic polynomials**
(`\label{thm:Saff-Totik-specialized}`, Part (b), `\label{eq:weighted-asymptotic-extremality}`):
if `(M (N + 1))` is a sequence of monic complex polynomials of degree `N + 1` satisfying
`lim_{N → ∞} ‖w^{N+1} M_{N+1}‖_ℝ^{1/(N+1)} = e^{-1/2}`, then their normalized zero counting
measures converge weakly in `ProbabilityMeasure ℂ` to `(Complex.ofReal)_# μ_sc`. -/
theorem tendsto_normZeroCountingMeasure_of_weighted_extremal
    {M : ℕ → Polynomial ℂ} (hMonic : ∀ N : ℕ, (M (N + 1)).Monic)
    (hdeg : ∀ N : ℕ, (M (N + 1)).natDegree = N + 1)
    (hext : Filter.Tendsto
      (fun N : ℕ ↦ weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ))))) :
    Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity))
      Filter.atTop
      (nhds (⟨(stdSemicircle : Measure ℝ).map Complex.ofReal, inferInstance⟩ :
        ProbabilityMeasure ℂ)) := by
  have hproj_lim := tendsto_map_projReal4_stdSemicircle hMonic hdeg hext
  have hexcess_lim := tendsto_integral_log_excess_zero hMonic hdeg hext
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  change Tendsto
    (fun N : ℕ ↦ ∫ z : ℂ, f z
      ∂(normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ))
    atTop (nhds (∫ z : ℂ, f z ∂((stdSemicircle : Measure ℝ).map Complex.ofReal)))
  rw [Metric.tendsto_nhds]; intro ε hε
  let g_R : ℝ →ᵇ ℝ := f.compContinuous ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  have hlim_R := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hproj_lim) g_R
  have h1_ev : ∀ᶠ N : ℕ in atTop,
      |∫ t : ℝ, f (t : ℂ) ∂(((normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity)).map
        projReal4 : ProbabilityMeasure ℝ) : Measure ℝ) -
        ∫ x : ℝ, f (x : ℂ) ∂(stdSemicircle : Measure ℝ)| < ε / 4 := by
    simpa [g_R, Real.dist_eq] using Metric.tendsto_nhds.mp hlim_R (ε / 4) (by positivity)
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 5).uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε / 4) (by positivity)
  let δ : ℝ := min (1 / 2 : ℝ) δ₀
  have hδ : 0 < δ := lt_min (by positivity) hδ₀
  let cδ : ℝ := Real.log (1 + δ ^ 2 / 36)
  have hcδ : 0 < cδ := Real.log_pos (by linarith [show 0 < δ ^ 2 / 36 by positivity])
  let K : ℝ := (2 * ‖f‖ + 1) / cδ
  have hK : 0 < K := by positivity
  have h2_ev : ∀ᶠ N : ℕ in atTop,
      K * ∫ z : ℂ, Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)
        ∂(normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ) < ε / 4 := by
    have hm := hexcess_lim.const_mul K; rw [mul_zero] at hm
    filter_upwards [Metric.tendsto_nhds.mp hm (ε / 4) (by positivity)] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK.le
      (integral_nonneg fun z ↦ Real.log_nonneg
        (by linarith [show 0 ≤ ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 by positivity])))] at hN
    exact hN
  filter_upwards [h1_ev, h2_ev] with N h1 h2
  let μN : Measure ℂ := (normZeroCountingMeasure (M (N + 1)) (by rw [hdeg]; positivity) : Measure ℂ)
  have hlog_meas : Measurable fun z : ℂ ↦ Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) := by
    fun_prop
  have hlog_int_N :
      Integrable (fun z : ℂ ↦ Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)) μN := by
    refine Integrable.of_bound hlog_meas.aestronglyMeasurable
      ((M (N + 1)).roots.map fun w ↦ |Real.log (1 + ‖w - (projReal4 w : ℂ)‖ ^ 2 / 36)|).sum ?_
    rw [ae_iff]; dsimp only [μN]; rw [coe_normZeroCountingMeasure, smul_apply,
      zeroCountingMeasure_def, smul_eq_mul]
    suffices h0 : ((M (N + 1)).roots.map Measure.dirac).sum
        {z : ℂ | ¬‖Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)‖ ≤
          ((M (N + 1)).roots.map fun w ↦
            |Real.log (1 + ‖w - (projReal4 w : ℂ)‖ ^ 2 / 36)|).sum} = 0 by
      rw [h0, mul_zero]
    have hnn : ∀ r : Multiset ℂ, 0 ≤ (r.map fun w ↦
        |Real.log (1 + ‖w - (projReal4 w : ℂ)‖ ^ 2 / 36)|).sum := fun r ↦ by
      induction r using Multiset.induction_on with
      | empty => simp
      | cons c q ihq =>
        rw [Multiset.map_cons, Multiset.sum_cons]
        linarith [abs_nonneg (Real.log (1 + ‖c - (projReal4 c : ℂ)‖ ^ 2 / 36))]
    induction (M (N + 1)).roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hms : MeasurableSet {z : ℂ | ¬‖Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)‖ ≤
          |Real.log (1 + ‖a - (projReal4 a : ℂ)‖ ^ 2 / 36)| + (s.map fun w ↦
            |Real.log (1 + ‖w - (projReal4 w : ℂ)‖ ^ 2 / 36)|).sum} :=
        (measurableSet_le hlog_meas.norm measurable_const).compl
      rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Multiset.map_cons, Multiset.sum_cons,
        Measure.dirac_apply' a hms, Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred, not_not, Real.norm_eq_abs]; linarith [hnn s]), zero_add]
      refine measure_mono_null (fun w hw ↦ ?_) ih
      simp only [Set.mem_ofPred, not_le] at hw ⊢
      linarith [abs_nonneg (Real.log (1 + ‖a - (projReal4 a : ℂ)‖ ^ 2 / 36))]
  have hsc_eq : (∫ z : ℂ, f z ∂((stdSemicircle : Measure ℝ).map Complex.ofReal)) =
      ∫ x : ℝ, f (x : ℂ) ∂(stdSemicircle : Measure ℝ) :=
    integral_map Complex.continuous_ofReal.aemeasurable f.continuous.aestronglyMeasurable
  have hproj_eq : (∫ t : ℝ, f (t : ℂ) ∂(((normZeroCountingMeasure (M (N + 1))
      (by rw [hdeg]; positivity)).map projReal4 : ProbabilityMeasure ℝ) : Measure ℝ)) =
      ∫ z : ℂ, f (projReal4 z : ℂ) ∂μN := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map continuous_projReal4.aemeasurable
      (f.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  have hnear_diff : |∫ z : ℂ, (f z - f (projReal4 z : ℂ)) ∂μN| ≤ ε / 2 := by
    calc |∫ z : ℂ, (f z - f (projReal4 z : ℂ)) ∂μN|
        ≤ ∫ z : ℂ, |f z - f (projReal4 z : ℂ)| ∂μN := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μN) (fun z : ℂ ↦ f z - f (projReal4 z : ℂ))
      _ ≤ ∫ z : ℂ, (ε / 4 + K * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)) ∂μN := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_const _).add (hlog_int_N.const_mul K)) (Eventually.of_forall fun z ↦ ?_)
          rcases lt_or_ge ‖z - (projReal4 z : ℂ)‖ δ with hlt | hge
          · have hp_mem : (projReal4 z : ℂ) ∈ closedBall (0 : ℂ) 5 := by
              rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
              linarith [abs_le.mpr (projReal4_mem_Icc z)]
            have hz_mem : z ∈ closedBall (0 : ℂ) 5 := by
              rw [mem_closedBall, dist_zero_right]
              have hp4 : ‖(projReal4 z : ℂ)‖ ≤ 4 := by
                rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (projReal4_mem_Icc z)
              linarith [norm_sub_norm_le z (projReal4 z : ℂ), min_le_left (1 / 2 : ℝ) δ₀]
            have hd_lt : dist z (projReal4 z : ℂ) < δ₀ := by
              rw [dist_eq_norm]; exact hlt.trans_le (min_le_right _ _)
            have hf_close := hunif z hz_mem (projReal4 z : ℂ) hp_mem hd_lt
            rw [Real.dist_eq] at hf_close
            have hlog_nn : 0 ≤ K * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) :=
              mul_nonneg hK.le (Real.log_nonneg
                (by linarith [show 0 ≤ ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 by positivity]))
            linarith
          · have hf_bd : |f z - f (projReal4 z : ℂ)| ≤ 2 * ‖f‖ + 1 := by
              have h1 := f.norm_coe_le_norm z
              have h2 := f.norm_coe_le_norm (projReal4 z : ℂ)
              rw [Real.norm_eq_abs] at h1 h2
              linarith [abs_sub (f z) (f (projReal4 z : ℂ)), norm_nonneg f]
            have hlog_ge : cδ ≤ Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) := by
              refine Real.log_le_log (by linarith [show 0 < δ ^ 2 / 36 by positivity]) ?_
              have : δ ^ 2 ≤ ‖z - (projReal4 z : ℂ)‖ ^ 2 := pow_le_pow_left₀ hδ.le hge 2
              linarith
            have hmul : 2 * ‖f‖ + 1 ≤ K * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) := by
              have := mul_le_mul_of_nonneg_left hlog_ge hK.le
              rwa [show K * cδ = 2 * ‖f‖ + 1 by dsimp only [K]; field_simp [hcδ.ne']] at this
            linarith [show (0 : ℝ) < ε / 4 by positivity]
      _ = ε / 4 + K * ∫ z : ℂ, Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) ∂μN := by
          rw [integral_add (integrable_const _) (hlog_int_N.const_mul K), integral_const,
            integral_const_mul]; simp
      _ ≤ ε / 4 + ε / 4 := by dsimp only [μN]; linarith only [h2]
      _ = ε / 2 := by ring
  rw [Real.dist_eq, hsc_eq]
  have hf_int1 : Integrable (fun z : ℂ ↦ f z) μN := f.integrable μN
  have hf_int2 : Integrable (fun z : ℂ ↦ f (projReal4 z : ℂ)) μN :=
    (g_R.compContinuous ⟨projReal4, continuous_projReal4⟩).integrable μN
  have hsplit_f : (∫ z : ℂ, f z ∂μN) - ∫ t : ℝ, f (t : ℂ) ∂(((normZeroCountingMeasure (M (N + 1))
      (by rw [hdeg]; positivity)).map projReal4 : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∫ z : ℂ, (f z - f (projReal4 z : ℂ)) ∂μN := by
    rw [hproj_eq, ← integral_sub hf_int1 hf_int2]
  have htri := abs_sub_le (∫ z : ℂ, f z ∂μN)
    (∫ t : ℝ, f (t : ℂ) ∂(((normZeroCountingMeasure (M (N + 1))
      (by rw [hdeg]; positivity)).map projReal4 : ProbabilityMeasure ℝ) : Measure ℝ))
    (∫ x : ℝ, f (x : ℂ) ∂(stdSemicircle : Measure ℝ))
  rw [hsplit_f] at htri
  linarith

end Papers.arxiv_2608_26038

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Local-Volatility VIX Model, Future Curve Calibration, and Marginal Invariance

Formalizes the LV-VIX stochastic dynamics, backward consistency equation, integrating-factor
VIX future curve and recursive piecewise-constant mean-reversion calibration, and marginal
invariance vs pathwise covariance separation (`arXiv:2608.01479v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.IsLVVIXDynamics`,
  `Papers.arxiv_2608_01479.IsLVVIXDynamics.isVDVDynamics`,
  `Papers.arxiv_2608_01479.lvVIX_hasVDVBackwardRelation`,
  `Papers.arxiv_2608_01479.lvVIX_backward_condExp_ae`
* `Papers.arxiv_2608_01479.lvVIX_integratingFactor_ito`,
  `Papers.arxiv_2608_01479.lvVIX_future_curve_condExp`,
  `Papers.arxiv_2608_01479.lvVIXFutureFormula`,
  `Papers.arxiv_2608_01479.hasDerivAt_lvVIXFutureFormula`
* `Papers.arxiv_2608_01479.calibratedThetaStep`,
  `Papers.arxiv_2608_01479.calibratedThetaCurve`,
  `Papers.arxiv_2608_01479.lvVIXFutureFormula_calibratedThetaCurve`,
  `Papers.arxiv_2608_01479.eq_calibratedThetaStep_of_calibrated`
* `Papers.arxiv_2608_01479.eq_european_prices_of_same_marginals`,
  `Papers.arxiv_2608_01479.exists_same_marginal_diff_covariance_of_ne`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 3 (`sec:lv-vix`, `eq:backwards_vix`, lines 639–703) and Appendix A.1 (`app:lvol`,
  lines 813–825).

## Formalization Notes

None in Section 3 (`sec:lv-vix`) or Appendix A.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2608_01479

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {u t : ℝ≥0} (hut : u ≤ t) (f : ℝ → ℝ) :
    ∫ s in Ioc u t, f (s : ℝ) ∂nnvolume = ∫ s in (u : ℝ)..(t : ℝ), f s := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
    (μ := nnvolume) f (Ioc (u : ℝ) (t : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
    (by intro _ hx; exact u.coe_nonneg.trans hx.1.le),
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) (t : ℝ) = Ioc u t by ext; simp] at hmap
  rw [← hmap, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hut)]

private lemma integrableOn_Ioc_nnvolume_toReal {T : ℝ≥0} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 T) nnvolume) :
    IntegrableOn f (Ioc 0 (T : ℝ)) volume := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff
    (μ := nnvolume) (s := Ioc 0 (T : ℝ)) (f := f)
  have hsub : Ioc 0 (T : ℝ) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  rw [map_coe_nnvolume, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc 0 (T : ℝ) = Ioc 0 T by ext; simp] at hmap
  exact hmap.mpr hf

private lemma intervalIntegral_mul_exp {k a b : ℝ} :
    ∫ s in a..b, k * Real.exp (k * s) = Real.exp (k * b) - Real.exp (k * a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (k * s))
    (fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul k).exp)
    ((by fun_prop : Continuous _).intervalIntegrable a b)

private lemma exp_mul_le_max {k a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (k * a) ≤ max 1 (Real.exp (k * b)) := by
  by_cases hk : 0 ≤ k
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hk)).trans (le_max_right _ _)
  · exact (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) ha)).trans (le_max_left _ _)

private lemma exp_mul_sub_ne_zero {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    Real.exp (k * b) - Real.exp (k * a) ≠ 0 :=
  (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hk))).ne'

private lemma integrableOn_exp_mul {k t : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 t) volume) :
    IntegrableOn (fun r ↦ Real.exp (k * r) * g r) (Ioc 0 t) volume := by
  refine (hg.norm.const_mul (max 1 (Real.exp (k * t)))).mono'
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (k * r)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (exp_mul_le_max hr.1.le hr.2) (abs_nonneg _)

private lemma integral_exp_ibp {k t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 t) volume) :
    ∫ s in (0 : ℝ)..t, k * Real.exp (k * s) * (∫ r in (0 : ℝ)..s, g r) =
      Real.exp (k * t) * (∫ r in (0 : ℝ)..t, g r) -
        ∫ r in (0 : ℝ)..t, Real.exp (k * r) * g r := by
  let μ := volume.restrict (Ioc 0 t); have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun s r ↦ if r < s then k * Real.exp (k * s) * g r else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    rw [show Function.uncurry F = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦
        k * Real.exp (k * p.1) * g p.2) by ext ⟨s, r⟩; simp [F, Set.indicator_apply]]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ k * Real.exp (k * p.1)).aestronglyMeasurable
      |>.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ((hg.norm.const_mul (|k| * max 1 (Real.exp (k * t)))).comp_snd μ).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with ⟨s, r⟩ hs
    dsimp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_mul_le_max hs.1.le hs.2) (abs_nonneg _)) (abs_nonneg _)
    · rw [abs_zero]; positivity
  have hlhs : ∫ s, (∫ r, F s r ∂μ) ∂μ =
      ∫ s in (0 : ℝ)..t, k * Real.exp (k * s) * (∫ r in (0 : ℝ)..s, g r) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun r ↦ F s r) = (Iio s).indicator (fun r ↦ k * Real.exp (k * s) * g r) by
        ext r; simp [F, Set.indicator_apply], setIntegral_indicator measurableSet_Iio,
      show Ioc 0 t ∩ Iio s = Ioo 0 s by ext r; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.le.trans hs.2⟩, h.2⟩⟩, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_const_mul]
  have hrhs : ∫ r, (∫ s, F s r ∂μ) ∂μ = Real.exp (k * t) * (∫ r in (0 : ℝ)..t, g r) -
      ∫ r in (0 : ℝ)..t, Real.exp (k * r) * g r := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [show (fun s ↦ F s r) = (Ioi r).indicator (fun s ↦ k * Real.exp (k * s) * g r) by
          ext s; simp [F, Set.indicator_apply], setIntegral_indicator measurableSet_Ioi,
        show Ioc 0 t ∩ Ioi r = Ioc r t by ext s; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩,
          fun h ↦ ⟨⟨hr.1.trans h.1, h.2⟩, h.1⟩⟩, ← intervalIntegral.integral_of_le hr.2,
        intervalIntegral.integral_mul_const, intervalIntegral_mul_exp, sub_mul],
      integral_sub (hg.const_mul _) (integrableOn_exp_mul hg), integral_const_mul,
      intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  rw [← hlhs, ← hrhs, MeasureTheory.integral_integral_swap hF_int]

private lemma integrableOn_theta_of_isItoProcess {X H : ℝ≥0 → Ω → ℝ} {k : ℝ} {θ : ℝ → ℝ}
    (hk : k ≠ 0) (hv : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ (s : ℝ) - X s ω)) H) (s : ℝ≥0) :
    IntegrableOn θ (Ioc 0 (s : ℝ)) volume := by
  have := (hv.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω₀, hdrift₀, hcX₀⟩ := (hv.ae_integrableOn_drift.and hv.ae_continuous_X).exists
  have h2 : IntegrableOn (fun r ↦ θ r - X r.toNNReal ω₀) (Ioc 0 (s : ℝ)) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Ioc_nnvolume_toReal (f := fun r : ℝ ↦ k * (θ r - X r.toNNReal ω₀))
        (by simpa only [Real.toNNReal_coe] using hdrift₀ s)).const_mul k⁻¹)
      (fun r _ ↦ ?_) measurableSet_Ioc
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  exact (h2.add ((hcX₀.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self)).congr_fun (fun r _ ↦ by simp [Pi.add_apply]) measurableSet_Ioc

private lemma brownianIntegrable_of_exp_mul {k : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_exp : BrownianIntegrable ℱ P (fun s ω ↦ Real.exp (k * (s : ℝ)) * H s ω)) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩
  have htime : ∀ᵐ s ∂(Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))), s ≤ T :=
    NNReal.comap_volume_restrict_Ioc T ▸ (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2
  refine ((hH_exp.memLp T).norm.const_mul (max 1 (Real.exp (-k * (T : ℝ))))).mono'
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae htime |>.mono fun ⟨s, ω⟩ hs ↦ ?_)
  change |H s ω| ≤ max 1 (Real.exp (-k * (T : ℝ))) * |Real.exp (k * (s : ℝ)) * H s ω|
  conv_lhs => rw [show H s ω = Real.exp (-k * (s : ℝ)) * (Real.exp (k * (s : ℝ)) * H s ω) by
    rw [← mul_assoc, ← Real.exp_add]; simp]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (exp_mul_le_max s.coe_nonneg (NNReal.coe_le_coe.mpr hs)) (abs_nonneg _)

private lemma lvVIX_integratingFactor_zero {X H : ℝ≥0 → Ω → ℝ} {k : ℝ} {θ : ℝ → ℝ}
    (hv : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ (s : ℝ) - X s ω)) H)
    (hH_exp : BrownianIntegrable ℱ P (fun s ω ↦ Real.exp (k * (s : ℝ)) * H s ω)) (s : ℝ≥0) :
    (fun ω ↦ Real.exp (k * (s : ℝ)) * X s ω) =ᵐ[P] fun ω ↦
      X 0 ω + k * (∫ u in (0 : ℝ)..(s : ℝ), Real.exp (k * u) * θ u) +
        hv.isFilteredPreBrownian.itoIntegral
          (fun r ω' ↦ Real.exp (k * (r : ℝ)) * H r ω') s ω := by
  let hW := hv.isFilteredPreBrownian; have hcW := hv.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_exp : ℝ≥0 → Ω → ℝ := fun r ω ↦ Real.exp (k * (r : ℝ)) * H r ω
  have hH := brownianIntegrable_of_exp_mul
    hv.locallyBrownianIntegrable_diff.isStronglyPredictable hH_exp
  by_cases hk : k = 0
  · subst hk
    filter_upwards [hv.eq_indist, hW.localItoIntegral_eq_itoIntegral_indist hcW hH] with ω hX hL
    have hXs := hX s; rw [hL s] at hXs
    simpa only [zero_mul, Real.exp_zero, one_mul, integral_zero, add_zero] using hXs
  · have hθ_int := integrableOn_theta_of_isItoProcess hk hv s
    let w : ℝ≥0 → ℝ := fun r ↦ k * Real.exp (k * (r : ℝ))
    have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hcW hH (zero_le : (0 : ℝ≥0) ≤ s)
      (by fun_prop : Continuous w).aestronglyMeasurable
      ⟨|k| * max 1 (Real.exp (k * (s : ℝ))), fun r hr ↦ by
        dsimp only [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_left
          (exp_mul_le_max r.coe_nonneg (NNReal.coe_le_coe.mpr hr.2)) (abs_nonneg _)⟩
    let K_uncut : ℝ≥0 → Ω → ℝ :=
      (fun u ω ↦ Real.exp (k * (s : ℝ)) * H u ω) + (fun u ω ↦ (-1) * H_exp u ω)
    have hK_bi := (hH.const_mul (Real.exp (k * (s : ℝ)))).add (hH_exp.const_mul (-1))
    let K_cut : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ s then K_uncut u ω else 0
    have hsm := hK_bi.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
      (measurableSet_Iic (a := s))
    have hK_cut_bi : BrownianIntegrable ℱ P K_cut := ⟨hsm, fun T ↦ (hK_bi.memLp T).norm.mono'
      (hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, K_cut]; split_ifs <;> [exact le_rfl; simp])⟩
    let K_tail : ℝ≥0 → Ω → ℝ :=
      fun u ω ↦ (if u ∈ Ioc 0 s then ∫ r in Ioc u s, w r ∂nnvolume else 0) * H u ω
    have hK_tail_eq : K_tail = fun u ω ↦ if u ∈ Ioc 0 s then K_uncut u ω else 0 := by
      ext u ω; dsimp only [K_tail, K_uncut, Pi.add_apply, H_exp]; by_cases hu : u ∈ Ioc 0 s
      · simp only [hu, ↓reduceIte]
        rw [(integral_Ioc_nnvolume_eq_intervalIntegral hu.2
          (fun x ↦ k * Real.exp (k * x))).trans intervalIntegral_mul_exp]; ring
      · simp only [hu, ↓reduceIte, zero_mul]
    have hcongr := hW.itoIntegral_congr_indist hcW hK_cut_bi (hK_tail_eq ▸
      hK_bi.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero measurableSet_Ioc)
      fun T ↦ by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (timeMeasure_def T ▸ ae_restrict_mem measurableSet_Ioc)] with ⟨u, ω⟩ hu
        change K_cut u ω = K_tail u ω; rw [hK_tail_eq]; dsimp only [K_cut]
        simp [show u ∈ Ioc 0 s ↔ u ≤ s from ⟨(·.2), (⟨hu.1, ·⟩)⟩]
    filter_upwards [hfub, hcongr.ae_eq_eval s,
      (hW.itoIntegral_indicator_Iic_indist hcW hK_bi s).ae_eq_eval s,
      (hW.itoIntegral_add_indist hcW (hH.const_mul _) (hH_exp.const_mul (-1))).ae_eq_eval s,
      (hW.itoIntegral_const_mul_indist hcW hH (Real.exp (k * (s : ℝ)))).ae_eq_eval s,
      (hW.itoIntegral_const_mul_indist hcW hH_exp (-1)).ae_eq_eval s,
      hW.itoIntegral_zero_ae_eq hcW hH, hv.ae_continuous_X,
      hW.ae_continuous_itoIntegral hcW hH, hv.ae_integrableOn_drift,
      hW.localItoIntegral_eq_itoIntegral_indist hcW hH, hv.eq_indist]
      with ω hfubω hconω h1 h2 h3 h4 hM0 hc_X hc_M hdriftω hlocω hXω
    let g : ℝ → ℝ := fun r ↦ k * (θ r - X r.toNNReal ω)
    let M : ℝ → ℝ := fun r ↦ hW.itoIntegral H r.toNNReal ω
    have hg_int : IntegrableOn g (Ioc 0 (s : ℝ)) volume :=
      integrableOn_Ioc_nnvolume_toReal (by simpa only [g, Real.toNNReal_coe] using hdriftω s)
    have hA_eq (r : ℝ≥0) :
        ∫ u in Ioc 0 r, k * (θ (u : ℝ) - X u ω) ∂nnvolume = ∫ u in (0 : ℝ)..(r : ℝ), g u := by
      simpa only [g, Real.toNNReal_coe, NNReal.coe_zero] using
        integral_Ioc_nnvolume_eq_intervalIntegral (zero_le : 0 ≤ r) g
    have hM_fub : ∫ r in (0 : ℝ)..(s : ℝ), k * Real.exp (k * r) * M r =
        Real.exp (k * (s : ℝ)) * hW.itoIntegral H s ω - hW.itoIntegral H_exp s ω := by
      have hM_real : ∫ r in Ioc 0 s, w r * hW.itoIntegral H r ω ∂nnvolume =
          ∫ r in (0 : ℝ)..(s : ℝ), k * Real.exp (k * r) * M r := by
        simpa [w, M, Real.toNNReal_coe] using integral_Ioc_nnvolume_eq_intervalIntegral
          (zero_le : 0 ≤ s) (fun r ↦ k * Real.exp (k * r) * M r)
      rw [← hM_real, ← setIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ show w r *
          (hW.itoIntegral H r ω - hW.itoIntegral H 0 ω) = w r * hW.itoIntegral H r ω by
          rw [show hW.itoIntegral H 0 ω = 0 from hM0, sub_zero]), hfubω, ← hconω,
        show hW.itoIntegral K_cut s ω = hW.itoIntegral K_uncut (s ⊓ s) ω from h1, min_self,
        h2, Pi.add_apply, Pi.add_apply, h3, h4]; ring
    have hIX_1 : ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (k * r) * g r =
        k * (∫ r in (0 : ℝ)..(s : ℝ), Real.exp (k * r) * θ r) -
          ∫ r in (0 : ℝ)..(s : ℝ), k * Real.exp (k * r) * X r.toNNReal ω := by
      have h1' : IntervalIntegrable (fun r ↦ k * (Real.exp (k * r) * θ r)) volume 0 (s : ℝ) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr
          (integrableOn_exp_mul hθ_int)).const_mul k
      have h2' : IntervalIntegrable (fun r ↦ k * Real.exp (k * r) * X r.toNNReal ω) volume 0
          (s : ℝ) := ((by fun_prop : Continuous fun r : ℝ ↦ k * Real.exp (k * r)).mul
        (hc_X.comp continuous_real_toNNReal)).intervalIntegrable 0 (s : ℝ)
      rw [show (fun r ↦ Real.exp (k * r) * g r) = fun r ↦ k * (Real.exp (k * r) * θ r) -
          k * Real.exp (k * r) * X r.toNNReal ω by ext r; dsimp only [g]; ring,
        intervalIntegral.integral_sub h1' h2', intervalIntegral.integral_const_mul]
    have hIX_2 : ∫ r in (0 : ℝ)..(s : ℝ), k * Real.exp (k * r) * X r.toNNReal ω =
        (Real.exp (k * (s : ℝ)) * X 0 ω - X 0 ω) + (Real.exp (k * (s : ℝ)) *
          (∫ u in (0 : ℝ)..(s : ℝ), g u) - ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (k * r) * g r) +
          (Real.exp (k * (s : ℝ)) * hW.itoIntegral H s ω - hW.itoIntegral H_exp s ω) := by
      have hAi : IntervalIntegrable (fun r ↦ k * Real.exp (k * r) * ∫ u in (0 : ℝ)..r, g u)
          volume 0 (s : ℝ) := ((by fun_prop : Continuous
          fun r : ℝ ↦ k * Real.exp (k * r)).continuousOn.mul (uIcc_of_le s.coe_nonneg ▸
            intervalIntegral.continuousOn_primitive_interval'
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr hg_int)
              left_mem_uIcc)).intervalIntegrable_of_Icc s.coe_nonneg
      have hMi : IntervalIntegrable (fun r ↦ k * Real.exp (k * r) * M r) volume 0 (s : ℝ) :=
        ((by fun_prop : Continuous fun r : ℝ ↦ k * Real.exp (k * r)).mul
          (hc_M.comp continuous_real_toNNReal)).intervalIntegrable 0 (s : ℝ)
      have hX0i : IntervalIntegrable (fun r ↦ k * Real.exp (k * r) * X 0 ω) volume 0 (s : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (s : ℝ)
      rw [intervalIntegral.integral_of_le s.coe_nonneg, setIntegral_congr_fun measurableSet_Ioc
        fun r hr ↦ (by
          have hXr := hXω r.toNNReal
          rw [hlocω r.toNNReal, hA_eq, Real.coe_toNNReal r hr.1.le] at hXr
          dsimp only [M]; rw [hXr]; ring :
          k * Real.exp (k * r) * X r.toNNReal ω = k * Real.exp (k * r) * X 0 ω +
            k * Real.exp (k * r) * (∫ u in (0 : ℝ)..r, g u) + k * Real.exp (k * r) * M r),
        ← intervalIntegral.integral_of_le s.coe_nonneg, intervalIntegral.integral_add
        (hX0i.add hAi) hMi, intervalIntegral.integral_add hX0i hAi,
        intervalIntegral.integral_mul_const, intervalIntegral_mul_exp, mul_zero, Real.exp_zero,
        integral_exp_ibp s.coe_nonneg hg_int, hM_fub]; ring
    have hXs : X s ω = X 0 ω + (∫ u in (0 : ℝ)..(s : ℝ), g u) + hW.itoIntegral H s ω := by
      simpa only [hlocω s, hA_eq] using hXω s
    linear_combination Real.exp (k * (s : ℝ)) * hXs + hIX_1 - hIX_2

end PrivateHelpers

/-! ### 1. LV-VIX Model Dynamics and Backward Relation (Section 3) -/

section LVVIXDynamics

/-- Local-Volatility VIX (LV-VIX) model dynamics (`sec:lv-vix`, L642–646): `(W_S, W_X)` is a
`\rho`-correlated Brownian pair, `dS_t = \sqrt{v_t} S_t dW_t^{(S)}`, `v_t = \psi_t(X_t)`, and
`dX_t = k (\theta_t - X_t) dt + \sigma_{LV}(t, X_t) X_t dW_t^{(X)}` with `k > 0`, nonnegative
bounded `\theta` and `\sigma_{LV}`, and a.s. positive paths. -/
def IsLVVIXDynamics {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W_S W_X : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (S X v : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ → ℝ) (k : ℝ) (θ : ℝ → ℝ) (σLV : ℝ → ℝ → ℝ) : Prop :=
  0 < k ∧ IsFilteredCorrelatedBrownian ℱ ρ W_S W_X P ∧
    IsItoProcess ℱ W_S P S 0 (fun t ω ↦ Real.sqrt (v t ω) * S t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
    IsItoProcess ℱ W_X P X (fun t ω ↦ k * (θ (t : ℝ) - X t ω))
      (fun t ω ↦ σLV (t : ℝ) (X t ω) * X t ω) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω) ∧
    (∀ t ω, v t ω = ψ (t : ℝ) (X t ω)) ∧ (∀ t x, 0 < x → 0 ≤ ψ t x) ∧ (∀ t, 0 ≤ θ t) ∧
    (∃ Mθ : ℝ, ∀ t, θ t ≤ Mθ) ∧ (∀ t x, 0 < x → 0 ≤ σLV t x) ∧
    (∃ Mσ : ℝ, ∀ t x, 0 < x → σLV t x ≤ Mσ)

/-- Definitional `↔` characterization of `IsLVVIXDynamics`. -/
@[simp, grind =]
lemma isLVVIXDynamics_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W_S W_X : ℝ≥0 → Ω → ℝ} {ρ : ℝ} {S X v : ℝ≥0 → Ω → ℝ}
    {ψ : ℝ → ℝ → ℝ} {k : ℝ} {θ : ℝ → ℝ} {σLV : ℝ → ℝ → ℝ} :
    IsLVVIXDynamics ℱ P W_S W_X ρ S X v ψ k θ σLV ↔
      0 < k ∧ IsFilteredCorrelatedBrownian ℱ ρ W_S W_X P ∧
      IsItoProcess ℱ W_S P S 0 (fun t ω ↦ Real.sqrt (v t ω) * S t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
      IsItoProcess ℱ W_X P X (fun t ω ↦ k * (θ (t : ℝ) - X t ω))
        (fun t ω ↦ σLV (t : ℝ) (X t ω) * X t ω) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω) ∧
      (∀ t ω, v t ω = ψ (t : ℝ) (X t ω)) ∧ (∀ t x, 0 < x → 0 ≤ ψ t x) ∧ (∀ t, 0 ≤ θ t) ∧
      (∃ Mθ : ℝ, ∀ t, θ t ≤ Mθ) ∧ (∀ t x, 0 < x → 0 ≤ σLV t x) ∧
      (∃ Mσ : ℝ, ∀ t x, 0 < x → σLV t x ≤ Mσ) := Iff.rfl

/-- Every LV-VIX system embeds into `IsVDVDynamics` with `\mu(t,x) = k(\theta_t - x)` and
`\sigma(t,x) = \sigma_{LV}(t,x) x`. -/
theorem IsLVVIXDynamics.isVDVDynamics {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W_S W_X : ℝ≥0 → Ω → ℝ} {ρ : ℝ}
    {S X v : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} {k : ℝ} {θ : ℝ → ℝ} {σLV : ℝ → ℝ → ℝ}
    (h : IsLVVIXDynamics ℱ P W_S W_X ρ S X v ψ k θ σLV) :
    IsVDVDynamics ℱ P W_S W_X ρ S X v ψ (fun t x ↦ k * (θ t - x)) (fun t x ↦ σLV t x * x) := by
  obtain ⟨hk, hcorr, hS, hS_pos, hX, hX_pos, hv, hψ, hθ_nn, ⟨Mθ, hMθ⟩, hσ_nn, ⟨Mσ, hMσ⟩⟩ :=
    isLVVIXDynamics_iff.mp h
  refine isVDVDynamics_iff.mpr ⟨hcorr, hS, hS_pos, hX, hX_pos, hv, hψ,
    ⟨k * max Mθ 0 + k + max Mσ 0 + 1, by positivity, fun t x hx ↦ ?_⟩⟩
  have h1 : |k * (θ t - x)| ≤ k * max Mθ 0 + k * x := by
    rw [abs_mul, abs_of_pos hk]
    calc k * |θ t - x| ≤ k * (|θ t| + |x|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hk.le
      _ ≤ k * (max Mθ 0 + x) := by
        rw [abs_of_pos hx]; exact mul_le_mul_of_nonneg_left
          (by linarith [abs_of_nonneg (hθ_nn t), hMθ t, le_max_left Mθ 0]) hk.le
      _ = k * max Mθ 0 + k * x := by ring
  have h2 : |σLV t x * x| ≤ max Mσ 0 * x := by
    rw [abs_mul, abs_of_pos hx]; exact mul_le_mul_of_nonneg_right
      ((abs_of_nonneg (hσ_nn t x hx)).symm ▸ (hMσ t x hx).trans (le_max_left _ _)) hx.le
  nlinarith [le_max_right Mθ 0, le_max_right Mσ 0, mul_nonneg hk.le (le_max_right Mθ 0)]

/-- Specialization of `HasVDVBackwardRelation` to the LV-VIX drift and diffusion. -/
theorem lvVIX_hasVDVBackwardRelation {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ k t x : ℝ}
    {θ : ℝ → ℝ} {σLV ψ : ℝ → ℝ → ℝ} :
    HasVDVBackwardRelation Q Θ (fun s y ↦ k * (θ s - y)) (fun s y ↦ σLV s y * y) ψ t x ↔
      ψ t x = horizonExpectation Q ψ Θ t x -
        Θ * (2 * k * x * (θ t - x) + σLV t x ^ 2 * x ^ 2) := by
  rw [hasVDVBackwardRelation_iff]; constructor <;> intro h <;> linarith
    [show (σLV t x * x) ^ 2 = σLV t x ^ 2 * x ^ 2 by ring,
     show 2 * x * (k * (θ t - x)) = 2 * k * x * (θ t - x) by ring]

/-- Almost-sure LV-VIX backward equation (`eq:backwards_vix`, L673):
`\psi_t(X_t) = \mathbb{E}[\psi_{t+\Theta}(X_{t+\Theta}) \mid X_t] -
\Theta[2 k X_t (\theta_t - X_t) + \sigma_{LV}^2(t, X_t) X_t^2]`. -/
theorem lvVIX_backward_condExp_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ k : ℝ} {θ : ℝ → ℝ} {σLV ψ : ℝ → ℝ → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hrel : ∀ x : ℝ,
      HasVDVBackwardRelation Q Θ (fun s y ↦ k * (θ s - y)) (fun s y ↦ σLV s y * y) ψ (t : ℝ) x)
    (hmarkov : P[fun ω ↦ ψ ((t : ℝ) + Θ) (X ((t : ℝ) + Θ).toNNReal ω) |
        MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ horizonExpectation Q ψ Θ (t : ℝ) (X t ω)) :
    (fun ω ↦ ψ (t : ℝ) (X t ω)) =ᵐ[P] fun ω ↦
      P[fun ω' ↦ ψ ((t : ℝ) + Θ) (X ((t : ℝ) + Θ).toNNReal ω') |
        MeasurableSpace.comap (X t) inferInstance] ω -
      Θ * (2 * k * X t ω * (θ (t : ℝ) - X t ω) + σLV (t : ℝ) (X t ω) ^ 2 * X t ω ^ 2) := by
  filter_upwards [hmarkov] with ω hω
  rw [hω]; exact lvVIX_hasVDVBackwardRelation.mp (hrel (X t ω))

private lemma isItoProcess_exp_bm {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (μ₀ : ℝ) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t ω, 0 < Z t ω) ∧
      IsItoProcess ℱ W P Z (fun t ω ↦ μ₀ * Z t ω) Z := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W', hW'_pred, hW'_ind⟩ := (show StronglyAdapted ℱ W from
      fun t ↦ (hW.adapted t).stronglyMeasurable)
    |>.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hcW.mono fun _ hc ↦ hc.isLeftContinuous)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (μ₀ - 1 / 2) * (t : ℝ) + W' t ω
  have hY_ito : IsItoProcess ℱ W P Y (fun _ _ ↦ μ₀ - 1 / 2) (fun _ _ ↦ 1) := by
    refine ⟨hW, hcW, (((NNReal.continuous_coe.measurable.const_mul (μ₀ - 1 / 2)).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable).add hW'_pred, ?_,
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_const
        (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    · filter_upwards [hcW, hW'_ind] with ω hcω hind
      rw [show (fun t : ℝ≥0 ↦ Y t ω) = fun t : ℝ≥0 ↦ (μ₀ - 1 / 2) * (t : ℝ) + W t ω from
        funext fun t ↦ by simp [Y, hind t]]
      exact (continuous_const.mul NNReal.continuous_coe).add hcω
    · filter_upwards [hW.eval_zero_ae_eq_zero, hW'_ind,
        hW.localItoIntegral_const_indist hcW (ξ := fun _ ↦ 1) stronglyMeasurable_const] with
        ω hW0 hind hl t
      rw [show Y t ω = (μ₀ - 1 / 2) * (t : ℝ) + W t ω by simp [Y, hind t],
        show Y 0 ω = 0 by simp [Y, hind 0, hW0], zero_add, setIntegral_const, smul_eq_mul,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, hl t, hW0, sub_zero]
      ring
  have hcomp := hY_ito.comp_contDiff (F := Real.exp) Real.contDiff_exp
  refine ⟨fun t ω ↦ Real.exp (Y t ω), fun _ _ ↦ Real.exp_pos _, ?_⟩
  rwa [show (fun t ω ↦ deriv Real.exp (Y t ω) * (μ₀ - 1 / 2) +
      (1 / 2 : ℝ) * deriv (deriv Real.exp) (Y t ω) * (1 : ℝ) ^ 2) =
      fun t ω ↦ μ₀ * Real.exp (Y t ω) by ext t ω; simp only [Real.deriv_exp]; ring,
    show (fun t ω ↦ deriv Real.exp (Y t ω) * (1 : ℝ)) = fun t ω ↦ Real.exp (Y t ω) by
      ext t ω; simp only [Real.deriv_exp, mul_one]] at hcomp

/-- **Non-vacuity witness for `IsLVVIXDynamics` and `IsVDVDynamics`**: on a nontrivial canonical
correlated-Brownian space (`\rho = -1/2`), `S_t` (driftless GBM), `X_t = 1 + Z_t` (shifted
mean-reverting GBM with `k = 1`, `\theta \equiv 1`, `\sigma_{LV}(t, x) = \max(0, (x - 1) / x)`),
and `v_t = \psi_t(X_t) = 1` jointly satisfy `IsLVVIXDynamics` and `IsVDVDynamics` with strictly
positive `k`, `\theta`, and pathwise `\sigma_{LV}(t, X_t(\omega)) > 0`. -/
theorem exists_isLVVIXDynamics_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (W_S W_X S X v : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ → ℝ) (k ρ : ℝ) (θ : ℝ → ℝ) (σLV : ℝ → ℝ → ℝ),
      Nontrivial Ω ∧ 0 < k ∧ ρ ≠ 0 ∧ (∀ t, 0 < θ t) ∧ (∀ (t : ℝ≥0) (ω : Ω),
        0 < σLV (t : ℝ) (X t ω)) ∧
      IsLVVIXDynamics ℱ P W_S W_X ρ S X v ψ k θ σLV ∧
      IsVDVDynamics ℱ P W_S W_X ρ S X v ψ (fun t x ↦ k * (θ t - x)) (fun t x ↦ σLV t x * x) := by
  obtain ⟨Ω, mΩ, ℱ, P, W_S, W_X, hnt, hcorr, _⟩ :=
    exists_nontrivial_isFilteredCorrelatedBrownian (ρ := -(1 / 2 : ℝ)) (by norm_num)
  obtain ⟨S, hS_pos, hS_ito⟩ := isItoProcess_exp_bm hcorr.isFilteredPreBrownianReal_fst
    hcorr.ae_continuous_fst 0
  obtain ⟨Z, hZ_pos, hZ_ito⟩ := isItoProcess_exp_bm hcorr.isFilteredPreBrownianReal_snd
    hcorr.ae_continuous_snd (-1)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + Z t ω
  let σLV : ℝ → ℝ → ℝ := fun _ x ↦ max 0 ((x - 1) / x)
  have hX_ito_raw := (IsItoProcess.const hcorr.isFilteredPreBrownianReal_snd
    hcorr.ae_continuous_snd (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const).add hZ_ito
  have hX_ito : IsItoProcess ℱ W_X P X (fun t ω ↦ 1 * (1 - X t ω))
      (fun t ω ↦ σLV (t : ℝ) (X t ω) * X t ω) := by
    convert hX_ito_raw using 1
    · ext t ω; simp [X]
    · ext t ω
      have hZ := hZ_pos t ω
      have hXpos : 0 < 1 + Z t ω := by linarith
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, σLV, X, add_sub_cancel_left]
      rw [max_eq_right (div_nonneg hZ.le hXpos.le), div_mul_cancel₀ _ hXpos.ne']
  have hS_ito' : IsItoProcess ℱ W_S P S 0 (fun t ω ↦ Real.sqrt (1 : ℝ) * S t ω) := by
    convert hS_ito using 1
    · ext t ω; simp
    · ext t ω; simp
  have hLV : IsLVVIXDynamics ℱ P W_S W_X (-(1 / 2 : ℝ)) S X (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1
      (fun _ ↦ 1) σLV :=
    isLVVIXDynamics_iff.mpr ⟨one_pos, hcorr, hS_ito', .of_forall fun ω t ↦ hS_pos t ω, hX_ito,
      .of_forall fun ω t ↦ by dsimp [X]; linarith [hZ_pos t ω], fun _ _ ↦ rfl,
      fun _ _ _ ↦ zero_le_one, fun _ ↦ zero_le_one, ⟨1, fun _ ↦ le_rfl⟩,
      fun _ _ _ ↦ le_max_left _ _, ⟨1, fun _ x hx ↦ max_le zero_le_one
        ((div_le_one hx).mpr (by linarith))⟩⟩
  exact ⟨Ω, mΩ, ℱ, P, W_S, W_X, S, X, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, -(1 / 2 : ℝ), fun _ ↦ 1, σLV,
    hnt, one_pos, by norm_num, fun _ ↦ one_pos, fun t ω ↦ by
      dsimp only [σLV, X]; rw [add_sub_cancel_left]
      exact lt_max_of_lt_right (div_pos (hZ_pos t ω) (by linarith [hZ_pos t ω])),
    hLV, hLV.isVDVDynamics⟩

end LVVIXDynamics

/-! ### 2. Integrating Factor and VIX Future Curve Calibration (Appendix A.1) -/

section FutureCurveCalibration

/-- Integrating-factor Itô identity (Appendix A.1, L818): for `t \le T`,
`\exp(k(T - t)) X_T = X_t + k \int_t^T \exp(k(u - t)) \theta_u\,du +
\exp(-k t) (\int_0^T e^{k s} H_s dW_s - \int_0^t e^{k s} H_s dW_s)` a.s. -/
theorem lvVIX_integratingFactor_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X H : ℝ≥0 → Ω → ℝ}
    {k : ℝ} {θ : ℝ → ℝ}
    (hv : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ (s : ℝ) - X s ω)) H)
    (hH_exp : BrownianIntegrable ℱ P (fun s ω ↦ Real.exp (k * (s : ℝ)) * H s ω))
    {t T : ℝ≥0} (htT : t ≤ T) :
    (fun ω ↦ Real.exp (k * ((T : ℝ) - t)) * X T ω) =ᵐ[P] fun ω ↦
      X t ω + k * (∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * (u - t)) * θ u) +
        Real.exp (-k * (t : ℝ)) *
          (hv.isFilteredPreBrownian.itoIntegral
              (fun s ω' ↦ Real.exp (k * (s : ℝ)) * H s ω') T ω -
            hv.isFilteredPreBrownian.itoIntegral
              (fun s ω' ↦ Real.exp (k * (s : ℝ)) * H s ω') t ω) := by
  have := (hv.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  by_cases hk : k = 0
  · subst hk; filter_upwards [lvVIX_integratingFactor_zero hv hH_exp T,
      lvVIX_integratingFactor_zero hv hH_exp t] with ω hT ht'
    simp only [zero_mul, Real.exp_zero, one_mul, neg_zero, add_zero] at hT ht' ⊢; linarith
  · have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
      (integrableOn_exp_mul (k := k) (integrableOn_theta_of_isItoProcess hk hv T))
    have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htT
    have hsplit : (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (k * u) * θ u) -
        (∫ u in (0 : ℝ)..(t : ℝ), Real.exp (k * u) * θ u) =
        ∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * u) * θ u := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_of_le T.coe_nonneg ▸ uIcc_of_le t.coe_nonneg ▸
          Icc_subset_Icc_right htT'))
        (hint.mono_set (uIcc_of_le T.coe_nonneg ▸ uIcc_of_le htT' ▸
          Icc_subset_Icc_left t.coe_nonneg))]
    have hexp_shift : Real.exp (-k * (t : ℝ)) * (∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * u) * θ u) =
        ∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * (u - t)) * θ u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    let I := hv.isFilteredPreBrownian.itoIntegral (fun s ω' ↦ Real.exp (k * (s : ℝ)) * H s ω')
    filter_upwards [lvVIX_integratingFactor_zero hv hH_exp T,
      lvVIX_integratingFactor_zero hv hH_exp t] with ω hT ht'
    have hmul := congrArg (Real.exp (-k * (t : ℝ)) * ·) (show Real.exp (k * (T : ℝ)) * X T ω -
        Real.exp (k * (t : ℝ)) * X t ω = k * (∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * u) * θ u) +
        (I T ω - I t ω) by rw [hT, ht']; linear_combination k * hsplit)
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add,
      show -k * (t : ℝ) + k * (t : ℝ) = 0 by ring, Real.exp_zero, one_mul,
      show -k * (t : ℝ) + k * (T : ℝ) = k * ((T : ℝ) - t) by ring, mul_add, ← mul_assoc,
      mul_comm (Real.exp (-k * (t : ℝ))) k, mul_assoc, hexp_shift] at hmul; linarith

/-- VIX future curve conditional expectation (Appendix A.1, L820): for `t \le T`,
`\mathbb{E}[X_T \mid \mathcal{F}_t] = X_t e^{-k(T-t)} + k e^{-k(T-t)} \int_t^T e^{k(u-t)}`
`\theta_u\,du` almost surely. -/
theorem lvVIX_future_curve_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X H : ℝ≥0 → Ω → ℝ}
    {k : ℝ} {θ : ℝ → ℝ}
    (hv : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ (s : ℝ) - X s ω)) H)
    (hX0 : Integrable (X 0) P)
    (hH_exp : BrownianIntegrable ℱ P (fun s ω ↦ Real.exp (k * (s : ℝ)) * H s ω))
    {t T : ℝ≥0} (htT : t ≤ T) :
    P[X T | ℱ t] =ᵐ[P] fun ω ↦
      X t ω * Real.exp (-k * ((T : ℝ) - t)) +
        k * Real.exp (-k * ((T : ℝ) - t)) *
          ∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * (u - t)) * θ u := by
  have := (hv.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let H_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (k * (s : ℝ)) * H s ω
  have hM := hv.isFilteredPreBrownian.martingale_itoIntegral hv.ae_continuous_W hH_exp
  have hXt_int : Integrable (X t) P :=
    (show X t = fun ω ↦ Real.exp (-k * (t : ℝ)) * (Real.exp (k * (t : ℝ)) * X t ω) by
      ext ω; rw [← mul_assoc, ← Real.exp_add]; simp) ▸
      (((hX0.add (integrable_const _)).add (hM.integrable t)).congr
        (lvVIX_integratingFactor_zero hv hH_exp t).symm).const_mul _
  let C : ℝ := k * ∫ u in (t : ℝ)..(T : ℝ), Real.exp (k * (u - t)) * θ u
  have hMt_sub : P[hv.isFilteredPreBrownian.itoIntegral H_exp T -
      hv.isFilteredPreBrownian.itoIntegral H_exp t | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (m := ℱ t) (hM.integrable T) (hM.integrable t),
      hM.condExp_ae_eq htT] with ω hsub hcond
    rw [Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le t) (hM.stronglyAdapted t)
      (hM.integrable t), hcond, sub_self] at hsub; exact hsub
  have hce_rhs : P[fun ω ↦ Real.exp (k * ((T : ℝ) - t)) * X T ω | ℱ t] =ᵐ[P] fun ω ↦ X t ω + C := by
    refine (condExp_congr_ae (lvVIX_integratingFactor_ito hv hH_exp htT)).trans ?_
    filter_upwards [condExp_add (hXt_int.add (integrable_const C)) (((hM.integrable T).sub
        (hM.integrable t)).smul (Real.exp (-k * (t : ℝ)))) (ℱ t),
      condExp_add hXt_int (integrable_const C) (ℱ t), condExp_smul (𝕜 := ℝ)
        (Real.exp (-k * (t : ℝ))) (hv.isFilteredPreBrownian.itoIntegral H_exp T -
          hv.isFilteredPreBrownian.itoIntegral H_exp t) (ℱ t), hMt_sub]
      with ω hadd1 hadd2 hsmul h0
    change P[(X t + fun _ ↦ C) + Real.exp (-k * (t : ℝ)) •
      (hv.isFilteredPreBrownian.itoIntegral H_exp T -
        hv.isFilteredPreBrownian.itoIntegral H_exp t) | ℱ t] ω = X t ω + C
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply,
      condExp_of_stronglyMeasurable (ℱ.le t) (hv.stronglyAdapted_X t) hXt_int,
      congrFun (condExp_const (ℱ.le t) C (μ := P)) ω, hsmul, Pi.smul_apply, smul_eq_mul,
      h0, Pi.zero_apply, mul_zero, add_zero]
  rw [show X T = Real.exp (-k * ((T : ℝ) - t)) • fun ω ↦ Real.exp (k * ((T : ℝ) - t)) * X T ω by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]; simp]
  filter_upwards [condExp_smul (𝕜 := ℝ) (Real.exp (-k * ((T : ℝ) - t)))
    (fun ω ↦ Real.exp (k * ((T : ℝ) - t)) * X T ω) (ℱ t), hce_rhs] with ω hsmul hce
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hce]; dsimp only [C]; ring

/-- Deterministic LV-VIX future curve formula at `t = 0`:
`F(T) = X₀ e^{-k T} + k e^{-k T} \int_0^T e^{k u} \theta_u\,du`. -/
def lvVIXFutureFormula (X₀ k : ℝ) (θ : ℝ → ℝ) (T : ℝ) : ℝ :=
  X₀ * Real.exp (-k * T) + k * Real.exp (-k * T) * ∫ u in (0 : ℝ)..T, Real.exp (k * u) * θ u

/-- Function-level unfolding of `lvVIXFutureFormula`. -/
lemma lvVIXFutureFormula_def (X₀ k : ℝ) (θ : ℝ → ℝ) : lvVIXFutureFormula X₀ k θ = fun T ↦
    X₀ * Real.exp (-k * T) +
      k * Real.exp (-k * T) * ∫ u in (0 : ℝ)..T, Real.exp (k * u) * θ u := by rfl

/-- Pointwise evaluation of `lvVIXFutureFormula`. -/
@[simp, grind =] lemma lvVIXFutureFormula_apply (X₀ k : ℝ) (θ : ℝ → ℝ) (T : ℝ) :
    lvVIXFutureFormula X₀ k θ T = X₀ * Real.exp (-k * T) +
      k * Real.exp (-k * T) * ∫ u in (0 : ℝ)..T, Real.exp (k * u) * θ u := by rfl

/-- At `T = 0`, `lvVIXFutureFormula X₀ k θ 0 = X₀`. -/
lemma lvVIXFutureFormula_zero (X₀ k : ℝ) (θ : ℝ → ℝ) :
    lvVIXFutureFormula X₀ k θ 0 = X₀ := by simp [lvVIXFutureFormula_apply]

/-- Derivative of the LV-VIX future curve: `F'(T) = k (\theta_T - F(T))`. -/
theorem hasDerivAt_lvVIXFutureFormula {X₀ k T : ℝ} {θ : ℝ → ℝ}
    (hθ_int : IntervalIntegrable θ volume 0 T) (hθ_meas : StronglyMeasurableAtFilter θ (𝓝 T))
    (hθ_cont : ContinuousAt θ T) :
    HasDerivAt (lvVIXFutureFormula X₀ k θ) (k * (θ T - lvVIXFutureFormula X₀ k θ T)) T := by
  have hdI := intervalIntegral.integral_hasDerivAt_right
    (hθ_int.continuousOn_mul (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (k * u)).continuousOn)
    (by let ⟨s, hs, hsm⟩ := hθ_meas; exact ⟨s, hs, (by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (k * u)).aestronglyMeasurable.mul hsm⟩)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (k * u)).continuousAt.mul hθ_cont)
  have hd_prod := ((hdI.const_mul k).const_add X₀).mul (by simpa [mul_comm] using
    ((hasDerivAt_id T).const_mul (-k)).exp : HasDerivAt (fun t ↦ Real.exp (-k * t)) _ T)
  rw [show ((fun t ↦ X₀ + k * ∫ u in (0 : ℝ)..t, Real.exp (k * u) * θ u) *
      fun t ↦ Real.exp (-k * t)) = lvVIXFutureFormula X₀ k θ by
    ext t; simp only [Pi.mul_apply, lvVIXFutureFormula_apply]; ring] at hd_prod
  have hexp_cancel : Real.exp (k * T) * Real.exp (-k * T) = 1 := by rw [← Real.exp_add]; simp
  rw [lvVIXFutureFormula_apply]
  have hd' := hd_prod
  simp only [neg_mul] at hd' hexp_cancel ⊢
  refine hd'.congr_deriv ?_
  linear_combination k * θ T * hexp_cancel

/-- Recursive calibration step `\theta_n` for a piecewise-constant mean-reversion curve on
`(T n, T (n+1)]` (`app:lvol`, L822 & L824). -/
def calibratedThetaStep {N : ℕ} (k X₀ : ℝ) (T marketF : Fin (N + 1) → ℝ) (n : Fin N) : ℝ :=
  (marketF n.succ * Real.exp (k * T n.succ) - X₀ - ∑ i : Fin n.1, let j : Fin N :=
      ⟨i.1, lt_trans i.2 n.2⟩; calibratedThetaStep k X₀ T marketF j *
      (Real.exp (k * T j.succ) - Real.exp (k * T j.castSucc))) /
    (Real.exp (k * T n.succ) - Real.exp (k * T n.castSucc))
termination_by n.1
decreasing_by exact i.2

/-- Recursive unfolding equation for `calibratedThetaStep` (`app:lvol`, L824). -/
lemma calibratedThetaStep_eq {N : ℕ} (k X₀ : ℝ) (T marketF : Fin (N + 1) → ℝ) (n : Fin N) :
    calibratedThetaStep k X₀ T marketF n = (marketF n.succ * Real.exp (k * T n.succ) - X₀ -
      ∑ i : Fin n.1, let j : Fin N := ⟨i.1, lt_trans i.2 n.2⟩
        calibratedThetaStep k X₀ T marketF j *
          (Real.exp (k * T j.succ) - Real.exp (k * T j.castSucc))) /
      (Real.exp (k * T n.succ) - Real.exp (k * T n.castSucc)) := by rw [calibratedThetaStep]

/-- Base-case formula (`app:lvol`, L822) for the first step `\theta_0` when `T 0 = 0`. -/
lemma calibratedThetaStep_zero {N : ℕ} (hN : 0 < N) (k X₀ : ℝ) {T marketF : Fin (N + 1) → ℝ}
    (hT0 : T 0 = 0) :
    calibratedThetaStep k X₀ T marketF ⟨0, hN⟩ = (marketF ⟨1, Nat.succ_lt_succ hN⟩ *
        Real.exp (k * T ⟨1, Nat.succ_lt_succ hN⟩) - X₀) /
      (Real.exp (k * T ⟨1, Nat.succ_lt_succ hN⟩) - 1) := by
  rw [calibratedThetaStep_eq]; simp [hT0]

private lemma sum_calibratedThetaStep_mul_sub_exp {N : ℕ} {k X₀ : ℝ} (hk : 0 < k)
    {T marketF : Fin (N + 1) → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T) (hF0 : marketF 0 = X₀) :
    ∀ (m : ℕ) (hm : m ≤ N), ∑ i : Fin m, (let j : Fin N := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
        calibratedThetaStep k X₀ T marketF j *
          (Real.exp (k * T j.succ) - Real.exp (k * T j.castSucc))) =
      marketF ⟨m, Nat.lt_succ_of_le hm⟩ * Real.exp (k * T ⟨m, Nat.lt_succ_of_le hm⟩) - X₀
  | 0, _ => by simp [Fin.zero_eta, hT0, hF0]
  | n + 1, hm => by
    let nF : Fin N := ⟨n, hm⟩
    have hmul : calibratedThetaStep k X₀ T marketF nF *
        (Real.exp (k * T nF.succ) - Real.exp (k * T nF.castSucc)) =
        marketF nF.succ * Real.exp (k * T nF.succ) - X₀ - ∑ i : Fin n,
          (let j : Fin N := ⟨i.1, lt_trans i.2 hm⟩; calibratedThetaStep k X₀ T marketF j *
            (Real.exp (k * T j.succ) - Real.exp (k * T j.castSucc))) := by
      rw [calibratedThetaStep_eq k X₀ T marketF nF,
        div_mul_cancel₀ _ (exp_mul_sub_ne_zero hk (hT (Fin.castSucc_lt_succ (i := nF))))]
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (let j : Fin N := ⟨i.1, lt_trans i.2 hm⟩; calibratedThetaStep k X₀ T
        marketF j * (Real.exp (k * T j.succ) - Real.exp (k * T j.castSucc)))) +
      calibratedThetaStep k X₀ T marketF nF * (Real.exp (k * T nF.succ) -
        Real.exp (k * T nF.castSucc)) = marketF nF.succ * Real.exp (k * T nF.succ) - X₀
    rw [hmul]; ring

/-- Two-point closed form of `calibratedThetaStep`:
`\theta_n = (F_{n+1} e^{k T_{n+1}} - F_n e^{k T_n}) / (e^{k T_{n+1}} - e^{k T_n})`. -/
theorem calibratedThetaStep_eq_twoPoint {N : ℕ} {k X₀ : ℝ} (hk : 0 < k)
    {T marketF : Fin (N + 1) → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T) (hF0 : marketF 0 = X₀)
    (n : Fin N) :
    calibratedThetaStep k X₀ T marketF n =
      (marketF n.succ * Real.exp (k * T n.succ) -
        marketF n.castSucc * Real.exp (k * T n.castSucc)) /
        (Real.exp (k * T n.succ) - Real.exp (k * T n.castSucc)) := by
  have hsum := sum_calibratedThetaStep_mul_sub_exp hk hT0 hT hF0 n.1 n.2.le
  rw [show (⟨n.1, Nat.lt_succ_of_le n.2.le⟩ : Fin (N + 1)) = n.castSucc from Fin.ext rfl] at hsum
  rw [calibratedThetaStep_eq, hsum]; ring_nf

/-- Piecewise-constant calibrated mean-reversion curve `\theta(u)` taking constant value
`calibratedThetaStep k X₀ T marketF n` on `(T n, T (n+1)]`. -/
def calibratedThetaCurve {N : ℕ} (k X₀ : ℝ) (T marketF : Fin (N + 1) → ℝ) (u : ℝ) : ℝ :=
  ∑ n : Fin N, (Ioc (T n.castSucc) (T n.succ)).indicator
    (fun _ ↦ calibratedThetaStep k X₀ T marketF n) u

/-- Function-level unfolding of `calibratedThetaCurve`. -/
lemma calibratedThetaCurve_def {N : ℕ} (k X₀ : ℝ) (T marketF : Fin (N + 1) → ℝ) :
    calibratedThetaCurve k X₀ T marketF = fun u ↦ ∑ n : Fin N, (Ioc (T n.castSucc)
      (T n.succ)).indicator (fun _ ↦ calibratedThetaStep k X₀ T marketF n) u := by rfl

/-- Pointwise evaluation of `calibratedThetaCurve`. -/
@[simp, grind =] lemma calibratedThetaCurve_apply {N : ℕ} (k X₀ : ℝ) (T marketF : Fin (N + 1) → ℝ)
    (u : ℝ) : calibratedThetaCurve k X₀ T marketF u = ∑ n : Fin N, (Ioc (T n.castSucc)
      (T n.succ)).indicator (fun _ ↦ calibratedThetaStep k X₀ T marketF n) u := by rfl

/-- On `(T n, T (n+1)]`, `calibratedThetaCurve` equals `calibratedThetaStep n`. -/
lemma calibratedThetaCurve_of_mem_Ioc {N : ℕ} {k X₀ : ℝ} {T marketF : Fin (N + 1) → ℝ}
    (hT : StrictMono T) {n : Fin N} {u : ℝ} (hu : u ∈ Ioc (T n.castSucc) (T n.succ)) :
    calibratedThetaCurve k X₀ T marketF u = calibratedThetaStep k X₀ T marketF n := by
  rw [calibratedThetaCurve_apply, Finset.sum_eq_single n _ (fun h ↦ absurd (Finset.mem_univ n) h)]
  · simp [hu]
  · intro j _ hj; simp [show u ∉ Ioc (T j.castSucc) (T j.succ) from fun hm ↦ by
      rcases lt_or_gt_of_ne hj with h | h <;>
        linarith [hu.1, hu.2, hm.1, hm.2, hT.monotone (Fin.succ_le_castSucc_iff.mpr h)]]

private lemma integral_exp_mul_const_on {k a b c : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ∀ u ∈ Ioc a b, θ u = c) :
    IntervalIntegrable (fun u ↦ Real.exp (k * u) * θ u) volume a b ∧
      k * ∫ u in a..b, Real.exp (k * u) * θ u = c * (Real.exp (k * b) - Real.exp (k * a)) := by
  have hc : IntervalIntegrable (fun u ↦ Real.exp (k * u) * c) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hc).congr_fun
      (fun u hu ↦ by rw [hθ u hu]) measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc
    (fun u hu ↦ by rw [hθ u hu]), ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr (fun u _ ↦
      (by ring : k * (Real.exp (k * u) * c) = c * (k * Real.exp (k * u)))),
    intervalIntegral.integral_const_mul, intervalIntegral_mul_exp]

/-- Exact grid calibration (`app:lvol`, L821–824): `lvVIXFutureFormula` evaluated with
`calibratedThetaCurve` matches `marketF m` at every maturity `T m`. -/
theorem lvVIXFutureFormula_calibratedThetaCurve {N : ℕ} {k X₀ : ℝ} (hk : 0 < k)
    {T marketF : Fin (N + 1) → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T) (hF0 : marketF 0 = X₀)
    (m : Fin (N + 1)) :
    lvVIXFutureFormula X₀ k (calibratedThetaCurve k X₀ T marketF) (T m) = marketF m := by
  let θc := calibratedThetaCurve k X₀ T marketF
  have hind : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable (fun u ↦ Real.exp (k * u) * θc u) volume 0
        (T ⟨m, Nat.lt_succ_of_le hm⟩) ∧
      k * ∫ u in (0 : ℝ)..(T ⟨m, Nat.lt_succ_of_le hm⟩), Real.exp (k * u) * θc u =
        marketF ⟨m, Nat.lt_succ_of_le hm⟩ * Real.exp (k * T ⟨m, Nat.lt_succ_of_le hm⟩) - X₀ := by
    intro m; induction m with
    | zero =>
      intro hm; rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) = 0 from rfl, hT0, hF0]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      intro hm; let nF : Fin N := ⟨n, hm⟩
      obtain ⟨hint0, hsum0⟩ := ih (Nat.le_of_succ_le hm)
      change IntervalIntegrable _ volume 0 (T nF.castSucc) at hint0
      change k * ∫ u in (0 : ℝ)..(T nF.castSucc), _ =
        marketF nF.castSucc * Real.exp (k * T nF.castSucc) - X₀ at hsum0
      obtain ⟨hint_step, heval_step⟩ := integral_exp_mul_const_on
        (hT.monotone (Fin.castSucc_le_succ nF)) (fun u hu ↦ calibratedThetaCurve_of_mem_Ioc hT hu)
      rw [calibratedThetaStep_eq_twoPoint hk hT0 hT hF0 nF,
        div_mul_cancel₀ _ (exp_mul_sub_ne_zero hk (hT (Fin.castSucc_lt_succ (i := nF))))]
        at heval_step
      refine ⟨hint0.trans hint_step, ?_⟩
      change k * ∫ u in (0 : ℝ)..(T nF.succ), _ = marketF nF.succ * Real.exp (k * T nF.succ) - X₀
      linear_combination hsum0 + heval_step -
        k * intervalIntegral.integral_add_adjacent_intervals hint0 hint_step
  have hsum_eq := (hind m.1 (Nat.lt_succ_iff.mp m.2)).2
  have hm_eq : (⟨m.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp m.2)⟩ : Fin (N + 1)) = m := rfl
  rw [hm_eq] at hsum_eq
  rw [lvVIXFutureFormula_apply, mul_assoc, mul_left_comm k (Real.exp (-k * T m)), hsum_eq]
  have hexp_cancel : Real.exp (-k * T m) * Real.exp (k * T m) = 1 := by rw [← Real.exp_add]; simp
  linear_combination marketF m * hexp_cancel

/-- Uniqueness of piecewise-constant calibrated `\theta` steps: any `\theta` constant on each
`(T n, T (n+1)]` that calibrates `lvVIXFutureFormula` to `marketF` at every grid node agrees
with `calibratedThetaStep`. -/
theorem eq_calibratedThetaStep_of_calibrated {N : ℕ} {k X₀ : ℝ} (hk : 0 < k)
    {T marketF : Fin (N + 1) → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T) (hF0 : marketF 0 = X₀)
    {θ : ℝ → ℝ} {θ_step : Fin N → ℝ}
    (hconst : ∀ n : Fin N, ∀ u ∈ Ioc (T n.castSucc) (T n.succ), θ u = θ_step n)
    (hcal : ∀ m : Fin (N + 1), lvVIXFutureFormula X₀ k θ (T m) = marketF m) (n : Fin N) :
    θ_step n = calibratedThetaStep k X₀ T marketF n := by
  have hint_0_m (m : Fin (N + 1)) : IntervalIntegrable (fun u ↦ Real.exp (k * u) * θ u) volume 0
      (T m) := by
    induction hm : m.1 generalizing m with
    | zero => rw [show m = 0 from Fin.ext hm, hT0]
    | succ d ih => let j : Fin N := ⟨d, by omega⟩; rw [show m = j.succ from Fin.ext hm]; exact
      (ih j.castSucc rfl).trans (integral_exp_mul_const_on (hT.monotone (Fin.castSucc_le_succ j))
        (hconst j)).1
  have hmul_exp (m : Fin (N + 1)) : k * (∫ u in (0 : ℝ)..(T m), Real.exp (k * u) * θ u) =
      marketF m * Real.exp (k * T m) - X₀ := by
    have h := congrArg (Real.exp (k * T m) * ·)
      (by simpa only [lvVIXFutureFormula_apply] using hcal m)
    have hexp_inv : Real.exp (k * T m) * Real.exp (-k * T m) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (k * T m)) X₀, mul_assoc X₀, hexp_inv, mul_one,
      ← mul_assoc, mul_left_comm (Real.exp (k * T m)) k, hexp_inv, mul_one] at h; linarith
  obtain ⟨hstep_n, heval⟩ := integral_exp_mul_const_on (hT.monotone (Fin.castSucc_le_succ n))
    (hconst n)
  rw [calibratedThetaStep_eq_twoPoint hk hT0 hT hF0 n,
    eq_div_iff (exp_mul_sub_ne_zero hk (hT (Fin.castSucc_lt_succ (i := n))))]
  linear_combination (hmul_exp n.succ - hmul_exp n.castSucc +
    k * intervalIntegral.integral_add_adjacent_intervals (hint_0_m n.castSucc) hstep_n) - heval

end FutureCurveCalibration

/-! ### 3. Marginal Invariance vs Pathwise Covariance (Section 3.1) -/

section MarginalInvarianceAndCovariance

/-- Marginal invariance (`sec:lv-vix`, L686–688): if `X₁ T` under `P₁` and `X₂ T` under `P₂`
have the same 1D marginal law, then European call prices, put prices, and futures expectations
agree identically for every strike `K`. -/
theorem eq_european_prices_of_same_marginals {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} {X₁ : ℝ≥0 → Ω₁ → ℝ} {X₂ : ℝ≥0 → Ω₂ → ℝ} {T : ℝ≥0}
    (hX₁ : AEMeasurable (X₁ T) P₁) (hX₂ : AEMeasurable (X₂ T) P₂)
    (hlaw : Measure.map (X₁ T) P₁ = Measure.map (X₂ T) P₂) (K : ℝ) :
    (∫ ω, callPayoff K (X₁ T ω) ∂P₁ = ∫ ω, callPayoff K (X₂ T ω) ∂P₂) ∧
    (∫ ω, max (K - X₁ T ω) 0 ∂P₁ = ∫ ω, max (K - X₂ T ω) 0 ∂P₂) ∧
    (∫ ω, (X₁ T ω - K) ∂P₁ = ∫ ω, (X₂ T ω - K) ∂P₂) := by
  have eq_of : ∀ f : ℝ → ℝ, Continuous f → ∫ ω, f (X₁ T ω) ∂P₁ = ∫ ω, f (X₂ T ω) ∂P₂ :=
    fun f hf ↦ by rw [← integral_map hX₁ hf.aestronglyMeasurable, hlaw,
      integral_map hX₂ hf.aestronglyMeasurable]
  exact ⟨eq_of (callPayoff K) (by rw [callPayoff_def]; fun_prop),
    eq_of (fun y ↦ max (K - y) 0) (by fun_prop), eq_of (fun y ↦ y - K) (by fun_prop)⟩

/-- Stationary Ornstein–Uhlenbeck Gaussian witness (`sec:lv-vix`, L688–689): for any
`0 < k₁, 0 < k₂` with `k₁ ≠ k₂` and `t < s`, there exist Gaussian processes `X₁, X₂` on a common
probability space `(Ω, P)` both having standard normal marginal law `gaussianReal 0 1` at `t` and
`s` (and all times `u`), yet strictly distinct temporal covariances `\exp(-k_i (s - t))`. -/
theorem exists_same_marginal_diff_covariance_of_ne {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) {t s : ℝ≥0} (hts : t < s) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ : ℝ≥0 → Ω → ℝ), Nontrivial Ω ∧
        (∀ u : ℝ≥0, AEMeasurable (X₁ u) P ∧ AEMeasurable (X₂ u) P) ∧
        (Measure.map (X₁ t) P = gaussianReal 0 1 ∧ Measure.map (X₁ s) P = gaussianReal 0 1 ∧
          Measure.map (X₂ t) P = gaussianReal 0 1 ∧ Measure.map (X₂ s) P = gaussianReal 0 1) ∧
        (∫ ω, X₁ t ω * X₁ s ω ∂P = Real.exp (-k₁ * ((s : ℝ) - t))) ∧
        (∫ ω, X₂ t ω * X₂ s ω ∂P = Real.exp (-k₂ * ((s : ℝ) - t))) ∧
        (∫ ω, X₁ t ω * X₁ s ω ∂P ≠ ∫ ω, X₂ t ω * X₂ s ω ∂P) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let mkProc (k : ℝ) (u : ℝ≥0) (ω : ℝ × ℝ) : ℝ :=
    if u ≤ t then ω.1 else Real.exp (-k * ((u : ℝ) - t)) * ω.1 +
      Real.sqrt (1 - Real.exp (-2 * k * ((u : ℝ) - t))) * ω.2
  have hlaw : ∀ {k : ℝ} (_ : 0 < k) (u : ℝ≥0), Measure.map (mkProc k u) P = gaussianReal 0 1 := by
    intro k hk u; by_cases hut : u ≤ t
    · rw [show mkProc k u = Prod.fst by ext ω; simp [mkProc, hut]]
      exact measurePreserving_fst.map_eq
    · have hlt : (t : ℝ) < u := NNReal.coe_lt_coe.mpr (lt_of_not_ge hut)
      let a := Real.exp (-k * ((u : ℝ) - t))
      let b := Real.sqrt (1 - Real.exp (-2 * k * ((u : ℝ) - t)))
      have hab : a ^ 2 + b ^ 2 = 1 := by
        rw [show a ^ 2 = Real.exp (-2 * k * ((u : ℝ) - t)) by
          dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]; ring
      rw [show mkProc k u = fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 by ext p; simp [mkProc, hut, a, b]]
      exact gaussianReal_map_linear_combination a b hab
  have hcov : ∀ {k : ℝ} (_ : 0 < k),
      ∫ ω, mkProc k t ω * mkProc k s ω ∂P = Real.exp (-k * ((s : ℝ) - t)) := by
    intro k hk; have hnot : ¬ s ≤ t := not_le.mpr hts
    let a := Real.exp (-k * ((s : ℝ) - t))
    let b := Real.sqrt (1 - Real.exp (-2 * k * ((s : ℝ) - t)))
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hi1 : Integrable (fun ω : ℝ × ℝ ↦ a * (ω.1 ^ 2)) P :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq.comp_fst
        (gaussianReal 0 1)).const_mul a
    have hint1 : ∫ ω : ℝ × ℝ, a * (ω.1 ^ 2) ∂P = a := by
      rw [integral_const_mul, show (fun ω : ℝ × ℝ ↦ ω.1 ^ 2) = fun ω ↦ (ω.1 ^ 2) * (1 : ℝ) by
        ext; simp, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)), integral_sq_gaussianReal]; simp
    have hint2 : ∫ ω : ℝ × ℝ, b * (ω.1 * ω.2) ∂P = 0 := by
      rw [integral_const_mul, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1)
        (ν := gaussianReal 0 1) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal]; simp
    rw [show (fun ω : ℝ × ℝ ↦ mkProc k t ω * mkProc k s ω) =
        fun ω : ℝ × ℝ ↦ a * (ω.1 ^ 2) + b * (ω.1 * ω.2) by
        ext ω; simp [mkProc, hnot, a, b]; ring,
      integral_add hi1 ((hid.mul_prod hid).const_mul b), hint1, hint2, add_zero]
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, mkProc k₁, mkProc k₂, inferInstance,
    fun u ↦ ⟨(by fun_prop : Measurable (mkProc k₁ u)).aemeasurable,
      (by fun_prop : Measurable (mkProc k₂ u)).aemeasurable⟩,
    ⟨hlaw hk₁ t, hlaw hk₁ s, hlaw hk₂ t, hlaw hk₂ s⟩, hcov hk₁, hcov hk₂, ?_⟩
  rw [hcov hk₁, hcov hk₂]; intro heq; exact hne (neg_inj.mp (mul_right_cancel₀
    (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hts).ne') (Real.exp_injective heq)))

end MarginalInvarianceAndCovariance

end Papers.arxiv_2608_01479

end

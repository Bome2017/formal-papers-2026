module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormDefs
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener
public import PaperLib.Probability.VariationalSPDE.CylindricalBdg
public import PaperLib.Probability.VariationalSPDE.CylindricalStop
public import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
public import TauCeti.Probability.Distributions.Gaussian.Moments

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Smooth Truncation Operator, Hitting Times, Stochastic Convolution, and BDG Inequality

This module develops the pathwise truncation, stopping-time, stochastic convolution, and finite-
$p$ maximal inequality toolkit for the periodic stochastic KdV equation (`arXiv:2610.29935`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Running Supremum Norm and Smooth Truncation Operator -/

/-- The running supremum norm `runningSupNorm u t` is nonnegative. -/
theorem runningSupNorm_nonneg (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) :
    0 ≤ runningSupNorm u t := by
  rw [runningSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Pointwise norm at `r ≤ t` is bounded by `runningSupNorm u t` on continuous paths. -/
theorem norm_le_runningSupNorm {u : ℝ≥0 → RealHSpaceZero 0} {T t r : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (ht : t ≤ T) (hr : r ≤ t) :
    ‖u r‖ ≤ runningSupNorm u t := by
  rw [runningSupNorm_def]
  exact le_csSup (bddAbove_norm_image_Iic (hu.mono (Iic_subset_Iic.2 ht))) ⟨r, hr, rfl⟩

/-- `runningSupNorm u` is monotone in `t ≤ T` on continuous paths. -/
theorem runningSupNorm_mono {u : ℝ≥0 → RealHSpaceZero 0} {T t₁ t₂ : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (ht₂ : t₂ ≤ T) (h₁₂ : t₁ ≤ t₂) :
    runningSupNorm u t₁ ≤ runningSupNorm u t₂ := by
  rw [runningSupNorm_def, runningSupNorm_def]
  exact csSup_le_csSup (bddAbove_norm_image_Iic (hu.mono (Iic_subset_Iic.2 ht₂)))
    ⟨‖u t₁‖, t₁, le_rfl, rfl⟩ (image_mono (Iic_subset_Iic.2 h₁₂))

/-- A uniform pointwise bound `≤ C` on `Iic t` gives `runningSupNorm u t ≤ C`. -/
theorem runningSupNorm_le_of_le {u : ℝ≥0 → RealHSpaceZero 0} {t : ℝ≥0} {C : ℝ}
    (_hC : 0 ≤ C) (hu : ∀ r ≤ t, ‖u r‖ ≤ C) : runningSupNorm u t ≤ C := by
  rw [runningSupNorm_def]
  refine csSup_le ⟨‖u 0‖, 0, (zero_le : (0 : ℝ≥0) ≤ t), rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hu r hr

/-- Subadditivity of `runningSupNorm` for continuous paths on `Iic T`. -/
theorem runningSupNorm_add_le {u v : ℝ≥0 → RealHSpaceZero 0} {T t : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (hv : ContinuousOn v (Iic T)) (ht : t ≤ T) :
    runningSupNorm (u + v) t ≤ runningSupNorm u t + runningSupNorm v t := by
  refine runningSupNorm_le_of_le
    (add_nonneg (runningSupNorm_nonneg u t) (runningSupNorm_nonneg v t)) fun r hr ↦ ?_
  calc ‖(u + v) r‖ = ‖u r + v r‖ := rfl
    _ ≤ ‖u r‖ + ‖v r‖ := norm_add_le _ _
    _ ≤ runningSupNorm u t + runningSupNorm v t :=
      add_le_add (norm_le_runningSupNorm hu ht hr) (norm_le_runningSupNorm hv ht hr)

/-- Negation invariance of `runningSupNorm`. -/
theorem runningSupNorm_neg (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) :
    runningSupNorm (-u) t = runningSupNorm u t := by
  simp [runningSupNorm_def]

/-- Reverse triangle inequality for `runningSupNorm` on continuous paths. -/
theorem abs_runningSupNorm_sub_le {u v : ℝ≥0 → RealHSpaceZero 0} {T t : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (hv : ContinuousOn v (Iic T)) (ht : t ≤ T) :
    |runningSupNorm u t - runningSupNorm v t| ≤ runningSupNorm (u - v) t := by
  have huv : runningSupNorm u t - runningSupNorm v t ≤ runningSupNorm (u - v) t := by
    have hsum : u = (u - v) + v := by ext r; simp
    have hle := runningSupNorm_add_le (hu.sub hv) hv ht
    rw [← hsum] at hle
    linarith
  have hvu : runningSupNorm v t - runningSupNorm u t ≤ runningSupNorm (u - v) t := by
    have hsum : v = (v - u) + u := by ext r; simp
    have hle := runningSupNorm_add_le (hv.sub hu) hu ht
    rw [← hsum] at hle
    have hneg : runningSupNorm (v - u) t = runningSupNorm (u - v) t := by
      simpa [neg_sub] using runningSupNorm_neg (u - v) t
    linarith
  exact abs_sub_le_iff.2 ⟨huv, hvu⟩

/-- Continuity of `t ↦ runningSupNorm u t` on `Iic T` for continuous `u`. -/
theorem continuousOn_runningSupNorm {u : ℝ≥0 → RealHSpaceZero 0} {T : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) : ContinuousOn (runningSupNorm u) (Iic T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hu
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun t ht hdist ↦ ?_⟩
  rcases le_total t₀ t with hle | hle
  · have hmono : runningSupNorm u t₀ ≤ runningSupNorm u t := runningSupNorm_mono hu ht hle
    have hup : runningSupNorm u t ≤ runningSupNorm u t₀ + ε / 2 := by
      refine runningSupNorm_le_of_le (add_nonneg (runningSupNorm_nonneg u t₀) (half_pos hε).le)
        fun r hr ↦ ?_
      rcases le_or_gt r t₀ with hr₀ | hr₀
      · exact (norm_le_runningSupNorm hu ht₀ hr₀).trans (le_add_of_nonneg_right (half_pos hε).le)
      · have hr_mem : r ∈ Iic T := hr.trans ht
        have hdist_r : dist r t₀ < δ := by
          rw [NNReal.dist_eq] at hdist ⊢
          have h1 : (0 : ℝ) ≤ (r : ℝ) - t₀ := sub_nonneg.2 (by exact_mod_cast hr₀.le)
          have h2 : (r : ℝ) - t₀ ≤ (t : ℝ) - t₀ := sub_le_sub_right (by exact_mod_cast hr) _
          have h3 : (0 : ℝ) ≤ (t : ℝ) - t₀ := sub_nonneg.2 (by exact_mod_cast hle)
          rw [abs_of_nonneg h1]
          rw [abs_of_nonneg h3] at hdist
          exact h2.trans_lt hdist
        have hdiff : ‖u r - u t₀‖ < ε / 2 := by
          simpa only [dist_eq_norm] using hδ r hr_mem t₀ ht₀ hdist_r
        have hnorm : ‖u r‖ ≤ ‖u t₀‖ + ‖u r - u t₀‖ := by
          simpa using norm_add_le (u t₀) (u r - u t₀)
        exact hnorm.trans (add_le_add (norm_le_runningSupNorm hu ht₀ le_rfl) hdiff.le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono)]
    linarith
  · have hmono : runningSupNorm u t ≤ runningSupNorm u t₀ := runningSupNorm_mono hu ht₀ hle
    have hup : runningSupNorm u t₀ ≤ runningSupNorm u t + ε / 2 := by
      refine runningSupNorm_le_of_le (add_nonneg (runningSupNorm_nonneg u t) (half_pos hε).le)
        fun r hr ↦ ?_
      rcases le_or_gt r t with hrt | hrt
      · exact (norm_le_runningSupNorm hu ht hrt).trans (le_add_of_nonneg_right (half_pos hε).le)
      · have hr_mem : r ∈ Iic T := hr.trans ht₀
        have hdist_r : dist r t < δ := by
          rw [NNReal.dist_eq] at hdist ⊢
          have h1 : (0 : ℝ) ≤ (r : ℝ) - t := sub_nonneg.2 (by exact_mod_cast hrt.le)
          have h2 : (r : ℝ) - t ≤ (t₀ : ℝ) - t := sub_le_sub_right (by exact_mod_cast hr) _
          have h3 : (t : ℝ) - t₀ ≤ 0 := sub_nonpos.2 (by exact_mod_cast hle)
          rw [abs_of_nonneg h1]
          rw [abs_of_nonpos h3, neg_sub] at hdist
          exact h2.trans_lt hdist
        have hdiff : ‖u r - u t‖ < ε / 2 := by
          simpa only [dist_eq_norm] using hδ r hr_mem t ht hdist_r
        have hnorm : ‖u r‖ ≤ ‖u t‖ + ‖u r - u t‖ := by
          simpa using norm_add_le (u t) (u r - u t)
        exact hnorm.trans (add_le_add (norm_le_runningSupNorm hu ht le_rfl) hdiff.le)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hmono), neg_sub]
    linarith

/-- Adaptedness of `ω ↦ runningSupNorm (fun s ↦ u s ω) t` to `ℱ t`. -/
theorem stronglyMeasurable_runningSupNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ runningSupNorm (fun s ↦ u s ω) t) := by
  have hm := @ProbabilityTheory.measurable_sSup_norm_image_Iic Ω (RealHSpaceZero 0) (ℱ t) _ t u
    (fun s hs ↦ (hadapt s (hs.trans ht)).mono (ℱ.mono hs))
    (fun ω ↦ (hcont ω).mono (Iic_subset_Iic.2 ht))
  simpa only [runningSupNorm_def] using hm.stronglyMeasurable

/-- Explicit global Lipschitz constant `L_η` for `MeasureTheory.etaCutoff`. -/
def etaLipConst : ℝ :=
  sSup ((fun x : ℝ ↦ ‖deriv etaCutoff x‖) '' Icc (-2 : ℝ) 2)

/-- `etaLipConst` is nonnegative. -/
theorem etaLipConst_nonneg : 0 ≤ etaLipConst := by
  rw [etaLipConst]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

private theorem norm_deriv_etaCutoff_le (x : ℝ) : ‖deriv etaCutoff x‖ ≤ etaLipConst := by
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · rw [etaLipConst]
    refine le_csSup (isCompact_Icc.bddAbove_image ?_) ⟨x, hx, rfl⟩
    exact (contDiff_etaCutoff.continuous_deriv (by decide)).norm.continuousOn
  · have hts : x ∉ tsupport etaCutoff := fun h ↦ hx (tsupport_etaCutoff_subset h)
    have hev : etaCutoff =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hts
    have hder : deriv etaCutoff x = 0 := by
      simpa using hev.deriv_eq
    rw [hder, norm_zero]
    exact etaLipConst_nonneg

/-- Global Lipschitz estimate for `MeasureTheory.etaCutoff`. -/
theorem abs_etaCutoff_sub_le (x y : ℝ) :
    |etaCutoff x - etaCutoff y| ≤ etaLipConst * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    rwa [abs_sub_comm x y, abs_sub_comm (etaCutoff x) (etaCutoff y)]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope etaCutoff (deriv etaCutoff) hlt
    continuous_etaCutoff.continuousOn
    fun z _ ↦ (contDiff_etaCutoff.differentiable (by decide) z).hasDerivAt
  have hdiff : etaCutoff y - etaCutoff x = deriv etaCutoff c * (y - x) := by
    have hne : (y - x : ℝ) ≠ 0 := sub_ne_zero.2 hlt.ne'
    field_simp [hne] at hc ⊢
    linarith [hc]
  calc |etaCutoff x - etaCutoff y| = |etaCutoff y - etaCutoff x| := abs_sub_comm _ _
    _ = |deriv etaCutoff c * (y - x)| := by rw [hdiff]
    _ = ‖deriv etaCutoff c‖ * |x - y| := by
      rw [abs_mul, Real.norm_eq_abs, abs_sub_comm y x]
    _ ≤ etaLipConst * |x - y| :=
      mul_le_mul_of_nonneg_right (norm_deriv_etaCutoff_le c) (abs_nonneg _)

/-- Existence of a nonnegative global Lipschitz constant for `MeasureTheory.etaCutoff`. -/
theorem exists_lipschitz_etaCutoff :
    ∃ L ≥ 0, ∀ x y : ℝ, |etaCutoff x - etaCutoff y| ≤ L * |x - y| :=
  ⟨etaLipConst, etaLipConst_nonneg, abs_etaCutoff_sub_le⟩

/-- Universal Lipschitz constant `C_η = 2 * L_η + 1` for the truncation operator `truncOp`. -/
def truncOpLipConst : ℝ := 2 * etaLipConst + 1

/-- `truncOpLipConst` is strictly positive. -/
theorem truncOpLipConst_pos : 0 < truncOpLipConst := by
  rw [truncOpLipConst]
  linarith [etaLipConst_nonneg]

/-- Pathwise continuity of `truncOp R u` on `Iic T`. -/
theorem truncOp_continuousOn {R : ℝ} {u : ℝ≥0 → RealHSpaceZero 0} {T : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) : ContinuousOn (truncOp R u) (Iic T) := by
  have hfun : truncOp R u = fun t ↦ etaCutoff (runningSupNorm u t / R) • u t :=
    funext fun t ↦ truncOp_def R u t
  rw [hfun]
  exact (continuous_etaCutoff.comp_continuousOn
    ((continuousOn_runningSupNorm hu).div_const R)).smul hu

/-- Adaptedness of `ω ↦ truncOp R (fun s ↦ u s ω) t` to `ℱ t`. -/
theorem truncOp_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (R : ℝ) {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ truncOp R (fun s ↦ u s ω) t) := by
  have hfun : (fun ω ↦ truncOp R (fun s ↦ u s ω) t) =
      fun ω ↦ etaCutoff (runningSupNorm (fun s ↦ u s ω) t / R) • u t ω :=
    funext fun ω ↦ truncOp_def R (fun s ↦ u s ω) t
  rw [hfun]
  have hsup := stronglyMeasurable_runningSupNorm hadapt hcont ht
  have hcut : StronglyMeasurable[ℱ t]
      (fun ω ↦ etaCutoff (runningSupNorm (fun s ↦ u s ω) t / R)) :=
    (continuous_etaCutoff.comp (continuous_id.div_const R)).comp_stronglyMeasurable hsup
  exact hcut.smul (hadapt t ht)

/-- Pointwise bound `‖truncOp R u t‖ ≤ 2 * min R (runningSupNorm u T)`. -/
theorem truncOp_norm_le {R : ℝ} (hR : 0 < R) {u : ℝ≥0 → RealHSpaceZero 0} {T t : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (ht : t ≤ T) :
    ‖truncOp R u t‖ ≤ 2 * min R (runningSupNorm u T) := by
  rw [truncOp_def, norm_smul, Real.norm_of_nonneg (etaCutoff_nonneg _)]
  by_cases hbig : 2 * R ≤ runningSupNorm u t
  · have hge2 : 2 ≤ |runningSupNorm u t / R| := by
      have hpos : 0 ≤ runningSupNorm u t / R := div_nonneg (runningSupNorm_nonneg u t) hR.le
      rw [abs_of_nonneg hpos, le_div_iff₀ hR]
      exact hbig
    rw [etaCutoff_eq_zero_of_two_le_abs hge2, zero_mul]
    exact mul_nonneg (by norm_num) (le_min hR.le (runningSupNorm_nonneg u T))
  · push Not at hbig
    have hle1 : etaCutoff (runningSupNorm u t / R) ≤ 1 := etaCutoff_le_one _
    have hnorm : ‖u t‖ ≤ runningSupNorm u T := norm_le_runningSupNorm hu le_rfl ht
    have hnorm2 : ‖u t‖ ≤ 2 * R :=
      (norm_le_runningSupNorm hu ht le_rfl).trans hbig.le
    calc etaCutoff (runningSupNorm u t / R) * ‖u t‖
        ≤ 1 * ‖u t‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖u t‖ := one_mul _
      _ ≤ 2 * min R (runningSupNorm u T) := by
        rcases le_total R (runningSupNorm u T) with hRT | hTR
        · rw [min_eq_left hRT]
          exact hnorm2
        · rw [min_eq_right hTR]
          linarith [runningSupNorm_nonneg u T]

/-- Running supremum bound `runningSupNorm (truncOp R u) T ≤ 2 * min R (runningSupNorm u T)`. -/
theorem runningSupNorm_truncOp_le {R : ℝ} (hR : 0 < R) {u : ℝ≥0 → RealHSpaceZero 0} {T : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) :
    runningSupNorm (truncOp R u) T ≤ 2 * min R (runningSupNorm u T) :=
  runningSupNorm_le_of_le (mul_nonneg (by norm_num) (le_min hR.le (runningSupNorm_nonneg u T)))
    fun _ ht ↦ truncOp_norm_le hR hu ht

/-- Pointwise Lipschitz estimate for `truncOp R` independent of `T` and `R > 0`. -/
theorem truncOp_sub_norm_le {R : ℝ} (hR : 0 < R) {u v : ℝ≥0 → RealHSpaceZero 0} {T t : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (hv : ContinuousOn v (Iic T)) (ht : t ≤ T) :
    ‖truncOp R u t - truncOp R v t‖ ≤ truncOpLipConst * runningSupNorm (u - v) t := by
  wlog hle : runningSupNorm u t ≤ runningSupNorm v t generalizing u v
  · have h := this hv hu (le_of_not_ge hle)
    rw [norm_sub_rev] at h
    have hneg : runningSupNorm (v - u) t = runningSupNorm (u - v) t := by
      simpa [neg_sub] using runningSupNorm_neg (u - v) t
    rwa [hneg] at h
  rw [truncOp_def, truncOp_def]
  set x : ℝ := runningSupNorm u t / R
  set y : ℝ := runningSupNorm v t / R
  have hxy : x ≤ y := div_le_div_of_nonneg_right hle hR.le
  by_cases hx2 : 2 ≤ x
  · have hy2 : 2 ≤ y := hx2.trans hxy
    have hxabs : 2 ≤ |x| := hx2.trans (le_abs_self x)
    have hyabs : 2 ≤ |y| := hy2.trans (le_abs_self y)
    rw [etaCutoff_eq_zero_of_two_le_abs hxabs, etaCutoff_eq_zero_of_two_le_abs hyabs]
    simp only [zero_smul, sub_self, norm_zero]
    exact mul_nonneg truncOpLipConst_pos.le (runningSupNorm_nonneg _ t)
  · push Not at hx2
    have hut : ‖u t‖ ≤ 2 * R := by
      have h1 : runningSupNorm u t ≤ 2 * R := (div_lt_iff₀ hR).1 hx2 |>.le
      exact (norm_le_runningSupNorm hu ht le_rfl).trans h1
    have hsplit : etaCutoff x • u t - etaCutoff y • v t =
        (etaCutoff x - etaCutoff y) • u t + etaCutoff y • (u t - v t) := by
      rw [sub_smul, smul_sub]
      abel
    have hterm1 : ‖(etaCutoff x - etaCutoff y) • u t‖ ≤
        2 * etaLipConst * runningSupNorm (u - v) t := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdiff_xy : |x - y| = |runningSupNorm u t - runningSupNorm v t| / R := by
        simp only [x, y, ← sub_div, abs_div, abs_of_pos hR]
      calc |etaCutoff x - etaCutoff y| * ‖u t‖
          ≤ (etaLipConst * |x - y|) * (2 * R) :=
            mul_le_mul (abs_etaCutoff_sub_le x y) hut (norm_nonneg _)
              (mul_nonneg etaLipConst_nonneg (abs_nonneg _))
        _ = 2 * etaLipConst * |runningSupNorm u t - runningSupNorm v t| := by
          rw [hdiff_xy]
          field_simp [hR.ne']
        _ ≤ 2 * etaLipConst * runningSupNorm (u - v) t :=
          mul_le_mul_of_nonneg_left (abs_runningSupNorm_sub_le hu hv ht)
            (mul_nonneg (by norm_num) etaLipConst_nonneg)
    have hterm2 : ‖etaCutoff y • (u t - v t)‖ ≤ runningSupNorm (u - v) t := by
      rw [norm_smul, Real.norm_of_nonneg (etaCutoff_nonneg _)]
      have h1 : etaCutoff y * ‖u t - v t‖ ≤ 1 * ‖u t - v t‖ :=
        mul_le_mul_of_nonneg_right (etaCutoff_le_one y) (norm_nonneg _)
      rw [one_mul] at h1
      have h2 := norm_le_runningSupNorm (hu.sub hv) ht le_rfl
      rw [Pi.sub_apply] at h2
      exact h1.trans h2
    rw [hsplit]
    calc ‖(etaCutoff x - etaCutoff y) • u t + etaCutoff y • (u t - v t)‖
        ≤ ‖(etaCutoff x - etaCutoff y) • u t‖ + ‖etaCutoff y • (u t - v t)‖ :=
          norm_add_le _ _
      _ ≤ 2 * etaLipConst * runningSupNorm (u - v) t + runningSupNorm (u - v) t :=
        add_le_add hterm1 hterm2
      _ = truncOpLipConst * runningSupNorm (u - v) t := by
        rw [truncOpLipConst]; ring

/-- Running supremum Lipschitz estimate for `truncOp R` on `Iic T`. -/
theorem runningSupNorm_truncOp_sub_le {R : ℝ} (hR : 0 < R)
    {u v : ℝ≥0 → RealHSpaceZero 0} {T : ℝ≥0}
    (hu : ContinuousOn u (Iic T)) (hv : ContinuousOn v (Iic T)) :
    runningSupNorm (truncOp R u - truncOp R v) T ≤
      truncOpLipConst * runningSupNorm (u - v) T := by
  refine runningSupNorm_le_of_le
    (mul_nonneg truncOpLipConst_pos.le (runningSupNorm_nonneg _ T)) fun t ht ↦ ?_
  rw [Pi.sub_apply]
  calc ‖truncOp R u t - truncOp R v t‖
      ≤ truncOpLipConst * runningSupNorm (u - v) t := truncOp_sub_norm_le hR hu hv ht
    _ ≤ truncOpLipConst * runningSupNorm (u - v) T :=
      mul_le_mul_of_nonneg_left (runningSupNorm_mono (hu.sub hv) le_rfl ht)
        truncOpLipConst_pos.le

/-- Existential Lipschitz bound for `truncOp` with a universal constant `C > 0`. -/
theorem exists_const_truncOp_lip :
    ∃ C > 0, ∀ {R : ℝ} (_ : 0 < R) {u v : ℝ≥0 → RealHSpaceZero 0} {T t : ℝ≥0},
      ContinuousOn u (Iic T) → ContinuousOn v (Iic T) → t ≤ T →
        ‖truncOp R u t - truncOp R v t‖ ≤ C * runningSupNorm (u - v) t :=
  ⟨truncOpLipConst, truncOpLipConst_pos, by
    intro R hR u v T t hu hv ht
    exact truncOp_sub_norm_le hR hu hv ht⟩

/-- Before the running norm exceeds `R`, `truncOp R u t = u t`. -/
theorem truncOp_eq_self_of_le {R : ℝ} (hR : 0 < R) {u : ℝ≥0 → RealHSpaceZero 0} {t : ℝ≥0}
    (hu : runningSupNorm u t ≤ R) : truncOp R u t = u t := by
  rw [truncOp_def]
  have hmem : runningSupNorm u t / R ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have := div_nonneg (runningSupNorm_nonneg u t) hR.le
      linarith
    · exact (div_le_one hR).2 hu
  rw [etaCutoff_eq_one_of_mem_Icc hmem, one_smul]

/-- Causality of `truncOp R`: equality on `Iic t` implies equality at `t`. -/
theorem truncOp_eq_of_eq_on_Iic (R : ℝ) {u v : ℝ≥0 → RealHSpaceZero 0} {t : ℝ≥0}
    (huv : ∀ s ≤ t, u s = v s) : truncOp R u t = truncOp R v t := by
  have hsup : runningSupNorm u t = runningSupNorm v t := by
    rw [runningSupNorm_def, runningSupNorm_def]
    congr 1
    ext x
    simp only [mem_image, mem_Iic]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩
    · rw [huv s hs]
    · rw [← huv s hs]
  rw [truncOp_def, truncOp_def, hsup, huv t le_rfl]

/-! ### Section 2: Hitting Times and Tail Probability -/

/-- `hitTime T R u` is a stopping time with respect to `ℱ`. -/
theorem measurableSet_hitTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) (R : ℝ)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) :
    MeasurableSet[ℱ t] {ω | hitTime T R u ω ≤ t} := by
  simp only [hitTime_def]
  exact measurableSet_firstHitTime_le ht R hadapt hcont

/-- `pairHitTime T R u₁ u₂` is a stopping time with respect to `ℱ`. -/
theorem measurableSet_pairHitTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) (R : ℝ)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (h₁ : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u₁ s))
    (hc₁ : ∀ ω, ContinuousOn (fun s ↦ u₁ s ω) (Iic T))
    (h₂ : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u₂ s))
    (hc₂ : ∀ ω, ContinuousOn (fun s ↦ u₂ s ω) (Iic T)) :
    MeasurableSet[ℱ t] {ω | pairHitTime T R u₁ u₂ ω ≤ t} := by
  simp only [pairHitTime_def]
  exact measurableSet_min_stop_le ht
    (fun s hs ↦ measurableSet_hitTime_le hs R h₁ hc₁)
    (fun s hs ↦ measurableSet_hitTime_le hs R h₂ hc₂)

/-- Strictly before `hitTime T R u ω`, the path norm is strictly below `R`. -/
theorem norm_lt_of_lt_hitTime {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω} {s : ℝ≥0}
    (hs : s < hitTime T R u ω) : ‖u s ω‖ < R := by
  rw [hitTime_def] at hs
  exact norm_lt_of_lt_firstHitTime hs

/-- When `hitTime T R u ω > 0`, the path norm stays `≤ R` up to `hitTime T R u ω`. -/
theorem norm_le_of_le_hitTime_of_pos {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hcont : ContinuousOn (fun r ↦ u r ω) (Iic T))
    (hpos : 0 < hitTime T R u ω) {s : ℝ≥0} (hs : s ≤ hitTime T R u ω) :
    ‖u s ω‖ ≤ R := by
  rw [hitTime_def] at hpos hs
  exact norm_le_of_le_firstHitTime_of_pos hcont hpos hs

/-- When `pairHitTime T R u₁ u₂ ω > 0`, both paths stay bounded by `R` up to `pairHitTime`. -/
theorem norm_le_of_le_pairHitTime_of_pos {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hc₁ : ContinuousOn (fun r ↦ u₁ r ω) (Iic T))
    (hc₂ : ContinuousOn (fun r ↦ u₂ r ω) (Iic T))
    (hpos : 0 < pairHitTime T R u₁ u₂ ω) {s : ℝ≥0}
    (hs : s ≤ pairHitTime T R u₁ u₂ ω) :
    ‖u₁ s ω‖ ≤ R ∧ ‖u₂ s ω‖ ≤ R := by
  rw [pairHitTime_def] at hpos hs
  have h1 : s ≤ hitTime T R u₁ ω := hs.trans (min_le_left _ _)
  have h2 : s ≤ hitTime T R u₂ ω := hs.trans (min_le_right _ _)
  have hp1 : 0 < hitTime T R u₁ ω := lt_of_lt_of_le hpos (min_le_left _ _)
  have hp2 : 0 < hitTime T R u₂ ω := lt_of_lt_of_le hpos (min_le_right _ _)
  exact ⟨norm_le_of_le_hitTime_of_pos hc₁ hp1 h1, norm_le_of_le_hitTime_of_pos hc₂ hp2 h2⟩

/-- If `runningSupNorm (u · ω) T < R`, then `hitTime T R u ω = T`. -/
theorem hitTime_eq_T_of_sSup_lt {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hcont : ContinuousOn (fun s ↦ u s ω) (Iic T))
    (hlt : runningSupNorm (fun s ↦ u s ω) T < R) :
    hitTime T R u ω = T := by
  rw [hitTime_def]
  rw [runningSupNorm_def] at hlt
  exact firstHitTime_eq_of_sSup_lt hcont hlt

/-- On `[0, hitTime T R u ω]`, `truncOp R` agrees with `u` whenever `‖u 0 ω‖ ≤ R`. -/
theorem truncOp_eq_self_of_le_hitTime {Ω : Type*} {T t : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hcont : ContinuousOn (fun s ↦ u s ω) (Iic T)) (h0 : ‖u 0 ω‖ ≤ R)
    (ht : t ≤ hitTime T R u ω) :
    truncOp R (fun s ↦ u s ω) t = u t ω := by
  refine truncOp_eq_self_of_le hR (runningSupNorm_le_of_le hR.le fun r hr ↦ ?_)
  rcases eq_zero_or_pos (hitTime T R u ω) with hτ0 | hτpos
  · have hr0 : r = 0 := le_zero_iff.1 ((hr.trans ht).trans_eq hτ0)
    simpa [hr0] using h0
  · exact norm_le_of_le_hitTime_of_pos hcont hτpos (hr.trans ht)

/-- On `[0, pairHitTime T R u₁ u₂ ω]`, `truncOp R` agrees with both `u₁` and `u₂`. -/
theorem truncOp_eq_self_of_le_pairHitTime {Ω : Type*} {T t : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hc₁ : ContinuousOn (fun s ↦ u₁ s ω) (Iic T)) (h0₁ : ‖u₁ 0 ω‖ ≤ R)
    (hc₂ : ContinuousOn (fun s ↦ u₂ s ω) (Iic T)) (h0₂ : ‖u₂ 0 ω‖ ≤ R)
    (ht : t ≤ pairHitTime T R u₁ u₂ ω) :
    truncOp R (fun s ↦ u₁ s ω) t = u₁ t ω ∧ truncOp R (fun s ↦ u₂ s ω) t = u₂ t ω := by
  rw [pairHitTime_def] at ht
  exact ⟨truncOp_eq_self_of_le_hitTime hR hc₁ h0₁ (ht.trans (min_le_left _ _)),
    truncOp_eq_self_of_le_hitTime hR hc₂ h0₂ (ht.trans (min_le_right _ _))⟩

/-- Tail probability of `hitTime T R u < T` vanishes as `R → ∞` under `HasContinuousSupMoment`. -/
theorem tendsto_prob_hitTime_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} (hu : HasContinuousSupMoment ℱ P T 2 u) :
    Tendsto (fun R : ℕ ↦ P {ω | hitTime T (R : ℝ) u ω < T}) atTop (𝓝 0) := by
  let S : Ω → ℝ := fun ω ↦ runningSupNorm (fun s ↦ u s ω) T
  have hS_eq : S = fun ω ↦ sSup ((fun t ↦ ‖u t ω‖) '' Iic T) := by
    ext ω; exact runningSupNorm_def _ T
  have hS_mem : MemLp S 1 P := by
    rw [hS_eq]
    exact hu.memLp_sSup_norm.mono_exponent (by norm_num)
  have hS_int : Integrable S P := memLp_one_iff_integrable.1 hS_mem
  have hS_nn : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω ↦ runningSupNorm_nonneg _ T
  have hsub : ∀ R : ℕ, {ω | hitTime T (R : ℝ) u ω < T} ⊆ {ω | (R : ℝ) ≤ S ω} := by
    intro R ω hω
    have hω' : hitTime T (R : ℝ) u ω < T := hω
    by_contra hlt
    have heq : hitTime T (R : ℝ) u ω = T :=
      hitTime_eq_T_of_sSup_lt (hu.continuousOn_path ω) (lt_of_not_ge hlt)
    exact hω'.ne heq
  have hle : ∀ R : ℕ, 1 ≤ R →
      P {ω | hitTime T (R : ℝ) u ω < T} ≤
        ENNReal.ofReal ((∫ ω, S ω ∂P) / (R : ℝ)) := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hmark := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (R : ℝ)
    have hP_le : P.real {ω | (R : ℝ) ≤ S ω} ≤ (∫ ω, S ω ∂P) / (R : ℝ) :=
      (le_div_iff₀' hRpos).2 hmark
    calc P {ω | hitTime T (R : ℝ) u ω < T}
        ≤ P {ω | (R : ℝ) ≤ S ω} := measure_mono (hsub R)
      _ = ENNReal.ofReal (P.real {ω | (R : ℝ) ≤ S ω}) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ ENNReal.ofReal ((∫ ω, S ω ∂P) / (R : ℝ)) := ENNReal.ofReal_le_ofReal hP_le
  have htend : Tendsto (fun R : ℕ ↦ ENNReal.ofReal ((∫ ω, S ω ∂P) / (R : ℝ)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ bot_le)
    (eventually_atTop.2 ⟨1, fun R hR ↦ hle R hR⟩)

end Papers.arxiv_2610_29935


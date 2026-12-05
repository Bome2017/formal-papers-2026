module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_14947.ChainSpaces
public import Papers.arxiv_2609_14947.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Supremum Norm $\mathcal{X}$ and Focusing Non-Estimate (`rem:focusing`)

Formalizes the $\mathcal{X}$ supremum norm \eqref{eq:supnorm} and the focusing amplification
argument of Remark `rem:focusing` from Section 2 of the paper:
- `riemannSupNorm` and `IsSupNormBounded` on $(0, 2)$.
- The $C^2$ Abel lift $u_\varepsilon(r, t)$ of localized profiles concentrated near $r = 1/2$,
  solving the 2D radial wave equation $u_{tt} = u_{rr} + u_r/r$ (`abelWave_solves_pde`) with
  $\|Z_\varepsilon(0)\|_{\mathcal{X}} \le 8\sqrt{2}/\pi$ and $u_{\varepsilon, t}(0, 1/2) =
  \varepsilon^{-1/2}$.
- Backward light-cone energy identity (`lightCone_energy_hasDerivAt`) and uniqueness on
  $0 < r < 1 - t$ (`no_supNorm_estimate`, `no_supNorm_estimate_of_uniform_supNorm`), showing
  that no uniform bound $\|Z(1/2)\|_{\mathcal{X}} \le c\,\|Z(0)\|_{\mathcal{X}}$ can hold for
  either open-loop or boundary-controlled solutions.

## Standard axioms

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Interval ContDiff

namespace Papers.arxiv_2609_14947

/-! ### Supremum norm `eq:supnorm` -/

/-- Supremum norm $\|Z\|_{\mathcal{X}} = \sup_{\hat{x} \in (0, 2)} (|u_{\hat{x}}(\hat{x})| +
|u_t(\hat{x})|)$ of \eqref{eq:supnorm}. -/
@[expose] def riemannSupNorm (ux ut : ℝ → ℝ) : ℝ :=
  ⨆ xh ∈ Set.Ioo (0 : ℝ) 2, |ux xh| + |ut xh|

/-- Definitional unfolding of `riemannSupNorm`. -/
theorem riemannSupNorm_def (ux ut : ℝ → ℝ) :
    riemannSupNorm ux ut = ⨆ xh ∈ Set.Ioo (0 : ℝ) 2, |ux xh| + |ut xh| := rfl

/-- Boundedness of $|u_{\hat{x}}(\hat{x})| + |u_t(\hat{x})|$ on $(0, 2)$, ensuring
$\|Z\|_{\mathcal{X}} < \infty$. -/
@[expose] def IsSupNormBounded (ux ut : ℝ → ℝ) : Prop :=
  BddAbove ((fun xh ↦ |ux xh| + |ut xh|) '' Set.Ioo (0 : ℝ) 2)

/-- Characterization of `IsSupNormBounded` by an explicit uniform bound on $(0, 2)$. -/
theorem isSupNormBounded_iff (ux ut : ℝ → ℝ) :
    IsSupNormBounded ux ut ↔ ∃ M : ℝ, ∀ xh ∈ Set.Ioo (0 : ℝ) 2, |ux xh| + |ut xh| ≤ M := by
  simp only [IsSupNormBounded, bddAbove_def, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private theorem bddAbove_riemannSupNorm_range {ux ut : ℝ → ℝ} (hbdd : IsSupNormBounded ux ut) :
    BddAbove (Set.range fun xh : ℝ ↦ ⨆ (_ : xh ∈ Set.Ioo (0 : ℝ) 2), |ux xh| + |ut xh|) := by
  obtain ⟨M, hM⟩ := (isSupNormBounded_iff ux ut).mp hbdd
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 1 (by norm_num))
  refine ⟨M, ?_⟩
  rintro _ ⟨xh, rfl⟩
  by_cases hxh : xh ∈ Set.Ioo (0 : ℝ) 2
  · simpa [hxh] using hM xh hxh
  · simp [hxh, hM0]

/-- Nonnegativity of `riemannSupNorm`. -/
theorem riemannSupNorm_nonneg (ux ut : ℝ → ℝ) : 0 ≤ riemannSupNorm ux ut := by
  rw [riemannSupNorm_def]
  by_cases hbdd : BddAbove (Set.range fun xh : ℝ ↦
      ⨆ (_ : xh ∈ Set.Ioo (0 : ℝ) 2), |ux xh| + |ut xh|)
  · refine le_trans ?_ (le_ciSup hbdd (1 : ℝ))
    have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
    rw [ciSup_pos h1]
    positivity
  · rw [Real.iSup_of_not_bddAbove hbdd]

/-- Pointwise domination $|u_{\hat{x}}(\hat{x})| + |u_t(\hat{x})| \le \|Z\|_{\mathcal{X}}$ on
$(0, 2)$ when $\|Z\|_{\mathcal{X}} < \infty$. -/
theorem abs_add_le_riemannSupNorm {ux ut : ℝ → ℝ} (hbdd : IsSupNormBounded ux ut) {xh : ℝ}
    (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    |ux xh| + |ut xh| ≤ riemannSupNorm ux ut := by
  rw [riemannSupNorm_def]
  have h1 : |ux xh| + |ut xh| = ⨆ (_ : xh ∈ Set.Ioo (0 : ℝ) 2), |ux xh| + |ut xh| := by
    simp [hxh]
  rw [h1]
  exact le_ciSup (bddAbove_riemannSupNorm_range hbdd) xh

/-- Upper bound on `riemannSupNorm` from a uniform pointwise bound on $(0, 2)$. -/
theorem riemannSupNorm_le {ux ut : ℝ → ℝ} {M : ℝ}
    (hM : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, |ux xh| + |ut xh| ≤ M) :
    riemannSupNorm ux ut ≤ M := by
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 1 (by norm_num))
  rw [riemannSupNorm_def]
  refine ciSup_le fun xh ↦ ?_
  by_cases hxh : xh ∈ Set.Ioo (0 : ℝ) 2
  · simpa [hxh] using hM xh hxh
  · simp [hxh, hM0]

/-- Continuity on `[0, 2]` implies `IsSupNormBounded`. -/
theorem IsSupNormBounded.of_continuousOn {ux ut : ℝ → ℝ}
    (hux : ContinuousOn ux (Set.Icc (0 : ℝ) 2)) (hut : ContinuousOn ut (Set.Icc (0 : ℝ) 2)) :
    IsSupNormBounded ux ut := by
  have hcont : ContinuousOn (fun xh ↦ |ux xh| + |ut xh|) (Set.Icc (0 : ℝ) 2) :=
    hux.abs.add hut.abs
  exact (isCompact_Icc.bddAbove_image hcont).mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-! ### Abel-lift construction and backward light-cone uniqueness (`rem:focusing`) -/

private def bumpC2 (s : ℝ) : ℝ := (max 0 (1 - s ^ 2)) ^ 3

private def bumpC2Deriv (s : ℝ) : ℝ :=
  if |s| < 1 then -6 * s * (1 - s ^ 2) ^ 2 else 0

private def bumpC2Deriv2 (s : ℝ) : ℝ :=
  6 * max 0 (1 - s ^ 2) * (5 * s ^ 2 - 1)

private theorem bumpC2_zero : bumpC2 0 = 1 := by unfold bumpC2; norm_num

private theorem bumpC2_eq_of_lt {s : ℝ} (hs : |s| < 1) : bumpC2 s = (1 - s ^ 2) ^ 3 := by
  have hs2 : s ^ 2 < 1 := by nlinarith [abs_lt.mp hs]
  rw [bumpC2, max_eq_right (by linarith)]

private theorem bumpC2_eq_zero_of_le {s : ℝ} (hs : 1 ≤ |s|) : bumpC2 s = 0 := by
  have hs2 : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  rw [bumpC2, max_eq_left (by linarith)]; norm_num

private theorem bumpC2_nonneg (s : ℝ) : 0 ≤ bumpC2 s := by unfold bumpC2; positivity

private theorem bumpC2_le_one (s : ℝ) : bumpC2 s ≤ 1 := by
  unfold bumpC2
  exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (by linarith [sq_nonneg s]))

private theorem hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {s C : ℝ} (hC : 0 < C)
    (hfs : f s = 0) (hb : ∀ t, |t| < 1 → |f (s + t)| ≤ C * |t| ^ 2) :
    HasDerivAt f 0 s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, hfs]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦
    ⟨min 1 (ε / C), lt_min zero_lt_one (by positivity), fun t _ ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢
  by_cases ht0 : t = 0
  · simpa [ht0] using hε
  · have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
    have htC : |t| < ε / C := ht.trans_le (min_le_right _ _)
    have hpos : 0 < |t| := abs_pos.mpr ht0
    have hslope : |t⁻¹ • (f (s + t) - 0)| ≤ C * |t| := by
      rw [sub_zero, smul_eq_mul, abs_mul, abs_inv]
      calc |t|⁻¹ * |f (s + t)| ≤ |t|⁻¹ * (C * |t| ^ 2) := by gcongr; exact hb t ht1
        _ = C * |t| := by field_simp [hpos.ne']
    exact hslope.trans_lt ((lt_div_iff₀' hC).mp htC)

private theorem one_sub_sq_add_le {s t : ℝ} (hs : |s| = 1) (ht : |t| < 1) :
    |1 - (s + t) ^ 2| ≤ 4 * |t| := by
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hdiff : 1 - (s + t) ^ 2 = -(t * (2 * s + t)) := by linear_combination -hs2
  rw [hdiff, abs_neg, abs_mul]
  have h2s : |2 * s + t| ≤ 4 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hs, ht])
  calc |t| * |2 * s + t| ≤ |t| * 4 := by gcongr
    _ = 4 * |t| := by ring

private theorem hasDerivAt_bumpC2 (s : ℝ) : HasDerivAt bumpC2 (bumpC2Deriv s) s := by
  rcases lt_trichotomy |s| 1 with hlt | heq | hgt
  · have hd : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 3) (-6 * s * (1 - s ^ 2) ^ 2) s := by
      convert ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).pow 3 using 1; norm_num; ring
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [bumpC2Deriv, hlt])
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
    exact bumpC2_eq_of_lt ht
  · have h0 : bumpC2Deriv s = 0 := by simp [bumpC2Deriv, heq]
    rw [h0]
    refine hasDerivAt_zero_of_sq_bound (C := 64) (by norm_num) (bumpC2_eq_zero_of_le heq.ge)
      fun t ht ↦ ?_
    have h1 : max 0 (1 - (s + t) ^ 2) ≤ 4 * |t| :=
      max_le (by positivity) ((le_abs_self _).trans (one_sub_sq_add_le heq ht))
    rw [abs_of_nonneg (bumpC2_nonneg _), bumpC2]
    calc (max 0 (1 - (s + t) ^ 2)) ^ 3 ≤ (4 * |t|) ^ 3 := pow_le_pow_left₀ (le_max_left _ _) h1 3
      _ = 64 * |t| ^ 2 * |t| := by ring
      _ ≤ 64 * |t| ^ 2 * 1 := by gcongr
      _ = 64 * |t| ^ 2 := by ring
  · have hnot : ¬ |s| < 1 := not_lt.mpr hgt.le
    refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp [bumpC2Deriv, hnot])
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
    exact bumpC2_eq_zero_of_le ht.le

private theorem hasDerivAt_bumpC2Deriv (s : ℝ) :
    HasDerivAt bumpC2Deriv (bumpC2Deriv2 s) s := by
  have heq_it : bumpC2Deriv2 s = if |s| < 1 then 6 * (1 - s ^ 2) * (5 * s ^ 2 - 1) else 0 := by
    unfold bumpC2Deriv2
    by_cases hs : |s| < 1
    · have hs2 : s ^ 2 < 1 := by nlinarith [abs_lt.mp hs]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, max_eq_right (by linarith)]
    · have hs2 : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [not_lt.mp hs, abs_nonneg s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, max_eq_left (by linarith), mul_zero, zero_mul]
  rw [heq_it]
  rcases lt_trichotomy |s| 1 with hlt | heq | hgt
  · have hd : HasDerivAt (fun t : ℝ ↦ -6 * t * (1 - t ^ 2) ^ 2)
        (6 * (1 - s ^ 2) * (5 * s ^ 2 - 1)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -6 * t) (-6) s := by
        simpa using (hasDerivAt_id s).const_mul (-6 : ℝ)
      have h2 := ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).pow 2
      convert h1.mul h2 using 1; norm_num; ring
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [hlt])
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
    simp [bumpC2Deriv, ht]
  · have hnot : ¬ |s| < 1 := not_lt.mpr heq.ge
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    refine hasDerivAt_zero_of_sq_bound (C := 192) (by norm_num) (by simp [bumpC2Deriv, hnot])
      fun t ht ↦ ?_
    by_cases hst : |s + t| < 1
    · rw [bumpC2Deriv, ite_eq_left_iff.mpr fun h ↦ absurd hst h, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num), abs_pow]
      have hst_bd : |s + t| ≤ 2 := (abs_add_le s t).trans (by linarith [heq, ht])
      calc 6 * |s + t| * |1 - (s + t) ^ 2| ^ 2
          ≤ 6 * 2 * (4 * |t|) ^ 2 := by gcongr; exact one_sub_sq_add_le heq ht
        _ = 192 * |t| ^ 2 := by ring
    · rw [bumpC2Deriv, ite_eq_right_iff.mpr fun h ↦ absurd h hst, abs_zero]
      positivity
  · have hnot : ¬ |s| < 1 := not_lt.mpr hgt.le
    refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by simp [hnot])
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
    simp [bumpC2Deriv, not_lt.mpr ht.le]

private theorem contDiff_bumpC2 : ContDiff ℝ 2 bumpC2 := by
  have hc2 : Continuous bumpC2Deriv2 := by
    unfold bumpC2Deriv2
    exact (continuous_const.mul
      (continuous_const.max (continuous_const.sub (continuous_pow 2)))).mul
      ((continuous_const.mul (continuous_pow 2)).sub continuous_const)
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_bumpC2 s).differentiableAt, by simp, ?_⟩
  rw [show deriv bumpC2 = bumpC2Deriv from funext fun s ↦ (hasDerivAt_bumpC2 s).deriv,
    show ((1 : ℕ) : ℕ∞ω) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_bumpC2Deriv s).differentiableAt, ?_⟩
  rwa [show deriv bumpC2Deriv = bumpC2Deriv2 from funext fun s ↦ (hasDerivAt_bumpC2Deriv s).deriv]

/-- Localized $C^2$ bump profile
$v_1(y) = \varepsilon^{-1/2} \max(0, 1 - ((y - 1/2)/\varepsilon)^2)^3$
used in the Abel lift focusing construction. -/
def focusingProfile (ε y : ℝ) : ℝ :=
  (1 / √ε) * bumpC2 ((y - 1 / 2) / ε)

/-- Odd $C^2$ extension $\varphi_\varepsilon'(y) = v_1(y) - v_1(-y)$ of `focusingProfile`. -/
def focusingOddProfile (ε y : ℝ) : ℝ :=
  focusingProfile ε y - focusingProfile ε (-y)

/-- Antiderivative $\varphi_\varepsilon(y) = \int_0^y \varphi_\varepsilon'(s)\,ds$ of
`focusingOddProfile`. -/
def focusingAntideriv (ε y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, focusingOddProfile ε s

/-- Abel lift
$u_\varepsilon(r, t) = \frac{2}{\pi} \int_0^{\pi/2} \frac{\varphi_\varepsilon(r \sin\alpha + t)
+ \varphi_\varepsilon(r \sin\alpha - t)}{2}\,d\alpha$ solving the 2D radial wave equation. -/
def abelWave (ε r t : ℝ) : ℝ :=
  (2 / Real.pi) *
    ∫ α in (0 : ℝ)..(Real.pi / 2),
      (focusingAntideriv ε (r * Real.sin α + t) +
        focusingAntideriv ε (r * Real.sin α - t)) / 2

/-- Spatial derivative $w_r(r, t) = \partial_r w(r, t)$ on $(0, 2)$. -/
@[expose] def radialDerivR (w : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ξ ↦ w ξ t) r

/-- Time derivative $w_t(r, t) = \partial_t w(r, t)$ within $[0, 1/2]$. -/
@[expose] def radialDerivT (w : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  derivWithin (fun σ ↦ w r σ) (Set.Icc (0 : ℝ) (1 / 2)) t

private theorem focusingProfile_eq_zero_of_neg {ε y : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hy : y ≤ 0) : focusingProfile ε y = 0 := by
  unfold focusingProfile
  have hge : 1 ≤ |(y - 1 / 2) / ε| := by
    rw [abs_div, abs_of_pos hε.1, one_le_div hε.1]
    exact le_trans (by linarith [hε.1, hε.2]) (neg_le_abs _)
  rw [bumpC2_eq_zero_of_le hge, mul_zero]

private theorem focusingOddProfile_neg (ε y : ℝ) :
    focusingOddProfile ε (-y) = -focusingOddProfile ε y := by
  simp only [focusingOddProfile, neg_neg]; ring

private theorem focusingOddProfile_eq_of_nonneg {ε y : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hy : 0 ≤ y) : focusingOddProfile ε y = focusingProfile ε y := by
  rw [focusingOddProfile, focusingProfile_eq_zero_of_neg hε (y := -y) (by linarith), sub_zero]

private theorem contDiff_focusingProfile (ε : ℝ) : ContDiff ℝ 2 (focusingProfile ε) := by
  unfold focusingProfile
  exact contDiff_const.mul
    (contDiff_bumpC2.comp ((contDiff_id.sub contDiff_const).div_const ε))

private theorem contDiff_focusingOddProfile (ε : ℝ) : ContDiff ℝ 2 (focusingOddProfile ε) :=
  (contDiff_focusingProfile ε).sub ((contDiff_focusingProfile ε).comp contDiff_neg)

private theorem hasDerivAt_focusingAntideriv (ε y : ℝ) :
    HasDerivAt (focusingAntideriv ε) (focusingOddProfile ε y) y := by
  have hcont : Continuous (focusingOddProfile ε) := (contDiff_focusingOddProfile ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem contDiff_focusingAntideriv (ε : ℝ) : ContDiff ℝ 3 (focusingAntideriv ε) := by
  rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_focusingAntideriv ε y).differentiableAt, by simp, ?_⟩
  rw [show deriv (focusingAntideriv ε) = focusingOddProfile ε from
    funext fun y ↦ (hasDerivAt_focusingAntideriv ε y).deriv,
    show ((2 : ℕ) : ℕ∞ω) = 2 from rfl]
  exact contDiff_focusingOddProfile ε

private theorem hasDerivAt_intervalIntegral_of_continuous {F F' : ℝ → ℝ → ℝ} {a b x₀ : ℝ}
    (hab : a ≤ b) (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2))
    (hderiv : ∀ x α, HasDerivAt (fun ξ ↦ F ξ α) (F' x α) x) :
    HasDerivAt (fun x ↦ ∫ α in a..b, F x α) (∫ α in a..b, F' x₀ α) x₀ := by
  have heq_int : (fun x ↦ ∫ α in a..b, F x α) = fun x ↦ ∫ α in Set.Ioc a b, F x α := by
    ext x; exact intervalIntegral.integral_of_le hab
  rw [heq_int, intervalIntegral.integral_of_le hab]
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image hF'.norm.continuousOn
  let M : ℝ := max B 0
  have hM : ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1), ∀ α ∈ Set.Icc a b, ‖F' x α‖ ≤ M :=
    fun x hx α hα ↦ le_trans (hB ⟨(x, α), ⟨hx, hα⟩, rfl⟩) (le_max_left _ _)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Icc_mem_nhds (a := x₀ - 1) (b := x₀ + 1) (x := x₀) (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (((hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα x hx
      exact hM x hx α (Set.Ioc_subset_Icc_self hα))
    (integrableOn_const (μ := volume)
      (hs := by rw [Real.volume_Ioc (a := a) (b := b)]; exact ENNReal.ofReal_lt_top.ne))
    (Filter.Eventually.of_forall fun α x _ ↦ hderiv x α)
  exact hdom.2

private def abelWaveR (ε r t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α *
    (focusingOddProfile ε (r * Real.sin α + t) + focusingOddProfile ε (r * Real.sin α - t)) / 2

private def abelWaveT (ε r t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2),
    (focusingOddProfile ε (r * Real.sin α + t) - focusingOddProfile ε (r * Real.sin α - t)) / 2

private def abelWaveRR (ε r t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin α) ^ 2 *
    (deriv (focusingOddProfile ε) (r * Real.sin α + t) +
      deriv (focusingOddProfile ε) (r * Real.sin α - t)) / 2

private def abelWaveTT (ε r t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2),
    (deriv (focusingOddProfile ε) (r * Real.sin α + t) +
      deriv (focusingOddProfile ε) (r * Real.sin α - t)) / 2

private theorem contDiff_abelWave (ε : ℝ) : ContDiff ℝ 2 (Function.uncurry (abelWave ε)) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p α ↦
    (focusingAntideriv ε (p.1 * Real.sin α + p.2) +
      focusingAntideriv ε (p.1 * Real.sin α - p.2)) / 2
  have hG : ContDiff ℝ 2 (Function.uncurry G) := by
    have h1 : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * Real.sin q.2 + q.1.2) :=
      (contDiff_fst.fst.mul (Real.contDiff_sin.comp contDiff_snd)).add contDiff_fst.snd
    have h2 : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * Real.sin q.2 - q.1.2) :=
      (contDiff_fst.fst.mul (Real.contDiff_sin.comp contDiff_snd)).sub contDiff_fst.snd
    have hφ2 : ContDiff ℝ 2 (focusingAntideriv ε) :=
      (contDiff_focusingAntideriv ε).of_le (by norm_num)
    exact ((hφ2.comp h1).add (hφ2.comp h2)).div_const 2
  have hpara : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ∫ α in Set.Ioc (0 : ℝ) (Real.pi / 2), G p α) :=
    hG.parametric_integral (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2))
      Set.Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have heq : Function.uncurry (abelWave ε) =
      fun p : ℝ × ℝ ↦ (2 / Real.pi) * ∫ α in Set.Ioc (0 : ℝ) (Real.pi / 2), G p α := by
    ext p; simp only [Function.uncurry, abelWave, G]; rw [intervalIntegral.integral_of_le hpi2]
  rw [heq]; exact contDiff_const.mul hpara

private theorem contDiff_abelWave_zero (ε : ℝ) : ContDiff ℝ 2 (fun r : ℝ ↦ abelWave ε r 0) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let G0 : ℝ → ℝ → ℝ := fun r α ↦ focusingAntideriv ε (r * Real.sin α)
  have hG0 : ContDiff ℝ 2 (Function.uncurry G0) :=
    ((contDiff_focusingAntideriv ε).of_le (by norm_num)).comp
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
  have hpara : ContDiff ℝ 2 (fun r : ℝ ↦ ∫ α in Set.Ioc (0 : ℝ) (Real.pi / 2), G0 r α) :=
    hG0.parametric_integral (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2))
      Set.Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have heq : (fun r : ℝ ↦ abelWave ε r 0) =
      fun r : ℝ ↦ (2 / Real.pi) * ∫ α in Set.Ioc (0 : ℝ) (Real.pi / 2), G0 r α := by
    ext r
    simp only [abelWave, add_zero, sub_zero, add_self_div_two, G0]
    rw [intervalIntegral.integral_of_le hpi2]
  rw [heq]; exact contDiff_const.mul hpara

private theorem continuous_abelArgR {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ g (p.1 * Real.sin p.2 + t)) :=
  hg.comp ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).add continuous_const)

private theorem continuous_abelArgT {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ g (r * Real.sin p.2 + p.1)) :=
  hg.comp ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).add continuous_fst)

private theorem continuous_abelArgT_sub {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ g (r * Real.sin p.2 - p.1)) :=
  hg.comp ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).sub continuous_fst)

private theorem hasDerivAt_linR (c t ρ : ℝ) : HasDerivAt (fun ξ ↦ ξ * c + t) c ρ := by
  simpa using ((hasDerivAt_id ρ).mul_const c).add_const t

private theorem hasDerivAt_linT_add (a τ : ℝ) : HasDerivAt (fun σ ↦ a + σ) 1 τ := by
  simpa using (hasDerivAt_id τ).const_add a

private theorem hasDerivAt_linT_sub (a τ : ℝ) : HasDerivAt (fun σ ↦ a - σ) (-1) τ := by
  simpa using (hasDerivAt_id τ).const_sub a

private theorem hasDerivAt_abelWaveR (ε r t : ℝ) :
    HasDerivAt (fun ρ ↦ abelWave ε ρ t) (abelWaveR ε r t) r := by
  have hφ0 := (contDiff_focusingAntideriv ε).continuous
  have hφ1 := (contDiff_focusingOddProfile ε).continuous
  have hsin : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
    Real.continuous_sin.comp continuous_snd
  have hd := hasDerivAt_intervalIntegral_of_continuous (x₀ := r)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (((continuous_abelArgR hφ0 t).add (continuous_abelArgR hφ0 (-t))).div_const 2)
    ((((continuous_abelArgR hφ1 t).mul hsin).add
      ((continuous_abelArgR hφ1 (-t)).mul hsin)).div_const 2)
    fun ρ α ↦ by
      have d1 := (hasDerivAt_focusingAntideriv ε _).comp ρ (hasDerivAt_linR (Real.sin α) t ρ)
      have d2 := (hasDerivAt_focusingAntideriv ε _).comp ρ (hasDerivAt_linR (Real.sin α) (-t) ρ)
      convert (d1.add d2).div_const 2 using 1
  refine (hd.const_mul (2 / Real.pi)).congr_deriv ?_
  unfold abelWaveR; congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_; rw [sub_eq_add_neg]; ring

private theorem hasDerivAt_abelWaveT (ε r t : ℝ) :
    HasDerivAt (fun τ ↦ abelWave ε r τ) (abelWaveT ε r t) t := by
  have hφ0 := (contDiff_focusingAntideriv ε).continuous
  have hφ1 := (contDiff_focusingOddProfile ε).continuous
  have hd := hasDerivAt_intervalIntegral_of_continuous (x₀ := t)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (((continuous_abelArgT hφ0 r).add (continuous_abelArgT_sub hφ0 r)).div_const 2)
    ((((continuous_abelArgT hφ1 r).mul continuous_const).add
      ((continuous_abelArgT_sub hφ1 r).mul continuous_const)).div_const 2)
    fun τ α ↦ by
      have d1 := (hasDerivAt_focusingAntideriv ε _).comp τ (hasDerivAt_linT_add (r * Real.sin α) τ)
      have d2 := (hasDerivAt_focusingAntideriv ε _).comp τ (hasDerivAt_linT_sub (r * Real.sin α) τ)
      convert (d1.add d2).div_const 2 using 1
  refine (hd.const_mul (2 / Real.pi)).congr_deriv ?_
  unfold abelWaveT; congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_; ring

private theorem hasDerivAt_abelWaveRR (ε r t : ℝ) :
    HasDerivAt (fun ρ ↦ abelWaveR ε ρ t) (abelWaveRR ε r t) r := by
  have hφ1 := contDiff_focusingOddProfile ε
  have hφ2c := hφ1.continuous_deriv (by norm_num)
  have hsin : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
    Real.continuous_sin.comp continuous_snd
  have hd := hasDerivAt_intervalIntegral_of_continuous (x₀ := r)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    ((hsin.mul ((continuous_abelArgR hφ1.continuous t).add
      (continuous_abelArgR hφ1.continuous (-t)))).div_const 2)
    ((hsin.mul (((continuous_abelArgR hφ2c t).mul hsin).add
      ((continuous_abelArgR hφ2c (-t)).mul hsin))).div_const 2)
    fun ρ α ↦ by
      have d1 := ((hφ1.differentiable (by norm_num)) _).hasDerivAt.comp ρ
        (hasDerivAt_linR (Real.sin α) t ρ)
      have d2 := ((hφ1.differentiable (by norm_num)) _).hasDerivAt.comp ρ
        (hasDerivAt_linR (Real.sin α) (-t) ρ)
      convert ((d1.add d2).const_mul (Real.sin α)).div_const 2 using 1
  refine (hd.const_mul (2 / Real.pi)).congr_deriv ?_
  unfold abelWaveRR; congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_; rw [sub_eq_add_neg]; ring

private theorem hasDerivAt_abelWaveTT (ε r t : ℝ) :
    HasDerivAt (fun τ ↦ abelWaveT ε r τ) (abelWaveTT ε r t) t := by
  have hφ1 := contDiff_focusingOddProfile ε
  have hφ2c := hφ1.continuous_deriv (by norm_num)
  have hd := hasDerivAt_intervalIntegral_of_continuous (x₀ := t)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (((continuous_abelArgT hφ1.continuous r).sub
      (continuous_abelArgT_sub hφ1.continuous r)).div_const 2)
    ((((continuous_abelArgT hφ2c r).mul continuous_const).sub
      ((continuous_abelArgT_sub hφ2c r).mul continuous_const)).div_const 2)
    fun τ α ↦ by
      have d1 := ((hφ1.differentiable (by norm_num)) _).hasDerivAt.comp τ
        (hasDerivAt_linT_add (r * Real.sin α) τ)
      have d2 := ((hφ1.differentiable (by norm_num)) _).hasDerivAt.comp τ
        (hasDerivAt_linT_sub (r * Real.sin α) τ)
      convert (d1.sub d2).div_const 2 using 1
  simpa [abelWaveT, abelWaveTT] using hd.const_mul (2 / Real.pi)

private theorem abelWave_solves_pde_aux (ε : ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    abelWaveTT ε r t = abelWaveRR ε r t + (1 / r) * abelWaveR ε r t := by
  have hφ1 := contDiff_focusingOddProfile ε
  have hφ1d := hφ1.differentiable (by norm_num)
  have hφ2c := hφ1.continuous_deriv (by norm_num)
  let V : ℝ → ℝ := fun α ↦
    (focusingOddProfile ε (r * Real.sin α + t) + focusingOddProfile ε (r * Real.sin α - t)) / 2
  let V' : ℝ → ℝ := fun α ↦
    r * Real.cos α * (deriv (focusingOddProfile ε) (r * Real.sin α + t) +
      deriv (focusingOddProfile ε) (r * Real.sin α - t)) / 2
  have hV : ∀ α ∈ [[(0 : ℝ), Real.pi / 2]], HasDerivAt V (V' α) α := fun α _ ↦ by
    have h1 : HasDerivAt (fun θ ↦ r * Real.sin θ + t) (r * Real.cos α) α := by
      simpa using ((Real.hasDerivAt_sin α).const_mul r).add_const t
    have h2 : HasDerivAt (fun θ ↦ r * Real.sin θ - t) (r * Real.cos α) α := by
      simpa using ((Real.hasDerivAt_sin α).const_mul r).sub_const t
    exact (((hφ1d _).hasDerivAt.comp α h1).add ((hφ1d _).hasDerivAt.comp α h2)).div_const 2
      |>.congr_deriv (by dsimp [V']; ring)
  have hV' : IntervalIntegrable V' volume 0 (Real.pi / 2) :=
    (((continuous_const.mul Real.continuous_cos).mul
      ((hφ2c.comp ((continuous_const.mul Real.continuous_sin).add continuous_const)).add
        (hφ2c.comp ((continuous_const.mul Real.continuous_sin).sub continuous_const)))).div_const
      2).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun α _ ↦ Real.hasDerivAt_cos α) hV (Real.continuous_sin.neg.intervalIntegrable _ _) hV'
  have hV0 : V 0 = 0 := by
    simp only [V, Real.sin_zero, mul_zero, zero_add, zero_sub, focusingOddProfile_neg]; ring
  have hbd : Real.cos (Real.pi / 2) * V (Real.pi / 2) - Real.cos 0 * V 0 = 0 := by
    rw [Real.cos_pi_div_two, hV0]; ring
  have heq_ibp : (∫ α in (0 : ℝ)..(Real.pi / 2), Real.cos α * V' α) =
      -(∫ α in (0 : ℝ)..(Real.pi / 2), -Real.sin α * V α) := by linarith
  have hLHS : (∫ α in (0 : ℝ)..(Real.pi / 2), Real.cos α * V' α) =
      r * (Real.pi / 2) * (abelWaveTT ε r t - abelWaveRR ε r t) := by
    have hc1 : Continuous (fun α ↦ (deriv (focusingOddProfile ε) (r * Real.sin α + t) +
        deriv (focusingOddProfile ε) (r * Real.sin α - t)) / 2) :=
      ((hφ2c.comp ((continuous_const.mul Real.continuous_sin).add continuous_const)).add
        (hφ2c.comp ((continuous_const.mul Real.continuous_sin).sub continuous_const))).div_const 2
    have hc2 : Continuous (fun α ↦ (Real.sin α) ^ 2 *
        (deriv (focusingOddProfile ε) (r * Real.sin α + t) +
          deriv (focusingOddProfile ε) (r * Real.sin α - t)) / 2) :=
      ((Real.continuous_sin.pow 2).mul hc1).congr fun α ↦ by dsimp [hc1]; ring
    let D : ℝ → ℝ := fun α ↦
      deriv (focusingOddProfile ε) (r * Real.sin α + t) +
        deriv (focusingOddProfile ε) (r * Real.sin α - t)
    have hint : ∀ α, Real.cos α * V' α = r * (D α / 2 - (Real.sin α) ^ 2 * D α / 2) := fun α ↦ by
      have hsc : Real.cos α * Real.cos α = 1 - (Real.sin α) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq α]
      have hV'eq : V' α = r * Real.cos α * D α / 2 := rfl
      calc Real.cos α * V' α = r * (Real.cos α * Real.cos α) * D α / 2 := by rw [hV'eq]; ring
        _ = r * (1 - (Real.sin α) ^ 2) * D α / 2 := by rw [hsc]
        _ = r * (D α / 2 - (Real.sin α) ^ 2 * D α / 2) := by ring
    simp_rw [hint]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    unfold abelWaveTT abelWaveRR; field_simp [Real.pi_ne_zero]
  have hRHS : -(∫ α in (0 : ℝ)..(Real.pi / 2), -Real.sin α * V α) =
      (Real.pi / 2) * abelWaveR ε r t := by
    have heq : ∀ α, -Real.sin α * V α =
        -(Real.sin α * (focusingOddProfile ε (r * Real.sin α + t) +
          focusingOddProfile ε (r * Real.sin α - t)) / 2) := fun α ↦ by dsimp [V]; ring
    simp_rw [heq, intervalIntegral.integral_neg, neg_neg]
    unfold abelWaveR
    have hcomm : ∀ α, focusingOddProfile ε (Real.sin α * r + t) +
        focusingOddProfile ε (Real.sin α * r - t) =
        focusingOddProfile ε (r * Real.sin α + t) +
          focusingOddProfile ε (r * Real.sin α - t) := fun α ↦ by rw [mul_comm (Real.sin α) r]
    field_simp [Real.pi_ne_zero]; simp_rw [hcomm]
  rw [hLHS, hRHS] at heq_ibp
  have hdiff_eq : r * (abelWaveTT ε r t - abelWaveRR ε r t) = abelWaveR ε r t :=
    mul_right_cancel₀ (by positivity : Real.pi / 2 ≠ 0) (by linarith)
  field_simp [hr] at hdiff_eq ⊢; linarith

/-- PDE verification for the Abel lift: $u_{\varepsilon, tt}(r, t) = u_{\varepsilon, rr}(r, t) +
\frac{1}{r} u_{\varepsilon, r}(r, t)$ for all $r \ne 0$ and $t \in \mathbb{R}$. -/
theorem abelWave_solves_pde (ε : ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (fun τ ↦ deriv (fun σ ↦ abelWave ε r σ) τ) t =
      deriv (fun ρ ↦ deriv (fun ξ ↦ abelWave ε ξ t) ρ) r +
        (1 / r) * deriv (fun ξ ↦ abelWave ε ξ t) r := by
  rw [show (fun σ ↦ abelWave ε r σ) = abelWave ε r from rfl,
    show (fun τ ↦ deriv (abelWave ε r) τ) = abelWaveT ε r from
      funext fun τ ↦ (hasDerivAt_abelWaveT ε r τ).deriv,
    show (fun ρ ↦ deriv (fun ξ ↦ abelWave ε ξ t) ρ) = fun ρ ↦ abelWaveR ε ρ t from
      funext fun ρ ↦ (hasDerivAt_abelWaveR ε ρ t).deriv,
    (hasDerivAt_abelWaveTT ε r t).deriv, (hasDerivAt_abelWaveRR ε r t).deriv,
    (hasDerivAt_abelWaveR ε r t).deriv]
  exact abelWave_solves_pde_aux ε hr t

private theorem abelWaveT_zero (ε r : ℝ) : abelWaveT ε r 0 = 0 := by simp [abelWaveT]

private theorem abelWaveT_at_origin_half {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    abelWaveT ε 0 (1 / 2) = 1 / √ε := by
  have hval : focusingOddProfile ε (1 / 2) = 1 / √ε := by
    rw [focusingOddProfile_eq_of_nonneg hε (by norm_num), focusingProfile]; simp [bumpC2_zero]
  simp only [abelWaveT, zero_mul, zero_add, zero_sub, focusingOddProfile_neg, sub_neg_eq_add, hval]
  have hconst : (1 / √ε + 1 / √ε) / 2 = 1 / √ε := by ring
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem abelWaveR_half_zero_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < abelWaveR ε (1 / 2) 0 := by
  unfold abelWaveR
  refine mul_pos (by positivity) ?_
  let f : ℝ → ℝ := fun α ↦ Real.sin α * (focusingOddProfile ε ((1 / 2) * Real.sin α + 0) +
    focusingOddProfile ε ((1 / 2) * Real.sin α - 0)) / 2
  have hf_cont : Continuous f := by
    have hφ1 := (contDiff_focusingOddProfile ε).continuous
    exact (Real.continuous_sin.mul ((hφ1.comp ((continuous_const.mul Real.continuous_sin).add
      continuous_const)).add (hφ1.comp ((continuous_const.mul Real.continuous_sin).sub
      continuous_const)))).div_const 2
  have hf_nonneg : ∀ α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ f α := fun α hα ↦ by
    have hsin : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le (by linarith [hα.2, Real.pi_pos])
    dsimp [f]
    rw [add_zero, sub_zero, focusingOddProfile_eq_of_nonneg hε (by positivity), focusingProfile]
    have hb : 0 ≤ bumpC2 (((1 / 2) * Real.sin α - 1 / 2) / ε) := bumpC2_nonneg _
    positivity
  have hf_pos : 0 < f (Real.pi / 2) := by
    dsimp [f]
    rw [Real.sin_pi_div_two, mul_one, add_zero, sub_zero,
      focusingOddProfile_eq_of_nonneg hε (by norm_num), focusingProfile]
    simp [bumpC2_zero, hε.1]
  exact intervalIntegral.integral_pos (by positivity) hf_cont.continuousOn hf_nonneg
    ⟨Real.pi / 2, Set.right_mem_Icc.mpr (by positivity), hf_pos⟩

private theorem focusingProfile_eq_zero_of_abs {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ |y - 1 / 2|) :
    focusingProfile ε y = 0 := by
  have hge1 : 1 ≤ |(y - 1 / 2) / ε| := by rwa [abs_div, abs_of_pos hε, one_le_div hε]
  rw [focusingProfile, bumpC2_eq_zero_of_le hge1, mul_zero]

private theorem arcsin_sub_arcsin_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Real.arcsin b - Real.arcsin a ≤ 2 * √(b - a) := by
  let θ₁ : ℝ := Real.pi / 2 - Real.arcsin a
  let θ₂ : ℝ := Real.pi / 2 - Real.arcsin b
  have hα₁ : Real.arcsin a ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr ha0, Real.arcsin_le_pi_div_two a⟩
  have hα₂ : Real.arcsin b ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr (ha0.trans hab), Real.arcsin_le_pi_div_two b⟩
  have hα₁₂ : Real.arcsin a ≤ Real.arcsin b := Real.arcsin_le_arcsin hab
  have hcos_lb : ∀ ξ ∈ Set.Icc (θ₂ / 2) (θ₁ / 2), √2 / 2 ≤ Real.cos ξ := fun ξ hξ ↦ by
    have hξ0 : 0 ≤ ξ := le_trans (by dsimp [θ₂]; linarith [hα₂.2]) hξ.1
    have hξpi4 : ξ ≤ Real.pi / 4 := hξ.2.trans (by dsimp [θ₁]; linarith [hα₁.1])
    simpa [Real.cos_pi_div_four] using
      Real.cos_le_cos_of_nonneg_of_le_pi hξ0 (by linarith [Real.pi_pos]) hξpi4
  have hint_lb : (θ₁ / 2 - θ₂ / 2) * (√2 / 2) ≤ ∫ ξ in (θ₂ / 2)..(θ₁ / 2), Real.cos ξ := by
    have hmono := intervalIntegral.integral_mono_on (by dsimp [θ₁, θ₂]; linarith : θ₂ / 2 ≤ θ₁ / 2)
      (intervalIntegrable_const (μ := volume)) (Real.continuous_cos.intervalIntegrable _ _) hcos_lb
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using hmono
  have hftc : ∫ ξ in (θ₂ / 2)..(θ₁ / 2), Real.cos ξ = Real.sin (θ₁ / 2) - Real.sin (θ₂ / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ Real.hasDerivAt_sin ξ)
      (Real.continuous_cos.intervalIntegrable _ _)
  have hsin_half : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.sin ((Real.pi / 2 - Real.arcsin x) / 2) = √((1 - x) / 2) := fun x hx ↦ by
    let θ := Real.pi / 2 - Real.arcsin x
    have hα : Real.arcsin x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.mpr hx.1, Real.arcsin_le_pi_div_two x⟩
    have hcos : Real.cos θ = x := by
      dsimp [θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith [hx.1]) hx.2]
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos] at h2
    have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by dsimp [θ]; linarith [hα.2]) (by dsimp [θ]; linarith [hα.1, Real.pi_pos])
    have hsq : (Real.sin (θ / 2)) ^ 2 = (1 - x) / 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [← Real.sqrt_sq hsin_nn, hsq]
  have hsin₁ : Real.sin (θ₁ / 2) = √((1 - a) / 2) := hsin_half a ⟨ha0, hab.trans hb1⟩
  have hsin₂ : Real.sin (θ₂ / 2) = √((1 - b) / 2) := hsin_half b ⟨ha0.trans hab, hb1⟩
  have hsqrt_diff : √((1 - a) / 2) - √((1 - b) / 2) ≤ √((b - a) / 2) := by
    have hsub : (1 - a) / 2 - (1 - b) / 2 = (b - a) / 2 := by ring
    refine hsub ▸ (sq_le_sq₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
      (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by linarith), sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hxy : (1 - b) / 2 ≤ √((1 - a) / 2) * √((1 - b) / 2) := by
      calc (1 - b) / 2 = √((1 - b) / 2) * √((1 - b) / 2) := (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ √((1 - a) / 2) * √((1 - b) / 2) := by gcongr
    linarith
  have hcomb : (θ₁ / 2 - θ₂ / 2) * (√2 / 2) ≤ √(b - a) / √2 :=
    calc (θ₁ / 2 - θ₂ / 2) * (√2 / 2) ≤ Real.sin (θ₁ / 2) - Real.sin (θ₂ / 2) := by
          linarith [hint_lb, hftc]
      _ = √((1 - a) / 2) - √((1 - b) / 2) := by rw [hsin₁, hsin₂]
      _ ≤ √((b - a) / 2) := hsqrt_diff
      _ = √(b - a) / √2 := by rw [Real.sqrt_div (by linarith) 2]
  have hsq2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hmul : (θ₁ - θ₂) * (√2 * √2 / 4) ≤ √(b - a) := by
    rw [show (θ₁ - θ₂) * (√2 * √2 / 4) = ((θ₁ / 2 - θ₂ / 2) * (√2 / 2)) * √2 by ring]
    calc ((θ₁ / 2 - θ₂ / 2) * (√2 / 2)) * √2 ≤ (√(b - a) / √2) * √2 := by gcongr
      _ = √(b - a) := div_mul_cancel₀ _ hsq2_pos.ne'
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [h2] at hmul
  norm_num at hmul; dsimp [θ₁, θ₂] at hmul; linarith

private theorem riemannSupNorm_abelWave_zero_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    riemannSupNorm (fun r ↦ abelWaveR ε r 0) 0 ≤ 8 * √2 / Real.pi := by
  refine riemannSupNorm_le fun r hr ↦ ?_
  rw [Pi.zero_apply, abs_zero, add_zero]
  have hint_eq : abelWaveR ε r 0 = (2 / Real.pi) *
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * focusingProfile ε (r * Real.sin α) := by
    unfold abelWaveR; congr 1
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hα
    have hsin_nn : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    simp only [add_zero, sub_zero,
      focusingOddProfile_eq_of_nonneg hε (mul_nonneg hr.1.le hsin_nn)]; ring
  have hnonneg : 0 ≤ abelWaveR ε r 0 := by
    rw [hint_eq]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun α hα ↦ ?_)
    have hsin_nn : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    exact mul_nonneg hsin_nn (mul_nonneg (by positivity) (bumpC2_nonneg _))
  rw [abs_of_nonneg hnonneg, hint_eq]
  rcases le_or_gt r (1 / 2 - ε) with hle | hgt
  · have hzero :
        ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * focusingProfile ε (r * Real.sin α) = 0 := by
      rw [intervalIntegral.integral_congr fun α _ ↦ ?_, intervalIntegral.integral_zero]
      have hry : r * Real.sin α ≤ 1 / 2 - ε :=
        (mul_le_mul_of_nonneg_left (Real.sin_le_one α) hr.1.le).trans ((mul_one r).trans_le hle)
      rw [focusingProfile_eq_zero_of_abs hε.1
        (le_trans (by linarith) (neg_le_abs (r * Real.sin α - 1 / 2))), mul_zero]
    rw [hzero, mul_zero]; positivity
  · have hr14 : 1 / 4 < r := by linarith [hε.2]
    let a : ℝ := (1 / 2 - ε) / r; let b : ℝ := min 1 ((1 / 2 + ε) / r)
    have ha0 : 0 < a := div_pos (by linarith [hε.2]) hr.1
    have ha1 : a < 1 := (div_lt_one hr.1).mpr hgt
    have hab : a ≤ b := le_min ha1.le (div_le_div_of_nonneg_right (by linarith [hε.1]) hr.1.le)
    have hb1 : b ≤ 1 := min_le_left _ _
    let α₁ : ℝ := Real.arcsin a; let α₂ : ℝ := Real.arcsin b
    have hα₁ : α₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.mpr ha0.le, Real.arcsin_le_pi_div_two a⟩
    have hα₂ : α₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.mpr (ha0.le.trans hab), Real.arcsin_le_pi_div_two b⟩
    have hα₁₂ : α₁ ≤ α₂ := Real.arcsin_le_arcsin hab
    let g : ℝ → ℝ := fun α ↦ Real.sin α * focusingProfile ε (r * Real.sin α)
    have hg_cont : Continuous g := Real.continuous_sin.mul
      ((contDiff_focusingProfile ε).continuous.comp (continuous_const.mul Real.continuous_sin))
    have hg1 : ∫ α in (0 : ℝ)..α₁, g α = 0 := by
      rw [intervalIntegral.integral_congr fun α hα ↦ ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hα₁.1] at hα
      have hsin_le : Real.sin α ≤ a := by
        simpa [α₁, Real.sin_arcsin (by linarith) ha1.le] using
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα.1, Real.pi_pos]) hα₁.2 hα.2
      have hry : r * Real.sin α ≤ 1 / 2 - ε :=
        (mul_le_mul_of_nonneg_left hsin_le hr.1.le).trans_eq (mul_div_cancel₀ _ hr.1.ne')
      dsimp [g]; rw [focusingProfile_eq_zero_of_abs hε.1
        (le_trans (by linarith) (neg_le_abs (r * Real.sin α - 1 / 2))), mul_zero]
    have hg3 : ∫ α in α₂..(Real.pi / 2), g α = 0 := by
      rcases eq_or_lt_of_le hb1 with hb_eq | hb_lt
      · rw [show α₂ = Real.pi / 2 by simp [α₂, hb_eq], intervalIntegral.integral_same]
      · have hb_val : b = (1 / 2 + ε) / r := by
          rcases min_cases (1 : ℝ) ((1 / 2 + ε) / r) with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith; exact h]
        rw [intervalIntegral.integral_congr fun α hα ↦ ?_, intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hα₂.2] at hα
        have hsin_ge : b ≤ Real.sin α := by
          simpa [α₂, Real.sin_arcsin (by linarith [ha0, hab]) hb1] using
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα₂.1, Real.pi_pos]) hα.2 hα.1
        have h1 : 1 / 2 + ε = r * b := by rw [hb_val, mul_div_cancel₀ _ hr.1.ne']
        have hry : 1 / 2 + ε ≤ r * Real.sin α :=
          h1.trans_le (mul_le_mul_of_nonneg_left hsin_ge hr.1.le)
        dsimp [g]; rw [focusingProfile_eq_zero_of_abs hε.1
          (le_trans (by linarith) (le_abs_self (r * Real.sin α - 1 / 2))), mul_zero]
    have hsplit : ∫ α in (0 : ℝ)..(Real.pi / 2), g α = ∫ α in α₁..α₂, g α := by
      have h12 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable 0 α₁) (hg_cont.intervalIntegrable α₁ α₂)).symm
      have h23 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable 0 α₂) (hg_cont.intervalIntegrable α₂ (Real.pi / 2))).symm
      linarith
    rw [hsplit]
    have hbd_sub : ∫ α in α₁..α₂, g α ≤ (α₂ - α₁) * (1 / √ε) := by
      have hmono := intervalIntegral.integral_mono_on hα₁₂ (hg_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (a := α₁) (b := α₂) (μ := volume)) fun α _ ↦
        (mul_le_mul_of_nonneg_right (Real.sin_le_one α)
          (mul_nonneg (by positivity) (bumpC2_nonneg _))).trans (by
            simpa [focusingProfile] using
              mul_le_mul_of_nonneg_left (bumpC2_le_one _) (by positivity : 0 ≤ 1 / √ε))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hdiff_ba : b - a ≤ 8 * ε := by
      have hb_le : b ≤ (1 / 2 + ε) / r := min_le_right _ _
      have h2ε : 0 ≤ 2 * ε := mul_nonneg zero_le_two hε.1.le
      calc b - a ≤ (1 / 2 + ε) / r - (1 / 2 - ε) / r := by linarith
        _ = 2 * ε / r := by ring
        _ ≤ 2 * ε / (1 / 4) := by gcongr
        _ = 8 * ε := by ring
    have hrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hlen : α₂ - α₁ ≤ 4 * √2 * √ε := by
      calc α₂ - α₁ ≤ 2 * √(b - a) := arcsin_sub_arcsin_le ha0.le hab hb1
        _ ≤ 2 * √(8 * ε) := by gcongr
        _ = 4 * √2 * √ε := by
          rw [show 8 * ε = 4 * 2 * ε by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_mul (by norm_num), hrt4]; ring
    have hsqε : 0 < √ε := Real.sqrt_pos.mpr hε.1
    calc (2 / Real.pi) * ∫ α in α₁..α₂, g α
        ≤ (2 / Real.pi) * ((α₂ - α₁) * (1 / √ε)) := by gcongr
      _ ≤ (2 / Real.pi) * ((4 * √2 * √ε) * (1 / √ε)) := by gcongr
      _ = 8 * √2 / Real.pi := by field_simp [Real.pi_ne_zero, hsqε.ne']; ring

private theorem hasDerivAt_slice1 {f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (r, t)) :
    HasDerivAt (fun ξ ↦ f ξ t) (fderiv ℝ (Function.uncurry f) (r, t) (1, 0)) r := by
  have hγ : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hγ

private theorem hasDerivAt_slice2 {f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (r, t)) :
    HasDerivAt (fun σ ↦ f r σ) (fderiv ℝ (Function.uncurry f) (r, t) (0, 1)) t := by
  have hγ : HasDerivAt (fun σ : ℝ ↦ (r, σ)) (0, 1) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ

private theorem hasDerivAt_c2_partial_slice1 {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (v : ℝ × ℝ) {r t : ℝ} (hr : r ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun ξ ↦ fderiv ℝ (Function.uncurry f) (ξ, t) v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r, t) (1, 0) v) r := by
  have hfd := hf.fderiv_of_isOpen (hU.prod hV) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hmem : (r, t) ∈ U ×ˢ V := ⟨hr, ht⟩
  have hf2 := ((hfd.contDiffAt ((hU.prod hV).mem_nhds hmem)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hγ : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  simpa using (hf2.comp_hasDerivAt r hγ).clm_apply (hasDerivAt_const r v)

private theorem hasDerivAt_c2_partial_slice2 {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (v : ℝ × ℝ) {r t : ℝ} (hr : r ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun σ ↦ fderiv ℝ (Function.uncurry f) (r, σ) v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r, t) (0, 1) v) t := by
  have hfd := hf.fderiv_of_isOpen (hU.prod hV) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hmem : (r, t) ∈ U ×ˢ V := ⟨hr, ht⟩
  have hf2 := ((hfd.contDiffAt ((hU.prod hV).mem_nhds hmem)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hγ : HasDerivAt (fun σ : ℝ ↦ (r, σ)) (0, 1) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  simpa using (hf2.comp_hasDerivAt t hγ).clm_apply (hasDerivAt_const t v)

/-- Backward light-cone energy derivative identity: for any $C^2$ solution $d$ of
$d_{tt} = d_{rr} + d_r/r$ on $(0, 2) \times [0, 1/2]$ and $0 < \delta < 1/2$, the energy
$E_\delta(t) = \int_\delta^{1-t} r\,(d_r^2 + d_t^2)\,dr$ satisfies
$E_\delta'(t) = -(1 - t)(d_r(1 - t, t) - d_t(1 - t, t))^2 - 2\delta\,d_r(\delta, t)\,d_t(\delta, t)$
for $t \in (0, 1/2)$. -/
theorem lightCone_energy_hasDerivAt {d : ℝ → ℝ → ℝ}
    (hd_smooth : ContDiffOn ℝ 2 (Function.uncurry d)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hd_pde : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (fun τ ↦ deriv (fun σ ↦ d r σ) τ) t =
        deriv (fun ρ ↦ deriv (fun ξ ↦ d ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ d ξ t) r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun t ↦ ∫ r in δ..(1 - t), r * ((radialDerivR d r t) ^ 2 + (radialDerivT d r t) ^ 2))
      (-(1 - t₀) * (radialDerivR d (1 - t₀) t₀ - radialDerivT d (1 - t₀) t₀) ^ 2 -
        2 * δ * radialDerivR d δ t₀ * radialDerivT d δ t₀) t₀ := by
  let dr := radialDerivR d; let dt : ℝ → ℝ → ℝ := fun r t ↦ deriv (fun σ ↦ d r σ) t
  let drt : ℝ → ℝ → ℝ := fun r t ↦ deriv (fun σ ↦ dr r σ) t
  let dtr : ℝ → ℝ → ℝ := fun r t ↦ deriv (fun ρ ↦ dt ρ t) r
  let drr : ℝ → ℝ → ℝ := fun r t ↦ deriv (fun ρ ↦ dr ρ t) r
  let dtt : ℝ → ℝ → ℝ := fun r t ↦ deriv (fun σ ↦ dt r σ) t
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) := isOpen_Ioo.prod isOpen_Ioo
  have hcd_open : ContDiffOn ℝ 2 (Function.uncurry d)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) :=
    hd_smooth.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
  have hcd_at : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ContDiffAt ℝ 2 (Function.uncurry d) (r, t) := fun r hr t ht ↦
    hcd_open.contDiffAt (hopen.mem_nhds ⟨hr, ht⟩)
  have hcd_fd := hcd_open.fderiv_of_isOpen hopen (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcd_fd2 := hcd_fd.fderiv_of_isOpen hopen (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, Set.Icc (t₀ - η) (t₀ + η) ⊆ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨min t₀ (1 / 2 - t₀) / 2,
      div_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)) zero_lt_two, fun t ht ↦ ?_⟩
    have h1 : min t₀ (1 / 2 - t₀) ≤ t₀ := min_le_left _ _
    have h2 : min t₀ (1 / 2 - t₀) ≤ 1 / 2 - t₀ := min_le_right _ _
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  let A : ℝ := δ; let B : ℝ := 1; let t₁ : ℝ := t₀ - η; let t₂ : ℝ := t₀ + η
  have hAB : Set.Icc A B ⊆ Set.Ioo (0 : ℝ) 2 := fun r hr ↦
    ⟨lt_of_lt_of_le hδ0 hr.1, hr.2.trans_lt (by norm_num)⟩
  have hrect : Set.Icc A B ×ˢ Set.Icc t₁ t₂ ⊆ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) (1 / 2) :=
    Set.prod_mono hAB hη_sub
  have hdr_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      dr r t = fderiv ℝ (Function.uncurry d) (r, t) (1, 0) := fun r hr t ht ↦
    (hasDerivAt_slice1 ((hcd_at r hr t ht).of_le (by norm_num))).deriv
  have hdt_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      dt r t = fderiv ℝ (Function.uncurry d) (r, t) (0, 1) := fun r hr t ht ↦
    (hasDerivAt_slice2 ((hcd_at r hr t ht).of_le (by norm_num))).deriv
  have hdt_rad : ∀ r : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), radialDerivT d r t = dt r t := fun _ _ ht ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hdr_t_hd : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun σ ↦ dr r σ)
        (fderiv ℝ (fderiv ℝ (Function.uncurry d)) (r, t) (0, 1) (1, 0)) t := fun r hr t ht ↦
    (hasDerivAt_c2_partial_slice2 isOpen_Ioo isOpen_Ioo hcd_open (1, 0) hr ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ ↦ hdr_eq r hr σ hσ)
  have hdt_t_hd : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun σ ↦ dt r σ)
        (fderiv ℝ (fderiv ℝ (Function.uncurry d)) (r, t) (0, 1) (0, 1)) t := fun r hr t ht ↦
    (hasDerivAt_c2_partial_slice2 isOpen_Ioo isOpen_Ioo hcd_open (0, 1) hr ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ ↦ hdt_eq r hr σ hσ)
  have hdr_r_hd : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun ρ ↦ dr ρ t)
        (fderiv ℝ (fderiv ℝ (Function.uncurry d)) (r, t) (1, 0) (1, 0)) r := fun r hr t ht ↦
    (hasDerivAt_c2_partial_slice1 isOpen_Ioo isOpen_Ioo hcd_open (1, 0) hr ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ hdr_eq ρ hρ t ht)
  have hdt_r_hd : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun ρ ↦ dt ρ t)
        (fderiv ℝ (fderiv ℝ (Function.uncurry d)) (r, t) (1, 0) (0, 1)) r := fun r hr t ht ↦
    (hasDerivAt_c2_partial_slice1 isOpen_Ioo isOpen_Ioo hcd_open (0, 1) hr ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ hdt_eq ρ hρ t ht)
  have hsymm : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      drt r t = dtr r t := fun r hr t ht ↦ by
    have hsym := (hcd_at r hr t ht).isSymmSndFDerivAt (by simp)
    dsimp [drt, dtr]
    rw [(hdr_t_hd r hr t ht).deriv, (hdt_r_hd r hr t ht).deriv, hsym.eq (0, 1) (1, 0)]
  have hdr_cont : ContinuousOn (Function.uncurry dr) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    ((hcd_fd.clm_apply contDiffOn_const).continuousOn.mono hrect).congr
      fun p hp ↦ hdr_eq p.1 (hAB hp.1) p.2 (hη_sub hp.2)
  have hdt_cont : ContinuousOn (Function.uncurry dt) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    ((hcd_fd.clm_apply contDiffOn_const).continuousOn.mono hrect).congr
      fun p hp ↦ hdt_eq p.1 (hAB hp.1) p.2 (hη_sub hp.2)
  have hdrt_cont : ContinuousOn (Function.uncurry drt) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    (((hcd_fd2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn.mono
      hrect).congr fun p hp ↦ (hdr_t_hd p.1 (hAB hp.1) p.2 (hη_sub hp.2)).deriv
  have hdtt_cont : ContinuousOn (Function.uncurry dtt) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    (((hcd_fd2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn.mono
      hrect).congr fun p hp ↦ (hdt_t_hd p.1 (hAB hp.1) p.2 (hη_sub hp.2)).deriv
  let F : ℝ → ℝ → ℝ := fun r t ↦ r * ((dr r t) ^ 2 + (dt r t) ^ 2)
  let Ft : ℝ → ℝ → ℝ := fun r t ↦ 2 * r * (dr r t * drt r t + dt r t * dtt r t)
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    continuousOn_fst.mul ((hdr_cont.pow 2).add (hdt_cont.pow 2))
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
    (continuousOn_const.mul continuousOn_fst).mul
      ((hdr_cont.mul hdrt_cont).add (hdt_cont.mul hdtt_cont))
  have hF_deriv : ∀ r ∈ Set.Icc A B, ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ ↦ F r τ) (Ft r t) t := fun r hr t ht ↦ by
    have hdr_d : HasDerivAt (fun σ ↦ dr r σ) (drt r t) t := by
      have hd := hdr_t_hd r (hAB hr) t (hη_sub ht); simpa [drt, hd.deriv] using hd
    have hdt_d : HasDerivAt (fun σ ↦ dt r σ) (dtt r t) t := by
      have hd := hdt_t_hd r (hAB hr) t (hη_sub ht); simpa [dtt, hd.deriv] using hd
    refine (((hdr_d.pow 2).add (hdt_d.pow 2)).const_mul r).congr_deriv ?_; dsimp [Ft]; ring
  have hs_mem : ∀ᶠ t in 𝓝 t₀, (1 - t) ∈ Set.Icc A B := by
    have h1t₀ : 1 - t₀ ∈ Set.Ioo A B := ⟨by linarith [ht₀.2, hδ12], by linarith [ht₀.1]⟩
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds h1t₀)] with t ht using Set.Ioo_subset_Icc_self ht
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hη_pos
    (by simpa [t₁, t₂] using hF_cont) (by simpa [t₁, t₂] using hFt_cont)
    (fun r hr t ht ↦ by simpa [t₁, t₂] using hF_deriv r hr t ht)
    ⟨le_rfl, hδ12.le.trans (by norm_num)⟩ hs_mem ((hasDerivAt_id t₀).const_sub (1 : ℝ))
  have hibp : ∫ r in δ..(1 - t₀), Ft r t₀ =
      2 * (1 - t₀) * dr (1 - t₀) t₀ * dt (1 - t₀) t₀ - 2 * δ * dr δ t₀ * dt δ t₀ := by
    have h1t₀_lt : 1 - t₀ < 2 := by linarith [ht₀.1]
    have hδ_le : δ ≤ 1 - t₀ := by linarith [ht₀.2, hδ12]
    have hanti : ∀ r ∈ Set.Icc δ (1 - t₀),
        HasDerivAt (fun ρ ↦ 2 * ρ * dr ρ t₀ * dt ρ t₀) (Ft r t₀) r := fun r hr ↦ by
      have hrm : r ∈ Set.Ioo (0 : ℝ) 2 := ⟨hδ0.trans_le hr.1, hr.2.trans_lt h1t₀_lt⟩
      have hdr_r : HasDerivAt (fun ρ ↦ dr ρ t₀) (drr r t₀) r := by
        have hd := hdr_r_hd r hrm t₀ ht₀; simpa [drr, hd.deriv] using hd
      have hdt_r : HasDerivAt (fun ρ ↦ dt ρ t₀) (dtr r t₀) r := by
        have hd := hdt_r_hd r hrm t₀ ht₀; simpa [dtr, hd.deriv] using hd
      refine ((((hasDerivAt_id r).const_mul (2 : ℝ)).mul hdr_r).mul hdt_r).congr_deriv ?_
      have hpde' : dtt r t₀ = drr r t₀ + (1 / r) * dr r t₀ := by
        simpa [dtt, drr, dr, radialDerivR] using hd_pde r hrm t₀ ht₀
      dsimp [Ft]; rw [hpde', hsymm r hrm t₀ ht₀]; field_simp [hrm.1.ne']; ring
    have hFt_slice : IntervalIntegrable (fun r ↦ Ft r t₀) volume δ (1 - t₀) :=
      (hFt_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun r (hr : r ∈ Set.Icc δ (1 - t₀)) ↦
          ⟨⟨hr.1, hr.2.trans (by linarith [ht₀.1])⟩,
            ⟨by linarith [hη_pos], by linarith [hη_pos]⟩⟩).intervalIntegrable_of_Icc hδ_le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hanti r (by rwa [Set.uIcc_of_le hδ_le] at hr)) hFt_slice]
  have hev_E : (fun t ↦ ∫ r in δ..(1 - t),
      r * ((radialDerivR d r t) ^ 2 + (radialDerivT d r t) ^ 2)) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ r in δ..(1 - t), F r t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    exact intervalIntegral.integral_congr fun r _ ↦ by simp [F, dr, hdt_rad r t ht]
  refine (hleib.congr_of_eventuallyEq hev_E).congr_deriv ?_
  rw [hibp, hdt_rad (1 - t₀) t₀ ht₀, hdt_rad δ t₀ ht₀]; dsimp [F, dr]; ring

private theorem abelWaveR_continuous (ε : ℝ) : Continuous (Function.uncurry (abelWaveR ε)) := by
  have h : Function.uncurry (abelWaveR ε) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (abelWave ε)) p (1, 0) := by
    ext ⟨r, t⟩; exact (hasDerivAt_abelWaveR ε r t).unique
      (hasDerivAt_slice1 (((contDiff_abelWave ε).contDiffAt (x := (r, t))).of_le (by norm_num)))
  rw [h]; exact ((contDiff_abelWave ε).continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem abelWaveT_continuous (ε : ℝ) : Continuous (Function.uncurry (abelWaveT ε)) := by
  have h : Function.uncurry (abelWaveT ε) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (abelWave ε)) p (0, 1) := by
    ext ⟨r, t⟩; exact (hasDerivAt_abelWaveT ε r t).unique
      (hasDerivAt_slice2 (((contDiff_abelWave ε).contDiffAt (x := (r, t))).of_le (by norm_num)))
  rw [h]; exact ((contDiff_abelWave ε).continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem abelWaveT_tendsto_half {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Tendsto (fun r ↦ abelWaveT ε r (1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / √ε)) := by
  rw [← abelWaveT_at_origin_half hε]
  exact (((abelWaveT_continuous ε).comp (continuous_id.prodMk continuous_const)).continuousAt
    (x := (0 : ℝ))).continuousWithinAt.tendsto

private theorem abelWave_zero_supNorm_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < riemannSupNorm (deriv fun r ↦ abelWave ε r 0) 0 := by
  have hderiv : deriv (fun r ↦ abelWave ε r 0) = fun r ↦ abelWaveR ε r 0 :=
    funext fun r ↦ (hasDerivAt_abelWaveR ε r 0).deriv
  have hbdd : IsSupNormBounded (deriv fun r ↦ abelWave ε r 0) 0 := by
    rw [hderiv]; exact IsSupNormBounded.of_continuousOn
      ((abelWaveR_continuous ε).comp (continuous_id.prodMk continuous_const)).continuousOn
      continuousOn_const
  rw [hderiv] at hbdd ⊢
  have hle := abs_add_le_riemannSupNorm hbdd (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2)
  simp only [Pi.zero_apply, abs_zero, add_zero] at hle
  exact lt_of_lt_of_le (lt_of_lt_of_le (abelWaveR_half_zero_pos hε) (le_abs_self _)) hle

-- Seal Abel-lift definitions so `isDefEq` uses only their derivative and regularity lemmas.
attribute [irreducible] bumpC2 focusingProfile focusingOddProfile focusingAntideriv
  abelWave abelWaveR abelWaveT

private theorem lightCone_uniqueness_zero {d : ℝ → ℝ → ℝ}
    (hd_smooth : ContDiffOn ℝ 2 (Function.uncurry d)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hd_pde : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (fun τ ↦ deriv (fun σ ↦ d r σ) τ) t =
        deriv (fun ρ ↦ deriv (fun ξ ↦ d ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ d ξ t) r)
    (hd_init0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, d r 0 = 0)
    (hd_initT : ∀ r ∈ Set.Ioo (0 : ℝ) 1, radialDerivT d r 0 = 0)
    (hd_tip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      Tendsto (fun r ↦ r * radialDerivR d r t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hd_bdd : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |radialDerivT d r t| ≤ M ∧ |r * radialDerivR d r t| ≤ M) :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), radialDerivT d r (1 / 2) = 0 := by
  let dr := radialDerivR d; let dt := radialDerivT d
  obtain ⟨M₀, hM₀⟩ := hd_bdd
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |dt r t| ≤ M ∧ |r * dr r t| ≤ M := fun r hr t ht ↦
    ⟨(hM₀ r hr t ht).1.trans (le_max_left _ _), (hM₀ r hr t ht).2.trans (le_max_left _ _)⟩
  let S := Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hfderiv_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry d) S) S :=
    (hd_smooth.fderivWithin
      (UniqueDiffOn.prod (uniqueDiffOn_Ioo 0 2) (uniqueDiffOn_Icc (by norm_num)))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
  have hdr_cont : ContinuousOn (Function.uncurry dr) S :=
    (hfderiv_cont.clm_apply continuousOn_const).congr fun p hp ↦ by
      have hfd := ((hd_smooth p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
      have hγ : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ, p.2)) (1, 0) (Set.Ioo 0 2) p.1 :=
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
      have hm : Set.MapsTo (fun ξ ↦ (ξ, p.2)) (Set.Ioo 0 2) S := fun ξ hξ ↦ ⟨hξ, hp.2⟩
      exact ((hfd.comp_hasDerivWithinAt p.1 hγ hm).hasDerivAt (isOpen_Ioo.mem_nhds hp.1)).deriv
  have hdt_cont : ContinuousOn (Function.uncurry dt) S :=
    (hfderiv_cont.clm_apply continuousOn_const).congr fun p hp ↦ by
      have hfd := ((hd_smooth p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
      have hγ : HasDerivWithinAt (fun σ : ℝ ↦ (p.1, σ)) (0, 1) (Set.Icc 0 (1 / 2)) p.2 :=
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
      have hm : Set.MapsTo (fun σ ↦ (p.1, σ)) (Set.Icc 0 (1 / 2)) S := fun σ hσ ↦ ⟨hp.1, hσ⟩
      exact (hfd.comp_hasDerivWithinAt p.2 hγ hm).derivWithin
        (uniqueDiffOn_Icc (by norm_num) p.2 hp.2)
  have hdr_init0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, dr r 0 = 0 := fun r hr ↦ by
    have hev : (fun ξ ↦ d ξ 0) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hd_init0
    simpa [dr, radialDerivR] using hev.deriv_eq
  have hE_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫ r in δ..(1 / 2), r * (dr r (1 / 2) ^ 2 + dt r (1 / 2) ^ 2) ≤
        2 * ∫ s in Set.Ioc (0 : ℝ) (1 / 2), |δ * dr δ s * dt δ s| := by
    intro δ hδ
    let F : ℝ → ℝ → ℝ := fun r t ↦ r * ((dr r t) ^ 2 + (dt r t) ^ 2)
    let E : ℝ → ℝ := fun t ↦ ∫ r in δ..(1 - t), F r t
    have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc δ 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
      have hsub : Set.Icc δ 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2) ⊆ S :=
        Set.prod_mono (fun r hr ↦ ⟨hδ.1.trans_le hr.1, hr.2.trans_lt (by norm_num)⟩) Set.Subset.rfl
      exact continuousOn_fst.mul (((hdr_cont.mono hsub).pow 2).add ((hdt_cont.mono hsub).pow 2))
    have hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) (1 / 2)) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF_cont
        ⟨le_rfl, hδ.2.le.trans (by norm_num)⟩ (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ ⟨by linarith [ht.2, hδ.2], by linarith [ht.1]⟩
    have hδm : δ ∈ Set.Ioo (0 : ℝ) 2 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    let flux : ℝ → ℝ := fun s ↦ 2 * |δ * dr δ s * dt δ s|
    have hflux_cont : ContinuousOn flux (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_const.mul ((continuousOn_const.mul (hdr_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hδm, hs⟩)).mul (hdt_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hδm, hs⟩)).abs
    let Afun : ℝ → ℝ := fun t ↦ E t - ∫ s in (0 : ℝ)..t, flux s
    have hA_cont : ContinuousOn Afun (Set.Icc (0 : ℝ) (1 / 2)) := hE_cont.sub (by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        intervalIntegral.continuousOn_primitive_interval'
          (hflux_cont.intervalIntegrable_of_Icc (by norm_num)) (by simp))
    have hA_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
        HasDerivWithinAt Afun (-(1 - t) * (dr (1 - t) t - dt (1 - t) t) ^ 2 -
          2 * δ * dr δ t * dt δ t - flux t) (interior (Set.Icc (0 : ℝ) (1 / 2))) t := by
      intro t ht; rw [interior_Icc] at ht
      have hdI := intervalIntegral.integral_hasDerivAt_right
        ((hflux_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hflux_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo (x := t) ht)
        (hflux_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact ((lightCone_energy_hasDerivAt hd_smooth hd_pde hδ.1 hδ.2 ht).sub hdI).hasDerivWithinAt
    have hA_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
        -(1 - t) * (dr (1 - t) t - dt (1 - t) t) ^ 2 - 2 * δ * dr δ t * dt δ t - flux t ≤ 0 := by
      intro t ht; rw [interior_Icc] at ht
      have h1 : 0 ≤ (1 - t) * (dr (1 - t) t - dt (1 - t) t) ^ 2 := by
        have : 0 ≤ 1 - t := by linarith [ht.2]
        positivity
      have h2 : -2 * δ * dr δ t * dt δ t ≤ flux t :=
        calc -2 * δ * dr δ t * dt δ t = 2 * (-(δ * dr δ t * dt δ t)) := by ring
          _ ≤ 2 * |δ * dr δ t * dt δ t| := by gcongr; exact neg_le_abs _
      linarith
    have hA_le := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) (1 / 2))
      hA_cont hA_deriv hA_nonpos) (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hE0 : E 0 = 0 := by
      rw [show E 0 = ∫ r in δ..1, F r 0 by simp [E],
        intervalIntegral.integral_of_le (by linarith [hδ.2]), integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_zero_of_forall_eq_zero]
      intro r hr; have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1.trans hr.1, hr.2⟩
      have hdt0 : dt r 0 = 0 := hd_initT r hr01
      simp [F, hdr_init0 r hr01, hdt0]
    have hE_le : E (1 / 2) ≤ ∫ s in (0 : ℝ)..(1 / 2), flux s := by
      have : Afun (1 / 2) ≤ Afun 0 := hA_le; simp [Afun, hE0] at this; linarith
    refine (hE_le.trans_eq ?_).trans_eq' (by dsimp [E, F]; norm_num)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← integral_const_mul]
  have hlim_flux : Tendsto (fun δ ↦ 2 * ∫ s in Set.Ioc (0 : ℝ) (1 / 2), |δ * dr δ s * dt δ s|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h : Tendsto (fun δ ↦ ∫ s in Set.Ioc (0 : ℝ) (1 / 2), |δ * dr δ s * dt δ s|)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in Set.Ioc (0 : ℝ) (1 / 2), (0 : ℝ))) by
      simpa using h.const_mul 2
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) (fun _ ↦ M * M) ?_ ?_
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      have hc : ContinuousOn (fun s ↦ |δ * dr δ s * dt δ s|) (Set.Icc 0 (1 / 2)) :=
        ((continuousOn_const.mul (hdr_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨⟨hδ.1, hδ.2.trans (by norm_num)⟩, hs⟩)).mul (hdt_cont.comp
          (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨⟨hδ.1, hδ.2.trans (by norm_num)⟩, hs⟩)).abs
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hbd := hM δ hδ s (Set.Ioc_subset_Icc_self hs)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]; exact mul_le_mul hbd.2 hbd.1 (abs_nonneg _) hM0
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsm := Set.Ioc_subset_Icc_self hs
      have hmul : Tendsto (fun δ ↦ δ * dr δ s * dt δ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa [mul_zero] using (hd_tip s hsm).norm.mul_const M)
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM δ hδ s hsm).1 (by positivity)
      simpa using hmul.abs
  intro r hr
  let g : ℝ → ℝ := fun ρ ↦ ρ * (dr ρ (1 / 2) ^ 2 + dt ρ (1 / 2) ^ 2)
  have hg_cont : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ContinuousOn g (Set.Icc δ (1 / 2)) := fun δ hδ ↦ by
    have hm : ∀ ρ ∈ Set.Icc δ (1 / 2), (ρ, (1 / 2 : ℝ)) ∈ S := fun ρ hρ ↦
      ⟨⟨hδ.1.trans_le hρ.1, hρ.2.trans_lt (by norm_num)⟩, Set.right_mem_Icc.mpr (by norm_num)⟩
    exact continuousOn_id.mul (((hdr_cont.comp (continuousOn_id.prodMk continuousOn_const) hm).pow
      2).add ((hdt_cont.comp (continuousOn_id.prodMk continuousOn_const) hm).pow 2))
  have hg_nn : ∀ ρ ∈ Set.Icc r (1 / 2), 0 ≤ g ρ :=
    fun ρ hρ ↦ mul_nonneg (hr.1.le.trans hρ.1) (by positivity)
  have hI_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ ρ in r..(1 / 2), g ρ ≤ 2 * ∫ s in Set.Ioc (0 : ℝ) (1 / 2), |δ * dr δ s * dt δ s| := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with δ hδ
    have hδ12 : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hδ.1, hδ.2.trans hr.2⟩
    have hc := hg_cont δ hδ12
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := δ) (b := r) (c := 1 / 2)
      ((hc.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc (μ := volume) hδ.2.le)
      ((hc.mono (Set.Icc_subset_Icc_left hδ.2.le)).intervalIntegrable_of_Icc
        (μ := volume) hr.2.le)).symm
    have hnn1 : 0 ≤ ∫ ρ in δ..r, g ρ := intervalIntegral.integral_nonneg hδ.2.le
      fun ρ hρ ↦ mul_nonneg (hδ.1.le.trans hρ.1) (by positivity)
    have hE := hE_bound δ hδ12
    dsimp [g] at hsplit hnn1 ⊢; linarith
  have hint0 : ∫ ρ in r..(1 / 2), g ρ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_flux hI_le)
      (intervalIntegral.integral_nonneg hr.2.le hg_nn)
  have hg0 : g r = 0 := by
    by_contra hne
    have := intervalIntegral.integral_pos (a := r) (b := 1 / 2) hr.2 (hg_cont r hr)
      (fun ρ hρ ↦ hg_nn ρ (Set.Ioc_subset_Icc_self hρ))
      ⟨r, Set.left_mem_Icc.mpr hr.2.le,
        lt_of_le_of_ne (hg_nn r (Set.left_mem_Icc.mpr hr.2.le)) (Ne.symm hne)⟩
    linarith
  have hsum0 : dr r (1 / 2) ^ 2 + dt r (1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hg0).resolve_left hr.1.ne'
  exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (dr r (1 / 2)), sq_nonneg (dt r (1 / 2))])

private theorem abelWave_sub_eq_half {ε : ℝ} {w : ℝ → ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hw_pde : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (fun τ ↦ deriv (fun σ ↦ w r σ) τ) t =
        deriv (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ w ξ t) r)
    (hw_tip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      Tendsto (fun r ↦ r * radialDerivR w r t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hw_bdd : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |radialDerivT w r t| ≤ M ∧ |r * radialDerivR w r t| ≤ M)
    (hw_init : ∀ r ∈ Set.Ioo (0 : ℝ) 1, w r 0 = abelWave ε r 0 ∧ radialDerivT w r 0 = 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), radialDerivT w r (1 / 2) = abelWaveT ε r (1 / 2) := by
  let d : ℝ → ℝ → ℝ := fun r t ↦ w r t - abelWave ε r t
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) := isOpen_Ioo.prod isOpen_Ioo
  have hw_open : ContDiffOn ℝ 2 (Function.uncurry w)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) :=
    hw_cd.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
  have hw_dt : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      DifferentiableWithinAt ℝ (fun σ ↦ w r σ) (Set.Icc 0 (1 / 2)) t := fun r hr t ht ↦ by
    have hfd := ((hw_cd (r, t) ⟨hr, ht⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hγ : HasDerivWithinAt (fun σ : ℝ ↦ (r, σ)) (0, 1) (Set.Icc 0 (1 / 2)) t :=
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun σ : ℝ ↦ (r, σ)) (Set.Icc 0 (1 / 2))
        (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := fun _ hσ ↦ ⟨hr, hσ⟩
    exact (hfd.comp_hasDerivWithinAt t hγ hmaps).differentiableWithinAt
  have hw_dr : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun ξ ↦ w ξ t) r := fun r hr t ht ↦ by
    have hfd := ((hw_cd (r, t) ⟨hr, ht⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hγ : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) (Set.Ioo 0 2) r :=
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t)).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun ξ : ℝ ↦ (ξ, t)) (Set.Ioo 0 2)
        (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := fun _ hξ ↦ ⟨hξ, ht⟩
    exact ((hfd.comp_hasDerivWithinAt r hγ hmaps).hasDerivAt
      (isOpen_Ioo.mem_nhds hr)).differentiableAt
  have hdr_sub : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      radialDerivR d r t = radialDerivR w r t - abelWaveR ε r t := fun r hr t ht ↦ by
    rw [radialDerivR, show (fun ξ ↦ d ξ t) = (fun ξ ↦ w ξ t) - (fun ξ ↦ abelWave ε ξ t) from rfl,
      deriv_sub (hw_dr r hr t ht) (hasDerivAt_abelWaveR ε r t).differentiableAt,
      (hasDerivAt_abelWaveR ε r t).deriv]; rfl
  have hdt_sub : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      radialDerivT d r t = radialDerivT w r t - abelWaveT ε r t := fun r hr t ht ↦ by
    rw [radialDerivT, show (fun σ ↦ d r σ) = (fun σ ↦ w r σ) - (fun σ ↦ abelWave ε r σ) from rfl,
      derivWithin_sub (hw_dt r hr t ht)
        (hasDerivAt_abelWaveT ε r t).differentiableAt.differentiableWithinAt,
      (hasDerivAt_abelWaveT ε r t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)]; rfl
  have hd_pde : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (fun τ ↦ deriv (fun σ ↦ d r σ) τ) t =
        deriv (fun ρ ↦ deriv (fun ξ ↦ d ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ d ξ t) r := by
    intro r hr t ht
    have hwt_ev : (fun τ ↦ deriv (fun σ ↦ d r σ) τ) =ᶠ[𝓝 t]
        fun τ ↦ deriv (fun σ ↦ w r σ) τ - abelWaveT ε r τ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      have hd := (hasDerivAt_slice2
        ((hw_open.contDiffAt (hopen.mem_nhds ⟨hr, hτ⟩)).of_le (by norm_num))).differentiableAt
      rw [show (fun σ ↦ d r σ) = (fun σ ↦ w r σ) - (fun σ ↦ abelWave ε r σ) from rfl,
        deriv_sub hd (hasDerivAt_abelWaveT ε r τ).differentiableAt,
        (hasDerivAt_abelWaveT ε r τ).deriv]
    have hwr_ev : (fun ρ ↦ deriv (fun ξ ↦ d ξ t) ρ) =ᶠ[𝓝 r]
        fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ - abelWaveR ε ρ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ
      have hd := (hasDerivAt_slice1
        ((hw_open.contDiffAt (hopen.mem_nhds ⟨hρ, ht⟩)).of_le (by norm_num))).differentiableAt
      rw [show (fun ξ ↦ d ξ t) = (fun ξ ↦ w ξ t) - (fun ξ ↦ abelWave ε ξ t) from rfl,
        deriv_sub hd (hasDerivAt_abelWaveR ε ρ t).differentiableAt,
        (hasDerivAt_abelWaveR ε ρ t).deriv]
    have hwt_diff : DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ w r σ) τ) t :=
      ((hasDerivAt_c2_partial_slice2 isOpen_Ioo isOpen_Ioo hw_open (0, 1) hr
          ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
          (hasDerivAt_slice2 ((hw_open.contDiffAt (hopen.mem_nhds ⟨hr, hτ⟩)).of_le
            (by norm_num))).deriv)).differentiableAt
    have hwr_diff : DifferentiableAt ℝ (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) r :=
      ((hasDerivAt_c2_partial_slice1 isOpen_Ioo isOpen_Ioo hw_open (1, 0) hr
          ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦
          (hasDerivAt_slice1 ((hw_open.contDiffAt (hopen.mem_nhds ⟨hρ, ht⟩)).of_le
            (by norm_num))).deriv)).differentiableAt
    have hsub_t : (fun τ ↦ deriv (fun σ ↦ w r σ) τ - abelWaveT ε r τ) =
        (fun τ ↦ deriv (fun σ ↦ w r σ) τ) - (fun τ ↦ abelWaveT ε r τ) := rfl
    have hsub_r : (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ - abelWaveR ε ρ t) =
        (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) - (fun ρ ↦ abelWaveR ε ρ t) := rfl
    rw [hwt_ev.deriv_eq, hwr_ev.deriv_eq, hwr_ev.eq_of_nhds, hsub_t, hsub_r,
      deriv_sub hwt_diff (hasDerivAt_abelWaveTT ε r t).differentiableAt,
      deriv_sub hwr_diff (hasDerivAt_abelWaveRR ε r t).differentiableAt,
      (hasDerivAt_abelWaveTT ε r t).deriv, (hasDerivAt_abelWaveRR ε r t).deriv,
      hw_pde r hr t ht, abelWave_solves_pde_aux ε hr.1.ne' t]; ring
  have hd_tip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      Tendsto (fun r ↦ r * radialDerivR d r t) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun t ht ↦ by
    have hev : (fun r ↦ r * radialDerivR d r t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun r ↦ r * radialDerivR w r t - r * abelWaveR ε r t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with r hr
      rw [hdr_sub r hr t ht]; ring
    have ha_lim : Tendsto (fun r ↦ r * abelWaveR ε r t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r * abelWaveR ε r t) :=
        continuous_id.mul ((abelWaveR_continuous ε).comp (continuous_id.prodMk continuous_const))
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hsub_lim : Tendsto (fun r ↦ r * radialDerivR w r t - r * abelWaveR ε r t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [sub_zero] using (hw_tip t ht).sub ha_lim
    exact hsub_lim.congr' hev.symm
  have hd_bdd : ∃ M' : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |radialDerivT d r t| ≤ M' ∧ |r * radialDerivR d r t| ≤ M' := by
    obtain ⟨M, hM⟩ := hw_bdd
    obtain ⟨BT, hBT⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2))).bddAbove_image
      (abelWaveT_continuous ε).norm.continuousOn
    obtain ⟨BR, hBR⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2))).bddAbove_image
      (abelWaveR_continuous ε).norm.continuousOn
    let B : ℝ := max (max BT BR) 0
    refine ⟨max M 0 + B, fun r hr t ht ↦ ?_⟩
    have hr2 : r ∈ Set.Ioo (0 : ℝ) 2 := ⟨hr.1, hr.2.trans (by norm_num)⟩
    have hBT_le : |abelWaveT ε r t| ≤ B :=
      (hBT ⟨(r, t), ⟨⟨hr.1.le, hr.2.le⟩, ht⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    have hBR_le : |abelWaveR ε r t| ≤ B :=
      (hBR ⟨(r, t), ⟨⟨hr.1.le, hr.2.le⟩, ht⟩, rfl⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨?_, ?_⟩
    · rw [hdt_sub r hr2 t ht]
      exact (abs_sub _ _).trans (add_le_add ((hM r hr t ht).1.trans (le_max_left _ _)) hBT_le)
    · rw [hdr_sub r hr2 t ht, mul_sub]
      refine (abs_sub _ _).trans (add_le_add ((hM r hr t ht).2.trans (le_max_left _ _)) ?_)
      rw [abs_mul, abs_of_pos hr.1]
      exact (mul_le_mul hr.2.le hBR_le (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hd_smooth : ContDiffOn ℝ 2 (Function.uncurry d)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
    hw_cd.sub (contDiff_abelWave ε).contDiffOn
  have huniq := lightCone_uniqueness_zero hd_smooth hd_pde
    (fun r hr ↦ by dsimp [d]; rw [(hw_init r hr).1, sub_self])
    (fun r hr ↦ by
      rw [hdt_sub r ⟨hr.1, hr.2.trans (by norm_num)⟩ 0 (Set.left_mem_Icc.mpr (by norm_num)),
        (hw_init r hr).2, abelWaveT_zero, sub_self])
    hd_tip hd_bdd
  intro r hr
  have hd0 := huniq r hr
  rw [hdt_sub r ⟨hr.1, hr.2.trans (by norm_num)⟩ (1 / 2)
    (Set.right_mem_Icc.mpr (by norm_num))] at hd0
  linarith

private theorem abelWave_eps_of_bound (B : ℝ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), max B 0 * (8 * √2 / Real.pi) < 1 / √ε := by
  let C' : ℝ := max B 0; let K : ℝ := max (C' * (8 * √2 / Real.pi)) 1
  let ε : ℝ := 1 / (16 * K ^ 2); have hK1 : 1 ≤ K := le_max_right _ _
  have hε_lt : ε < 1 / 4 := by
    have h16 : 4 < 16 * K ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsqε : √ε = 1 / (4 * K) := by
    rw [show ε = (1 / (4 * K)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨ε, ⟨by positivity, hε_lt⟩, ?_⟩
  rw [hsqε, one_div_one_div]; linarith [le_max_left (C' * (8 * √2 / Real.pi)) 1]

private theorem abelWave_is_focusing_candidate {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let u₀ : ℝ → ℝ := fun r ↦ abelWave ε r 0
    let w : ℝ → ℝ → ℝ := abelWave ε
    ContDiff ℝ 2 u₀ ∧ 0 < riemannSupNorm (deriv u₀) 0 ∧
    ContDiffOn ℝ 2 (Function.uncurry w) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (fun τ ↦ deriv (fun σ ↦ w r σ) τ) t =
        deriv (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ w ξ t) r) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Tendsto (fun r ↦ r * radialDerivR w r t) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |radialDerivT w r t| ≤ M ∧ |r * radialDerivR w r t| ≤ M) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, w r 0 = u₀ r ∧ radialDerivT w r 0 = 0) ∧
    IsSupNormBounded (fun r ↦ radialDerivR w r (1 / 2)) (fun r ↦ radialDerivT w r (1 / 2)) := by
  intro u₀ w
  refine ⟨contDiff_abelWave_zero ε, abelWave_zero_supNorm_pos hε,
    (contDiff_abelWave ε).contDiffOn, fun _ hr t _ ↦ abelWave_solves_pde ε hr.1.ne' t,
    ?_, ?_, ?_, ?_⟩
  · intro t _
    have hc : Continuous (fun r : ℝ ↦ r * abelWaveR ε r t) :=
      continuous_id.mul ((abelWaveR_continuous ε).comp (continuous_id.prodMk continuous_const))
    have hev : (fun r ↦ r * radialDerivR w r t) = fun r ↦ r * abelWaveR ε r t :=
      funext fun r ↦ by
        rw [radialDerivR]
        exact congrArg (r * ·) (hasDerivAt_abelWaveR ε r t).deriv
    rw [hev]; simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  · obtain ⟨BT, hBT⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2))).bddAbove_image
      (abelWaveT_continuous ε).norm.continuousOn
    obtain ⟨BR, hBR⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2))).bddAbove_image
      (abelWaveR_continuous ε).norm.continuousOn
    let B : ℝ := max (max BT BR) 0
    refine ⟨B, fun r hr t ht ↦ ⟨?_, ?_⟩⟩
    · rw [radialDerivT, (hasDerivAt_abelWaveT ε r t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)]
      exact (hBT ⟨(r, t), ⟨⟨hr.1.le, hr.2.le⟩, ht⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · rw [radialDerivR, (hasDerivAt_abelWaveR ε r t).deriv, abs_mul, abs_of_pos hr.1]
      have hBR_le : |abelWaveR ε r t| ≤ B := (hBR ⟨(r, t), ⟨⟨hr.1.le, hr.2.le⟩, ht⟩, rfl⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))
      exact (mul_le_mul hr.2.le hBR_le (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  · intro r _
    refine ⟨rfl, ?_⟩
    rw [radialDerivT, (hasDerivAt_abelWaveT ε r 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) 0 (Set.left_mem_Icc.mpr (by norm_num))), abelWaveT_zero]
  · exact IsSupNormBounded.of_continuousOn
      (((abelWaveR_continuous ε).comp (continuous_id.prodMk continuous_const)).continuousOn.congr
        fun r _ ↦ (hasDerivAt_abelWaveR ε r (1 / 2)).deriv)
      (((abelWaveT_continuous ε).comp (continuous_id.prodMk continuous_const)).continuousOn.congr
        fun r _ ↦ (hasDerivAt_abelWaveT ε r (1 / 2)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num) (1 / 2) (Set.right_mem_Icc.mpr (by norm_num))))

/-- Focusing amplification (`rem:focusing`): for every $C > 0$, there exists a $C^2$ initial
profile $u_0$ on $[0, 2]$ with $0 < \|(u_0', 0)\|_{\mathcal{X}} \le 8\sqrt{2}/\pi$ such that
*any* $C^2$ solution $w$ of the 2D radial wave equation $w_{tt} = w_{rr} + w_r/r$ on
$(0, 2) \times [0, 1/2]$ satisfying the tip regularity $\lim_{r \to 0^+} r w_r(r, t) = 0$,
bounded energy-flux controls on $(0, 1) \times [0, 1/2]$, matching $(u_0, 0)$ on $(0, 1)$ at
$t = 0$, and finite $\mathcal{X}$-norm at $t = 1/2$ (whether open-loop or under any boundary law)
exhibits amplification $\|Z_w(1/2)\|_{\mathcal{X}} > C\,\|(u_0', 0)\|_{\mathcal{X}}$. -/
theorem no_supNorm_estimate (C : ℝ) :
    ∃ u₀ : ℝ → ℝ, ContDiff ℝ 2 u₀ ∧
      0 < riemannSupNorm (deriv u₀) 0 ∧ riemannSupNorm (deriv u₀) 0 ≤ 8 * √2 / Real.pi ∧
      (∀ w : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 2 (Function.uncurry w) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) →
        (∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
          deriv (fun τ ↦ deriv (fun σ ↦ w r σ) τ) t =
            deriv (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ w ξ t) r) →
        (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          Tendsto (fun r ↦ r * radialDerivR w r t) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
        (∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          |radialDerivT w r t| ≤ M ∧ |r * radialDerivR w r t| ≤ M) →
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, w r 0 = u₀ r ∧ radialDerivT w r 0 = 0) →
        IsSupNormBounded (fun r ↦ radialDerivR w r (1 / 2)) (fun r ↦ radialDerivT w r (1 / 2)) →
        C * riemannSupNorm (deriv u₀) 0 <
          riemannSupNorm (fun r ↦ radialDerivR w r (1 / 2))
            (fun r ↦ radialDerivT w r (1 / 2))) := by
  obtain ⟨ε, hε, hinv_gt⟩ := abelWave_eps_of_bound C
  let u₀ : ℝ → ℝ := fun r ↦ abelWave ε r 0
  have hsup_le : riemannSupNorm (deriv u₀) 0 ≤ 8 * √2 / Real.pi := by
    rw [show deriv u₀ = fun r ↦ abelWaveR ε r 0 from
      funext fun r ↦ (hasDerivAt_abelWaveR ε r 0).deriv]
    exact riemannSupNorm_abelWave_zero_le hε
  refine ⟨u₀, contDiff_abelWave_zero ε, abelWave_zero_supNorm_pos hε, hsup_le,
    fun w hw_cd hw_pde hw_tip hw_bdd hw_init hw_sup ↦ ?_⟩
  have hw_eq := abelWave_sub_eq_half hw_cd hw_pde hw_tip hw_bdd hw_init
  obtain ⟨r, hr_gt, hr_mem⟩ :=
    (((abelWaveT_tendsto_half hε).eventually (eventually_gt_nhds hinv_gt)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hle_C : C * riemannSupNorm (deriv u₀) 0 ≤ max C 0 * (8 * √2 / Real.pi) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (riemannSupNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hsup_le (le_max_right _ _))
  calc C * riemannSupNorm (deriv u₀) 0
      ≤ max C 0 * (8 * √2 / Real.pi) := hle_C
    _ < abelWaveT ε r (1 / 2) := hr_gt
    _ = radialDerivT w r (1 / 2) := (hw_eq r hr_mem).symm
    _ ≤ |radialDerivT w r (1 / 2)| := le_abs_self _
    _ ≤ |radialDerivR w r (1 / 2)| + |radialDerivT w r (1 / 2)| :=
        le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ riemannSupNorm (fun r ↦ radialDerivR w r (1 / 2)) (fun r ↦ radialDerivT w r (1 / 2)) :=
        abs_add_le_riemannSupNorm hw_sup ⟨hr_mem.1, hr_mem.2.trans (by norm_num)⟩

/-- Focusing amplification holds unconditionally against any putative constant $c \in \mathbb{R}$,
ruling out any uniform bound $\|Z_w(1/2)\|_{\mathcal{X}} \le c\,\|Z_w(0)\|_{\mathcal{X}}$ for
open-loop or closed-loop solutions. -/
theorem no_supNorm_estimate_of_uniform_supNorm :
    ¬ ∃ c : ℝ, ∀ (u₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 u₀ →
      0 < riemannSupNorm (deriv u₀) 0 →
      ContDiffOn ℝ 2 (Function.uncurry w) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        deriv (fun τ ↦ deriv (fun σ ↦ w r σ) τ) t =
          deriv (fun ρ ↦ deriv (fun ξ ↦ w ξ t) ρ) r + (1 / r) * deriv (fun ξ ↦ w ξ t) r) →
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        Tendsto (fun r ↦ r * radialDerivR w r t) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
      (∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        |radialDerivT w r t| ≤ M ∧ |r * radialDerivR w r t| ≤ M) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, w r 0 = u₀ r ∧ radialDerivT w r 0 = 0) →
      IsSupNormBounded (fun r ↦ radialDerivR w r (1 / 2)) (fun r ↦ radialDerivT w r (1 / 2)) →
      riemannSupNorm (fun r ↦ radialDerivR w r (1 / 2)) (fun r ↦ radialDerivT w r (1 / 2)) ≤
        c * riemannSupNorm (deriv u₀) 0 := by
  rintro ⟨c, hc⟩
  obtain ⟨ε, hε, hinv_gt⟩ := abelWave_eps_of_bound c
  obtain ⟨hcd, hpos, hw_cd, hw_pde, hw_tip, hw_bdd, hw_init, hw_sup⟩ :=
    abelWave_is_focusing_candidate hε
  have hle_c := hc _ _ hcd hpos hw_cd hw_pde hw_tip hw_bdd hw_init hw_sup
  obtain ⟨r, hr_gt, hr_mem⟩ :=
    (((abelWaveT_tendsto_half hε).eventually (eventually_gt_nhds hinv_gt)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hle_u0 : riemannSupNorm (deriv fun r ↦ abelWave ε r 0) 0 ≤ 8 * √2 / Real.pi := by
    rw [show deriv (fun r ↦ abelWave ε r 0) = fun r ↦ abelWaveR ε r 0 from
      funext fun r ↦ (hasDerivAt_abelWaveR ε r 0).deriv]
    exact riemannSupNorm_abelWave_zero_le hε
  have hrt : radialDerivT (abelWave ε) r (1 / 2) = abelWaveT ε r (1 / 2) :=
    (hasDerivAt_abelWaveT ε r (1 / 2)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) (1 / 2) (Set.right_mem_Icc.mpr (by norm_num)))
  have hle_C : c * riemannSupNorm (deriv fun r ↦ abelWave ε r 0) 0 ≤
      max c 0 * (8 * √2 / Real.pi) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (riemannSupNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hle_u0 (le_max_right _ _))
  have hlt : abelWaveT ε r (1 / 2) ≤
      riemannSupNorm (fun r ↦ radialDerivR (abelWave ε) r (1 / 2))
        (fun r ↦ radialDerivT (abelWave ε) r (1 / 2)) :=
    hrt ▸ (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (abs_add_le_riemannSupNorm hw_sup ⟨hr_mem.1, hr_mem.2.trans (by norm_num)⟩))
  linarith
end Papers.arxiv_2609_14947

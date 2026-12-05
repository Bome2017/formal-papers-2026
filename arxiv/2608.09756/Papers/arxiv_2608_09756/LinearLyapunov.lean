module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Papers.arxiv_2608_09756.LinearScheme

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-Sided Almost-Sure and $p$-Moment Lyapunov Exponent Theorems for Linear Schemes

Complete formalization under standard Lean axioms of the two-sided almost-sure and $p$-moment
Lyapunov exponent bounds for linear non-autonomous Milstein schemes and autonomous continuum-limit
recovery, following Hue, Tang, and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.thm1_linear`,
  `Papers.arxiv_2608_09756.thm1_linear_of_tendsto_inv_sq`,
  `Papers.arxiv_2608_09756.linear_autonomous_continuum_limit`: two-sided almost-sure discrete
  Lyapunov exponent bounds, Cesàro-convergent inverse-square simplification, and recovery of the
  autonomous continuum Lyapunov exponent $c - \frac{\alpha^2}{2}$ as $h \to 0^+$.
* `Papers.arxiv_2608_09756.thm2_linear`: two-sided $p$-moment ($p \in (0, 1)$) discrete Lyapunov
  exponent bounds with uniform step-size constants and explicit positivity of all logarithmic
  arguments and denominators.

## Source correspondence

* `\label{Thm1}` (finite-exponent estimates), Remark after `\label{Thm1}`, and continuum-limit
  discussion: `thm1_linear`, `thm1_linear_of_tendsto_inv_sq`, `linear_autonomous_continuum_limit`.
* `\label{Thm2}` (finite-exponent estimates): `thm2_linear`.

## Formalization Notes

* Under two-sided `\eqref{lowerbound_a}` (`SatisfiesDriftBound`), `\eqref{finiteness_a}`
  (`HasFiniteDriftLyapunov`) holds automatically (`SatisfiesDriftBound.hasFiniteDriftLyapunov`), so
  the infinite-exponent clauses in `\label{Thm1}` and `\label{Thm2}` are only nontrivial once
  relaxed to one-sided `SatisfiesDriftLowerBound`; see `LinearBenchmarks.lean`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Two-Sided Almost-Sure and $p$-Moment Lyapunov Exponent Theorems -/

section MainLinearTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma abs_log_one_add_le_of_gt {m y : ℝ} (hm : 1 < m) (hy : -(m - 1) / m < y) :
    |Real.log (1 + y)| ≤ m * |y| := by
  have hm_pos : 0 < m := by linarith
  have h1y : 1 / m < 1 + y := by
    have : 1 + -(m - 1) / m = 1 / m := by field_simp [hm_pos.ne']; ring
    linarith
  have h1y_pos : 0 < 1 + y := (div_pos one_pos hm_pos).trans h1y
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hy0]
    exact (Real.log_le_sub_one_of_pos h1y_pos).trans (by nlinarith)
  · rw [abs_of_neg (Real.log_neg h1y_pos (by linarith)), abs_of_neg hy0, ← Real.log_inv]
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
    have hsub : (1 + y)⁻¹ - 1 = (-y) / (1 + y) := by field_simp [h1y_pos.ne']; ring
    have hdiv : (-y) / (1 + y) ≤ m * (-y) := (div_le_iff₀ h1y_pos).mpr (by
      have := mul_le_mul_of_nonneg_right h1y.le (by linarith : 0 ≤ -y)
      have : 1 / m * (-y) * m = -y := by field_simp [hm_pos.ne']
      nlinarith)
    linarith

private lemma tendsto_inv_gridTime_mul_const_aux {h : ℝ} (hh : 0 < h) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * c) atTop (𝓝 0) := by
  have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c / h)
  rw [mul_zero] at h0
  refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [Function.comp_apply]; rw [gridTime_def]; field_simp [hh.ne', hn_pos.ne']

/-- Convergence `(1 / gridTime h n) * c → 0` as `n → ∞` for `h > 0`. -/
theorem tendsto_inv_gridTime_mul_const {h : ℝ} (hh : 0 < h) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * c) atTop (𝓝 0) :=
  tendsto_inv_gridTime_mul_const_aux hh c

/-- Integrability of `(linearY α W h k - α ^ 2 / 2 * h) ^ (2 * q)` for `h ∈ [0, 1]`. -/
theorem integrable_linearY_sub_even_pow (hW : IsPreBrownianReal W P) (α : ℝ)
    {h : ℝ} (hh : h ∈ Set.Icc 0 1) (k q : ℕ) :
    Integrable (fun ω ↦ (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * q)) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure
  let CZ : ℝ := |α| + α ^ 2 + 1
  have hCZ_nn : 0 ≤ CZ := by dsimp only [CZ]; positivity
  have hdom := ((integrable_const (1 : ℝ)).add
    (integrable_brownianIncrement_pow hW hh.1 k (4 * q))).const_mul ((2 * CZ) ^ (2 * q))
  have hcomp : (fun ω ↦ (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * q)) =
      (fun x ↦ (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) ^ (2 * q)) ∘ brownianIncrement W h k :=
    rfl
  refine hdom.mono' (by
    rw [hcomp]; exact (by fun_prop : Measurable _).aestronglyMeasurable.comp_aemeasurable
      (hasLaw_brownianIncrement hW hh.1 k).aemeasurable) (ae_of_all _ fun ω ↦ ?_)
  let x := brownianIncrement W h k ω
  have hx_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hz_le : |linearY α W h k ω - α ^ 2 / 2 * h| ≤ CZ * (1 + x ^ 2) := by
    have h1_nn : 0 ≤ α ^ 2 / 2 * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
    have h2_nn : 0 ≤ α ^ 2 / 2 * h := mul_nonneg (by positivity) hh.1
    have htri : |α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h| ≤
        |α| * |x| + α ^ 2 / 2 * x ^ 2 + α ^ 2 / 2 * h := by
      calc |α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h|
          ≤ |α * x + α ^ 2 / 2 * x ^ 2| + |α ^ 2 / 2 * h| := abs_sub _ _
        _ ≤ |α * x| + |α ^ 2 / 2 * x ^ 2| + |α ^ 2 / 2 * h| := by
            linarith [abs_add_le (α * x) (α ^ 2 / 2 * x ^ 2)]
        _ = _ := by rw [abs_mul, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
    rw [linearY_apply]; dsimp only [CZ, x] at hx_le htri ⊢
    nlinarith [abs_nonneg α, sq_nonneg α, sq_nonneg x, hh.2]
  have h1x_pow : (1 + x ^ 2) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) * (1 + x ^ (4 * q)) := by
    let mx := max (1 : ℝ) (x ^ 2)
    have hs : 1 + x ^ 2 ≤ 2 * mx := by
      linarith [le_max_left (1 : ℝ) (x ^ 2), le_max_right 1 (x ^ 2)]
    have hx4_nn : 0 ≤ x ^ (4 * q) := by
      rw [show 4 * q = 2 * (2 * q) by omega, pow_mul]; positivity
    have hmp : mx ^ (2 * q) ≤ 1 + x ^ (4 * q) := by
      dsimp only [mx]; rcases max_choice (1 : ℝ) (x ^ 2) with h1 | h1 <;> rw [h1]
      · rw [one_pow]; linarith
      · rw [← pow_mul, show 2 * (2 * q) = 4 * q by omega]; linarith
    exact (pow_le_pow_left₀ (by positivity) hs (2 * q)).trans
      ((mul_pow 2 mx (2 * q)).trans_le (mul_le_mul_of_nonneg_left hmp (by positivity)))
  rw [Real.norm_eq_abs, Pi.add_apply, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hz_le (2 * q)).trans
    ((mul_pow CZ (1 + x ^ 2) (2 * q)).trans_le
      ((mul_le_mul_of_nonneg_left h1x_pow (pow_nonneg hCZ_nn _)).trans_eq
        (by rw [mul_pow 2 CZ]; ring)))

private lemma slln_linear_step_log (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m : ℝ} (hm : 1 < m)
    (α : ℝ) {h : ℝ} (hh₀ : h ∈ Set.Ioo 0 (min h₀ 1))
    (hh_step : α ^ 2 * h < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) :
    (∀ k : ℕ, Integrable (fun ω ↦
        Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) -
          2 * Real.log (1 + driftIncrement a h k)) P) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (1 / (2 * gridTime h n)) * (∑ k ∈ Finset.range n,
        (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) -
          2 * Real.log (1 + driftIncrement a h k))) -
      (1 / (2 * gridTime h n)) * (∑ k ∈ Finset.range n,
        ∫ ω', (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω') -
          2 * Real.log (1 + driftIncrement a h k)) ∂P)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  have ha_iff := ha; rw [satisfiesDriftLowerBound_iff] at ha_iff; obtain ⟨_, _, hγ, hinc⟩ := ha_iff
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh₀.1, (lt_min_iff.mp hh₀.2).1⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh₀.1.le, (lt_min_iff.mp hh₀.2).2.le⟩
  let 𝒢 := gridFiltration ℱ h hh₀.1.le
  let g : ℕ → ℝ → ℝ := fun k x ↦
    let z := α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h; let A := 1 + driftIncrement a h k
    Real.log (A ^ 2 + (2 * A * z + z ^ 2)) - 2 * Real.log A
  let U : ℕ → Ω → ℝ := fun k ω ↦ g k (brownianIncrement W h k ω)
  have hU_eq : ∀ k ω, U k ω = Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) -
      2 * Real.log (1 + driftIncrement a h k) := fun _ _ ↦ rfl
  have hg_meas : ∀ k, Measurable (g k) := fun _ ↦ by fun_prop
  let K₁ := 2 * m / (1 + γ_low); let K₂ := m / (1 + γ_low) ^ 2
  have hU_bdd : ∀ k ω, |U k ω| ≤ K₁ * |linearY α W h k ω - α ^ 2 / 2 * h| +
      K₂ * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 := fun k ω ↦ by
    let A := 1 + driftIncrement a h k
    have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
    have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
    have hcut := linearN_gt_neg_cutoff (W := W) ha hm α hh_h₀ hh_step k ω
    have hy_gt : -(m - 1) / m < linearN a α W h k ω / A ^ 2 :=
      (lt_div_iff₀ (sq_pos_of_pos hA_pos)).mpr hcut
    have hlog_eq : U k ω = Real.log (1 + linearN a α W h k ω / A ^ 2) := by
      rw [hU_eq]; dsimp only [A]
      have hpos : 0 < A ^ 2 + linearN a α W h k ω := by
        have hm_pos : 0 < m := by linarith
        rw [neg_div] at hcut
        have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm_pos.ne']; ring
        linarith [div_pos (sq_pos_of_pos hA_pos) hm_pos]
      have hdiv : A ^ 2 * (1 + linearN a α W h k ω / A ^ 2) = A ^ 2 + linearN a α W h k ω := by
        field_simp [hA_pos.ne']
      rw [← hdiv, Real.log_mul (sq_pos_of_pos hA_pos).ne'
        (fun h0 ↦ hpos.ne' (by rw [← hdiv, h0, mul_zero])), Real.log_pow, Nat.cast_ofNat]; ring
    rw [hlog_eq]
    let z := linearY α W h k ω - α ^ 2 / 2 * h
    have hz_bdd : |linearN a α W h k ω / A ^ 2| ≤
        2 / (1 + γ_low) * |z| + 1 / (1 + γ_low) ^ 2 * z ^ 2 := by
      have hN_div : linearN a α W h k ω / A ^ 2 = 2 / A * z + 1 / A ^ 2 * z ^ 2 := by
        rw [linearN_apply]; dsimp only [z, A]; field_simp [hA_pos.ne']
      rw [hN_div]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hA_pos),
        abs_of_pos (div_pos one_pos (sq_pos_of_pos hA_pos)), abs_of_nonneg (sq_nonneg z)]
      have h1 : 2 / A ≤ 2 / (1 + γ_low) := div_le_div_of_nonneg_left zero_le_two hγ1_pos hA_ge
      have h2 : 1 / A ^ 2 ≤ 1 / (1 + γ_low) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hγ1_pos) (pow_le_pow_left₀ hγ1_pos.le hA_ge 2)
      linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg z),
        mul_le_mul_of_nonneg_right h2 (sq_nonneg z)]
    exact ((abs_log_one_add_le_of_gt hm hy_gt).trans (mul_le_mul_of_nonneg_left hz_bdd
      (by linarith))).trans_eq (by dsimp only [K₁, K₂, z]; ring)
  have hU_sq : ∀ k ω, (U k ω) ^ 2 ≤ 2 * K₁ ^ 2 * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 +
      2 * K₂ ^ 2 * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 4 := fun k ω ↦ by
    have hsq1 : (U k ω) ^ 2 ≤ (K₁ * |linearY α W h k ω - α ^ 2 / 2 * h| +
        K₂ * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bdd k ω) 2
    set u := K₁ * |linearY α W h k ω - α ^ 2 / 2 * h|
    set v := K₂ * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2
    have hu2 : 2 * u ^ 2 = 2 * K₁ ^ 2 * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 := by
      dsimp only [u]; rw [mul_pow, sq_abs]; ring
    have hv2 : 2 * v ^ 2 = 2 * K₂ ^ 2 * (linearY α W h k ω - α ^ 2 / 2 * h) ^ 4 := by
      dsimp only [v]; ring
    nlinarith [sq_nonneg (u - v)]
  have hU_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (U k) := fun k ↦
    (hg_meas k).stronglyMeasurable.comp_measurable
      (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh₀.1.le k).1.measurable
  have hU_indep : ∀ k, Indep (MeasurableSpace.comap (U k) inferInstance) (𝒢 k) P := fun k ↦
    indep_of_indep_of_le_left
      (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh₀.1.le k).2
      (by change MeasurableSpace.comap (g k ∘ brownianIncrement W h k) _ ≤ _
          rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono (hg_meas k).comap_le)
  have hU_memLp : ∀ k, MemLp (U k) 2 P ∧ ∫ ω, (U k ω) ^ 2 ∂P ≤
      2 * K₁ ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2) +
        2 * K₂ ^ 2 * (linearCenteredMomentBound α 4 * h ^ 2) := fun k ↦ by
    have hsm : AEStronglyMeasurable (U k) P := (hg_meas k).aestronglyMeasurable.comp_aemeasurable
      (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh₀.1.le k).aemeasurable
    have hd1 := (integrable_linearY_sub_even_pow hW.toIsPreBrownianReal α hh_Icc k 1).const_mul
      (2 * K₁ ^ 2)
    have hd2 := (integrable_linearY_sub_even_pow hW.toIsPreBrownianReal α hh_Icc k 2).const_mul
      (2 * K₂ ^ 2)
    have hint_sq : Integrable (fun ω ↦ (U k ω) ^ 2) P :=
      (hd1.add hd2).mono' (hsm.pow 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hU_sq k ω)
    refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hint_sq, ?_⟩
    refine (integral_mono hint_sq (hd1.add hd2) (hU_sq k)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hd1 hd2, integral_const_mul, integral_const_mul,
      show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl,
      integral_linearY_sub_pow_two hW.toIsPreBrownianReal α hh₀.1.le k,
      integral_linearY_sub_pow hW.toIsPreBrownianReal α hh₀.1.le k 4]
    have hb4 := (le_abs_self _).trans (abs_linearCenteredMoment_le α hh_Icc (by omega : 3 ≤ 4))
    linarith [mul_le_mul_of_nonneg_left hb4 (by positivity : 0 ≤ 2 * K₂ ^ 2)]
  refine ⟨fun k ↦ (hU_memLp k).1.integrable one_le_two, ?_⟩
  have hslln := ae_tendsto_gridTime_inv_sum_sub_integral_zero hh₀.1 𝒢 hU_meas hU_indep
    (fun k ↦ (hU_memLp k).1) ⟨_, fun k ↦ (hU_memLp k).2⟩
  refine hslln.mono fun ω hω ↦ ?_
  have hmul := hω.const_mul (1 / 2 : ℝ); rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  simp_rw [hU_eq]; simp only [one_div, mul_inv_rev]; ring

/-- Existence of `m > 1` and step threshold `0 < h_star ≤ min h₀ 1` ensuring deterministic
cutoff positivity of the linear Milstein step factor. -/
theorem step_threshold_exists {h₀ γ_low : ℝ} (hh₀ : 0 < h₀) (hγ : -(1 / 2 : ℝ) < γ_low)
    (α : ℝ) :
    ∃ m > 1, ∃ h_star ∈ Set.Ioo (0 : ℝ) 1,
      h_star ≤ min h₀ 1 ∧
      ∀ h ∈ Set.Ioo 0 h_star,
        h ∈ Set.Ioo 0 (min h₀ 1) ∧
        α ^ 2 * h < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1 := by
  obtain ⟨m, hm, hnum, _⟩ := exists_m_gt_one_linearStepThreshold hγ
  let h_star := min (min h₀ (1 / 2 : ℝ))
    ((2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) / (α ^ 2 + 1))
  have hh_star_pos : 0 < h_star := by dsimp only [h_star]; positivity
  have hh_star_lt1 : h_star < 1 :=
    (min_le_left _ _).trans_lt ((min_le_right h₀ (1 / 2)).trans_lt (by norm_num))
  have hh_star_le : h_star ≤ min h₀ 1 :=
    (min_le_left _ _).trans (min_le_min_left h₀ (by norm_num))
  refine ⟨m, hm, h_star, ⟨hh_star_pos, hh_star_lt1⟩, hh_star_le, fun h hh ↦ ?_⟩
  refine ⟨⟨hh.1, hh.2.trans_le hh_star_le⟩, ?_⟩
  have hlt : h < (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) / (α ^ 2 + 1) :=
    hh.2.trans_le (min_le_right _ _)
  have hmul := (lt_div_iff₀ (by positivity : 0 < α ^ 2 + 1)).mp hlt
  nlinarith [hh.1]

/-- Core almost-sure discrete Lyapunov squeeze before splitting $\limsup$ and $\liminf$ of the
inverse-square drift sequence $S_n = \frac{1}{n} \sum_{k=0}^{n-1} \frac{1}{(1 + \Delta A_k)^2}$. -/
private theorem thm1_linear_core (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∃ C_up ≥ (0 : ℝ), ∃ C_low ≥ (0 : ℝ),
      h_star ≤ min h₀ 1 ∧
      ∀ h ∈ Set.Ioo 0 h_star, ∀ᵐ ω ∂P,
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop ≤
          erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) -
              (α ^ 2 / 2) * ((1 / (n : ℝ)) *
                ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2)) atTop +
            ((C_up * h : ℝ) : EReal) ∧
        erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) -
              (α ^ 2 / 2) * ((1 / (n : ℝ)) *
                ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2)) atTop -
            ((C_low * Real.sqrt h : ℝ) : EReal) ≤
          erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop := by
  have ha_iff := ha; rw [satisfiesDriftBound_iff] at ha_iff
  obtain ⟨hloc, hh₀_pos, hγ_gt, hinc⟩ := ha_iff
  have ha_low : SatisfiesDriftLowerBound a h₀ γ_low :=
    satisfiesDriftLowerBound_iff.mpr ⟨hloc, hh₀_pos, hγ_gt, fun h hh k ↦ (hinc h hh k).1⟩
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  obtain ⟨m, hm, h_star, hh_star_Ioo, hh_star_le, hh_step_all⟩ :=
    step_threshold_exists hh₀_pos hγ_gt α
  obtain ⟨CN2, hCN2_nn, hbN2⟩ := abs_integral_linearN_sq_sub_le hW.toIsPreBrownianReal ha α
  obtain ⟨CN3, hCN3_nn, hbN3⟩ := abs_integral_linearN_cube_le hW.toIsPreBrownianReal ha α
  obtain ⟨Cxi, hCxi_nn, hbxi⟩ := abs_integral_xiRemainder_linearN_le hW.toIsPreBrownianReal
    ha_low hm α
  have hCN2_0 : 0 ≤ CN2 := hCN2_nn; have hCN3_0 : 0 ≤ CN3 := hCN3_nn
  have hCxi_0 : 0 ≤ Cxi := hCxi_nn
  let C_up : ℝ := (1 / 2 : ℝ) * (α ^ 4 / (2 * (1 + γ_low) ^ 2) + CN2 / (2 * (1 + γ_low) ^ 4) +
    CN3 / (3 * (1 + γ_low) ^ 6))
  have hCup_0 : 0 ≤ C_up := by dsimp only [C_up]; positivity
  let C_low : ℝ := C_up + Cxi / (2 * (1 + γ_low) ^ 3)
  have hClow_0 : 0 ≤ C_low := by dsimp only [C_low]; positivity
  refine ⟨h_star, hh_star_Ioo, C_up, hCup_0, C_low, hClow_0, hh_star_le, fun h hh ↦ ?_⟩
  obtain ⟨hh_min, hh_step⟩ := hh_step_all h hh
  have hh_pos : 0 < h := hh.1
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh_min.2).1⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh_min.2).2.le⟩
  obtain ⟨hint_U, hslln⟩ := slln_linear_step_log hW ha_low hm α hh_min hh_step
  have hEU_bounds : ∀ k : ℕ,
      let A := 1 + driftIncrement a h k
      let eu := ∫ ω, (Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A) ∂P
      eu / (2 * h) ≤ -(α ^ 2 / 2) * (1 / A ^ 2) + C_up * h ∧
      -(α ^ 2 / 2) * (1 / A ^ 2) - C_low * Real.sqrt h ≤ eu / (2 * h) := fun k ↦ by
    dsimp only; let A := 1 + driftIncrement a h k
    have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(hinc h hh_h₀ k).1]
    have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
    have hN1 := (integrable_linearN_pow hW.toIsPreBrownianReal a α hh.1.le k 1).congr
      (ae_of_all _ fun _ ↦ pow_one _)
    have hN2 := integrable_linearN_pow hW.toIsPreBrownianReal a α hh.1.le k 2
    have hN3 := integrable_linearN_pow hW.toIsPreBrownianReal a α hh.1.le k 3
    have hint_q : Integrable (fun ω ↦
        linearN a α W h k ω / A ^ 2 - (linearN a α W h k ω) ^ 2 / (2 * A ^ 4)) P :=
      (hN1.div_const (A ^ 2)).sub (hN2.div_const (2 * A ^ 4))
    have hint_c : Integrable (fun ω ↦ (linearN a α W h k ω) ^ 3 / (3 * A ^ 6)) P :=
      hN3.div_const (3 * A ^ 6)
    obtain ⟨hb_xi_abs, _, hint_xi⟩ := hbxi h hh_min k
    have hint_xi' : Integrable (fun ω ↦ xiRemainder m (A ^ 2) (linearN a α W h k ω)) P := hint_xi
    let R₂ := (∫ ω, (linearN a α W h k ω) ^ 2 ∂P) -
      4 * A ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2)
    have hR₂_abs : |R₂| ≤ CN2 * h ^ 2 := hbN2 h hh_min k
    have hN3_abs : |∫ ω, (linearN a α W h k ω) ^ 3 ∂P| ≤ CN3 * h ^ 2 := hbN3 h hh_min k
    have hInt_q : ∫ ω, (linearN a α W h k ω / A ^ 2 -
        (linearN a α W h k ω) ^ 2 / (2 * A ^ 4)) ∂P =
        -(α ^ 2 * h) / A ^ 2 - (α ^ 4 * h ^ 2 / (2 * A ^ 2)) - (R₂ / (2 * A ^ 4)) := by
      have hsq_eq : ∫ ω, (linearN a α W h k ω) ^ 2 ∂P =
          4 * A ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2) + R₂ := by dsimp only [R₂]; ring
      rw [integral_sub (hN1.div_const _) (hN2.div_const _), integral_div, integral_div,
        integral_linearN hW.toIsPreBrownianReal a α hh.1.le k, hsq_eq]
      field_simp [hA_pos.ne']; ring
    have hpw_up : ∀ ω, Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A ≤
        (linearN a α W h k ω / A ^ 2 - (linearN a α W h k ω) ^ 2 / (2 * A ^ 4)) +
          (linearN a α W h k ω) ^ 3 / (3 * A ^ 6) := fun ω ↦ by
      have hcut := linearN_gt_neg_cutoff (W := W) ha_low hm α hh_h₀ hh_step k ω
      have hm_pos : 0 < m := by linarith
      rw [neg_div] at hcut
      have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm_pos.ne']; ring
      have hgt : -A ^ 2 < linearN a α W h k ω := by
        dsimp only [A] at hid hA_pos ⊢; linarith [div_pos (sq_pos_of_pos hA_pos) hm_pos]
      linarith [log_sq_add_le hA_pos hgt]
    have hpw_low : ∀ ω, (linearN a α W h k ω / A ^ 2 - (linearN a α W h k ω) ^ 2 / (2 * A ^ 4)) +
        xiRemainder m (A ^ 2) (linearN a α W h k ω) ≤
        Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A := fun ω ↦ by
      have hcut := linearN_gt_neg_cutoff (W := W) ha_low hm α hh_h₀ hh_step k ω
      linarith [log_sq_add_ge_xiRemainder hA_pos hm hcut]
    have ht1 : α ^ 4 * h ^ 2 / (2 * A ^ 2) ≤ α ^ 4 / (2 * (1 + γ_low) ^ 2) * h ^ 2 :=
      (div_le_div₀ (by positivity) le_rfl (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge 2) zero_le_two)).trans_eq
        (by ring)
    have ht2 : |R₂ / (2 * A ^ 4)| ≤ CN2 / (2 * (1 + γ_low) ^ 4) * h ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * A ^ 4)]
      exact (div_le_div₀ (by positivity) hR₂_abs (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge 4) zero_le_two)).trans_eq
        (by ring)
    have ht3 : |(∫ ω, (linearN a α W h k ω) ^ 3 ∂P) / (3 * A ^ 6)| ≤
        CN3 / (3 * (1 + γ_low) ^ 6) * h ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * A ^ 6)]
      exact (div_le_div₀ (by positivity) hN3_abs (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge 6) (by norm_num))).trans_eq
        (by ring)
    have hint_Uk : Integrable (fun ω ↦ Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A) P :=
      hint_U k
    refine ⟨?_, ?_⟩
    · have hmono := integral_mono hint_Uk (hint_q.add hint_c) hpw_up
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_q hint_c, hInt_q, integral_div] at hmono
      have hup : ∫ ω, (Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A) ∂P ≤
          -(α ^ 2 * h) / A ^ 2 + 2 * C_up * h ^ 2 := by
        have : 0 ≤ α ^ 4 * h ^ 2 / (2 * A ^ 2) := by positivity
        have : 0 ≤ α ^ 4 / (2 * (1 + γ_low) ^ 2) * h ^ 2 := by positivity
        dsimp only [C_up]; linarith [(abs_le.mp ht2).1, (abs_le.mp ht3).2]
      refine (div_le_div_of_nonneg_right hup (by positivity)).trans_eq ?_
      dsimp only [A] at hA_pos ⊢; field_simp [hh_pos.ne', hA_pos.ne']
    · have hmono := integral_mono (hint_q.add hint_xi') hint_Uk hpw_low
      simp only [Pi.add_apply] at hmono; rw [integral_add hint_q hint_xi', hInt_q] at hmono
      have hxi_low : -(Cxi / (1 + γ_low) ^ 3 * h ^ (3 / 2 : ℝ)) ≤
          ∫ ω, xiRemainder m (A ^ 2) (linearN a α W h k ω) ∂P := by
        have h1 := (abs_le.mp hb_xi_abs).1
        have hd := div_le_div_of_nonneg_left hCxi_0 (pow_pos hγ1_pos 3)
          (pow_le_pow_left₀ hγ1_pos.le hA_ge 3)
        have h2 : Cxi * h ^ (3 / 2 : ℝ) / A ^ 3 ≤ Cxi / (1 + γ_low) ^ 3 * h ^ (3 / 2 : ℝ) :=
          (div_mul_eq_mul_div _ _ _).symm.trans_le
            ((mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hh.1.le _)).trans_eq (by ring))
        dsimp only [A] at h1 ⊢; linarith
      have hh_sq_le : h ^ 2 ≤ h * Real.sqrt h := by
        have hle := (Real.le_sqrt hh.1.le hh.1.le).mpr
          (by rw [sq]; exact mul_le_of_le_one_right hh.1.le hh_Icc.2)
        nlinarith [hh.1]
      have hh_32 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh.1.le (by norm_num)]; norm_num
      rw [hh_32] at hxi_low
      have hcu := mul_le_mul_of_nonneg_left hh_sq_le (by positivity : 0 ≤ 2 * C_up)
      have hlow_num : -(α ^ 2 * h) / A ^ 2 - 2 * C_low * (h * Real.sqrt h) ≤
          ∫ ω, (Real.log (A ^ 2 + linearN a α W h k ω) - 2 * Real.log A) ∂P := by
        have hrem_low : -(2 * C_up * h ^ 2) ≤
            -(α ^ 4 * h ^ 2 / (2 * A ^ 2)) - (R₂ / (2 * A ^ 4)) := by
          dsimp only [C_up]
          linarith [ht1, (abs_le.mp ht2).2,
            show 0 ≤ CN3 / (3 * (1 + γ_low) ^ 6) * h ^ 2 by positivity]
        have hcl_eq : 2 * C_low * (h * Real.sqrt h) =
            2 * C_up * (h * Real.sqrt h) + Cxi / (1 + γ_low) ^ 3 * (h * Real.sqrt h) := by
          dsimp only [C_low]; field_simp [hγ1_pos.ne']
        linarith
      have halg : -(α ^ 2 / 2) * (1 / (1 + driftIncrement a h k) ^ 2) - C_low * Real.sqrt h =
          (-(α ^ 2 * h) / A ^ 2 - 2 * C_low * (h * Real.sqrt h)) / (2 * h) := by
        dsimp only [A] at hA_pos ⊢; field_simp [hh_pos.ne', hA_pos.ne']
      exact halg.trans_le (div_le_div_of_nonneg_right hlow_num (by positivity))
  refine hslln.mono fun ω hω ↦ ?_
  let detSeq : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) +
      (1 / (2 * gridTime h n)) * ∑ k ∈ Finset.range n,
        ∫ ω', (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω') -
          2 * Real.log (1 + driftIncrement a h k)) ∂P
  let noiseSeq : ℕ → ℝ := fun n ↦
    (1 / gridTime h n) * Real.log |x₀| +
      ((1 / (2 * gridTime h n)) * (∑ k ∈ Finset.range n,
        (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) -
          2 * Real.log (1 + driftIncrement a h k))) -
      (1 / (2 * gridTime h n)) * ∑ k ∈ Finset.range n,
        ∫ ω', (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω') -
          2 * Real.log (1 + driftIncrement a h k)) ∂P)
  have hnoise_zero : Tendsto noiseSeq atTop (𝓝 0) := by
    simpa [noiseSeq] using (tendsto_inv_gridTime_mul_const hh.1 (Real.log |x₀|)).add hω
  have hgrid_eq : (fun n : ℕ ↦ (1 / gridTime h n) * Real.log |linearMilsteinGrid a α x₀ W h n ω|)
      =ᶠ[atTop] fun n ↦ detSeq n + noiseSeq n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : ∀ k < n, 0 < (1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω := fun k _ ↦
      (linearStepFactor_sq_pos_and_grid_ne_zero ha_low hm α hx₀ hh_h₀ hh_step n k ω).1
    rw [log_abs_linearMilsteinGrid hx₀ W hh.1 hn hpos]
    have hlog_abs : ∀ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h =
        Real.log (1 + driftIncrement a h k) / h := fun k _ ↦ by
      rw [abs_of_pos (by linarith [(hinc h hh_h₀ k).1])]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [detSeq, noiseSeq]
    rw [Finset.sum_congr rfl hlog_abs, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      gridTime_def]
    field_simp [hh.1.ne', hn_pos.ne']; ring
  let mainSeq : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) -
      (α ^ 2 / 2) * ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2)
  have hdet_bounds : ∀ᶠ n : ℕ in atTop,
      mainSeq n - C_low * Real.sqrt h ≤ detSeq n ∧ detSeq n ≤ mainSeq n + C_up * h := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heu_rw : (1 / (2 * gridTime h n)) * (∑ k ∈ Finset.range n,
        ∫ ω', (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω') -
          2 * Real.log (1 + driftIncrement a h k)) ∂P) =
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
          (∫ ω', (Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω') -
            2 * Real.log (1 + driftIncrement a h k)) ∂P) / (2 * h) := by
      rw [← Finset.sum_div, gridTime_def]; field_simp [hh.1.ne', hn_pos.ne']
    have hup_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hEU_bounds k).1
    have hlow_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hEU_bounds k).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hup_sum
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hlow_sum
    have hup_mul := mul_le_mul_of_nonneg_left hup_sum (by positivity : 0 ≤ 1 / (n : ℝ))
    have hlow_mul := mul_le_mul_of_nonneg_left hlow_sum (by positivity : 0 ≤ 1 / (n : ℝ))
    dsimp only [detSeq, mainSeq]; rw [heu_rw]
    have hc1 : (1 / (n : ℝ)) * (-(α ^ 2 / 2) * ∑ x ∈ Finset.range n,
        1 / (1 + driftIncrement a h x) ^ 2 + (n : ℝ) * (C_up * h)) =
        -(α ^ 2 / 2) * ((1 / (n : ℝ)) * ∑ x ∈ Finset.range n,
          1 / (1 + driftIncrement a h x) ^ 2) + C_up * h := by field_simp [hn_pos.ne']
    have hc2 : (1 / (n : ℝ)) * (-(α ^ 2 / 2) * ∑ x ∈ Finset.range n,
        1 / (1 + driftIncrement a h x) ^ 2 - (n : ℝ) * (C_low * Real.sqrt h)) =
        -(α ^ 2 / 2) * ((1 / (n : ℝ)) * ∑ x ∈ Finset.range n,
          1 / (1 + driftIncrement a h x) ^ 2) - C_low * Real.sqrt h := by field_simp [hn_pos.ne']
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [erealLimsup_congr hgrid_eq, erealLimsup_add_tendsto_zero hnoise_zero]
    exact (erealLimsup_mono (hdet_bounds.mono fun _ h ↦ h.2)).trans_eq
      (erealLimsup_add_const mainSeq (C_up * h) atTop)
  · rw [erealLiminf_congr hgrid_eq, erealLiminf_add_tendsto_zero hnoise_zero]
    have hsub_eq : (fun n ↦ mainSeq n - C_low * Real.sqrt h) =
        fun n ↦ mainSeq n + -(C_low * Real.sqrt h) := funext fun _ ↦ sub_eq_add_neg _ _
    have hli := erealLiminf_mono (hdet_bounds.mono fun _ h ↦ h.1)
    rw [hsub_eq, erealLiminf_add_const, EReal.coe_neg, ← sub_eq_add_neg] at hli
    exact hli

/-- Two-sided almost-sure discrete Lyapunov exponent estimates for the linear non-autonomous
Milstein scheme under `SatisfiesDriftBound`. -/
theorem thm1_linear (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∃ C_up ≥ (0 : ℝ), ∃ C_low ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioo 0 h_star, ∀ᵐ ω ∂P,
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop ≤
          erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) atTop +
            ((α ^ 2 / 2 : ℝ) : EReal) * erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
            ((α ^ 2 : ℝ) : EReal) * erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop +
            ((C_up * h : ℝ) : EReal) ∧
        erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) atTop +
            ((α ^ 2 / 2 : ℝ) : EReal) * erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
            ((α ^ 2 : ℝ) : EReal) * erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
            ((C_low * Real.sqrt h : ℝ) : EReal) ≤
          erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop := by
  obtain ⟨h_star, hh_star, C_up, hCup, C_low, hClow, hh_star_le, hcore⟩ :=
    thm1_linear_core hW ha α hx₀
  have ha_iff := ha; rw [satisfiesDriftBound_iff] at ha_iff; obtain ⟨_, _, hγ_gt, hinc⟩ := ha_iff
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  refine ⟨h_star, hh_star, C_up, hCup, C_low, hClow, fun h hh ↦ ?_⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (hh.2.trans_le hh_star_le).trans_le (min_le_left _ _)⟩
  have hces_bdd : ∀ {u : ℕ → ℝ} {a₀ b₀ : ℝ}, (∀ k, a₀ ≤ u k ∧ u k ≤ b₀) →
      ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k ∧
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k ≤ B := fun {u a₀ b₀} hu ↦ by
    refine ⟨a₀, b₀, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
      (hu k).1) (by positivity : 0 ≤ 1 / (n : ℝ))
    have hs2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
      (hu k).2) (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hn_pos.ne', one_mul] at hs1 hs2
    exact ⟨hs1, hs2⟩
  let Lseq : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h
  let Sseq : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2
  let aSseq : ℕ → ℝ := fun n ↦ (α ^ 2 / 2) * Sseq n
  have hL_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ Lseq n ∧ Lseq n ≤ B :=
    hces_bdd (u := fun k ↦ Real.log |1 + driftIncrement a h k| / h)
      (a₀ := Real.log (1 + γ_low) / h) (b₀ := Real.log (1 + max γ_low γ_high) / h) fun k ↦ by
      have hAk : 0 < 1 + driftIncrement a h k := by linarith [(hinc h hh_h₀ k).1]
      rw [abs_of_pos hAk]
      exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hγ1_pos (by linarith [(hinc h hh_h₀ k).1]))
          hh.1.le, div_le_div_of_nonneg_right (Real.log_le_log hAk
          (by linarith [(hinc h hh_h₀ k).2, le_max_right γ_low γ_high])) hh.1.le⟩
  have hS_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ Sseq n ∧ Sseq n ≤ B :=
    hces_bdd (u := fun k ↦ 1 / (1 + driftIncrement a h k) ^ 2) (a₀ := 0)
      (b₀ := 1 / (1 + γ_low) ^ 2) fun k ↦
      ⟨by positivity, one_div_le_one_div_of_le (sq_pos_of_pos hγ1_pos)
        (pow_le_pow_left₀ hγ1_pos.le (by linarith [(hinc h hh_h₀ k).1]) 2)⟩
  have hm_bdd : ∀ {c : ℝ} {v : ℕ → ℝ}, 0 ≤ c →
      (∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ v n ∧ v n ≤ B) →
      ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ c * v n ∧ c * v n ≤ B := fun {c v} hc ⟨A, B, hAB⟩ ↦
    ⟨c * A, c * B, hAB.mono fun _ h ↦
      ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩⟩
  have haS_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ aSseq n ∧ aSseq n ≤ B :=
    hm_bdd (c := α ^ 2 / 2) (by positivity) hS_bdd
  have hDiff_bdd : ∃ A B : ℝ, ∀ᶠ n in atTop, A ≤ (Lseq - aSseq) n ∧ (Lseq - aSseq) n ≤ B := by
    obtain ⟨AL, BL, hL⟩ := hL_bdd; obtain ⟨AS, BS, hS⟩ := haS_bdd
    exact ⟨AL - BS, BL - AS, (hL.and hS).mono fun _ ⟨h1, h2⟩ ↦ by
      simp only [Pi.sub_apply]; exact ⟨by linarith, by linarith⟩⟩
  have hS_le : Filter.liminf Sseq atTop ≤ Filter.limsup Sseq atTop := by
    have := erealLiminf_le_erealLimsup Sseq atTop
    rwa [erealLiminf_eq_coe_liminf hS_bdd, erealLimsup_eq_coe_limsup hS_bdd,
      EReal.coe_le_coe_iff] at this
  have hls_mul_le : ∀ {c : ℝ} {v : ℕ → ℝ}, 0 < c →
      (∃ A B : ℝ, ∀ᶠ n in atTop, A ≤ v n ∧ v n ≤ B) →
      Filter.limsup (fun n ↦ c * v n) atTop ≤ c * Filter.limsup v atTop := fun {c v} hc hv ↦
    le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_bdd (hm_bdd hc.le hv))
      ((Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hε hc))
        (isBoundedUnder_le_of_eventually_bdd hv)).mono fun _ hn ↦ by
        have hm := mul_lt_mul_of_pos_left hn hc
        have : c * (Filter.limsup v atTop + ε / c) = c * Filter.limsup v atTop + ε := by
          field_simp [hc.ne']
        linarith)
  have haS_ls : ∀ {v : ℕ → ℝ} (hv : ∃ A B : ℝ, ∀ᶠ n in atTop, A ≤ v n ∧ v n ≤ B),
      Filter.limsup (fun n ↦ (α ^ 2 / 2) * v n) atTop = (α ^ 2 / 2) * Filter.limsup v atTop := by
    intro v hv; rcases eq_or_ne α 0 with rfl | hα
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
      have hc := erealLimsup_const (0 : ℝ) (atTop : Filter ℕ)
      rwa [erealLimsup_eq_coe_limsup ⟨0, 0, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
        EReal.coe_eq_coe_iff] at hc
    · have hc : 0 < α ^ 2 / 2 := by positivity
      apply le_antisymm (hls_mul_le hc hv)
      have hinv := hls_mul_le (inv_pos.mpr hc) (hm_bdd hc.le hv)
      simp only [inv_mul_cancel_left₀ hc.ne'] at hinv
      exact (le_inv_mul_iff₀ hc).mp hinv
  have haS_li : Filter.liminf aSseq atTop = (α ^ 2 / 2) * Filter.liminf Sseq atTop := by
    have hnegS : ∃ A B : ℝ, ∀ᶠ n in atTop, A ≤ -Sseq n ∧ -Sseq n ≤ B :=
      let ⟨A, B, hAB⟩ := hS_bdd; ⟨-B, -A, hAB.mono fun _ h ↦ ⟨by linarith, by linarith⟩⟩
    have hneg_aS : ∃ A B : ℝ, ∀ᶠ n in atTop, A ≤ -aSseq n ∧ -aSseq n ≤ B :=
      let ⟨A, B, hAB⟩ := haS_bdd; ⟨-B, -A, hAB.mono fun _ h ↦ ⟨by linarith, by linarith⟩⟩
    have h1 : Filter.liminf aSseq atTop = -Filter.limsup (fun n ↦ -aSseq n) atTop := by
      rw [← EReal.coe_eq_coe_iff, ← erealLiminf_eq_coe_liminf haS_bdd, EReal.coe_neg,
        ← erealLimsup_eq_coe_limsup hneg_aS, erealLiminf_eq_neg_erealLimsup_neg]
    have h2 : Filter.liminf Sseq atTop = -Filter.limsup (fun n ↦ -Sseq n) atTop := by
      rw [← EReal.coe_eq_coe_iff, ← erealLiminf_eq_coe_liminf hS_bdd, EReal.coe_neg,
        ← erealLimsup_eq_coe_limsup hnegS, erealLiminf_eq_neg_erealLimsup_neg]
    rw [h1, h2, show (fun n ↦ -aSseq n) = fun n ↦ (α ^ 2 / 2) * (-Sseq n) from
      funext fun _ ↦ by dsimp [aSseq]; ring, haS_ls hnegS]; ring
  refine (hcore h hh).mono fun ω ⟨hup, hlow⟩ ↦ ⟨?_, ?_⟩
  · refine hup.trans ?_
    change erealLimsup (Lseq - aSseq) atTop + ((C_up * h : ℝ) : EReal) ≤
      erealLimsup Lseq atTop + ((α ^ 2 / 2 : ℝ) : EReal) * erealLimsup Sseq atTop -
        ((α ^ 2 : ℝ) : EReal) * erealLiminf Sseq atTop + ((C_up * h : ℝ) : EReal)
    rw [erealLimsup_eq_coe_limsup hDiff_bdd, erealLimsup_eq_coe_limsup hL_bdd,
      erealLimsup_eq_coe_limsup hS_bdd, erealLiminf_eq_coe_liminf hS_bdd]
    norm_cast; have hsub := limsup_sub_le_of_eventually_bdd hL_bdd haS_bdd
    rw [haS_li] at hsub; nlinarith [sq_nonneg α]
  · refine le_trans ?_ hlow
    change erealLiminf Lseq atTop + ((α ^ 2 / 2 : ℝ) : EReal) * erealLiminf Sseq atTop -
        ((α ^ 2 : ℝ) : EReal) * erealLimsup Sseq atTop - ((C_low * Real.sqrt h : ℝ) : EReal) ≤
      erealLiminf (Lseq - aSseq) atTop - ((C_low * Real.sqrt h : ℝ) : EReal)
    rw [erealLiminf_eq_coe_liminf hDiff_bdd, erealLiminf_eq_coe_liminf hL_bdd,
      erealLiminf_eq_coe_liminf hS_bdd, erealLimsup_eq_coe_limsup hS_bdd]
    norm_cast; have hsub := liminf_sub_ge_of_eventually_bdd hL_bdd haS_bdd
    rw [show Filter.limsup aSseq atTop = (α ^ 2 / 2) * Filter.limsup Sseq atTop from
      haS_ls hS_bdd] at hsub; nlinarith [sq_nonneg α]

/-- Simplified two-sided almost-sure discrete Lyapunov bounds when the Cesàro mean
$\frac{1}{n} \sum_{k=0}^{n-1} \frac{1}{(1 + \Delta A_k)^2}$ converges to $S(h)$. -/
theorem thm1_linear_of_tendsto_inv_sq (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∃ C_up ≥ (0 : ℝ), ∃ C_low ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioo 0 h_star, ∀ S : ℝ,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
          ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop (𝓝 S) →
        ∀ᵐ ω ∂P,
          erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop ≤
            erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
                ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h) atTop -
              ((α ^ 2 / 2 * S : ℝ) : EReal) + ((C_up * h : ℝ) : EReal) ∧
          erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
                ∑ k ∈ Finset.range n, Real.log (1 + driftIncrement a h k) / h) atTop -
              ((α ^ 2 / 2 * S : ℝ) : EReal) - ((C_low * Real.sqrt h : ℝ) : EReal) ≤
            erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop := by
  obtain ⟨h_star, hh_star, C_up, hCup, C_low, hClow, hh_star_le, hcore⟩ :=
    thm1_linear_core hW ha α hx₀
  have ha_iff := ha; rw [satisfiesDriftBound_iff] at ha_iff; obtain ⟨_, _, hγ_gt, hinc⟩ := ha_iff
  refine ⟨h_star, hh_star, C_up, hCup, C_low, hClow, fun h hh S hS ↦ ?_⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (hh.2.trans_le hh_star_le).trans_le (min_le_left _ _)⟩
  have hzero : Tendsto (fun n : ℕ ↦ -(α ^ 2 / 2) * ((1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2 - S)) atTop (𝓝 0) := by
    simpa using (hS.sub_const S).const_mul (-(α ^ 2 / 2))
  have hsplit : ∀ f : ℕ → ℝ, (fun n : ℕ ↦ f n - (α ^ 2 / 2) * ((1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2)) =
      fun n : ℕ ↦ (f n + -(α ^ 2 / 2 * S)) + (-(α ^ 2 / 2) * ((1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2 - S)) :=
    fun _ ↦ funext fun _ ↦ by ring
  refine (hcore h hh).mono fun ω ⟨hup, hlow⟩ ↦ ⟨?_, ?_⟩
  · refine hup.trans_eq ?_
    rw [hsplit, erealLimsup_add_tendsto_zero hzero, erealLimsup_add_const, EReal.coe_neg,
      sub_eq_add_neg]
  · have hlog_abs : ∀ k, Real.log |1 + driftIncrement a h k| =
        Real.log (1 + driftIncrement a h k) :=
      fun k ↦ by rw [abs_of_pos (by linarith [(hinc h hh_h₀ k).1])]
    simp_rw [hlog_abs] at hlow
    rwa [hsplit, erealLiminf_add_tendsto_zero hzero, erealLiminf_add_const, EReal.coe_neg,
      ← sub_eq_add_neg] at hlow

/-- Autonomous continuum-limit recovery: for constant drift $a \equiv c$, the upper and lower
discrete Lyapunov exponent bounds squeeze $\liminf$ and $\limsup$ of $\frac{1}{t_n}\log |X_h(t_n)|$
and both converge to the continuum Lyapunov exponent $c - \frac{\alpha^2}{2}$ as $h \to 0^+$. -/
theorem linear_autonomous_continuum_limit (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (c α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∃ C_up ≥ (0 : ℝ), ∃ C_low ≥ (0 : ℝ),
      (∀ h ∈ Set.Ioo 0 h_star, ∀ᵐ ω ∂P,
        (((Real.log (1 + c * h) / h - α ^ 2 / (2 * (1 + c * h) ^ 2) -
            C_low * Real.sqrt h : ℝ) : EReal) ≤
          erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid (fun _ ↦ c) α x₀ W h n ω|) atTop) ∧
        (erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
            Real.log |linearMilsteinGrid (fun _ ↦ c) α x₀ W h n ω|) atTop ≤
          ((Real.log (1 + c * h) / h - α ^ 2 / (2 * (1 + c * h) ^ 2) +
            C_up * h : ℝ) : EReal))) ∧
      Tendsto (fun h : ℝ ↦ Real.log (1 + c * h) / h - α ^ 2 / (2 * (1 + c * h) ^ 2) + C_up * h)
        (𝓝[>] 0) (𝓝 (c - α ^ 2 / 2)) ∧
      Tendsto (fun h : ℝ ↦
          Real.log (1 + c * h) / h - α ^ 2 / (2 * (1 + c * h) ^ 2) - C_low * Real.sqrt h)
        (𝓝[>] 0) (𝓝 (c - α ^ 2 / 2)) := by
  obtain ⟨h₀, γ_low, γ_high, ha⟩ := hasUniformDriftBound_of_bdd_on_Ici (a := fun _ ↦ c)
    (continuousOn_const.locallyIntegrableOn measurableSet_Ici) (M := |c| + 1) (M' := |c|)
    (by positivity) (fun _ _ ↦ ⟨by linarith [neg_abs_le c], le_abs_self c⟩)
  obtain ⟨h_star, hh_star, C_up, hCup, C_low, hClow, hrem⟩ :=
    thm1_linear_of_tendsto_inv_sq hW ha α hx₀
  have hh₀_pos : 0 < h₀ := ha.2.1
  have hh_star' : min h_star h₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hh_star.1 hh₀_pos, (min_le_left _ _).trans_lt hh_star.2⟩
  have hbase : Tendsto (fun h : ℝ ↦ Real.log (1 + c * h) / h - α ^ 2 / (2 * (1 + c * h) ^ 2))
      (𝓝[>] 0) (𝓝 (c - α ^ 2 / 2)) := by
    have hi : HasDerivAt (fun h : ℝ ↦ 1 + c * h) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
    have hderiv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + c * h)) c 0 := by
      simpa using hi.log (by norm_num : 1 + c * (0 : ℝ) ≠ 0)
    have hslope : Tendsto (fun h : ℝ ↦ Real.log (1 + c * h) / h) (𝓝[>] 0) (𝓝 c) :=
      hderiv.tendsto_slope_zero_right.congr fun h ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hc : ContinuousAt (fun h : ℝ ↦ α ^ 2 / (2 * (1 + c * h) ^ 2)) 0 :=
      ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    exact hslope.sub (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨min h_star h₀, hh_star', C_up, hCup, C_low, hClow, fun h hh ↦ ?_, ?_, ?_⟩
  · have hh1 : h ∈ Set.Ioo 0 h_star := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    have hh2 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    have h1ch : 0 < 1 + c * h := by
      have := ha.2.2.2 h hh2 0; rw [driftIncrement_const] at this; linarith [ha.2.2.1, this.1]
    have hconst_lim : ∀ u : ℝ,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ _k ∈ Finset.range n, u) atTop (𝓝 u) := fun u ↦
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne'])
    have hS : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement (fun _ ↦ c) h k) ^ 2) atTop
        (𝓝 (1 / (1 + c * h) ^ 2)) := by
      simpa only [driftIncrement_const] using hconst_lim (1 / (1 + c * h) ^ 2)
    have hL_ls : erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement (fun _ ↦ c) h k| / h) atTop =
        ((Real.log (1 + c * h) / h : ℝ) : EReal) := by
      simpa only [driftIncrement_const, abs_of_pos h1ch] using
        erealLimsup_of_tendsto (hconst_lim (Real.log (1 + c * h) / h))
    have hL_li : erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.log (1 + driftIncrement (fun _ ↦ c) h k) / h) atTop =
        ((Real.log (1 + c * h) / h : ℝ) : EReal) := by
      simpa only [driftIncrement_const] using
        erealLiminf_of_tendsto (hconst_lim (Real.log (1 + c * h) / h))
    refine (hrem h hh1 _ hS).mono fun ω ⟨hup, hlow⟩ ↦ ?_
    have halg : α ^ 2 / 2 * (1 / (1 + c * h) ^ 2) = α ^ 2 / (2 * (1 + c * h) ^ 2) := by
      field_simp [h1ch.ne']
    rw [hL_ls, halg, ← EReal.coe_sub, ← EReal.coe_add] at hup
    rw [hL_li, halg, ← EReal.coe_sub, ← EReal.coe_sub] at hlow
    exact ⟨hlow, hup⟩
  · have hc : Continuous (fun h : ℝ ↦ C_up * h) := by fun_prop
    simpa using hbase.add ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  · have hc : Continuous (fun h : ℝ ↦ C_low * Real.sqrt h) := by fun_prop
    simpa using hbase.sub ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Two-sided $p$-moment ($p \in (0, 1)$) discrete Lyapunov exponent bounds for the linear
non-autonomous Milstein scheme under `SatisfiesDriftBound`, with uniform big-$O$ constants and
explicit positivity of all logarithmic arguments and denominators. -/
theorem thm2_linear (hW : IsPreBrownianReal W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1,
      ∃ C_in ≥ (0 : ℝ), ∃ C_out ≥ (0 : ℝ), ∃ D_in ≥ (0 : ℝ), ∃ D_out ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioo 0 h_star,
          (∀ k : ℕ,
            0 < (1 + driftIncrement a h k) ^ p -
              p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2 ∧
            0 < (1 + driftIncrement a h k) ^ p -
              p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) -
              D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p) ∧
            0 < (1 + driftIncrement a h k) ^ 3 -
              p * (1 - p) * (1 + driftIncrement a h k) * α ^ 2 * h - D_in * h ^ (3 / 2 : ℝ)) ∧
          erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log (∫ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p ∂P)) atTop ≤
            erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p -
                p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2) +
              ∑ k ∈ Finset.range n,
                (p * (1 - p) * (1 + driftIncrement a h k) ^ (p - 2) * α ^ 2) /
                (2 * ((1 + driftIncrement a h k) ^ p -
                  p * (1 - p) * (1 + driftIncrement a h k) ^ (p - 2) * α ^ 2 * h +
                  C_in * h ^ 2)))) atTop +
              ((C_out * h : ℝ) : EReal) ∧
          erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p -
                p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) -
                D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p)) +
              ∑ k ∈ Finset.range n,
                (p * (1 - p) * (1 + driftIncrement a h k) * α ^ 2) /
                (2 * ((1 + driftIncrement a h k) ^ 3 -
                  p * (1 - p) * (1 + driftIncrement a h k) * α ^ 2 * h -
                  D_in * h ^ (3 / 2 : ℝ))))) atTop -
              ((D_out * h : ℝ) : EReal) ≤
            erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log (∫ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p ∂P)) atTop := by
  have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure
  have ha_iff := ha; rw [satisfiesDriftBound_iff] at ha_iff
  obtain ⟨hloc, hh₀_pos, hγ_gt, hinc⟩ := ha_iff
  have ha_low : SatisfiesDriftLowerBound a h₀ γ_low := ha.satisfiesDriftLowerBound
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  let M_hi : ℝ := 1 + max γ_low γ_high
  have hM_hi_ge : 1 + γ_low ≤ M_hi := by dsimp only [M_hi]; linarith [le_max_left γ_low γ_high]
  have hM_hi_pos : 0 < M_hi := hγ1_pos.trans_le hM_hi_ge
  obtain ⟨m, hm, h_st0, hh_st0_Ioo, hh_st0_le, hh_step_all⟩ :=
    step_threshold_exists hh₀_pos hγ_gt α
  obtain ⟨CN2, hCN2_nn, hbN2⟩ := abs_integral_linearN_sq_sub_le hW ha α
  obtain ⟨CN3, hCN3_nn, hbN3⟩ := abs_integral_linearN_cube_le hW ha α
  obtain ⟨Cpsi, hCpsi_nn, hbpsi⟩ := abs_integral_psiRemainder_linearN_le hW ha_low hm hp α
  have hCN2_0 : 0 ≤ CN2 := hCN2_nn; have hCN3_0 : 0 ≤ CN3 := hCN3_nn
  have hCpsi_0 : 0 ≤ Cpsi := hCpsi_nn; have hp_pos : 0 < p := hp.1
  have hp1_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  have hp2_nn : 0 ≤ p * (2 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  obtain ⟨C_in, hCin_nn, hCin_def⟩ : ∃ c : ℝ, 0 ≤ c ∧
      c = p / (4 * (1 + γ_low) ^ (2 - p)) * α ^ 4 +
        p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * CN2 +
        |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * CN3 :=
    ⟨_, add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (div_nonneg hp2_nn (by positivity)) hCN2_0)) (by positivity), rfl⟩
  obtain ⟨D_in, hDin_nn, hDin_def⟩ : ∃ d : ℝ, 0 ≤ d ∧ d = C_in * M_hi ^ (3 - p) + Cpsi :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨h_pos_bound, hh_pos_bound, hhpb_def⟩ : ∃ b : ℝ, 0 < b ∧
      b = ((1 + γ_low) ^ p / 4) / (p * (1 - p) * (α ^ 2 + 1) / (1 + γ_low) ^ (2 - p) +
        (D_in + 1) / (1 + γ_low) ^ (3 - p)) := by
    refine ⟨_, div_pos (by positivity) (add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg hp1_nn (by positivity)) (by positivity)) (by positivity)), rfl⟩
  obtain ⟨h_star, hh_star_Ioo, hh_st0_ge, hh_pb_ge⟩ :
      ∃ s ∈ Set.Ioo (0 : ℝ) 1, s ≤ h_st0 ∧ s ≤ h_pos_bound :=
    ⟨min h_st0 h_pos_bound, ⟨lt_min hh_st0_Ioo.1 hh_pos_bound,
      (min_le_left _ _).trans_lt hh_st0_Ioo.2⟩, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K_rat, hK_rat_nn, hK_rat_def⟩ :
      ∃ k : ℝ, 0 ≤ k ∧ k = p * (1 - p) * α ^ 2 / ((1 + γ_low) ^ 2) :=
    ⟨_, div_nonneg (mul_nonneg hp1_nn (sq_nonneg α)) (by positivity), rfl⟩
  obtain ⟨D_out, hDout_nn, hDout_def⟩ : ∃ d : ℝ, 0 ≤ d ∧ d = K_rat ^ 2 / 2 + K_rat ^ 4 / 4 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨h_star, hh_star_Ioo, C_in, hCin_nn, 0, le_rfl, D_in, hDin_nn, D_out, hDout_nn,
    fun h hh ↦ ?_⟩
  have hh_st0 : h ∈ Set.Ioo 0 h_st0 := ⟨hh.1, hh.2.trans_le hh_st0_ge⟩
  have hh_pb : h < h_pos_bound := hh.2.trans_le hh_pb_ge
  obtain ⟨hh_min, hh_step⟩ := hh_step_all h hh_st0
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh_min.2).1⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh_min.2).2.le⟩
  have hh2_le_32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh_Icc.2 (by norm_num)
  have hh32_le_h : h ^ (3 / 2 : ℝ) ≤ h := by
    nth_rw 2 [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh_Icc.2 (by norm_num)
  let ρ_up : ℕ → ℝ := fun k ↦ (1 + driftIncrement a h k) ^ p -
    p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2
  let ρ_low : ℕ → ℝ := fun k ↦ (1 + driftIncrement a h k) ^ p -
    p * (1 - p) * α ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p) -
    D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p)
  let den_low : ℕ → ℝ := fun k ↦ (1 + driftIncrement a h k) ^ 3 -
    p * (1 - p) * (1 + driftIncrement a h k) * α ^ 2 * h - D_in * h ^ (3 / 2 : ℝ)
  have hρ_bounds : ∀ k : ℕ,
      (1 + γ_low) ^ p / 2 ≤ ρ_up k ∧ (1 + γ_low) ^ p / 2 ≤ ρ_low k ∧
      den_low k = (1 + driftIncrement a h k) ^ (3 - p) * ρ_low k ∧ 0 < den_low k := fun k ↦ by
    let A := 1 + driftIncrement a h k
    have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(hinc h hh_h₀ k).1]
    have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
    have hAp_ge : (1 + γ_low) ^ p ≤ A ^ p := Real.rpow_le_rpow hγ1_pos.le hA_ge hp.1.le
    have hA2p_inv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p))
    have hA3p_inv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 3 - p))
    have hden_pb_pos : 0 < p * (1 - p) * (α ^ 2 + 1) / (1 + γ_low) ^ (2 - p) +
        (D_in + 1) / (1 + γ_low) ^ (3 - p) :=
      add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hp1_nn (by positivity)) (by positivity))
        (by positivity)
    have hpb_mul := (lt_div_iff₀ hden_pb_pos).mp (hhpb_def ▸ hh_pb)
    have ht1 : p * (1 - p) * α ^ 2 * h / A ^ (2 - p) ≤
        p * (1 - p) * (α ^ 2 + 1) / (1 + γ_low) ^ (2 - p) * h :=
      (div_eq_mul_one_div _ _).trans_le ((mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : α ^ 2 ≤ α ^ 2 + 1) hp1_nn) hh.1.le)
        hA2p_inv (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
        (mul_nonneg (mul_nonneg hp1_nn (by positivity)) hh.1.le)).trans_eq (by ring))
    have ht2 : D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) ≤
        (D_in + 1) / (1 + γ_low) ^ (3 - p) * h :=
      (div_eq_mul_one_div _ _).trans_le ((mul_le_mul
        (mul_le_mul (by linarith : D_in ≤ D_in + 1) hh32_le_h (Real.rpow_nonneg hh.1.le _)
          (by linarith : 0 ≤ D_in + 1)) hA3p_inv
        (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
        (mul_nonneg (by linarith : 0 ≤ D_in + 1) hh.1.le)).trans_eq (by ring))
    have hsmall : p * (1 - p) * α ^ 2 * h / A ^ (2 - p) +
        D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) < (1 + γ_low) ^ p / 4 := by linarith
    have hCin_h2 : 0 ≤ C_in * h ^ 2 := mul_nonneg hCin_nn (sq_nonneg h)
    have hDin_h : 0 ≤ D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) :=
      div_nonneg (mul_nonneg hDin_nn (Real.rpow_nonneg hh.1.le _)) (Real.rpow_nonneg hA_pos.le _)
    have hup_ge : (1 + γ_low) ^ p / 2 ≤ ρ_up k := by
      dsimp only [ρ_up]; change _ ≤ A ^ p - _ + _; linarith [Real.rpow_pos_of_pos hγ1_pos p]
    have hlow_ge : (1 + γ_low) ^ p / 2 ≤ ρ_low k := by
      dsimp only [ρ_low]; change _ ≤ A ^ p - _ - _; linarith [Real.rpow_pos_of_pos hγ1_pos p]
    have hden_eq : den_low k = A ^ (3 - p) * ρ_low k := by
      have hp1 : A ^ (3 - p) * A ^ p = A ^ 3 := by
        rw [← Real.rpow_add hA_pos, show 3 - p + p = ((3 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hp2 : A ^ (3 - p) / A ^ (2 - p) = A := by
        rw [← Real.rpow_sub hA_pos, show 3 - p - (2 - p) = 1 by ring, Real.rpow_one]
      have hp3 := div_self (Real.rpow_pos_of_pos hA_pos (3 - p)).ne'
      dsimp only [den_low, ρ_low]; change A ^ 3 - _ - _ = _
      calc A ^ 3 - p * (1 - p) * A * α ^ 2 * h - D_in * h ^ (3 / 2 : ℝ)
          = A ^ (3 - p) * A ^ p - p * (1 - p) * α ^ 2 * h * (A ^ (3 - p) / A ^ (2 - p)) -
              D_in * h ^ (3 / 2 : ℝ) * (A ^ (3 - p) / A ^ (3 - p)) := by rw [hp1, hp2, hp3]; ring
        _ = A ^ (3 - p) * (A ^ p - p * (1 - p) * α ^ 2 * h / A ^ (2 - p) -
              D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p)) := by ring
    exact ⟨hup_ge, hlow_ge, hden_eq, hden_eq ▸ mul_pos (Real.rpow_pos_of_pos hA_pos _)
      ((div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le hlow_ge)⟩
  have hstep_est : ∀ k : ℕ,
      let A := 1 + driftIncrement a h k
      let xk := p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p)
      let Ik := ∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P
      0 < Ik ∧ Ik ≤ ρ_up k + xk ∧ ρ_low k + xk ≤ Ik := fun k ↦ by
    dsimp only; let A := 1 + driftIncrement a h k
    have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(hinc h hh_h₀ k).1]
    have hA_le : A ≤ M_hi := by
      dsimp only [A, M_hi]; linarith [(hinc h hh_h₀ k).2, le_max_right γ_low γ_high]
    have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
    let xk := p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p)
    have hN1 := (integrable_linearN_pow hW a α hh.1.le k 1).congr (ae_of_all _ fun _ ↦ pow_one _)
    have hN2 := integrable_linearN_pow hW a α hh.1.le k 2
    have hN3 := integrable_linearN_pow hW a α hh.1.le k 3
    obtain ⟨hb_psi_abs, hint_psi⟩ := hbpsi h hh_min k
    have hint_psi' : Integrable (fun ω ↦ psiRemainder m p A (linearN a α W h k ω)) P := hint_psi
    have hint_quad : Integrable (fun ω ↦ A ^ p + (p / 2) * (linearN a α W h k ω / A ^ (2 - p)) +
        Ring.choose (p / 2) 2 * ((linearN a α W h k ω) ^ 2 / A ^ (4 - p))) P :=
      ((integrable_const (A ^ p)).add (hN1.div_const (A ^ (2 - p)) |>.const_mul (p / 2))).add
        (hN2.div_const (A ^ (4 - p)) |>.const_mul (Ring.choose (p / 2) 2))
    have hint3 : Integrable (fun ω ↦
        Ring.choose (p / 2) 3 * ((linearN a α W h k ω) ^ 3 / A ^ (6 - p))) P :=
      hN3.div_const (A ^ (6 - p)) |>.const_mul (Ring.choose (p / 2) 3)
    have hgt_all : ∀ ω, -A ^ 2 < linearN a α W h k ω := fun ω ↦ by
      have hcut := linearN_gt_neg_cutoff (W := W) ha_low hm α hh_h₀ hh_step k ω
      have hm_pos : 0 < m := by linarith
      rw [neg_div] at hcut
      have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm_pos.ne']; ring
      dsimp only [A] at hid hA_pos ⊢; linarith [div_pos (sq_pos_of_pos hA_pos) hm_pos]
    have hpw_up : ∀ ω, (A ^ 2 + linearN a α W h k ω) ^ (p / 2) ≤
        (A ^ p + (p / 2) * (linearN a α W h k ω / A ^ (2 - p)) +
          Ring.choose (p / 2) 2 * ((linearN a α W h k ω) ^ 2 / A ^ (4 - p))) +
          Ring.choose (p / 2) 3 * ((linearN a α W h k ω) ^ 3 / A ^ (6 - p)) :=
      fun ω ↦ rpow_sq_add_le hA_pos hp.1 hp.2 (hgt_all ω)
    have hpw_low : ∀ ω, (A ^ p + (p / 2) * (linearN a α W h k ω / A ^ (2 - p)) +
        Ring.choose (p / 2) 2 * ((linearN a α W h k ω) ^ 2 / A ^ (4 - p))) +
        psiRemainder m p A (linearN a α W h k ω) ≤
        (A ^ 2 + linearN a α W h k ω) ^ (p / 2) := fun ω ↦
      rpow_sq_add_ge_psiRemainder hA_pos hp.1 hp.2 hm
        (linearN_gt_neg_cutoff (W := W) ha_low hm α hh_h₀ hh_step k ω)
    have hint_rpow : Integrable (fun ω ↦ (A ^ 2 + linearN a α W h k ω) ^ (p / 2)) P := by
      have hcomp : (fun ω ↦ (A ^ 2 + linearN a α W h k ω) ^ (p / 2)) =
          (fun x ↦ (A ^ 2 + (2 * A * (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) +
            (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) ^ 2)) ^ (p / 2)) ∘
            brownianIncrement W h k := rfl
      refine (hint_quad.add hint3).mono' (by
        rw [hcomp]; exact (by fun_prop : Measurable _).aestronglyMeasurable.comp_aemeasurable
          (hasLaw_brownianIncrement hW hh.1.le k).aemeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hgt_all ω]) _)]
      exact hpw_up ω
    let R₂ := (∫ ω, (linearN a α W h k ω) ^ 2 ∂P) -
      4 * A ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2)
    have hquad_int : ∫ ω, (A ^ p + (p / 2) * (linearN a α W h k ω / A ^ (2 - p)) +
        Ring.choose (p / 2) 2 * ((linearN a α W h k ω) ^ 2 / A ^ (4 - p))) ∂P =
        (A ^ p - p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p)) +
          (-p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p) -
            p * (2 - p) / 8 * (R₂ / A ^ (4 - p))) := by
      have h12 : Integrable (fun ω ↦ A ^ p + (p / 2) * (linearN a α W h k ω / A ^ (2 - p))) P :=
        (integrable_const (A ^ p)).add (hN1.div_const (A ^ (2 - p)) |>.const_mul (p / 2))
      rw [integral_add h12 (hN2.div_const _ |>.const_mul _),
        integral_add (integrable_const _) (hN1.div_const _ |>.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_div, integral_div, integral_linearN hW a α hh.1.le k,
        show ∫ ω, (linearN a α W h k ω) ^ 2 ∂P =
          4 * A ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2) + R₂ by dsimp [R₂]; ring,
        ring_choose_two]
      have hs : A ^ (4 - p) = A ^ 2 * A ^ (2 - p) := by
        rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA_pos]; congr 1; push_cast; ring
      have hA24 : A ^ 2 / A ^ (4 - p) = 1 / A ^ (2 - p) := by
        rw [hs, ← div_div, div_self (pow_ne_zero 2 hA_pos.ne')]
      have hsplit : (4 * A ^ 2 * (α ^ 2 * h + 1 / 2 * α ^ 4 * h ^ 2) + R₂) / A ^ (4 - p) =
          4 * (α ^ 2 * h + 1 / 2 * α ^ 4 * h ^ 2) * (A ^ 2 / A ^ (4 - p)) + R₂ / A ^ (4 - p) := by
        ring
      rw [hsplit, hA24]; ring
    have hrem_quad_abs : |-p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p) -
        p * (2 - p) / 8 * (R₂ / A ^ (4 - p))| +
        |Ring.choose (p / 2) 3 * ((∫ ω, (linearN a α W h k ω) ^ 3 ∂P) / A ^ (6 - p))| ≤
        C_in * h ^ 2 := by
      have ht1 : |-p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p)| ≤
          p / (4 * (1 + γ_low) ^ (2 - p)) * α ^ 4 * h ^ 2 := by
        have h1p : p * (1 - p) ≤ p := mul_le_of_le_one_right hp.1.le (by linarith [hp.1])
        have hnn : 0 ≤ p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p) :=
          div_nonneg (mul_nonneg (mul_nonneg (div_nonneg hp1_nn (by norm_num)) (by positivity))
            (sq_nonneg h)) (Real.rpow_nonneg hA_pos.le _)
        rw [show -p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p) =
          -(p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p)) by ring, abs_neg, abs_of_nonneg hnn]
        have hd := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
          (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p))
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h1p (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ α ^ 4 * h ^ 2)) hd
          (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _)) (by positivity)
        calc p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p)
            = p * (1 - p) / 4 * (α ^ 4 * h ^ 2) * (1 / A ^ (2 - p)) := by ring
          _ ≤ p / 4 * (α ^ 4 * h ^ 2) * (1 / (1 + γ_low) ^ (2 - p)) := hm
          _ = p / (4 * (1 + γ_low) ^ (2 - p)) * α ^ 4 * h ^ 2 := by ring
      have ht2 : |p * (2 - p) / 8 * (R₂ / A ^ (4 - p))| ≤
          p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * CN2 * h ^ 2 := by
        have hp2 : 0 ≤ p * (2 - p) / 8 := div_nonneg hp2_nn (by norm_num)
        rw [abs_mul, abs_of_nonneg hp2, abs_div, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
        exact (mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg hCN2_0 (sq_nonneg h))
          (hbN2 h hh_min k) (Real.rpow_pos_of_pos hγ1_pos _)
          (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2]))) hp2).trans_eq (by ring)
      have ht3 : |Ring.choose (p / 2) 3 * ((∫ ω, (linearN a α W h k ω) ^ 3 ∂P) / A ^ (6 - p))| ≤
          |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * CN3 * h ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
        exact (mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg hCN3_0 (sq_nonneg h))
          (hbN3 h hh_min k) (Real.rpow_pos_of_pos hγ1_pos _)
          (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2]))) (abs_nonneg _)).trans_eq
          (by ring)
      have htri := abs_sub (-p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p))
        (p * (2 - p) / 8 * (R₂ / A ^ (4 - p)))
      rw [hCin_def]; linarith
    have hup_Ik : ∫ ω, (A ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P ≤ ρ_up k + xk := by
      have hmono := integral_mono hint_rpow (hint_quad.add hint3) hpw_up
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_quad hint3, hquad_int, integral_const_mul, integral_div] at hmono
      rw [show ρ_up k + xk = A ^ p - p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p) + C_in * h ^ 2 by
        dsimp only [ρ_up, xk, A]; ring]
      linarith [le_abs_self (-p * (1 - p) / 4 * α ^ 4 * h ^ 2 / A ^ (2 - p) -
          p * (2 - p) / 8 * (R₂ / A ^ (4 - p))),
        le_abs_self (Ring.choose (p / 2) 3 * ((∫ ω, (linearN a α W h k ω) ^ 3 ∂P) / A ^ (6 - p)))]
    have hlow_Ik : ρ_low k + xk ≤ ∫ ω, (A ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P := by
      have hmono := integral_mono (hint_quad.add hint_psi') hint_rpow hpw_low
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_quad hint_psi', hquad_int] at hmono
      rw [show ρ_low k + xk = A ^ p - p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p) -
          D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) by dsimp only [ρ_low, xk, A]; ring]
      have hM_rat : 1 ≤ M_hi ^ (3 - p) / A ^ (3 - p) :=
        (one_le_div (Real.rpow_pos_of_pos hA_pos _)).mpr
          (Real.rpow_le_rpow hA_pos.le hA_le (by linarith [hp.2]))
      have hCin_scale : C_in * h ^ 2 ≤ C_in * M_hi ^ (3 - p) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) :=
        (mul_le_mul_of_nonneg_left hh2_le_32 hCin_nn).trans
          ((mul_one _).symm.trans_le ((mul_le_mul_of_nonneg_left hM_rat
            (mul_nonneg hCin_nn (Real.rpow_nonneg hh.1.le _))).trans_eq (by ring)))
      have hq_low := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hrem_quad_abs)).1
      have hp_low := (abs_le.mp hb_psi_abs).1
      have hDin_split : D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) =
          C_in * M_hi ^ (3 - p) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) +
            Cpsi * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by rw [hDin_def, add_mul, add_div]
      dsimp only [A] at hp_low hq_low hCin_scale hDin_split hmono ⊢; linarith
    have hxk_nn : 0 ≤ xk :=
      div_nonneg (mul_nonneg (mul_nonneg (div_nonneg hp1_nn zero_le_two) (sq_nonneg α)) hh.1.le)
        (Real.rpow_nonneg hA_pos.le _)
    exact ⟨(add_pos_of_pos_of_nonneg ((div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le
      (hρ_bounds k).2.1) hxk_nn).trans_le hlow_Ik, hup_Ik, hlow_Ik⟩
  have hlog_step : ∀ k : ℕ,
      let A := 1 + driftIncrement a h k
      let Ik := ∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P
      Real.log Ik / h ≤ (1 / h) * Real.log (ρ_up k) +
          (p * (1 - p) * A ^ (p - 2) * α ^ 2) /
            (2 * (A ^ p - p * (1 - p) * A ^ (p - 2) * α ^ 2 * h + C_in * h ^ 2)) ∧
      (1 / h) * Real.log (ρ_low k) +
          (p * (1 - p) * A * α ^ 2) / (2 * den_low k) - D_out * h ≤ Real.log Ik / h := fun k ↦ by
    dsimp only; let A := 1 + driftIncrement a h k
    have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(hinc h hh_h₀ k).1]
    have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
    let xk := p * (1 - p) / 2 * α ^ 2 * h / A ^ (2 - p)
    have hxk_nn : 0 ≤ xk :=
      div_nonneg (mul_nonneg (mul_nonneg (div_nonneg hp1_nn zero_le_two) (sq_nonneg α)) hh.1.le)
        (Real.rpow_nonneg hA_pos.le _)
    obtain ⟨hIk_pos, hIk_up, hIk_low⟩ := hstep_est k
    have hρu_pos : 0 < ρ_up k :=
      (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).1
    have hρl_pos : 0 < ρ_low k :=
      (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).2.1
    have hAp2 : A ^ (p - 2) = 1 / A ^ (2 - p) := by
      rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hA_pos.le, one_div]
    refine ⟨?_, ?_⟩
    · have h1 : ρ_up k + xk = ρ_up k * (1 + xk / ρ_up k) := by field_simp [hρu_pos.ne']
      have hpos1 : 0 < 1 + xk / ρ_up k := by positivity
      have hlog_up : Real.log (ρ_up k + xk) ≤ Real.log (ρ_up k) + xk / ρ_up k := by
        rw [h1, Real.log_mul hρu_pos.ne' hpos1.ne']; linarith [Real.log_le_sub_one_of_pos hpos1]
      refine (div_le_div_of_nonneg_right ((Real.log_le_log hIk_pos hIk_up).trans hlog_up)
        hh.1.le).trans_eq ?_
      have hρu_rw : ρ_up k = A ^ p - p * (1 - p) * A ^ (p - 2) * α ^ 2 * h + C_in * h ^ 2 := by
        dsimp only [ρ_up, A]; rw [hAp2]; ring
      have hxk_rw : xk / ρ_up k / h =
          (p * (1 - p) * A ^ (p - 2) * α ^ 2) /
            (2 * (A ^ p - p * (1 - p) * A ^ (p - 2) * α ^ 2 * h + C_in * h ^ 2)) := by
        rw [show xk = p * (1 - p) * A ^ (p - 2) * α ^ 2 * h / 2 by dsimp only [xk]; rw [hAp2]; ring,
          hρu_rw]
        set d := A ^ p - p * (1 - p) * A ^ (p - 2) * α ^ 2 * h + C_in * h ^ 2
        have hd_ne : d ≠ 0 := by rw [← hρu_rw]; exact hρu_pos.ne'
        field_simp [hh.1.ne', hd_ne]
      rw [add_div, hxk_rw, one_div_mul_eq_div]
    · have htay := logTaylorWeakLow_le_logShifted hρl_pos (by norm_num : (1 : ℝ) < 2)
        (by linarith : -((2 : ℝ) - 1) / 2 * ρ_low k < xk)
      rw [logTaylorWeakLow_of_nonneg 2 (ρ_low k) hxk_nn, logShifted_apply] at htay
      have hlog_low : Real.log (ρ_low k) + xk / ρ_low k -
          ((xk / ρ_low k) ^ 2 / 2 + (xk / ρ_low k) ^ 4 / 4) ≤ Real.log (ρ_low k + xk) := by
        set r := ρ_low k; have hr_ne : r ≠ 0 := hρl_pos.ne'
        linarith [show xk ^ 2 / (2 * r ^ 2) + xk ^ 4 / (4 * r ^ 4) =
          (xk / r) ^ 2 / 2 + (xk / r) ^ 4 / 4 by field_simp [hr_ne]]
      have hnum_nn : 0 ≤ p * (1 - p) / 2 * α ^ 2 * h :=
        mul_nonneg (mul_nonneg (div_nonneg hp1_nn zero_le_two) (sq_nonneg α)) hh.1.le
      have hrat_le : xk / ρ_low k ≤ K_rat * h := by
        have hdiv_le := div_le_div₀ (div_nonneg hnum_nn (by positivity))
          (div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hγ1_pos _)
            (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p)))
          (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos) (hρ_bounds k).2.1
        have hpow_add : (1 + γ_low) ^ (2 - p) * (1 + γ_low) ^ p = (1 + γ_low) ^ 2 := by
          rw [← Real.rpow_add hγ1_pos, show 2 - p + p = ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        refine hdiv_le.trans_eq (by
          rw [hK_rat_def, ← hpow_add]; ring)
      have hrat_nn : 0 ≤ xk / ρ_low k := div_nonneg hxk_nn hρl_pos.le
      have herr_le : (xk / ρ_low k) ^ 2 / 2 + (xk / ρ_low k) ^ 4 / 4 ≤ D_out * h ^ 2 := by
        have hp2 := pow_le_pow_left₀ hrat_nn hrat_le 2
        have hp4 := pow_le_pow_left₀ hrat_nn hrat_le 4
        have hh4 : h ^ 4 ≤ h ^ 2 := by
          rw [show (4 : ℕ) = 2 + 2 by omega, pow_add]
          exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ hh.1.le hh_Icc.2)
        have h4_le : (K_rat * h) ^ 4 ≤ K_rat ^ 4 * h ^ 2 :=
          (mul_pow K_rat h 4).trans_le (mul_le_mul_of_nonneg_left hh4 (by positivity))
        rw [hDout_def]; rw [mul_pow K_rat h 2] at hp2; linarith
      have hlog_Ik : Real.log (ρ_low k) + xk / ρ_low k - D_out * h ^ 2 ≤
          Real.log (∫ ω, (A ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P) :=
        (by linarith : _ ≤ Real.log (ρ_low k + xk)).trans
          (Real.log_le_log (add_pos_of_pos_of_nonneg hρl_pos hxk_nn) hIk_low)
      refine le_trans ?_ (div_le_div_of_nonneg_right hlog_Ik hh.1.le)
      have hxk_div : xk / ρ_low k / h = (p * (1 - p) * A * α ^ 2) / (2 * den_low k) := by
        have hden : den_low k = A ^ (3 - p) * ρ_low k := (hρ_bounds k).2.2.1
        have hA_mul : A * A ^ (2 - p) = A ^ (3 - p) := by
          nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA_pos]; congr 1; ring
        rw [hden]; dsimp only [xk]
        set rl := ρ_low k; have hr_ne : rl ≠ 0 := hρl_pos.ne'
        field_simp [hh.1.ne', (Real.rpow_pos_of_pos hA_pos (3 - p)).ne',
          (Real.rpow_pos_of_pos hA_pos (2 - p)).ne', hr_ne]
        rw [← hA_mul]; ring
      rw [sub_div, add_div, hxk_div, one_div_mul_eq_div,
        show D_out * h ^ 2 / h = D_out * h by field_simp [hh.1.ne']]
  have hgrid_eq : (fun n : ℕ ↦
      (1 / gridTime h n) * Real.log (∫ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p ∂P)) =ᶠ[atTop]
      fun n ↦ (1 / (n : ℝ)) *
        (∑ k ∈ Finset.range n, Real.log (∫ ω, ((1 + driftIncrement a h k) ^ 2 +
          linearN a α W h k ω) ^ (p / 2) ∂P) / h) +
        (1 / gridTime h n) * Real.log (|x₀| ^ p) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx₀p : 0 < |x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
    have hprod_pos : ∀ k ∈ Finset.range n,
        (∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P) ≠ 0 :=
      fun k _ ↦ (hstep_est k).1.ne'
    rw [integral_rpow_abs_linearMilsteinGrid hW a α x₀ hh.1.le hp.1.le n,
      Real.log_mul hx₀p.ne' (Finset.prod_ne_zero_iff.mpr hprod_pos), Real.log_prod hprod_pos,
      ← Finset.sum_div, gridTime_def]
    field_simp [hh.1.ne', hn_pos.ne']; ring
  have hzero : Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * Real.log (|x₀| ^ p)) atTop (𝓝 0) :=
    tendsto_inv_gridTime_mul_const hh.1 _
  refine ⟨fun k ↦ ⟨(div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).1,
    (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).2.1,
    (hρ_bounds k).2.2.2⟩, ?_, ?_⟩
  · rw [erealLimsup_congr hgrid_eq, erealLimsup_add_tendsto_zero hzero, zero_mul, EReal.coe_zero,
      add_zero]
    refine erealLimsup_mono ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ (hlog_step k).1
  · rw [erealLiminf_congr hgrid_eq, erealLiminf_add_tendsto_zero hzero]
    let lowSeq : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) *
      (∑ k ∈ Finset.range n, (1 / h) * Real.log (ρ_low k) +
        ∑ k ∈ Finset.range n, (p * (1 - p) * (1 + driftIncrement a h k) * α ^ 2) / (2 * den_low k))
    have hle : ∀ᶠ n : ℕ in atTop, lowSeq n + -(D_out * h) ≤ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.log (∫ ω, ((1 + driftIncrement a h k) ^ 2 +
          linearN a α W h k ω) ^ (p / 2) ∂P) / h := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hlog_step k).2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (n : ℝ))
      dsimp only [lowSeq]
      set S := ∑ x ∈ Finset.range n, 1 / h * Real.log (ρ_low x) +
        ∑ x ∈ Finset.range n, p * (1 - p) * (1 + driftIncrement a h x) * α ^ 2 / (2 * den_low x)
      have hrew : (1 / (n : ℝ)) * (S - (n : ℝ) * (D_out * h)) =
          (1 / (n : ℝ)) * S + -(D_out * h) := by field_simp [hn_pos.ne']; ring
      linarith
    have hli := erealLiminf_mono hle
    rwa [erealLiminf_add_const, EReal.coe_neg, ← sub_eq_add_neg] at hli

end MainLinearTheorems

end Papers.arxiv_2608_09756
end

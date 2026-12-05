module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform Moment Approximations for Limiting Oracles

Continuous-time limiting trajectories, large-rate lower bounds, and uniform `O(b)`
approximations for the standardized deterministic second-moment recurrence of `arXiv:2610.16845v1`
under standard Lean axioms. The unscaled transient approximation and vanishing-rate /
vanishing-time limits continue in `Papers.arxiv_2610_16845.LimitingTransient`.

## Main declarations

* `Papers.arxiv_2610_16845.expDecayKernel`: smooth exponential difference quotient
  `φ(x) = (1 - exp(-x)) / x` extended by `φ(0) = 1`.
* `Papers.arxiv_2610_16845.limitingTrajectoryStd`: continuous-time standardized risk trajectory
  `Ψ_S(α, t) = W(t) / 2` smoothly defined across `α = 0, 2` and agreeing with
  `limitingObjective .standardized` whenever `2 - α ≠ 0`.
* `Papers.arxiv_2610_16845.limitingRareFlowUnscaled` / `limitingTrajectoryUnscaled`:
  continuous-time unscaled rare moment `H°_α(t)` and limiting trajectory `Ψ_U(α, t)`, agreeing
  with `limitingObjective .unscaled` whenever `2 - α ≠ 0`.
* `Papers.arxiv_2610_16845.deterministicRareRisk_standardized_ge_cutoff` /
  `deterministicRareRisk_unscaled_ge_cutoff`: large-rate lower bounds above `c_S(b)` and `c_U(b)`.
* `Papers.arxiv_2610_16845.uniform_approx_standardized`: uniform `O(b)` approximation
  `R^S_{R,k}(α) = Ψ_S(α, k b) + O(b)` on `α ∈ [0, 3]`, `k b ≤ T₁`.

## Source correspondence

* Appendix B (`sec:oracle-limit-proofs`), Subsections B.1–B.2 (`main.tex` lines 1127–1205),
  including `eq:limit-s-uniform` (line 1200) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Finset

/-! ### Smooth Continuous-Time Limiting Trajectories -/

/-- Smooth exponential decay kernel `φ(x) = (1 - exp(-x)) / x` with `φ(0) = 1`. -/
noncomputable def expDecayKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.exp (-x)) / x

lemma expDecayKernel_def (x : ℝ) :
    expDecayKernel x = if x = 0 then 1 else (1 - Real.exp (-x)) / x := by rfl

@[simp] lemma expDecayKernel_zero : expDecayKernel 0 = 1 := by simp [expDecayKernel]

lemma expDecayKernel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    expDecayKernel x = (1 - Real.exp (-x)) / x := by simp [expDecayKernel, hx]

lemma mul_expDecayKernel (x : ℝ) : x * expDecayKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [expDecayKernel_of_ne_zero hx, mul_div_cancel₀ _ hx]

lemma expDecayKernel_pos (x : ℝ) : 0 < expDecayKernel x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [expDecayKernel_of_ne_zero hx.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hx))) hx
  · simp
  · rw [expDecayKernel_of_ne_zero hx.ne']
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx

lemma expDecayKernel_nonneg (x : ℝ) : 0 ≤ expDecayKernel x := (expDecayKernel_pos x).le

lemma abs_expDecayKernel_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |expDecayKernel x - 1| ≤ |x| := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [expDecayKernel_of_ne_zero hx0,
      show (1 - Real.exp (-x)) / x - 1 = -(Real.exp (-x) - 1 - (-x)) / x by field_simp; ring,
      abs_div, abs_neg]
    have h2 : |Real.exp (-x) - 1 - -x| ≤ (-x) ^ 2 :=
      Real.abs_exp_sub_one_sub_id_le (by simpa using hx)
    rw [neg_sq, ← sq_abs, sq] at h2
    exact (div_le_iff₀ (abs_pos.mpr hx0)).mpr h2

lemma add_mul_expDecayKernel (t s d : ℝ) :
    (t + s) * expDecayKernel ((t + s) * d) =
      Real.exp (-s * d) * (t * expDecayKernel (t * d)) + s * expDecayKernel (s * d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · refine mul_left_cancel₀ hd ?_
    have hmul : ∀ u, d * (u * expDecayKernel (u * d)) = 1 - Real.exp (-u * d) := fun u ↦ by
      rw [show d * (u * expDecayKernel (u * d)) = (u * d) * expDecayKernel (u * d) by ring,
        mul_expDecayKernel, neg_mul]
    rw [hmul (t + s), mul_add, mul_left_comm d, hmul t, hmul s,
      show -(t + s) * d = -t * d + -s * d by ring, Real.exp_add]; ring

/-- Smooth continuous-time standardized limiting trajectory `Ψ_S(α, t) = W(t) / 2`, where `W`
solves `W'(t) = -d(α) W(t) + α² ν`, `W(0) = v = s / 4 + r`. -/
noncomputable def limitingTrajectoryStd (s r ν α t : ℝ) : ℝ :=
  (initialSubgroupSignal s r * Real.exp (-t * limitingDecayRate α) +
    α ^ 2 * ν * t * expDecayKernel (t * limitingDecayRate α)) / 2

lemma limitingTrajectoryStd_def (s r ν α t : ℝ) :
    limitingTrajectoryStd s r ν α t =
      (initialSubgroupSignal s r * Real.exp (-t * limitingDecayRate α) +
        α ^ 2 * ν * t * expDecayKernel (t * limitingDecayRate α)) / 2 := by rfl

@[simp] lemma limitingTrajectoryStd_zero_rate (s r ν t : ℝ) :
    limitingTrajectoryStd s r ν 0 t = initialSubgroupSignal s r / 2 := by
  simp [limitingTrajectoryStd, limitingDecayRate_def]

@[simp] lemma limitingTrajectoryStd_two_rate (s r ν t : ℝ) :
    limitingTrajectoryStd s r ν 2 t = (initialSubgroupSignal s r + 4 * ν * t) / 2 := by
  rw [limitingTrajectoryStd_def, limitingDecayRate_def]; norm_num

@[simp] lemma limitingTrajectoryStd_zero_time (s r ν α : ℝ) :
    limitingTrajectoryStd s r ν α 0 = initialSubgroupSignal s r / 2 := by
  simp [limitingTrajectoryStd]

lemma limitingTrajectoryStd_eq_limitingObjective (s r ν α τ : ℝ) (hα : 2 - α ≠ 0) :
    limitingTrajectoryStd s r ν α τ = limitingObjective .standardized s r ν τ α := by
  rw [limitingTrajectoryStd_def, limitingObjective_standardized, limitingDecayFactor_def]
  by_cases hα0 : α = 0
  · simp [hα0, limitingDecayRate_def]
  · rw [show α ^ 2 * ν * τ * expDecayKernel (τ * limitingDecayRate α) = (ν * α / (2 - α)) *
          ((τ * limitingDecayRate α) * expDecayKernel (τ * limitingDecayRate α)) by
        rw [limitingDecayRate_def]; field_simp [hα],
      mul_expDecayKernel, neg_mul]

lemma limitingTrajectoryStd_eq_limitingObjective_of_mem_Icc (s r ν τ : ℝ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    limitingTrajectoryStd s r ν α τ = limitingObjective .standardized s r ν τ α :=
  limitingTrajectoryStd_eq_limitingObjective s r ν α τ (by linarith [hα.2])

/-- Smooth continuous-time unscaled rare-coordinate flow `H°_α(t)` solving
`(H°_α)'(t) = -d(α) H°_α(t) + α² (ν + g(α))`, `H°_α(0) = r`. -/
noncomputable def limitingRareFlowUnscaled (r ν α t : ℝ) : ℝ :=
  r * Real.exp (-t * limitingDecayRate α) +
    α ^ 2 * (ν + unscaledCommonNoise ν α) * t * expDecayKernel (t * limitingDecayRate α)

lemma limitingRareFlowUnscaled_def (r ν α t : ℝ) :
    limitingRareFlowUnscaled r ν α t =
      r * Real.exp (-t * limitingDecayRate α) +
        α ^ 2 * (ν + unscaledCommonNoise ν α) * t *
          expDecayKernel (t * limitingDecayRate α) := by rfl

@[simp] lemma limitingRareFlowUnscaled_zero_rate (r ν t : ℝ) :
    limitingRareFlowUnscaled r ν 0 t = r := by
  simp [limitingRareFlowUnscaled, limitingDecayRate_def]

@[simp] lemma limitingRareFlowUnscaled_two_rate (r ν t : ℝ) :
    limitingRareFlowUnscaled r ν 2 t = r + 4 * (ν + unscaledCommonNoise ν 2) * t := by
  rw [limitingRareFlowUnscaled_def, limitingDecayRate_def]; norm_num

@[simp] lemma limitingRareFlowUnscaled_zero_time (r ν α : ℝ) :
    limitingRareFlowUnscaled r ν α 0 = r := by simp [limitingRareFlowUnscaled]

/-- Smooth continuous-time unscaled limiting trajectory `Ψ_U(α, t) = (g(α) + H°_α(t)) / 2`. -/
noncomputable def limitingTrajectoryUnscaled (r ν α t : ℝ) : ℝ :=
  (unscaledCommonNoise ν α + limitingRareFlowUnscaled r ν α t) / 2

lemma limitingTrajectoryUnscaled_def (r ν α t : ℝ) :
    limitingTrajectoryUnscaled r ν α t =
      (unscaledCommonNoise ν α + limitingRareFlowUnscaled r ν α t) / 2 := by rfl

@[simp] lemma limitingTrajectoryUnscaled_zero_rate (r ν t : ℝ) :
    limitingTrajectoryUnscaled r ν 0 t = r / 2 := by
  simp [limitingTrajectoryUnscaled, unscaledCommonNoise_def]

@[simp] lemma limitingTrajectoryUnscaled_two_rate (r ν t : ℝ) :
    limitingTrajectoryUnscaled r ν 2 t =
      (unscaledCommonNoise ν 2 + r + 4 * (ν + unscaledCommonNoise ν 2) * t) / 2 := by
  rw [limitingTrajectoryUnscaled_def, limitingRareFlowUnscaled_two_rate]; ring

@[simp] lemma limitingTrajectoryUnscaled_zero_time (r ν α : ℝ) :
    limitingTrajectoryUnscaled r ν α 0 = (unscaledCommonNoise ν α + r) / 2 := by
  simp [limitingTrajectoryUnscaled]

lemma limitingTrajectoryUnscaled_eq_limitingObjective (s r ν α τ : ℝ) (hα : 2 - α ≠ 0) :
    limitingTrajectoryUnscaled r ν α τ = limitingObjective .unscaled s r ν τ α := by
  rw [limitingTrajectoryUnscaled_def, limitingRareFlowUnscaled_def,
    limitingObjective_unscaled, limitingDecayFactor_def]
  by_cases hα0 : α = 0
  · simp [hα0, limitingDecayRate_def]
  · rw [show α ^ 2 * (ν + unscaledCommonNoise ν α) * τ *
          expDecayKernel (τ * limitingDecayRate α) = (α * (ν + unscaledCommonNoise ν α) /
          (2 - α)) * ((τ * limitingDecayRate α) * expDecayKernel (τ * limitingDecayRate α)) by
        rw [limitingDecayRate_def]; field_simp [hα],
      mul_expDecayKernel, neg_mul]
    ring

lemma limitingTrajectoryUnscaled_eq_limitingObjective_of_mem_Icc (s r ν τ : ℝ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    limitingTrajectoryUnscaled r ν α τ = limitingObjective .unscaled s r ν τ α :=
  limitingTrajectoryUnscaled_eq_limitingObjective s r ν α τ (by linarith [hα.2])

private lemma hasDerivAt_affineExpFlow (x₀ d c t : ℝ) :
    HasDerivAt (fun u ↦ x₀ * Real.exp (-u * d) + c * u * expDecayKernel (u * d))
      (-d * (x₀ * Real.exp (-t * d) + c * t * expDecayKernel (t * d)) + c) t := by
  by_cases hd : d = 0
  · subst hd; simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, expDecayKernel_zero]
    simpa using ((hasDerivAt_id t).const_mul c).const_add x₀
  · have hmul : ∀ u, c * u * expDecayKernel (u * d) = (c / d) * (1 - Real.exp (-u * d)) :=
      fun u ↦ by rw [show c * u * expDecayKernel (u * d) = (c / d) * ((u * d) *
        expDecayKernel (u * d)) by field_simp [hd], mul_expDecayKernel, neg_mul]
    have hexp : HasDerivAt (fun u ↦ Real.exp (-u * d)) (-d * Real.exp (-t * d)) t := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id t).neg.mul_const d :
        HasDerivAt (fun u ↦ -u * d) (-d) t).exp
    have hfn : (fun u ↦ x₀ * Real.exp (-u * d) + c * u * expDecayKernel (u * d)) =
        fun u ↦ x₀ * Real.exp (-u * d) + (c / d) * (1 - Real.exp (-u * d)) :=
      funext fun u ↦ by simp only [hmul]
    rw [hfn]
    convert (hexp.const_mul x₀).add ((hexp.const_sub 1).const_mul (c / d)) using 1
    rw [hmul]; field_simp [hd]; ring

lemma hasDerivAt_limitingTrajectoryStd (s r ν α t : ℝ) :
    HasDerivAt (limitingTrajectoryStd s r ν α)
      ((-limitingDecayRate α * (2 * limitingTrajectoryStd s r ν α t) + α ^ 2 * ν) / 2) t := by
  convert (hasDerivAt_affineExpFlow (initialSubgroupSignal s r) (limitingDecayRate α)
    (α ^ 2 * ν) t).div_const 2 using 1
  · ext u; exact limitingTrajectoryStd_def s r ν α u
  · rw [limitingTrajectoryStd_def]; ring

lemma hasDerivAt_limitingRareFlowUnscaled (r ν α t : ℝ) :
    HasDerivAt (limitingRareFlowUnscaled r ν α)
      (-limitingDecayRate α * limitingRareFlowUnscaled r ν α t +
        α ^ 2 * (ν + unscaledCommonNoise ν α)) t := by
  convert hasDerivAt_affineExpFlow r (limitingDecayRate α)
    (α ^ 2 * (ν + unscaledCommonNoise ν α)) t using 1
  · ext u; exact limitingRareFlowUnscaled_def r ν α u
  · rw [limitingRareFlowUnscaled_def]

/-! ### Appendix B.1: Moment Positivity and Large-Rate Cutoffs -/

lemma rareVar_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ rareVar q := by
  rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)

lemma rareWeight_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : rareWeight q ≤ 1 := by
  rw [rareWeight_def]; nlinarith

lemma one_sub_rareWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ 1 - rareWeight q :=
  sub_nonneg.mpr (rareWeight_le_one hq0 hq1)

lemma one_sub_rareWeight_le_four_mul_rareVar {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) :
    1 - rareWeight q ≤ 4 * rareVar q := by
  rw [rareWeight_def, rareVar_def]; nlinarith

lemma rescaledMomentPair_nonneg (A : FeatureScaling) {q ν s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    0 ≤ (rescaledMomentPair A q ν s r α k).1 ∧
      0 ≤ (rescaledMomentPair A q ν s r α k).2 := by
  have hb0 := rareVar_nonneg hq0 hq1; have hb4 := rareVar_le_quarter q
  induction k with
  | zero => rw [rescaledMomentPair_zero]; exact ⟨by positivity, hr⟩
  | succ k ih =>
      obtain ⟨hG, hH⟩ := ih; rw [rescaledMomentPair_succ]
      have hD := rareDiagMultiplier_nonneg hb0 hb4 α
      exact ⟨by positivity, by positivity⟩

/-- Standardized summed-moment multiplier `λ_b(α) = 1 - 2 b α + b α² (1 - 3 b + b²)`. -/
noncomputable def stdSumMultiplier (b α : ℝ) : ℝ :=
  1 - 2 * b * α + b * α ^ 2 * (1 - 3 * b + b ^ 2)

lemma stdSumMultiplier_def (b α : ℝ) :
    stdSumMultiplier b α = 1 - 2 * b * α + b * α ^ 2 * (1 - 3 * b + b ^ 2) := by rfl

/-- Standardized large-rate cutoff `c_S(b) = 2 / (1 - 3 b + b²)`. -/
noncomputable def stdRateCutoff (b : ℝ) : ℝ :=
  2 / (1 - 3 * b + b ^ 2)

lemma stdRateCutoff_def (b : ℝ) : stdRateCutoff b = 2 / (1 - 3 * b + b ^ 2) := by rfl

/-- Unscaled large-rate cutoff `c_U(b) = 2 / (1 - 3 b)`. -/
noncomputable def unscaledRateCutoff (b : ℝ) : ℝ :=
  2 / (1 - 3 * b)

lemma unscaledRateCutoff_def (b : ℝ) : unscaledRateCutoff b = 2 / (1 - 3 * b) := by rfl

lemma stdSumMultiplier_pos {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 1 / 4) (α : ℝ) :
    0 < stdSumMultiplier b α := by
  rw [stdSumMultiplier_def]
  have hc : 0 < 1 - 3 * b + b ^ 2 := by nlinarith [sq_nonneg b]
  have hdisc : 0 < 1 - 4 * b + b ^ 2 := by
    rcases eq_or_lt_of_le hb0 with rfl | hbpos <;> [norm_num; nlinarith [sq_pos_of_pos hbpos]]
  have hsq : 0 ≤ b * ((1 - 3 * b + b ^ 2) * α - 1) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
  have hid : (1 - 3 * b + b ^ 2) * (1 - 2 * b * α + b * α ^ 2 * (1 - 3 * b + b ^ 2)) =
      (1 - 4 * b + b ^ 2) + b * ((1 - 3 * b + b ^ 2) * α - 1) ^ 2 := by ring
  nlinarith

lemma rescaledMomentPair_standardized_sum_succ_ge {q ν s r α : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (k : ℕ) :
    stdSumMultiplier (rareVar q) α *
        ((rescaledMomentPair .standardized q ν s r α k).1 +
          (rescaledMomentPair .standardized q ν s r α k).2) +
        rareVar q * α ^ 2 * ν ≤
      (rescaledMomentPair .standardized q ν s r α (k + 1)).1 +
        (rescaledMomentPair .standardized q ν s r α (k + 1)).2 := by
  obtain ⟨hG, -⟩ := rescaledMomentPair_nonneg .standardized hq0 hq1 hν hs hr α k
  have hb0 := rareVar_nonneg hq0 hq1
  have h4 : 0 ≤ 4 - rareVar q := by linarith [rareVar_le_quarter q]
  rw [rescaledMomentPair_succ, commonStep_standardized, rareDiagMultiplier_def,
    stdSumMultiplier_def]
  linarith [show 0 ≤ rareVar q ^ 2 * α ^ 2 * (4 - rareVar q) *
    (rescaledMomentPair .standardized q ν s r α k).1 + rareVar q ^ 2 * α ^ 2 * ν by positivity]

private lemma affine_recurrence_ge_geom {x : ℕ → ℝ} {lam c : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ m, lam * x m + c ≤ x (m + 1)) (k : ℕ) :
    lam ^ k * x 0 + c * ∑ j ∈ range k, lam ^ j ≤ x k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', sum_range_succ', pow_zero]
      have hsum : ∑ j ∈ range m, lam ^ (j + 1) = lam * ∑ j ∈ range m, lam ^ j := by
        simp_rw [pow_succ', ← mul_sum]
      rw [hsum]; linarith [mul_le_mul_of_nonneg_left ih hlam, hstep m]

private lemma rescaledMomentPair_standardized_sum_ge_geom {q ν s r : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    stdSumMultiplier (rareVar q) α ^ k * initialSubgroupSignal s r +
        rareVar q * α ^ 2 * ν * ∑ j ∈ range k, stdSumMultiplier (rareVar q) α ^ j ≤
      (rescaledMomentPair .standardized q ν s r α k).1 +
        (rescaledMomentPair .standardized q ν s r α k).2 := by
  have hq1 : q ≤ 1 := by linarith
  have hlam := (stdSumMultiplier_pos (rareVar_nonneg hq0 hq1) (rareVar_le_quarter q) α).le
  simpa [rescaledMomentPair_zero, initialSubgroupSignal_def] using affine_recurrence_ge_geom hlam
    (fun m ↦ rescaledMomentPair_standardized_sum_succ_ge hq0 hq1 hν hs hr m) k

lemma deterministicRareRisk_standardized_ge_geom {q ν s r α : ℝ}
    (hq0 : 0 < q) (hq2 : q < 1 / 2) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (k : ℕ) :
    (rareWeight q / 2) *
        (stdSumMultiplier (rareVar q) α ^ k * initialSubgroupSignal s r +
          rareVar q * α ^ 2 * ν * ∑ j ∈ range k, stdSumMultiplier (rareVar q) α ^ j) ≤
      deterministicRareRisk .standardized q ν s r α k := by
  obtain ⟨hG, -⟩ := rescaledMomentPair_nonneg .standardized hq0.le (by linarith) hν hs hr α k
  have hw0 := rareWeight_nonneg q
  have hW := rescaledMomentPair_standardized_sum_ge_geom hq0.le hq2.le hν hs hr α k
  rw [deterministicRareRisk_def]
  nlinarith [rareWeight_le_one hq0.le (by linarith : q ≤ 1),
    mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ rareWeight q / 2)]

lemma stdSumMultiplier_ge_one_of_ge_cutoff {b α : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 1 / 4)
    (hα : stdRateCutoff b ≤ α) : 1 ≤ stdSumMultiplier b α := by
  rw [stdRateCutoff_def] at hα; rw [stdSumMultiplier_def]
  have hc : 0 < 1 - 3 * b + b ^ 2 := by nlinarith [sq_nonneg b]
  have h1 : 2 ≤ (1 - 3 * b + b ^ 2) * α := by linarith [(div_le_iff₀ hc).mp hα]
  have hα0 : 0 ≤ α := le_trans (div_nonneg (by norm_num) hc.le) hα
  linarith [mul_nonneg (mul_nonneg hb0 hα0) (sub_nonneg.mpr h1)]

lemma deterministicRareRisk_standardized_ge_cutoff {q ν s r α : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα : stdRateCutoff (rareVar q) ≤ α) (k : ℕ) :
    rareWeight q * initialSubgroupSignal s r / 2 ≤
      deterministicRareRisk .standardized q ν s r α k := by
  have hq1 : q ≤ 1 := by linarith
  have hb0 := rareVar_nonneg hq0 hq1
  have hlam1 := stdSumMultiplier_ge_one_of_ge_cutoff hb0 (rareVar_le_quarter q) hα
  have hv : 0 ≤ initialSubgroupSignal s r := by rw [initialSubgroupSignal_def]; positivity
  have hsum : 0 ≤ rareVar q * α ^ 2 * ν * ∑ j ∈ range k, stdSumMultiplier (rareVar q) α ^ j :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _)
  have hW := rescaledMomentPair_standardized_sum_ge_geom hq0 hq2 hν hs hr α k
  obtain ⟨hG, -⟩ := rescaledMomentPair_nonneg .standardized hq0 hq1 hν hs hr α k
  have hv_le : initialSubgroupSignal s r ≤
      (rescaledMomentPair .standardized q ν s r α k).1 +
        (rescaledMomentPair .standardized q ν s r α k).2 :=
    (le_mul_of_one_le_left hv (one_le_pow₀ hlam1)).trans (by linarith)
  rw [deterministicRareRisk_def]
  linarith [mul_le_of_le_one_left hG (rareWeight_le_one hq0 hq1),
    mul_le_mul_of_nonneg_left hv_le (rareWeight_nonneg q)]

lemma rescaledMomentPair_snd_ge_geom (A : FeatureScaling) {q ν s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    rareDiagMultiplier (rareVar q) α ^ k * r +
        rareVar q * α ^ 2 * ν * ∑ j ∈ range k, rareDiagMultiplier (rareVar q) α ^ j ≤
      (rescaledMomentPair A q ν s r α k).2 := by
  have hb0 := rareVar_nonneg hq0 hq1
  have hD := rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  have hstep : ∀ m, rareDiagMultiplier (rareVar q) α * (rescaledMomentPair A q ν s r α m).2 +
      rareVar q * α ^ 2 * ν ≤ (rescaledMomentPair A q ν s r α (m + 1)).2 := fun m ↦ by
    obtain ⟨hG, -⟩ := rescaledMomentPair_nonneg A hq0 hq1 hν hs hr α m
    rw [rescaledMomentPair_succ]; dsimp only; nlinarith [mul_nonneg hb0 (sq_nonneg α)]
  simpa [rescaledMomentPair_zero] using affine_recurrence_ge_geom hD hstep k

lemma deterministicRareRisk_ge_rare_geom (A : FeatureScaling) {q ν s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    (rareWeight q / 2) *
        (rareDiagMultiplier (rareVar q) α ^ k * r +
          rareVar q * α ^ 2 * ν * ∑ j ∈ range k, rareDiagMultiplier (rareVar q) α ^ j) ≤
      deterministicRareRisk A q ν s r α k := by
  obtain ⟨hG, -⟩ := rescaledMomentPair_nonneg A hq0 hq1 hν hs hr α k
  have hw0 := rareWeight_nonneg q
  have hH := rescaledMomentPair_snd_ge_geom A hq0 hq1 hν hs hr α k
  rw [deterministicRareRisk_def]
  linarith [mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ rareWeight q / 2)]

lemma rareDiagMultiplier_ge_one_of_ge_cutoff {b α : ℝ} (hb0 : 0 ≤ b) (hb3 : b < 1 / 3)
    (hα : unscaledRateCutoff b ≤ α) : 1 ≤ rareDiagMultiplier b α := by
  rw [unscaledRateCutoff_def] at hα; rw [rareDiagMultiplier_def]
  have hc : 0 < 1 - 3 * b := by linarith
  have h1 : 2 ≤ (1 - 3 * b) * α := by linarith [(div_le_iff₀ hc).mp hα]
  have hα0 : 0 ≤ α := le_trans (div_nonneg (by norm_num) hc.le) hα
  linarith [mul_nonneg (mul_nonneg hb0 hα0) (sub_nonneg.mpr h1)]

lemma deterministicRareRisk_unscaled_ge_cutoff {q ν s r α : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα : unscaledRateCutoff (rareVar q) ≤ α) (k : ℕ) :
    rareWeight q * r / 2 ≤ deterministicRareRisk .unscaled q ν s r α k := by
  have hq1 : q ≤ 1 := by linarith
  have hb0 := rareVar_nonneg hq0 hq1
  have hD1 := rareDiagMultiplier_ge_one_of_ge_cutoff hb0
    (lt_of_le_of_lt (rareVar_le_quarter q) (by norm_num)) hα
  have hsum : 0 ≤ rareVar q * α ^ 2 * ν * ∑ j ∈ range k, rareDiagMultiplier (rareVar q) α ^ j :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _)
  have hgeom := deterministicRareRisk_ge_rare_geom .unscaled hq0 hq1 hν hs hr α k
  have hr_le := le_add_of_le_of_nonneg (le_mul_of_one_le_left hr (one_le_pow₀ (n := k) hD1)) hsum
  linarith [(mul_le_mul_of_nonneg_left hr_le
    (by linarith [rareWeight_nonneg q] : 0 ≤ rareWeight q / 2)).trans hgeom]

lemma stdRateCutoff_le_three {b : ℝ} (hb9 : b ≤ 1 / 9) : stdRateCutoff b ≤ 3 := by
  rw [stdRateCutoff_def, div_le_iff₀ (by nlinarith [sq_nonneg b] : 0 < 1 - 3 * b + b ^ 2)]
  nlinarith [sq_nonneg b]

lemma unscaledRateCutoff_le_three {b : ℝ} (hb9 : b ≤ 1 / 9) : unscaledRateCutoff b ≤ 3 := by
  rw [unscaledRateCutoff_def, div_le_iff₀ (by linarith : 0 < 1 - 3 * b)]; linarith

lemma rareVar_le_one_ninth_of_le_one_eighth {q : ℝ} (hq8 : q ≤ 1 / 8) : rareVar q ≤ 1 / 9 := by
  rw [rareVar_def]; nlinarith [sq_nonneg (q - 1 / 8)]

/-! ### Appendix B.2: Uniform Approximation for Standardization (`eq:limit-s-uniform`) -/

private noncomputable def affineExpFlow (x₀ d c t : ℝ) : ℝ :=
  x₀ * Real.exp (-t * d) + c * t * expDecayKernel (t * d)

lemma expDecayKernel_le_exp_max (x : ℝ) :
    expDecayKernel x ≤ Real.exp (max (-x) 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [expDecayKernel_of_ne_zero hx.ne,
      show (1 - Real.exp (-x)) / x = (Real.exp (-x) - 1) / (-x) by field_simp [hx.ne]; ring]
    have h2 : (x + 1) * Real.exp (-x) ≤ 1 := by
      simpa [← Real.exp_add] using
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    exact ((div_le_iff₀ (neg_pos.mpr hx)).mpr (by linarith)).trans
      (Real.exp_le_exp.mpr (le_max_left (-x) 0))
  · simp
  · rw [expDecayKernel_of_ne_zero hx.ne']
    exact ((div_le_one hx).mpr (by linarith [Real.add_one_le_exp (-x)])).trans (by simp)

private lemma affineExpFlow_nonneg {x₀ d c t : ℝ} (hx : 0 ≤ x₀) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ affineExpFlow x₀ d c t := by
  rw [affineExpFlow]; have hk := expDecayKernel_nonneg (t * d); positivity

private lemma affineExpFlow_le {x₀ d c t T₁ : ℝ} (hx : 0 ≤ x₀) (hc : 0 ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ T₁) (hd : -d ≤ 3) :
    affineExpFlow x₀ d c t ≤ (x₀ + c * T₁) * Real.exp (3 * T₁) := by
  rw [affineExpFlow]
  have hT0 : 0 ≤ T₁ := ht0.trans ht1
  have htd : -t * d ≤ 3 * T₁ := by have := mul_le_mul_of_nonneg_left hd ht0; linarith
  have hk : expDecayKernel (t * d) ≤ Real.exp (3 * T₁) :=
    (expDecayKernel_le_exp_max _).trans
      (Real.exp_le_exp.mpr (max_le (by linarith) (by positivity)))
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htd) hx,
    mul_le_mul (mul_le_mul_of_nonneg_left ht1 hc) hk (expDecayKernel_nonneg _)
      (mul_nonneg hc hT0)]

private lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hf' ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)

private lemma abs_affineExpFlow_step_sub_le {x₀ d c t b T₁ : ℝ}
    (hx : 0 ≤ x₀) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (hb0 : 0 ≤ b) (htb : t + b ≤ T₁) (hd : |d| ≤ 3) :
    |affineExpFlow x₀ d c (t + b) - ((1 - b * d) * affineExpFlow x₀ d c t + b * c)| ≤
      3 * (3 * ((x₀ + c * T₁) * Real.exp (3 * T₁)) + c) * b ^ 2 := by
  have hT0 : 0 ≤ T₁ := by linarith
  let M₁ := 3 * ((x₀ + c * T₁) * Real.exp (3 * T₁)) + c
  have hM₁ : 0 ≤ M₁ := by positivity
  have hderiv : ∀ u, HasDerivAt (affineExpFlow x₀ d c) (-d * affineExpFlow x₀ d c u + c) u :=
    hasDerivAt_affineExpFlow x₀ d c
  have hinc : ∀ u ∈ Set.Icc 0 b,
      |affineExpFlow x₀ d c (t + u) - affineExpFlow x₀ d c t| ≤ M₁ * b := fun u hu ↦ by
    refine (abs_sub_le_of_hasDerivAt (by linarith [hu.1]) hderiv fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hM₁)
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hf0 := affineExpFlow_nonneg (d := d) hx hc hs0
    have hf1 := affineExpFlow_le hx hc hs0
      (hs.2.trans (by linarith [hu.2, htb] : t + u ≤ T₁)) ((neg_le_abs d).trans hd)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hf0, abs_of_nonneg hc]
    have h1 := mul_le_mul hd hf1 hf0 (by norm_num); dsimp [M₁]; linarith
  let g : ℝ → ℝ := fun u ↦
    affineExpFlow x₀ d c (t + u) - affineExpFlow x₀ d c t - u * (-d * affineExpFlow x₀ d c t + c)
  have hgderiv : ∀ u,
      HasDerivAt g (-d * (affineExpFlow x₀ d c (t + u) - affineExpFlow x₀ d c t)) u := fun u ↦ by
    have h1 : HasDerivAt (fun s ↦ affineExpFlow x₀ d c (t + s))
        (-d * affineExpFlow x₀ d c (t + u) + c) u := by
      simpa [Function.comp_def] using (hderiv (t + u)).comp u ((hasDerivAt_id u).const_add t)
    convert (h1.sub_const (affineExpFlow x₀ d c t)).sub
      (by simpa using (hasDerivAt_id u).mul_const (-d * affineExpFlow x₀ d c t + c) :
        HasDerivAt (fun s ↦ s * (-d * affineExpFlow x₀ d c t + c))
          (-d * affineExpFlow x₀ d c t + c) u) using 1; ring
  have hmv := abs_sub_le_of_hasDerivAt hb0 hgderiv fun u hu ↦ by
    rw [abs_mul, abs_neg]; exact mul_le_mul hd (hinc u hu) (abs_nonneg _) (by norm_num)
  rw [show g 0 = 0 by simp [g], sub_zero, show g b = affineExpFlow x₀ d c (t + b) -
      ((1 - b * d) * affineExpFlow x₀ d c t + b * c) by simp only [g]; ring] at hmv
  simpa [sq, mul_assoc, M₁] using hmv

lemma abs_limitingDecayRate_le_three {α : ℝ} (hα0 : 0 ≤ α) (hα3 : α ≤ 3) :
    |limitingDecayRate α| ≤ 3 := by
  rw [limitingDecayRate_def, abs_le]; constructor <;> nlinarith [sq_nonneg (α - 1)]

lemma unscaledCommonNoise_bounds {ν α : ℝ} (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα3 : α ≤ 3) :
    0 ≤ unscaledCommonNoise ν α ∧ unscaledCommonNoise ν α ≤ 3 * ν / 5 := by
  have h8 : 0 < 8 - α := by linarith
  rw [unscaledCommonNoise_def]
  exact ⟨div_nonneg (mul_nonneg hν hα0) h8.le, (div_le_iff₀ h8).mpr (by nlinarith)⟩

lemma limitingRareFlowUnscaled_le {r ν α t T₁ : ℝ} (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3) (ht0 : 0 ≤ t) (ht1 : t ≤ T₁) :
    0 ≤ limitingRareFlowUnscaled r ν α t ∧
      limitingRareFlowUnscaled r ν α t ≤ (r + 9 * (8 * ν / 5) * T₁) * Real.exp (3 * T₁) := by
  obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα0 hα3
  have hd3 : -limitingDecayRate α ≤ 3 :=
    (neg_le_abs _).trans (abs_limitingDecayRate_le_three hα0 hα3)
  have hc0 : 0 ≤ α ^ 2 * (ν + unscaledCommonNoise ν α) := by positivity
  rw [show limitingRareFlowUnscaled r ν α t =
      affineExpFlow r (limitingDecayRate α) (α ^ 2 * (ν + unscaledCommonNoise ν α)) t by
    rw [limitingRareFlowUnscaled_def, affineExpFlow]]
  refine ⟨affineExpFlow_nonneg hr hc0 ht0, (affineExpFlow_le hr hc0 ht0 ht1 hd3).trans ?_⟩
  have hT0 : 0 ≤ T₁ := ht0.trans ht1
  have hc8 : α ^ 2 * (ν + unscaledCommonNoise ν α) ≤ 9 * (8 * ν / 5) :=
    mul_le_mul (by nlinarith) (by linarith) (by linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

lemma abs_limitingRareFlowUnscaled_step_sub_le {r ν α t b T₁ : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα3 : α ≤ 3)
    (ht0 : 0 ≤ t) (hb0 : 0 ≤ b) (htb : t + b ≤ T₁) :
    |limitingRareFlowUnscaled r ν α (t + b) -
        ((1 - b * limitingDecayRate α) * limitingRareFlowUnscaled r ν α t +
          b * (α ^ 2 * (ν + unscaledCommonNoise ν α)))| ≤
      3 * (3 * ((r + 9 * (8 * ν / 5) * T₁) * Real.exp (3 * T₁)) + 9 * (8 * ν / 5)) * b ^ 2 := by
  obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα0 hα3
  have hT0 : 0 ≤ T₁ := by linarith
  have hc8 : α ^ 2 * (ν + unscaledCommonNoise ν α) ≤ 9 * (8 * ν / 5) :=
    mul_le_mul (by nlinarith) (by linarith) (by linarith) (by norm_num)
  have hstep := abs_affineExpFlow_step_sub_le (x₀ := r) (d := limitingDecayRate α)
    (c := α ^ 2 * (ν + unscaledCommonNoise ν α)) hr (by positivity) ht0 hb0 htb
    (abs_limitingDecayRate_le_three hα0 hα3)
  simp only [limitingRareFlowUnscaled_def, affineExpFlow] at hstep ⊢
  have hct : (r + α ^ 2 * (ν + unscaledCommonNoise ν α) * T₁) * Real.exp (3 * T₁) ≤
      (r + 9 * (8 * ν / 5) * T₁) * Real.exp (3 * T₁) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith only [hct, hc8]) (sq_nonneg b))

private noncomputable def stdSum (q ν s r α : ℝ) (k : ℕ) : ℝ :=
  (rescaledMomentPair .standardized q ν s r α k).1 +
    (rescaledMomentPair .standardized q ν s r α k).2

private lemma stdSum_succ_eq (q ν s r α : ℝ) (k : ℕ) :
    stdSum q ν s r α (k + 1) =
      (1 - rareVar q * limitingDecayRate α) * stdSum q ν s r α k +
        rareVar q * α ^ 2 * ν + (rareVar q) ^ 2 * α ^ 2 *
          ((rescaledMomentPair .standardized q ν s r α k).1 +
            (rareVar q - 3) * (rescaledMomentPair .standardized q ν s r α k).2 + ν) := by
  simp only [stdSum, rescaledMomentPair_succ, commonStep_standardized,
    rareDiagMultiplier_def, limitingDecayRate_def]; ring

private lemma stdSum_le {q ν s r α T₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3) {k j : ℕ} (hjk : j ≤ k) (hkT : (k : ℝ) * rareVar q ≤ T₁) :
    stdSum q ν s r α j ≤ (initialSubgroupSignal s r + 2 * ν) * Real.exp (6 * T₁) := by
  have hb0 := rareVar_nonneg hq0 hq1; have hb4 := rareVar_le_quarter q
  have hd : -limitingDecayRate α ≤ 3 :=
    (neg_le_abs _).trans (abs_limitingDecayRate_le_three hα0 hα3)
  have hα9 : α ^ 2 ≤ 9 := by nlinarith
  have hv0 : 0 ≤ initialSubgroupSignal s r + 2 * ν := by
    rw [initialSubgroupSignal_def]; positivity
  have hind : ∀ m, stdSum q ν s r α m + 2 * ν ≤
      Real.exp (6 * (m : ℝ) * rareVar q) * (initialSubgroupSignal s r + 2 * ν) := fun m ↦ by
    induction m with
    | zero => simp [stdSum, rescaledMomentPair_zero, initialSubgroupSignal_def]
    | succ m ih =>
        obtain ⟨hG, hH⟩ := rescaledMomentPair_nonneg .standardized hq0 hq1 hν hs hr α m
        have hsum0 : 0 ≤ stdSum q ν s r α m := by simp only [stdSum]; linarith
        have hrem1 : (rescaledMomentPair .standardized q ν s r α m).1 +
            (rareVar q - 3) * (rescaledMomentPair .standardized q ν s r α m).2 + ν ≤
            stdSum q ν s r α m + ν := by simp only [stdSum]; nlinarith
        have hrem2 := (mul_le_mul_of_nonneg_left hrem1 (by positivity :
            0 ≤ rareVar q ^ 2 * α ^ 2)).trans (mul_le_mul_of_nonneg_right
              (by nlinarith : rareVar q ^ 2 * α ^ 2 ≤ 3 * rareVar q) (by linarith))
        have h1 := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hd hb0] :
          1 - rareVar q * limitingDecayRate α ≤ 1 + 3 * rareVar q) hsum0
        have hbα : rareVar q * α ^ 2 ≤ 9 * rareVar q := by
          linarith only [mul_le_mul_of_nonneg_left hα9 hb0]
        have h2 := mul_le_mul_of_nonneg_right hbα hν
        have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (6 * rareVar q))
          (by linarith : 0 ≤ stdSum q ν s r α m + 2 * ν)
        have hprod : Real.exp (6 * rareVar q) * (Real.exp (6 * (m : ℝ) * rareVar q) *
            (initialSubgroupSignal s r + 2 * ν)) = Real.exp (6 * ((m + 1 : ℕ) : ℝ) * rareVar q) *
            (initialSubgroupSignal s r + 2 * ν) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        linarith only [stdSum_succ_eq q ν s r α m, hrem2, h1, h2, h3,
          mul_le_mul_of_nonneg_left ih (Real.exp_pos (6 * rareVar q)).le, hprod]
  have hjT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hb0).trans hkT
  linarith only [hind j, mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith : 6 * (j : ℝ) * rareVar q ≤ 6 * T₁)) hv0, hν]

private lemma stdSum_approx_ind {q ν s r α T₁ Wmax M₀ M₁ K : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3)
    (hWmax : (initialSubgroupSignal s r + 2 * ν) * Real.exp (6 * T₁) ≤ Wmax)
    (hM₀ : (initialSubgroupSignal s r + 9 * ν * T₁) * Real.exp (3 * T₁) ≤ M₀)
    (hM₁ : 3 * M₀ + 9 * ν ≤ M₁) (hK : 9 * (4 * Wmax + ν) + 3 * M₁ ≤ K)
    (hK0 : 0 ≤ K) {k j : ℕ} (hjk : j ≤ k) (hkT : (k : ℝ) * rareVar q ≤ T₁) :
    |stdSum q ν s r α j - 2 * limitingTrajectoryStd s r ν α ((j : ℝ) * rareVar q)| ≤
      (j : ℝ) * K * rareVar q ^ 2 * Real.exp (3 * (j : ℝ) * rareVar q) := by
  have hb0 := rareVar_nonneg hq0 hq1; have hb4 := rareVar_le_quarter q
  have hd := abs_limitingDecayRate_le_three hα0 hα3
  have hv0 : 0 ≤ initialSubgroupSignal s r := by rw [initialSubgroupSignal_def]; positivity
  have hWmax0 : 0 ≤ Wmax := (mul_nonneg (by linarith) (Real.exp_pos _).le).trans hWmax
  have hα9 : α ^ 2 ≤ 9 := by nlinarith
  have hmul_bd : |1 - rareVar q * limitingDecayRate α| ≤ Real.exp (3 * rareVar q) := by
    calc |1 - rareVar q * limitingDecayRate α| ≤ |1| + |rareVar q * limitingDecayRate α| :=
          abs_sub _ _
      _ = 1 + rareVar q * |limitingDecayRate α| := by rw [abs_one, abs_mul, abs_of_nonneg hb0]
      _ ≤ 1 + 3 * rareVar q := by linarith only [mul_le_mul_of_nonneg_left hd hb0]
      _ ≤ Real.exp (3 * rareVar q) := by linarith only [Real.add_one_le_exp (3 * rareVar q)]
  let P := rescaledMomentPair .standardized q ν s r α
  let F : ℕ → ℝ := fun m ↦ 2 * limitingTrajectoryStd s r ν α ((m : ℝ) * rareVar q)
  change |stdSum q ν s r α j - F j| ≤ _
  induction j with
  | zero => simp [F, stdSum, rescaledMomentPair_zero, initialSubgroupSignal_def]; ring
  | succ j ih =>
      have hjle := Nat.le_of_succ_le hjk
      obtain ⟨hGj, hHj⟩ := rescaledMomentPair_nonneg .standardized hq0 hq1 hν hs hr α j
      have hWj := (stdSum_le hq0 hq1 hν hs hr hα0 hα3 hjle hkT).trans hWmax
      have hb3 : |rareVar q - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have hinner : |(P j).1 + (rareVar q - 3) * (P j).2 + ν| ≤ 4 * Wmax + ν := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          (by rw [abs_of_nonneg hν]))
        simp only [P, abs_mul, abs_of_nonneg hGj, abs_of_nonneg hHj]
        simp only [stdSum] at hWj; nlinarith
      have hrem_bd : |rareVar q ^ 2 * α ^ 2 * ((P j).1 + (rareVar q - 3) * (P j).2 + ν)| ≤
          9 * (4 * Wmax + ν) * rareVar q ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ rareVar q ^ 2 * α ^ 2)]
        have h2 : rareVar q ^ 2 * α ^ 2 ≤ 9 * rareVar q ^ 2 := by
          linarith only [mul_le_mul_of_nonneg_left hα9 (sq_nonneg (rareVar q))]
        exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans
          ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
      have hcast : ((j + 1 : ℕ) : ℝ) * rareVar q = (j : ℝ) * rareVar q + rareVar q := by
        push_cast; ring
      have hjb_T : (j : ℝ) * rareVar q + rareVar q ≤ T₁ := by
        linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hb0, hcast, hkT]
      have hT0 : 0 ≤ T₁ := le_trans (by positivity) hjb_T
      have hstep := abs_affineExpFlow_step_sub_le hv0 (by positivity) (by positivity) hb0 hjb_T hd
        (c := α ^ 2 * ν)
      have hflow_eq : ∀ t, 2 * limitingTrajectoryStd s r ν α t =
          affineExpFlow (initialSubgroupSignal s r) (limitingDecayRate α) (α ^ 2 * ν) t :=
        fun t ↦ by rw [limitingTrajectoryStd_def, affineExpFlow]; ring
      have hflow_bd : |F (j + 1) - ((1 - rareVar q * limitingDecayRate α) * F j +
          rareVar q * α ^ 2 * ν)| ≤ 3 * M₁ * rareVar q ^ 2 := by
        have hct_le : (initialSubgroupSignal s r + α ^ 2 * ν * T₁) * Real.exp (3 * T₁) ≤ M₀ :=
          (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hα9 hν])
            (Real.exp_pos _).le).trans hM₀
        dsimp only [F]; rw [hcast, hflow_eq, hflow_eq, mul_assoc (rareVar q)]
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (by linarith only [mul_le_mul_of_nonneg_right hα9 hν, hct_le, hM₁]) (sq_nonneg _))
      have hdiff_eq : stdSum q ν s r α (j + 1) - F (j + 1) =
          (1 - rareVar q * limitingDecayRate α) * (stdSum q ν s r α j - F j) +
            rareVar q ^ 2 * α ^ 2 * ((P j).1 + (rareVar q - 3) * (P j).2 + ν) -
            (F (j + 1) - ((1 - rareVar q * limitingDecayRate α) * F j +
              rareVar q * α ^ 2 * ν)) := by dsimp only [P, F]; rw [stdSum_succ_eq]; ring
      have hexp : Real.exp (3 * rareVar q) * Real.exp (3 * (j : ℝ) * rareVar q) =
          Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : |(1 - rareVar q * limitingDecayRate α) * (stdSum q ν s r α j - F j)| ≤
          (j : ℝ) * K * rareVar q ^ 2 * Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) := by
        rw [abs_mul]
        refine (mul_le_mul hmul_bd (ih hjle) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
        rw [mul_left_comm (Real.exp (3 * rareVar q)), hexp]
      have hterm := le_mul_of_one_le_right (mul_nonneg hK0 (sq_nonneg (rareVar q)))
        (Real.one_le_exp_iff.mpr (by positivity) :
          1 ≤ Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q))
      have htri : |stdSum q ν s r α (j + 1) - F (j + 1)| ≤ (j : ℝ) * K * rareVar q ^ 2 *
          Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) + K * rareVar q ^ 2 := by
        rw [hdiff_eq]
        have h12 := (abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add h3 hrem_bd)) hflow_bd)
        linarith only [h12, mul_le_mul_of_nonneg_right hK (sq_nonneg (rareVar q))]
      linarith only [htri, hterm, show ((j + 1 : ℕ) : ℝ) * K * rareVar q ^ 2 *
          Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) = (j : ℝ) * K * rareVar q ^ 2 *
          Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) + K * rareVar q ^ 2 *
          Real.exp (3 * ((j + 1 : ℕ) : ℝ) * rareVar q) by push_cast; ring]

theorem uniform_approx_standardized (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ C ≥ 0, ∀ {q α : ℝ} {k : ℕ},
      0 ≤ q → q ≤ 1 / 2 → α ∈ Set.Icc (0 : ℝ) 3 → (k : ℝ) * rareVar q ≤ T₁ →
        |deterministicRareRisk .standardized q ν s r α k -
          limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q)| ≤ C * rareVar q := by
  let Wmax := (initialSubgroupSignal s r + 2 * ν) * Real.exp (6 * T₁)
  let M₀ := (initialSubgroupSignal s r + 9 * ν * T₁) * Real.exp (3 * T₁)
  let K := 9 * (4 * Wmax + ν) + 3 * (3 * M₀ + 9 * ν)
  have hv0 : 0 ≤ initialSubgroupSignal s r := by rw [initialSubgroupSignal_def]; positivity
  have hWmax : 0 ≤ Wmax := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨T₁ * K * Real.exp (3 * T₁) / 2 + 2 * Wmax, by positivity, ?_⟩
  intro q α k hq0 hq2 hα hkT
  have hq1 : q ≤ 1 := by linarith
  have hb0 := rareVar_nonneg hq0 hq1
  have hindk := stdSum_approx_ind hq0 hq1 hν hs hr hα.1 hα.2 le_rfl le_rfl le_rfl le_rfl hK
    le_rfl hkT
  have hWdiff : |stdSum q ν s r α k - 2 * limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q)| ≤
      T₁ * K * Real.exp (3 * T₁) * rareVar q := by
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right hkT hK)
      (Real.exp_le_exp.mpr (by linarith only [hkT] : 3 * (k : ℝ) * rareVar q ≤ 3 * T₁))
      (Real.exp_pos _).le (mul_nonneg hT hK)
    linarith only [hindk, mul_le_mul_of_nonneg_right h3 hb0,
      show (k : ℝ) * K * rareVar q ^ 2 * Real.exp (3 * (k : ℝ) * rareVar q) =
        ((k : ℝ) * rareVar q * K) * Real.exp (3 * (k : ℝ) * rareVar q) * rareVar q by ring]
  obtain ⟨hGk, hHk⟩ := rescaledMomentPair_nonneg .standardized hq0 hq1 hν hs hr α k
  have hHk_le : (rescaledMomentPair .standardized q ν s r α k).2 ≤ Wmax := by
    have hWk := stdSum_le hq0 hq1 hν hs hr hα.1 hα.2 le_rfl hkT
    simp only [stdSum] at hWk; linarith only [hGk, hWk]
  have h1 : |(stdSum q ν s r α k - 2 * limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q)) /
      2| ≤ (T₁ * K * Real.exp (3 * T₁) / 2) * rareVar q := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hWdiff]
  have h2 : |((1 - rareWeight q) / 2) * (rescaledMomentPair .standardized q ν s r α k).2| ≤
      2 * Wmax * rareVar q := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [one_sub_rareWeight_nonneg hq0 hq1]) hHk)]
    exact (mul_le_mul (by linarith only [one_sub_rareWeight_le_four_mul_rareVar hq0 hq2] :
      (1 - rareWeight q) / 2 ≤ 2 * rareVar q) hHk_le hHk (by linarith only [hb0])).trans_eq
      (by ring)
  rw [show deterministicRareRisk .standardized q ν s r α k -
        limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q) =
      (stdSum q ν s r α k - 2 * limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q)) / 2 -
        ((1 - rareWeight q) / 2) * (rescaledMomentPair .standardized q ν s r α k).2 by
    rw [deterministicRareRisk_def, stdSum]; ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Papers.arxiv_2610_16845

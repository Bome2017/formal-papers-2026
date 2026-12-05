module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2610_10860.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Total Variation Function, Thresholds, and Rademacher Product Measure

Formalization of Section 4.1 (`eq:Bk-definition`, `eq:Bk-inverse`), the likelihood-ratio
threshold $h(a)$, lattice cutoffs $j_k(a)$ and $r_k(a)$, and the Rademacher product law $P_a$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_10860

/-! ### 1. Binomial total variation function $B_k(a)$ and its generalized inverse $B_k^{-1}(b)$ -/

section RademacherBlockTV

/-- The $k$-trial Rademacher total variation function
$B_k(a) := 2^{-k-1} \sum_{j=0}^k \binom{k}{j} |(1+a)^j (1-a)^{k-j} - 1|$. -/
noncomputable def rademacherBlockTV (k : ℕ) (a : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ) - 1) *
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * |(1 + a) ^ j * (1 - a) ^ (k - j) - 1|

lemma rademacherBlockTV_def (k : ℕ) (a : ℝ) :
    rademacherBlockTV k a = (2 : ℝ) ^ (-(k : ℤ) - 1) *
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * |(1 + a) ^ j * (1 - a) ^ (k - j) - 1| := by
  rw [rademacherBlockTV]

lemma rademacherBlockTV_nonneg (k : ℕ) (a : ℝ) : 0 ≤ rademacherBlockTV k a := by
  rw [rademacherBlockTV_def]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

@[simp, grind =]
lemma rademacherBlockTV_zero (k : ℕ) : rademacherBlockTV k 0 = 0 := by
  rw [rademacherBlockTV_def]; simp

theorem rademacherBlockTV_continuous (k : ℕ) : Continuous (rademacherBlockTV k) := by
  rw [show rademacherBlockTV k = fun a : ℝ ↦ (2 : ℝ) ^ (-(k : ℤ) - 1) *
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * |(1 + a) ^ j * (1 - a) ^ (k - j) - 1| from
    funext (rademacherBlockTV_def k)]
  fun_prop

/-- Generalized inverse $B_k^{-1}(b) := \inf \{a \in [0, 1) : B_k(a) \ge b\}$. -/
noncomputable def rademacherBlockTVInv (k : ℕ) (b : ℝ) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ a < 1 ∧ b ≤ rademacherBlockTV k a}

lemma rademacherBlockTVInv_def (k : ℕ) (b : ℝ) :
    rademacherBlockTVInv k b = sInf {a : ℝ | 0 ≤ a ∧ a < 1 ∧ b ≤ rademacherBlockTV k a} := by
  rw [rademacherBlockTVInv]

end RademacherBlockTV

/-! ### 2. Likelihood-ratio threshold function $h(a)$ -/

section ThresholdH

private noncomputable def thresholdWeight (u : ℝ) : ℝ := 2 / (1 - u ^ 2)

private lemma thresholdWeight_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < thresholdWeight u := by
  have : 0 < 1 - u ^ 2 := by nlinarith
  dsimp [thresholdWeight]; positivity

private lemma continuousOn_thresholdWeight {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousOn thresholdWeight (Set.Icc 0 a) := by
  refine continuousOn_const.div (continuousOn_const.sub (continuous_pow 2).continuousOn) ?_
  intro u hu; dsimp; nlinarith [hu.1, hu.2]

private lemma hasDerivAt_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 < 1 + u) (hu1 : 0 < 1 - u) :
    HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x))) (thresholdWeight u) u := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  convert ((hnum.fun_div hden hu1.ne').log (div_pos hu0 hu1).ne') using 1
  dsimp [thresholdWeight]; rw [show (1 - u ^ 2 : ℝ) = (1 + u) * (1 - u) by ring]
  field_simp [hu0.ne', hu1.ne']; ring

private lemma hasDerivAt_neg_log_one_sub_sq {u : ℝ} (h1mu : 1 - u ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ -Real.log (1 - x ^ 2)) (u * thresholdWeight u) u := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
  convert (hsub.log h1mu).neg using 1
  dsimp [thresholdWeight]; field_simp [h1mu]

private lemma integral_thresholdWeight_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫ u in (0 : ℝ)..a, thresholdWeight u = Real.log ((1 + a) / (1 - a)) := by
  have hcont : ContinuousOn (fun u ↦ Real.log ((1 + u) / (1 - u))) (Set.Icc 0 a) :=
    ContinuousOn.log ((continuousOn_const.add continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) fun u hu ↦ by dsimp; linarith [hu.2])
      fun u hu ↦ (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne'
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha0 hcont
    (fun u hu ↦ hasDerivAt_log_one_add_div_one_sub (by linarith [hu.1]) (by linarith [hu.2]))
    ((continuousOn_thresholdWeight ha0 ha1).intervalIntegrable_of_Icc ha0)

private lemma integral_mul_thresholdWeight_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫ u in (0 : ℝ)..a, u * thresholdWeight u = -Real.log (1 - a ^ 2) := by
  have hcont : ContinuousOn (fun u ↦ -Real.log (1 - u ^ 2)) (Set.Icc 0 a) :=
    (ContinuousOn.log (continuousOn_const.sub (continuous_pow 2).continuousOn)
      fun u hu ↦ by dsimp; nlinarith [hu.1, hu.2]).neg
  have hint : IntervalIntegrable (fun u ↦ u * thresholdWeight u) volume 0 a :=
    (continuous_id.continuousOn.mul
      (continuousOn_thresholdWeight ha0 ha1)).intervalIntegrable_of_Icc ha0
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha0 hcont
    (fun u hu ↦ hasDerivAt_neg_log_one_sub_sq (by nlinarith [hu.1, hu.2] : 0 < 1 - u ^ 2).ne')
    hint

/-- Likelihood-ratio log-cutoff $h(a) := -\log(1 - a^2) / \log((1+a)/(1-a))$ for $a \ne 0$,
and $h(0) := 0$. -/
noncomputable def rademacherThresholdH (a : ℝ) : ℝ :=
  if a = 0 then 0 else -Real.log (1 - a ^ 2) / Real.log ((1 + a) / (1 - a))

lemma rademacherThresholdH_def (a : ℝ) :
    rademacherThresholdH a =
      if a = 0 then 0 else -Real.log (1 - a ^ 2) / Real.log ((1 + a) / (1 - a)) := by
  rw [rademacherThresholdH]

@[simp, grind =]
lemma rademacherThresholdH_zero : rademacherThresholdH 0 = 0 := by
  simp [rademacherThresholdH_def]

lemma rademacherThresholdH_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    rademacherThresholdH a = -Real.log (1 - a ^ 2) / Real.log ((1 + a) / (1 - a)) := by
  rw [rademacherThresholdH_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

lemma rademacherThresholdH_of_pos {a : ℝ} (ha : 0 < a) :
    rademacherThresholdH a = -Real.log (1 - a ^ 2) / Real.log ((1 + a) / (1 - a)) :=
  rademacherThresholdH_of_ne_zero ha.ne'

private lemma integral_thresholdWeight_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < ∫ u in (0 : ℝ)..a, thresholdWeight u :=
  intervalIntegral.integral_pos ha0 (continuousOn_thresholdWeight ha0.le ha1)
    (fun _ hu ↦ (thresholdWeight_pos hu.1.le (hu.2.trans_lt ha1)).le)
    ⟨0, ⟨le_rfl, ha0.le⟩, thresholdWeight_pos le_rfl (ha0.trans ha1)⟩

/-- Strict positivity of $\log((1+a)/(1-a))$ for $0 < a < 1$. -/
lemma log_one_add_div_one_sub_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < Real.log ((1 + a) / (1 - a)) := by
  rw [← integral_thresholdWeight_eq ha0.le ha1]
  exact integral_thresholdWeight_pos ha0 ha1

/-- Bounds $a/2 \le h(a) < a$ on $(0, 1)$. -/
theorem rademacherThresholdH_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a / 2 ≤ rademacherThresholdH a ∧ rademacherThresholdH a < a := by
  have hD_pos := integral_thresholdWeight_pos ha0 ha1
  have hD_int : IntervalIntegrable thresholdWeight volume 0 a :=
    (continuousOn_thresholdWeight ha0.le ha1).intervalIntegrable_of_Icc ha0.le
  have hN_int : IntervalIntegrable (fun u ↦ u * thresholdWeight u) volume 0 a :=
    (continuous_id.continuousOn.mul
      (continuousOn_thresholdWeight ha0.le ha1)).intervalIntegrable_of_Icc ha0.le
  have hdiv_eq : rademacherThresholdH a =
      (∫ u in (0 : ℝ)..a, u * thresholdWeight u) /
        (∫ u in (0 : ℝ)..a, thresholdWeight u) := by
    rw [rademacherThresholdH_of_pos ha0, integral_mul_thresholdWeight_eq ha0.le ha1,
      integral_thresholdWeight_eq ha0.le ha1]
  have hlt : rademacherThresholdH a < a := by
    rw [hdiv_eq, div_lt_iff₀ hD_pos]
    have hdiff_pos : 0 < ∫ u in (0 : ℝ)..a, (a - u) * thresholdWeight u :=
      intervalIntegral.integral_pos ha0
        ((continuousOn_const.sub continuousOn_id).mul (continuousOn_thresholdWeight ha0.le ha1))
        (fun _ hu ↦ mul_nonneg (sub_nonneg.mpr hu.2)
          (thresholdWeight_pos hu.1.le (hu.2.trans_lt ha1)).le)
        ⟨0, ⟨le_rfl, ha0.le⟩,
          mul_pos (sub_pos.mpr ha0) (thresholdWeight_pos le_rfl (ha0.trans ha1))⟩
    have hid : ∫ u in (0 : ℝ)..a, (a - u) * thresholdWeight u =
        a * (∫ u in (0 : ℝ)..a, thresholdWeight u) -
          ∫ u in (0 : ℝ)..a, u * thresholdWeight u := by
      rw [show (fun u ↦ (a - u) * thresholdWeight u) =
          fun u ↦ a * thresholdWeight u - u * thresholdWeight u from funext fun _ ↦ by ring,
        intervalIntegral.integral_sub (hD_int.const_mul a) hN_int,
        intervalIntegral.integral_const_mul]
    linarith
  have hge : a / 2 ≤ rademacherThresholdH a := by
    rw [hdiv_eq, le_div_iff₀ hD_pos]
    have hcont : ContinuousOn (fun u ↦ (u - a / 2) * thresholdWeight u) (Set.Icc 0 a) :=
      (continuousOn_id.sub continuousOn_const).mul (continuousOn_thresholdWeight ha0.le ha1)
    have hc1 : IntervalIntegrable (fun u ↦ (u - a / 2) * thresholdWeight u) volume 0 (a / 2) :=
      (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    have hc1' : IntervalIntegrable (fun u ↦ (u - a / 2) * thresholdWeight u) volume (a / 2) a :=
      (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hc1 hc1').symm
    have hcomp : ∫ u in (a / 2)..a, (u - a / 2) * thresholdWeight u =
        ∫ u in (0 : ℝ)..(a / 2), (a / 2 - u) * thresholdWeight (a - u) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun v ↦ (v - a / 2) * thresholdWeight v) a (a := 0) (b := a / 2)
      simp only [sub_zero, show a - a / 2 = a / 2 by ring] at hsub
      rw [← hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hc2 : IntervalIntegrable
        (fun u ↦ (a / 2 - u) * thresholdWeight (a - u)) volume 0 (a / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) <|
        (continuousOn_const.sub continuousOn_id).mul <|
          continuousOn_const.div
            (continuousOn_const.sub
              ((continuousOn_const.sub continuousOn_id).pow 2))
            fun u hu ↦ by
              dsimp; nlinarith [hu.1, hu.2]
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(a / 2),
        (a / 2 - u) * (thresholdWeight (a - u) - thresholdWeight u) :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ mul_nonneg (by linarith [hu.2])
        (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by nlinarith [hu.1, hu.2])
          (by nlinarith [hu.1, hu.2])))
    have hid : (∫ u in (0 : ℝ)..a, u * thresholdWeight u) -
        (a / 2) * (∫ u in (0 : ℝ)..a, thresholdWeight u) =
        ∫ u in (0 : ℝ)..(a / 2),
          (a / 2 - u) * (thresholdWeight (a - u) - thresholdWeight u) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hN_int (hD_int.const_mul (a / 2)),
        show (fun u ↦ u * thresholdWeight u - a / 2 * thresholdWeight u) =
          fun u ↦ (u - a / 2) * thresholdWeight u from funext fun _ ↦ by ring,
        hsplit, hcomp, ← intervalIntegral.integral_add hc1 hc2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  exact ⟨hge, hlt⟩

lemma rademacherThresholdH_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < rademacherThresholdH a :=
  lt_of_lt_of_le (by linarith) (rademacherThresholdH_bounds ha0 ha1).1

lemma rademacherThresholdH_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ rademacherThresholdH a := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simp
  · exact (rademacherThresholdH_pos ha0' ha1).le

lemma rademacherThresholdH_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    rademacherThresholdH a < 1 := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simp
  · exact (rademacherThresholdH_bounds ha0' ha1).2.trans ha1

/-- Continuity of $h$ on $[0, 1)$. -/
theorem rademacherThresholdH_continuousOn : ContinuousOn rademacherThresholdH (Set.Ico 0 1) := by
  intro a ha
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun x hx hxd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hxd
    rw [rademacherThresholdH_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (rademacherThresholdH_nonneg hx.1 hx.2)]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa using hε
    · exact (rademacherThresholdH_bounds hx0 hx.2).2.trans (hxd.trans_le (min_le_right _ _))
  · have hcont : ContinuousAt
        (fun x ↦ -Real.log (1 - x ^ 2) / Real.log ((1 + x) / (1 - x))) a :=
      (((continuousAt_const.sub (continuousAt_id.pow 2)).log
          (by dsimp; nlinarith [ha0, ha.2])).neg).div
        (((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (by dsimp; linarith [ha.2])).log
          (by dsimp; exact (div_pos (by linarith) (by linarith [ha.2])).ne'))
        (log_one_add_div_one_sub_pos ha0 ha.2).ne'
    have heq : rademacherThresholdH =ᶠ[𝓝[Set.Ico (0 : ℝ) 1] a]
        fun x ↦ -Real.log (1 - x ^ 2) / Real.log ((1 + x) / (1 - x)) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ha0, ha.2⟩)] with x hx
      exact rademacherThresholdH_of_pos hx.1
    exact hcont.continuousWithinAt.congr_of_eventuallyEq heq (rademacherThresholdH_of_pos ha0)

/-- Strict monotonicity of $h$ on $[0, 1)$. -/
theorem rademacherThresholdH_strictMonoOn :
    StrictMonoOn rademacherThresholdH (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) rademacherThresholdH_continuousOn
    fun a ha ↦ ?_
  rw [interior_Ico] at ha
  have hlog_pos := log_one_add_div_one_sub_pos ha.1 ha.2
  have hN := hasDerivAt_neg_log_one_sub_sq (u := a) (by nlinarith [ha.1, ha.2] : 1 - a ^ 2 ≠ 0)
  have hD := hasDerivAt_log_one_add_div_one_sub (u := a) (by linarith [ha.1]) (by linarith [ha.2])
  have hev : (fun x ↦ -Real.log (1 - x ^ 2) / Real.log ((1 + x) / (1 - x))) =ᶠ[𝓝 a]
      rademacherThresholdH := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact (rademacherThresholdH_of_pos hx.1).symm
  rw [((hN.fun_div hD hlog_pos.ne').congr_of_eventuallyEq hev.symm).deriv]
  have hw := thresholdWeight_pos ha.1.le ha.2
  have ha_gt := (rademacherThresholdH_bounds ha.1 ha.2).2
  rw [rademacherThresholdH_of_pos ha.1, div_lt_iff₀ hlog_pos] at ha_gt
  exact div_pos (by nlinarith) (sq_pos_of_pos hlog_pos)

end ThresholdH

/-! ### 3. Lattice thresholds $j_k(a)$, $r_k(a)$ and Rademacher product measure -/

section RademacherMeasure

/-- Upper-tail binomial cutoff $j_k(a) := \lfloor (k + k h(a))/2 \rfloor + 1$. -/
noncomputable def rademacherBinomThreshold (k : ℕ) (a : ℝ) : ℕ :=
  Int.toNat (⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ + 1)

lemma rademacherBinomThreshold_def (k : ℕ) (a : ℝ) :
    rademacherBinomThreshold k a =
      Int.toNat (⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ + 1) := by
  rw [rademacherBinomThreshold]

/-- Lattice threshold $r_k(a) := 2 j_k(a) - k \in \{-k, -k+2, \ldots, k\}$. -/
noncomputable def rademacherLatticeThreshold (k : ℕ) (a : ℝ) : ℤ :=
  2 * (rademacherBinomThreshold k a : ℤ) - (k : ℤ)

lemma rademacherLatticeThreshold_def (k : ℕ) (a : ℝ) :
    rademacherLatticeThreshold k a = 2 * (rademacherBinomThreshold k a : ℤ) - (k : ℤ) := by
  rw [rademacherLatticeThreshold]

lemma rademacherBinomThreshold_ge_one {k : ℕ} (_hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    1 ≤ rademacherBinomThreshold k a := by
  rw [rademacherBinomThreshold_def]
  have hfl : 0 ≤ ⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (rademacherThresholdH_nonneg ha0 ha1))) (by norm_num))
  omega

lemma rademacherBinomThreshold_le {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    rademacherBinomThreshold k a ≤ k := by
  rw [rademacherBinomThreshold_def]
  have hh1 := rademacherThresholdH_lt_one ha0 ha1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfl_lt : ⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ < (k : ℤ) :=
    Int.floor_lt.mpr
      (by exact_mod_cast (by nlinarith : ((k : ℝ) + k * rademacherThresholdH a) / 2 < k))
  omega

lemma rademacherLatticeThreshold_gt {k : ℕ} (_hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (k : ℝ) * rademacherThresholdH a < (rademacherLatticeThreshold k a : ℝ) := by
  rw [rademacherLatticeThreshold_def, rademacherBinomThreshold_def]
  have hh0 := rademacherThresholdH_nonneg ha0 ha1
  have hfl : 0 ≤ ⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  rw [Int.toNat_of_nonneg (by omega)]
  have hlt := Int.lt_floor_add_one (((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2)
  push_cast; linarith

lemma rademacherLatticeThreshold_least {k : ℕ} (_hk : 1 ≤ k) {a : ℝ} (_ha0 : 0 ≤ a)
    (_ha1 : a < 1) {j : ℕ}
    (hgt : (k : ℝ) * rademacherThresholdH a < (2 * (j : ℤ) - (k : ℤ) : ℝ)) :
    rademacherBinomThreshold k a ≤ j ∧
      rademacherLatticeThreshold k a ≤ 2 * (j : ℤ) - (k : ℤ) := by
  push_cast at hgt
  have hfl : ⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ < (j : ℤ) :=
    Int.floor_lt.mpr
      (by exact_mod_cast (by linarith : ((k : ℝ) + k * rademacherThresholdH a) / 2 < j))
  rw [rademacherLatticeThreshold_def, rademacherBinomThreshold_def]
  omega

lemma rademacherBinomThreshold_mono {k : ℕ} {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ico (0 : ℝ) 1) (hab : a ≤ b) :
    rademacherBinomThreshold k a ≤ rademacherBinomThreshold k b := by
  rw [rademacherBinomThreshold_def, rademacherBinomThreshold_def]
  have hh := rademacherThresholdH_strictMonoOn.monotoneOn ha hb hab
  have hfl := Int.floor_mono (show ((k : ℝ) + k * rademacherThresholdH a) / 2 ≤
    ((k : ℝ) + k * rademacherThresholdH b) / 2 by gcongr)
  omega

lemma rademacherMeanUnit_mem_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 + a) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩

/-- Coordinate Bernoulli product measure $P_a$ on `Fin k → Bool` corresponding to $k$ i.i.d.
Rademacher variables of mean $a \in [0, 1)$, where `true` represents $+1$ and `false` represents
$-1$. -/
noncomputable def rademacherSignMeasure (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Measure (Fin k → Bool) :=
  Measure.pi fun _ : Fin k ↦
    bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩

lemma rademacherSignMeasure_def (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    rademacherSignMeasure k a ha0 ha1 =
      Measure.pi fun _ : Fin k ↦
        bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩ := by
  rw [rademacherSignMeasure]

instance instIsProbabilityMeasureRademacherSignMeasure (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a < 1) : IsProbabilityMeasure (rademacherSignMeasure k a ha0 ha1) := by
  rw [rademacherSignMeasure_def]; infer_instance

/-- Number of $+1$ (`true`) coordinates $X = (k + S)/2$. -/
def rademacherPlusCount (k : ℕ) (x : Fin k → Bool) : ℕ := ∑ i : Fin k, if x i then 1 else 0

lemma rademacherPlusCount_def (k : ℕ) (x : Fin k → Bool) :
    rademacherPlusCount k x = ∑ i : Fin k, if x i then 1 else 0 := by rw [rademacherPlusCount]

lemma rademacherPlusCount_le (k : ℕ) (x : Fin k → Bool) : rademacherPlusCount k x ≤ k := by
  rw [rademacherPlusCount_def]
  calc ∑ i : Fin k, (if x i then (1 : ℕ) else 0)
      ≤ ∑ _i : Fin k, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ by cases x i <;> decide
    _ = k := by simp

/-- Rademacher signed sum $S = \sum_{i=1}^k Z_i \in \mathbb{Z}$. -/
def rademacherSignedSum (k : ℕ) (x : Fin k → Bool) : ℤ :=
  ∑ i : Fin k, if x i then (1 : ℤ) else -1

lemma rademacherSignedSum_def (k : ℕ) (x : Fin k → Bool) :
    rademacherSignedSum k x = ∑ i : Fin k, if x i then (1 : ℤ) else -1 := by
  rw [rademacherSignedSum]

lemma rademacherSignedSum_eq (k : ℕ) (x : Fin k → Bool) :
    rademacherSignedSum k x = 2 * (rademacherPlusCount k x : ℤ) - (k : ℤ) := by
  rw [rademacherSignedSum_def, rademacherPlusCount_def]
  have hpt (i : Fin k) : (if x i then (1 : ℤ) else -1) =
      2 * ((if x i then (1 : ℕ) else 0 : ℕ) : ℤ) - 1 := by cases x i <;> decide
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- Real-valued singleton mass of `bernoulliMeasure true false p`. -/
lemma bernoulliMeasure_true_false_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b <;> simp

lemma rademacherSignMeasure_real_singleton (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (x : Fin k → Bool) :
    (rademacherSignMeasure k a ha0 ha1).real {x} =
      (2 : ℝ) ^ (-(k : ℤ)) *
        (1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x) := by
  rw [rademacherSignMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm (i : Fin k) :
      ((bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩)
        {x i}).toReal = if x i then (1 + a) / 2 else (1 - a) / 2 := by
    rw [← Measure.real_def, bernoulliMeasure_true_false_singleton]
    cases x i
    · simp; ring
    · simp
  simp_rw [hterm]
  set S := Finset.univ.filter (fun i : Fin k ↦ x i = true)
  have hcard : S.card = rademacherPlusCount k x := by
    rw [rademacherPlusCount_def, Finset.card_filter]
  have hcardc : Sᶜ.card = k - rademacherPlusCount k x := by
    have htot := Finset.card_add_card_compl S; rw [Fintype.card_fin, hcard] at htot; omega
  have hprod : ∏ i : Fin k, (if x i then (1 + a) / 2 else (1 - a) / 2) =
      ((1 + a) / 2) ^ rademacherPlusCount k x *
        ((1 - a) / 2) ^ (k - rademacherPlusCount k x) := by
    rw [← Finset.prod_mul_prod_compl S]
    have hp1 : ∏ i ∈ S, (if x i then (1 + a) / 2 else (1 - a) / 2) =
        ((1 + a) / 2) ^ rademacherPlusCount k x := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
    have hp2 : ∏ i ∈ Sᶜ, (if x i then (1 + a) / 2 else (1 - a) / 2) =
        ((1 - a) / 2) ^ (k - rademacherPlusCount k x) := by
      rw [← hcardc, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [hp1, hp2]
  have hpow2 : (2 : ℝ) ^ rademacherPlusCount k x * (2 : ℝ) ^ (k - rademacherPlusCount k x) =
      (2 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le (rademacherPlusCount_le k x)]
  rw [hprod, div_pow, div_pow, zpow_neg, zpow_natCast]
  calc (((1 + a) ^ rademacherPlusCount k x / (2 : ℝ) ^ rademacherPlusCount k x) *
        ((1 - a) ^ (k - rademacherPlusCount k x) / (2 : ℝ) ^ (k - rademacherPlusCount k x)))
      = ((1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x)) /
          ((2 : ℝ) ^ rademacherPlusCount k x * (2 : ℝ) ^ (k - rademacherPlusCount k x)) := by
        ring
    _ = ((2 : ℝ) ^ k)⁻¹ * (1 + a) ^ rademacherPlusCount k x *
          (1 - a) ^ (k - rademacherPlusCount k x) := by rw [hpow2]; ring

lemma rademacherSignMeasure_zero_real_singleton (k : ℕ) (x : Fin k → Bool) :
    (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {x} = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [rademacherSignMeasure_real_singleton]; simp

lemma rademacherPlusCount_hasLaw_binomial (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    HasLaw (rademacherPlusCount k)
      (ProbabilityTheory.binomial k ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩)
      (rademacherSignMeasure k a ha0 ha1) := by
  set p : unitInterval := ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩
  have hind : iIndepFun (fun (i : Fin k) (x : Fin k → Bool) ↦ if x i then (1 : ℕ) else 0)
      (rademacherSignMeasure k a ha0 ha1) :=
    (iIndepFun_pi (μ := fun _ : Fin k ↦ bernoulliMeasure true false p)
      (fun _ ↦ aemeasurable_id)).comp (fun _ b ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  have hmarg (i : Fin k) : HasLaw (fun x : Fin k → Bool ↦ if x i then (1 : ℕ) else 0)
      (bernoulliMeasure (1 : ℕ) 0 p) (rademacherSignMeasure k a ha0 ha1) := by
    have hcoord :=
      (measurePreserving_eval (fun _ : Fin k ↦ bernoulliMeasure true false p) i).hasLaw
    have hmap : HasLaw (fun b : Bool ↦ if b then (1 : ℕ) else 0)
        (bernoulliMeasure (1 : ℕ) 0 p) (bernoulliMeasure true false p) :=
      ⟨Measurable.of_discrete.aemeasurable, by
        simp [map_bernoulliMeasure true false (fun b : Bool ↦ if b then (1 : ℕ) else 0) p]⟩
    exact hmap.comp hcoord
  have he : HasLaw (fun x : Fin k → Bool ↦ ∑ i : Fin k, if x i then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k p) (rademacherSignMeasure k a ha0 ha1) := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hmarg
  convert he using 1; exact funext (rademacherPlusCount_def k)

end RademacherMeasure

end Papers.arxiv_2610_10860

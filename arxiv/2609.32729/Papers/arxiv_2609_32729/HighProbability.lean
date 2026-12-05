/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32729.HighProbabilitySetup

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi

/-!
# High-Probability Average-Iterate Limitation Under Bounded Variance

Formalization of Section 2.2 and Appendix B (`app:hp`) of Ou and Wang: even on a fixed
infinite-horizon bounded-trajectory instance with a convex $L$-smooth one-dimensional quadratic,
conditional unbiasedness and bounded variance do not yield a polynomial average-iterate rate with
polylogarithmic confidence dependence. The lower-bound impossibility deduction
(`not_poly_polylog_conf_bound_of_hp_lower`), cascade constants, product probability space, and
oracle unbiasedness/bounded-variance proofs are established in
`Papers/arxiv_2609_32729/HighProbabilitySetup.lean`.

## Main declarations

* `Papers.arxiv_2609_32729.hp_cascade_persistent_displacement`: full Appendix B cascade witness
  constructing a fixed bounded instance with an explicit persistent-displacement event sequence
  on which all iterates are nonpositive, late iterates have magnitude at least `d₀ / 2`, the
  uniform average has magnitude at least `d₀ / 4`, and trajectories still converge to `0` almost
  surely and in expected average error.
* `Papers.arxiv_2609_32729.no_poly_avg_rate_polylog_conf_real`: scalar (`ℝ`) statement of the
  high-probability limitation theorem.
* `Papers.arxiv_2609_32729.no_poly_avg_rate_polylog_conf`: unified one-dimensional statement on
  `EuclideanSpace ℝ (Fin 1)` simultaneously for both AdaGrad-Norm and coordinate-wise AdaGrad.

## Source correspondence

* `reults.tex` Section 2.2:
  - `\label{thm:hp}`:
    `not_poly_polylog_conf_bound_of_hp_lower`, `no_poly_avg_rate_polylog_conf_real`,
    `no_poly_avg_rate_polylog_conf`.
  - `\label{rem:hp-average}`: `hp_cascade_persistent_displacement`.
  - `\label{rem:hp-confidence}`: already formalized as
    `adaGradNorm_markov_high_prob` in `Papers/arxiv_2609_32729/UpperBound.lean`.
* `appendix-new.tex` Section `\label{app:hp}`:
  - `\label{eq:hp-constants}`, and qualitative convergence verification:
    `hp_cascade_persistent_displacement`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Lower-bound event probability, horizon growth, and convergence -/

section CascadeConstruction

private def hpDesigInterval (L σ b₀ η D : ℝ) (s : ℕ) : Set ℝ :=
  let h := hpEll L b₀ η * hpDetX η D s
  let a := (hpP σ b₀ η D s / 2) * (1 + h / hpM b₀ η D s)
  let b := (hpP σ b₀ η D s / 2) * (1 - h / hpM b₀ η D s)
  if Even s then Set.Ico 0 a else Set.Ico a (a + b)

private def hpCylEvent (L σ b₀ η D : ℝ) (k : ℕ) : Set (ℕ × (ℕ → ℝ)) :=
  ({k} : Set ℕ) ×ˢ ((Finset.range (2 * k + 1) : Set ℕ).pi (hpDesigInterval L σ b₀ η D))

private def hpEvent (L σ b₀ η D : ℝ) (n : ℕ) : Set (ℕ × (ℕ → ℝ)) :=
  {ω | 2 * ω.1 + 1 = n ∧ ∀ s < n, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s}

private lemma measurableSet_hpEvent (L σ b₀ η D : ℝ) (n : ℕ) :
    MeasurableSet (hpEvent L σ b₀ η D n) := by
  have h1 : MeasurableSet {ω : ℕ × (ℕ → ℝ) | 2 * ω.1 + 1 = n} :=
    ((measurable_const.mul measurable_fst).add measurable_const) (measurableSet_singleton n)
  have h2 : MeasurableSet (⋂ s ∈ Finset.range n,
      {ω : ℕ × (ℕ → ℝ) | hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s}) :=
    MeasurableSet.biInter (Finset.countable_toSet (Finset.range n)) fun s _ ↦
      (measurable_hpOracle L σ b₀ η D s) (measurableSet_singleton _)
  convert h1.inter h2 using 1; ext ω; simp [hpEvent]

private lemma hpCylEvent_subset_hpEvent {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (k : ℕ) :
    hpCylEvent L σ b₀ η D k ⊆ hpEvent L σ b₀ η D (2 * k + 1) := by
  intro ω ⟨hk, hpi⟩; simp only [Set.mem_singleton_iff] at hk; refine ⟨by rw [hk], ?_⟩
  suffices h : ∀ t ≤ 2 * k + 1, ∀ s < t, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s from
    h (2 * k + 1) le_rfl
  intro t ht
  induction t with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | h_eq
    · exact ih (Nat.le_of_lt ht) s hlt
    · rw [h_eq]; have hpre := ih (Nat.le_of_lt ht)
      have hok := (hpState_eq L σ b₀ η D m ω).2.2.mpr hpre
      have hx : (hpState L σ b₀ η D m ω).1 = hpDetX η D m := by
        rw [(hpState_eq L σ b₀ η D m ω).1]
        exact ((hpDesignated_eq_and_bound hL hb₀ hη hD m ω).1 hpre).2
      have hact : ((hpState L σ b₀ η D m ω).2.2 && decide (m < 2 * ω.1 + 1)) = true := by
        rw [hok, hk]; simpa using ht
      have hmem := hpi m (Finset.mem_coe.mpr (Finset.mem_range.mpr ht))
      rw [hpOracle_eq_stepFn, hx, hact, hpStepFn_apply]; dsimp [hpDesigInterval] at hmem ⊢
      by_cases he : Even m
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd he hc)] at hmem
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hmem.2 hc), hpDesig_def, he.neg_one_pow, one_mul]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc he)] at hmem
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (not_lt.mpr hmem.1)),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hmem.2 hc), hpDesig_def,
          (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

private def hpPi (σ b₀ η D : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * (hpPStar σ b₀ η D / 4) ^ (2 * k + 1) /
    hpBase η D ^ ((2 * k + 1) * (2 * k))

private lemma hpPi_pos {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D)
    (k : ℕ) : 0 < hpPi σ b₀ η D k := by
  have := hpPStar_pos hσ hb₀ hη hD; have := hpBase_pos hη hD; dsimp [hpPi]; positivity

private lemma hpPi_lt_one {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D)
    (k : ℕ) : hpPi σ b₀ η D k < 1 := by
  have hp_pos := hpPStar_pos hσ hb₀ hη hD; have hp_le : hpPStar σ b₀ η D ≤ 1 / 4 := min_le_left _ _
  have hR_ge : 1 ≤ hpBase η D ^ ((2 * k + 1) * (2 * k)) := one_le_pow₀ (one_lt_hpBase hη hD).le
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq (pow_one _)
  have h2 : (hpPStar σ b₀ η D / 4) ^ (2 * k + 1) ≤ 1 / 16 :=
    ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))).trans_eq (pow_one _)
  have hnum : (1 / 2 : ℝ) ^ (k + 1) * (hpPStar σ b₀ η D / 4) ^ (2 * k + 1) ≤ 1 / 32 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1),
      pow_nonneg (by positivity : 0 ≤ hpPStar σ b₀ η D / 4) (2 * k + 1)]
  exact (div_le_self (by positivity) hR_ge).trans_lt (by linarith)

private lemma two_mul_sum_range (n : ℕ) : 2 * ∑ s ∈ Finset.range n, s = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; cases m <;> simp; ring

private lemma hpPi_le_measureReal_hpEvent {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) (k : ℕ) :
    hpPi σ b₀ η D k ≤ hpMeasure.real (hpEvent L σ b₀ η D (2 * k + 1)) := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  have : IsProbabilityMeasure hpGeom := isProb_hpGeom
  have : IsProbabilityMeasure hpUnifPi := isProb_hpUnifPi
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  refine le_trans ?_ (measureReal_mono (hpCylEvent_subset_hpEvent (σ := σ) hL hb₀ hη hD k)
    (measure_ne_top hpMeasure _))
  have hprod : hpMeasure (hpCylEvent L σ b₀ η D k) =
      hpGeom {k} * ∏ s ∈ Finset.range (2 * k + 1), hpUnif (hpDesigInterval L σ b₀ η D s) := by
    rw [hpCylEvent, hpMeasure_def, Measure.prod_prod, hpUnifPi_def, Measure.infinitePi_pi _
      fun s _ ↦ by simp only [hpDesigInterval]; split_ifs; all_goals exact measurableSet_Ico]
  have hstep : ∀ s : ℕ, ENNReal.ofReal (hpP σ b₀ η D s / 4) ≤
      hpUnif (hpDesigInterval L σ b₀ η D s) := fun s ↦ by
    have hM := hpM_pos hb₀ hη hD s; have hp := hpP_pos hσ hb₀ hη hD s
    have hd_pos := hpD₀_pos hη hD; have hp_le : hpP σ b₀ η D s ≤ 1 / 4 := min_le_left _ _
    have hdet_abs : |hpEll L b₀ η * hpDetX η D s| ≤ hpM b₀ η D s / 2 := by
      rw [abs_mul, abs_of_nonneg (hpEll_pos hL hb₀ hη).le]
      have hdet : |hpDetX η D s| ≤ hpD₀ η D := by
        by_cases he : Even s
        · simp only [hpDetX_apply, he, ↓reduceIte, abs_zero]; exact hd_pos.le
        · simp only [hpDetX_apply, he, ↓reduceIte, abs_neg, abs_of_nonneg hd_pos.le, le_refl]
      exact (mul_le_mul_of_nonneg_left hdet (hpEll_pos hL hb₀ hη).le).trans
        (hpEll_mul_hpD₀_le_hpM_half hb₀ hη hD s)
    have h_abs := abs_le.mp hdet_abs
    let h := hpEll L b₀ η * hpDetX η D s
    let a := (hpP σ b₀ η D s / 2) * (1 + h / hpM b₀ η D s)
    let b := (hpP σ b₀ η D s / 2) * (1 - h / hpM b₀ η D s)
    have hr1 : -1 / 2 ≤ h / hpM b₀ η D s := by rw [le_div_iff₀ hM]; linarith
    have hr2 : h / hpM b₀ η D s ≤ 1 / 2 := by rw [div_le_iff₀ hM]; linarith
    have ha_ge : hpP σ b₀ η D s / 4 ≤ a := by dsimp [a]; nlinarith
    have hb_ge : hpP σ b₀ η D s / 4 ≤ b := by dsimp [b]; nlinarith
    have ha_nn : 0 ≤ a := by linarith
    have hab_le : a + b ≤ 1 := by
      have : a + b = hpP σ b₀ η D s := by dsimp [a, b]; ring
      linarith
    dsimp [hpDesigInterval]
    by_cases he : Even s
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd he hc), hpUnif_Ico le_rfl ha_nn (by linarith),
        sub_zero]
      exact ENNReal.ofReal_le_ofReal ha_ge
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc he), hpUnif_Ico ha_nn (by linarith) hab_le,
        add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal hb_ge
  have hmeas_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) *
      ∏ s ∈ Finset.range (2 * k + 1), (hpP σ b₀ η D s / 4)) ≤
      hpMeasure (hpCylEvent L σ b₀ η D k) := by
    have hp_nn : ∀ s : ℕ, 0 ≤ hpP σ b₀ η D s / 4 := fun s ↦
      div_nonneg (hpP_pos hσ hb₀ hη hD s).le (by norm_num)
    rw [hprod, hpGeom_singleton, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
      ENNReal.ofReal_prod_of_nonneg fun s _ ↦ hp_nn s]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun s _ ↦ hstep s) bot_le
  have hprod_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) *
      ∏ s ∈ Finset.range (2 * k + 1), (hpP σ b₀ η D s / 4) :=
    mul_nonneg (pow_nonneg (by norm_num) _)
      (Finset.prod_nonneg fun s _ ↦ div_nonneg (hpP_pos hσ hb₀ hη hD s).le (by norm_num))
  have hreal_ge : (1 / 2 : ℝ) ^ (k + 1) * ∏ s ∈ Finset.range (2 * k + 1), (hpP σ b₀ η D s / 4) ≤
      hpMeasure.real (hpCylEvent L σ b₀ η D k) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hprod_nn]
    exact ENNReal.toReal_mono (measure_ne_top hpMeasure _) hmeas_ge
  refine le_trans ?_ hreal_ge
  have hprod_ge : (hpPStar σ b₀ η D / 4) ^ (2 * k + 1) / hpBase η D ^ ((2 * k + 1) * (2 * k)) ≤
      ∏ s ∈ Finset.range (2 * k + 1), (hpP σ b₀ η D s / 4) := by
    have hR := hpBase_pos hη hD; have hp := hpPStar_pos hσ hb₀ hη hD
    rw [show (hpPStar σ b₀ η D / 4) ^ (2 * k + 1) / hpBase η D ^ ((2 * k + 1) * (2 * k)) =
        ∏ s ∈ Finset.range (2 * k + 1), ((hpPStar σ b₀ η D / 4) / hpBase η D ^ (2 * s)) by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, two_mul_sum_range (2 * k + 1),
        Nat.add_sub_cancel]]
    exact Finset.prod_le_prod₀ (fun s _ ↦ by positivity) fun s _ ↦ by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (hpPStar_mul_inv_pow_le_hpP hσ hb₀ hη hD s) (by norm_num)
  calc hpPi σ b₀ η D k = (1 / 2 : ℝ) ^ (k + 1) *
          ((hpPStar σ b₀ η D / 4) ^ (2 * k + 1) / hpBase η D ^ ((2 * k + 1) * (2 * k))) := by
        dsimp [hpPi]; ring
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) * ∏ s ∈ Finset.range (2 * k + 1), (hpP σ b₀ η D s / 4) :=
        mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg (by norm_num) _)

private lemma hpEvent_iter_and_avg_bounds {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) {k T : ℕ} (hT_ge : 2 * (2 * k + 1) ≤ T)
    (hT_rate : η * hpEll L b₀ η * (T : ℝ) / (b₀ * hpBase η D ^ (2 * k + 1)) ≤ 1 / 2)
    {ω : ℕ × (ℕ → ℝ)} (hω : ω ∈ hpEvent L σ b₀ η D (2 * k + 1)) :
    let g := hpOracle L σ b₀ η D; let x := adaGradNormIter η b₀ 0 g
    (∀ t, x t ω ≤ 0) ∧ (∀ t ∈ Finset.Ico (2 * k + 1) T, hpD₀ η D / 2 ≤ -x t ω) ∧
      hpD₀ η D / 4 ≤ -avgIter x T ω ∧
      hpEll L b₀ η * hpD₀ η D ^ 2 / 32 ≤ (hpEll L b₀ η / 2) * (avgIter x T ω) ^ 2 := by
  let g := hpOracle L σ b₀ η D; let x := adaGradNormIter η b₀ 0 g; let b := adaGradNormAccum b₀ g
  let n := 2 * k + 1
  have hd_pos := hpD₀_pos hη hD; have hR_pos := hpBase_pos hη hD
  have h_ell_pos := hpEll_pos hL hb₀ hη; have h_ell_le := hpEll_mul_eta_div_le (L := L) hb₀ hη
  have hb_n : b n ω = b₀ * hpBase η D ^ n := ((hpDesignated_eq_and_bound hL hb₀ hη hD n ω).1 hω.2).1
  have hx_n : x n ω = -hpD₀ η D := by
    have hodd : ¬ Even n := by simp [n]
    simpa [hpDetX_apply, hodd] using ((hpDesignated_eq_and_bound hL hb₀ hη hD n ω).1 hω.2).2
  let step := η * hpEll L b₀ η / (b₀ * hpBase η D ^ n)
  have hstep_le : step ≤ 1 / 2 := (div_le_div_of_nonneg_left (by positivity) hb₀
    (by have := one_le_pow₀ (one_lt_hpBase hη hD).le (n := n); nlinarith)).trans h_ell_le
  have hg_after : ∀ s, n ≤ s → g s ω = hpEll L b₀ η * x s ω := fun s hs ↦ by
    have hact_f : decide (s < 2 * ω.1 + 1) = false := by
      rw [hω.1, decide_eq_false_iff_not]; omega
    dsimp only [g, x]
    rw [hpOracle_eq_stepFn, hact_f, Bool.and_false, hpStepFn_apply,
      ite_eq_right_iff.mpr (by simp), (hpState_eq L σ b₀ η D s ω).1]
  have h_after : ∀ m : ℕ, hpD₀ η D * (1 - step) ^ m ≤ -x (n + m) ω := fun m ↦ by
    induction m with
    | zero => simp only [add_zero, pow_zero, mul_one, hx_n, neg_neg, le_refl]
    | succ j ih =>
      have hle : n ≤ n + j := Nat.le_add_right n j
      have hb_ge_n : b₀ * hpBase η D ^ n ≤ b (n + j + 1) ω := by
        rw [← hb_n]; exact adaGradNormAccum_mono b₀ g ω (Nat.le_succ_of_le hle)
      have hb_pos := adaGradNormAccum_pos hb₀ g (n + j + 1) ω
      have hc_step : 1 - step ≤ 1 - η * hpEll L b₀ η / b (n + j + 1) ω := by
        linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ η * hpEll L b₀ η)
          (by positivity) hb_ge_n]
      have hx_step : -x (n + j + 1) ω =
          (1 - η * hpEll L b₀ η / b (n + j + 1) ω) * (-x (n + j) ω) := by
        have h1 : x (n + j + 1) ω = x (n + j) ω - (η / b (n + j + 1) ω) * g (n + j) ω := rfl
        rw [h1, hg_after (n + j) hle]; ring
      rw [← add_assoc, hx_step, pow_succ, ← mul_assoc]
      have hc1 : 0 ≤ 1 - step := by linarith
      have ih_nn : 0 ≤ -x (n + j) ω := (mul_nonneg hd_pos.le (pow_nonneg hc1 j)).trans ih
      exact (mul_le_mul_of_nonneg_right ih hc1).trans
        ((mul_le_mul_of_nonneg_left hc_step ih_nn).trans_eq (mul_comm _ _))
  have hx_nonpos : ∀ t, x t ω ≤ 0 := fun t ↦ by
    rcases le_or_gt t n with htn | hnt
    · dsimp only [x]
      rw [((hpDesignated_eq_and_bound hL hb₀ hη hD t ω).1
        fun s hs ↦ hω.2 s (lt_of_lt_of_le hs htn)).2]
      by_cases he : Even t <;> simp [hpDetX_apply, he, hd_pos.le]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnt.le; rw [hm]
      linarith [h_after m, mul_nonneg hd_pos.le (pow_nonneg (by linarith : 0 ≤ 1 - step) m)]
  have hlate : ∀ t ∈ Finset.Ico n T, hpD₀ η D / 2 ≤ -x t ω := fun t ht ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp ht).1
    have hm_le : m ≤ T := by have hlt := (Finset.mem_Ico.mp ht).2; rw [hm] at hlt; omega
    have hbern := one_add_mul_le_pow (a := -step) (by linarith) m
    rw [← sub_eq_add_neg] at hbern
    have h1 : 1 / 2 ≤ 1 - (T : ℝ) * step := by
      rw [show (T : ℝ) * step = η * hpEll L b₀ η * (T : ℝ) / (b₀ * hpBase η D ^ n) by
        dsimp [step]; ring]
      linarith
    have h2 : (m : ℝ) * step ≤ (T : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (by positivity)
    have hpow : 1 / 2 ≤ (1 - step) ^ m := by linarith
    rw [hm]
    exact ((mul_le_mul_of_nonneg_left hpow hd_pos.le).trans_eq' (by ring)).trans (h_after m)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsum_range := (Finset.sum_range_add_sum_Ico (fun t ↦ -x t ω) (by omega : n ≤ T)).symm
  have hsum_pre : 0 ≤ ∑ t ∈ Finset.range n, (-x t ω) :=
    Finset.sum_nonneg fun t _ ↦ neg_nonneg.mpr (hx_nonpos t)
  have hsum_late : ((T - n : ℕ) : ℝ) * (hpD₀ η D / 2) ≤ ∑ t ∈ Finset.Ico n T, (-x t ω) :=
    (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] :
      ((T - n : ℕ) : ℝ) * (hpD₀ η D / 2) = ∑ _ ∈ Finset.Ico n T, (hpD₀ η D / 2)).trans_le
      (Finset.sum_le_sum hlate)
  have hcard_ge : (T : ℝ) / 2 ≤ ((T - n : ℕ) : ℝ) := by
    have : (T : ℝ) ≤ 2 * ((T - n : ℕ) : ℝ) := by exact_mod_cast (by omega : T ≤ 2 * (T - n))
    linarith
  have havg_ge : hpD₀ η D / 4 ≤ -avgIter x T ω := by
    rw [avgIter_def, smul_eq_mul, ← mul_neg, ← Finset.sum_neg_distrib, hsum_range]
    have h_low := (mul_le_mul_of_nonneg_right hcard_ge (by positivity)).trans hsum_late
    calc hpD₀ η D / 4 = (T : ℝ)⁻¹ * ((T : ℝ) / 2 * (hpD₀ η D / 2)) := by
          field_simp [hT_pos.ne']; norm_num
      _ ≤ (T : ℝ)⁻¹ * (∑ t ∈ Finset.range n, (-x t ω) + ∑ t ∈ Finset.Ico n T, (-x t ω)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hT_pos.le)
  have hsq : (hpD₀ η D / 4) ^ 2 ≤ (avgIter x T ω) ^ 2 := by
    simpa [neg_sq] using pow_le_pow_left₀ (by positivity) havg_ge 2
  exact ⟨hx_nonpos, hlate, havg_ge, by
    linarith [mul_le_mul_of_nonneg_left hsq (div_nonneg h_ell_pos.le zero_le_two)]⟩

private lemma hpHorizons_exist {L b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) :
    ∃ (S N₀ : ℕ), 1 ≤ S ∧ 2 ≤ hpBase η D ^ S ∧
      ∀ m : ℕ,
        let n := 2 * (N₀ + S * m) + 1; let r := Real.sqrt (b₀ * hpBase η D ^ n)
        let T := Nat.floor r
        (2 : ℝ) ≤ r ∧ 2 * n ≤ T ∧ η * hpEll L b₀ η * (T : ℝ) / (b₀ * hpBase η D ^ n) ≤ 1 / 2 ∧
          (n : ℝ) * (Real.log (hpBase η D) / 4) ≤ Real.log (T : ℝ) := by
  have hR_gt := one_lt_hpBase hη hD; have hR_pos := hpBase_pos hη hD
  have h_ell_pos := hpEll_pos hL hb₀ hη; have h_logR_pos := Real.log_pos hR_gt
  obtain ⟨S₀, hS₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hR_gt).eventually
    (eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  have h_lim1 : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) ^ 2) / hpBase η D ^ n) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) ^ 2) / hpBase η D ^ n) =
        fun n : ℕ ↦ 4 * ((n : ℝ) ^ 2 / hpBase η D ^ n) +
          4 * ((n : ℝ) ^ 1 / hpBase η D ^ n) + ((n : ℝ) ^ 0 / hpBase η D ^ n) by ext n; ring]
    simpa using (((tendsto_pow_const_div_const_pow_of_one_lt 2 hR_gt).const_mul 4).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 hR_gt).const_mul 4)).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hR_gt)
  have hev1 : ∀ᶠ n : ℕ in atTop, (2 * (n : ℝ) + 1) ^ 2 ≤ b₀ * hpBase η D ^ n := by
    filter_upwards [h_lim1.eventually (gt_mem_nhds hb₀)] with n hn
    exact (div_lt_iff₀ (pow_pos hR_pos n)).mp hn |>.le
  have hev2 : ∀ᶠ n : ℕ in atTop, max 4 ((2 * η * hpEll L b₀ η) ^ 2) ≤ b₀ * hpBase η D ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt hR_gt).const_mul_atTop hb₀).eventually
      (eventually_ge_atTop (max 4 ((2 * η * hpEll L b₀ η) ^ 2)))
  have hev3 : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (1 / 2) + Real.log b₀ / 2 + (n : ℝ) * (Real.log (hpBase η D) / 4) :=
    (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < Real.log (hpBase η D) / 4))).eventually (eventually_ge_atTop 0)
  obtain ⟨M, hM⟩ := (hev1.and (hev2.and hev3)).exists_forall_of_atTop
  refine ⟨max 1 S₀, M, le_max_left _ _, hS₀ _ (le_max_right _ _), fun m ↦ ?_⟩
  let n := 2 * (M + max 1 S₀ * m) + 1; rcases hM n (by omega) with ⟨h1, h2, h3⟩
  let r := Real.sqrt (b₀ * hpBase η D ^ n); let T := Nat.floor r
  have hr_ge2 : (2 : ℝ) ≤ r := by
    have h4 : (4 : ℝ) ≤ b₀ * hpBase η D ^ n := (le_max_left _ _).trans h2
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hT_ge_2n : 2 * n ≤ T := Nat.le_floor <| by
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    have hsq : 2 * (n : ℝ) + 1 ≤ r := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ) + 1)]; exact Real.sqrt_le_sqrt h1
    linarith
  have hT_rate : η * hpEll L b₀ η * (T : ℝ) / (b₀ * hpBase η D ^ n) ≤ 1 / 2 := by
    have hT_le_r := Nat.floor_le (Real.sqrt_nonneg (b₀ * hpBase η D ^ n))
    have h_ell_r : 2 * η * hpEll L b₀ η ≤ r := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * η * hpEll L b₀ η)]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans h2)
    have hr_sq : r * r = b₀ * hpBase η D ^ n := by rw [← sq, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show η * hpEll L b₀ η ≤ r / 2 by linarith, show 0 ≤ η * hpEll L b₀ η by positivity]
  have h_log_T : (n : ℝ) * (Real.log (hpBase η D) / 4) ≤ Real.log (T : ℝ) := by
    have hT_half : r / 2 ≤ (T : ℝ) := by linarith [Nat.lt_floor_add_one r]
    have hlog_mono := Real.log_le_log (by linarith : 0 < r / 2) hT_half
    rw [show r / 2 = (1 / 2) * r by ring, Real.log_mul (by norm_num) (by linarith),
      Real.log_sqrt (by positivity), Real.log_mul hb₀.ne' (pow_ne_zero n hR_pos.ne'),
      Real.log_pow] at hlog_mono
    linarith
  exact ⟨hr_ge2, hT_ge_2n, hT_rate, h_log_T⟩

private lemma hpHorizons_strictMono {b₀ η D : ℝ} {S N₀ : ℕ}
    (hRS : 2 ≤ hpBase η D ^ S)
    (hr2 : ∀ m, (2 : ℝ) ≤ Real.sqrt (b₀ * hpBase η D ^ (2 * (N₀ + S * m) + 1))) :
    StrictMono (fun m ↦ Nat.floor (Real.sqrt (b₀ * hpBase η D ^ (2 * (N₀ + S * m) + 1)))) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hr1 := hr2 m
  have hnn : 0 ≤ b₀ * hpBase η D ^ (2 * (N₀ + S * m) + 1) := by
    by_contra! hlt
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hr1
    linarith
  have hpow_eq : hpBase η D ^ (2 * (N₀ + S * (m + 1)) + 1) =
      hpBase η D ^ (2 * (N₀ + S * m) + 1) * hpBase η D ^ (2 * S) := by
    rw [← pow_add]; congr 1; ring
  have hRS2 : 4 ≤ hpBase η D ^ (2 * S) := by
    have := pow_le_pow_left₀ zero_le_two hRS 2; rw [← pow_mul, mul_comm S 2] at this; linarith
  have hr_double : 2 * Real.sqrt (b₀ * hpBase η D ^ (2 * (N₀ + S * m) + 1)) ≤
      Real.sqrt (b₀ * hpBase η D ^ (2 * (N₀ + S * (m + 1)) + 1)) := by
    rw [hpow_eq, ← mul_assoc,
      show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  exact (Nat.le_floor <| by
    have := Nat.floor_le (Real.sqrt_nonneg (b₀ * hpBase η D ^ (2 * (N₀ + S * m) + 1)))
    push_cast; linarith).trans (Nat.floor_mono hr_double)

private lemma hpLog_bound {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D)
    {k T : ℕ} (hlogT : ((2 * k + 1 : ℕ) : ℝ) * (Real.log (hpBase η D) / 4) ≤ Real.log (T : ℝ)) :
    let C₁ := 2 * Real.log 2 + Real.log (4 / hpPStar σ b₀ η D) + Real.log (hpBase η D)
    let K := C₁ / (Real.log (hpBase η D) / 4) ^ 2
    0 < K ∧ Real.log (1 / (hpPi σ b₀ η D k / 2)) ≤ K * (1 + Real.log (T : ℝ)) ^ 2 := by
  have hR_gt := one_lt_hpBase hη hD; have hR_pos := hpBase_pos hη hD
  have hlogR_pos := Real.log_pos hR_gt; have hp_pos := hpPStar_pos hσ hb₀ hη hD
  have hp_le : hpPStar σ b₀ η D ≤ 1 / 4 := min_le_left _ _
  have h4p_gt1 : 1 < 4 / hpPStar σ b₀ η D := by
    rw [one_lt_div hp_pos]; linarith
  let C₁ := 2 * Real.log 2 + Real.log (4 / hpPStar σ b₀ η D) + Real.log (hpBase η D)
  have hC₁_pos : 0 < C₁ := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); have := Real.log_pos h4p_gt1; positivity
  let K := C₁ / (Real.log (hpBase η D) / 4) ^ 2
  have hK_pos : 0 < K := by positivity
  refine ⟨hK_pos, ?_⟩
  let n := 2 * k + 1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hinv_eq : 1 / (hpPi σ b₀ η D k / 2) =
      2 * 2 ^ (k + 1) * (4 / hpPStar σ b₀ η D) ^ n * hpBase η D ^ (n * (2 * k)) := by
    dsimp [hpPi, n]
    have h2 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    field_simp [hp_pos.ne', hR_pos.ne']
    rw [mul_right_comm ((1 / 2 : ℝ) ^ (k + 1)), h2, one_mul, ← mul_pow]
    field_simp [hp_pos.ne']; ring
  have hlog_eq : Real.log (1 / (hpPi σ b₀ η D k / 2)) =
      Real.log 2 + ((k : ℝ) + 1) * Real.log 2 + (n : ℝ) * Real.log (4 / hpPStar σ b₀ η D) +
        ((n * (2 * k) : ℕ) : ℝ) * Real.log (hpBase η D) := by
    rw [hinv_eq,
      Real.log_mul (by positivity) (pow_ne_zero _ hR_pos.ne'),
      Real.log_mul (by positivity) (pow_ne_zero _ (div_pos (by norm_num) hp_pos).ne'),
      Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hk_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
  have h2k_le : ((n * (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hcast : ((n * (2 * k) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) :=
      by exact_mod_cast Nat.mul_le_mul_left _ (by omega : 2 * k ≤ n)
    simpa [Nat.cast_mul, sq] using hcast
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogp : 0 ≤ Real.log (4 / hpPStar σ b₀ η D) := Real.log_nonneg h4p_gt1.le
  have hlog_le_C : Real.log (1 / (hpPi σ b₀ η D k / 2)) ≤ C₁ * (n : ℝ) ^ 2 := by
    rw [hlog_eq]
    have h1 : Real.log 2 ≤ Real.log 2 * (n : ℝ) ^ 2 := by nlinarith
    have h2 : ((k : ℝ) + 1) * Real.log 2 ≤ Real.log 2 * (n : ℝ) ^ 2 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) ^ 2 := hk_le.trans hn2; nlinarith
    have h3 : (n : ℝ) * Real.log (4 / hpPStar σ b₀ η D) ≤
        Real.log (4 / hpPStar σ b₀ η D) * (n : ℝ) ^ 2 := by nlinarith
    have h4 : ((n * (2 * k) : ℕ) : ℝ) * Real.log (hpBase η D) ≤
        Real.log (hpBase η D) * (n : ℝ) ^ 2 := by nlinarith
    dsimp [C₁]; linarith
  have hsq_T : (Real.log (hpBase η D) / 4) ^ 2 * (n : ℝ) ^ 2 ≤ (1 + Real.log (T : ℝ)) ^ 2 := by
    have h0 : 0 ≤ (n : ℝ) * (Real.log (hpBase η D) / 4) := by positivity
    nlinarith [pow_le_pow_left₀ h0 (by linarith : (n : ℝ) * (Real.log (hpBase η D) / 4) ≤
      1 + Real.log (T : ℝ)) 2]
  have hK_eq : C₁ * (n : ℝ) ^ 2 = K * ((Real.log (hpBase η D) / 4) ^ 2 * (n : ℝ) ^ 2) := by
    dsimp [K]; field_simp [hlogR_pos.ne']
  exact hlog_le_C.trans (hK_eq ▸ mul_le_mul_of_nonneg_left hsq_T hK_pos.le)

private lemma hpConvergence {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) :
    let g := hpOracle L σ b₀ η D; let x := adaGradNormIter η b₀ 0 g
    (∀ ω : ℕ × (ℕ → ℝ), Tendsto (fun t ↦ x t ω) atTop (𝓝 0)) ∧
      (∀ ω : ℕ × (ℕ → ℝ), Tendsto (fun T ↦ avgIter x T ω) atTop (𝓝 0)) ∧
      Tendsto (fun T ↦ ∫ ω, (hpEll L b₀ η / 2) * (avgIter x T ω) ^ 2 ∂hpMeasure) atTop (𝓝 0) := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  let g := hpOracle L σ b₀ η D; let x := adaGradNormIter η b₀ 0 g; let b := adaGradNormAccum b₀ g
  let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
  have h_ell_pos := hpEll_pos hL hb₀ hη; have h_ell_le := hpEll_mul_eta_div_le (L := L) hb₀ hη
  have hd_pos := hpD₀_pos hη hD
  have hx_tendsto : ∀ ω : ℕ × (ℕ → ℝ), Tendsto (fun t ↦ x t ω) atTop (𝓝 0) := fun ω ↦ by
    let n₀ := 2 * ω.1 + 1
    have hg_after : ∀ t, n₀ ≤ t → g t ω = hpEll L b₀ η * x t ω := fun t ht ↦ by
      have hact_f : decide (t < 2 * ω.1 + 1) = false := decide_eq_false_iff_not.mpr (by omega)
      dsimp only [g, x]
      rw [hpOracle_eq_stepFn, hact_f, Bool.and_false, hpStepFn_apply,
        ite_eq_right_iff.mpr (by simp), (hpState_eq L σ b₀ η D t ω).1]
    let C₀ := (2 * hpEll L b₀ η * hpD₀ η D) ^ 2; let K₀ := adaGradNormAccumSq b₀ g n₀ ω
    have hK₀_pos := adaGradNormAccumSq_pos hb₀ g n₀ ω
    have hb_sq_le : ∀ t, n₀ ≤ t → adaGradNormAccumSq b₀ g t ω ≤ K₀ + C₀ * (t : ℝ) := fun t ht ↦ by
      rw [adaGradNormAccumSq_def, ← Finset.sum_range_add_sum_Ico _ ht, ← add_assoc,
        ← adaGradNormAccumSq_def]
      have hsum_le : ∑ s ∈ Finset.Ico n₀ t, ‖g s ω‖ ^ 2 ≤ C₀ * (t : ℝ) := by
        calc ∑ s ∈ Finset.Ico n₀ t, ‖g s ω‖ ^ 2 ≤ ∑ _ ∈ Finset.Ico n₀ t, C₀ :=
              Finset.sum_le_sum fun s hs ↦ by
                rw [Real.norm_eq_abs, sq_abs, hg_after s (Finset.mem_Ico.mp hs).1, ← sq_abs]
                have hxb := (hpDesignated_eq_and_bound (σ := σ) hL hb₀ hη hD s ω).2
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (by rw [abs_mul, abs_of_nonneg h_ell_pos.le]; nlinarith) 2
          _ = ((t - n₀ : ℕ) : ℝ) * C₀ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ C₀ * (t : ℝ) :=
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t n₀)
                (sq_nonneg _)).trans_eq (mul_comm _ _)
      linarith
    let c := η * hpEll L b₀ η / Real.sqrt (K₀ + C₀); have hc_pos : 0 < c := by positivity
    have hstep_lower : ∀ s, n₀ ≤ s → c / (s + 1 : ℝ) ≤ η * hpEll L b₀ η / b (s + 1) ω :=
      fun s hs ↦ by
        have hb_le : b (s + 1) ω ≤ Real.sqrt (K₀ + C₀) * (s + 1 : ℝ) := by
          have hs1 : (1 : ℝ) ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s by positivity]
          have h1s : (1 : ℝ) ≤ (s + 1 : ℝ) ^ 2 := by nlinarith
          have h1 : adaGradNormAccumSq b₀ g (s + 1) ω ≤ (K₀ + C₀) * ((s + 1 : ℝ) ^ 2) := by
            refine (hb_sq_le (s + 1) (Nat.le_succ_of_le hs)).trans ?_
            have := le_mul_of_one_le_right hK₀_pos.le h1s
            have := mul_le_mul_of_nonneg_left (by push_cast; nlinarith :
              ((s + 1 : ℕ) : ℝ) ≤ (s + 1 : ℝ) ^ 2) (by positivity : 0 ≤ C₀)
            linarith
          calc b (s + 1) ω = Real.sqrt (adaGradNormAccumSq b₀ g (s + 1) ω) := rfl
            _ ≤ Real.sqrt ((K₀ + C₀) * ((s + 1 : ℝ) ^ 2)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (K₀ + C₀) * (s + 1 : ℝ) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [show c / (s + 1 : ℝ) = η * hpEll L b₀ η / (Real.sqrt (K₀ + C₀) * (s + 1 : ℝ)) by
          dsimp [c]; rw [div_div]]
        exact div_le_div_of_nonneg_left (by positivity) (adaGradNormAccum_pos hb₀ g (s + 1) ω) hb_le
    have h_abs_rec : ∀ m : ℕ, |x (n₀ + m) ω| ≤ (2 * hpD₀ η D) *
        Real.exp (-(c * ∑ s ∈ Finset.Ico n₀ (n₀ + m), ((s : ℝ) + 1)⁻¹)) := fun m ↦ by
      induction m with
      | zero =>
        simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero,
          mul_one]
        exact (hpDesignated_eq_and_bound (σ := σ) hL hb₀ hη hD n₀ ω).2
      | succ j ih =>
        have hle : n₀ ≤ n₀ + j := Nat.le_add_right n₀ j
        have hb_ge0 : b₀ ≤ b (n₀ + j + 1) ω := by
          have h0 := adaGradNormAccum_mono b₀ g ω (Nat.zero_le (n₀ + j + 1))
          dsimp only at h0; rwa [adaGradNormAccum_zero hb₀.le] at h0
        have hstep_le := (div_le_div_of_nonneg_left (by positivity) hb₀ hb_ge0).trans h_ell_le
        have hx_next : |x (n₀ + j + 1) ω| =
            (1 - η * hpEll L b₀ η / b (n₀ + j + 1) ω) * |x (n₀ + j) ω| := by
          have h1 : x (n₀ + j + 1) ω = x (n₀ + j) ω - (η / b (n₀ + j + 1) ω) * g (n₀ + j) ω := rfl
          rw [h1, hg_after (n₀ + j) hle,
            show x (n₀ + j) ω - (η / b (n₀ + j + 1) ω) * (hpEll L b₀ η * x (n₀ + j) ω) =
              (1 - η * hpEll L b₀ η / b (n₀ + j + 1) ω) * x (n₀ + j) ω by ring,
            abs_mul, abs_of_nonneg (by linarith)]
        have h_exp_step : 1 - η * hpEll L b₀ η / b (n₀ + j + 1) ω ≤
            Real.exp (-(c * ((n₀ + j : ℕ) + 1 : ℝ)⁻¹)) := by
          have hlow := hstep_lower (n₀ + j) hle; rw [div_eq_mul_inv] at hlow
          have h1 : 1 - η * hpEll L b₀ η / b (n₀ + j + 1) ω ≤
              1 - c * (((n₀ + j : ℕ) : ℝ) + 1)⁻¹ := by push_cast at hlow ⊢; linarith
          exact h1.trans (by linarith [Real.add_one_le_exp (-(c * ((n₀ + j : ℕ) + 1 : ℝ)⁻¹))])
        rw [← add_assoc, hx_next]
        calc (1 - η * hpEll L b₀ η / b (n₀ + j + 1) ω) * |x (n₀ + j) ω|
            ≤ Real.exp (-(c * ((n₀ + j : ℕ) + 1 : ℝ)⁻¹)) * ((2 * hpD₀ η D) *
                Real.exp (-(c * ∑ s ∈ Finset.Ico n₀ (n₀ + j), ((s : ℝ) + 1)⁻¹))) :=
              mul_le_mul h_exp_step ih (abs_nonneg _) (Real.exp_pos _).le
          _ = (2 * hpD₀ η D) *
                Real.exp (-(c * ∑ s ∈ Finset.Ico n₀ (n₀ + j + 1), ((s : ℝ) + 1)⁻¹)) := by
              rw [Finset.sum_Ico_succ_top hle, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
                ← Real.exp_add]; congr 2; ring
    have h_sum_lim : Tendsto (fun m : ℕ ↦ ∑ s ∈ Finset.Ico n₀ (n₀ + m), ((s : ℝ) + 1)⁻¹)
        atTop atTop := by
      have hharm : Tendsto (fun k : ℕ ↦ ∑ s ∈ Finset.range k, ((s : ℝ) + 1)⁻¹) atTop atTop := by
        simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
      refine (tendsto_const_nhds (x := -∑ s ∈ Finset.range n₀, ((s : ℝ) + 1)⁻¹) |>.add_atTop
        (hharm.comp (tendsto_add_atTop_nat n₀))).congr fun m ↦ ?_
      change (-∑ s ∈ Finset.range n₀, ((s : ℝ) + 1)⁻¹) +
          ∑ s ∈ Finset.range (m + n₀), ((s : ℝ) + 1)⁻¹ = _
      rw [add_comm m n₀,
        ← Finset.sum_range_add_sum_Ico (fun s ↦ ((s : ℝ) + 1)⁻¹) (Nat.le_add_right n₀ m)]; ring
    have h_exp_lim : Tendsto (fun m : ℕ ↦ (2 * hpD₀ η D) *
        Real.exp (-(c * ∑ s ∈ Finset.Ico n₀ (n₀ + m), ((s : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (h_sum_lim.const_mul_atTop hc_pos))).const_mul (2 * hpD₀ η D)
    exact (tendsto_add_atTop_iff_nat n₀).mp (squeeze_zero_norm (fun m ↦ by
      rw [add_comm m n₀]; simpa [Real.norm_eq_abs] using h_abs_rec m) h_exp_lim)
  have havg_tendsto : ∀ ω : ℕ × (ℕ → ℝ), Tendsto (fun T ↦ avgIter x T ω) atTop (𝓝 0) :=
    fun ω ↦ by simpa [avgIter_def, smul_eq_mul] using (hx_tendsto ω).cesaro
  refine ⟨hx_tendsto, havg_tendsto, ?_⟩
  have h_meas : ∀ T : ℕ, AEStronglyMeasurable
      (fun ω ↦ (hpEll L b₀ η / 2) * (avgIter x T ω) ^ 2) hpMeasure := fun T ↦ by
    have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) := fun t ↦
      stronglyMeasurable_adaGradNormIter
        (fun s ↦
          (measurable_oracleFiltration g (measurable_hpOracle L σ b₀ η D) s).stronglyMeasurable)
        t
    exact ((((stronglyMeasurable_avgIter hx_sm T).mono (ℱ.le T)).pow 2).const_mul
      _).aestronglyMeasurable
  have h_bound : ∀ T : ℕ, ∀ᵐ ω ∂hpMeasure,
      ‖(hpEll L b₀ η / 2) * (avgIter x T ω) ^ 2‖ ≤ (hpEll L b₀ η / 2) * (2 * hpD₀ η D) ^ 2 :=
    fun T ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have havg_abs : |avgIter x T ω| ≤ 2 * hpD₀ η D := by
        cases T with
        | zero => simp [avgIter_def, hd_pos.le]
        | succ m =>
          have hT_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          rw [avgIter_def, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
          calc ((m + 1 : ℕ) : ℝ)⁻¹ * |∑ t ∈ Finset.range (m + 1), x t ω|
              ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (m + 1), |x t ω| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hT_pos.le)
            _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _ ∈ Finset.range (m + 1), (2 * hpD₀ η D) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
                  (hpDesignated_eq_and_bound (σ := σ) hL hb₀ hη hD t ω).2)
                  (inv_nonneg.mpr hT_pos.le)
            _ = 2 * hpD₀ η D := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hT_pos.ne', one_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) havg_abs 2) (by positivity)
  have h_dom := tendsto_integral_of_dominated_convergence
    (fun _ ↦ (hpEll L b₀ η / 2) * (2 * hpD₀ η D) ^ 2) h_meas (integrable_const _) h_bound
    (Eventually.of_forall fun ω ↦ by
      simpa using ((havg_tendsto ω).pow 2).const_mul (hpEll L b₀ η / 2))
  simpa only [integral_zero] using h_dom

end CascadeConstruction

/-! ### Main theorems for Section 2.2 and Appendix B -/

section MainTheorems

private lemma convexOn_half_mul_sq {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (a / 2) * x ^ 2) := by
  simpa [mul_comm] using
    (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul (by positivity : 0 ≤ a / 2)

private lemma hasLipschitzGrad_half_mul_sq {L a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) :
    TauCeti.HasLipschitzGrad L (fun x : ℝ ↦ (a / 2) * x ^ 2) (fun x : ℝ ↦ a * x) := by
  refine ⟨ha.trans haL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h0 : HasFDerivAt (fun y : ℝ ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ (id x)) x :=
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
    have h1 := HasFDerivAt.const_smul h0 a
    have hf : (a • fun y : ℝ ↦ ‖y‖ ^ 2 / 2) = fun y : ℝ ↦ (a / 2) * y ^ 2 := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
    have hd : a • innerSL ℝ (id x) = innerSL ℝ (a * x) := by
      ext; simp [innerSL_apply_apply]
    rw [hf, hd] at h1; exact h1
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right haL (abs_nonneg _)

private lemma isMinOn_half_mul_sq {a : ℝ} (ha : 0 ≤ a) :
    IsMinOn (fun x : ℝ ↦ (a / 2) * x ^ 2) Set.univ 0 := fun x _ ↦ by
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  exact mul_nonneg (div_nonneg ha zero_le_two) (sq_nonneg x)

/-- Full Appendix B (`app:hp`) and Remark `rem:hp-average` witness on `ℝ`: for fixed positive
`L, σ, b₀, η, D`, there exists a fixed probability space and bounded-variance unbiased oracle on
the convex `L`-smooth quadratic `f x = (ℓ / 2) * x ^ 2` (`ℓ = min L (b₀ / (2 * η))`, `x^* = 0`)
such that `|x_t| ≤ 2 * d₀ ≤ D` everywhere (`d₀ = min (D / 4) (η / 4)`), there exist deterministic
horizons `T_m → ∞`, confidence levels `δ_m ∈ (0, 1 / 2)`, constants `cStar = ℓ * d₀ ^ 2 / 32`,
`K > 0`, and events `E_m` of probability at least `2 * δ_m` on which all iterates are nonpositive,
late iterates `n_m ≤ t < T_m` have magnitude at least `d₀ / 2`, the uniform average has magnitude
at least `d₀ / 4`, and `f(avgIter x T_m) - f 0 ≥ cStar`, with `log(1 / δ_m) ≤ K * (1 + log T_m)^2`,
while still converging almost surely and in expected average error. -/
theorem hp_cascade_persistent_displacement {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t))
      (n_ : ℕ → ℕ) (T_ : ℕ → ℕ) (δ_ : ℕ → ℝ) (E_ : ℕ → Set Ω) (K : ℝ),
      let d₀ := min (D / 4) (η / 4); let ℓ := min L (b₀ / (2 * η))
      let f : ℝ → ℝ := fun x ↦ (ℓ / 2) * x ^ 2; let gradF : ℝ → ℝ := fun x ↦ ℓ * x
      let ℱ : Filtration ℕ mΩ := oracleFiltration g hg; let x := adaGradNormIter η b₀ 0 g
      let cStar := ℓ * d₀ ^ 2 / 32
      IsProbabilityMeasure P ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ IsMinOn f Set.univ 0 ∧
      IsUnbiasedOracle P ℱ gradF x g ∧ HasBoundedVarianceNoise P ℱ σ gradF x g ∧
      (∀ t ω, |x t ω - 0| ≤ 2 * d₀ ∧ 2 * d₀ ≤ D) ∧
      StrictMono T_ ∧ (∀ m, 1 ≤ T_ m) ∧ Tendsto T_ atTop atTop ∧
      (∀ m, δ_ m ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧ 0 < K ∧
      (∀ m, MeasurableSet (E_ m) ∧ 2 * δ_ m ≤ P.real (E_ m)) ∧
      (∀ m ω, ω ∈ E_ m → (∀ t, x t ω ≤ 0) ∧
        (∀ t ∈ Finset.Ico (n_ m) (T_ m), d₀ / 2 ≤ -x t ω) ∧
        d₀ / 4 ≤ -avgIter x (T_ m) ω ∧ cStar ≤ f (avgIter x (T_ m) ω) - f 0) ∧
      (∀ m, 2 * δ_ m ≤ P.real {ω | cStar ≤ f (avgIter x (T_ m) ω) - f 0}) ∧
      (∀ m, Real.log (1 / δ_ m) ≤ K * (1 + Real.log (T_ m : ℝ)) ^ 2) ∧
      (∀ ω, Tendsto (fun t ↦ x t ω) atTop (𝓝 0)) ∧
      (∀ ω, Tendsto (fun T ↦ avgIter x T ω) atTop (𝓝 0)) ∧
      Tendsto (fun T ↦ ∫ ω, f (avgIter x T ω) - f 0 ∂P) atTop (𝓝 0) := by
  obtain ⟨S, N₀, _, hRS, hHor⟩ := hpHorizons_exist hL hb₀ hη hD
  let k_ : ℕ → ℕ := fun m ↦ N₀ + S * m; let n_ : ℕ → ℕ := fun m ↦ 2 * k_ m + 1
  let T_ : ℕ → ℕ := fun m ↦ Nat.floor (Real.sqrt (b₀ * hpBase η D ^ n_ m))
  let δ_ : ℕ → ℝ := fun m ↦ hpPi σ b₀ η D (k_ m) / 2
  let E_ : ℕ → Set (ℕ × (ℕ → ℝ)) := fun m ↦ hpEvent L σ b₀ η D (n_ m)
  let C₁ := 2 * Real.log 2 + Real.log (4 / hpPStar σ b₀ η D) + Real.log (hpBase η D)
  let K := C₁ / (Real.log (hpBase η D) / 4) ^ 2
  have hlog0 := hpLog_bound (σ := σ) hσ hb₀ hη hD (hHor 0).2.2.2
  have hP_inst : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  have h_ell_pos := hpEll_pos hL hb₀ hη
  have h2d_le_D : 2 * hpD₀ η D ≤ D := by rw [hpD₀_apply]; linarith [min_le_left (D / 4) (η / 4)]
  have hT_strict := hpHorizons_strictMono hRS fun m ↦ (hHor m).1
  have hT_ge1 : ∀ m, 1 ≤ T_ m := fun m ↦ by
    have h2n : 2 * n_ m ≤ T_ m := (hHor m).2.1; have hn1 : 1 ≤ n_ m := by dsimp [n_]; omega
    omega
  have hδ : ∀ m, δ_ m ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun m ↦ by
    dsimp [δ_]; exact ⟨div_pos (hpPi_pos hσ hb₀ hη hD (k_ m)) zero_lt_two,
      by linarith [hpPi_lt_one hσ hb₀ hη hD (k_ m)]⟩
  have hE_meas : ∀ m, MeasurableSet (E_ m) ∧ 2 * δ_ m ≤ hpMeasure.real (E_ m) := fun m ↦
    ⟨measurableSet_hpEvent L σ b₀ η D (n_ m), by
      dsimp [δ_, E_, n_]
      rw [show 2 * (hpPi σ b₀ η D (k_ m) / 2) = hpPi σ b₀ η D (k_ m) by ring]
      exact hpPi_le_measureReal_hpEvent hL hσ hb₀ hη hD (k_ m)⟩
  have hE_prop : ∀ m ω, ω ∈ E_ m →
      (∀ t, adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) t ω ≤ 0) ∧
      (∀ t ∈ Finset.Ico (n_ m) (T_ m),
        hpD₀ η D / 2 ≤ -adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) t ω) ∧
      hpD₀ η D / 4 ≤ -avgIter (adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D)) (T_ m) ω ∧
      hpEll L b₀ η * hpD₀ η D ^ 2 / 32 ≤
        (hpEll L b₀ η / 2) *
          (avgIter (adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D)) (T_ m) ω) ^ 2 -
          (hpEll L b₀ η / 2) * (0 : ℝ) ^ 2 := fun m ω hω ↦ by
    rcases hpEvent_iter_and_avg_bounds hL hb₀ hη hD (hHor m).2.1 (hHor m).2.2.1 hω with
      ⟨hnp, hlate, havg, hgap⟩
    exact ⟨hnp, hlate, havg, by simpa using hgap⟩
  have hprob_gap : ∀ m, 2 * δ_ m ≤ hpMeasure.real {ω | hpEll L b₀ η * hpD₀ η D ^ 2 / 32 ≤
      (hpEll L b₀ η / 2) *
        (avgIter (adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D)) (T_ m) ω) ^ 2 -
        (hpEll L b₀ η / 2) * (0 : ℝ) ^ 2} := fun m ↦
    (hE_meas m).2.trans (measureReal_mono (fun ω hω ↦ (hE_prop m ω hω).2.2.2)
      (measure_ne_top hpMeasure _))
  rcases hpConvergence hL hb₀ hη hD with ⟨hx_lim, havg_lim, hexp_lim⟩
  refine ⟨ℕ × (ℕ → ℝ), inferInstance, hpMeasure, hpOracle L σ b₀ η D,
    measurable_hpOracle L σ b₀ η D, n_, T_, δ_, E_, K, hP_inst,
    convexOn_half_mul_sq h_ell_pos.le,
    hasLipschitzGrad_half_mul_sq h_ell_pos.le (min_le_left _ _),
    isMinOn_half_mul_sq h_ell_pos.le,
    isUnbiasedOracle_hpOracle hL hσ hb₀ hη hD,
    hasBoundedVarianceNoise_hpOracle hL hσ hb₀ hη hD,
    fun t ω ↦ ⟨by simpa only [hpD₀_apply, sub_zero] using
      (hpDesignated_eq_and_bound (σ := σ) hL hb₀ hη hD t ω).2, h2d_le_D⟩,
    hT_strict, hT_ge1, hT_strict.tendsto_atTop, hδ, hlog0.1, hE_meas, hE_prop, hprob_gap,
    fun m ↦ (hpLog_bound hσ hb₀ hη hD (hHor m).2.2.2).2, hx_lim, havg_lim, by
      simpa only [hpEll_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] using hexp_lim⟩

/-- Scalar (`ℝ`) formulation of the high-probability average-iterate limitation theorem (`thm:hp`,
`eq:hp-lower`, and `eq:hp-excluded`), together with qualitative convergence on the constructed
instance. -/
theorem no_poly_avg_rate_polylog_conf_real {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (f : ℝ → ℝ) (gradF : ℝ → ℝ) (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable (g t))
      (T_ : ℕ → ℕ) (δ_ : ℕ → ℝ) (cStar K : ℝ),
      let ℱ : Filtration ℕ mΩ := oracleFiltration g hg; let x := adaGradNormIter η b₀ 0 g
      IsProbabilityMeasure P ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ IsMinOn f Set.univ 0 ∧
      (∃ ℓ > 0, ∀ z, f z = (ℓ / 2) * z ^ 2) ∧
      IsUnbiasedOracle P ℱ gradF x g ∧ HasBoundedVarianceNoise P ℱ σ gradF x g ∧
      (∀ t ω, |x t ω - 0| ≤ D) ∧ StrictMono T_ ∧ (∀ n, 1 ≤ T_ n) ∧ Tendsto T_ atTop atTop ∧
      (∀ n, δ_ n ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧ 0 < cStar ∧ 0 < K ∧
      (∀ n, 2 * δ_ n ≤ P.real {ω | cStar ≤ f (avgIter x (T_ n) ω) - f 0}) ∧
      (∀ n, Real.log (1 / δ_ n) ≤ K * (1 + Real.log (T_ n : ℝ)) ^ 2) ∧
      (∀ (K₀ a b : ℝ) (P_poly : Polynomial ℝ), 0 < a → 0 < b →
        ¬ ∀ T : ℕ, 1 ≤ T → ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ P.real {ω | f (avgIter x T ω) - f 0 ≤
            K₀ * ((T : ℝ) ^ (-a) + P_poly.eval (Real.log (1 / δ)) * (T : ℝ) ^ (-b))}) ∧
      (∀ ω, Tendsto (fun t ↦ x t ω) atTop (𝓝 0)) ∧
      (∀ ω, Tendsto (fun T ↦ avgIter x T ω) atTop (𝓝 0)) ∧
      Tendsto (fun T ↦ ∫ ω, f (avgIter x T ω) - f 0 ∂P) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, g, hg, _, T_, δ_, _, K, hP, hconv, hsmooth, hmin, hunb, hbv, hbdd,
    hT_mono, hT_ge, hT_lim, hδ, hK, _, _, hprob, hlog, hx_lim, havg_lim, hexp_lim⟩ :=
    hp_cascade_persistent_displacement hL hσ hb₀ hη hD
  let d₀ := min (D / 4) (η / 4); let ℓ := min L (b₀ / (2 * η))
  let f : ℝ → ℝ := fun z ↦ (ℓ / 2) * z ^ 2; let gradF : ℝ → ℝ := fun z ↦ ℓ * z
  let cStar := ℓ * d₀ ^ 2 / 32
  have hcStar : 0 < cStar := by have := hpD₀_pos hη hD; have := hpEll_pos hL hb₀ hη; positivity
  have hf_meas : ∀ T, Measurable (fun ω ↦ f (avgIter (adaGradNormIter η b₀ 0 g) T ω) - f 0) :=
    fun T ↦ by
      have hx_sm : ∀ t, StronglyMeasurable[(oracleFiltration g hg) t]
          (adaGradNormIter η b₀ 0 g t) := fun t ↦
        stronglyMeasurable_adaGradNormIter
          (fun s ↦ (measurable_oracleFiltration g hg s).stronglyMeasurable) t
      have havg_m : Measurable (avgIter (adaGradNormIter η b₀ 0 g) T) :=
        ((stronglyMeasurable_avgIter hx_sm T).mono ((oracleFiltration g hg).le T)).measurable
      exact ((havg_m.pow_const 2).const_mul (ℓ / 2)).sub measurable_const
  refine ⟨Ω, mΩ, P, f, gradF, g, hg, T_, δ_, cStar, K, hP, hconv, hsmooth, hmin,
    ⟨ℓ, hpEll_pos hL hb₀ hη, fun _ ↦ rfl⟩, hunb, hbv,
    fun t ω ↦ (hbdd t ω).1.trans (hbdd t ω).2, hT_mono, hT_ge, hT_lim, hδ, hcStar, hK,
    hprob, hlog, not_poly_polylog_conf_bound_of_hp_lower hcStar hT_ge hT_lim hδ hf_meas hprob hlog,
    hx_lim, havg_lim, hexp_lim⟩

private lemma lift1_norm_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma convexOn_finOne_quad {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [lift1_norm_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : (α + β) * (α * x 0 ^ 2 + β * y 0 ^ 2) - (α * x 0 + β * y 0) ^ 2 =
      α * β * (x 0 - y 0) ^ 2 := by ring
  rw [hαβ, one_mul] at hid; nlinarith [show 0 ≤ α * β * (x 0 - y 0) ^ 2 by positivity]

private lemma hasLipschitzGrad_finOne_quad {L a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) :
    TauCeti.HasLipschitzGrad L (fun x : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * ‖x‖ ^ 2)
      (fun x ↦ a • x) := by
  refine ⟨ha.trans haL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)
        (innerSL ℝ (id x)) x :=
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt x
    have h1 := HasFDerivAt.const_smul h0 a
    have hf : (a • fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) =
        fun y ↦ (a / 2) * ‖y‖ ^ 2 := by ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hd : a • innerSL ℝ (id x) = innerSL ℝ (a • x) := by
      ext v; simp [innerSL_apply_apply]
    rw [hf, hd] at h1; exact h1
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)

/-- Unified one-dimensional impossibility theorem (`thm:hp`, `eq:hp-lower`, `eq:hp-excluded`):
for fixed `L, σ, b₀, η, D > 0`, there exist a single probability space, a fixed convex `L`-smooth
quadratic on `EuclideanSpace ℝ (Fin 1)` with minimizer `0`, and a fixed infinite-horizon oracle
adapted to its natural filtration satisfying `IsUnbiasedOracle` and `HasBoundedVarianceNoise`
such that both AdaGrad-Norm and coordinate-wise AdaGrad (initialized at `0` with initial
accumulator `b₀`) coincide pathwise, stay in `closedBall 0 D` everywhere, satisfy `eq:hp-lower`,
rule out every polynomial average-iterate rate with polylogarithmic confidence dependence
(`eq:hp-excluded`), and converge pathwise and in expectation. -/
theorem no_poly_avg_rate_polylog_conf {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (T_ : ℕ → ℕ) (δ_ : ℕ → ℝ) (cStar K : ℝ),
      let xN := adaGradNormIter η b₀ 0 g; let xC := adaGradCoordIter η (fun _ ↦ b₀) 0 g
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
      (∃ (g₀ : ℕ → Ω → ℝ) (hg₀ : ∀ t, Measurable (g₀ t)),
        (∀ t ω, g t ω = WithLp.toLp 2 (fun _ ↦ g₀ t ω)) ∧ ℱ = oracleFiltration g₀ hg₀) ∧
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gradF ∧ IsMinOn f Set.univ 0 ∧
      (∃ ℓ > 0, ∀ z, f z = (ℓ / 2) * ‖z‖ ^ 2) ∧ xC = xN ∧
      IsUnbiasedOracle P ℱ gradF xN g ∧ HasBoundedVarianceNoise P ℱ σ gradF xN g ∧
      (∀ t ω, ‖xN t ω - 0‖ ≤ D) ∧
      IsUnbiasedOracle P ℱ gradF xC g ∧ HasBoundedVarianceNoise P ℱ σ gradF xC g ∧
      (∀ t ω, ‖xC t ω - 0‖ ≤ D) ∧
      StrictMono T_ ∧ (∀ n, 1 ≤ T_ n) ∧ Tendsto T_ atTop atTop ∧
      (∀ n, δ_ n ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧ 0 < cStar ∧ 0 < K ∧
      (∀ n, 2 * δ_ n ≤ P.real {ω | cStar ≤ f (avgIter xN (T_ n) ω) - f 0}) ∧
      (∀ n, 2 * δ_ n ≤ P.real {ω | cStar ≤ f (avgIter xC (T_ n) ω) - f 0}) ∧
      (∀ n, Real.log (1 / δ_ n) ≤ K * (1 + Real.log (T_ n : ℝ)) ^ 2) ∧
      (∀ (K₀ a b : ℝ) (P_poly : Polynomial ℝ), 0 < a → 0 < b →
        ¬ ∀ T : ℕ, 1 ≤ T → ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ P.real {ω | f (avgIter xN T ω) - f 0 ≤
            K₀ * ((T : ℝ) ^ (-a) + P_poly.eval (Real.log (1 / δ)) * (T : ℝ) ^ (-b))}) ∧
      (∀ (K₀ a b : ℝ) (P_poly : Polynomial ℝ), 0 < a → 0 < b →
        ¬ ∀ T : ℕ, 1 ≤ T → ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ P.real {ω | f (avgIter xC T ω) - f 0 ≤
            K₀ * ((T : ℝ) ^ (-a) + P_poly.eval (Real.log (1 / δ)) * (T : ℝ) ^ (-b))}) ∧
      (∀ ω, Tendsto (fun t ↦ xN t ω) atTop (𝓝 0)) ∧
      (∀ ω, Tendsto (fun T ↦ avgIter xN T ω) atTop (𝓝 0)) ∧
      Tendsto (fun T ↦ ∫ ω, f (avgIter xN T ω) - f 0 ∂P) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, g₀, hg₀, _, T_, δ_, _, K, hP, _, _, _, hunb₀, hbv₀, hbdd₀,
    hT_mono, hT_ge, hT_lim, hδ, hK, _, _, hprob₀, hlog₀, hx₀_lim, havg₀_lim, hexp₀_lim⟩ :=
    hp_cascade_persistent_displacement hL hσ hb₀ hη hD
  let d₀ := min (D / 4) (η / 4); let ℓ := min L (b₀ / (2 * η)); let cStar := ℓ * d₀ ^ 2 / 32
  have hcStar : 0 < cStar := by have := hpD₀_pos hη hD; have := hpEll_pos hL hb₀ hη; positivity
  have hℓ_pos := hpEll_pos hL hb₀ hη; have hℓ_le : ℓ ≤ L := min_le_left _ _
  let ℱ := oracleFiltration g₀ hg₀
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (ℓ / 2) * ‖z‖ ^ 2
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ ℓ • z
  let g : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ g₀ t ω)
  let xN := adaGradNormIter η b₀ 0 g; let xC := adaGradCoordIter η (fun _ ↦ b₀) 0 g
  let x₀ := adaGradNormIter η b₀ 0 g₀
  have hx_eq : xC = xN := by
    ext t ω i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v i)
      (adaGradCoordIter_finOne_eq_adaGradNormIter η b₀ 0 g t ω)
  have hx0 : ∀ t ω, xN t ω 0 = x₀ t ω := fun t ω ↦ by
    simpa [xN, x₀, g] using adaGradNormIter_finOne_eq_real η b₀ 0 g t ω
  have hx_smul : ∀ t ω, xN t ω = x₀ t ω • e₀ := fun t ω ↦ by ext i; fin_cases i; simp [e₀, hx0]
  have hg_smul : ∀ t ω, g t ω = g₀ t ω • e₀ := fun t ω ↦ by ext i; fin_cases i; simp [g, e₀]
  have hg_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t) := fun t ↦ by
    rw [show g t = fun ω ↦ g₀ t ω • e₀ from funext (hg_smul t)]
    exact ((measurable_oracleFiltration g₀ hg₀ t).stronglyMeasurable).smul stronglyMeasurable_const
  have h_unb : IsUnbiasedOracle P ℱ gradF xN g := by
    let toVec := ContinuousLinearMap.toSpanSingleton ℝ e₀
    have heq_g : ∀ t, g t = fun ω ↦ toVec (g₀ t ω) := fun t ↦ funext (hg_smul t)
    refine ⟨fun t ↦ by rw [heq_g t]; exact toVec.integrable_comp (hunb₀.1 t),
      fun t ↦ by
        rw [show (fun ω ↦ gradF (xN t ω)) = fun ω ↦ toVec (ℓ * x₀ t ω) by
          ext ω i; fin_cases i; simp [toVec, gradF, e₀, hx0]]
        exact toVec.integrable_comp (hunb₀.2.1 t),
      fun t ↦ ?_⟩
    have hint_smul : Integrable (g₀ t • fun _ : Ω ↦ e₀) P :=
      toVec.integrable_comp (hunb₀.1 t)
    have hsmul := condExp_smul_of_aestronglyMeasurable_right (m := ℱ t) (μ := P)
      (hunb₀.1 t) hint_smul (aestronglyMeasurable_const : AEStronglyMeasurable[ℱ t] (fun _ ↦ e₀) P)
    filter_upwards [hsmul, hunb₀.2.2 t] with ω hsm h0
    rw [show g t = g₀ t • fun _ ↦ e₀ from funext (hg_smul t), hsm]
    change P[g₀ t | ℱ t] ω • e₀ = gradF (xN t ω)
    have h0' : P[g₀ t | ℱ t] ω = ℓ * x₀ t ω := h0
    rw [h0']; ext i; fin_cases i; simp [gradF, e₀, hx0]
  have h_bv : HasBoundedVarianceNoise P ℱ σ gradF xN g := by
    have heq_sq : ∀ t ω, ‖g t ω - gradF (xN t ω)‖ ^ 2 = ‖g₀ t ω - ℓ * x₀ t ω‖ ^ 2 :=
      fun t ω ↦ by rw [lift1_norm_eq]; simp [g, gradF, hx0, Real.norm_eq_abs]
    refine ⟨hbv₀.1, fun t ↦ ?_, fun t ↦ ?_⟩ <;> simp_rw [heq_sq]
    · exact hbv₀.2.1 t
    · exact hbv₀.2.2 t
  have hbdd_N : ∀ t ω, ‖xN t ω - 0‖ ≤ D := fun t ω ↦ by
    rw [sub_zero, lift1_norm_eq, hx0]; simpa using (hbdd₀ t ω).1.trans (hbdd₀ t ω).2
  have havg_eq : ∀ T ω, avgIter xN T ω = avgIter x₀ T ω • e₀ := fun T ω ↦ by
    ext i; fin_cases i; simp [avgIter_def, e₀, hx0]
  have hf_avg_eq : ∀ T ω, f (avgIter xN T ω) - f 0 =
      (ℓ / 2) * (avgIter x₀ T ω) ^ 2 - (ℓ / 2) * (0 : ℝ) ^ 2 := fun T ω ↦ by
    dsimp [f]; rw [havg_eq, norm_smul, Real.norm_eq_abs]
    have he0 : ‖e₀‖ = 1 := by rw [lift1_norm_eq]; simp [e₀]
    simp [he0, sq_abs]
  have hprob_N : ∀ n, 2 * δ_ n ≤ P.real {ω | cStar ≤ f (avgIter xN (T_ n) ω) - f 0} :=
    fun n ↦ by simpa only [hf_avg_eq] using hprob₀ n
  have hf_meas : ∀ T, Measurable (fun ω ↦ f (avgIter xN T ω) - f 0) := fun T ↦ by
    simp_rw [hf_avg_eq]
    have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (x₀ t) := fun t ↦
      stronglyMeasurable_adaGradNormIter
        (fun s ↦ (measurable_oracleFiltration g₀ hg₀ s).stronglyMeasurable) t
    exact (((((stronglyMeasurable_avgIter hx_sm T).mono (ℱ.le T)).measurable).pow_const 2).const_mul
      (ℓ / 2)).sub measurable_const
  have hexcl_N := not_poly_polylog_conf_bound_of_hp_lower hcStar hT_ge hT_lim hδ hf_meas
    hprob_N hlog₀
  have h_min : IsMinOn f Set.univ 0 := fun z _ ↦ by
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (div_nonneg hℓ_pos.le zero_le_two) (sq_nonneg _)
  have hxN_lim : ∀ ω, Tendsto (fun t ↦ xN t ω) atTop (𝓝 0) := fun ω ↦ by
    simpa only [zero_smul] using
      ((hx₀_lim ω).smul (tendsto_const_nhds (x := e₀))).congr fun t ↦ (hx_smul t ω).symm
  have havgN_lim : ∀ ω, Tendsto (fun T ↦ avgIter xN T ω) atTop (𝓝 0) := fun ω ↦ by
    simpa only [zero_smul] using
      ((havg₀_lim ω).smul (tendsto_const_nhds (x := e₀))).congr fun T ↦ (havg_eq T ω).symm
  have h_unbC : IsUnbiasedOracle P ℱ gradF xC g := hx_eq ▸ h_unb
  have h_bvC : HasBoundedVarianceNoise P ℱ σ gradF xC g := hx_eq ▸ h_bv
  have hexpN_lim : Tendsto (fun T ↦ ∫ ω, f (avgIter xN T ω) - f 0 ∂P) atTop (𝓝 0) := by
    simpa only [hf_avg_eq, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using hexp₀_lim
  refine ⟨Ω, mΩ, P, ℱ, f, gradF, g, T_, δ_, cStar, K, hP, hg_sm, ⟨g₀, hg₀, fun _ _ ↦ rfl, rfl⟩,
    convexOn_finOne_quad hℓ_pos.le, hasLipschitzGrad_finOne_quad hℓ_pos.le hℓ_le, h_min,
    ⟨ℓ, hℓ_pos, fun _ ↦ rfl⟩, hx_eq, h_unb, h_bv, hbdd_N, h_unbC, h_bvC,
    fun t ω ↦ by rw [show adaGradCoordIter η (fun _ ↦ b₀) 0 g = xN from hx_eq]; exact hbdd_N t ω,
    hT_mono, hT_ge, hT_lim, hδ, hcStar, hK, hprob_N,
    fun n ↦ by rw [show adaGradCoordIter η (fun _ ↦ b₀) 0 g = xN from hx_eq]; exact hprob_N n,
    hlog₀, hexcl_N,
    fun K₀ a b P_poly ha hb ↦ by
      rw [show adaGradCoordIter η (fun _ ↦ b₀) 0 g = xN from hx_eq]
      exact hexcl_N K₀ a b P_poly ha hb,
    hxN_lim, havgN_lim, hexpN_lim⟩

end MainTheorems

end Papers.arxiv_2609_32729

end

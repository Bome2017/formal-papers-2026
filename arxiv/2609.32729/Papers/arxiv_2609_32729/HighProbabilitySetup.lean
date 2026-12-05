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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_32729.Setup

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Independence.CondExp

/-!
# High-Probability Lower-Bound Implication and Appendix B Cascade Setup

Impossibility deduction from a high-probability lower-bound sequence (`thm:hp`) together with the
Appendix B (`app:hp`) cascade constants, product space `Geometric(1/2) ⊗ Uniform[0,1)^ℕ`,
enlarged filtration, adaptive piecewise-constant gradient oracle, pathwise trajectory bounds, and
verification of conditional unbiasedness and bounded variance.

## Main declarations

* `Papers.arxiv_2609_32729.not_poly_polylog_conf_bound_of_hp_lower`: deduction of the
  impossibility of polynomial rates with polylogarithmic confidence from the lower-bound pair.
* `Papers.arxiv_2609_32729.hpMeasure`, `Papers.arxiv_2609_32729.hpOracle`: Appendix B product
  probability space and adaptive stochastic gradient oracle.
* `Papers.arxiv_2609_32729.hpDesignated_eq_and_bound`: exact accumulator/iterate formulas along
  the designated alternating cascade and uniform iterate bound `|x_t| ≤ 2 * d₀`.
* `Papers.arxiv_2609_32729.isUnbiasedOracle_hpOracle`,
  `Papers.arxiv_2609_32729.hasBoundedVarianceNoise_hpOracle`: conditional unbiasedness and
  bounded variance of `hpOracle` with respect to its natural filtration.

## Source correspondence

* `reults.tex` Section 2.2:
  `not_poly_polylog_conf_bound_of_hp_lower`.
* `appendix-new.tex` Section `\label{app:hp}`: cascade definitions (`hpD₀_apply`, `hpEll_apply`),
  `hpDesignated_eq_and_bound`, `isUnbiasedOracle_hpOracle`, and
  `hasBoundedVarianceNoise_hpOracle`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Deduction of the confidence impossibility from the lower-bound pair -/

section ImpossibilityImplication

private lemma abs_polynomial_eval_le_of_nonneg {P : Polynomial ℝ} {y : ℝ} (hy : 0 ≤ y) :
    |P.eval y| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + y) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, abs_pow, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hy (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (abs_nonneg _)

private lemma tendsto_one_add_log_pow_mul_rpow_neg {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ (1 + Real.log t) ^ m * t ^ (-b)) atTop (𝓝 0) := by
  have h_little : (fun t : ℝ ↦ Real.log t ^ (m : ℝ) / t ^ b) =o[atTop] (fun _ ↦ (1 : ℝ)) := by
    simpa [Asymptotics.isLittleO_one_iff] using
      (isLittleO_log_rpow_rpow_atTop (m : ℝ) hb).tendsto_div_nhds_zero
  have h_lim :
      Tendsto (fun t : ℝ ↦ ((2 : ℝ) ^ m) * (Real.log t ^ (m : ℝ) / t ^ b)) atTop (𝓝 0) := by
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).mp h_little).const_mul ((2 : ℝ) ^ m)
  refine squeeze_zero_norm' ?_ h_lim
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlog1 : 1 ≤ Real.log t := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log t)
    (by linarith : 1 + Real.log t ≤ 2 * Real.log t) m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) m),
    abs_of_nonneg (Real.rpow_nonneg ht_pos.le (-b)), Real.rpow_neg ht_pos.le,
    ← div_eq_mul_inv, Real.rpow_natCast]
  calc (1 + Real.log t) ^ m / t ^ b ≤ (2 * Real.log t) ^ m / t ^ b :=
        div_le_div_of_nonneg_right hpow (by positivity)
    _ = (2 : ℝ) ^ m * (Real.log t ^ m / t ^ b) := by rw [mul_pow, mul_div_assoc']

/-- Any lower-bound sequence `2 * δ_n ≤ P{f(avgIter x T_n) - f xStar ≥ cStar}` with
`log(1/δ_n) ≤ K * (1 + log T_n)^2` and `T_n → ∞` rules out every uniform polynomial average-iterate
rate with polylogarithmic confidence dependence. -/
theorem not_poly_polylog_conf_bound_of_hp_lower {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} {xStar : E} {x : ℕ → Ω → E} {T_ : ℕ → ℕ} {δ_ : ℕ → ℝ} {cStar K : ℝ}
    (hcStar : 0 < cStar) (hT_ge : ∀ n, 1 ≤ T_ n)
    (hT_lim : Tendsto T_ atTop atTop) (hδ : ∀ n, δ_ n ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hf_meas : ∀ T, Measurable (fun ω ↦ f (avgIter x T ω) - f xStar))
    (hprob : ∀ n, 2 * δ_ n ≤ P.real {ω | cStar ≤ f (avgIter x (T_ n) ω) - f xStar})
    (hlog : ∀ n, Real.log (1 / δ_ n) ≤ K * (1 + Real.log (T_ n : ℝ)) ^ 2) :
    ∀ (K₀ a b : ℝ) (P_poly : Polynomial ℝ), 0 < a → 0 < b →
      ¬ ∀ T : ℕ, 1 ≤ T → ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        1 - δ ≤ P.real {ω | f (avgIter x T ω) - f xStar ≤
          K₀ * ((T : ℝ) ^ (-a) + P_poly.eval (Real.log (1 / δ)) * (T : ℝ) ^ (-b))} := by
  intro K₀ a b P_poly ha hb hbound
  let d := P_poly.natDegree; let C_P := ∑ i ∈ Finset.range (d + 1), |P_poly.coeff i|
  let u : ℕ → ℝ := fun n ↦
    K₀ * ((T_ n : ℝ) ^ (-a) + P_poly.eval (Real.log (1 / δ_ n)) * (T_ n : ℝ) ^ (-b))
  have hT_real : Tendsto (fun n ↦ (T_ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hT_lim
  have hterm1 : Tendsto (fun n ↦ (T_ n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp hT_real
  have hterm2_lim : Tendsto (fun n ↦ (C_P * (1 + K) ^ d) *
      ((1 + Real.log (T_ n : ℝ)) ^ (2 * d) * (T_ n : ℝ) ^ (-b))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_one_add_log_pow_mul_rpow_neg hb (2 * d)).comp hT_real).const_mul
        (C_P * (1 + K) ^ d)
  have hterm2 : Tendsto (fun n ↦ P_poly.eval (Real.log (1 / δ_ n)) * (T_ n : ℝ) ^ (-b))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hterm2_lim
    have hT_pos : (0 : ℝ) < T_ n := Nat.cast_pos.mpr (hT_ge n)
    have hlogT_nn : 0 ≤ Real.log (T_ n : ℝ) := Real.log_nonneg (by exact_mod_cast hT_ge n)
    have hinv_gt : 2 < 1 / δ_ n := (lt_div_iff₀ (hδ n).1).mpr (by linarith [(hδ n).2])
    have hy_nn : 0 ≤ Real.log (1 / δ_ n) := Real.log_nonneg (by linarith)
    have h1y : 1 + Real.log (1 / δ_ n) ≤ (1 + K) * (1 + Real.log (T_ n : ℝ)) ^ 2 := by
      have : 1 ≤ (1 + Real.log (T_ n : ℝ)) ^ 2 := by nlinarith
      nlinarith [hlog n]
    have h_abs_poly : |P_poly.eval (Real.log (1 / δ_ n))| ≤
        C_P * (1 + K) ^ d * (1 + Real.log (T_ n : ℝ)) ^ (2 * d) := by
      calc |P_poly.eval (Real.log (1 / δ_ n))|
          ≤ C_P * (1 + Real.log (1 / δ_ n)) ^ d := abs_polynomial_eval_le_of_nonneg hy_nn
        _ ≤ C_P * ((1 + K) * (1 + Real.log (T_ n : ℝ)) ^ 2) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1y d)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = C_P * (1 + K) ^ d * (1 + Real.log (T_ n : ℝ)) ^ (2 * d) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hT_pos.le (-b))]
    exact (mul_le_mul_of_nonneg_right h_abs_poly (Real.rpow_nonneg hT_pos.le (-b))).trans_eq
      (by ring)
  obtain ⟨n, hn⟩ := (((by simpa [u] using (hterm1.add hterm2).const_mul K₀ :
    Tendsto u atTop (𝓝 0))).eventually (gt_mem_nhds hcStar)).exists
  let A : Set Ω := {ω | f (avgIter x (T_ n) ω) - f xStar ≤ u n}
  let B : Set Ω := {ω | cStar ≤ f (avgIter x (T_ n) ω) - f xStar}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at hA hB; linarith
  have hA_low := hbound (T_ n) (hT_ge n) (δ_ n) (hδ n)
  have hB_low := hprob n
  have h_sum_le : P.real A + P.real B ≤ 1 := by
    rw [← measureReal_union hdisj ((hf_meas (T_ n)) measurableSet_Ici)
      (measure_ne_top P A) (measure_ne_top P B)]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  linarith [(hδ n).1]

end ImpossibilityImplication

/-! ### Appendix B cascade constants, probability space, and oracle -/

section CascadeSetup

/-- Step-size/diameter scale `d₀ = min (D / 4) (η / 4)` in Appendix B. -/
def hpD₀ (η D : ℝ) : ℝ := min (D / 4) (η / 4)

/-- Definitional expansion of `hpD₀`. -/
theorem hpD₀_apply (η D : ℝ) : hpD₀ η D = min (D / 4) (η / 4) := rfl

/-- Quadratic curvature `ℓ = min L (b₀ / (2 * η))` in Appendix B. -/
def hpEll (L b₀ η : ℝ) : ℝ := min L (b₀ / (2 * η))

/-- Definitional expansion of `hpEll`. -/
theorem hpEll_apply (L b₀ η : ℝ) : hpEll L b₀ η = min L (b₀ / (2 * η)) := rfl

/-- Dimensionless cascade ratio `r = d₀ / √(η^2 - d₀^2)` in Appendix B. -/
def hpRatio (η D : ℝ) : ℝ := hpD₀ η D / Real.sqrt (η ^ 2 - hpD₀ η D ^ 2)

/-- Geometric growth base `R = √(1 + r^2) > 1` for the Appendix B cascade. -/
def hpBase (η D : ℝ) : ℝ := Real.sqrt (1 + hpRatio η D ^ 2)

/-- Designated gradient magnitude `M_t = r * b₀ * R^t` at step `t`. -/
def hpM (b₀ η D : ℝ) (t : ℕ) : ℝ := hpRatio η D * b₀ * hpBase η D ^ t

/-- Designated-step probability `p_t = min (1 / 4) (σ^2 / (4 * M_t^2))` at step `t`. -/
def hpP (σ b₀ η D : ℝ) (t : ℕ) : ℝ := min (1 / 4) (σ ^ 2 / (4 * hpM b₀ η D t ^ 2))

/-- Base designated-step probability scale `p_* = min (1 / 4) (σ^2 / (4 * (r * b₀)^2))`. -/
def hpPStar (σ b₀ η D : ℝ) : ℝ := min (1 / 4) (σ ^ 2 / (4 * (hpRatio η D * b₀) ^ 2))

/-- Designated alternating gradient `g_t^* = (-1)^t * M_t` along the cascade path. -/
def hpDesig (b₀ η D : ℝ) (t : ℕ) : ℝ := (-1 : ℝ) ^ t * hpM b₀ η D t

/-- Definitional expansion of `hpDesig`. -/
theorem hpDesig_def (b₀ η D : ℝ) (t : ℕ) : hpDesig b₀ η D t = (-1 : ℝ) ^ t * hpM b₀ η D t := rfl

/-- Designated iterate trajectory: `0` at even times and `-d₀` at odd times. -/
def hpDetX (η D : ℝ) (t : ℕ) : ℝ := if Even t then 0 else -hpD₀ η D

/-- Definitional evaluation of `hpDetX` at time `t`. -/
theorem hpDetX_apply (η D : ℝ) (t : ℕ) : hpDetX η D t = if Even t then 0 else -hpD₀ η D := rfl

/-- Positivity of `hpD₀ η D` for positive `η, D`. -/
theorem hpD₀_pos {η D : ℝ} (hη : 0 < η) (hD : 0 < D) : 0 < hpD₀ η D :=
  lt_min (by positivity) (by positivity)

/-- Positivity of `hpEll L b₀ η` for positive `L, b₀, η`. -/
theorem hpEll_pos {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    0 < hpEll L b₀ η := lt_min hL (by positivity)

/-- Effective step-size bound `η * ℓ / b₀ ≤ 1 / 2`. -/
theorem hpEll_mul_eta_div_le {L b₀ η : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) :
    η * hpEll L b₀ η / b₀ ≤ 1 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_right L (b₀ / (2 * η))) hη.le
  rw [show η * (b₀ / (2 * η)) = b₀ / 2 by field_simp [hη.ne']] at h1
  dsimp only [hpEll]; rw [div_le_iff₀ hb₀]; linarith

private lemma eta_sq_sub_hpD₀_sq_pos {η D : ℝ} (hη : 0 < η) (hD : 0 < D) :
    0 < η ^ 2 - hpD₀ η D ^ 2 := by
  have := hpD₀_pos hη hD
  have : hpD₀ η D < η := (min_le_right (D / 4) (η / 4)).trans_lt (by linarith)
  nlinarith

private lemma hpRatio_pos {η D : ℝ} (hη : 0 < η) (hD : 0 < D) : 0 < hpRatio η D :=
  div_pos (hpD₀_pos hη hD) (Real.sqrt_pos.mpr (eta_sq_sub_hpD₀_sq_pos hη hD))

/-- Strict lower bound `1 < hpBase η D` on the cascade growth factor. -/
theorem one_lt_hpBase {η D : ℝ} (hη : 0 < η) (hD : 0 < D) : 1 < hpBase η D := by
  rw [hpBase, Real.lt_sqrt zero_le_one, one_pow]
  linarith [sq_pos_of_pos (hpRatio_pos hη hD)]

/-- Positivity of `hpBase η D` for positive `η, D`. -/
theorem hpBase_pos {η D : ℝ} (hη : 0 < η) (hD : 0 < D) : 0 < hpBase η D :=
  zero_lt_one.trans (one_lt_hpBase hη hD)

private lemma eta_mul_hpRatio_div_hpBase {η D : ℝ} (hη : 0 < η) (hD : 0 < D) :
    η * hpRatio η D / hpBase η D = hpD₀ η D := by
  have hsub := eta_sq_sub_hpD₀_sq_pos hη hD; have hsqrt := Real.sqrt_pos.mpr hsub
  have hid : 1 + hpRatio η D ^ 2 = (η / Real.sqrt (η ^ 2 - hpD₀ η D ^ 2)) ^ 2 := by
    rw [hpRatio, div_pow, div_pow, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']; ring
  rw [hpBase, hid, Real.sqrt_sq (by positivity), hpRatio]; field_simp [hη.ne', hsqrt.ne']

/-- Positivity of the designated gradient magnitude `hpM b₀ η D t`. -/
theorem hpM_pos {b₀ η D : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) (t : ℕ) :
    0 < hpM b₀ η D t := by
  have := hpRatio_pos hη hD; have := hpBase_pos hη hD; dsimp [hpM]; positivity

/-- Positivity of the designated-step probability `hpP σ b₀ η D t`. -/
theorem hpP_pos {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D)
    (t : ℕ) : 0 < hpP σ b₀ η D t := by
  have := hpM_pos hb₀ hη hD t; exact lt_min (by norm_num) (by positivity)

/-- Positivity of the base probability scale `hpPStar σ b₀ η D`. -/
theorem hpPStar_pos {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    0 < hpPStar σ b₀ η D := by
  have := hpRatio_pos hη hD; exact lt_min (by norm_num) (by positivity)

/-- Gradient bound `ℓ * d₀ ≤ M_t / 2` ensuring well-defined cascade transition probabilities. -/
theorem hpEll_mul_hpD₀_le_hpM_half {L b₀ η D : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (t : ℕ) : hpEll L b₀ η * hpD₀ η D ≤ hpM b₀ η D t / 2 := by
  have hd_pos := hpD₀_pos hη hD; have hsub := eta_sq_sub_hpD₀_sq_pos hη hD
  have hsq : Real.sqrt (η ^ 2 - hpD₀ η D ^ 2) ≤ Real.sqrt (η ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (hpD₀ η D)])
  rw [Real.sqrt_sq hη.le] at hsq
  have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hsub) hsq
  have h_ell := mul_le_mul_of_nonneg_right (min_le_right L (b₀ / (2 * η))) hd_pos.le
  have h_r : (b₀ / (2 * η)) * hpD₀ η D ≤ hpRatio η D * b₀ / 2 := by
    rw [show (b₀ / (2 * η)) * hpD₀ η D = (b₀ * hpD₀ η D / 2) * (1 / η) by ring,
      show hpRatio η D * b₀ / 2 =
        (b₀ * hpD₀ η D / 2) * (1 / Real.sqrt (η ^ 2 - hpD₀ η D ^ 2)) by rw [hpRatio]; ring]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h_m : hpRatio η D * b₀ / 2 ≤ hpM b₀ η D t / 2 := by
    have hr := hpRatio_pos hη hD; have hR1 := one_le_pow₀ (one_lt_hpBase hη hD).le (n := t)
    rw [hpM, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ hpRatio η D * b₀)]
  exact h_ell.trans (h_r.trans h_m)

/-- Lower bound `p_* / R^{2t} ≤ p_t` on the designated-step probability at step `t`. -/
theorem hpPStar_mul_inv_pow_le_hpP {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (t : ℕ) :
    hpPStar σ b₀ η D / hpBase η D ^ (2 * t) ≤ hpP σ b₀ η D t := by
  have hR_ge : 1 ≤ hpBase η D ^ (2 * t) := one_le_pow₀ (one_lt_hpBase hη hD).le
  refine le_min ((div_le_self (hpPStar_pos hσ hb₀ hη hD).le hR_ge).trans (min_le_left _ _)) ?_
  have hM_sq : hpM b₀ η D t ^ 2 = (hpRatio η D * b₀) ^ 2 * hpBase η D ^ (2 * t) := by
    rw [hpM, mul_pow, ← pow_mul, mul_comm t 2]
  rw [hM_sq, show σ ^ 2 / (4 * ((hpRatio η D * b₀) ^ 2 * hpBase η D ^ (2 * t))) =
      (σ ^ 2 / (4 * (hpRatio η D * b₀) ^ 2)) / hpBase η D ^ (2 * t) by ring]
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)

/-- Geometric(1/2) horizon-index distribution `P(N = k) = 2^{-(k + 1)}` on `ℕ`. -/
def hpGeom : Measure ℕ :=
  ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩

/-- Uniform probability measure on `[0, 1) ⊆ ℝ`. -/
def hpUnif : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Countable i.i.d. `Uniform[0, 1)` product measure on `ℕ → ℝ`. -/
def hpUnifPi : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ hpUnif)

/-- Definitional expansion of `hpUnifPi`. -/
theorem hpUnifPi_def : hpUnifPi = Measure.infinitePi (fun _ : ℕ ↦ hpUnif) := rfl

/-- Ambient product probability measure `Geometric(1/2) ⊗ Uniform[0, 1)^ℕ` on `ℕ × (ℕ → ℝ)`. -/
def hpMeasure : Measure (ℕ × (ℕ → ℝ)) := hpGeom.prod hpUnifPi

/-- Definitional expansion of `hpMeasure`. -/
theorem hpMeasure_def : hpMeasure = hpGeom.prod hpUnifPi := rfl

/-- `hpGeom` is a probability measure. -/
theorem isProb_hpGeom : IsProbabilityMeasure hpGeom := by dsimp [hpGeom]; infer_instance

/-- `hpUnif` is a probability measure. -/
theorem isProb_hpUnif : IsProbabilityMeasure hpUnif := ⟨by
  rw [hpUnif, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- `hpUnifPi` is a probability measure. -/
theorem isProb_hpUnifPi : IsProbabilityMeasure hpUnifPi := by
  have : ∀ _ : ℕ, IsProbabilityMeasure hpUnif := fun _ ↦ isProb_hpUnif
  dsimp [hpUnifPi]; infer_instance

/-- `hpMeasure` is a probability measure. -/
theorem isProb_hpMeasure : IsProbabilityMeasure hpMeasure := by
  have := isProb_hpGeom; have := isProb_hpUnifPi; dsimp [hpMeasure]; infer_instance

/-- Singleton probability mass `hpGeom {k} = (1 / 2)^(k + 1)`. -/
theorem hpGeom_singleton (k : ℕ) :
    hpGeom {k} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  have hp0 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h; have hval := congrArg Subtype.val h; norm_num at hval
  rw [hpGeom, ProbabilityTheory.geometricMeasure_singleton hp0 k]; congr 1; norm_num [pow_succ]

/-- Interval measure `hpUnif [u, v) = v - u` for `0 ≤ u ≤ v ≤ 1`. -/
theorem hpUnif_Ico {u v : ℝ} (hu : 0 ≤ u) (_huv : u ≤ v) (hv : v ≤ 1) :
    hpUnif (Set.Ico u v) = ENNReal.ofReal (v - u) := by
  rw [hpUnif, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico hu hv), Real.volume_Ico]

private lemma setIntegral_indicator_Ico_hpUnif {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    ∫ y, (Set.Ico u v).indicator (fun _ ↦ c) y ∂hpUnif = (v - u) * c := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, measureReal_def,
    hpUnif_Ico hu huv hv, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

/-- Prefix projection `ω ↦ (ω.1, ω.2|_{Fin t})` onto the horizon index and first `t` uniforms. -/
def hpPrefixProj (t : ℕ) (ω : ℕ × (ℕ → ℝ)) : ℕ × (Fin t → ℝ) :=
  (ω.1, fun s : Fin t ↦ ω.2 s.1)

private lemma measurable_hpPrefixProj (t : ℕ) : Measurable (hpPrefixProj t) :=
  measurable_fst.prodMk (Measurable.of_eval fun s ↦ (measurable_pi_apply s.1).comp measurable_snd)

private def hpEnlargedFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ × (ℕ → ℝ))) where
  seq t := MeasurableSpace.comap (hpPrefixProj t) inferInstance
  mono' t t' htt' := by
    change MeasurableSpace.comap (hpPrefixProj t) inferInstance ≤
      MeasurableSpace.comap (hpPrefixProj t') inferInstance
    let proj : ℕ × (Fin t' → ℝ) → ℕ × (Fin t → ℝ) :=
      fun p ↦ (p.1, fun s : Fin t ↦ p.2 ⟨s.1, lt_of_lt_of_le s.2 htt'⟩)
    have hproj : Measurable proj := measurable_fst.prodMk
      (Measurable.of_eval fun s ↦ (measurable_pi_apply _).comp measurable_snd)
    rw [show hpPrefixProj t = proj ∘ hpPrefixProj t' from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' t := (measurable_hpPrefixProj t).comap_le

private lemma indep_coord_hpEnlargedFiltration (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) inferInstance)
      (hpEnlargedFiltration t) hpMeasure := by
  have : IsProbabilityMeasure hpGeom := isProb_hpGeom
  have : IsProbabilityMeasure hpUnifPi := isProb_hpUnifPi
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  rw [indep_iff_forall_indepSet]
  intro S T hS hT; rcases hS with ⟨B, hB, rfl⟩; rcases hT with ⟨A, hA, rfl⟩
  have hmeasS : MeasurableSet ((fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) ⁻¹' B) :=
    hB.preimage ((measurable_pi_apply t).comp measurable_snd)
  have hmeasT : MeasurableSet (hpPrefixProj t ⁻¹' A) := hA.preimage (measurable_hpPrefixProj t)
  rw [indepSet_iff_measure_inter_eq_mul (μ := hpMeasure) hmeasS hmeasT]
  let fY : (ℕ → ℝ) → ℝ := fun u ↦ u t; let fX : (ℕ → ℝ) → Fin t → ℝ := fun u s ↦ u s.1
  have hpi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ hpUnif) (X := fun _ (x : ℝ) ↦ x)
    fun _ ↦ measurable_id
  have hfin := hpi.indepFun_finset {t} (Finset.range t)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) fun i ↦ measurable_pi_apply i
  have hind : IndepFun fY fX hpUnifPi := by
    let gL : (({t} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
    let gR : (↥(Finset.range t) → ℝ) → Fin t → ℝ :=
      fun g s ↦ g ⟨s.1, Finset.mem_range.mpr s.2⟩
    have hgL : Measurable gL := measurable_pi_apply _
    have hgR : Measurable gR := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact hfin.comp hgL hgR
  rw [hpMeasure, Measure.prod_apply (hmeasS.inter hmeasT), Measure.prod_apply hmeasT]
  have hS_eq : (hpGeom.prod hpUnifPi) ((fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) ⁻¹' B) =
      hpUnifPi (fY ⁻¹' B) := by
    change (hpGeom.prod hpUnifPi) (Prod.snd ⁻¹' (fY ⁻¹' B)) = _
    rw [← Measure.map_apply measurable_snd (hB.preimage (measurable_pi_apply t)),
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [hS_eq]
  have hcongr : (fun k : ℕ ↦ hpUnifPi (Prod.mk k ⁻¹'
      ((fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) ⁻¹' B ∩ hpPrefixProj t ⁻¹' A))) =
      fun k : ℕ ↦ hpUnifPi (fY ⁻¹' B) * hpUnifPi (Prod.mk k ⁻¹' (hpPrefixProj t ⁻¹' A)) := by
    ext k
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind B (Prod.mk k ⁻¹' A) hB
      (hA.preimage measurable_prodMk_left)
  rw [hcongr, lintegral_const_mul _]; exact measurable_from_top

private lemma map_coord_hpMeasure (t : ℕ) :
    hpMeasure.map (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) = hpUnif := by
  have : IsProbabilityMeasure hpGeom := isProb_hpGeom
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  have : IsProbabilityMeasure hpUnifPi := isProb_hpUnifPi
  have : SFinite hpUnifPi := inferInstance
  rw [show (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 t) = (fun u : ℕ → ℝ ↦ u t) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply t) measurable_snd, hpMeasure,
    Measure.map_snd_prod, measure_univ, one_smul, hpUnifPi, Measure.infinitePi_map_eval]

/-- Single-step piecewise-constant randomized oracle map taking `y ∈ [0, 1)` to `{±M_t, h}`. -/
def hpStepFn (σ b₀ η D : ℝ) (t : ℕ) (act : Bool) (h y : ℝ) : ℝ :=
  if act then
    let a := (hpP σ b₀ η D t / 2) * (1 + h / hpM b₀ η D t)
    let b := (hpP σ b₀ η D t / 2) * (1 - h / hpM b₀ η D t)
    if y < a then hpM b₀ η D t else if y < a + b then -hpM b₀ η D t else h
  else h

/-- Definitional evaluation of `hpStepFn`. -/
theorem hpStepFn_apply (σ b₀ η D : ℝ) (t : ℕ) (act : Bool) (h y : ℝ) :
    hpStepFn σ b₀ η D t act h y =
      if act then
        let a := (hpP σ b₀ η D t / 2) * (1 + h / hpM b₀ η D t)
        let b := (hpP σ b₀ η D t / 2) * (1 - h / hpM b₀ η D t)
        if y < a then hpM b₀ η D t else if y < a + b then -hpM b₀ η D t else h
      else h := rfl

private lemma measurable_hpStepFn (σ b₀ η D : ℝ) (t : ℕ) :
    Measurable (fun p : (Bool × ℝ) × ℝ ↦ hpStepFn σ b₀ η D t p.1.1 p.1.2 p.2) := by
  have ha : Measurable (fun p : (Bool × ℝ) × ℝ ↦
      (hpP σ b₀ η D t / 2) * (1 + p.1.2 / hpM b₀ η D t)) := by fun_prop
  have hb : Measurable (fun p : (Bool × ℝ) × ℝ ↦
      (hpP σ b₀ η D t / 2) * (1 - p.1.2 / hpM b₀ η D t)) := by fun_prop
  refine Measurable.ite ((measurable_fst.fst) (measurableSet_singleton true)) ?_
    (measurable_fst.snd)
  exact Measurable.ite (measurableSet_lt measurable_snd ha) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd (ha.add hb)) measurable_const
      measurable_fst.snd)

/-- Deterministic single-step transition of `hpOracle` given current state `st`, horizon index `n`,
and uniform draw `y`. -/
def hpDetStep (L σ b₀ η D : ℝ) (t : ℕ) (st : ℝ × ℝ × Bool) (n : ℕ) (y : ℝ) : ℝ :=
  hpStepFn σ b₀ η D t (st.2.2 && decide (t < 2 * n + 1)) (hpEll L b₀ η * st.1) y

private lemma measurable_bool_and {α : Type*} [MeasurableSpace α] {a b : α → Bool}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x ↦ a x && b x) := by
  have heq : (fun x ↦ a x && b x) = fun x ↦ if a x = true then b x else false := by
    ext x; cases a x <;> rfl
  rw [heq]
  exact Measurable.ite (ha (measurableSet_singleton true)) hb measurable_const

private lemma measurable_hpDetStep (L σ b₀ η D : ℝ) (t : ℕ) :
    Measurable (fun q : (ℝ × ℝ × Bool) × ℕ × ℝ ↦ hpDetStep L σ b₀ η D t q.1 q.2.1 q.2.2) := by
  have hbool : Measurable
      (fun q : (ℝ × ℝ × Bool) × ℕ × ℝ ↦ q.1.2.2 && decide (t < 2 * q.2.1 + 1)) :=
    measurable_bool_and ((measurable_snd.comp measurable_snd).comp measurable_fst)
      ((@measurable_from_top ℕ Bool _ (fun n ↦ decide (t < 2 * n + 1))).comp
        (measurable_fst.comp measurable_snd))
  exact (measurable_hpStepFn σ b₀ η D t).comp
    ((hbool.prodMk
      ((measurable_const (a := hpEll L b₀ η)).mul (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Finite-prefix state recursion `(x_t, b_t^2, active_t)` on `ℕ × (Fin t → ℝ)`. -/
def hpDetState (L σ b₀ η D : ℝ) : (t : ℕ) → ℕ × (Fin t → ℝ) → ℝ × ℝ × Bool
  | 0, _ => (0, b₀ ^ 2, true)
  | t + 1, p =>
    let st := hpDetState L σ b₀ η D t (p.1, fun s : Fin t ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
    let g := hpDetStep L σ b₀ η D t st p.1 (p.2 ⟨t, Nat.lt_succ_self t⟩)
    let bSq := st.2.1 + g ^ 2
    (st.1 - (η / Real.sqrt bSq) * g, bSq, st.2.2 && decide (g = hpDesig b₀ η D t))

/-- Joint triple `(x_t, b_t^2, active_t)` tracking the iterate, squared accumulator, and
whether all steps prior to `t` matched the designated cascade. -/
def hpState (L σ b₀ η D : ℝ) (t : ℕ) (ω : ℕ × (ℕ → ℝ)) : ℝ × ℝ × Bool :=
  hpDetState L σ b₀ η D t (hpPrefixProj t ω)

/-- Appendix B stochastic gradient oracle `g_t` on `ℕ × (ℕ → ℝ)`. -/
def hpOracle (L σ b₀ η D : ℝ) (t : ℕ) (ω : ℕ × (ℕ → ℝ)) : ℝ :=
  hpDetStep L σ b₀ η D t (hpState L σ b₀ η D t ω) ω.1 (ω.2 t)

/-- Unfolding `hpOracle L σ b₀ η D t ω` in terms of `hpStepFn` and `hpState`. -/
theorem hpOracle_eq_stepFn (L σ b₀ η D : ℝ) (t : ℕ) (ω : ℕ × (ℕ → ℝ)) :
    hpOracle L σ b₀ η D t ω = hpStepFn σ b₀ η D t
      ((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1))
      (hpEll L b₀ η * (hpState L σ b₀ η D t ω).1) (ω.2 t) := rfl

private lemma measurable_hpDetState (L σ b₀ η D : ℝ) (t : ℕ) :
    Measurable (hpDetState L σ b₀ η D t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hprev : Measurable (fun p : ℕ × (Fin (k + 1) → ℝ) ↦
        (p.1, fun s : Fin k ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun s ↦ (measurable_pi_apply _).comp measurable_snd)
    have hst := ih.comp hprev
    have hg := (measurable_hpDetStep L σ b₀ η D k).comp
      (hst.prodMk (measurable_fst.prodMk
        ((measurable_pi_apply ⟨k, Nat.lt_succ_self k⟩).comp measurable_snd)))
    have hbSq := ((measurable_fst.comp measurable_snd).comp hst).add (hg.pow_const 2)
    have hx := (measurable_fst.comp hst).sub
      (((measurable_const (a := η)).div (Real.continuous_sqrt.measurable.comp hbSq)).mul hg)
    have hdec : Measurable (fun p : ℕ × (Fin (k + 1) → ℝ) ↦
        decide (hpDetStep L σ b₀ η D k
          (hpDetState L σ b₀ η D k (p.1, fun s : Fin k ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩))
          p.1 (p.2 ⟨k, Nat.lt_succ_self k⟩) = hpDesig b₀ η D k)) := by
      have heq : (fun p : ℕ × (Fin (k + 1) → ℝ) ↦
          decide (hpDetStep L σ b₀ η D k
            (hpDetState L σ b₀ η D k (p.1, fun s : Fin k ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩))
            p.1 (p.2 ⟨k, Nat.lt_succ_self k⟩) = hpDesig b₀ η D k)) =
          fun p ↦ if hpDetStep L σ b₀ η D k
            (hpDetState L σ b₀ η D k (p.1, fun s : Fin k ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩))
            p.1 (p.2 ⟨k, Nat.lt_succ_self k⟩) = hpDesig b₀ η D k then true else false := by
        ext p; split_ifs with h <;> simp [h]
      rw [heq]
      exact Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const
        measurable_const
    have hok := measurable_bool_and ((measurable_snd.comp measurable_snd).comp hst) hdec
    exact hx.prodMk (hbSq.prodMk hok)

private lemma measurable_hpOracle_enlarged (L σ b₀ η D : ℝ) (t : ℕ) :
    Measurable[hpEnlargedFiltration (t + 1)] (hpOracle L σ b₀ η D t) := by
  have hprev : Measurable (fun p : ℕ × (Fin (t + 1) → ℝ) ↦
      (p.1, fun s : Fin t ↦ p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩)) :=
    measurable_fst.prodMk (Measurable.of_eval fun s ↦ (measurable_pi_apply _).comp measurable_snd)
  have hgdet := (measurable_hpDetStep L σ b₀ η D t).comp
    (((measurable_hpDetState L σ b₀ η D t).comp hprev).prodMk
      (measurable_fst.prodMk ((measurable_pi_apply ⟨t, Nat.lt_succ_self t⟩).comp measurable_snd)))
  exact hgdet.comp (comap_measurable (hpPrefixProj (t + 1)))

/-- Global Borel measurability of `hpOracle L σ b₀ η D t`. -/
theorem measurable_hpOracle (L σ b₀ η D : ℝ) (t : ℕ) :
    Measurable (hpOracle L σ b₀ η D t) :=
  (measurable_hpOracle_enlarged L σ b₀ η D t).mono (hpEnlargedFiltration.le (t + 1)) le_rfl

private lemma oracleFiltration_le_enlarged (L σ b₀ η D : ℝ) (t : ℕ) :
    oracleFiltration (hpOracle L σ b₀ η D) (measurable_hpOracle L σ b₀ η D) t ≤
      hpEnlargedFiltration t := by
  cases t with
  | zero => exact bot_le
  | succ k =>
    refine iSup₂_le fun s hs ↦ ?_
    exact ((measurable_hpOracle_enlarged L σ b₀ η D s).mono
      (hpEnlargedFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))) le_rfl).comap_le

/-- Correspondence between the recursive state `hpState` and the AdaGrad-Norm iterate,
squared accumulator, and designated-path indicator. -/
theorem hpState_eq (L σ b₀ η D : ℝ) (t : ℕ) (ω : ℕ × (ℕ → ℝ)) :
    (hpState L σ b₀ η D t ω).1 = adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) t ω ∧
      (hpState L σ b₀ η D t ω).2.1 = adaGradNormAccumSq b₀ (hpOracle L σ b₀ η D) t ω ∧
      ((hpState L σ b₀ η D t ω).2.2 = true ↔
        ∀ s < t, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s) := by
  induction t with
  | zero => exact ⟨rfl, by rw [adaGradNormAccumSq_zero]; rfl, by simp [hpState, hpDetState]⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihb, ihok⟩
    have hbSq : (hpState L σ b₀ η D (k + 1) ω).2.1 =
        adaGradNormAccumSq b₀ (hpOracle L σ b₀ η D) (k + 1) ω := by
      rw [adaGradNormAccumSq_succ, ← ihb]
      simp [hpState, hpDetState, hpPrefixProj, hpOracle, hpDetStep, Real.norm_eq_abs, sq_abs]
    have hx_eq : (hpState L σ b₀ η D (k + 1) ω).1 = (hpState L σ b₀ η D k ω).1 -
        (η / Real.sqrt (hpState L σ b₀ η D (k + 1) ω).2.1) * hpOracle L σ b₀ η D k ω := rfl
    have hok_eq : (hpState L σ b₀ η D (k + 1) ω).2.2 =
        ((hpState L σ b₀ η D k ω).2.2 &&
          decide (hpOracle L σ b₀ η D k ω = hpDesig b₀ η D k)) := rfl
    refine ⟨?_, hbSq, ?_⟩
    · rw [hx_eq, ihx, hbSq, ← adaGradNormAccum_def, adaGradNormIter_succ, smul_eq_mul]
    · rw [hok_eq, Bool.and_eq_true, decide_eq_true_eq, ihok]
      exact ⟨fun ⟨h1, h2⟩ s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (h1 s) (fun h ↦ h ▸ h2),
        fun h ↦ ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h k (Nat.lt_succ_self k)⟩⟩

private lemma hpStepFn_abs_le {b₀ η D : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) (σ : ℝ)
    (t : ℕ) (act : Bool) (h y : ℝ) :
    |hpStepFn σ b₀ η D t act h y| ≤ max (hpM b₀ η D t) |h| := by
  have hM := (hpM_pos hb₀ hη hD t).le
  dsimp [hpStepFn]; split_ifs <;> simp [abs_neg, abs_of_nonneg hM]

/-- Along any prefix matching the designated cascade, `b_t = b₀ * R^t` and `x_t = hpDetX η D t`;
moreover, `|x_t| ≤ 2 * d₀` holds uniformly for all `t` and `ω`. -/
theorem hpDesignated_eq_and_bound {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (t : ℕ) (ω : ℕ × (ℕ → ℝ)) :
    let g := hpOracle L σ b₀ η D; let x := adaGradNormIter η b₀ 0 g; let b := adaGradNormAccum b₀ g
    ((∀ s < t, g s ω = hpDesig b₀ η D s) →
      b t ω = b₀ * hpBase η D ^ t ∧ x t ω = hpDetX η D t) ∧
    |x t ω| ≤ 2 * hpD₀ η D := by
  have hd_pos := hpD₀_pos hη hD; have hR_pos := hpBase_pos hη hD
  have h_step_ratio := eta_mul_hpRatio_div_hpBase hη hD
  have h_ell_le := hpEll_mul_eta_div_le (L := L) hb₀ hη
  induction t with
  | zero =>
    refine ⟨fun _ ↦ ⟨by rw [adaGradNormAccum_zero hb₀.le, pow_zero, mul_one],
      by simp [adaGradNormIter_zero, hpDetX_apply]⟩, by simp [adaGradNormIter_zero, hd_pos.le]⟩
  | succ k ih =>
    rcases ih with ⟨ih_desig, ih_bdd⟩
    have hb_ge : b₀ ≤ adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω := by
      have h0 := adaGradNormAccum_mono b₀ (hpOracle L σ b₀ η D) ω (Nat.zero_le (k + 1))
      dsimp only at h0; rwa [adaGradNormAccum_zero hb₀.le] at h0
    have hcontract : ∀ z : ℝ, |z| ≤ 2 * hpD₀ η D →
        |z - (η / adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω) *
          (hpEll L b₀ η * z)| ≤ 2 * hpD₀ η D := fun z hz ↦ by
      have := hpEll_pos hL hb₀ hη; have := hb₀.trans_le hb_ge
      have hle := (div_le_div_of_nonneg_left (by positivity) hb₀ hb_ge).trans h_ell_le
      have hnn : 0 ≤ η * hpEll L b₀ η / adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω := by
        positivity
      rw [show z - (η / adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω) *
          (hpEll L b₀ η * z) =
          (1 - η * hpEll L b₀ η / adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω) * z by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith) hz (abs_nonneg z) zero_le_one).trans_eq (one_mul _)
    have h_accum_next : (∀ s < k, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s) →
        hpOracle L σ b₀ η D k ω ^ 2 = hpM b₀ η D k ^ 2 →
        adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω = b₀ * hpBase η D ^ (k + 1) :=
      fun hpre hsq ↦ by
        have hsq_b : adaGradNormAccumSq b₀ (hpOracle L σ b₀ η D) (k + 1) ω =
            (b₀ * hpBase η D ^ (k + 1)) ^ 2 := by
          rw [adaGradNormAccumSq_succ, ← adaGradNormAccum_sq, (ih_desig hpre).1,
            Real.norm_eq_abs, sq_abs, hsq, hpM,
            show (b₀ * hpBase η D ^ k) ^ 2 + (hpRatio η D * b₀ * hpBase η D ^ k) ^ 2 =
              (b₀ * hpBase η D ^ k) ^ 2 * (1 + hpRatio η D ^ 2) by ring,
            ← Real.sq_sqrt (by positivity : 0 ≤ 1 + hpRatio η D ^ 2), ← hpBase, pow_succ]; ring
        rw [adaGradNormAccum_def, hsq_b, Real.sqrt_sq (by positivity)]
    have h_step_eq : (η / (b₀ * hpBase η D ^ (k + 1))) * hpM b₀ η D k = hpD₀ η D := by
      rw [hpM, ← h_step_ratio, pow_succ]; field_simp [hb₀.ne', hR_pos.ne']
    have h_desig_succ : (∀ s < k + 1, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s) →
        adaGradNormAccum b₀ (hpOracle L σ b₀ η D) (k + 1) ω = b₀ * hpBase η D ^ (k + 1) ∧
          adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) (k + 1) ω = hpDetX η D (k + 1) :=
      fun hall ↦ by
        have hpre : ∀ s < k, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s :=
          fun s hs ↦ hall s (Nat.lt_succ_of_lt hs)
        have hk_eq := hall k (Nat.lt_succ_self k)
        have hb_eq := h_accum_next hpre (by
          rw [hk_eq, hpDesig, mul_pow]
          rcases neg_one_pow_eq_or ℝ k with hk | hk <;> rw [hk] <;> norm_num)
        refine ⟨hb_eq, ?_⟩
        rw [adaGradNormIter_succ, (ih_desig hpre).2, hb_eq, smul_eq_mul, hk_eq, hpDesig,
          mul_left_comm, h_step_eq]
        by_cases he : Even k
        · have he1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, he]
          simp only [hpDetX_apply, he, ↓reduceIte, he1, he.neg_one_pow]; ring
        · have he1 : Even (k + 1) := by simp [Nat.even_add_one, he]
          simp only [hpDetX_apply, he, ↓reduceIte, he1,
            (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    refine ⟨h_desig_succ, ?_⟩
    by_cases hpre : ∀ s < k, hpOracle L σ b₀ η D s ω = hpDesig b₀ η D s
    · have hst := hpState_eq L σ b₀ η D k ω
      have hg_def := hpOracle_eq_stepFn L σ b₀ η D k ω
      rw [adaGradNormIter_succ, smul_eq_mul]; dsimp [hpStepFn] at hg_def
      split_ifs at hg_def with hact h1 h2
      · rw [(ih_desig hpre).2, h_accum_next hpre (by rw [hg_def]), hg_def, h_step_eq]
        by_cases he : Even k
        · simp [hpDetX_apply, he, abs_of_nonneg hd_pos.le]; linarith
        · simp only [hpDetX_apply, he, ↓reduceIte]
          rw [show -hpD₀ η D - hpD₀ η D = -(2 * hpD₀ η D) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
      · rw [(ih_desig hpre).2, h_accum_next hpre (by rw [hg_def, neg_sq]), hg_def,
          mul_neg, h_step_eq]
        by_cases he : Even k
        · simp [hpDetX_apply, he, abs_of_nonneg hd_pos.le]; linarith
        · simp only [hpDetX_apply, he, ↓reduceIte, sub_neg_eq_add, neg_add_cancel, abs_zero]
          linarith
      · rw [hg_def, hst.1]; exact hcontract _ ih_bdd
      · rw [hg_def, hst.1]; exact hcontract _ ih_bdd
    · have hst := hpState_eq L σ b₀ η D k ω
      have hfalse : (hpState L σ b₀ η D k ω).2.2 = false := by
        cases hval : (hpState L σ b₀ η D k ω).2.2
        · rfl
        · exact absurd (hst.2.2.mp hval) hpre
      have hg_eq : hpOracle L σ b₀ η D k ω =
          hpEll L b₀ η * adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) k ω := by
        rw [hpOracle_eq_stepFn, hfalse, Bool.false_and, hpStepFn_apply,
          ite_eq_right_iff.mpr (by simp), hst.1]
      rw [adaGradNormIter_succ, smul_eq_mul, hg_eq]; exact hcontract _ ih_bdd

private lemma hpOracle_active_h_bound {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (t : ℕ) (ω : ℕ × (ℕ → ℝ))
    (hact : ((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1)) = true) :
    |hpEll L b₀ η * (hpState L σ b₀ η D t ω).1| ≤ hpM b₀ η D t / 2 := by
  have hd_pos := hpD₀_pos hη hD
  have hx_eq := ((hpDesignated_eq_and_bound hL hb₀ hη hD t ω).1
    ((hpState_eq L σ b₀ η D t ω).2.2.mp ((Bool.and_eq_true _ _).mp hact).1)).2
  rw [(hpState_eq L σ b₀ η D t ω).1, hx_eq, abs_mul, abs_of_nonneg (hpEll_pos hL hb₀ hη).le]
  have hdet_le : |hpDetX η D t| ≤ hpD₀ η D := by
    by_cases he : Even t
    · simp only [hpDetX_apply, he, ↓reduceIte, abs_zero]; exact hd_pos.le
    · simp only [hpDetX_apply, he, ↓reduceIte, abs_neg, abs_of_nonneg hd_pos.le, le_refl]
  exact (mul_le_mul_of_nonneg_left hdet_le (hpEll_pos hL hb₀ hη).le).trans
    (hpEll_mul_hpD₀_le_hpM_half hb₀ hη hD t)

private lemma hpStepFn_integral_comp {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (t : ℕ) (h : ℝ) (hh : |h| ≤ hpM b₀ η D t / 2) (ψ : ℝ → ℝ) :
    let a := (hpP σ b₀ η D t / 2) * (1 + h / hpM b₀ η D t)
    let b := (hpP σ b₀ η D t / 2) * (1 - h / hpM b₀ η D t)
    ∫ y, ψ (hpStepFn σ b₀ η D t true h y) ∂hpUnif =
      a * ψ (hpM b₀ η D t) + b * ψ (-hpM b₀ η D t) + (1 - (a + b)) * ψ h := by
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  have hM := hpM_pos hb₀ hη hD t; have hp := hpP_pos hσ hb₀ hη hD t
  have hp_le : hpP σ b₀ η D t ≤ 1 / 4 := min_le_left _ _; have hh_b := abs_le.mp hh
  let a := (hpP σ b₀ η D t / 2) * (1 + h / hpM b₀ η D t)
  let b := (hpP σ b₀ η D t / 2) * (1 - h / hpM b₀ η D t)
  have ha_nn : 0 ≤ a := mul_nonneg (by positivity)
    (by linarith [show -1 / 2 ≤ h / hpM b₀ η D t by rw [le_div_iff₀ hM]; linarith])
  have hb_nn : 0 ≤ b := mul_nonneg (by positivity)
    (by linarith [show h / hpM b₀ η D t ≤ 1 / 2 by rw [div_le_iff₀ hM]; linarith])
  have hab_le1 : a + b ≤ 1 := by
    have : a + b = hpP σ b₀ η D t := by dsimp [a, b]; ring
    linarith
  have heq : Set.EqOn (fun y ↦ ψ (hpStepFn σ b₀ η D t true h y))
      (fun y ↦ (Set.Ico 0 a).indicator (fun _ ↦ ψ (hpM b₀ η D t)) y +
        ((Set.Ico a (a + b)).indicator (fun _ ↦ ψ (-hpM b₀ η D t)) y +
          (Set.Ico (a + b) 1).indicator (fun _ ↦ ψ h) y)) (Set.Ico (0 : ℝ) 1) := by
    intro y hy; dsimp [hpStepFn]
    by_cases hy1 : y < a
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hy1 hc),
        Set.indicator_of_mem (s := Set.Ico 0 a) ⟨hy.1, hy1⟩,
        Set.indicator_of_notMem (s := Set.Ico a (a + b)) (fun hc ↦ (not_le_of_gt hy1) hc.1),
        Set.indicator_of_notMem (s := Set.Ico (a + b) 1)
          (fun hc ↦ (not_le_of_gt hy1) (by linarith [hc.1])),
        add_zero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hy1)]
      by_cases hy2 : y < a + b
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hy2 hc),
          Set.indicator_of_notMem (s := Set.Ico 0 a) (fun hc ↦ hy1 hc.2),
          Set.indicator_of_mem (s := Set.Ico a (a + b)) ⟨not_lt.mp hy1, hy2⟩,
          Set.indicator_of_notMem (s := Set.Ico (a + b) 1) (fun hc ↦ (not_le_of_gt hy2) hc.1),
          zero_add, add_zero]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hy2),
          Set.indicator_of_notMem (s := Set.Ico 0 a) (fun hc ↦ hy1 hc.2),
          Set.indicator_of_notMem (s := Set.Ico a (a + b)) (fun hc ↦ hy2 hc.2),
          Set.indicator_of_mem (s := Set.Ico (a + b) 1) ⟨not_lt.mp hy2, hy.2⟩,
          zero_add, zero_add]
  have h_res : ∫ y, ψ (hpStepFn σ b₀ η D t true h y) ∂hpUnif =
      ∫ y, (Set.Ico 0 a).indicator (fun _ ↦ ψ (hpM b₀ η D t)) y +
        ((Set.Ico a (a + b)).indicator (fun _ ↦ ψ (-hpM b₀ η D t)) y +
          (Set.Ico (a + b) 1).indicator (fun _ ↦ ψ h) y) ∂hpUnif := by
    rw [← setIntegral_univ (μ := hpUnif), hpUnif, Measure.restrict_restrict MeasurableSet.univ,
      Set.univ_inter, ← setIntegral_univ (μ := volume.restrict (Set.Ico 0 1)),
      Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
    exact setIntegral_congr_fun measurableSet_Ico heq
  have h1 := integral_add (μ := hpUnif)
    ((integrable_const (ψ (hpM b₀ η D t))).indicator (s := Set.Ico 0 a) measurableSet_Ico)
    (((integrable_const (ψ (-hpM b₀ η D t))).indicator (s := Set.Ico a (a + b))
      measurableSet_Ico).add
      ((integrable_const (ψ h)).indicator (s := Set.Ico (a + b) 1) measurableSet_Ico))
  have h2 := integral_add (μ := hpUnif)
    ((integrable_const (ψ (-hpM b₀ η D t))).indicator (s := Set.Ico a (a + b)) measurableSet_Ico)
    ((integrable_const (ψ h)).indicator (s := Set.Ico (a + b) 1) measurableSet_Ico)
  dsimp only [Pi.add_apply] at h1
  rw [h_res]
  exact h1.trans (by
    rw [h2, setIntegral_indicator_Ico_hpUnif le_rfl ha_nn (by linarith),
      setIntegral_indicator_Ico_hpUnif ha_nn (by linarith) hab_le1,
      setIntegral_indicator_Ico_hpUnif (by linarith) hab_le1 le_rfl]
    dsimp only [a, b]; ring)

private lemma hpStepFn_integral_mean {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (t : ℕ) (act : Bool) (h : ℝ) (hh : act = true → |h| ≤ hpM b₀ η D t / 2) :
    ∫ y, hpStepFn σ b₀ η D t act h y ∂hpUnif = h := by
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  cases act with
  | false => simp [hpStepFn, integral_const, probReal_univ]
  | true =>
    have hM := hpM_pos hb₀ hη hD t
    have hid := hpStepFn_integral_comp hσ hb₀ hη hD t h (hh rfl) id
    dsimp only [id_eq] at hid; rw [hid]; field_simp [hM.ne']; ring

private lemma hpStepFn_integral_sq_diff {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (t : ℕ) (act : Bool) (h : ℝ) (hh : act = true → |h| ≤ hpM b₀ η D t / 2) :
    ∫ y, (hpStepFn σ b₀ η D t act h y - h) ^ 2 ∂hpUnif ≤ σ ^ 2 / 4 := by
  have : IsProbabilityMeasure hpUnif := isProb_hpUnif
  cases act with
  | false =>
    simp only [hpStepFn, Bool.false_eq_true, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    positivity
  | true =>
    have hM := hpM_pos hb₀ hη hD t; have hp := hpP_pos hσ hb₀ hη hD t
    rw [hpStepFn_integral_comp hσ hb₀ hη hD t h (hh rfl) (fun z ↦ (z - h) ^ 2),
      show (hpP σ b₀ η D t / 2 * (1 + h / hpM b₀ η D t)) * (hpM b₀ η D t - h) ^ 2 +
        (hpP σ b₀ η D t / 2 * (1 - h / hpM b₀ η D t)) * (-hpM b₀ η D t - h) ^ 2 +
        (1 - (hpP σ b₀ η D t / 2 * (1 + h / hpM b₀ η D t) +
          hpP σ b₀ η D t / 2 * (1 - h / hpM b₀ η D t))) * (h - h) ^ 2 =
        hpP σ b₀ η D t * (hpM b₀ η D t ^ 2 - h ^ 2) by field_simp [hM.ne']; ring]
    calc hpP σ b₀ η D t * (hpM b₀ η D t ^ 2 - h ^ 2) ≤ hpP σ b₀ η D t * hpM b₀ η D t ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg h]) hp.le
      _ ≤ (σ ^ 2 / (4 * hpM b₀ η D t ^ 2)) * hpM b₀ η D t ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = σ ^ 2 / 4 := by field_simp [hM.ne']

private lemma hpOracle_integrable {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) (t : ℕ) : Integrable (hpOracle L σ b₀ η D t) hpMeasure := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  refine Integrable.of_bound (measurable_hpOracle L σ b₀ η D t).aestronglyMeasurable
    (max (hpM b₀ η D t) (hpEll L b₀ η * (2 * hpD₀ η D))) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, hpOracle_eq_stepFn]
  refine (hpStepFn_abs_le hb₀ hη hD σ t _ _ _).trans (max_le_max le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (hpEll_pos hL hb₀ hη).le, (hpState_eq L σ b₀ η D t ω).1]
  exact mul_le_mul_of_nonneg_left (hpDesignated_eq_and_bound hL hb₀ hη hD t ω).2
    (hpEll_pos hL hb₀ hη).le

private lemma hpGrad_integrable {L σ b₀ η D : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) (t : ℕ) :
    Integrable (fun ω ↦ hpEll L b₀ η * adaGradNormIter η b₀ 0 (hpOracle L σ b₀ η D) t ω)
      hpMeasure := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  let g := hpOracle L σ b₀ η D; let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
  have hx_meas := stronglyMeasurable_adaGradNormIter (η := η) (b₀ := b₀) (x₁ := (0 : ℝ))
    (fun s ↦ (measurable_oracleFiltration g (measurable_hpOracle L σ b₀ η D) s).stronglyMeasurable)
    t
  refine Integrable.of_bound (((hx_meas.mono (ℱ.le t)).const_mul _).aestronglyMeasurable)
    (hpEll L b₀ η * (2 * hpD₀ η D)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpEll_pos hL hb₀ hη).le]
  exact mul_le_mul_of_nonneg_left (hpDesignated_eq_and_bound hL hb₀ hη hD t ω).2
    (hpEll_pos hL hb₀ hη).le

private lemma hpCondExp_enlarged_eq_integral {L σ b₀ η D : ℝ} (t : ℕ) {ψ : (Bool × ℝ) × ℝ → ℝ}
    (hψ : StronglyMeasurable ψ)
    (hint : Integrable (fun ω ↦ ψ (((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1),
      hpEll L b₀ η * (hpState L σ b₀ η D t ω).1), ω.2 t)) hpMeasure) :
    hpMeasure[fun ω ↦ ψ (((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1),
      hpEll L b₀ η * (hpState L σ b₀ η D t ω).1), ω.2 t) | hpEnlargedFiltration t] =ᵐ[hpMeasure]
      fun ω ↦ ∫ y, ψ (((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1),
        hpEll L b₀ η * (hpState L σ b₀ η D t ω).1), y) ∂hpUnif := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  have hst := measurable_hpDetState L σ b₀ η D t
  let Xdet : ℕ × (Fin t → ℝ) → Bool × ℝ := fun p ↦
    ((hpDetState L σ b₀ η D t p).2.2 && decide (t < 2 * p.1 + 1),
      hpEll L b₀ η * (hpDetState L σ b₀ η D t p).1)
  have hXdet : Measurable Xdet :=
    (measurable_bool_and ((measurable_snd.comp measurable_snd).comp hst)
      ((@measurable_from_top ℕ Bool _ (fun n ↦ decide (t < 2 * n + 1))).comp
        measurable_fst)).prodMk
      ((measurable_const (a := hpEll L b₀ η)).mul (measurable_fst.comp hst))
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (μ := hpMeasure)
    (hpEnlargedFiltration.le t) (hXdet.comp (comap_measurable (hpPrefixProj t)))
    ((measurable_pi_apply t).comp measurable_snd) (indep_coord_hpEnlargedFiltration t) hψ hint
  have hmap : Measure.map ((fun f : ℕ → ℝ ↦ f t) ∘ Prod.snd) hpMeasure = hpUnif :=
    map_coord_hpMeasure t
  rw [hmap] at hce
  exact hce

/-- `hpOracle L σ b₀ η D` is conditionally unbiased for `x ↦ hpEll L b₀ η * x` with respect to its
natural oracle filtration. -/
theorem isUnbiasedOracle_hpOracle {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) :
    let g := hpOracle L σ b₀ η D; let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
    IsUnbiasedOracle hpMeasure ℱ (fun x ↦ hpEll L b₀ η * x) (adaGradNormIter η b₀ 0 g) g := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  refine ⟨hpOracle_integrable hL hb₀ hη hD, hpGrad_integrable hL hb₀ hη hD, fun t ↦ ?_⟩
  let g := hpOracle L σ b₀ η D; let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
  have hg_eq : g t = fun ω ↦ hpStepFn σ b₀ η D t
      ((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1))
      (hpEll L b₀ η * (hpState L σ b₀ η D t ω).1) (ω.2 t) :=
    funext (hpOracle_eq_stepFn L σ b₀ η D t)
  have hce := hpCondExp_enlarged_eq_integral (L := L) (σ := σ) (b₀ := b₀) (η := η) (D := D) t
    (measurable_hpStepFn σ b₀ η D t).stronglyMeasurable (hg_eq ▸ hpOracle_integrable hL hb₀ hη hD t)
  have hce_h : hpMeasure[g t | hpEnlargedFiltration t] =ᵐ[hpMeasure]
      fun ω ↦ hpEll L b₀ η * adaGradNormIter η b₀ 0 g t ω := by
    filter_upwards [hce] with ω hω
    rw [hg_eq, hω, hpStepFn_integral_mean hσ hb₀ hη hD t _ _
      (hpOracle_active_h_bound hL hb₀ hη hD t ω), (hpState_eq L σ b₀ η D t ω).1]
  have htower := (condExp_condExp_of_le (oracleFiltration_le_enlarged L σ b₀ η D t)
    (hpEnlargedFiltration.le t) (f := g t) (μ := hpMeasure)).symm
  have hx_sm : StronglyMeasurable[ℱ t] (fun ω ↦ hpEll L b₀ η * adaGradNormIter η b₀ 0 g t ω) :=
    (stronglyMeasurable_adaGradNormIter
      (fun s ↦
        (measurable_oracleFiltration g (measurable_hpOracle L σ b₀ η D) s).stronglyMeasurable)
      t).const_mul _
  have hpull := condExp_of_stronglyMeasurable (ℱ.le t) hx_sm (hpGrad_integrable hL hb₀ hη hD t)
  filter_upwards [htower, condExp_congr_ae hce_h] with ω ht hc; rw [ht, hc, hpull]

/-- `hpOracle L σ b₀ η D` has conditional second-moment noise bounded by `σ^2` with respect to its
natural oracle filtration. -/
theorem hasBoundedVarianceNoise_hpOracle {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    let g := hpOracle L σ b₀ η D; let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
    HasBoundedVarianceNoise hpMeasure ℱ σ (fun x ↦ hpEll L b₀ η * x)
      (adaGradNormIter η b₀ 0 g) g := by
  have : IsProbabilityMeasure hpMeasure := isProb_hpMeasure
  let g := hpOracle L σ b₀ η D; let ℱ := oracleFiltration g (measurable_hpOracle L σ b₀ η D)
  let x := adaGradNormIter η b₀ 0 g
  have hdiff_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - hpEll L b₀ η * x t ω‖ ^ 2) hpMeasure :=
    fun t ↦ by
      let B := max (hpM b₀ η D t) (hpEll L b₀ η * (2 * hpD₀ η D)) +
        hpEll L b₀ η * (2 * hpD₀ η D)
      have h_ell_pos := hpEll_pos hL hb₀ hη; have hM_pos := hpM_pos hb₀ hη hD t
      have hd_pos := hpD₀_pos hη hD; have hB_nn : 0 ≤ B := by positivity
      refine Integrable.of_bound (((hpOracle_integrable hL hb₀ hη hD t).aestronglyMeasurable.sub
        (hpGrad_integrable hL hb₀ hη hD t).aestronglyMeasurable).norm.pow 2) (B ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      have hg_bdd : |g t ω| ≤ max (hpM b₀ η D t) (hpEll L b₀ η * (2 * hpD₀ η D)) := by
        dsimp only [g]; rw [hpOracle_eq_stepFn]
        refine (hpStepFn_abs_le hb₀ hη hD σ t _ _ _).trans (max_le_max le_rfl ?_)
        rw [abs_mul, abs_of_nonneg h_ell_pos.le, (hpState_eq L σ b₀ η D t ω).1]
        exact mul_le_mul_of_nonneg_left (hpDesignated_eq_and_bound hL hb₀ hη hD t ω).2
          h_ell_pos.le
      have hx_bdd : |hpEll L b₀ η * x t ω| ≤ hpEll L b₀ η * (2 * hpD₀ η D) := by
        rw [abs_mul, abs_of_nonneg h_ell_pos.le]
        exact mul_le_mul_of_nonneg_left (hpDesignated_eq_and_bound hL hb₀ hη hD t ω).2
          h_ell_pos.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add hg_bdd hx_bdd)) 2
  refine ⟨hσ.le, hdiff_int, fun t ↦ ?_⟩
  let ψ : (Bool × ℝ) × ℝ → ℝ := fun p ↦ (hpStepFn σ b₀ η D t p.1.1 p.1.2 p.2 - p.1.2) ^ 2
  have hfn_eq : (fun ω ↦ ‖g t ω - hpEll L b₀ η * x t ω‖ ^ 2) = fun ω ↦
      ψ (((hpState L σ b₀ η D t ω).2.2 && decide (t < 2 * ω.1 + 1),
        hpEll L b₀ η * (hpState L σ b₀ η D t ω).1), ω.2 t) := by
    ext ω; dsimp only [ψ, g, x]
    rw [Real.norm_eq_abs, sq_abs, hpOracle_eq_stepFn, (hpState_eq L σ b₀ η D t ω).1]
  have hce := hpCondExp_enlarged_eq_integral (L := L) (σ := σ) (b₀ := b₀) (η := η) (D := D) t
    (((measurable_hpStepFn σ b₀ η D t).sub (measurable_fst.snd)).pow_const 2).stronglyMeasurable
    (hfn_eq ▸ hdiff_int t)
  have hce_le : hpMeasure[fun ω ↦ ‖g t ω - hpEll L b₀ η * x t ω‖ ^ 2 |
      hpEnlargedFiltration t] ≤ᵐ[hpMeasure] fun _ ↦ σ ^ 2 := by
    filter_upwards [hce] with ω hω
    rw [hfn_eq]; dsimp only [ψ, Pi.sub_apply, Pi.pow_apply] at hω ⊢; rw [hω]
    exact (hpStepFn_integral_sq_diff hσ hb₀ hη hD t _ _
      (hpOracle_active_h_bound hL hb₀ hη hD t ω)).trans (by linarith [sq_nonneg σ])
  have htower := (condExp_condExp_of_le (oracleFiltration_le_enlarged L σ b₀ η D t)
    (hpEnlargedFiltration.le t) (f := fun ω ↦ ‖g t ω - hpEll L b₀ η * x t ω‖ ^ 2)
    (μ := hpMeasure)).symm
  have hmono := condExp_mono (m := ℱ t) integrable_condExp (integrable_const (σ ^ 2)) hce_le
  filter_upwards [htower, hmono] with ω ht hm
  exact (ht.trans_le hm).trans_eq (congrFun (condExp_const (ℱ.le t) (σ ^ 2)) ω)

end CascadeSetup

end Papers.arxiv_2609_32729

end

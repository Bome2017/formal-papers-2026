module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.PotentialVariance

/-!
# Multiplicative Step Estimate and Exponential Moment (`eq:multiplicative`,
  `eq:potential-final`)

This module defines `walkNu`, `walkQ`, and `walkEps`, proves the one-step conditional exponential
moment estimate `eq:multiplicative`, verifies all step-size constraints for `walkEps`, and iterates
over `walkDetSteps n eps` steps to establish `eq:potential-final`
(`iterTrackedPMF_exp_moment_final`) in Section 3.3 of Dylan J. Altschuler's paper *"Improved
Algorithms for Beck--Fiala with Bounded Sets"*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Multiplicative Estimate (`eq:multiplicative`) and Exponential Moment (`eq:potential-final`)
-/

section ExponentialMoment

/-- Exponential moment multiplier `ν = b ^ 3 / (500000000 * d)`. -/
noncomputable def walkNu (d b : ℝ) : ℝ := b ^ 3 / (500000000 * d)

/-- Definitional formula for `walkNu`. -/
theorem walkNu_def (d b : ℝ) : walkNu d b = b ^ 3 / (500000000 * d) := by rfl

/-- Lower bound `1 ≤ walkNu d b` under `100000 ≤ d` and `250 * √d ≤ b`. -/
theorem one_le_walkNu {d b : ℝ} (hd : 100000 ≤ d) (hb : 250 * √d ≤ b) : 1 ≤ walkNu d b := by
  have hd_pos : 0 < d := by linarith
  have hsqrt : (300 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) hd_pos.le).mpr (by linarith)
  have hb3 : (250 * √d) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hb 3
  have hb3_eq : (250 * √d) ^ 3 = 15625000 * (d * √d) := by
    have : √d ^ 3 = √d ^ 2 * √d := by ring
    rw [mul_pow, this, Real.sq_sqrt hd_pos.le]
    ring
  rw [walkNu_def, one_le_div (by positivity)]
  nlinarith

/-- Upper bound `walkNu d b ≤ d ^ 2` under `0 < d`, `0 ≤ b`, `b ≤ d`. -/
theorem walkNu_le_sq {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hbd : b ≤ d) :
    walkNu d b ≤ d ^ 2 := by
  rw [walkNu_def, div_le_iff₀ (by positivity)]
  have hb3 : b ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hb hbd 3
  nlinarith

/-- Cubic remainder parameter `Q_r = 1 + (1 + ν) * r * (L + 1)`. -/
noncomputable def walkQ (d b : ℝ) (r : ℕ) : ℝ :=
  1 + (1 + walkNu d b) * (r : ℝ) * ((walkL d b : ℝ) + 1)

/-- Definitional formula for `walkQ`. -/
theorem walkQ_def (d b : ℝ) (r : ℕ) :
    walkQ d b r = 1 + (1 + walkNu d b) * (r : ℝ) * ((walkL d b : ℝ) + 1) := by rfl

/-- `1 ≤ walkQ d b r` when `0 < d` and `0 ≤ b`. -/
theorem one_le_walkQ {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (r : ℕ) : 1 ≤ walkQ d b r := by
  rw [walkQ_def]
  have hnu : 0 ≤ walkNu d b := by rw [walkNu_def]; positivity
  have hL : (0 : ℝ) ≤ (walkL d b : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (walkL d b : ℝ) from Nat.cast_nonneg _]
  have hprod : 0 ≤ (1 + walkNu d b) * (r : ℝ) * ((walkL d b : ℝ) + 1) := by positivity
  linarith

/-- Monotonicity of `walkQ d b r` in `r`. -/
theorem walkQ_mono {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    walkQ d b r₁ ≤ walkQ d b r₂ := by
  rw [walkQ_def, walkQ_def]
  have hnu : 0 ≤ 1 + walkNu d b := by rw [walkNu_def]; positivity
  have hL : (0 : ℝ) ≤ (walkL d b : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (walkL d b : ℝ) from Nat.cast_nonneg _]
  have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast h
  gcongr

/-- Deterministic inverse-polynomial step size `walkEps n d = 1 / ((max 1 n) * d) ^ 12`. -/
noncomputable def walkEps (n : ℕ) (d : ℝ) : ℝ :=
  1 / (((max 1 n : ℕ) : ℝ) * d) ^ 12

/-- Definitional formula for `walkEps`. -/
theorem walkEps_def (n : ℕ) (d : ℝ) :
    walkEps n d = 1 / (((max 1 n : ℕ) : ℝ) * d) ^ 12 := by rfl

/-- Positivity of `walkEps n d` when `0 < d`. -/
theorem walkEps_pos (n : ℕ) {d : ℝ} (hd : 0 < d) : 0 < walkEps n d := by
  rw [walkEps_def]
  have hn : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)
  positivity

private lemma unpack_walk_params {d b : ℝ} (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) :
    100000 ≤ d ∧ 250 * √d ≤ b ∧ b ≤ d ∧ 0 < d ∧ 0 < b := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hbd' : b ≤ d := by rw [c₀_val_def, one_mul] at hbd; exact hbd
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  exact ⟨hd_val, hb_val, hbd', hd_pos, hb_pos⟩

/-- Equation `eq:multiplicative`: one-step conditional exponential moment bound for `trackedPsi`. -/
theorem trackedStepPMF_exp_moment_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (hQ_eps : 6 * walkQ d b R.card * eps ≤ 1)
    (htrack : TrackedInvariant A d b z eps R ts) :
    ∑' ts' : TrackedWalkState m n, (trackedStepPMF A d b eps R ts ts').toReal *
        Real.exp (walkNu d b * trackedPsi A d b R ts') ≤
      (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) *
        Real.exp (walkNu d b * trackedPsi A d b R ts) := by
  classical
  obtain ⟨_hd_val, _hb_val, hbd', hd_pos, hb_pos⟩ := unpack_walk_params hd hb_low hbd
  let ν := walkNu d b
  let Q := walkQ d b R.card
  have hν_nonneg : 0 ≤ ν := by dsimp [ν, walkNu]; positivity
  have hQ1 : 1 ≤ Q := one_le_walkQ hd_pos hb_pos.le R.card
  rw [trackedStepPMF_def]
  split_ifs with halive
  · rw [tsum_map_of_support_finite (walkCovPMF A d b ts.walk)
      (walkCovPMF_support_finite A d b ts.walk)]
    let μ := walkCovPMF A d b ts.walk
    let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
    have hs : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
    have hs_one : ∑ v ∈ s, (μ v).toReal = 1 := sum_toReal_eq_one_of_support_subset μ hs
    have hpre : WalkCovPrecond A d b ts.walk :=
      walkCovPrecond_of_walkInvariant hd_pos hb_pos hbd' hd_col halive htrack.walk_inv
    have hpt : ∀ v ∈ s,
        Real.exp (ν * trackedPsi A d b R (trackedBatchUpdate A d b eps R ts v)) ≤
          Real.exp (ν * trackedPsi A d b R ts) *
            (1 + ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) +
              ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 +
              (2 / 9 : ℝ) *
                |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) := by
      intro v hv
      have hv_supp : v ∈ (walkCovPMF A d b ts.walk).support := by simpa [s] using hv
      have hv_abs := walkCovPMF_abs_le_one hpre v hv_supp
      have hv_not := walkCovPMF_notMem_alive A d b ts.walk v hv_supp
      have hx'_le : ∀ j : Fin n, |(ts.walk.x + eps • v) j| ≤ 1 := by
        intro j
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ ts.walk.alive
        · have h1 := htrack.walk_inv.alive_lt_one_sub j hj
          have h2 := hv_abs j
          have hle : |ts.walk.x j + eps * v j| ≤ |ts.walk.x j| + eps * |v j| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg heps0])
          linarith [mul_le_mul_of_nonneg_left h2 heps0]
        · rw [hv_not j hj, mul_zero, add_zero]
          exact htrack.walk_inv.x_abs_le_one j
      have hsucc := trackedPsi_succ_le_trackedPsiHat (R := R) hA hd_pos hb_pos v hx'_le
      have harg_le : |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ≤ 1 := by
        have hdiff := abs_trackedPsiHat_sub_trackedPsi_le hA hd hb_low hbd hd_col heps0 heps1
          halive htrack hv_supp
        have hνQ : ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1) ≤ Q := by
          rw [show Q = 1 + (1 + ν) * (R.card : ℝ) * ((walkL d b : ℝ) + 1) from rfl]
          have hL : (0 : ℝ) ≤ (walkL d b : ℝ) + 1 := by
            linarith [show (0 : ℝ) ≤ (walkL d b : ℝ) from Nat.cast_nonneg _]
          nlinarith [show (0 : ℝ) ≤ (R.card : ℝ) from Nat.cast_nonneg R.card]
        rw [abs_mul, abs_of_nonneg hν_nonneg]
        calc ν * |trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts|
            ≤ ν * (6 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps) :=
              mul_le_mul_of_nonneg_left hdiff hν_nonneg
          _ = 6 * (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) * eps := by ring
          _ ≤ 6 * Q * eps := by gcongr
          _ ≤ 1 := hQ_eps
      have hexp := exp_le_quad_add_cube harg_le
      have hmono : Real.exp (ν * trackedPsi A d b R (trackedBatchUpdate A d b eps R ts v)) ≤
          Real.exp (ν * trackedPsi A d b R ts +
            ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith [mul_le_mul_of_nonneg_left hsucc hν_nonneg]
      rw [Real.exp_add] at hmono
      refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      linarith [show (ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)) ^ 2 / 2 =
        ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 by ring]
    have hsum_step :
        ∑' v : Fin n → ℝ, (μ v).toReal *
            Real.exp (ν * trackedPsi A d b R (trackedBatchUpdate A d b eps R ts v)) ≤
          Real.exp (ν * trackedPsi A d b R ts) * ∑ v ∈ s, (μ v).toReal *
            (1 + ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) +
              ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 +
              (2 / 9 : ℝ) *
                |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) := by
      rw [tsum_eq_sum_of_support_subset μ hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [← mul_assoc, mul_comm (Real.exp _) (μ v).toReal, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpt v hv) ENNReal.toReal_nonneg
    have hrL : ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1) ≤ Q := by
      rw [show Q = 1 + (1 + ν) * (R.card : ℝ) * ((walkL d b : ℝ) + 1) from rfl]
      have hL : (0 : ℝ) ≤ (walkL d b : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (walkL d b : ℝ) from Nat.cast_nonneg _]
      nlinarith [show (0 : ℝ) ≤ (R.card : ℝ) from Nat.cast_nonneg R.card]
    have hrL_le_Q3 : ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1) ≤ Q ^ 3 := by
      have : Q ≤ Q ^ 3 := by
        calc Q = Q * 1 := (mul_one Q).symm
          _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          _ = Q ^ 3 := by ring
      exact hrL.trans this
    have hrL2_le_Q3 : (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) ^ 2 ≤ Q ^ 3 := by
      have h2 : (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrL 2
      have h23 : Q ^ 2 ≤ Q ^ 3 := by nlinarith
      exact h2.trans h23
    have hlin_sum :
        ∑ v ∈ s, (μ v).toReal * (ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)) ≤
          -ν * eps ^ 2 * walkD A d b R ts + 7 * Q ^ 3 * eps ^ 3 := by
      have hdrift := trackedPsiHat_expected_drift_le hA hd hb_low hbd hd_col heps0 heps1 halive
        htrack
      rw [tsum_eq_sum_of_support_subset μ hs] at hdrift
      have heq :
          ∑ v ∈ s, (μ v).toReal * (ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)) =
            ν * ∑ v ∈ s, (μ v).toReal *
              (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [heq]
      calc ν * ∑ v ∈ s, (μ v).toReal * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)
          ≤ ν * (-eps ^ 2 * walkD A d b R ts +
              7 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 3) :=
            mul_le_mul_of_nonneg_left hdrift hν_nonneg
        _ = -ν * eps ^ 2 * walkD A d b R ts +
              7 * (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) * eps ^ 3 := by ring
        _ ≤ -ν * eps ^ 2 * walkD A d b R ts + 7 * Q ^ 3 * eps ^ 3 := by gcongr
    have hquad_sum :
        ∑ v ∈ s, (μ v).toReal *
            (ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2) ≤
          (ν ^ 2 / 2) * eps ^ 2 * (768000000 * d / b ^ 3) * walkD A d b R ts +
            20 * Q ^ 3 * eps ^ 3 := by
      have hvar := walkZ_sq_expectation_le hA hd_pos hb_pos hbd' hd_col halive htrack
      rw [tsum_eq_sum_of_support_subset μ hs] at hvar
      have hpt_sq : ∀ v ∈ s,
          (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 ≤
            eps ^ 2 * (walkZ A d b R ts v) ^ 2 +
              40 * (R.card : ℝ) ^ 2 * ((walkL d b : ℝ) + 1) ^ 2 * eps ^ 3 := by
        intro v hv
        have hv_supp : v ∈ (walkCovPMF A d b ts.walk).support := by simpa [s] using hv
        have hsq := abs_sq_trackedPsiHat_sub_le hA hd hb_low hbd hd_col heps0 heps1 halive htrack
          hv_supp
        linarith [(abs_le.mp hsq).2]
      calc ∑ v ∈ s, (μ v).toReal *
              (ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2)
          ≤ ∑ v ∈ s, (μ v).toReal *
              ((ν ^ 2 / 2) * (eps ^ 2 * (walkZ A d b R ts v) ^ 2 +
                40 * (R.card : ℝ) ^ 2 * ((walkL d b : ℝ) + 1) ^ 2 * eps ^ 3)) := by
            refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h := mul_le_mul_of_nonneg_left (hpt_sq v hv) (by positivity : 0 ≤ ν ^ 2 / 2)
            linarith
        _ = (ν ^ 2 / 2) * eps ^ 2 * ∑ v ∈ s, (μ v).toReal * (walkZ A d b R ts v) ^ 2 +
              20 * (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) ^ 2 * eps ^ 3 *
                ∑ v ∈ s, (μ v).toReal := by
            have hid : ∀ v ∈ s,
                (μ v).toReal * ((ν ^ 2 / 2) * (eps ^ 2 * (walkZ A d b R ts v) ^ 2 +
                  40 * (R.card : ℝ) ^ 2 * ((walkL d b : ℝ) + 1) ^ 2 * eps ^ 3)) =
                (ν ^ 2 / 2) * eps ^ 2 * ((μ v).toReal * (walkZ A d b R ts v) ^ 2) +
                (20 * (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) ^ 2 * eps ^ 3) * (μ v).toReal :=
              fun v _ ↦ by ring
            rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
        _ ≤ (ν ^ 2 / 2) * eps ^ 2 * ((768000000 * d / b ^ 3) * walkD A d b R ts) +
              20 * Q ^ 3 * eps ^ 3 * 1 := by
            rw [hs_one]
            gcongr
        _ = (ν ^ 2 / 2) * eps ^ 2 * (768000000 * d / b ^ 3) * walkD A d b R ts +
              20 * Q ^ 3 * eps ^ 3 := by ring
    have hcube_sum :
        ∑ v ∈ s, (μ v).toReal *
            ((2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) ≤
          48 * Q ^ 3 * eps ^ 3 := by
      have hpt_cube : ∀ v ∈ s,
          (2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3 ≤
            48 * Q ^ 3 * eps ^ 3 := by
        intro v hv
        have hv_supp : v ∈ (walkCovPMF A d b ts.walk).support := by simpa [s] using hv
        have hdiff := abs_trackedPsiHat_sub_trackedPsi_le hA hd hb_low hbd hd_col heps0 heps1
          halive htrack hv_supp
        have harg : |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ≤
            6 * Q * eps := by
          rw [abs_mul, abs_of_nonneg hν_nonneg]
          calc ν * |trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts|
              ≤ ν * (6 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps) :=
                mul_le_mul_of_nonneg_left hdiff hν_nonneg
            _ = 6 * (ν * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) * eps := by ring
            _ ≤ 6 * Q * eps := by gcongr
        have hp := pow_le_pow_left₀ (abs_nonneg _) harg 3
        calc (2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3
            ≤ (2 / 9 : ℝ) * (6 * Q * eps) ^ 3 := mul_le_mul_of_nonneg_left hp (by norm_num)
          _ = 48 * Q ^ 3 * eps ^ 3 := by ring
      calc ∑ v ∈ s, (μ v).toReal *
              ((2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3)
          ≤ ∑ v ∈ s, (μ v).toReal * (48 * Q ^ 3 * eps ^ 3) :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hpt_cube v hv)
              ENNReal.toReal_nonneg
        _ = (48 * Q ^ 3 * eps ^ 3) * ∑ v ∈ s, (μ v).toReal := by
            rw [← Finset.sum_mul]; ring
        _ = 48 * Q ^ 3 * eps ^ 3 := by rw [hs_one, mul_one]
    have hdrift_cancel :
        -ν * eps ^ 2 * walkD A d b R ts +
            (ν ^ 2 / 2) * eps ^ 2 * (768000000 * d / b ^ 3) * walkD A d b R ts ≤ 0 := by
      have hD : 0 ≤ walkD A d b R ts := walkD_nonneg hd_pos hb_pos htrack
      have hcoef : (ν ^ 2 / 2) * (768000000 * d / b ^ 3) ≤ ν := by
        have hid : (ν ^ 2 / 2) * (768000000 * d / b ^ 3) =
            ν * (384 / 500 : ℝ) := by
          dsimp only [ν, walkNu]
          field_simp [hd_pos.ne', hb_pos.ne']
          ring
        rw [hid]
        nlinarith
      have hmul : (ν ^ 2 / 2) * eps ^ 2 * (768000000 * d / b ^ 3) ≤ ν * eps ^ 2 := by
        calc (ν ^ 2 / 2) * eps ^ 2 * (768000000 * d / b ^ 3)
            = ((ν ^ 2 / 2) * (768000000 * d / b ^ 3)) * eps ^ 2 := by ring
          _ ≤ ν * eps ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg eps)
      nlinarith
    have hsplit_inner :
        ∑ v ∈ s, (μ v).toReal *
            (1 + ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) +
              ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 +
              (2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) =
          (∑ v ∈ s, (μ v).toReal) +
          (∑ v ∈ s, (μ v).toReal *
            (ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts))) +
          (∑ v ∈ s, (μ v).toReal *
            (ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2)) +
          (∑ v ∈ s, (μ v).toReal * ((2 / 9 : ℝ) *
            |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hinner_le :
        ∑ v ∈ s, (μ v).toReal *
            (1 + ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) +
              ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 +
              (2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) ≤
          1 + 80 * Q ^ 3 * eps ^ 3 := by
      rw [hsplit_inner, hs_one]
      have hQeps : 0 ≤ Q ^ 3 * eps ^ 3 := by positivity
      linarith
    calc ∑' v : Fin n → ℝ, (μ v).toReal *
            Real.exp (ν * trackedPsi A d b R (trackedBatchUpdate A d b eps R ts v))
        ≤ Real.exp (ν * trackedPsi A d b R ts) * ∑ v ∈ s, (μ v).toReal *
            (1 + ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) +
              ν ^ 2 * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 / 2 +
              (2 / 9 : ℝ) * |ν * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)| ^ 3) :=
          hsum_step
      _ ≤ Real.exp (ν * trackedPsi A d b R ts) * (1 + 80 * Q ^ 3 * eps ^ 3) :=
          mul_le_mul_of_nonneg_left hinner_le (Real.exp_pos _).le
      _ = (1 + 80 * Q ^ 3 * eps ^ 3) * Real.exp (ν * trackedPsi A d b R ts) := by ring
  · simp only [PMF.pure_apply]
    rw [tsum_eq_single ts fun ts' hne ↦ by simp [hne]]
    simp only [↓reduceIte, ENNReal.toReal_one, one_mul]
    have hnonneg : 0 ≤ 80 * Q ^ 3 * eps ^ 3 := by positivity
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

/-- Iterated exponential moment bound over any number of steps `t : ℕ`. -/
theorem iterTrackedPMF_exp_moment_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (hQ_eps : 6 * walkQ d b R.card * eps ≤ 1)
    (hR : (columnGraph A).IsIndepSet (R : Set (Fin n))) (t : ℕ) :
    ∑' ts : TrackedWalkState m n, (iterTrackedPMF A d b eps R z t ts).toReal *
        Real.exp (walkNu d b * trackedPsi A d b R ts) ≤
      (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ t *
        Real.exp (walkNu d b * trackedPsi A d b R (initTrackedWalkState A z eps)) := by
  obtain ⟨_hd_val, _hb_val, hbd', hd_pos, hb_pos⟩ := unpack_walk_params hd hb_low hbd
  induction t with
  | zero =>
    rw [iterTrackedPMF_zero, pow_zero, one_mul]
    simp only [PMF.pure_apply]
    rw [tsum_eq_single (initTrackedWalkState A z eps) fun ts hne ↦ by simp [hne]]
    simp
  | succ t ih =>
    rw [iterTrackedPMF_succ]
    rw [tsum_bind_of_support_finite (iterTrackedPMF A d b eps R z t) (trackedStepPMF A d b eps R)
      (iterTrackedPMF_support_finite A d b eps R z t)
      (fun ts _ ↦ trackedStepPMF_support_finite A d b eps R ts)]
    let μ := iterTrackedPMF A d b eps R z t
    let s : Finset (TrackedWalkState m n) :=
      (iterTrackedPMF_support_finite A d b eps R z t).toFinset
    have hs : μ.support ⊆ (s : Set (TrackedWalkState m n)) := fun ts hts ↦ by simpa [s] using hts
    have hstep :
        ∑' ts : TrackedWalkState m n, (μ ts).toReal *
            ∑' ts' : TrackedWalkState m n, (trackedStepPMF A d b eps R ts ts').toReal *
              Real.exp (walkNu d b * trackedPsi A d b R ts') ≤
          (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) *
            ∑' ts : TrackedWalkState m n, (μ ts).toReal *
              Real.exp (walkNu d b * trackedPsi A d b R ts) := by
      rw [tsum_eq_sum_of_support_subset μ hs, tsum_eq_sum_of_support_subset μ hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun ts hts ↦ ?_
      have hts_supp : ts ∈ (iterTrackedPMF A d b eps R z t).support := by simpa [s] using hts
      have htrack := iterTrackedPMF_support_invariant hA hz hd_pos hb_pos hbd' hd_col heps0 hR t
        ts hts_supp
      rw [← mul_assoc, mul_comm (1 + _) (μ ts).toReal, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (trackedStepPMF_exp_moment_le hA hd hb_low hbd hd_col heps0 heps1 hQ_eps htrack)
        ENNReal.toReal_nonneg
    have hfac_nonneg : 0 ≤ 1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3 := by
      have hQ1 := one_le_walkQ hd_pos hb_pos.le R.card
      positivity
    calc ∑' ts : TrackedWalkState m n, (μ ts).toReal *
            ∑' ts' : TrackedWalkState m n, (trackedStepPMF A d b eps R ts ts').toReal *
              Real.exp (walkNu d b * trackedPsi A d b R ts')
        ≤ (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) *
            ∑' ts : TrackedWalkState m n, (μ ts).toReal *
              Real.exp (walkNu d b * trackedPsi A d b R ts) := hstep
      _ ≤ (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) *
            ((1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ t *
              Real.exp (walkNu d b * trackedPsi A d b R (initTrackedWalkState A z eps))) :=
          mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ (t + 1) *
            Real.exp (walkNu d b * trackedPsi A d b R (initTrackedWalkState A z eps)) := by
          rw [pow_succ']
          ring

/-- Parameter bounds verified for `walkEps n d`. -/
theorem walkEps_bounds {n : ℕ} {d b : ℝ} (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) :
    0 < walkEps n d ∧
      walkEps n d ≤ 1 / 3 ∧
      (n : ℝ) * walkEps n d ≤ b ∧
      6 * walkQ d b n * walkEps n d ≤ 1 ∧
      240 * ((max 1 n : ℕ) : ℝ) * (walkQ d b n) ^ 3 * walkEps n d ≤ walkNu d b / 1000 := by
  obtain ⟨hd_val, hb_val, hbd', hd_pos, hb_pos⟩ := unpack_walk_params hd hb_low hbd
  let N : ℝ := ((max 1 n : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast le_max_left 1 n
  have hn_le_N : (n : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_max_right 1 n
  have hNd_pos : 0 < N * d := by positivity
  have heps_pos : 0 < walkEps n d := walkEps_pos n hd_pos
  have heps_eq : walkEps n d = 1 / (N * d) ^ 12 := rfl
  have heps_one_third : walkEps n d ≤ 1 / 3 := by
    rw [heps_eq, one_div_le_one_div (pow_pos hNd_pos 12) (by norm_num)]
    have hNd3 : (3 : ℝ) ≤ N * d := by nlinarith
    calc (3 : ℝ) ≤ N * d := hNd3
      _ ≤ (N * d) ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
  have hneps : (n : ℝ) * walkEps n d ≤ b := by
    have hN_le_den : N ≤ (N * d) ^ 12 := by
      have hNd_ge : N ≤ N * d := le_mul_of_one_le_right (by linarith) (by linarith)
      exact hNd_ge.trans (le_self_pow₀ (by nlinarith) (by norm_num))
    have h1 : (n : ℝ) * walkEps n d ≤ 1 := by
      rw [heps_eq, mul_one_div, div_le_one (pow_pos hNd_pos 12)]
      exact hn_le_N.trans hN_le_den
    have hb1 : 1 ≤ b := by
      have hsq : (1 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) hd_pos.le).mpr (by linarith)
      linarith
    exact h1.trans hb1
  have hL_le : (walkL d b : ℝ) + 1 ≤ 4 * d := by
    have h1 := walkL_add_one_le_two_mul_log hd_val hb_val
    have hlog : Real.log (2 * d) ≤ 2 * d - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hnu_sq : walkNu d b ≤ d ^ 2 := walkNu_le_sq hd_pos hb_pos.le hbd'
  have hQ_le : walkQ d b n ≤ 9 * N * d ^ 3 := by
    rw [walkQ_def]
    have h1nu : 1 + walkNu d b ≤ 2 * d ^ 2 := by nlinarith
    have hmul : (1 + walkNu d b) * (n : ℝ) * ((walkL d b : ℝ) + 1) ≤ (2 * d ^ 2) * N * (4 * d) := by
      refine mul_le_mul (mul_le_mul h1nu hn_le_N (Nat.cast_nonneg n) (by positivity)) hL_le
        (by linarith [show (0 : ℝ) ≤ (walkL d b : ℝ) from Nat.cast_nonneg _]) (by positivity)
    have hd3_1 : 1 ≤ d ^ 3 := one_le_pow₀ (by linarith)
    have hNd3 : 1 ≤ N * d ^ 3 := by nlinarith
    linarith
  have hQ_nonneg : 0 ≤ walkQ d b n := by linarith [one_le_walkQ hd_pos hb_pos.le n]
  have h6Q : 6 * walkQ d b n * walkEps n d ≤ 1 := by
    rw [heps_eq, mul_one_div, div_le_one (pow_pos hNd_pos 12)]
    have h54 : (54 : ℝ) * N * d ^ 3 ≤ (N * d) ^ 12 := by
      rw [mul_pow]
      have hNpow : N ≤ N ^ 12 := le_self_pow₀ hN1 (by norm_num)
      have hd9 : (54 : ℝ) ≤ d ^ 9 := by
        have : (54 : ℝ) ≤ d := by linarith
        exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
      calc 54 * N * d ^ 3 ≤ d ^ 9 * N * d ^ 3 := by gcongr
        _ = N * d ^ 12 := by ring
        _ ≤ N ^ 12 * d ^ 12 := by gcongr
    linarith
  have hnu1 : 1 ≤ walkNu d b := one_le_walkNu hd_val hb_val
  have h240 : 240 * N * (walkQ d b n) ^ 3 * walkEps n d ≤ walkNu d b / 1000 := by
    have h240_1000 : 1000 * (240 * N * (walkQ d b n) ^ 3 * walkEps n d) ≤ 1 := by
      rw [heps_eq, show 1000 * (240 * N * (walkQ d b n) ^ 3 * (1 / (N * d) ^ 12)) =
        (240000 * N * (walkQ d b n) ^ 3) / (N * d) ^ 12 by ring, div_le_one (pow_pos hNd_pos 12)]
      have hQ3 : (walkQ d b n) ^ 3 ≤ 729 * N ^ 3 * d ^ 9 := by
        calc (walkQ d b n) ^ 3 ≤ (9 * N * d ^ 3) ^ 3 := pow_le_pow_left₀ hQ_nonneg hQ_le 3
          _ = 729 * N ^ 3 * d ^ 9 := by ring
      have hd3 : (174960000 : ℝ) ≤ d ^ 3 := by
        have h1000 : (100000 : ℝ) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (by norm_num) hd_val 3
        linarith
      have hN4 : N ^ 4 ≤ N ^ 12 := by
        have : N ^ 4 * 1 ≤ N ^ 4 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hN1) (by positivity)
        linarith [show N ^ 4 * N ^ 8 = N ^ 12 by ring]
      rw [mul_pow]
      calc 240000 * N * (walkQ d b n) ^ 3
          ≤ 240000 * N * (729 * N ^ 3 * d ^ 9) := by gcongr
        _ = 174960000 * N ^ 4 * d ^ 9 := by ring
        _ ≤ d ^ 3 * N ^ 4 * d ^ 9 := by gcongr
        _ = N ^ 4 * d ^ 12 := by ring
        _ ≤ N ^ 12 * d ^ 12 := by gcongr
    linarith
  exact ⟨heps_pos, heps_one_third, hneps, h6Q, h240⟩

/-- Lemma `eq:potential-final`: after `walkDetSteps n (walkEps n d)` iterations,
`E[exp (walkNu d b * trackedPsi)] ≤ exp (walkNu d b * R.card / 500)`. -/
theorem iterTrackedPMF_exp_moment_final {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (hR : (columnGraph A).IsIndepSet (R : Set (Fin n))) :
    let eps := walkEps n d
    ∑' ts : TrackedWalkState m n,
        (iterTrackedPMF A d b eps R z (walkDetSteps n eps) ts).toReal *
          Real.exp (walkNu d b * trackedPsi A d b R ts) ≤
      Real.exp (walkNu d b * (R.card : ℝ) / 500) := by
  intro eps
  obtain ⟨_hd_val, _hb_val, _hbd', hd_pos, hb_pos⟩ := unpack_walk_params hd hb_low hbd
  obtain ⟨heps_pos, heps_one_third, _, h6Q, h240⟩ := walkEps_bounds (n := n) hd hb_low hbd
  rcases R.eq_empty_or_nonempty with rfl | hR_ne
  · have hpsi_zero : ∀ ts : TrackedWalkState m n, trackedPsi A d b ∅ ts = 0 := by
      intro ts
      rw [trackedPsi_def]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [trackedPsiLevel_def]
      have hemp : indepRows A (∅ : Finset (Fin n)) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty, mul_zero]
    simp_rw [hpsi_zero, mul_zero, Real.exp_zero, Finset.card_empty, Nat.cast_zero,
      mul_zero, zero_div, Real.exp_zero]
    let μ := iterTrackedPMF A d b eps ∅ z (walkDetSteps n eps)
    let s : Finset (TrackedWalkState m n) :=
      (iterTrackedPMF_support_finite A d b eps ∅ z (walkDetSteps n eps)).toFinset
    have hs : μ.support ⊆ (s : Set (TrackedWalkState m n)) := fun ts hts ↦ by simpa [s] using hts
    rw [tsum_eq_sum_of_support_subset μ hs]
    simp_rw [mul_one]
    exact (sum_toReal_eq_one_of_support_subset μ hs).le
  · have hRn : R.card ≤ n := (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)
    have hQR : walkQ d b R.card ≤ walkQ d b n := walkQ_mono hd_pos hb_pos.le hRn
    have h6QR : 6 * walkQ d b R.card * eps ≤ 1 := by
      calc 6 * walkQ d b R.card * eps ≤ 6 * walkQ d b n * eps := by gcongr
        _ ≤ 1 := h6Q
    have hiter := iterTrackedPMF_exp_moment_le hA hz hd hb_low hbd hd_col heps_pos.le
      heps_one_third h6QR hR (walkDetSteps n eps)
    have hstep_le_exp :
        (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ (walkDetSteps n eps) ≤
          Real.exp (walkNu d b / 1000) := by
      have hQ_nonneg : 0 ≤ walkQ d b R.card := by linarith [one_le_walkQ hd_pos hb_pos.le R.card]
      have h1exp : 1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3 ≤
          Real.exp (80 * (walkQ d b R.card) ^ 3 * eps ^ 3) := by
        linarith [Real.add_one_le_exp (80 * (walkQ d b R.card) ^ 3 * eps ^ 3)]
      have hpow : (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ (walkDetSteps n eps) ≤
          Real.exp ((walkDetSteps n eps : ℝ) * (80 * (walkQ d b R.card) ^ 3 * eps ^ 3)) := by
        calc (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ (walkDetSteps n eps)
            ≤ (Real.exp (80 * (walkQ d b R.card) ^ 3 * eps ^ 3)) ^ (walkDetSteps n eps) :=
              pow_le_pow_left₀ (by positivity) h1exp _
          _ = Real.exp ((walkDetSteps n eps : ℝ) * (80 * (walkQ d b R.card) ^ 3 * eps ^ 3)) :=
              (Real.exp_nat_mul _ _).symm
      have hT_le : (walkDetSteps n eps : ℝ) ≤ 3 * ((max 1 n : ℕ) : ℝ) / eps ^ 2 := by
        have hN1 : (1 : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 n
        have hnN : (n : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 n
        have hceil : (walkDetSteps n eps : ℝ) ≤ (n : ℝ) / eps ^ 2 + 2 := by
          rw [walkDetSteps_def, Nat.cast_add, Nat.cast_one]
          have := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (sq_nonneg eps))
          linarith
        have heps_sq : eps ^ 2 ≤ 1 := by nlinarith
        have h2 : 2 ≤ 2 * ((max 1 n : ℕ) : ℝ) / eps ^ 2 := by
          rw [le_div_iff₀ (sq_nonneg eps |>.lt_of_ne' (pow_ne_zero 2 heps_pos.ne'))]
          nlinarith
        have h1 : (n : ℝ) / eps ^ 2 ≤ ((max 1 n : ℕ) : ℝ) / eps ^ 2 :=
          div_le_div_of_nonneg_right hnN (sq_nonneg eps)
        have hsplit : 3 * ((max 1 n : ℕ) : ℝ) / eps ^ 2 =
            ((max 1 n : ℕ) : ℝ) / eps ^ 2 + 2 * ((max 1 n : ℕ) : ℝ) / eps ^ 2 := by ring
        linarith
      have harg_le : (walkDetSteps n eps : ℝ) * (80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ≤
          walkNu d b / 1000 := by
        calc (walkDetSteps n eps : ℝ) * (80 * (walkQ d b R.card) ^ 3 * eps ^ 3)
            ≤ (3 * ((max 1 n : ℕ) : ℝ) / eps ^ 2) * (80 * (walkQ d b n) ^ 3 * eps ^ 3) := by
              refine mul_le_mul hT_le ?_ (by positivity) (by positivity)
              gcongr
          _ = 240 * ((max 1 n : ℕ) : ℝ) * (walkQ d b n) ^ 3 * eps := by
              field_simp [heps_pos.ne']
              ring
          _ ≤ walkNu d b / 1000 := h240
      exact hpow.trans (Real.exp_le_exp.mpr harg_le)
    have hinit : trackedPsi A d b R (initTrackedWalkState A z eps) < (R.card : ℝ) / 1000 :=
      trackedPsi_init_lt hA hd_pos hb_pos.le hd_col hR_ne
    have hnu_pos : 0 < walkNu d b := by rw [walkNu_def]; positivity
    have hR1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ne.card_pos
    have hinit_exp :
        Real.exp (walkNu d b * trackedPsi A d b R (initTrackedWalkState A z eps)) ≤
          Real.exp (walkNu d b * (R.card : ℝ) / 1000) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hinit.le hnu_pos.le
      linarith
    calc ∑' ts : TrackedWalkState m n,
            (iterTrackedPMF A d b eps R z (walkDetSteps n eps) ts).toReal *
              Real.exp (walkNu d b * trackedPsi A d b R ts)
        ≤ (1 + 80 * (walkQ d b R.card) ^ 3 * eps ^ 3) ^ (walkDetSteps n eps) *
            Real.exp (walkNu d b * trackedPsi A d b R (initTrackedWalkState A z eps)) := hiter
      _ ≤ Real.exp (walkNu d b / 1000) * Real.exp (walkNu d b * (R.card : ℝ) / 1000) :=
          mul_le_mul hstep_le_exp hinit_exp (Real.exp_pos _).le (by positivity)
      _ = Real.exp (walkNu d b / 1000 + walkNu d b * (R.card : ℝ) / 1000) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (walkNu d b * (R.card : ℝ) / 500) := by
          refine Real.exp_le_exp.mpr ?_
          have : walkNu d b ≤ walkNu d b * (R.card : ℝ) := le_mul_of_one_le_right hnu_pos.le hR1
          linarith

end ExponentialMoment


end Papers.arxiv_2609_19714

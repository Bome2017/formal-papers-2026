module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_01305.AlikhanovKernels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Alikhanov Kernel Estimates (Lemma 2.1)

Formalization of Lemma 2.1 (`\label{main_3.1}`) from Section 2.2.2 of Himanshu Kumar Dwivedi,
Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».integral_rlKernel_sub_self_eq`,
  `Papers.«arxiv-2605.01305».integral_rlKernel_sub_diag_eq`.
* `Papers.«arxiv-2605.01305».lemma21_a_upper`, `Papers.«arxiv-2605.01305».lemma21_a_upper_printed`,
  `Papers.«arxiv-2605.01305».half_integral_rlKernel_le_alikhanovKernel`,
  `Papers.«arxiv-2605.01305».lemma21_a_lower`, `Papers.«arxiv-2605.01305».alikhanovKernel_pos`.
* `Papers.«arxiv-2605.01305».stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff`,
  `Papers.«arxiv-2605.01305».deriv_weighted_integral_lt_alikhanovKernel_diff`,
  `Papers.«arxiv-2605.01305».stepRatio_mul_alikhanovB_lt_frac_diff`.
* `Papers.«arxiv-2605.01305».lemma21_b`,
  `Papers.«arxiv-2605.01305».alikhanovKernel_strictMono_step`,
  `Papers.«arxiv-2605.01305».alikhanovKernel_mono_step`,
  `Papers.«arxiv-2605.01305».lemma21_c`, and
  `Papers.«arxiv-2605.01305».lemma21_b_counterexample`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.2, Lemma 2.1
  (`\label{main_3.1}`, `\label{main_a}`, `\label{main_b}`, `\label{monotone}`, `\label{main_c}`).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 4. Repaired Lemma 2.1: Kernel Bounds, Monotonicity, and Counterexample -/

section Lemma21

/-- Exact Riemann–Liouville kernel integral $\int_{t_{n-1}}^{t_n} \omega_{1-\alpha}(t_k - s)\,
\mathrm{d}s = \frac{(t_k - t_{n-1})^{1-\alpha} - (t_k - t_n)^{1-\alpha}}{\Gamma(2 - \alpha)}$
for $1 \le n \le k \le K$ and $\alpha < 1$. -/
theorem integral_rlKernel_sub_self_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hkK : k ≤ K) (_hn1 : 1 ≤ n) (hnk : n ≤ k) :
    ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)))..
        (G.timeLevel n (hnk.trans hkK)),
        rlKernel (1 - α) (G.timeLevel k hkK - s) =
      ((G.timeLevel k hkK -
          G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (1 - α) -
        (G.timeLevel k hkK - G.timeLevel n (hnk.trans hkK)) ^ (1 - α)) /
        Real.Gamma (2 - α) :=
  integral_rlKernel_sub hα1
    (G.timeLevel_mono ((Nat.sub_le n 1).trans (hnk.trans hkK)) (hnk.trans hkK) (Nat.sub_le n 1))
    (G.timeLevel_mono (hnk.trans hkK) hkK hnk)

/-- Diagonal Riemann–Liouville kernel integral
$\int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_k - s)\,\mathrm{d}s = \frac{\tau_k^{1-\alpha}}
{\Gamma(2 - \alpha)}$ for $1 \le k \le K$ and $\alpha < 1$. -/
theorem integral_rlKernel_sub_diag_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..(G.timeLevel k hkK),
        rlKernel (1 - α) (G.timeLevel k hkK - s) =
      (G.localStep k hk1 hkK) ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [integral_rlKernel_sub_self_eq G hα1 k k hkK hk1 le_rfl,
    sub_self, Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero, G.localStep_def]

/-- Upper diagonal kernel bound (Lemma 2.1(a), upper estimate): under **M1** and $0 < \alpha < 1$,
$\mathcal{D}^{(0,k)} \le \frac{3}{2 \tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_k - s)\,
\mathrm{d}s$ for $1 \le k \le K$. -/
theorem lemma21_a_upper {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovKernel G α k k hk1 hkK hk1 le_rfl ≤
      ((3 : ℝ) / (2 * G.localStep k hk1 hkK)) *
        ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..(G.timeLevel k hkK),
          rlKernel (1 - α) (G.timeLevel k hkK - s) := by
  have hτ_pos := G.localStep_pos k hk1 hkK
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG_pos := Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))
  have hrpow_le : (1 - α / 2) ^ (1 - α) ≤ 1 := by
    simpa using Real.rpow_le_rpow (by linarith) (by linarith : 1 - α / 2 ≤ 1) h1α.le
  have hA_le : alikhanovA G α k k hk1 hkK hk1 le_rfl ≤
      (G.localStep k hk1 hkK) ^ (-α) / Real.Gamma (2 - α) := by
    rw [alikhanovA_zero_eq G hα0 hα1 k hk1 hkK]
    have hmul : (1 - α / 2) ^ (1 - α) * (G.localStep k hk1 hkK) ^ (-α) ≤
        (G.localStep k hk1 hkK) ^ (-α) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hτ_pos.le (-α))
    exact div_le_div_of_nonneg_right hmul hG_pos.le
  have hrhs_eq : ((3 : ℝ) / (2 * G.localStep k hk1 hkK)) *
      ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..(G.timeLevel k hkK),
        rlKernel (1 - α) (G.timeLevel k hkK - s) =
      (3 / 2 : ℝ) * ((G.localStep k hk1 hkK) ^ (-α) / Real.Gamma (2 - α)) := by
    rw [integral_rlKernel_sub_diag_eq G hα1 k hk1 hkK]
    have hpow : (G.localStep k hk1 hkK)⁻¹ * (G.localStep k hk1 hkK) ^ (1 - α) =
        (G.localStep k hk1 hkK) ^ (-α) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hτ_pos]
      congr 1
      ring
    calc ((3 : ℝ) / (2 * G.localStep k hk1 hkK)) *
          ((G.localStep k hk1 hkK) ^ (1 - α) / Real.Gamma (2 - α))
        = (3 / 2 : ℝ) *
            (((G.localStep k hk1 hkK)⁻¹ * (G.localStep k hk1 hkK) ^ (1 - α)) /
              Real.Gamma (2 - α)) := by ring
      _ = (3 / 2 : ℝ) * ((G.localStep k hk1 hkK) ^ (-α) / Real.Gamma (2 - α)) := by rw [hpow]
  rw [hrhs_eq]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [alikhanovKernel_one G α hkK]
    linarith [alikhanovA_pos G hα1 1 1 hk1 hkK hk1 le_rfl]
  · rw [alikhanovKernel_diag G α k hk2 hkK]
    have hB := alikhanovB_last_le G hα0 hα1 k hk2 hkK
    have hρ := hM1 (k - 1) (by omega) (by omega)
    have hρ_pos := G.stepRatio_pos (k - 1) (by omega) (by omega)
    have hA_pos := alikhanovA_pos G hα1 k k hk1 hkK hk1 le_rfl
    have hcoeff : 1 + G.stepRatio (k - 1) (by omega) (by omega) *
        (G.stepRatio (k - 1) (by omega) (by omega) /
          (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)))) ≤ 3 / 2 := by
      have hdenom : (0 : ℝ) < 4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)) := by positivity
      have hmul_le : G.stepRatio (k - 1) (by omega) (by omega) *
          (G.stepRatio (k - 1) (by omega) (by omega) /
            (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)))) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hdenom zero_lt_two]
        nlinarith
      linarith
    have hD_le : alikhanovA G α k k hk1 hkK hk1 le_rfl +
        G.stepRatio (k - 1) (by omega) (by omega) *
          alikhanovB G α k (k - 1) hk1 hkK (by omega) (by omega) ≤
        (3 / 2 : ℝ) * alikhanovA G α k k hk1 hkK hk1 le_rfl := by
      calc _ ≤ alikhanovA G α k k hk1 hkK hk1 le_rfl +
              G.stepRatio (k - 1) (by omega) (by omega) *
                ((G.stepRatio (k - 1) (by omega) (by omega) /
                  (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega)))) *
                  alikhanovA G α k k hk1 hkK hk1 le_rfl) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hB hρ_pos.le) _
        _ = (1 + G.stepRatio (k - 1) (by omega) (by omega) *
              (G.stepRatio (k - 1) (by omega) (by omega) /
                (4 * (1 + G.stepRatio (k - 1) (by omega) (by omega))))) *
              alikhanovA G α k k hk1 hkK hk1 le_rfl := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hA_pos.le
    exact hD_le.trans (mul_le_mul_of_nonneg_left hA_le (by positivity))

/-- Printed-constant upper diagonal kernel bound (Lemma 2.1(a), `\label{main_a}`): under **M1**
and $0 < \alpha < 1$,
$\mathcal{D}^{(0,k)} \le \frac{24}{11 \tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_k - s)\,
\mathrm{d}s$ for $1 \le k \le K$. -/
theorem lemma21_a_upper_printed {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovKernel G α k k hk1 hkK hk1 le_rfl ≤
      ((24 : ℝ) / (11 * G.localStep k hk1 hkK)) *
        ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..(G.timeLevel k hkK),
          rlKernel (1 - α) (G.timeLevel k hkK - s) := by
  have h1 := lemma21_a_upper G hM1 hα0 hα1 k hk1 hkK
  have hτ_pos := G.localStep_pos k hk1 hkK
  have hint_nonneg : 0 ≤
      ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..(G.timeLevel k hkK),
        rlKernel (1 - α) (G.timeLevel k hkK - s) := by
    rw [integral_rlKernel_sub_diag_eq G hα1 k hk1 hkK]
    exact div_nonneg (Real.rpow_nonneg hτ_pos.le _)
      (Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))).le
  have hcoeff : (3 : ℝ) / (2 * G.localStep k hk1 hkK) ≤
      (24 : ℝ) / (11 * G.localStep k hk1 hkK) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hint_nonneg)

/-- Sharp half-integral lower bound on the discrete Alikhanov kernel: under **M1** and
$0 < \alpha < 1$, $\frac{1}{2\tau_n} \int_{t_{n-1}}^{t_n} \omega_{1-\alpha}(t_k - s)\,\mathrm{d}s
\le \mathcal{D}^{(k-n,k)}$ for all $1 \le n \le k \le K$. -/
theorem half_integral_rlKernel_le_alikhanovKernel {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    ((1 : ℝ) / (2 * G.localStep n hn1 (hnk.trans hkK))) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)))..
          (G.timeLevel n (hnk.trans hkK)),
          rlKernel (1 - α) (G.timeLevel k hkK - s) ≤
      alikhanovKernel G α k n hk1 hkK hn1 hnk := by
  have hnK : n ≤ K := hnk.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hτ_pos := G.localStep_pos n hn1 hnK
  rcases eq_or_lt_of_le hnk with rfl | hnk_lt
  · have hA_le_D : alikhanovA G α n n hk1 hkK hk1 le_rfl ≤
        alikhanovKernel G α n n hk1 hkK hk1 le_rfl := by
      rcases eq_or_lt_of_le hk1 with rfl | hn2
      · rw [alikhanovKernel_one G α hkK]
      · rw [alikhanovKernel_diag G α n hn2 hkK]
        exact le_add_of_nonneg_right (mul_nonneg (G.stepRatio_pos _ _ _).le
          (alikhanovB_pos G hα0 hα1 n (n - 1) hk1 hkK (by omega) (by omega)).le)
    have hhalf_le : (1 / 2 : ℝ) ≤ (1 - α / 2) ^ (1 - α) := by
      have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - α) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : (1 / 2 : ℝ) ^ (1 - α) ≤ (1 - α / 2) ^ (1 - α) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (sub_pos.mpr hα1).le
      simpa using h1.trans h2
    have hG_pos := Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))
    have h_lhs : ((1 : ℝ) / (2 * G.localStep n hk1 hkK)) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hkK))..(G.timeLevel n hkK),
          rlKernel (1 - α) (G.timeLevel n hkK - s) =
        (1 / 2 : ℝ) * ((G.localStep n hk1 hkK) ^ (-α) / Real.Gamma (2 - α)) := by
      rw [integral_rlKernel_sub_diag_eq G hα1 n hk1 hkK]
      have hpow : (G.localStep n hk1 hkK)⁻¹ * (G.localStep n hk1 hkK) ^ (1 - α) =
          (G.localStep n hk1 hkK) ^ (-α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hτ_pos]
        congr 1
        ring
      calc ((1 : ℝ) / (2 * G.localStep n hk1 hkK)) *
            ((G.localStep n hk1 hkK) ^ (1 - α) / Real.Gamma (2 - α))
          = (1 / 2 : ℝ) *
              (((G.localStep n hk1 hkK)⁻¹ * (G.localStep n hk1 hkK) ^ (1 - α)) /
                Real.Gamma (2 - α)) := by ring
        _ = (1 / 2 : ℝ) * ((G.localStep n hk1 hkK) ^ (-α) / Real.Gamma (2 - α)) := by rw [hpow]
    rw [h_lhs]
    refine le_trans ?_ hA_le_D
    rw [alikhanovA_zero_eq G hα0 hα1 n hk1 hkK]
    have hmul : (1 / 2 : ℝ) * ((G.localStep n hk1 hkK) ^ (-α) / Real.Gamma (2 - α)) =
        ((1 / 2 : ℝ) * (G.localStep n hk1 hkK) ^ (-α)) / Real.Gamma (2 - α) := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hτ_pos.le _)) hG_pos.le
  · let a := G.timeLevel (n - 1) hnm1K
    let b := G.timeLevel n hnK
    have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
    have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk_lt
    have h_int_le : (1 / G.localStep n hn1 hnK) *
        ∫ s in a..b, rlKernel (1 - α) (G.timeLevel k hkK - s) ≤
        alikhanovA G α k n hk1 hkK hn1 hnk := by
      rw [alikhanovA_eq_integral_of_lt G hα1 k n hk1 hkK hn1 hnk_lt]
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hab
          (intervalIntegrable_rlKernel_sub hα1 hab (G.timeLevel_mono hnK hkK hnk))
          (intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hab hbt.le) ?_)
        (by positivity)
      rintro s ⟨_, hsb⟩
      have h1 : 0 < G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s :=
        sub_pos.mpr (hsb.trans_lt hbt)
      have h2 : G.shiftedTimeLevel (offsetParam α) k hk1 hkK - s ≤ G.timeLevel k hkK - s := by
        linarith [G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith))
        (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
    have hA_le_D : (1 / 2 : ℝ) * alikhanovA G α k n hk1 hkK hn1 hnk ≤
        alikhanovKernel G α k n hk1 hkK hn1 hnk := by
      have hA_pos := alikhanovA_pos G hα1 k n hk1 hkK hn1 hnk
      have hsub := alikhanovA_sub_alikhanovB_ge hM1 hα0 hα1 k n hk1 hkK hn1 hnk_lt
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [alikhanovKernel_first G α k (by omega) hkK]
        linarith
      · rw [alikhanovKernel_mid G α k n hkK hn2 hnk_lt]
        have hpos := mul_nonneg (G.stepRatio_pos (n - 1) (by omega) (by omega)).le
          (alikhanovB_pos G hα0 hα1 k (n - 1) hk1 hkK (by omega) (by omega)).le
        linarith
    have h_eq : ((1 : ℝ) / (2 * G.localStep n hn1 hnK)) *
        ∫ s in a..b, rlKernel (1 - α) (G.timeLevel k hkK - s) =
        (1 / 2 : ℝ) * ((1 / G.localStep n hn1 hnK) *
          ∫ s in a..b, rlKernel (1 - α) (G.timeLevel k hkK - s)) := by
      ring
    rw [h_eq]
    exact (mul_le_mul_of_nonneg_left h_int_le (by norm_num)).trans hA_le_D

/-- Lower kernel bound (repaired Lemma 2.1(a), lower estimate): under **M1** and
$0 < \alpha < 1$, $\mathcal{D}^{(k-n,k)} \ge \frac{4}{11 \tau_n} \int_{t_{n-1}}^{t_n}
\omega_{1-\alpha}(t_k - s)\,\mathrm{d}s$ for all $1 \le n \le k \le K$. -/
theorem lemma21_a_lower {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    ((4 : ℝ) / (11 * G.localStep n hn1 (hnk.trans hkK))) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)))..
          (G.timeLevel n (hnk.trans hkK)),
          rlKernel (1 - α) (G.timeLevel k hkK - s) ≤
      alikhanovKernel G α k n hk1 hkK hn1 hnk := by
  have hnK : n ≤ K := hnk.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hτ_pos := G.localStep_pos n hn1 hnK
  have hab := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := G.timeLevel_mono hnK hkK hnk
  have hint_nonneg : 0 ≤
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        rlKernel (1 - α) (G.timeLevel k hkK - s) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      rlKernel_nonneg (sub_nonneg.mpr hα1.le) (sub_nonneg.mpr (hs.2.trans hbt))
  have h_le : ((4 : ℝ) / (11 * G.localStep n hn1 hnK)) *
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        rlKernel (1 - α) (G.timeLevel k hkK - s) ≤
      ((1 : ℝ) / (2 * G.localStep n hn1 hnK)) *
        ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
          rlKernel (1 - α) (G.timeLevel k hkK - s) := by
    refine mul_le_mul_of_nonneg_right ?_ hint_nonneg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h_le.trans (half_integral_rlKernel_le_alikhanovKernel G hM1 hα0 hα1 k n hk1 hkK hn1 hnk)

/-- Strict positivity of the discrete Alikhanov convolution kernel $\mathcal{D}^{(k-n,k)} > 0$
for all $1 \le n \le k \le K$ under **M1** and $0 < \alpha < 1$. -/
theorem alikhanovKernel_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    0 < alikhanovKernel G α k n hk1 hkK hn1 hnk := by
  have hnK : n ≤ K := hnk.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hlt := G.timeLevel_strictMono hnm1K hnK (Nat.sub_lt hn1 Nat.zero_lt_one)
  have hle := G.timeLevel_mono hnK hkK hnk
  have hrpow := Real.rpow_lt_rpow (sub_nonneg.mpr hle) (sub_lt_sub_left hlt _) (sub_pos.mpr hα1)
  have hint_pos : 0 < ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
      rlKernel (1 - α) (G.timeLevel k hkK - s) := by
    rw [integral_rlKernel_sub_self_eq G hα1 k n hkK hn1 hnk]
    exact div_pos (sub_pos.mpr hrpow) (Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2)))
  have hpre_pos : 0 < (4 : ℝ) / (11 * G.localStep n hn1 hnK) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (G.localStep_pos n hn1 hnK))
  exact (mul_pos hpre_pos hint_pos).trans_le
    (lemma21_a_lower G hM1 hα0 hα1 k n hk1 hkK hn1 hnk)

private lemma integral_linear_mul_shiftedKernelDeriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n < k) (c₁ c₀ : ℝ) :
    ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
        (G.timeLevel n (hnk.le.trans hkK)),
        (c₁ * s + c₀) * shiftedKernelDeriv G α k hk1 hkK s =
      (c₁ * G.timeLevel n (hnk.le.trans hkK) + c₀) *
          shiftedKernel G α k hk1 hkK (G.timeLevel n (hnk.le.trans hkK)) -
        (c₁ * G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)) + c₀) *
          shiftedKernel G α k hk1 hkK
            (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) -
        c₁ * G.localStep n hn1 (hnk.le.trans hkK) *
          alikhanovA G α k n hk1 hkK hn1 hnk.le := by
  have hnK : n ≤ K := hnk.le.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hv_deriv : ∀ s ∈ uIcc a b,
      HasDerivAt (shiftedKernel G α k hk1 hkK) (shiftedKernelDeriv G α k hk1 hkK s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact hasDerivAt_shiftedKernel G α k hk1 hkK (hs.2.trans_lt hbt)
  have hv'_cont : ContinuousOn (shiftedKernelDeriv G α k hk1 hkK) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt
  have hu_cont : Continuous (fun s : ℝ ↦ c₁ * s + c₀) := by fun_prop
  have hu'_cont : Continuous (fun _ : ℝ ↦ c₁) := continuous_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s : ℝ ↦ c₁ * s + c₀) (u' := fun _ : ℝ ↦ c₁)
    hu_cont.continuousOn
    (HasDerivAt.continuousOn fun s hs ↦ hv_deriv s hs)
    (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₀)
    (fun s hs ↦ hv_deriv s (mem_Icc_of_Ioo hs))
    hu'_cont.continuousOn.intervalIntegrable
    hv'_cont.intervalIntegrable
  have hA : c₁ * G.localStep n hn1 hnK * alikhanovA G α k n hk1 hkK hn1 hnk.le =
      ∫ s in a..b, c₁ * shiftedKernel G α k hk1 hkK s := by
    rw [alikhanovA_eq_integral_of_lt G hα1 k n hk1 hkK hn1 hnk,
      intervalIntegral.integral_const_mul]
    have hτ := (G.localStep_pos n hn1 hnK).ne'
    change c₁ * G.localStep n hn1 hnK *
        (1 / G.localStep n hn1 hnK * ∫ s in a..b, shiftedKernel G α k hk1 hkK s) =
      c₁ * ∫ s in a..b, shiftedKernel G α k hk1 hkK s
    field_simp [hτ]
  rw [hibp, hA]

private lemma alikhanovA_eq_sub_integral_deriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n < k) :
    alikhanovA G α k n hk1 hkK hn1 hnk.le =
      shiftedKernel G α k hk1 hkK (G.timeLevel n (hnk.le.trans hkK)) -
        (1 / G.localStep n hn1 (hnk.le.trans hkK)) *
          ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
            (G.timeLevel n (hnk.le.trans hkK)),
            (s - G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) *
              shiftedKernelDeriv G α k hk1 hkK s := by
  have hnK : n ≤ K := hnk.le.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have h := integral_linear_mul_shiftedKernelDeriv G hα1 k n hk1 hkK hn1 hnk 1
    (-G.timeLevel (n - 1) hnm1K)
  have hτ := (G.localStep_pos n hn1 hnK).ne'
  have hba := G.localStep_def n hn1 hnK
  simp only [one_mul, ← sub_eq_add_neg, sub_self, zero_mul, sub_zero] at h
  have hint_eq : (∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
      (s - G.timeLevel (n - 1) hnm1K) * shiftedKernelDeriv G α k hk1 hkK s) =
      G.localStep n hn1 hnK * shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) -
        G.localStep n hn1 hnK * alikhanovA G α k n hk1 hkK hn1 hnk.le := by
    rw [h, hba]
  rw [hint_eq]
  field_simp [hτ]
  ring

private lemma alikhanovA_eq_add_integral_deriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n < k) :
    alikhanovA G α k n hk1 hkK hn1 hnk.le =
      shiftedKernel G α k hk1 hkK
          (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) +
        (1 / G.localStep n hn1 (hnk.le.trans hkK)) *
          ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
            (G.timeLevel n (hnk.le.trans hkK)),
            (G.timeLevel n (hnk.le.trans hkK) - s) *
              shiftedKernelDeriv G α k hk1 hkK s := by
  have hnK : n ≤ K := hnk.le.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have h := integral_linear_mul_shiftedKernelDeriv G hα1 k n hk1 hkK hn1 hnk (-1)
    (G.timeLevel n hnK)
  have hτ := (G.localStep_pos n hn1 hnK).ne'
  have hba := G.localStep_def n hn1 hnK
  have hint_eq : (∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
      (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s) =
      G.localStep n hn1 hnK * alikhanovA G α k n hk1 hkK hn1 hnk.le -
        G.localStep n hn1 hnK * shiftedKernel G α k hk1 hkK (G.timeLevel (n - 1) hnm1K) := by
    have heq : (fun s ↦ (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s) =
        fun s ↦ (-1 * s + G.timeLevel n hnK) * shiftedKernelDeriv G α k hk1 hkK s := by
      ext s
      ring
    rw [heq, h]
    have h0 : -1 * G.timeLevel n hnK + G.timeLevel n hnK = 0 := by ring
    have h1 : -1 * G.timeLevel (n - 1) hnm1K + G.timeLevel n hnK = G.localStep n hn1 hnK := by
      rw [hba]
      ring
    rw [h0, h1]
    ring
  rw [hint_eq]
  field_simp [hτ]
  ring

private lemma integral_sub_left_mul_deriv_gt {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n < k) :
    (1 / 2 : ℝ) * G.localStep n hn1 (hnk.le.trans hkK) *
        shiftedKernelDeriv G α k hk1 hkK
          (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) <
      (1 / G.localStep n hn1 (hnk.le.trans hkK)) *
        ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
          (G.timeLevel n (hnk.le.trans hkK)),
          (s - G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) *
            shiftedKernelDeriv G α k hk1 hkK s := by
  have hnK : n ≤ K := hnk.le.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  have hlt : a < b := G.timeLevel_strictMono hnm1K hnK (Nat.sub_lt hn1 Nat.zero_lt_one)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hv'_cont := continuousOn_shiftedKernelDeriv G α k hk1 hkK (a := a) hbt
  have hf_cont : ContinuousOn
      (fun s ↦ (s - a) * (shiftedKernelDeriv G α k hk1 hkK s - shiftedKernelDeriv G α k hk1 hkK a))
      (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul (hv'_cont.sub continuousOn_const)
  have hdiff_pos : 0 < ∫ s in a..b,
      (s - a) * (shiftedKernelDeriv G α k hk1 hkK s - shiftedKernelDeriv G α k hk1 hkK a) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf_cont.intervalIntegrable_of_Icc hlt.le)
      (by rintro s ⟨hsa, hsb⟩
          exact mul_pos (sub_pos.mpr hsa)
            (sub_pos.mpr (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK
              (hlt.trans hbt) (hsb.le.trans_lt hbt) hsa)))
      hlt
  have hint1 : IntervalIntegrable
      (fun s ↦ (s - a) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
    (hv'_cont.intervalIntegrable_of_Icc hlt.le).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))
  have hint2 : IntervalIntegrable
      (fun s ↦ (s - a) * shiftedKernelDeriv G α k hk1 hkK a) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hsplit : (∫ s in a..b,
      (s - a) * (shiftedKernelDeriv G α k hk1 hkK s - shiftedKernelDeriv G α k hk1 hkK a)) =
      (∫ s in a..b, (s - a) * shiftedKernelDeriv G α k hk1 hkK s) -
      (∫ s in a..b, (s - a) * shiftedKernelDeriv G α k hk1 hkK a) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_lin : (∫ s in a..b, (s - a) * shiftedKernelDeriv G α k hk1 hkK a) =
      (G.localStep n hn1 hnK ^ 2 / 2) * shiftedKernelDeriv G α k hk1 hkK a := by
    rw [intervalIntegral.integral_mul_const]
    have hF : ∫ s in a..b, (s - a) = G.localStep n hn1 hnK ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (s - a) ^ 2 / 2)
        (fun s _ ↦ by simpa using (((hasDerivAt_id s).sub_const a).pow 2).div_const 2)
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, G.localStep_def]
      rfl
    rw [hF]
  have hstrict : (G.localStep n hn1 hnK ^ 2 / 2) * shiftedKernelDeriv G α k hk1 hkK a <
      ∫ s in a..b, (s - a) * shiftedKernelDeriv G α k hk1 hkK s := by
    linarith
  have hτ_pos := G.localStep_pos n hn1 hnK
  have hmul := mul_lt_mul_of_pos_left hstrict (one_div_pos.mpr hτ_pos)
  have hlhs : (1 / G.localStep n hn1 hnK) *
      ((G.localStep n hn1 hnK ^ 2 / 2) * shiftedKernelDeriv G α k hk1 hkK a) =
      (1 / 2 : ℝ) * G.localStep n hn1 hnK * shiftedKernelDeriv G α k hk1 hkK a := by
    field_simp [hτ_pos.ne']
  rwa [hlhs] at hmul

private lemma integral_sub_right_lt_sub_left_deriv {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hn1 : 1 ≤ n) (hnk : n < k) :
    ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
        (G.timeLevel n (hnk.le.trans hkK)),
        (G.timeLevel n (hnk.le.trans hkK) - s) * shiftedKernelDeriv G α k hk1 hkK s <
      ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK)))..
        (G.timeLevel n (hnk.le.trans hkK)),
        (s - G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.le.trans hkK))) *
          shiftedKernelDeriv G α k hk1 hkK s := by
  have hnK : n ≤ K := hnk.le.trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  let m := (a + b) / 2
  have hlt : a < b := G.timeLevel_strictMono hnm1K hnK (Nat.sub_lt hn1 Nat.zero_lt_one)
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hmt : m < G.shiftedTimeLevel (offsetParam α) k hk1 hkK := hmb.trans hbt
  have hv'_cont := continuousOn_shiftedKernelDeriv G α k hk1 hkK (a := a) hbt
  have hint_left : IntervalIntegrable
      (fun s ↦ (s - a) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
    (hv'_cont.intervalIntegrable_of_Icc hlt.le).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))
  have hint_right : IntervalIntegrable
      (fun s ↦ (b - s) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
    (hv'_cont.intervalIntegrable_of_Icc hlt.le).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))
  have hzero : ∫ s in a..b, (2 * (s - m)) * shiftedKernelDeriv G α k hk1 hkK m = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hF : ∫ s in a..b, 2 * (s - m) = 0 := by
      have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ (x - m) ^ 2) (2 * (s - m)) s := by
        intro s _
        have h1 : HasDerivAt (fun x : ℝ ↦ x - m) 1 s := by simpa using (hasDerivAt_id s).sub_const m
        have h2 := (hasDerivAt_pow 2 (s - m)).comp s h1
        simpa [Function.comp_def] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      simp only [m]
      ring
    rw [hF, zero_mul]
  let φ : ℝ → ℝ := fun s ↦
    2 * (s - m) * (shiftedKernelDeriv G α k hk1 hkK s - shiftedKernelDeriv G α k hk1 hkK m)
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul (hv'_cont.sub continuousOn_const)
  have hφ_nonneg : ∀ s ∈ Icc a b, 0 ≤ φ s := by
    rintro s ⟨_, hsb⟩
    rcases le_total s m with hsm | hms
    · have hg' : shiftedKernelDeriv G α k hk1 hkK s ≤ shiftedKernelDeriv G α k hk1 hkK m :=
        (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
          (hsb.trans_lt hbt) hmt hsm
      simp only [φ]
      nlinarith
    · have hg' : shiftedKernelDeriv G α k hk1 hkK m ≤ shiftedKernelDeriv G α k hk1 hkK s :=
        (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
          hmt (hsb.trans_lt hbt) hms
      simp only [φ]
      nlinarith
  have hφ_am : 0 ≤ ∫ s in a..m, φ s :=
    intervalIntegral.integral_nonneg ham.le fun s hs ↦ hφ_nonneg s ⟨hs.1, hs.2.trans hmb.le⟩
  have hφ_mb : 0 < ∫ s in m..b, φ s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hφ_cont.mono (Icc_subset_Icc_left ham.le)).intervalIntegrable_of_Icc hmb.le)
      (by rintro s ⟨hsm, hsb⟩
          simp only [φ]
          exact mul_pos (by linarith)
            (sub_pos.mpr (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK
              hmt (hsb.le.trans_lt hbt) hsm)))
      hmb
  have hφ_ab : 0 < ∫ s in a..b, φ s := by
    have hadd : (∫ s in a..m, φ s) + (∫ s in m..b, φ s) = ∫ s in a..b, φ s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hφ_cont.mono (Icc_subset_Icc_right hmb.le)).intervalIntegrable_of_Icc ham.le)
        ((hφ_cont.mono (Icc_subset_Icc_left ham.le)).intervalIntegrable_of_Icc hmb.le)
    linarith
  have hdiff_eq : (∫ s in a..b, (s - a) * shiftedKernelDeriv G α k hk1 hkK s) -
      (∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s) =
      ∫ s in a..b, φ s := by
    rw [← intervalIntegral.integral_sub hint_left hint_right, ← sub_zero (∫ s in a..b, _),
      ← hzero, ← intervalIntegral.integral_sub (hint_left.sub hint_right)
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [φ, m]
    ring
  linarith

private lemma stepRatio_mul_alikhanovB_le_nine_fortieths {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k m : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hm1 : 1 ≤ m) (hmk : m + 1 ≤ k) :
    G.stepRatio m hm1 (hmk.trans hkK) * alikhanovB G α k m hk1 hkK hm1 hmk ≤
      (9 / 40 : ℝ) * G.localStep (m + 1) (Nat.le_add_left 1 m) (hmk.trans hkK) *
        shiftedKernelDeriv G α k hk1 hkK
          (G.timeLevel m ((Nat.le_of_succ_le hmk).trans hkK)) := by
  have hmK : m ≤ K := (Nat.le_of_succ_le hmk).trans hkK
  have hm1K : m + 1 ≤ K := hmk.trans hkK
  have hB := alikhanovB_le_deriv G hα0 hα1 k m hk1 hkK hm1 hmk
  have hρ_le := hM1 m hm1 hm1K
  have hρ_pos := G.stepRatio_pos m hm1 hm1K
  have hτm1_pos := G.localStep_pos (m + 1) (Nat.le_add_left 1 m) hm1K
  have hg'_pos := shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK
    (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hmk)
  have hτ_eq : G.localStep m hm1 hmK =
      G.stepRatio m hm1 hm1K * G.localStep (m + 1) (Nat.le_add_left 1 m) hm1K := by
    rw [G.stepRatio_def]
    field_simp [hτm1_pos.ne']
  have hcoeff : G.stepRatio m hm1 hm1K *
      ((G.stepRatio m hm1 hm1K / (6 * (1 + G.stepRatio m hm1 hm1K))) *
        G.stepRatio m hm1 hm1K) ≤ 9 / 40 := by
    have hdenom : (0 : ℝ) < 6 * (1 + G.stepRatio m hm1 hm1K) := by positivity
    have hcub : G.stepRatio m hm1 hm1K ^ 3 / (6 * (1 + G.stepRatio m hm1 hm1K)) ≤ 9 / 40 := by
      rw [div_le_div_iff₀ hdenom (by norm_num)]
      have hfactor : 0 ≤ (3 - 2 * G.stepRatio m hm1 hm1K) *
          (20 * G.stepRatio m hm1 hm1K ^ 2 + 30 * G.stepRatio m hm1 hm1K + 18) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have heq : G.stepRatio m hm1 hm1K *
        ((G.stepRatio m hm1 hm1K / (6 * (1 + G.stepRatio m hm1 hm1K))) *
          G.stepRatio m hm1 hm1K) =
        G.stepRatio m hm1 hm1K ^ 3 / (6 * (1 + G.stepRatio m hm1 hm1K)) := by ring
    linarith
  calc G.stepRatio m hm1 hm1K * alikhanovB G α k m hk1 hkK hm1 hmk
      ≤ G.stepRatio m hm1 hm1K *
          ((G.stepRatio m hm1 hm1K / (6 * (1 + G.stepRatio m hm1 hm1K))) *
            G.localStep m hm1 hmK *
            shiftedKernelDeriv G α k hk1 hkK (G.timeLevel m hmK)) :=
        mul_le_mul_of_nonneg_left hB hρ_pos.le
    _ = (G.stepRatio m hm1 hm1K *
          ((G.stepRatio m hm1 hm1K / (6 * (1 + G.stepRatio m hm1 hm1K))) *
            G.stepRatio m hm1 hm1K)) *
          G.localStep (m + 1) (Nat.le_add_left 1 m) hm1K *
          shiftedKernelDeriv G α k hk1 hkK (G.timeLevel m hmK) := by
        rw [hτ_eq]
        ring
    _ ≤ (9 / 40 : ℝ) * G.localStep (m + 1) (Nat.le_add_left 1 m) hm1K *
          shiftedKernelDeriv G α k hk1 hkK (G.timeLevel m hmK) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff hτm1_pos.le) hg'_pos.le

/-- Strengthened monotonicity estimate: for $1 \le n \le k - 1$ under **M1** and $0 < \alpha < 1$,
$(1 + \rho_n)\mathbf{b}^{(k-n,k)} + \frac{11}{20 \tau_n}\int_{t_{n-1}}^{t_n}
(t_n - s) g'(s)\,\mathrm{d}s < \mathcal{D}^{(k-n-1,k)} - \mathcal{D}^{(k-n,k)}$. -/
theorem stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    (1 + G.stepRatio n hn1 (hnk.trans hkK)) * alikhanovB G α k n hk1 hkK hn1 hnk +
        (11 / 20 : ℝ) * (1 / G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK)) *
          ∫ s in (G.timeLevel (n - 1)
              ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
              shiftedKernelDeriv G α k hk1 hkK s <
      alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
        alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
  have hk2 : 2 ≤ k := by omega
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hn1K : n + 1 ≤ K := hnk.trans hkK
  have hτn_pos := G.localStep_pos n hn1 hnK
  let I_R := (1 / G.localStep n hn1 hnK) *
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s
  let I_L := (1 / G.localStep n hn1 hnK) *
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        (s - G.timeLevel (n - 1) hnm1K) * shiftedKernelDeriv G α k hk1 hkK s
  have hlr : I_R < I_L :=
    mul_lt_mul_of_pos_left
      (integral_sub_right_lt_sub_left_deriv G hα0 hα1 k n hk1 hkK hn1 hnk)
      (one_div_pos.mpr hτn_pos)
  have hgt : (1 / 2 : ℝ) * G.localStep n hn1 hnK *
      shiftedKernelDeriv G α k hk1 hkK (G.timeLevel (n - 1) hnm1K) < I_L :=
    integral_sub_left_mul_deriv_gt G hα0 hα1 k n hk1 hkK hn1 hnk
  have h_slack_ge2 : ∀ (hn2 : 2 ≤ n),
      (11 / 20 : ℝ) * I_R < I_L -
        G.stepRatio (n - 1) (by omega) (by omega) *
          alikhanovB G α k (n - 1) hk1 hkK (by omega) (by omega) := by
    intro hn2
    have hprev := stepRatio_mul_alikhanovB_le_nine_fortieths hM1 hα0 hα1 k (n - 1)
      hk1 hkK (by omega) (by omega)
    have hτ_congr : G.localStep ((n - 1) + 1) (Nat.le_add_left 1 (n - 1)) (by omega) =
        G.localStep n hn1 hnK := by
      simp only [NonuniformTimeGrid.localStep_def]
      exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
        (G.timeLevel_congr (by omega) _ _)
    rw [hτ_congr] at hprev
    linarith
  have h_slack_eq1 : (11 / 20 : ℝ) * I_R < I_L := by
    have hg'_pos := shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK
      (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (n := n - 1) (by omega))
    have hpos : 0 < (1 / 2 : ℝ) * G.localStep n hn1 hnK *
        shiftedKernelDeriv G α k hk1 hkK (G.timeLevel (n - 1) hnm1K) := by positivity
    linarith
  have hlhs_assoc : (11 / 20 : ℝ) * (1 / G.localStep n hn1 hnK) *
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s = (11 / 20 : ℝ) * I_R := by
    simp only [I_R]
    ring
  rw [hlhs_assoc]
  rcases eq_or_lt_of_le hnk with h_eq | hnk_lt
  · have h_n_eq : n = k - 1 := by omega
    have hn1_eq : n + 1 = k := h_eq
    have hcongr_D : alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk =
        alikhanovKernel G α k k hk1 hkK hk1 le_rfl :=
      alikhanovKernel_congr G α rfl hn1_eq _ _ _ _ _ _ _ _
    have hcongr_B : alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) =
        alikhanovB G α k n hk1 hkK hn1 hnk :=
      alikhanovB_congr G α rfl h_n_eq.symm _ _ _ _ _ _ _ _
    have hcongr_R : G.stepRatio (k - 1) (by omega) (by omega) =
        G.stepRatio n hn1 hn1K := by
      simp only [NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def]
      congr 1 <;> exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
        (G.timeLevel_congr (by omega) _ _)
    rw [hcongr_D, alikhanovKernel_diag G α k hk2 hkK, hcongr_B, hcongr_R]
    have hA_sub : alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
        shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) - I_L :=
      alikhanovA_eq_sub_integral_deriv G hα1 k n hk1 hkK hn1 hnk
    have hg_eq := shiftedKernel_at_pred_eq G hα0 hα1 k hk1 hkK
    have hg_congr : shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) =
        shiftedKernel G α k hk1 hkK (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) :=
      congrArg (shiftedKernel G α k hk1 hkK) (G.timeLevel_congr h_n_eq _ _)
    have hA0_pos := alikhanovA_pos G hα1 k k hk1 hkK hk1 le_rfl
    have hg_lt_A0 : shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) <
        alikhanovA G α k k hk1 hkK hk1 le_rfl := by
      rw [hg_congr, hg_eq, offsetParam_def]
      have hfrac : (1 - 2 * (α / 2)) / (1 - α / 2) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith
    by_cases hn2 : 2 ≤ n
    · have hslack := h_slack_ge2 hn2
      rw [alikhanovKernel_mid G α k n hkK hn2 hnk]
      have hB_congr : alikhanovB G α k n (by omega) hkK (by omega) hnk =
          alikhanovB G α k n hk1 hkK hn1 hnk :=
        alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
      have hB_prev_congr : alikhanovB G α k (n - 1) (by omega) hkK (by omega) (by omega) =
          alikhanovB G α k (n - 1) hk1 hkK (by omega) (by omega) :=
        alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
      have hA_congr : alikhanovA G α k n (by omega) hkK (by omega) (by omega) =
          alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) :=
        alikhanovA_congr G α rfl rfl _ _ _ _ _ _ _ _
      rw [hB_congr, hB_prev_congr, hA_congr, hA_sub]
      linarith
    · have hn_eq1 : n = 1 := by omega
      have hD_first : alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
          alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) -
            alikhanovB G α k n hk1 hkK hn1 hnk := by
        have h1 := alikhanovKernel_congr G α rfl hn_eq1 hk1 hkK hn1 (Nat.le_of_succ_le hnk)
          (by omega) hkK le_rfl (by omega)
        rw [h1, alikhanovKernel_first G α k hk2 hkK]
        congr 1
        · exact alikhanovA_congr G α rfl hn_eq1.symm _ _ _ _ _ _ _ _
        · exact alikhanovB_congr G α rfl hn_eq1.symm _ _ _ _ _ _ _ _
      rw [hD_first, hA_sub]
      linarith
  · have hn2K : n + 2 ≤ K := Nat.le_trans hnk_lt hkK
    rw [alikhanovKernel_mid G α k (n + 1) hkK (by omega) hnk_lt]
    have hcongr_A1 : alikhanovA G α k (n + 1) (by omega) hkK (by omega) (by omega) =
        alikhanovA G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk :=
      alikhanovA_congr G α rfl rfl _ _ _ _ _ _ _ _
    have hcongr_R : G.stepRatio ((n + 1) - 1) (by omega) (by omega) =
        G.stepRatio n hn1 hn1K := rfl
    have hcongr_B : alikhanovB G α k ((n + 1) - 1) (by omega) hkK (by omega) (by omega) =
        alikhanovB G α k n hk1 hkK hn1 hnk :=
      alikhanovB_congr G α rfl (by omega) _ _ _ _ _ _ _ _
    have hcongr_B1 : alikhanovB G α k (n + 1) (by omega) hkK (by omega) hnk_lt =
        alikhanovB G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk_lt :=
      alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
    rw [hcongr_A1, hcongr_R, hcongr_B, hcongr_B1]
    have hA1 : alikhanovA G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk =
        shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) +
          (1 / G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) *
            (∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
              (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s) := by
      have h := alikhanovA_eq_add_integral_deriv G hα1 k (n + 1) hk1 hkK
        (Nat.le_add_left 1 n) hnk_lt
      simpa only [Nat.add_sub_cancel] using h
    have hA0 : alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
        shiftedKernel G α k hk1 hkK (G.timeLevel n hnK) - I_L :=
      alikhanovA_eq_sub_integral_deriv G hα1 k n hk1 hkK hn1 (Nat.lt_of_succ_lt hnk_lt)
    have hA_diff : alikhanovA G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
        alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
        (1 / G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) *
          (∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
            (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s) + I_L := by
      rw [hA1, hA0]
      ring
    have hB1_lt : alikhanovB G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk_lt <
        (1 / G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K) *
          ∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
            (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s := by
      rw [alikhanovB_eq_integral_deriv G hα1 k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk_lt]
      simp only [Nat.add_sub_cancel]
      have hab1 := G.timeLevel_mono hnK hn1K (Nat.le_succ n)
      have hlt1 := G.timeLevel_strictMono hnK hn1K (Nat.lt_succ_self n)
      have hn1t := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk_lt
      have hv1_cont := continuousOn_shiftedKernelDeriv G α k hk1 hkK (a := G.timeLevel n hnK) hn1t
      have hint_pos : 0 < ∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
          (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s := by
        have hf_cont : ContinuousOn
            (fun s ↦ (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s)
            (Icc (G.timeLevel n hnK) (G.timeLevel (n + 1) hn1K)) :=
          (Continuous.continuousOn (by fun_prop)).mul hv1_cont
        exact intervalIntegral.intervalIntegral_pos_of_pos_on
          (hf_cont.intervalIntegrable_of_Icc hab1)
          (by rintro s ⟨_, hsb⟩
              exact mul_pos (sub_pos.mpr hsb)
                (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hsb.le.trans_lt hn1t)))
          hlt1
      have hmono : (∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
          (G.timeLevel (n + 1) hn1K - s) * (s - G.timeLevel n hnK) *
            shiftedKernelDeriv G α k hk1 hkK s) ≤
          G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
            ∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
              (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s := by
        rw [← intervalIntegral.integral_const_mul]
        have hint_lhs : IntervalIntegrable
            (fun s ↦ (G.timeLevel (n + 1) hn1K - s) * (s - G.timeLevel n hnK) *
              shiftedKernelDeriv G α k hk1 hkK s) volume
            (G.timeLevel n hnK) (G.timeLevel (n + 1) hn1K) :=
          (hv1_cont.intervalIntegrable_of_Icc hab1).continuousOn_mul
            (Continuous.continuousOn (by fun_prop))
        have hint_rhs : IntervalIntegrable
            (fun s ↦ G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
              ((G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s)) volume
            (G.timeLevel n hnK) (G.timeLevel (n + 1) hn1K) :=
          ((hv1_cont.intervalIntegrable_of_Icc hab1).continuousOn_mul
            (Continuous.continuousOn (by fun_prop))).const_mul _
        refine intervalIntegral.integral_mono_on hab1 hint_lhs hint_rhs ?_
        rintro s ⟨_, hsb⟩
        have hτ_def : G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K =
            G.timeLevel (n + 1) hn1K - G.timeLevel n hnK := by
          simpa only [Nat.add_sub_cancel] using G.localStep_def (n + 1) (Nat.le_add_left 1 n) hn1K
        have h1 : s - G.timeLevel n hnK ≤ G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K := by
          linarith
        have h2 : 0 ≤ (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s :=
          mul_nonneg (sub_nonneg.mpr hsb)
            (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hsb.trans_lt hn1t)).le
        calc (G.timeLevel (n + 1) hn1K - s) * (s - G.timeLevel n hnK) *
              shiftedKernelDeriv G α k hk1 hkK s
            = (s - G.timeLevel n hnK) *
                ((G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s) := by ring
          _ ≤ G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
                ((G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = _ := by ring
      have hτ1 := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) hn1K
      have hτ2 := G.localStep_pos (n + 2) (Nat.le_add_left 1 (n + 1)) hn2K
      have hpre1 : 0 ≤ 1 / (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
          (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K +
            G.localStep (n + 2) (Nat.le_add_left 1 (n + 1)) hn2K)) := by positivity
      have hcoeff_lt : (1 / (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
          (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K +
            G.localStep (n + 2) (Nat.le_add_left 1 (n + 1)) hn2K))) *
          G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K <
          1 / G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) hτ1]
        nlinarith
      calc _ ≤ (1 / (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
              (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K +
                G.localStep (n + 2) (Nat.le_add_left 1 (n + 1)) hn2K))) *
              (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
                ∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
                  (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s) :=
            mul_le_mul_of_nonneg_left hmono hpre1
        _ = (1 / (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
              (G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K +
                G.localStep (n + 2) (Nat.le_add_left 1 (n + 1)) hn2K))) *
              G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K *
              ∫ s in (G.timeLevel n hnK)..(G.timeLevel (n + 1) hn1K),
                (G.timeLevel (n + 1) hn1K - s) * shiftedKernelDeriv G α k hk1 hkK s := by ring
        _ < _ := mul_lt_mul_of_pos_right hcoeff_lt hint_pos
    by_cases hn2 : 2 ≤ n
    · have hslack := h_slack_ge2 hn2
      rw [alikhanovKernel_mid G α k n hkK hn2 hnk]
      have hB_congr : alikhanovB G α k n (by omega) hkK (by omega) hnk =
          alikhanovB G α k n hk1 hkK hn1 hnk :=
        alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
      have hB_prev_congr : alikhanovB G α k (n - 1) (by omega) hkK (by omega) (by omega) =
          alikhanovB G α k (n - 1) hk1 hkK (by omega) (by omega) :=
        alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
      have hA_congr : alikhanovA G α k n (by omega) hkK (by omega) (by omega) =
          alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) :=
        alikhanovA_congr G α rfl rfl _ _ _ _ _ _ _ _
      rw [hB_congr, hB_prev_congr, hA_congr]
      linarith
    · have hn_eq1 : n = 1 := by omega
      have hD_first : alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
          alikhanovA G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) -
            alikhanovB G α k n hk1 hkK hn1 hnk := by
        have h1 := alikhanovKernel_congr G α rfl hn_eq1 hk1 hkK hn1 (Nat.le_of_succ_le hnk)
          (by omega) hkK le_rfl (by omega)
        rw [h1, alikhanovKernel_first G α k hk2 hkK]
        congr 1
        · exact alikhanovA_congr G α rfl hn_eq1.symm _ _ _ _ _ _ _ _
        · exact alikhanovB_congr G α rfl hn_eq1.symm _ _ _ _ _ _ _ _
      rw [hD_first]
      linarith

/-- Corollary of `stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff`:
$\frac{11}{20 \tau_n}\int_{t_{n-1}}^{t_n} (t_n - s) g'(s)\,\mathrm{d}s <
\mathcal{D}^{(k-n-1,k)} - \mathcal{D}^{(k-n,k)}$ for $1 \le n \le k - 1$ under **M1** and
$0 < \alpha < 1$. -/
theorem deriv_weighted_integral_lt_alikhanovKernel_diff {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    (11 / 20 : ℝ) * (1 / G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK)) *
        ∫ s in (G.timeLevel (n - 1)
            ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
          (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
            shiftedKernelDeriv G α k hk1 hkK s <
      alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
        alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
  have h := stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff hM1 hα0 hα1 k n hk1 hkK hn1 hnk
  have hB_pos := alikhanovB_pos G hα0 hα1 k n hk1 hkK hn1 hnk
  have hρ_pos := G.stepRatio_pos n hn1 (hnk.trans hkK)
  have hterm : 0 < (1 + G.stepRatio n hn1 (hnk.trans hkK)) *
      alikhanovB G α k n hk1 hkK hn1 hnk := by positivity
  linarith

/-- Kernel difference estimate (repaired Lemma 2.1(b)): for $1 \le n \le k - 1$ under **M1**
and $0 < \alpha < 1$,
$0 \le (1 + \rho_n)\mathbf{b}^{(k-n,k)} - \frac{\rho_n}{5\tau_n}\int_{t_{n-1}}^{t_n}
(t_n - s) g'(s)\,\mathrm{d}s < \mathcal{D}^{(k-n-1,k)} - \mathcal{D}^{(k-n,k)}$. -/
theorem lemma21_b {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    0 ≤ (1 + G.stepRatio n hn1 (hnk.trans hkK)) * alikhanovB G α k n hk1 hkK hn1 hnk -
        (G.stepRatio n hn1 (hnk.trans hkK) /
          (5 * G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK))) *
          ∫ s in (G.timeLevel (n - 1)
              ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
              shiftedKernelDeriv G α k hk1 hkK s ∧
      (1 + G.stepRatio n hn1 (hnk.trans hkK)) * alikhanovB G α k n hk1 hkK hn1 hnk -
        (G.stepRatio n hn1 (hnk.trans hkK) /
          (5 * G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK))) *
          ∫ s in (G.timeLevel (n - 1)
              ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)))..
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK)),
            (G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) - s) *
              shiftedKernelDeriv G α k hk1 hkK s <
        alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
          alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hn1K : n + 1 ≤ K := hnk.trans hkK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  let τn := G.localStep n hn1 hnK
  let τn1 := G.localStep (n + 1) (Nat.le_add_left 1 n) hn1K
  let ρn := G.stepRatio n hn1 hn1K
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτn1_pos := G.localStep_pos (n + 1) (Nat.le_add_left 1 n) hn1K
  have hρ_pos := G.stepRatio_pos n hn1 hn1K
  have hv'_cont := continuousOn_shiftedKernelDeriv G α k hk1 hkK (a := a) hbt
  let s0 : ℝ := a + τn / 5
  have hτ_eq : τn = b - a := G.localStep_def n hn1 hnK
  have hs0_lt : s0 < b := by
    simp only [s0]
    linarith [hτn_pos, hτ_eq]
  have hg'0_pos := shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hs0_lt.trans hbt)
  have hint_pos : 0 ≤ ∫ s in a..b, (s - s0) * (b - s) * shiftedKernelDeriv G α k hk1 hkK s := by
    have hmono : ∫ s in a..b, (s - s0) * (b - s) * shiftedKernelDeriv G α k hk1 hkK s0 ≤
        ∫ s in a..b, (s - s0) * (b - s) * shiftedKernelDeriv G α k hk1 hkK s := by
      refine intervalIntegral.integral_mono_on hab
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        ((hv'_cont.intervalIntegrable_of_Icc hab).continuousOn_mul
          (Continuous.continuousOn (by fun_prop))) ?_
      rintro s ⟨_, hsb⟩
      have hbs : 0 ≤ b - s := sub_nonneg.mpr hsb
      rcases le_total s s0 with hs_le | hs_ge
      · have hg' : shiftedKernelDeriv G α k hk1 hkK s ≤ shiftedKernelDeriv G α k hk1 hkK s0 :=
          (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
            (hsb.trans_lt hbt) (hs0_lt.trans hbt) hs_le
        have hprod_nonpos : (s - s0) * (b - s) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs_le) hbs
        nlinarith
      · have hg' : shiftedKernelDeriv G α k hk1 hkK s0 ≤ shiftedKernelDeriv G α k hk1 hkK s :=
          (shiftedKernelDeriv_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
            (hs0_lt.trans hbt) (hsb.trans_lt hbt) hs_ge
        have hprod_nonneg : 0 ≤ (s - s0) * (b - s) := mul_nonneg (sub_nonneg.mpr hs_ge) hbs
        nlinarith
    have hint_poly : ∫ s in a..b, (s - s0) * (b - s) = τn ^ 3 / 15 := by
      let P : ℝ → ℝ := fun s ↦
        -((s - a) ^ 3) / 3 + (3 * τn * (s - a) ^ 2) / 5 - (τn ^ 2 * (s - a)) / 5
      have hP : ∀ s ∈ uIcc a b, HasDerivAt P ((s - s0) * (b - s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x : ℝ ↦ -((x - a) ^ 3) / 3) (-(3 * (s - a) ^ 2) / 3) s := by
          simpa using (((hasDerivAt_id s).sub_const a).pow 3).neg.div_const 3
        have h2 : HasDerivAt (fun x : ℝ ↦ (3 * τn * (x - a) ^ 2) / 5)
            ((3 * τn * (2 * (s - a))) / 5) s := by
          simpa using ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (3 * τn)).div_const 5
        have h3 : HasDerivAt (fun x : ℝ ↦ (τn ^ 2 * (x - a)) / 5) ((τn ^ 2 * 1) / 5) s := by
          simpa using (((hasDerivAt_id s).sub_const a).const_mul (τn ^ 2)).div_const 5
        convert (h1.add h2).sub h3 using 1
        simp only [s0]
        rw [hτ_eq]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      simp only [P, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, neg_zero, add_zero, sub_zero]
      rw [← hτ_eq]
      ring
    rw [intervalIntegral.integral_mul_const, hint_poly] at hmono
    exact le_trans (by positivity) hmono
  have h_eq : (1 + ρn) * alikhanovB G α k n hk1 hkK hn1 hnk -
      (ρn / (5 * τn)) * ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s =
      (ρn / τn ^ 2) * ∫ s in a..b, (s - s0) * (b - s) * shiftedKernelDeriv G α k hk1 hkK s := by
    rw [alikhanovB_eq_integral_deriv G hα1 k n hk1 hkK hn1 hnk]
    have hcoeff1 : (1 + ρn) * (1 / (τn * (τn + τn1))) = ρn / τn ^ 2 := by
      simp only [ρn, τn, τn1, G.stepRatio_def]
      field_simp [hτn_pos.ne', hτn1_pos.ne', (add_pos hτn_pos hτn1_pos).ne']
      ring
    have hint1 : IntervalIntegrable
        (fun s ↦ (b - s) * (s - a) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
      ((hv'_cont.intervalIntegrable_of_Icc hab).continuousOn_mul
        (Continuous.continuousOn (by fun_prop)))
    have hint2 : IntervalIntegrable
        (fun s ↦ (b - s) * shiftedKernelDeriv G α k hk1 hkK s) volume a b :=
      ((hv'_cont.intervalIntegrable_of_Icc hab).continuousOn_mul
        (Continuous.continuousOn (by fun_prop)))
    rw [← mul_assoc, hcoeff1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [s0]
    rw [hτ_eq]
    field_simp [hτn_pos.ne']
    ring
  have h_nonneg : 0 ≤ (1 + ρn) * alikhanovB G α k n hk1 hkK hn1 hnk -
      (ρn / (5 * τn)) * ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s := by
    rw [h_eq]
    exact mul_nonneg (by positivity) hint_pos
  have hint_deriv_nonneg : 0 ≤ ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      mul_nonneg (sub_nonneg.mpr hs.2)
        (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hs.2.trans_lt hbt)).le
  have h_sub_nonneg : 0 ≤ (ρn / (5 * τn)) *
      ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s :=
    mul_nonneg (by positivity) hint_deriv_nonneg
  have h_extra_nonneg : 0 ≤ (11 / 20 : ℝ) * (1 / τn) *
      ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s :=
    mul_nonneg (by positivity) hint_deriv_nonneg
  have h_lt := stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff hM1 hα0 hα1 k n hk1 hkK hn1 hnk
  exact ⟨h_nonneg, by linarith⟩

/-- Fractional quadratic-correction bound: for $1 \le n \le k - 1$ under **M1** and
$0 < \alpha < 1$,
$\rho_n \mathbf{b}^{(k-n,k)} < \frac{\rho_n}{1 + \rho_n}
(\mathcal{D}^{(k-n-1,k)} - \mathcal{D}^{(k-n,k)})$. -/
theorem stepRatio_mul_alikhanovB_lt_frac_diff {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    G.stepRatio n hn1 (hnk.trans hkK) * alikhanovB G α k n hk1 hkK hn1 hnk <
      (G.stepRatio n hn1 (hnk.trans hkK) / (1 + G.stepRatio n hn1 (hnk.trans hkK))) *
        (alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
          alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk)) := by
  have h := stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff hM1 hα0 hα1 k n hk1 hkK hn1 hnk
  have hρ_pos := G.stepRatio_pos n hn1 (hnk.trans hkK)
  have h1ρ_pos : 0 < 1 + G.stepRatio n hn1 (hnk.trans hkK) := by linarith
  have hnK : n ≤ K := (Nat.le_of_succ_le hnk).trans hkK
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hint_nonneg : 0 ≤
      ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
        (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s :=
    intervalIntegral.integral_nonneg (G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)) fun s hs ↦
      mul_nonneg (sub_nonneg.mpr hs.2)
        (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK
          (hs.2.trans_lt (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hnk))).le
  have h_strict : (1 + G.stepRatio n hn1 (hnk.trans hkK)) * alikhanovB G α k n hk1 hkK hn1 hnk <
      alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk -
        alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) := by
    have hnonneg : 0 ≤ (11 / 20 : ℝ) * (1 / G.localStep n hn1 hnK) *
        ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
          (G.timeLevel n hnK - s) * shiftedKernelDeriv G α k hk1 hkK s := by positivity
    linarith
  have hmul := mul_lt_mul_of_pos_left h_strict (div_pos hρ_pos h1ρ_pos)
  have hlhs : (G.stepRatio n hn1 (hnk.trans hkK) / (1 + G.stepRatio n hn1 (hnk.trans hkK))) *
      ((1 + G.stepRatio n hn1 (hnk.trans hkK)) * alikhanovB G α k n hk1 hkK hn1 hnk) =
      G.stepRatio n hn1 (hnk.trans hkK) * alikhanovB G α k n hk1 hkK hn1 hnk := by
    field_simp [h1ρ_pos.ne']
  rwa [hlhs] at hmul

/-- Strict monotonicity of the discrete Alikhanov convolution kernels along each row:
$\mathcal{D}^{(k-n,k)} < \mathcal{D}^{(k-n-1,k)}$ for $1 \le n \le k - 1$ under **M1** and
$0 < \alpha < 1$. -/
theorem alikhanovKernel_strictMono_step {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) <
      alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk := by
  have h := (lemma21_b hM1 hα0 hα1 k n hk1 hkK hn1 hnk).2
  have h_nonneg := (lemma21_b hM1 hα0 hα1 k n hk1 hkK hn1 hnk).1
  linarith

/-- Non-strict monotonicity of the discrete Alikhanov convolution kernels along each row:
$\mathcal{D}^{(k-n,k)} \le \mathcal{D}^{(k-n-1,k)}$ for $1 \le n \le k - 1$ under **M1** and
$0 < \alpha < 1$. -/
theorem alikhanovKernel_mono_step {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    alikhanovKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) ≤
      alikhanovKernel G α k (n + 1) hk1 hkK (Nat.le_add_left 1 n) hnk :=
  (alikhanovKernel_strictMono_step hM1 hα0 hα1 k n hk1 hkK hn1 hnk).le

/-- Leading kernel dominance (Lemma 2.1(c), `\label{main_c}`): for $2 \le k \le K$ under **M1**
and $0 < \alpha < 1$,
$\mathcal{D}^{(1,k)} < \frac{1 - 2\theta}{1 - \theta}\mathcal{D}^{(0,k)}$. -/
theorem lemma21_c {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    alikhanovKernel G α k (k - 1) (by omega) hkK (by omega) (Nat.sub_le k 1) <
      ((1 - 2 * offsetParam α) / (1 - offsetParam α)) *
        alikhanovKernel G α k k (by omega) hkK (by omega) le_rfl := by
  have hk1 : 1 ≤ k := by omega
  have hkm1_1 : 1 ≤ k - 1 := by omega
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  have hkm1_lt : k - 1 < k := by omega
  have hg_eq := shiftedKernel_at_pred_eq G hα0 hα1 k hk1 hkK
  have hcoeff_pos : 0 < (1 - 2 * offsetParam α) / (1 - offsetParam α) :=
    div_pos (one_sub_two_mul_offsetParam_pos hα1) (one_sub_offsetParam_pos hα1)
  have hρ_pos := G.stepRatio_pos (k - 1) hkm1_1 (by omega)
  have hB1_pos := alikhanovB_pos G hα0 hα1 k (k - 1) hk1 hkK hkm1_1 (by omega)
  have hrhs_gt : shiftedKernel G α k hk1 hkK (G.timeLevel (k - 1) hkm1K) <
      ((1 - 2 * offsetParam α) / (1 - offsetParam α)) *
        alikhanovKernel G α k k hk1 hkK hk1 le_rfl := by
    rw [alikhanovKernel_diag G α k hk2 hkK, mul_add, ← hg_eq]
    have hpos : 0 < ((1 - 2 * offsetParam α) / (1 - offsetParam α)) *
        (G.stepRatio (k - 1) (by omega) (by omega) *
          alikhanovB G α k (k - 1) hk1 hkK (by omega) (by omega)) := by positivity
    linarith
  have hA_sub := alikhanovA_eq_sub_integral_deriv G hα1 k (k - 1) hk1 hkK hkm1_1 hkm1_lt
  have hint_gt := integral_sub_left_mul_deriv_gt G hα0 hα1 k (k - 1) hk1 hkK hkm1_1 hkm1_lt
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · rw [alikhanovKernel_first G α 2 le_rfl hkK]
    have hg'_pos := shiftedKernelDeriv_pos G hα0 hα1 2 hk1 hkK
      (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (n := 0) (by omega))
    have hτ1_pos := G.localStep_pos 1 le_rfl (by omega)
    have hpos : 0 < (1 / 2 : ℝ) * G.localStep 1 le_rfl (by omega) *
        shiftedKernelDeriv G α 2 hk1 hkK (G.timeLevel 0 (by omega)) := by positivity
    have hA_lt_g : alikhanovA G α 2 1 hk1 hkK le_rfl (by omega) <
        shiftedKernel G α 2 hk1 hkK (G.timeLevel 1 (by omega)) := by
      rw [hA_sub]
      linarith
    linarith
  · have hkm1_ge2 : 2 ≤ k - 1 := by omega
    rw [alikhanovKernel_mid G α k (k - 1) hkK hkm1_ge2 (by omega)]
    have hprev := stepRatio_mul_alikhanovB_le_nine_fortieths hM1 hα0 hα1 k (k - 2)
      hk1 hkK (by omega) (by omega)
    have hτ_congr : G.localStep ((k - 2) + 1) (Nat.le_add_left 1 (k - 2)) (by omega) =
        G.localStep (k - 1) hkm1_1 hkm1K := by
      simp only [NonuniformTimeGrid.localStep_def]
      exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
        (G.timeLevel_congr (by omega) _ _)
    have hR_congr : G.stepRatio ((k - 1) - 1) (by omega) (by omega) =
        G.stepRatio (k - 2) (by omega) (by omega) := rfl
    have hB2_congr : alikhanovB G α k ((k - 1) - 1) (by omega) hkK (by omega) (by omega) =
        alikhanovB G α k (k - 2) hk1 hkK (by omega) (by omega) :=
      alikhanovB_congr G α rfl (by omega) _ _ _ _ _ _ _ _
    have hB1_congr : alikhanovB G α k (k - 1) (by omega) hkK (by omega) (by omega) =
        alikhanovB G α k (k - 1) hk1 hkK hkm1_1 (by omega) :=
      alikhanovB_congr G α rfl rfl _ _ _ _ _ _ _ _
    have hA_congr : alikhanovA G α k (k - 1) (by omega) hkK (by omega) (by omega) =
        alikhanovA G α k (k - 1) hk1 hkK hkm1_1 (Nat.sub_le k 1) :=
      alikhanovA_congr G α rfl rfl _ _ _ _ _ _ _ _
    have ht_congr : G.timeLevel ((k - 1) - 1) ((Nat.sub_le (k - 1) 1).trans hkm1K) =
        G.timeLevel (k - 2) ((Nat.sub_le k 2).trans hkK) :=
      G.timeLevel_congr (by omega) _ _
    rw [hR_congr, hB2_congr, hB1_congr, hA_congr, hA_sub, ht_congr]
    rw [hτ_congr] at hprev
    rw [ht_congr] at hint_gt
    have hτ_pos := G.localStep_pos (k - 1) hkm1_1 hkm1K
    have hg'_pos := shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK
      (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (n := k - 2) (by omega))
    have hpos : 0 < G.localStep (k - 1) hkm1_1 hkm1K *
        shiftedKernelDeriv G α k hk1 hkK (G.timeLevel (k - 2) ((Nat.sub_le k 2).trans hkK)) :=
      mul_pos hτ_pos hg'_pos
    linarith

/-- Sharpness counterexample for Erratum 3 (repaired Lemma 2.1(b)): on `benchmarkGradedGrid`
($T = 1, K = 8, \gamma = 4$, which satisfies **M1** with $\rho_1 = 1/15$), the unscaled
difference $(1 + \rho_1)\mathbf{b}^{(1,2)} - \frac{1}{5\tau_1} \int_{t_0}^{t_1}
(t_1 - s) g'(s)\,\mathrm{d}s$ without the factor $\rho_1$ is strictly negative at $k = 2$,
$n = 1$, and $\alpha = 1/2$. -/
theorem lemma21_b_counterexample :
    MeshStepRatioBound benchmarkGradedGrid ∧
      (1 + benchmarkGradedGrid.stepRatio 1 le_rfl (by decide)) *
          alikhanovB benchmarkGradedGrid (1 / 2) 2 1 (by decide) (by decide) le_rfl (by decide) -
        (1 / (5 * benchmarkGradedGrid.localStep 1 le_rfl (by decide))) *
          ∫ s in (benchmarkGradedGrid.timeLevel 0 (by decide))..
            (benchmarkGradedGrid.timeLevel 1 (by decide)),
            (benchmarkGradedGrid.timeLevel 1 (by decide) - s) *
              shiftedKernelDeriv benchmarkGradedGrid (1 / 2) 2 (by decide) (by decide) s < 0 := by
  refine ⟨benchmarkGradedGrid_satisfies_M1, ?_⟩
  let G := benchmarkGradedGrid
  let a := G.timeLevel 0 (by decide)
  let b := G.timeLevel 1 (by decide)
  let τ1 := G.localStep 1 le_rfl (by decide)
  let τ2 := G.localStep 2 (by decide) (by decide)
  let ρ1 := G.stepRatio 1 le_rfl (by decide)
  let I : ℝ := ∫ s in a..b, (b - s) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s
  have hab : a ≤ b := G.timeLevel_mono (by decide) (by decide) (by decide)
  have hlt : a < b := G.timeLevel_strictMono (by decide) (by decide) (by decide)
  have hbt := timeLevel_lt_shiftedTimeLevel G (by norm_num : (1 / 2 : ℝ) < 1)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 8) (by decide : 1 < 2)
  have hτ1_pos := G.localStep_pos 1 le_rfl (by decide)
  have hτ2_pos := G.localStep_pos 2 (by decide) (by decide)
  have hρ1_pos := G.stepRatio_pos 1 le_rfl (by decide)
  have hv'_cont := continuousOn_shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) (a := a) hbt
  have hint_pos : 0 < I := by
    have hf_cont : ContinuousOn
        (fun s ↦ (b - s) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s) (Icc a b) :=
      (Continuous.continuousOn (by fun_prop)).mul hv'_cont
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf_cont.intervalIntegrable_of_Icc hab)
      (by rintro s ⟨_, hsb⟩
          exact mul_pos (sub_pos.mpr hsb)
            (shiftedKernelDeriv_pos G (by norm_num) (by norm_num) 2 (by decide) (by decide)
              (hsb.le.trans_lt hbt)))
      hlt
  have hB_le : (1 + ρ1) *
      alikhanovB G (1 / 2) 2 1 (by decide) (by decide) le_rfl (by decide) ≤
      (ρ1 / τ1) * I := by
    rw [alikhanovB_eq_integral_deriv G (by norm_num) 2 1 (by decide) (by decide) le_rfl (by decide)]
    have hcoeff : (1 + ρ1) * (1 / (τ1 * (τ1 + τ2))) = ρ1 / τ1 ^ 2 := by
      simp only [ρ1, τ1, τ2, G.stepRatio_def]
      field_simp [hτ1_pos.ne', hτ2_pos.ne', (add_pos hτ1_pos hτ2_pos).ne']
      ring
    have hmono : (∫ s in a..b,
        (b - s) * (s - a) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s) ≤
        τ1 * I := by
      simp only [I]
      rw [← intervalIntegral.integral_const_mul]
      have hint_lhs : IntervalIntegrable
          (fun s ↦ (b - s) * (s - a) *
            shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s) volume a b :=
        (hv'_cont.intervalIntegrable_of_Icc hab).continuousOn_mul
          (Continuous.continuousOn (by fun_prop))
      have hint_rhs : IntervalIntegrable
          (fun s ↦ τ1 * ((b - s) *
            shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s)) volume a b :=
        ((hv'_cont.intervalIntegrable_of_Icc hab).continuousOn_mul
          (Continuous.continuousOn (by fun_prop))).const_mul τ1
      refine intervalIntegral.integral_mono_on hab hint_lhs hint_rhs ?_
      rintro s ⟨_, hsb⟩
      have h1 : s - a ≤ τ1 := by linarith [G.localStep_def 1 le_rfl (by decide)]
      have h2 : 0 ≤ (b - s) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s :=
        mul_nonneg (sub_nonneg.mpr hsb)
          (shiftedKernelDeriv_pos G (by norm_num) (by norm_num) 2 (by decide) (by decide)
            (hsb.trans_lt hbt)).le
      calc (b - s) * (s - a) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s
          = (s - a) * ((b - s) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s) := by
            ring
        _ ≤ τ1 * ((b - s) * shiftedKernelDeriv G (1 / 2) 2 (by decide) (by decide) s) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
    rw [← mul_assoc, hcoeff]
    have h1 := mul_le_mul_of_nonneg_left hmono (div_nonneg hρ1_pos.le (sq_nonneg τ1))
    have h2 : (ρ1 / τ1 ^ 2) * (τ1 * I) = (ρ1 / τ1) * I := by
      field_simp [hτ1_pos.ne']
    exact h1.trans_eq h2
  have hρ1_eq : ρ1 = 1 / 15 := by
    simp only [ρ1, G, NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def,
      benchmarkGradedGrid_def, gradedTimeGrid_timeLevel]
    norm_num
  have hdiff_neg : (ρ1 / τ1) * I - (1 / (5 * τ1)) * I < 0 := by
    have h_eq : (ρ1 / τ1) * I - (1 / (5 * τ1)) * I = (-2 / (15 * τ1)) * I := by
      rw [hρ1_eq]
      ring
    rw [h_eq]
    have hneg : -2 / (15 * τ1) < 0 := by
      rw [neg_div]
      exact neg_lt_zero.mpr (by positivity)
    exact mul_neg_of_neg_of_pos hneg hint_pos
  change (1 + ρ1) * alikhanovB G (1 / 2) 2 1 (by decide) (by decide) le_rfl (by decide) -
      (1 / (5 * τ1)) * I < 0
  linarith

end Lemma21

end

end Papers.arxiv_2605_01305

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.PlanarGeometry
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deterministic Asymptotic and Tail-Series Bounds for Seed Propagation

This module formalizes the deterministic asymptotic estimates, seed separation bounds,
forbidden-cone inclusion, and propagation tail-series convergence in Section 2 of Early and
Volkov (`arXiv:2606.17792`):

- `Papers.«arxiv-2606.17792».destructionIntensityThreshold`: the critical spatial intensity
  threshold `g(r) = (log r)^(-(1/2 - δ))` (`\eqref{gdef}`).
- `Papers.«arxiv-2606.17792».seedCenter`, `Papers.«arxiv-2606.17792».seedRadius`, and
  `Papers.«arxiv-2606.17792».seedOuterRadius`: the centres `w_n = (n log² n, 0)`, radii
  `R_n = log^{1-δ} n`, and outer radii `u_n = n log² n + R_n` of the `n`-th seed.
- `Papers.«arxiv-2606.17792».exists_seed_disjoint_and_gap`: pairwise disjointness of seeds and
  super-quadratic gap growth relative to `R_n²` (Lemma 2.3, `\label{lemind}`).
- `Papers.«arxiv-2606.17792».eventually_seed_sector_prob_ge`: analytic lower bound
  `(1 - e^{-g(u_n)/5})^{⌊13 R_n⌋} ≥ 1/n` (Lemma 2.5, `\label{lem1}`).
- `Papers.«arxiv-2606.17792».eventually_prev_seed_in_forbidden_cone_coords`: containment of
  earlier seeds `B_{R_k}(w_k)` (`k < n`) inside the forbidden cone `F_ν(w_n)` for `0 < ν < δ`
  (Theorem 2.1, `\label{th1}`).
- `Papers.«arxiv-2606.17792».propExponent` and
  `Papers.«arxiv-2606.17792».tendsto_propTailSeries_zero`: convergence to `0` of the
  annular-propagation tail series `S_n` (Lemma 2.8, `\label{lem3}`).

## Source correspondence

- `article.tex`:
  - Equation `\eqref{gdef}`: `Papers.«arxiv-2606.17792».destructionIntensityThreshold`.
  - Seed parameters (`Definition 2.2`): `Papers.«arxiv-2606.17792».seedCenter`,
    `Papers.«arxiv-2606.17792».seedRadius`, `Papers.«arxiv-2606.17792».seedOuterRadius`.
  - Lemma 2.3 (`\label{lemind}`): `Papers.«arxiv-2606.17792».exists_seed_disjoint_and_gap`.
  - Lemma 2.5 (`\label{lem1}`): `Papers.«arxiv-2606.17792».eventually_seed_sector_prob_ge`.
  - Theorem 2.1 (`\label{th1}`, forbidden-cone containment):
    `Papers.«arxiv-2606.17792».eventually_prev_seed_in_forbidden_cone_coords`.
  - Lemma 2.8 (`\label{lem3}`): `Papers.«arxiv-2606.17792».propExponent`,
    `Papers.«arxiv-2606.17792».tendsto_propTailSeries_zero`.
-/

public section

noncomputable section

open Asymptotics Filter Function Set Topology
open scoped Real

namespace Papers.arxiv_2606_17792

/-! ### Critical intensity threshold `g(r)` -/

/-- The critical spatial intensity threshold `g(r) = (log r)^(-(1/2 - δ))` for `r > 1`. -/
def destructionIntensityThreshold (δ r : ℝ) : ℝ :=
  (Real.log r) ^ (-(1 / 2 - δ))

/-- Defining equation for `destructionIntensityThreshold`. -/
theorem destructionIntensityThreshold_def (δ r : ℝ) :
    destructionIntensityThreshold δ r = (Real.log r) ^ (-(1 / 2 - δ)) := by
  simp only [destructionIntensityThreshold]

/-- `destructionIntensityThreshold δ r` is strictly positive for `r > 1`. -/
theorem destructionIntensityThreshold_pos {δ r : ℝ} (hr : 1 < r) :
    0 < destructionIntensityThreshold δ r := by
  rw [destructionIntensityThreshold_def]
  exact Real.rpow_pos_of_pos (Real.log_pos hr) _

/-- For `δ < 1 / 2`, `destructionIntensityThreshold δ` is antitone on `(1, ∞)`. -/
theorem destructionIntensityThreshold_anti {δ : ℝ} (hδ : δ < 1 / 2) :
    AntitoneOn (destructionIntensityThreshold δ) (Set.Ioi 1) := by
  intro a ha b hb hab
  simp only [destructionIntensityThreshold_def]
  exact Real.rpow_le_rpow_of_nonpos (Real.log_pos ha)
    (Real.log_le_log (zero_lt_one.trans ha) hab) (by linarith)

/-! ### Seed centres and radii (`Definition 2.2`) -/

/-- The centre `w_n = (n log² n, 0)` of the `n`-th seed in `EuclideanSpace ℝ (Fin 2)`. -/
def seedCenter (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) • unitVec 0

/-- Defining equation for `seedCenter`. -/
theorem seedCenter_def (n : ℕ) :
    seedCenter n = ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) • unitVec 0 := by
  simp only [seedCenter]

/-- First coordinate of `seedCenter n`. -/
@[simp]
theorem seedCenter_apply_zero (n : ℕ) :
    seedCenter n 0 = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  simp [seedCenter]

/-- Second coordinate of `seedCenter n`. -/
@[simp]
theorem seedCenter_apply_one (n : ℕ) : seedCenter n 1 = 0 := by
  simp [seedCenter]

/-- The radius `R_n = (log n)^(1 - δ)` of the `n`-th seed. -/
def seedRadius (δ : ℝ) (n : ℕ) : ℝ :=
  (Real.log (n : ℝ)) ^ (1 - δ)

/-- Defining equation for `seedRadius`. -/
theorem seedRadius_def (δ : ℝ) (n : ℕ) :
    seedRadius δ n = (Real.log (n : ℝ)) ^ (1 - δ) := by
  simp only [seedRadius]

/-- The outer radial extent `u_n = n log² n + R_n` of the `n`-th seed from the origin. -/
def seedOuterRadius (δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + seedRadius δ n

/-- Defining equation for `seedOuterRadius`. -/
theorem seedOuterRadius_def (δ : ℝ) (n : ℕ) :
    seedOuterRadius δ n = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + seedRadius δ n := by
  simp only [seedOuterRadius]

/-- `seedRadius δ n` is strictly positive for `n ≥ 2`. -/
theorem seedRadius_pos {δ : ℝ} {n : ℕ} (hn : 2 ≤ n) : 0 < seedRadius δ n := by
  rw [seedRadius_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact Real.rpow_pos_of_pos (Real.log_pos hn1) _

/-- When `δ ≤ 1`, `seedRadius δ n` is monotone in `n ≥ 2`. -/
theorem seedRadius_mono {δ : ℝ} (hδ : δ ≤ 1) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    seedRadius δ m ≤ seedRadius δ n := by
  simp only [seedRadius_def]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact Real.rpow_le_rpow (Real.log_pos hm1).le
    (Real.log_le_log (zero_lt_one.trans hm1) hmn') (by linarith)

/-- `seedCenter n 0` is monotone in `n ≥ 1`. -/
theorem seedCenter_zero_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    seedCenter m 0 ≤ seedCenter n 0 := by
  simp only [seedCenter_apply_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hmn'
  exact mul_le_mul hmn' (sq_le_sq' (by linarith) hlog_le) (sq_nonneg _)
    (hm_pos.le.trans hmn')

/-- Consecutive seed centres satisfy `(n + 1) log²(n + 1) - n log² n ≥ log²(n + 1)` for `n ≥ 1`. -/
theorem seedCenter_zero_step_ge {n : ℕ} (hn : 1 ≤ n) :
    (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ seedCenter (n + 1) 0 - seedCenter n 0 := by
  simp only [seedCenter_apply_zero, Nat.cast_add, Nat.cast_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn_pos (by linarith)
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 :=
    sq_le_sq' (by linarith) hlog_le
  nlinarith

/-- Euclidean distance between two seed centres equals the difference of their first coordinates. -/
theorem dist_seedCenter (m n : ℕ) :
    dist (seedCenter m) (seedCenter n) = |seedCenter m 0 - seedCenter n 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Every point in the `n`-th seed lies within Euclidean norm `seedOuterRadius δ n`. -/
theorem norm_le_seedOuterRadius_of_mem_closedBall {δ : ℝ} {n : ℕ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.closedBall (seedCenter n) (seedRadius δ n)) :
    ‖z‖ ≤ seedOuterRadius δ n := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hnorm_w : ‖seedCenter n‖ = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    rw [seedCenter_def, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))]
  calc
    ‖z‖ = ‖(z - seedCenter n) + seedCenter n‖ := by simp
    _ ≤ ‖z - seedCenter n‖ + ‖seedCenter n‖ := norm_add_le _ _
    _ ≤ seedRadius δ n + (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by linarith
    _ = seedOuterRadius δ n := by rw [seedOuterRadius_def, add_comm]

/-! ### Private analytic helpers -/

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [← inv_inv (10 / 9 : ℝ), inv_div]
    rw [show (1 / 10 : ℝ) = -(-1 / 10) by norm_num, Real.exp_neg]
    exact inv_anti₀ (by norm_num) h1
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hpow : Real.exp 1 = (Real.exp (1 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc
      (Real.exp (1 / 10 : ℝ)) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 10
      _ ≤ 3 := by norm_num
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (hexp1.trans hn3)

private lemma seedRadius_le_log {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 3 ≤ n) :
    seedRadius δ n ≤ Real.log (n : ℝ) := by
  rw [seedRadius_def]
  calc
    (Real.log (n : ℝ)) ^ (1 - δ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_log_of_three_le hn) (by linarith)
    _ = Real.log (n : ℝ) := Real.rpow_one _

private lemma one_le_seedRadius {δ : ℝ} (hδ : δ ≤ 1) {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ seedRadius δ n := by
  rw [seedRadius_def]
  exact Real.one_le_rpow (one_le_log_of_three_le hn) (by linarith)

private lemma seedOuterRadius_le_pow_four {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 3 ≤ n) :
    seedOuterRadius δ n ≤ (n : ℝ) ^ 4 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self (by positivity)
  have hR_le : seedRadius δ n ≤ (n : ℝ) := (seedRadius_le_log hδ hn).trans hlog_le
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  rw [seedOuterRadius_def]
  have h1 : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlog_le) (by positivity)
  have h2 : (n : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hpow4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith [sq_nonneg (n : ℝ)]
  linarith

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h1 : 1 ≤ Real.exp x * (1 - x / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 1 - x / 2)]
  have h2 : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos x)]
    exact h1
  linarith

private lemma exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have hsum : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg hx.le (k + 1))
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
  exact hsum

private lemma tendsto_log_rpow_mul_exp_neg_rpow_zero
    {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ a * Real.exp (-c * (Real.log (n : ℝ)) ^ b))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (a / b) * Real.exp (-c * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / b) c hc
  have hy : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_log_natCast_atTop
  refine (hlim.comp hy).congr' ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hn.le, mul_div_cancel₀ _ hb.ne']

/-! ### Seed disjointness and gap growth (`Lemma 2.3`) -/

/-- For every `δ > 0`, sufficiently large seeds are pairwise disjoint and consecutive seed
distances dominate `R_n²`. -/
theorem exists_seed_disjoint_and_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      (∀ n ≥ N₀, 2 * (seedRadius δ (n + 1)) ^ 2 ≤ seedCenter (n + 1) 0 - seedCenter n 0) ∧
      Pairwise (Disjoint on fun m : ℕ ↦
        Metric.closedBall (seedCenter (m + N₀)) (seedRadius δ (m + N₀))) ∧
      Tendsto (fun n : ℕ ↦
        (seedCenter (n + 1) 0 - seedCenter n 0 - seedRadius δ n - seedRadius δ (n + 1)) /
          (seedRadius δ n) ^ 2) atTop atTop := by
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_natCast_atTop.comp (tendsto_add_atTop_nat 1)
  have hpow_neg :
      Tendsto (fun n : ℕ ↦ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ (-2 * δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * δ)).comp hlog1).const_mul 2
  have hev_step : ∀ᶠ n : ℕ in atTop,
      2 * (seedRadius δ (n + 1)) ^ 2 ≤ seedCenter (n + 1) 0 - seedCenter n 0 ∧
        seedRadius δ n + seedRadius δ (n + 1) < seedCenter (n + 1) 0 - seedCenter n 0 := by
    filter_upwards [eventually_ge_atTop 3, hlog1.eventually_ge_atTop 4,
      hpow_neg.eventually_le_const zero_lt_one] with n hn3 hL4 hsmall
    have hn1 : 1 ≤ n := by omega
    have hstep := seedCenter_zero_step_ge hn1
    have hL_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith
    have hR1 : seedRadius δ (n + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      seedRadius_le_log hδ (by omega)
    have hR0 : seedRadius δ n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      (seedRadius_le_log hδ hn3).trans
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega)))
    have hsq_R : 2 * (seedRadius δ (n + 1)) ^ 2 ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [seedRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      have hexp : (1 - δ) * (2 : ℕ) = 2 + (-2 * δ) := by push_cast; ring
      rw [hexp, Real.rpow_add hL_pos, Real.rpow_two]
      have hmul : 2 * ((Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
          (Real.log ((n + 1 : ℕ) : ℝ)) ^ (-2 * δ)) =
          (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
            (2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ (-2 * δ)) := by ring
      rw [hmul]
      nlinarith [sq_nonneg (Real.log ((n + 1 : ℕ) : ℝ))]
    refine ⟨hsq_R.trans hstep, ?_⟩
    nlinarith
  rw [eventually_atTop] at hev_step
  obtain ⟨M, hM⟩ := hev_step
  refine ⟨max M 3, le_max_right M 3, fun n hn ↦ (hM n ((le_max_left M 3).trans hn)).1, ?_, ?_⟩
  · set N₀ := max M 3
    have hN₀_ge3 : 3 ≤ N₀ := le_max_right M 3
    have hN₀_geM : M ≤ N₀ := le_max_left M 3
    have hdisj_lt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
        Disjoint (Metric.closedBall (seedCenter (m₁ + N₀)) (seedRadius δ (m₁ + N₀)))
          (Metric.closedBall (seedCenter (m₂ + N₀)) (seedRadius δ (m₂ + N₀))) := by
      intro m₁ m₂ hm
      set a := m₁ + N₀
      set b := m₂ + N₀
      have haN : N₀ ≤ a := Nat.le_add_left N₀ m₁
      have hab : a + 1 ≤ b := by omega
      have hgap_ab : seedRadius δ a + seedRadius δ b < seedCenter b 0 - seedCenter a 0 := by
        by_cases hδ1 : δ ≤ 1
        · have hb1 : 1 ≤ b := by omega
          have hsub_gap := (hM (b - 1) (by omega)).2
          have hb_eq : b - 1 + 1 = b := by omega
          rw [hb_eq] at hsub_gap
          have hR_le : seedRadius δ a ≤ seedRadius δ (b - 1) :=
            seedRadius_mono hδ1 (by omega) (by omega)
          have hC_le : seedCenter a 0 ≤ seedCenter (b - 1) 0 :=
            seedCenter_zero_mono (by omega) (by omega)
          linarith
        · have hsub_gap := (hM a (by omega)).2
          have ha1_pos : (1 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a + 1)
          have hb_ge : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
          have hR_le : seedRadius δ b ≤ seedRadius δ (a + 1) := by
            simp only [seedRadius_def]
            exact Real.rpow_le_rpow_of_nonpos (Real.log_pos ha1_pos)
              (Real.log_le_log (zero_lt_one.trans ha1_pos) hb_ge) (by linarith)
          have hC_le : seedCenter (a + 1) 0 ≤ seedCenter b 0 :=
            seedCenter_zero_mono (by omega) hab
          linarith
      rw [Set.disjoint_left]
      intro z hza hzb
      rw [Metric.mem_closedBall, dist_eq_norm] at hza hzb
      have hdist_ab :
          dist (seedCenter a) (seedCenter b) ≤ ‖z - seedCenter a‖ + ‖z - seedCenter b‖ := by
        rw [dist_eq_norm, norm_sub_rev]
        calc
          ‖seedCenter b - seedCenter a‖ = ‖(z - seedCenter a) - (z - seedCenter b)‖ := by
            congr 1; abel
          _ ≤ ‖z - seedCenter a‖ + ‖z - seedCenter b‖ := norm_sub_le _ _
      rw [dist_seedCenter, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (seedCenter_zero_mono (by omega) (by omega)))] at hdist_ab
      linarith
    intro m₁ m₂ hne
    rcases lt_or_gt_of_ne hne with hm | hm
    · exact hdisj_lt hm
    · exact (hdisj_lt hm).symm
  · have hmain : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (2 * δ)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : 0 < 2 * δ)).comp
        tendsto_log_natCast_atTop).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hmain
    filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast_atTop.eventually_ge_atTop 6] with
      n hn3 hL6
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hn_le_sq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn3' : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
      push_cast; nlinarith
    have hL1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc
        Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hn_le_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hL_le_L1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
    have hstep := seedCenter_zero_step_ge (by omega : 1 ≤ n)
    have hR0 := seedRadius_le_log hδ hn3
    have hR1 := seedRadius_le_log hδ (by omega : 3 ≤ n + 1)
    have hnum : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        seedCenter (n + 1) 0 - seedCenter n 0 - seedRadius δ n - seedRadius δ (n + 1) := by
      nlinarith
    have hden_eq : (seedRadius δ n) ^ 2 = (Real.log (n : ℝ)) ^ (2 - 2 * δ) := by
      rw [seedRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      congr 1; push_cast; ring
    have hden_pos : 0 < (Real.log (n : ℝ)) ^ (2 - 2 * δ) := Real.rpow_pos_of_pos hL_pos _
    calc
      (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (2 * δ) =
          ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ (2 - 2 * δ) := by
        rw [eq_div_iff hden_pos.ne', mul_assoc, ← Real.rpow_add hL_pos, ← Real.rpow_natCast]
        congr 2; push_cast; ring
      _ ≤ (seedCenter (n + 1) 0 - seedCenter n 0 - seedRadius δ n - seedRadius δ (n + 1)) /
            (seedRadius δ n) ^ 2 := by
        rw [hden_eq]
        exact div_le_div_of_nonneg_right hnum hden_pos.le

/-! ### Analytic sector-hit probability lower bound (`Lemma 2.5`) -/

/-- For `0 < δ < 1 / 2`, the Poisson annular-sector hit lower bound
`(1 - exp(-g(u_n) / 5))^{⌊13 R_n⌋} ≥ 1 / n` holds for all sufficiently large `n`. -/
theorem eventually_seed_sector_prob_ge {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) ≤
        (1 - Real.exp (-(1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n))) ^
          ⌊13 * seedRadius δ n⌋₊ := by
  set α := 1 / 2 - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hg_tendsto : Tendsto (fun n : ℕ ↦
      destructionIntensityThreshold δ (seedOuterRadius δ n)) atTop (𝓝 0) := by
    have hu_atTop : Tendsto (seedOuterRadius δ) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 3] with n hn3
      have hlog : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
      have hLsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hR : 0 ≤ seedRadius δ n := (seedRadius_pos (by omega)).le
      rw [seedOuterRadius_def]
      nlinarith
    exact ((tendsto_rpow_neg_atTop hα).comp (Real.tendsto_log_atTop.comp hu_atTop)).congr'
      (Eventually.of_forall fun n ↦ rfl)
  have hratio_tendsto : Tendsto (fun n : ℕ ↦
      13 * (Real.log (n : ℝ)) ^ (-δ) * Real.log 40 +
        13 * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ δ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 13 * (Real.log (n : ℝ)) ^ (-δ) * Real.log 40) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop hδ₀).comp tendsto_log_natCast_atTop).const_mul 13
      simpa using h0.mul_const (Real.log 40)
    have ht2 : Tendsto (fun n : ℕ ↦ 13 * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ δ))
        atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop hδ₀).tendsto_div_nhds_zero.comp tendsto_log_natCast_atTop
      simpa using h0.const_mul 13
    simpa using ht1.add ht2
  have hg_small_ev : ∀ᶠ n : ℕ in atTop,
      (1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n) ≤ 1 := by
    have h0 : Tendsto (fun n : ℕ ↦
        (1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n)) atTop (𝓝 0) := by
      simpa using hg_tendsto.const_mul (1 / 5 : ℝ)
    exact h0.eventually_le_const zero_lt_one
  filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast_atTop.eventually_ge_atTop 2,
    hg_small_ev, hratio_tendsto.eventually_le_const zero_lt_one] with n hn3 hL2 hg_small hratio1
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hLsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hR_pos : 0 < seedRadius δ n := seedRadius_pos (by omega)
  have hu_ge_n : (n : ℝ) ≤ seedOuterRadius δ n := by
    rw [seedOuterRadius_def]; nlinarith
  have hu_gt_one : 1 < seedOuterRadius δ n := hn1.trans_le hu_ge_n
  have hg_pos : 0 < destructionIntensityThreshold δ (seedOuterRadius δ n) :=
    destructionIntensityThreshold_pos hu_gt_one
  have hbase : destructionIntensityThreshold δ (seedOuterRadius δ n) / 10 ≤
      1 - Real.exp (-(1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n)) := by
    have h := one_sub_exp_neg_ge_half (by positivity) hg_small
    have hneg : -(1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n) =
        -((1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n)) := by ring
    rw [hneg]
    linarith
  have hpow_le : (destructionIntensityThreshold δ (seedOuterRadius δ n) / 10) ^
      ⌊13 * seedRadius δ n⌋₊ ≤
      (1 - Real.exp (-(1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n))) ^
        ⌊13 * seedRadius δ n⌋₊ :=
    pow_le_pow_left₀ (by positivity) hbase _
  refine le_trans ?_ hpow_le
  rw [← Real.exp_log (by positivity : 0 < 1 / (n : ℝ)),
    ← Real.exp_log (pow_pos (by positivity) _), Real.exp_le_exp, Real.log_pow,
    one_div, Real.log_inv]
  have hK_le : (⌊13 * seedRadius δ n⌋₊ : ℝ) ≤ 13 * seedRadius δ n :=
    Nat.floor_le (by positivity)
  have hu_le4 : seedOuterRadius δ n ≤ (n : ℝ) ^ 4 := seedOuterRadius_le_pow_four hδ₀ hn3
  have hinv_le :
      10 / destructionIntensityThreshold δ (seedOuterRadius δ n) ≤ 40 * Real.log (n : ℝ) := by
    rw [destructionIntensityThreshold_def, div_eq_mul_inv, ← Real.rpow_neg
      (Real.log_pos hu_gt_one).le, neg_neg]
    have hlog_u : Real.log (seedOuterRadius δ n) ≤ 4 * Real.log (n : ℝ) := by
      calc
        Real.log (seedOuterRadius δ n) ≤ Real.log ((n : ℝ) ^ 4) :=
          Real.log_le_log (zero_lt_one.trans hu_gt_one) hu_le4
        _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hrpow_le : (Real.log (seedOuterRadius δ n)) ^ α ≤ 4 * Real.log (n : ℝ) := by
      calc
        (Real.log (seedOuterRadius δ n)) ^ α ≤ (4 * Real.log (n : ℝ)) ^ α :=
          Real.rpow_le_rpow (Real.log_pos hu_gt_one).le hlog_u hα.le
        _ ≤ (4 * Real.log (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [α]; linarith)
        _ = 4 * Real.log (n : ℝ) := Real.rpow_one _
    linarith
  have hlog_inv : Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤
      Real.log 40 + Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤
          Real.log (40 * Real.log (n : ℝ)) := Real.log_le_log (by positivity) hinv_le
      _ = Real.log 40 + Real.log (Real.log (n : ℝ)) :=
          Real.log_mul (by norm_num) hL_pos.ne'
  have hlog_prod : (⌊13 * seedRadius δ n⌋₊ : ℝ) *
      Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤ Real.log (n : ℝ) := by
    have hlog_inv_nonneg :
        0 ≤ Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) :=
      Real.log_nonneg (by
        rw [le_div_iff₀ hg_pos]
        have h1 : destructionIntensityThreshold δ (seedOuterRadius δ n) ≤ 5 := by linarith
        linarith)
    calc
      (⌊13 * seedRadius δ n⌋₊ : ℝ) *
          Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤
          (13 * seedRadius δ n) * (Real.log 40 + Real.log (Real.log (n : ℝ))) :=
        mul_le_mul hK_le hlog_inv hlog_inv_nonneg (by positivity)
      _ = (13 * (Real.log (n : ℝ)) ^ (-δ) * Real.log 40 +
            13 * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ δ)) * Real.log (n : ℝ) := by
        rw [seedRadius_def, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
        have h1 : (Real.log (n : ℝ)) ^ (1 - δ) = (Real.log (n : ℝ)) ^ (-δ) * Real.log (n : ℝ) := by
          conv_lhs => rw [show 1 - δ = -δ + 1 by ring, Real.rpow_add hL_pos, Real.rpow_one]
        rw [h1]
        ring
      _ ≤ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hratio1 hL_pos.le
      _ = Real.log (n : ℝ) := one_mul _
  have hlog_flip : Real.log (destructionIntensityThreshold δ (seedOuterRadius δ n) / 10) =
      -Real.log (10 / destructionIntensityThreshold δ (seedOuterRadius δ n)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_flip]
  nlinarith

/-! ### Earlier seeds lie inside the forbidden cone (`Theorem 2.1`) -/

/-- For `0 < ν < δ < 1 / 2`, there exists `N₁ ≥ 3` such that for all `n ≥ N₁` and all `k` with
`N₁ ≤ k < n`, every point `z ∈ B_{R_k}(w_k)` satisfies the forbidden-cone coordinate inequality
`|z 1 - w_n 1| < |z 0 - w_n 0| ^ ((1 - ν) / 2)`. -/
theorem eventually_prev_seed_in_forbidden_cone_coords {δ ν : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hν₀ : 0 < ν) (hνδ : ν < δ) :
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧
      ∀ n ≥ N₁, ∀ k : ℕ, N₁ ≤ k → k < n →
        ∀ z ∈ Metric.closedBall (seedCenter k) (seedRadius δ k),
          |z 1 - seedCenter n 1| < |z 0 - seedCenter n 0| ^ ((1 - ν) / 2) := by
  have hratio_tendsto : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (δ - ν)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hνδ)).comp tendsto_log_natCast_atTop).const_mul_atTop
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hev : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧ 2 ≤ Real.log (n : ℝ) ∧
        1 < (1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (δ - ν) := by
    filter_upwards [eventually_ge_atTop 4, tendsto_log_natCast_atTop.eventually_ge_atTop 2,
      hratio_tendsto.eventually_gt_atTop 1] with n hn4 hL2 hr1
    exact ⟨hn4, hL2, hr1⟩
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max N₁ 3, le_max_right N₁ 3, fun n hn k hkN hkn z hz ↦ ?_⟩
  obtain ⟨hn4, hL2, hr1⟩ := hN₁ n ((le_max_left N₁ 3).trans hn)
  have hk3 : 3 ≤ k := (le_max_right N₁ 3).trans hkN
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hy_le : |z 1 - seedCenter n 1| ≤ seedRadius δ k := by
    have hcoord := (PiLp.norm_apply_le (z - seedCenter k) 1).trans hz
    simpa [Real.norm_eq_abs] using hcoord
  have hx_le : |z 0 - seedCenter k 0| ≤ seedRadius δ k := by
    have hcoord := (PiLp.norm_apply_le (z - seedCenter k) 0).trans hz
    simpa [Real.norm_eq_abs] using hcoord
  have hRk_le_Rn : seedRadius δ k ≤ seedRadius δ n :=
    seedRadius_mono (by linarith) (by omega) hkn.le
  have hRk_le_Rprev : seedRadius δ k ≤ seedRadius δ (n - 1) :=
    seedRadius_mono (by linarith) (by omega) (by omega)
  have hRprev_le_L : seedRadius δ (n - 1) ≤ Real.log (n : ℝ) :=
    (seedRadius_le_log hδ₀ (by omega)).trans
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
  have hstep := seedCenter_zero_step_ge (by omega : 1 ≤ n - 1)
  have hn_eq : n - 1 + 1 = n := by omega
  rw [hn_eq] at hstep
  have hCk_le : seedCenter k 0 ≤ seedCenter (n - 1) 0 :=
    seedCenter_zero_mono (by omega) (by omega)
  have hz0_le : z 0 ≤ seedCenter (n - 1) 0 + seedRadius δ (n - 1) := by
    have h1 : z 0 ≤ seedCenter k 0 + seedRadius δ k := by linarith [(abs_le.mp hx_le).2]
    linarith
  have hgap_x : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ |z 0 - seedCenter n 0| := by
    have hsub : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ seedCenter n 0 - z 0 := by nlinarith
    have hnonneg : 0 ≤ seedCenter n 0 - z 0 := by
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    exact hsub
  have hexp_pos : 0 < (1 - ν) / 2 := by linarith
  have hrpow_x : (1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (1 - ν) ≤
      |z 0 - seedCenter n 0| ^ ((1 - ν) / 2) := by
    calc
      (1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (1 - ν) =
          ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) ^ ((1 - ν) / 2) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul hL_pos.le]
        congr 2; push_cast; ring
      _ ≤ |z 0 - seedCenter n 0| ^ ((1 - ν) / 2) :=
        Real.rpow_le_rpow (mul_nonneg (by norm_num) (sq_nonneg _)) hgap_x hexp_pos.le
  have hRn_lt : seedRadius δ n < (1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (1 - ν) := by
    rw [seedRadius_def]
    have hsplit : (Real.log (n : ℝ)) ^ (1 - ν) =
        (Real.log (n : ℝ)) ^ (1 - δ) * (Real.log (n : ℝ)) ^ (δ - ν) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    rw [hsplit]
    have hRn_pos : 0 < (Real.log (n : ℝ)) ^ (1 - δ) := Real.rpow_pos_of_pos hL_pos _
    calc
      (Real.log (n : ℝ)) ^ (1 - δ) = (Real.log (n : ℝ)) ^ (1 - δ) * 1 := (mul_one _).symm
      _ < (Real.log (n : ℝ)) ^ (1 - δ) *
            ((1 / 2 : ℝ) ^ ((1 - ν) / 2) * (Real.log (n : ℝ)) ^ (δ - ν)) :=
        mul_lt_mul_of_pos_left hr1 hRn_pos
      _ = (1 / 2 : ℝ) ^ ((1 - ν) / 2) *
            ((Real.log (n : ℝ)) ^ (1 - δ) * (Real.log (n : ℝ)) ^ (δ - ν)) := by ring
  linarith

/-! ### Propagation exponent and tail series (`Lemma 2.8`) -/

/-- The propagation exponent `a(n, k) = √(R_n + k) · g(u_n + k)` from Lemma 2.8. -/
def propExponent (δ : ℝ) (n k : ℕ) : ℝ :=
  Real.sqrt (seedRadius δ n + (k : ℝ)) *
    destructionIntensityThreshold δ (seedOuterRadius δ n + (k : ℝ))

/-- Defining equation for `propExponent`. -/
theorem propExponent_def (δ : ℝ) (n k : ℕ) :
    propExponent δ n k =
      Real.sqrt (seedRadius δ n + (k : ℝ)) *
        destructionIntensityThreshold δ (seedOuterRadius δ n + (k : ℝ)) := by
  simp only [propExponent]

private def propTailTerm (δ : ℝ) (n k : ℕ) : ℝ :=
  Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
    Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))

private lemma propTailTerm_nonneg {δ : ℝ} {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    0 ≤ propTailTerm δ n k := by
  have hR : 0 ≤ seedRadius δ n := (seedRadius_pos (by omega)).le
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

private lemma propTailTerm_regime1_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 3 ≤ n) (hL2 : 2 ≤ Real.log (n : ℝ))
    {k : ℕ} (hk : k < ⌊Real.log (n : ℝ)⌋₊) :
    propTailTerm δ n k ≤
      Real.log (n : ℝ) * Real.exp (-((3 / 10 : ℝ) * 5 ^ (-(1 / 2 - δ))) *
        (Real.log (n : ℝ)) ^ (δ / 2)) := by
  set L := Real.log (n : ℝ)
  set α := 1 / 2 - δ
  have hL_pos : 0 < L := by linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hm_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hm_le : ((k + 1 : ℕ) : ℝ) ≤ L := (Nat.cast_le.mpr hk).trans (Nat.floor_le hL_pos.le)
  have hR_ge : 1 ≤ seedRadius δ n := one_le_seedRadius (by linarith) hn
  have hR_le : seedRadius δ n ≤ L := seedRadius_le_log hδ₀ hn
  have hsqrt_le : Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ L := by
    calc
      Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ Real.sqrt (L ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = L := Real.sqrt_sq hL_pos.le
  have hsqrt_ge : L ^ ((1 - δ) / 2) ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
    calc
      L ^ ((1 - δ) / 2) = Real.sqrt (seedRadius δ n) := by
        rw [Real.sqrt_eq_rpow, seedRadius_def, ← Real.rpow_mul hL_pos.le]
        congr 1; ring
      _ ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
  have hu_le5 : seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 5 := by
    have hu4 := seedOuterRadius_le_pow_four hδ₀ hn
    have hL_n : L ≤ (n : ℝ) := Real.log_le_self (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn_n4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      simpa using pow_le_pow_right₀ hn1 (by omega : 1 ≤ 4)
    have hn5 : (n : ℝ) ^ 5 = (n : ℝ) * (n : ℝ) ^ 4 := by ring
    nlinarith
  have hu_gt1 : 1 < seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) := by
    rw [seedOuterRadius_def]; have : Real.log (n : ℝ) = L := rfl; nlinarith
  have hg_ge : 5 ^ (-α) * L ^ (-α) ≤
      destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
    rw [destructionIntensityThreshold_def]
    have hlog_le : Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ 5 * L := by
      calc
        Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ Real.log ((n : ℝ) ^ 5) :=
          Real.log_le_log (zero_lt_one.trans hu_gt1) hu_le5
        _ = 5 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
    calc
      5 ^ (-α) * L ^ (-α) = (5 * L) ^ (-α) :=
        (Real.mul_rpow (by norm_num) hL_pos.le).symm
      _ ≤ (Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos hu_gt1) hlog_le (by linarith)
  have hexp_ge : 5 ^ (-α) * L ^ (δ / 2) ≤ propExponent δ n (k + 1) := by
    rw [propExponent_def]
    calc
      5 ^ (-α) * L ^ (δ / 2) = L ^ ((1 - δ) / 2) * (5 ^ (-α) * L ^ (-α)) := by
        have h1 : L ^ ((1 - δ) / 2) * L ^ (-α) = L ^ (δ / 2) := by
          rw [← Real.rpow_add hL_pos]; congr 1; dsimp [α]; ring
        calc
          5 ^ (-α) * L ^ (δ / 2) = 5 ^ (-α) * (L ^ ((1 - δ) / 2) * L ^ (-α)) := by rw [h1]
          _ = L ^ ((1 - δ) / 2) * (5 ^ (-α) * L ^ (-α)) := by ring
      _ ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) *
            destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul hsqrt_ge hg_ge (by positivity) (Real.sqrt_nonneg _)
  rw [propTailTerm, mul_comm]
  refine mul_le_mul hsqrt_le ?_ (Real.exp_pos _).le hL_pos.le
  rw [Real.exp_le_exp]
  nlinarith

private lemma propTailTerm_regime2_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 3 ≤ n) (hL2 : 2 ≤ Real.log (n : ℝ))
    {k : ℕ} (hk1 : ⌊Real.log (n : ℝ)⌋₊ ≤ k)
    (hk2 : k < ⌊(n : ℝ) * (Real.log (n : ℝ)) ^ 2⌋₊) :
    propTailTerm δ n k ≤
      (Real.sqrt 2 * (24 / ((3 / 20 : ℝ) * 4 ^ (-(1 / 2 - δ))) ^ 4)) *
        ((Real.log (n : ℝ)) ^ (4 * (1 / 2 - δ)) *
          Real.exp (-((3 / 20 : ℝ) * 4 ^ (-(1 / 2 - δ))) * (Real.log (n : ℝ)) ^ δ)) *
        (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set L := Real.log (n : ℝ)
  set α := 1 / 2 - δ
  set c₂ := (3 / 20 : ℝ) * 4 ^ (-α)
  have hL_pos : 0 < L := by linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hm_gt_L : L < ((k + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_of_floor_lt (Nat.lt_succ_of_le hk1)
    push_cast at hlt ⊢; exact hlt
  have hm_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * L ^ 2 :=
    (Nat.cast_le.mpr hk2).trans (Nat.floor_le (by positivity))
  have hm_pos : 0 < ((k + 1 : ℕ) : ℝ) := hL_pos.trans hm_gt_L
  have hR_le : seedRadius δ n ≤ L := seedRadius_le_log hδ₀ hn
  have hR1 : 1 ≤ seedRadius δ n := one_le_seedRadius (by linarith) hn
  have hsqrt_le : Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤
      Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_le4 : seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hL_n : L ≤ (n : ℝ) := Real.log_le_self (by positivity)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hLsq_n2 : L ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith) hL_n
    have hnL_le : (n : ℝ) * L ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hLsq_n2 (by positivity)
    have hpow4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    rw [seedOuterRadius_def]
    have hL_eq : Real.log (n : ℝ) = L := rfl
    nlinarith [sq_nonneg (n : ℝ)]
  have hu_gt1 : 1 < seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) := by
    rw [seedOuterRadius_def]
    have hL_eq : Real.log (n : ℝ) = L := rfl
    nlinarith
  have hg_ge : 4 ^ (-α) * L ^ (-α) ≤
      destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
    rw [destructionIntensityThreshold_def]
    have hlog_le : Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ 4 * L := by
      calc
        Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ Real.log ((n : ℝ) ^ 4) :=
          Real.log_le_log (zero_lt_one.trans hu_gt1) hu_le4
        _ = 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
    calc
      4 ^ (-α) * L ^ (-α) = (4 * L) ^ (-α) :=
        (Real.mul_rpow (by norm_num) hL_pos.le).symm
      _ ≤ (Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos hu_gt1) hlog_le (by linarith)
  have hexp_ge : 4 ^ (-α) * L ^ (-α) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ propExponent δ n (k + 1) := by
    rw [propExponent_def]
    calc
      4 ^ (-α) * L ^ (-α) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) * (4 ^ (-α) * L ^ (-α)) := by ring
      _ ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) *
            destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith)) hg_ge (by positivity) (Real.sqrt_nonneg _)
  set t := c₂ * L ^ (-α) * Real.sqrt ((k + 1 : ℕ) : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hexp_split : Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) ≤
      Real.exp (-c₂ * L ^ δ) * ((24 / c₂ ^ 4) * L ^ (4 * α) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h2t : -(3 / 10 : ℝ) * propExponent δ n (k + 1) ≤ -t + -t := by
      dsimp [t, c₂]; linarith
    have ht1 : c₂ * L ^ δ ≤ t := by
      dsimp [t]
      have hL_sqrt : L ^ (1 / 2 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow hL_pos.le hm_gt_L.le (by norm_num)
      calc
        c₂ * L ^ δ = c₂ * L ^ (-α) * L ^ (1 / 2 : ℝ) := by
          rw [mul_assoc c₂, ← Real.rpow_add hL_pos]; congr 1; congr 1; dsimp [α]; ring
        _ ≤ c₂ * L ^ (-α) * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hL_sqrt (by positivity)
    have ht4 : t ^ 4 = c₂ ^ 4 * L ^ (-4 * α) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [t]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (L ^ (-α)), ← Real.rpow_mul hL_pos.le]
      have hpow4 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 4 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hm_pos.le]
        norm_num
      rw [hpow4]
      congr 1; congr 1; congr 1; push_cast; ring
    have hexp_t2 : Real.exp (-t) ≤ (24 / c₂ ^ 4) * L ^ (4 * α) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      have hL_inv : (L ^ (-4 * α))⁻¹ = L ^ (4 * α) := by
        rw [← Real.rpow_neg hL_pos.le]; congr 1; ring
      calc
        Real.exp (-t) ≤ (Nat.factorial 4 : ℝ) / t ^ 4 := exp_neg_le_factorial_div ht_pos 4
        _ = (24 / c₂ ^ 4) * L ^ (4 * α) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [hfact, ht4, div_eq_mul_inv, mul_inv, mul_inv, hL_inv]
          ring
    calc
      Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) ≤ Real.exp (-t + -t) :=
        Real.exp_le_exp.mpr h2t
      _ = Real.exp (-t) * Real.exp (-t) := Real.exp_add _ _
      _ ≤ Real.exp (-c₂ * L ^ δ) * ((24 / c₂ ^ 4) * L ^ (4 * α) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hexp_t2 (Real.exp_pos _).le
          (Real.exp_pos _).le
  calc
    propTailTerm δ n k ≤
        (Real.exp (-c₂ * L ^ δ) * ((24 / c₂ ^ 4) * L ^ (4 * α) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) *
          (Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hexp_split hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt 2 * (24 / c₂ ^ 4)) * (L ^ (4 * α) * Real.exp (-c₂ * L ^ δ)) *
          (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
    _ = (Real.sqrt 2 * (24 / c₂ ^ 4)) * (L ^ (4 * α) * Real.exp (-c₂ * L ^ δ)) *
          (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos,
        ← Real.rpow_neg hm_pos.le]
      congr 1; push_cast; ring

private lemma propTailTerm_regime3_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {M_log : ℕ} (hM_log : ∀ m ≥ M_log, (Real.log (m : ℝ)) ^ (1 / 2 - δ) ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    {n : ℕ} (hn : max M_log 3 ≤ n) (hL2 : 2 ≤ Real.log (n : ℝ))
    {k : ℕ} (hk : ⌊(n : ℝ) * (Real.log (n : ℝ)) ^ 2⌋₊ ≤ k) :
    propTailTerm δ n k ≤
      (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / ((3 / 20 : ℝ) * 2 ^ (-(1 / 2 - δ))) ^ 10)) *
        Real.exp (-((3 / 20 : ℝ) * 2 ^ (-(1 / 2 - δ))) * (n : ℝ) ^ (1 / 4 : ℝ)) *
        (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  set L := Real.log (n : ℝ)
  set α := 1 / 2 - δ
  set c₃ := (3 / 20 : ℝ) * 2 ^ (-α)
  have hn3 : 3 ≤ n := (le_max_right M_log 3).trans hn
  have hL_pos : 0 < L := by linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hR1 : 1 ≤ seedRadius δ n := one_le_seedRadius (by linarith) hn3
  have hm_gt : (n : ℝ) * L ^ 2 < ((k + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_of_floor_lt (Nat.lt_succ_of_le hk)
    push_cast at hlt ⊢; exact hlt
  have hn_lt_m : (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have hLsq : 1 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hm_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hm_ge3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
    (Nat.cast_le.mpr hn3).trans hn_lt_m.le
  have hm_ge_M : M_log ≤ k + 1 := by
    have hMn : (M_log : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left M_log 3).trans hn)
    exact_mod_cast (hMn.trans hn_lt_m.le)
  have hR_le_m : seedRadius δ n ≤ ((k + 1 : ℕ) : ℝ) := by
    have hL_n : L ≤ (n : ℝ) := Real.log_le_self (by positivity)
    exact (seedRadius_le_log hδ₀ hn3).trans (hL_n.trans hn_lt_m.le)
  have hsqrt_le : Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤
      Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_le_m2 : seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [seedOuterRadius_def]
    have hL_eq : Real.log (n : ℝ) = L := rfl
    nlinarith
  have hu_gt1 : 1 < seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) := by
    rw [seedOuterRadius_def]
    have hL_eq : Real.log (n : ℝ) = L := rfl
    nlinarith
  have hlog_m_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hg_ge : 2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
    rw [destructionIntensityThreshold_def]
    have hlog_le : Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤
        2 * Real.log ((k + 1 : ℕ) : ℝ) := by
      calc
        Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤
            Real.log (((k + 1 : ℕ) : ℝ) ^ 2) :=
          Real.log_le_log (zero_lt_one.trans hu_gt1) hu_le_m2
        _ = 2 * Real.log ((k + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_m_rpow : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (Real.log ((k + 1 : ℕ) : ℝ)) ^ (-α) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hlog_m_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_m_pos _) (hM_log (k + 1) hm_ge_M)
    calc
      2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          2 ^ (-α) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ (-α) :=
        mul_le_mul_of_nonneg_left hlog_m_rpow (by positivity)
      _ = (2 * Real.log ((k + 1 : ℕ) : ℝ)) ^ (-α) :=
        (Real.mul_rpow (by norm_num) hlog_m_pos.le).symm
      _ ≤ (Real.log (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos hu_gt1) hlog_le (by linarith)
  have hexp_ge : 2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ propExponent δ n (k + 1) := by
    rw [propExponent_def]
    have hsqrt_ge : ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            (2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        have h1 : ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
            ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hm_pos]; congr 1; norm_num
        calc
          2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
              2 ^ (-α) * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [h1]
          _ = ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                (2 ^ (-α) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) *
            destructionIntensityThreshold δ (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul hsqrt_ge hg_ge (by positivity) (Real.sqrt_nonneg _)
  set t := c₃ * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hexp_split : Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) ≤
      Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
        (((Nat.factorial 10 : ℝ) / c₃ ^ 10) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹) := by
    have h2t : -(3 / 10 : ℝ) * propExponent δ n (k + 1) ≤ -t + -t := by
      dsimp [t, c₃]; linarith
    have hn_le_t : c₃ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ t :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn_lt_m.le (by norm_num))
        hc₃.le
    have ht10 : t ^ 10 = c₃ ^ 10 * ((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
      dsimp [t]
      rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)),
        ← Real.rpow_mul hm_pos.le]
      congr 1; congr 1; push_cast; norm_num
    have hexp_t2 : Real.exp (-t) ≤
        ((Nat.factorial 10 : ℝ) / c₃ ^ 10) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by
      calc
        Real.exp (-t) ≤ (Nat.factorial 10 : ℝ) / t ^ 10 := exp_neg_le_factorial_div ht_pos 10
        _ = ((Nat.factorial 10 : ℝ) / c₃ ^ 10) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by
          rw [ht10, div_eq_mul_inv, mul_inv]; ring
    calc
      Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) ≤ Real.exp (-t + -t) :=
        Real.exp_le_exp.mpr h2t
      _ = Real.exp (-t) * Real.exp (-t) := Real.exp_add _ _
      _ ≤ Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (((Nat.factorial 10 : ℝ) / c₃ ^ 10) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hexp_t2 (Real.exp_pos _).le
          (Real.exp_pos _).le
  calc
    propTailTerm δ n k ≤
        (Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
          (((Nat.factorial 10 : ℝ) / c₃ ^ 10) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹)) *
          (Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hexp_split hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
          Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
          (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹) := by ring
    _ = (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
          Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      congr 1
      rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_natCast,
        ← Real.rpow_neg hm_pos.le]
      congr 1; push_cast; norm_num

/-- The annular-propagation tail series `∑_{k ≥ 1} exp(-(3/10) a(n, k)) √(R_n + k)` converges to
`0` as `n → ∞` (`Lemma 2.8`, `\label{lem3}`). -/
theorem tendsto_propTailSeries_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      ∑' k : ℕ, Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
        Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  set α := 1 / 2 - δ
  set c₁ := (3 / 10 : ℝ) * 5 ^ (-α)
  set c₂ := (3 / 20 : ℝ) * 4 ^ (-α)
  set c₃ := (3 / 20 : ℝ) * 2 ^ (-α)
  have hα : 0 < α := by dsimp [α]; linarith
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hsum_32 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum_2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    simp
  have hlog_o : ∀ᶠ m : ℕ in atTop,
      (Real.log (m : ℝ)) ^ α ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop α (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound zero_lt_one, eventually_ge_atTop 3] with m hm hm3
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hm
  rw [eventually_atTop] at hlog_o
  obtain ⟨M_log, hM_log⟩ := hlog_o
  let B1 : ℕ → ℝ := fun n ↦
    (Real.log (n : ℝ)) ^ 2 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ (δ / 2))
  let B2 : ℕ → ℝ := fun n ↦
    (Real.sqrt 2 * (24 / c₂ ^ 4)) *
      ((Real.log (n : ℝ)) ^ (4 * α) * Real.exp (-c₂ * (Real.log (n : ℝ)) ^ δ)) *
      (∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  let B3 : ℕ → ℝ := fun n ↦
    (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
      Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
      (∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹)
  have hB1 : Tendsto B1 atTop (𝓝 0) := by
    have h0 := tendsto_log_rpow_mul_exp_neg_rpow_zero (a := 2) (half_pos hδ₀) hc₁
    simpa [B1] using h0
  have hB2 : Tendsto B2 atTop (𝓝 0) := by
    have h0 := (tendsto_log_rpow_mul_exp_neg_rpow_zero (a := 4 * α) hδ₀ hc₂).const_mul
      (Real.sqrt 2 * (24 / c₂ ^ 4))
    simpa [B2] using h0.mul_const (∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  have hB3 : Tendsto B3 atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp ((tendsto_const_nhds.neg_mul_atTop (by linarith : -c₃ < 0))
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop)))
    simpa [B3] using (h0.const_mul (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10))).mul_const
      (∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹)
  have hB : Tendsto (fun n ↦ B1 n + B2 n + B3 n) atTop (𝓝 0) := by
    simpa using (hB1.add hB2).add hB3
  change Tendsto (fun n ↦ ∑' k : ℕ, propTailTerm δ n k) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    exact tsum_nonneg (propTailTerm_nonneg hn3)
  · filter_upwards [eventually_ge_atTop (max M_log 3),
      tendsto_log_natCast_atTop.eventually_ge_atTop 2] with n hn hL2
    have hn3 : 3 ≤ n := (le_max_right M_log 3).trans hn
    set K₁ := ⌊Real.log (n : ℝ)⌋₊
    set K₂ := ⌊(n : ℝ) * (Real.log (n : ℝ)) ^ 2⌋₊
    have hK₁K₂ : K₁ ≤ K₂ := by
      refine Nat.floor_mono ?_
      have hn3' : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
      nlinarith
    have hshift_sum : Summable (fun j : ℕ ↦ propTailTerm δ n (j + K₂)) := by
      have hdom : Summable (fun j : ℕ ↦
          (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
            Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (((j + K₂ + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((summable_nat_add_iff (K₂ + 1)).mpr hsum_2).mul_left _
      refine Summable.of_nonneg_of_le (fun j ↦ propTailTerm_nonneg hn3 (j + K₂))
        (fun j ↦ ?_) hdom
      exact propTailTerm_regime3_le hδ₀ hδ₁ hM_log hn hL2 (Nat.le_add_left K₂ j)
    have hsum_all : Summable (propTailTerm δ n) :=
      (summable_nat_add_iff K₂).mp hshift_sum
    rw [← hsum_all.sum_add_tsum_nat_add K₂, ← Finset.sum_range_add_sum_Ico _ hK₁K₂]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · calc
        ∑ k ∈ Finset.range K₁, propTailTerm δ n k ≤
            ∑ _k ∈ Finset.range K₁, Real.log (n : ℝ) *
              Real.exp (-c₁ * (Real.log (n : ℝ)) ^ (δ / 2)) :=
          Finset.sum_le_sum fun k hk ↦
            propTailTerm_regime1_le hδ₀ hδ₁ hn3 hL2 (Finset.mem_range.mp hk)
        _ = (K₁ : ℝ) * (Real.log (n : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ (δ / 2))) := by
          simp
        _ ≤ Real.log (n : ℝ) *
              (Real.log (n : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ (δ / 2))) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
        _ = B1 n := by dsimp [B1]; ring
    · calc
        ∑ k ∈ Finset.Ico K₁ K₂, propTailTerm δ n k ≤
            ∑ k ∈ Finset.Ico K₁ K₂, (Real.sqrt 2 * (24 / c₂ ^ 4)) *
              ((Real.log (n : ℝ)) ^ (4 * α) * Real.exp (-c₂ * (Real.log (n : ℝ)) ^ δ)) *
              (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          Finset.sum_le_sum fun k hk ↦
            propTailTerm_regime2_le hδ₀ hδ₁ hn3 hL2
              (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
        _ = (Real.sqrt 2 * (24 / c₂ ^ 4)) *
              ((Real.log (n : ℝ)) ^ (4 * α) * Real.exp (-c₂ * (Real.log (n : ℝ)) ^ δ)) *
              ∑ k ∈ Finset.Ico K₁ K₂, (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
        _ ≤ (Real.sqrt 2 * (24 / c₂ ^ 4)) *
              ((Real.log (n : ℝ)) ^ (4 * α) * Real.exp (-c₂ * (Real.log (n : ℝ)) ^ δ)) *
              ∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hshift_32 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
            (summable_nat_add_iff 1).mpr hsum_32
          calc
            ∑ k ∈ Finset.Ico K₁ K₂, (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
                ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
              hshift_32.sum_le_tsum _ (fun k _ ↦ by positivity)
            _ ≤ ∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [← hsum_32.sum_add_tsum_nat_add 1]
              simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero]
              have hz : ((0 : ℝ) ^ (3 / 2 : ℝ))⁻¹ = 0 := by
                rw [Real.zero_rpow (by norm_num), inv_zero]
              rw [hz, zero_add]
        _ = B2 n := rfl
    · calc
        ∑' j : ℕ, propTailTerm δ n (j + K₂) ≤
            ∑' j : ℕ, (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
              Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
              (((j + K₂ + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          hshift_sum.tsum_le_tsum
            (fun j ↦ propTailTerm_regime3_le hδ₀ hδ₁ hM_log hn hL2 (Nat.le_add_left K₂ j))
            (((summable_nat_add_iff (K₂ + 1)).mpr hsum_2).mul_left _)
        _ = (Real.sqrt 2 * ((Nat.factorial 10 : ℝ) / c₃ ^ 10)) *
              Real.exp (-c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
              ∑' j : ℕ, (((j + (K₂ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [tsum_mul_left]
          simp only [add_assoc]
        _ ≤ B3 n := by
          dsimp [B3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hsum_2.sum_add_tsum_nat_add (K₂ + 1)]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ by positivity)

end Papers.arxiv_2606_17792

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Gogikar, "Adaptive Runge-Kutta
   Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of
   RK-Adam Optimizers", arXiv:2607.14516 (v1), https://arxiv.org/abs/2607.14516. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_14516.BogackiShampineAdam

/-!
# Controller Saturation Theorem (Proposition 1)

Formalization of Proposition 1 (`\label{prop:sat}`, Controller Saturation), its Section 5.1
hyperparameter-sweep specializations, and a concrete intended-domain witness on `Fin 2 → ℝ`
from Akhilesh Gogikar, *"Adaptive Runge-Kutta Step Control Buys Training Loss, Not
Generalization: An Honest Compute-Matched Study of RK-Adam Optimizers"* (`arXiv:2607.14516v1`),
under standard Lean axioms.

## Main declarations

- **Controller saturation threshold and growth-cap characterization**:
  `Papers.arxiv_2607_14516.saturationThreshold`,
  `Papers.arxiv_2607_14516.saturationThreshold_eq`,
  `Papers.arxiv_2607_14516.abs_saturationThreshold_sub_approx`,
  `Papers.arxiv_2607_14516.le_saturationThreshold_iff_two_le`,
  `Papers.arxiv_2607_14516.growthFactor_eq_two_iff`,
  `Papers.arxiv_2607_14516.growthFactor_eq_two_of_le_saturationThreshold`,
  `Papers.arxiv_2607_14516.controllerNextStep_eq_min_two_mul`,
  `Papers.arxiv_2607_14516.saturatedStep_hmax_fixedPoint`.
- **Proposition 1 — doubling recursion and ceiling pinning**:
  `Papers.arxiv_2607_14516.saturatedStep_iterate_eq_min_two_pow`,
  `Papers.arxiv_2607_14516.saturatedStep_eq_hmax_of_int_ceil_logb_le`,
  `Papers.arxiv_2607_14516.saturatedStep_eq_hmax_of_nat_ceil_logb_le`,
  `Papers.arxiv_2607_14516.saturatedStep_default_two_lr_eq_hmax`,
  `Papers.arxiv_2607_14516.saturatedStep_eight_lr_eq_hmax`.
- **Proposition 1 — rollout reduction & bit-identical iterates**:
  `Papers.arxiv_2607_14516.fixedScheduleRK3AdamRollout_snd`,
  `Papers.arxiv_2607_14516.rk3AdamRollout_eq_fixedSchedule_of_saturated`,
  `Papers.arxiv_2607_14516.rk3AdamRollout_snd_eq_hmax_of_saturated`,
  `Papers.arxiv_2607_14516.proposition_controller_saturation`,
  `Papers.arxiv_2607_14516.proposition_controller_saturation_of_mem_Icc`,
  `Papers.arxiv_2607_14516.rk3AdamRollout_bitIdentical_of_saturated`,
  `Papers.arxiv_2607_14516.rk3AdamRollout_bitIdentical_of_le_of_tighter_saturated`.
- **Concrete intended-domain witness**:
  `Papers.arxiv_2607_14516.exists_fin2_rk3Adam_saturated_bitIdentical`.

## Source correspondence

- `main.tex` (`arXiv:2607.14516v1`):
  - Section 5, Proposition 1:
    `saturationThreshold`, `le_saturationThreshold_iff_two_le`, `growthFactor_eq_two_iff`,
    `controllerNextStep_eq_min_two_mul`, `saturatedStep_iterate_eq_min_two_pow`,
    `saturatedStep_eq_hmax_of_int_ceil_logb_le`, `saturatedStep_eq_hmax_of_nat_ceil_logb_le`,
    `rk3AdamRollout_eq_fixedSchedule_of_saturated`,
    `rk3AdamRollout_snd_eq_hmax_of_saturated`,
    `proposition_controller_saturation`,
    `proposition_controller_saturation_of_mem_Icc`,
    `rk3AdamRollout_bitIdentical_of_saturated`,
    `rk3AdamRollout_bitIdentical_of_le_of_tighter_saturated`,
    `exists_fin2_rk3Adam_saturated_bitIdentical`.
  - Section 5.1:
    `saturatedStep_default_two_lr_eq_hmax`, `saturatedStep_eight_lr_eq_hmax`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization

/-! ### Controller Saturation Threshold `(0.9 / 2)^3` and Growth-Factor Saturation -/

/-- The controller growth-saturation threshold `(0.9 / 2)^3 = (9 / 20)^3 = 729 / 8000 = 0.091125`
from Proposition 1. -/
noncomputable def saturationThreshold : ℝ :=
  ((9 / 10 : ℝ) / 2) ^ (3 : ℕ)

/-- Definitional unfolding of `saturationThreshold`. -/
theorem saturationThreshold_def :
    saturationThreshold = ((9 / 10 : ℝ) / 2) ^ (3 : ℕ) := by rfl

/-- Exact rational value `saturationThreshold = 729 / 8000` (`0.091125`). -/
theorem saturationThreshold_eq : saturationThreshold = 729 / 8000 := by
  rw [saturationThreshold_def]
  norm_num

/-- Strict positivity of `saturationThreshold`. -/
theorem saturationThreshold_pos : 0 < saturationThreshold := by
  rw [saturationThreshold_eq]
  norm_num

/-- Decimal approximation `|saturationThreshold - 0.0911| < 10⁻⁴` matching `(0.9/2)^3 ≈ 0.0911`
in Proposition 1. -/
theorem abs_saturationThreshold_sub_approx :
    |saturationThreshold - (911 / 10000 : ℝ)| < 1 / 10000 := by
  rw [saturationThreshold_eq]
  norm_num

/-- Cube recovery `(err ^ (1 / 3 : ℝ)) ^ 3 = err` for `0 ≤ err`. -/
private lemma rpow_one_third_cubed {err : ℝ} (herr : 0 ≤ err) :
    (err ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = err := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul herr]
  norm_num

/-- Core algebraic equivalence in the proof of Proposition 1:
for `0 < err`, `err ≤ (0.9 / 2)^3` holds if and only if `0.9 * err^(-1/3) ≥ 2`. -/
theorem le_saturationThreshold_iff_two_le {err : ℝ} (herr : 0 < err) :
    err ≤ saturationThreshold ↔ (2 : ℝ) ≤ (9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ)) := by
  have hroot_pos : 0 < err ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos herr (1 / 3)
  rw [saturationThreshold_def, Real.rpow_neg herr.le, ← div_eq_mul_inv,
    le_div_iff₀ hroot_pos, mul_comm (2 : ℝ), ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hpow := (pow_le_pow_iff_left₀ hroot_pos.le (by norm_num : (0 : ℝ) ≤ (9 / 10 : ℝ) / 2)
    (by decide : (3 : ℕ) ≠ 0)).symm
  rwa [rpow_one_third_cubed herr.le, Iff.comm] at hpow

/-- For `0 < err`, the step-size growth factor `growthFactor err` equals its upper cap `2.0`
if and only if `err ≤ saturationThreshold = (0.9 / 2)^3` (Proposition 1 `\label{prop:sat}`). -/
theorem growthFactor_eq_two_iff {err : ℝ} (herr : 0 < err) :
    growthFactor err = 2 ↔ err ≤ saturationThreshold := by
  rw [growthFactor_def, le_saturationThreshold_iff_two_le herr]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmax_lt : max ((9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ))) (1 / 2 : ℝ) < 2 :=
      max_lt hlt (by norm_num)
    have hmin_lt :
        min (max ((9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ))) (1 / 2 : ℝ)) (2 : ℝ) < 2 :=
      lt_of_le_of_lt (min_le_left _ _) hmax_lt
    linarith
  · intro h
    exact min_eq_right (le_trans h (le_max_left _ _))

/-- If `0 < err ≤ (0.9 / 2)^3`, then `growthFactor err = 2` (Proposition 1 `\label{prop:sat}`). -/
theorem growthFactor_eq_two_of_le_saturationThreshold {err : ℝ} (herr_pos : 0 < err)
    (herr_le : err ≤ saturationThreshold) :
    growthFactor err = 2 :=
  (growthFactor_eq_two_iff herr_pos).mpr herr_le

/-- Under `0 < err ≤ (0.9 / 2)^3` and `0.1 * lr ≤ 2 * h`, the step-size controller update
`\label{eq:controller}` simplifies to the doubling map
`controllerNextStep lr hmax h err = min (2 * h) hmax` (Proposition 1 `\label{prop:sat}`). -/
theorem controllerNextStep_eq_min_two_mul {lr hmax h err : ℝ} (herr_pos : 0 < err)
    (herr_le : err ≤ saturationThreshold) (hlr : (1 / 10 : ℝ) * lr ≤ 2 * h) :
    controllerNextStep lr hmax h err = min (2 * h) hmax := by
  rw [controllerNextStep_def, growthFactor_eq_two_of_le_saturationThreshold herr_pos herr_le,
    mul_comm h 2, clipStep_eq_min_of_tenth_lr_le hlr]

/-- Once the step size reaches `hmax` (`0 ≤ hmax`, `0.1 * lr ≤ 2 * hmax`), `hmax` is a fixed point
of the saturated controller update (Proposition 1 proof). -/
theorem saturatedStep_hmax_fixedPoint {lr hmax err : ℝ} (hhmax : 0 ≤ hmax)
    (hlr : (1 / 10 : ℝ) * lr ≤ 2 * hmax) (herr_pos : 0 < err)
    (herr_le : err ≤ saturationThreshold) :
    controllerNextStep lr hmax hmax err = hmax := by
  rw [controllerNextStep_eq_min_two_mul herr_pos herr_le hlr,
    min_eq_right (by linarith)]

/-! ### Proposition 1: Doubling Recursion and Ceiling Pinning -/

/-- For `0 < h₀`, `0 ≤ hmax`, and `(t : ℤ) ≥ ⌈log₂(hmax / h₀)⌉`, `min (2 ^ t * h₀) hmax = hmax`. -/
private lemma min_two_pow_eq_hmax_of_int_ceil_logb_le {hmax h₀ : ℝ} {t : ℕ}
    (hh₀ : 0 < h₀) (hhmax : 0 ≤ hmax) (ht : ⌈Real.logb 2 (hmax / h₀)⌉ ≤ (t : ℤ)) :
    min (2 ^ t * h₀) hmax = hmax := by
  refine min_eq_right ?_
  rcases hhmax.eq_or_lt with rfl | hhmax_pos
  · positivity
  · have hlog : Real.logb 2 (hmax / h₀) ≤ (t : ℝ) := by
      exact_mod_cast Int.ceil_le.mp ht
    have hrpow : (2 : ℝ) ^ Real.logb 2 (hmax / h₀) ≤ (2 : ℝ) ^ (t : ℝ) :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hlog
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (div_pos hhmax_pos hh₀), Real.rpow_natCast] at hrpow
    exact (div_le_iff₀ hh₀).mp hrpow

/-- **Proposition 1 — Iterated Step Doubling**:
Let `h : ℕ → ℝ` satisfy `h (t + 1) = controllerNextStep lr hmax (h t) (err t)` with
`0 ≤ lr`, `0.1 * lr ≤ 2 * h 0`, and `h 0 ≤ hmax`. If `0 < err k ≤ (0.9 / 2)^3` for all
`k < t`, then `h (k + 1) = min (2 * h k) hmax` for all `k < t` and
`h t = min (2 ^ t * h 0) hmax`. -/
theorem saturatedStep_iterate_eq_min_two_pow {lr hmax : ℝ} {h err : ℕ → ℝ} (t : ℕ)
    (hlr_nonneg : 0 ≤ lr) (hh0 : (1 / 10 : ℝ) * lr ≤ 2 * h 0) (hh0_le : h 0 ≤ hmax)
    (hstep : ∀ k < t, h (k + 1) = controllerNextStep lr hmax (h k) (err k))
    (hsat : ∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold) :
    (∀ k < t, h (k + 1) = min (2 * h k) hmax) ∧ h t = min (2 ^ t * h 0) hmax := by
  have hh0_nonneg : 0 ≤ h 0 := by linarith
  have hhmax_nonneg : 0 ≤ hmax := hh0_nonneg.trans hh0_le
  have hhmax_lr : (1 / 10 : ℝ) * lr ≤ 2 * hmax := by linarith
  induction t with
  | zero =>
    refine ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, ?_⟩
    simp [min_eq_left hh0_le]
  | succ t ih =>
    rcases ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hsat k (Nat.lt_succ_of_lt hk)) with ⟨hrec, hht⟩
    have hpow_ge : h 0 ≤ 2 ^ t * h 0 :=
      le_mul_of_one_le_left hh0_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hlr_ht : (1 / 10 : ℝ) * lr ≤ 2 * h t := by
      rw [hht, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (by linarith) hhmax_lr
    have hsat_t := hsat t (Nat.lt_succ_self t)
    have hnext : h (t + 1) = min (2 * h t) hmax := by
      rw [hstep t (Nat.lt_succ_self t),
        controllerNextStep_eq_min_two_mul hsat_t.1 hsat_t.2 hlr_ht]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hrec k hlt
      · exact hnext
    · rw [hnext, hht, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        min_assoc, min_eq_right (by linarith : hmax ≤ 2 * hmax), ← mul_assoc, ← pow_succ']

/-- **Proposition 1 — Ceiling Pinning (`Int.ceil` form)**:
Under the update rule `\label{eq:controller}`, if `0 < err k ≤ (0.9 / 2)^3` for all `k < t`,
`0 ≤ lr`, `0.1 * lr ≤ 2 * h 0`, and `0 < h 0 ≤ hmax`, then for all
`t ≥ ⌈log₂(hmax / h 0)⌉`, `h t = hmax`. -/
theorem saturatedStep_eq_hmax_of_int_ceil_logb_le {lr hmax : ℝ} {h err : ℕ → ℝ} {t : ℕ}
    (hlr_nonneg : 0 ≤ lr) (hh0_pos : 0 < h 0) (hh0 : (1 / 10 : ℝ) * lr ≤ 2 * h 0)
    (hh0_le : h 0 ≤ hmax)
    (hstep : ∀ k < t, h (k + 1) = controllerNextStep lr hmax (h k) (err k))
    (hsat : ∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold)
    (ht : ⌈Real.logb 2 (hmax / h 0)⌉ ≤ (t : ℤ)) :
    h t = hmax := by
  rw [(saturatedStep_iterate_eq_min_two_pow t hlr_nonneg hh0 hh0_le hstep hsat).2]
  exact min_two_pow_eq_hmax_of_int_ceil_logb_le hh0_pos (hh0_pos.le.trans hh0_le) ht

/-- **Proposition 1 — Ceiling Pinning (`Nat.ceil` form)**:
Under the update rule `\label{eq:controller}`, if `0 < err k ≤ (0.9 / 2)^3` for all `k < t`,
`0 ≤ lr`, `0.1 * lr ≤ 2 * h 0`, and `0 < h 0 ≤ hmax`, then for all
`t ≥ ⌈log₂(hmax / h 0)⌉₊`, `h t = hmax`. -/
theorem saturatedStep_eq_hmax_of_nat_ceil_logb_le {lr hmax : ℝ} {h err : ℕ → ℝ} {t : ℕ}
    (hlr_nonneg : 0 ≤ lr) (hh0_pos : 0 < h 0) (hh0 : (1 / 10 : ℝ) * lr ≤ 2 * h 0)
    (hh0_le : h 0 ≤ hmax)
    (hstep : ∀ k < t, h (k + 1) = controllerNextStep lr hmax (h k) (err k))
    (hsat : ∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold)
    (ht : ⌈Real.logb 2 (hmax / h 0)⌉₊ ≤ t) :
    h t = hmax := by
  refine saturatedStep_eq_hmax_of_int_ceil_logb_le hlr_nonneg hh0_pos hh0 hh0_le hstep hsat ?_
  rw [Int.ceil_le]
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast ht)

/-- **Default ceiling specialization (`h₀ = lr`, `hmax = 2 * lr`, Section 2 & Section 5)**:
With the default initial step `h 0 = lr > 0` and ceiling `hmax = 2 * lr`, saturation pins
`h t = 2 * lr = hmax` from step `t = 1` onward. -/
theorem saturatedStep_default_two_lr_eq_hmax {lr : ℝ} {h err : ℕ → ℝ} {t : ℕ}
    (hlr : 0 < lr) (hh0 : h 0 = lr)
    (hstep : ∀ k < t, h (k + 1) = controllerNextStep lr (2 * lr) (h k) (err k))
    (hsat : ∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold) (ht : 1 ≤ t) :
    h t = 2 * lr := by
  have hclosed := (saturatedStep_iterate_eq_min_two_pow t hlr.le
    (by linarith) (by linarith) hstep hsat).2
  rw [hclosed, hh0]
  have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ 2 ^ t :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  exact min_eq_right (by nlinarith)

/-- **Swept ceiling specialization (`h₀ = lr`, `hmax = 8 * lr`, Section 5.1)**:
With `h 0 = lr > 0` and `hmax = 8 * lr`, saturation pins `h t = 8 * lr = hmax` for all `t ≥ 3`. -/
theorem saturatedStep_eight_lr_eq_hmax {lr : ℝ} {h err : ℕ → ℝ} {t : ℕ}
    (hlr : 0 < lr) (hh0 : h 0 = lr)
    (hstep : ∀ k < t, h (k + 1) = controllerNextStep lr (8 * lr) (h k) (err k))
    (hsat : ∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold) (ht : 3 ≤ t) :
    h t = 8 * lr := by
  have hclosed := (saturatedStep_iterate_eq_min_two_pow t hlr.le
    (by linarith) (by linarith) hstep hsat).2
  rw [hclosed, hh0]
  have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ 2 ^ t :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  have h8 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
  rw [h8] at hpow
  exact min_eq_right (by nlinarith)

/-! ### Proposition 1: Trajectory Independence and Bit-Identical Iterates -/

section TrajectoryIndependence

variable {ι : Type*}

/-- Along `fixedScheduleRK3AdamRollout`, the step size at iteration `t` (`state₀.2 ≤ hmax`,
`0 ≤ hmax`) is `min (2 ^ t * state₀.2) hmax`. -/
theorem fixedScheduleRK3AdamRollout_snd (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    {hmax : ℝ} (hhmax : 0 ≤ hmax) (state₀ : AdamState ι × ℝ) (hh₀ : state₀.2 ≤ hmax)
    (t : ℕ) :
    (fixedScheduleRK3AdamRollout cfg grad hmax t state₀).2 = min (2 ^ t * state₀.2) hmax := by
  induction t with
  | zero =>
    simp [min_eq_left hh₀]
  | succ t ih =>
    rw [fixedScheduleRK3AdamRollout_succ, fixedScheduleRK3AdamStep_snd, ih,
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      min_assoc, min_eq_right (by linarith : hmax ≤ 2 * hmax), ← mul_assoc, ← pow_succ']

section FintypeRollout

variable [Fintype ι]

/-- **Proposition 1 — Reduction of `rk3AdamRollout` to the Tolerance-Free
Doubling Schedule**:
If `0 ≤ cfg.lr`, `0.1 * cfg.lr ≤ 2 * state₀.2`, `state₀.2 ≤ hmax`, and at every step `k < n`
along the actual `rk3AdamRollout` trajectory the normalized error `err_k(ρ)` satisfies
`0 < err_k(ρ) ≤ (0.9 / 2)^3`, then `rk3AdamRollout cfg grad hmax atol ρ n state₀` equals
the tolerance-independent `fixedScheduleRK3AdamRollout cfg grad hmax n state₀`. -/
theorem rk3AdamRollout_eq_fixedSchedule_of_saturated (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ : ℝ} (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hlr : 0 ≤ cfg.lr) (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2)
    (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ k state₀
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ≤ saturationThreshold) :
    rk3AdamRollout cfg grad hmax atol ρ n state₀ =
      fixedScheduleRK3AdamRollout cfg grad hmax n state₀ := by
  have hh₀_nonneg : 0 ≤ state₀.2 := by linarith
  have hhmax_nonneg : 0 ≤ hmax := hh₀_nonneg.trans hh₀_le
  have hhmax_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * hmax := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev :
        rk3AdamRollout cfg grad hmax atol ρ n state₀ =
          fixedScheduleRK3AdamRollout cfg grad hmax n state₀ :=
      ih (fun k hk ↦ hsat k (Nat.lt_succ_of_lt hk))
    have hsat_n := hsat n (Nat.lt_succ_self n)
    dsimp only at hsat_n
    rw [hprev] at hsat_n
    rw [rk3AdamRollout_succ, fixedScheduleRK3AdamRollout_succ, hprev]
    set s := fixedScheduleRK3AdamRollout cfg grad hmax n state₀
    have hs_snd : s.2 = min (2 ^ n * state₀.2) hmax :=
      fixedScheduleRK3AdamRollout_snd cfg grad hhmax_nonneg state₀ hh₀_le n
    have hpow_ge : state₀.2 ≤ 2 ^ n * state₀.2 :=
      le_mul_of_one_le_left hh₀_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hlr_hs : (1 / 10 : ℝ) * cfg.lr ≤ 2 * s.2 := by
      rw [hs_snd, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (by linarith) hhmax_lr
    ext1
    · rw [rk3AdamStep_fst, fixedScheduleRK3AdamStep_fst]
    · rw [rk3AdamStep_snd, fixedScheduleRK3AdamStep_snd,
        controllerNextStep_eq_min_two_mul hsat_n.1 hsat_n.2 hlr_hs]

/-- **Proposition 1 — Step-Size Pinning Along `rk3AdamRollout`**:
Under the saturation condition of Proposition 1 along the rollout, for every
`n ≥ ⌈log₂(hmax / state₀.2)⌉₊` (`0 < state₀.2 ≤ hmax`), the step size of
`rk3AdamRollout cfg grad hmax atol ρ n state₀` is pinned at `hmax`. -/
theorem rk3AdamRollout_snd_eq_hmax_of_saturated (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ : ℝ} (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hlr : 0 ≤ cfg.lr) (hh₀_pos : 0 < state₀.2)
    (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2) (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ k state₀
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ≤ saturationThreshold)
    (hn : ⌈Real.logb 2 (hmax / state₀.2)⌉₊ ≤ n) :
    (rk3AdamRollout cfg grad hmax atol ρ n state₀).2 = hmax := by
  have hhmax_nonneg : 0 ≤ hmax := hh₀_pos.le.trans hh₀_le
  rw [rk3AdamRollout_eq_fixedSchedule_of_saturated cfg grad state₀ n hlr hh₀_lr hh₀_le hsat,
    fixedScheduleRK3AdamRollout_snd cfg grad hhmax_nonneg state₀ hh₀_le n]
  refine min_two_pow_eq_hmax_of_int_ceil_logb_le hh₀_pos hhmax_nonneg ?_
  rw [Int.ceil_le]
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast hn)

/-- **Proposition 1 (`\label{prop:sat}`, Unified Statement — Controller Saturation)**:
Under the update rule `\label{eq:controller}`, if `0 ≤ cfg.lr`, `0 < state₀.2 ≤ hmax`,
`0.1 * cfg.lr ≤ 2 * state₀.2`, and the normalized error along `rk3AdamRollout` satisfies
`0 < err_t ≤ (0.9 / 2)^3` for all `t : ℕ` (where `0 < err_t` guards `err_t ^ (-1/3)` against
Mathlib's `0 ^ (-1/3 : ℝ) = 0` totalization), then:
1. the growth factor equals its cap `2.0` at every step `t`,
2. the step size satisfies `h_{t+1} = min (2 * h_t) hmax` at every step `t`,
3. `h_t = hmax` for every `t ≥ ⌈log₂(hmax / h₀)⌉`, and
4. the entire trajectory `rk3AdamRollout cfg grad hmax atol ρ t state₀` coincides with the
   tolerance-independent doubling schedule `fixedScheduleRK3AdamRollout cfg grad hmax t state₀`. -/
theorem proposition_controller_saturation (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    {hmax atol ρ : ℝ} (state₀ : AdamState ι × ℝ)
    (hlr : 0 ≤ cfg.lr) (hh₀_pos : 0 < state₀.2)
    (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2) (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ t : ℕ,
      let s := rk3AdamRollout cfg grad hmax atol ρ t state₀
      0 < rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1 ≤ saturationThreshold) :
    (∀ t : ℕ,
      let s := rk3AdamRollout cfg grad hmax atol ρ t state₀
      growthFactor (rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1) = 2) ∧
    (∀ t : ℕ,
      (rk3AdamRollout cfg grad hmax atol ρ (t + 1) state₀).2 =
        min (2 * (rk3AdamRollout cfg grad hmax atol ρ t state₀).2) hmax) ∧
    (∀ t : ℕ, ⌈Real.logb 2 (hmax / state₀.2)⌉ ≤ (t : ℤ) →
      (rk3AdamRollout cfg grad hmax atol ρ t state₀).2 = hmax) ∧
    (∀ t : ℕ,
      rk3AdamRollout cfg grad hmax atol ρ t state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax t state₀) := by
  have htraj : ∀ t : ℕ,
      rk3AdamRollout cfg grad hmax atol ρ t state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax t state₀ :=
    fun t ↦ rk3AdamRollout_eq_fixedSchedule_of_saturated cfg grad state₀ t hlr hh₀_lr hh₀_le
      (fun k _ ↦ hsat k)
  refine ⟨?_, ?_, ?_, htraj⟩
  · intro t
    exact growthFactor_eq_two_of_le_saturationThreshold (hsat t).1 (hsat t).2
  · intro t
    rw [htraj (t + 1), htraj t, fixedScheduleRK3AdamRollout_succ, fixedScheduleRK3AdamStep_snd]
  · intro t ht
    rw [htraj t,
      fixedScheduleRK3AdamRollout_snd cfg grad (hh₀_pos.le.trans hh₀_le) state₀ hh₀_le t]
    exact min_two_pow_eq_hmax_of_int_ceil_logb_le hh₀_pos (hh₀_pos.le.trans hh₀_le) ht

/-- **Proposition 1 on the paper's clip interval `h₀ ∈ [0.1 * lr, hmax]`**:
when `0 < cfg.lr` and `(1 / 10) * cfg.lr ≤ state₀.2 ≤ hmax`, all initial step-size side conditions
of `proposition_controller_saturation` hold automatically. -/
theorem proposition_controller_saturation_of_mem_Icc (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ : ℝ} (state₀ : AdamState ι × ℝ)
    (hlr : 0 < cfg.lr) (hh₀_ge : (1 / 10 : ℝ) * cfg.lr ≤ state₀.2) (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ t : ℕ,
      let s := rk3AdamRollout cfg grad hmax atol ρ t state₀
      0 < rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1 ≤ saturationThreshold) :
    (∀ t : ℕ,
      let s := rk3AdamRollout cfg grad hmax atol ρ t state₀
      growthFactor (rk3AdamNormalizedError cfg (grad t) atol ρ s.2 s.1) = 2) ∧
    (∀ t : ℕ,
      (rk3AdamRollout cfg grad hmax atol ρ (t + 1) state₀).2 =
        min (2 * (rk3AdamRollout cfg grad hmax atol ρ t state₀).2) hmax) ∧
    (∀ t : ℕ, ⌈Real.logb 2 (hmax / state₀.2)⌉ ≤ (t : ℤ) →
      (rk3AdamRollout cfg grad hmax atol ρ t state₀).2 = hmax) ∧
    (∀ t : ℕ,
      rk3AdamRollout cfg grad hmax atol ρ t state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax t state₀) :=
  proposition_controller_saturation cfg grad state₀ hlr.le (by linarith) (by linarith) hh₀_le hsat

/-- **Proposition 1 — Bit-Identical Iterates Across Any Two Saturated
Tolerances `ρ₁, ρ₂`**:
Under the update rule `\label{eq:controller}`, any two relative tolerances `ρ₁, ρ₂` for which the
saturation condition `0 < err_t ≤ (0.9 / 2)^3` holds along their respective trajectories produce
identical iterates `(θ_t, m_t, v_t, h_t)` at step `n`. -/
theorem rk3AdamRollout_bitIdentical_of_saturated (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ₁ ρ₂ : ℝ} (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hlr : 0 ≤ cfg.lr) (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2)
    (hh₀_le : state₀.2 ≤ hmax)
    (hsat₁ : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ₁ k state₀
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ₁ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ₁ s.2 s.1 ≤ saturationThreshold)
    (hsat₂ : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ₂ k state₀
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ₂ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ₂ s.2 s.1 ≤ saturationThreshold) :
    rk3AdamRollout cfg grad hmax atol ρ₁ n state₀ =
      rk3AdamRollout cfg grad hmax atol ρ₂ n state₀ := by
  rw [rk3AdamRollout_eq_fixedSchedule_of_saturated cfg grad state₀ n hlr hh₀_lr hh₀_le hsat₁,
    rk3AdamRollout_eq_fixedSchedule_of_saturated cfg grad state₀ n hlr hh₀_lr hh₀_le hsat₂]

/-- **Automatic Saturation Inheritance from Tighter Tolerance `ρ₁` to Looser Tolerance `ρ₂ ≥ ρ₁`**
(Section 3, Section 4, Section 5, Section 5.1):
Because `rk3AdamNormalizedError` is nonincreasing in `ρ` (`0 < atol`, `0 ≤ ρ₁ ≤ ρ₂`), if the
tighter tolerance `ρ₁` satisfies `err_k(ρ₁) ≤ (0.9 / 2)^3` (with nonzero truncation difference
`g₃ ≠ g₂`) along its rollout for all `k < n`, then every looser tolerance `ρ₂ ≥ ρ₁` automatically
satisfies the saturation bound and produces identical iterates. -/
theorem rk3AdamRollout_bitIdentical_of_le_of_tighter_saturated (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ₁ ρ₂ : ℝ} (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hh₀_pos : 0 < state₀.2)
    (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2) (hh₀_le : state₀.2 ≤ hmax)
    (hatol : 0 < atol) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hne : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ₁ k state₀
      ∃ i : ι, rk3AdamGrad3 (grad k) s.2 s.1 i ≠ rk3AdamGrad2 cfg (grad k) s.2 s.1 i)
    (hsat₁ : ∀ k < n,
      let s := rk3AdamRollout cfg grad hmax atol ρ₁ k state₀
      rk3AdamNormalizedError cfg (grad k) atol ρ₁ s.2 s.1 ≤ saturationThreshold) :
    rk3AdamRollout cfg grad hmax atol ρ₁ n state₀ =
      rk3AdamRollout cfg grad hmax atol ρ₂ n state₀ := by
  have hhmax_pos : 0 < hmax := hh₀_pos.trans_le hh₀_le
  have hhmax_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * hmax := by linarith
  have hstep_pos : ∀ k, 0 < (fixedScheduleRK3AdamRollout cfg grad hmax k state₀).2 := fun k ↦ by
    rw [fixedScheduleRK3AdamRollout_snd cfg grad hhmax_pos.le state₀ hh₀_le k]
    exact lt_min (mul_pos (by positivity) hh₀_pos) hhmax_pos
  have hboth : ∀ m ≤ n,
      rk3AdamRollout cfg grad hmax atol ρ₁ m state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax m state₀ ∧
      rk3AdamRollout cfg grad hmax atol ρ₂ m state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax m state₀ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      rcases ih (Nat.le_of_lt hm_lt) with ⟨h₁, h₂⟩
      set s := fixedScheduleRK3AdamRollout cfg grad hmax m state₀
      have hs_pos : 0 < s.2 := hstep_pos m
      have hs_snd : s.2 = min (2 ^ m * state₀.2) hmax :=
        fixedScheduleRK3AdamRollout_snd cfg grad hhmax_pos.le state₀ hh₀_le m
      have hpow_ge : state₀.2 ≤ 2 ^ m * state₀.2 :=
        le_mul_of_one_le_left hh₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hlr_hs : (1 / 10 : ℝ) * cfg.lr ≤ 2 * s.2 := by
        rw [hs_snd, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min (by linarith) hhmax_lr
      have hne_m := hne m hm_lt
      have hsat_m := hsat₁ m hm_lt
      dsimp only at hne_m hsat_m
      rw [h₁] at hne_m hsat_m
      have herr₁_pos : 0 < rk3AdamNormalizedError cfg (grad m) atol ρ₁ s.2 s.1 := by
        rw [rk3AdamNormalizedError_def]
        exact rmsNormalizedError_pos_of_exists_ne hs_pos.ne' hatol hρ₁ hne_m
      have herr₂_pos : 0 < rk3AdamNormalizedError cfg (grad m) atol ρ₂ s.2 s.1 := by
        rw [rk3AdamNormalizedError_def]
        exact rmsNormalizedError_pos_of_exists_ne hs_pos.ne' hatol (hρ₁.trans hρ) hne_m
      have herr₂_le : rk3AdamNormalizedError cfg (grad m) atol ρ₂ s.2 s.1 ≤ saturationThreshold :=
        (rk3AdamNormalizedError_anti_rho cfg (grad m) atol hatol hρ₁ hρ s.2 s.1).trans hsat_m
      constructor
      · rw [rk3AdamRollout_succ, fixedScheduleRK3AdamRollout_succ, h₁]
        ext1
        · rw [rk3AdamStep_fst, fixedScheduleRK3AdamStep_fst]
        · rw [rk3AdamStep_snd, fixedScheduleRK3AdamStep_snd,
            controllerNextStep_eq_min_two_mul herr₁_pos hsat_m hlr_hs]
      · rw [rk3AdamRollout_succ, fixedScheduleRK3AdamRollout_succ, h₂]
        ext1
        · rw [rk3AdamStep_fst, fixedScheduleRK3AdamStep_fst]
        · rw [rk3AdamStep_snd, fixedScheduleRK3AdamStep_snd,
            controllerNextStep_eq_min_two_mul herr₂_pos herr₂_le hlr_hs]
  rcases hboth n le_rfl with ⟨h₁, h₂⟩
  exact h₁.trans h₂.symm

end FintypeRollout

end TrajectoryIndependence

/-! ### Concrete Intended-Domain Saturation Witness on `Fin 2 → ℝ` -/

/-- **Concrete intended-domain witness of Proposition 1 on `Fin 2 → ℝ`**:
For the quadratic objective `L(θ) = (1/2) ‖θ‖²` (`grad θ = θ`) with `adamDefaultParams`
(`lr = 10⁻³`), `hmax = 2 * lr`, initial state `(AdamState.init ![1, -2], lr)`, `atol = 10⁻⁵`,
and the paper's actual relative tolerances `ρ₁ = 0.01 = 1 / 100` and `ρ₂ = 0.1 = 1 / 10`:
1. Both actual `rk3AdamNormalizedError` values are strictly positive and strictly below
   `saturationThreshold = (0.9 / 2)^3 = 729 / 8000`.
2. The resulting 1-step `rk3AdamRollout` states for `ρ₁ = 0.01` and `ρ₂ = 0.1` are literally
   equal (bit-identical), and both jump immediately to `h₁ = hmax = 2 * lr`. -/
theorem exists_fin2_rk3Adam_saturated_bitIdentical :
    let cfg := adamDefaultParams
    let hmax := 2 * cfg.lr
    let atol : ℝ := 1 / 100000
    let ρ₁ : ℝ := 1 / 100
    let ρ₂ : ℝ := 1 / 10
    let θ₀ : Fin 2 → ℝ := ![1, -2]
    let state₀ : AdamState (Fin 2) × ℝ := (AdamState.init θ₀, cfg.lr)
    let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ θ ↦ θ
    0 < rk3AdamNormalizedError cfg (grad 0) atol ρ₁ state₀.2 state₀.1 ∧
      rk3AdamNormalizedError cfg (grad 0) atol ρ₁ state₀.2 state₀.1 ≤ saturationThreshold ∧
      0 < rk3AdamNormalizedError cfg (grad 0) atol ρ₂ state₀.2 state₀.1 ∧
      rk3AdamNormalizedError cfg (grad 0) atol ρ₂ state₀.2 state₀.1 ≤ saturationThreshold ∧
      rk3AdamRollout cfg grad hmax atol ρ₁ 1 state₀ =
        rk3AdamRollout cfg grad hmax atol ρ₂ 1 state₀ ∧
      (rk3AdamRollout cfg grad hmax atol ρ₁ 1 state₀).2 = hmax := by
  dsimp only
  set cfg := adamDefaultParams
  set hmax := 2 * cfg.lr
  set atol : ℝ := 1 / 100000
  set ρ₁ : ℝ := 1 / 100
  set ρ₂ : ℝ := 1 / 10
  set θ₀ : Fin 2 → ℝ := ![1, -2]
  set st₀ : AdamState (Fin 2) := AdamState.init θ₀
  set grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ θ ↦ θ
  have hlr : cfg.lr = 1 / 1000 := adamDefaultParams_lr
  have hβ1 : cfg.beta1 ≠ 1 := by rw [adamDefaultParams_beta1]; norm_num
  have hβ2 : cfg.beta2 ≠ 1 := by rw [adamDefaultParams_beta2]; norm_num
  have heps : 0 < cfg.eps := adamDefaultParams_isAdmissible.eps_pos
  have hdiff : ∀ i : Fin 2,
      rk3AdamGrad3 (grad 0) cfg.lr st₀ i - rk3AdamGrad2 cfg (grad 0) cfg.lr st₀ i =
        (-cfg.lr / 8 + cfg.lr ^ 2 / 24) * θ₀ i +
          (1 / 8 : ℝ) * cfg.lr *
            (rk3AdamGrad3 (grad 0) cfg.lr st₀ i /
              (|rk3AdamGrad3 (grad 0) cfg.lr st₀ i| + cfg.eps)) := fun i ↦ by
    have hstep_p := adamStep_init_params { cfg with lr := cfg.lr } θ₀
      (rk3AdamGrad3 (grad 0) cfg.lr st₀) i hβ1 hβ2
    have hg3 : rk3AdamGrad3 (grad 0) cfg.lr st₀ i =
        (1 - cfg.lr / 2 + cfg.lr ^ 2 / 6) * θ₀ i := by
      simp only [rk3AdamGrad3_def, rk3AveragedGrad_def, bsStage1_def, bsStage2_def, bsStage3_def,
        st₀, AdamState.init_params, grad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hg2 : rk3AdamGrad2 cfg (grad 0) cfg.lr st₀ i =
        (1 - 3 * cfg.lr / 8 + cfg.lr ^ 2 / 8) * θ₀ i -
          (1 / 8 : ℝ) * cfg.lr *
            (rk3AdamGrad3 (grad 0) cfg.lr st₀ i /
              (|rk3AdamGrad3 (grad 0) cfg.lr st₀ i| + cfg.eps)) := by
      conv_lhs => rw [rk3AdamGrad2_def]
      dsimp only
      rw [← rk3AdamGrad3_def]
      simp only [rk2EmbeddedGrad_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        bsStage1_def, bsStage2_def, bsStage3_def, st₀, AdamState.init_params, grad, hstep_p]
      ring
    linear_combination hg3 - hg2
  have hratio_abs : ∀ i : Fin 2,
      |rk3AdamGrad3 (grad 0) cfg.lr st₀ i /
        (|rk3AdamGrad3 (grad 0) cfg.lr st₀ i| + cfg.eps)| < 1 := fun i ↦ by
    have hden : 0 < |rk3AdamGrad3 (grad 0) cfg.lr st₀ i| + cfg.eps :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) heps
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    linarith
  have hne : ∃ i : Fin 2,
      rk3AdamGrad3 (grad 0) cfg.lr st₀ i ≠ rk3AdamGrad2 cfg (grad 0) cfg.lr st₀ i := by
    refine ⟨1, ?_⟩
    intro heq
    have h1 := hdiff 1
    set r : ℝ := rk3AdamGrad3 (grad 0) cfg.lr st₀ 1 /
      (|rk3AdamGrad3 (grad 0) cfg.lr st₀ 1| + cfg.eps)
    have hθ1 : θ₀ 1 = -2 := by simp [θ₀]
    have hr1_lb : -1 < r := (abs_lt.mp (hratio_abs 1)).1
    rw [heq, sub_self, hθ1, hlr] at h1
    linarith
  have herr₁_pos : 0 < rk3AdamNormalizedError cfg (grad 0) atol ρ₁ cfg.lr st₀ := by
    rw [rk3AdamNormalizedError_def]
    exact rmsNormalizedError_pos_of_exists_ne (by rw [hlr]; norm_num)
      (by norm_num [atol]) (by norm_num [ρ₁]) hne
  have herr₂_pos : 0 < rk3AdamNormalizedError cfg (grad 0) atol ρ₂ cfg.lr st₀ := by
    rw [rk3AdamNormalizedError_def]
    exact rmsNormalizedError_pos_of_exists_ne (by rw [hlr]; norm_num)
      (by norm_num [atol]) (by norm_num [ρ₂]) hne
  have herr₁_le : rk3AdamNormalizedError cfg (grad 0) atol ρ₁ cfg.lr st₀ ≤ saturationThreshold := by
    rw [rk3AdamNormalizedError_def]
    refine (rmsNormalizedError_le_of_forall_abs_le (M := (1 / 1000 : ℝ))
      (by norm_num) fun i ↦ ?_).trans (by rw [saturationThreshold_eq]; norm_num)
    have hθ_ge : (1 : ℝ) ≤ |θ₀ i| := by
      fin_cases i <;> norm_num [θ₀]
    have hθ_le : |θ₀ i| ≤ 2 := by
      fin_cases i <;> norm_num [θ₀]
    have hden_ge : (1 / 100 : ℝ) ≤ atol + ρ₁ * |st₀.params i| := by
      simp only [st₀, AdamState.init_params, atol, ρ₁]
      nlinarith
    have hden_pos : 0 < atol + ρ₁ * |st₀.params i| := lt_of_lt_of_le (by norm_num) hden_ge
    have hdiff_le : |rk3AdamGrad3 (grad 0) cfg.lr st₀ i - rk3AdamGrad2 cfg (grad 0) cfg.lr st₀ i| ≤
        1 / 1000 := by
      rw [hdiff i]
      set r : ℝ := rk3AdamGrad3 (grad 0) cfg.lr st₀ i /
        (|rk3AdamGrad3 (grad 0) cfg.lr st₀ i| + cfg.eps)
      have hr := (abs_lt.mp (hratio_abs i)).2.le
      have hrl := (abs_lt.mp (hratio_abs i)).1.le
      have hθb := abs_le.mp hθ_le
      rw [hlr, abs_le]
      constructor <;> nlinarith
    have hlr_abs : |cfg.lr| = 1 / 1000 := by rw [hlr]; norm_num
    rw [scaledErrorComponent_def, abs_div, abs_mul, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos, hlr_abs]
    nlinarith
  have herr₂_le : rk3AdamNormalizedError cfg (grad 0) atol ρ₂ cfg.lr st₀ ≤ saturationThreshold :=
    (rk3AdamNormalizedError_anti_rho cfg (grad 0) atol (by norm_num [atol])
      (by norm_num [ρ₁]) (by norm_num [ρ₁, ρ₂]) cfg.lr st₀).trans herr₁_le
  have hbit :
      rk3AdamRollout cfg grad hmax atol ρ₁ 1 (st₀, cfg.lr) =
        rk3AdamRollout cfg grad hmax atol ρ₂ 1 (st₀, cfg.lr) :=
    rk3AdamRollout_bitIdentical_of_saturated cfg grad (st₀, cfg.lr) 1
      (by rw [hlr]; norm_num) (by rw [hlr]; norm_num)
      (by change cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num)
      (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp only [rk3AdamRollout_zero]
        exact ⟨herr₁_pos, herr₁_le⟩)
      (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp only [rk3AdamRollout_zero]
        exact ⟨herr₂_pos, herr₂_le⟩)
  have hhmax_eq : (rk3AdamRollout cfg grad hmax atol ρ₁ 1 (st₀, cfg.lr)).2 = hmax := by
    rw [rk3AdamRollout_succ, rk3AdamRollout_zero, rk3AdamStep_snd,
      controllerNextStep_eq_min_two_mul herr₁_pos herr₁_le (by rw [hlr]; norm_num),
      min_eq_left le_rfl]
  exact ⟨herr₁_pos, herr₁_le, herr₂_pos, herr₂_le, hbit, hhmax_eq⟩

end Papers.arxiv_2607_14516

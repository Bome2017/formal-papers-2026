module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.StrictPartitions

/-!
# Strict-Partition Calibration and Vershik's Limit Shape (Example 8, Part 2)

This module formalizes the calibration asymptotics, loop-iteration scaling, and Vershik limit
shape of Section 4, Example 8 (, `main.tex`, lines 252–271, Figure 1
`part1.png`/`part2.png`) of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets*
(`arXiv:2601.09508v3`).

We formalize:
1. **Calibration constants and parameter schedule**: `vershikConstant = √12 / π`,
   `vershikCalibConstant = 12 / π^2 = vershikConstant ^ 2`, and the Boltzmann calibration schedule
   `strictPartitionCalibZ eN = exp(-1 / √(vershikCalibConstant * eN))`
   (`tendsto_strictPartitionCalibZ_atTop`).
2. **Expected size and loop-iteration asymptotics**: calibration of the Boltzmann expected size
   `boltzmannExpectedSize (powersetSize id) (strictPartitionCalibZ eN) ~ eN`
   (`boltzmannExpectedSize_calib_isEquivalent`, `tendsto_boltzmannExpectedSize_calib_div`),
   expected loop-iteration asymptotics with respect to `eN → ∞`
   (`strictPartitionLambdaBar_exp_isEquivalent`, `strictPartitionLambdaBar_calib_isEquivalent`,
   `strictPartitionLambdaBar_calib_isEquivalent_mul_sqrt`), and directly with respect to the
   Boltzmann expected size as `z → 1⁻` (`strictPartitionLambdaBar_isEquivalent_expectedSize`).
3. **Vershik's limit shape**: `vershikLimitShape`, the implicit curve equivalence
   `vershikLimitShape_eq_iff`, the two-sided Young diagram bounds
   `strictPartitionExpectedYoungDiagram_bounds`, and pointwise convergence of the rescaled expected
   Young diagram `strictPartitionRescaledExpectedYoungDiagram` under `strictPartitionCalibZ` to
   `vershikLimitShape` on `[0, ∞)` (`tendsto_strictPartitionRescaledExpectedYoungDiagram_exp`,
   `tendsto_strictPartitionRescaledExpectedYoungDiagram_calib`).

## Main declarations

* `Papers.arxiv_2601_09508.vershikConstant`,
  `Papers.arxiv_2601_09508.vershikCalibConstant`,
  `Papers.arxiv_2601_09508.strictPartitionCalibZ`,
  `Papers.arxiv_2601_09508.tendsto_strictPartitionCalibZ_atTop`.
* `Papers.arxiv_2601_09508.boltzmannExpectedSize_calib_isEquivalent`,
  `Papers.arxiv_2601_09508.tendsto_boltzmannExpectedSize_calib_div`,
  `Papers.arxiv_2601_09508.strictPartitionLambdaBar_exp_isEquivalent`,
  `Papers.arxiv_2601_09508.strictPartitionLambdaBar_calib_isEquivalent`,
  `Papers.arxiv_2601_09508.strictPartitionLambdaBar_calib_isEquivalent_mul_sqrt`,
  `Papers.arxiv_2601_09508.strictPartitionLambdaBar_isEquivalent_expectedSize`.
* `Papers.arxiv_2601_09508.vershikLimitShape`,
  `Papers.arxiv_2601_09508.vershikLimitShape_eq_iff`,
  `Papers.arxiv_2601_09508.strictPartitionRescaledExpectedYoungDiagram`,
  `Papers.arxiv_2601_09508.strictPartitionExpectedYoungDiagram_bounds`,
  `Papers.arxiv_2601_09508.tendsto_strictPartitionRescaledExpectedYoungDiagram_exp`,
  `Papers.arxiv_2601_09508.tendsto_strictPartitionRescaledExpectedYoungDiagram_calib`.

## Source correspondence

* Section 4, Example 8 (, `main.tex`, lines 252–271) ↔
  `vershikConstant`, `vershikCalibConstant`, `strictPartitionCalibZ`,
  `boltzmannExpectedSize_calib_isEquivalent`, `tendsto_boltzmannExpectedSize_calib_div`,
  `strictPartitionLambdaBar_calib_isEquivalent`,
  `strictPartitionLambdaBar_isEquivalent_expectedSize`, `vershikLimitShape`,
  `vershikLimitShape_eq_iff`, `tendsto_strictPartitionRescaledExpectedYoungDiagram_calib`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Calibration constants and schedules -/

/-- The Vershik limit-shape constant `√12 / π`. -/
def vershikConstant : ℝ := Real.sqrt 12 / Real.pi

theorem vershikConstant_def : vershikConstant = Real.sqrt 12 / Real.pi := (rfl)

/-- `vershikConstant` is strictly positive. -/
theorem vershikConstant_pos : 0 < vershikConstant :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos

/-- `vershikConstant` is nonzero. -/
theorem vershikConstant_ne_zero : vershikConstant ≠ 0 := vershikConstant_pos.ne'

/-- The calibration constant `c = 12 / π^2 = (√12 / π)^2`. -/
def vershikCalibConstant : ℝ := 12 / Real.pi ^ 2

theorem vershikCalibConstant_def : vershikCalibConstant = 12 / Real.pi ^ 2 := (rfl)

/-- `vershikCalibConstant` is strictly positive. -/
theorem vershikCalibConstant_pos : 0 < vershikCalibConstant :=
  div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)

/-- `vershikCalibConstant = vershikConstant ^ 2`. -/
theorem vershikCalibConstant_eq_sq : vershikCalibConstant = vershikConstant ^ 2 := by
  rw [vershikCalibConstant_def, vershikConstant_def, div_pow, Real.sq_sqrt (by norm_num)]

@[simp, grind =]
theorem sqrt_vershikCalibConstant : Real.sqrt vershikCalibConstant = vershikConstant := by
  rw [vershikCalibConstant_eq_sq, Real.sqrt_sq vershikConstant_pos.le]

/-- Boltzmann calibration parameter `z = exp(-1 / √(c * eN)) = exp(-π / √(12 * eN))`
with `c = 12 / π^2`. -/
def strictPartitionCalibZ (eN : ℝ) : ℝ :=
  Real.exp (- (1 / Real.sqrt (vershikCalibConstant * eN)))

theorem strictPartitionCalibZ_def (eN : ℝ) :
    strictPartitionCalibZ eN = Real.exp (- (1 / Real.sqrt (vershikCalibConstant * eN))) := (rfl)

/-- `strictPartitionCalibZ eN > 0`. -/
theorem strictPartitionCalibZ_pos (eN : ℝ) : 0 < strictPartitionCalibZ eN := Real.exp_pos _

/-- For `0 < eN`, `strictPartitionCalibZ eN < 1`. -/
theorem strictPartitionCalibZ_lt_one {eN : ℝ} (heN : 0 < eN) : strictPartitionCalibZ eN < 1 := by
  rw [strictPartitionCalibZ_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos vershikCalibConstant_pos heN))

private lemma tendsto_inv_sqrt_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun eN : ℝ ↦ 1 / Real.sqrt (c * eN)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun eN : ℝ ↦ c * eN) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
  have h2 : Tendsto (fun eN : ℝ ↦ Real.sqrt (c * eN)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h2

private lemma tendsto_exp_neg_inv_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun eN : ℝ ↦ Real.exp (- (1 / Real.sqrt (c * eN)))) atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, (eventually_gt_atTop 0).mono fun eN heN ↦ ?_⟩
  · have h0 : Tendsto (fun eN : ℝ ↦ - (1 / Real.sqrt (c * eN))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_sqrt_const_mul_atTop hc).neg
    have hexp : Tendsto (fun eN : ℝ ↦ Real.exp (- (1 / Real.sqrt (c * eN))))
        atTop (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at hexp
  · rw [Set.mem_Iio, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hc heN))

/-- As `eN → ∞`, `strictPartitionCalibZ eN → 1⁻`. -/
theorem tendsto_strictPartitionCalibZ_atTop :
    Tendsto strictPartitionCalibZ atTop (𝓝[<] 1) := by
  rw [funext strictPartitionCalibZ_def]
  exact tendsto_exp_neg_inv_sqrt_atTop vershikCalibConstant_pos

/-! ### Expected size calibration and loop-iteration asymptotics -/

private lemma boltzmannExpectedSize_exp_isEquivalent {c : ℝ} (hc : 0 < c) :
    (fun eN : ℝ ↦
      boltzmannExpectedSize (powersetSize (id : ℕ → ℕ))
        (Real.exp (- (1 / Real.sqrt (c * eN))))) ~[atTop]
      fun eN : ℝ ↦ (Real.pi ^ 2 / 12) * c * eN := by
  have hcomp := boltzmannExpectedSize_strictPartition_isEquivalent.comp_tendsto
    (tendsto_exp_neg_inv_sqrt_atTop hc)
  have hg0 := tendsto_inv_sqrt_const_mul_atTop hc
  have hgnz : ∀ᶠ eN : ℝ in atTop, (1 / Real.sqrt (c * eN)) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun eN heN ↦
      one_div_ne_zero (Real.sqrt_pos.mpr (mul_pos hc heN)).ne'
  have hsub := isEquivalent_one_sub_exp_neg hg0 hgnz
  have hsq : (fun eN : ℝ ↦ (1 - Real.exp (- (1 / Real.sqrt (c * eN)))) ^ 2) ~[atTop]
      fun eN ↦ 1 / (c * eN) := by
    refine (hsub.pow 2).congr_right ((eventually_gt_atTop 0).mono fun eN heN ↦ ?_)
    dsimp
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hc heN).le]
  have hden :
      (fun eN : ℝ ↦ Real.pi ^ 2 / (12 * (1 - Real.exp (- (1 / Real.sqrt (c * eN)))) ^ 2)) ~[atTop]
        fun eN ↦ (Real.pi ^ 2 / 12) * c * eN :=
    (((IsEquivalent.refl (u := fun _ : ℝ ↦ Real.pi ^ 2 / 12)).div hsq).congr_left
      (Eventually.of_forall fun eN ↦ by dsimp; rw [div_div])).congr_right
      (Eventually.of_forall fun eN ↦ by dsimp; rw [div_div_eq_mul_div, div_one]; ring)
  exact hcomp.trans hden

/-- Under `strictPartitionCalibZ` (`c = 12 / π^2`), the Boltzmann expected size satisfies
`𝔼_{strictPartitionCalibZ eN}(N) ~ eN` as `eN → ∞`. -/
theorem boltzmannExpectedSize_calib_isEquivalent :
    (fun eN : ℝ ↦
      boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) (strictPartitionCalibZ eN)) ~[atTop]
      id := by
  refine (boltzmannExpectedSize_exp_isEquivalent vershikCalibConstant_pos).congr_right ?_
  refine Eventually.of_forall fun eN ↦ ?_
  rw [vershikCalibConstant_def]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  dsimp
  field_simp

/-- Under `strictPartitionCalibZ` (`c = 12 / π^2`), the ratio
`𝔼_{strictPartitionCalibZ eN}(N) / eN` converges to `1` as `eN → ∞`. -/
theorem tendsto_boltzmannExpectedSize_calib_div :
    Tendsto (fun eN : ℝ ↦
      boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) (strictPartitionCalibZ eN) / eN)
      atTop (𝓝 1) := by
  have h0 := Asymptotics.IsLittleO.tendsto_div_nhds_zero
    boltzmannExpectedSize_calib_isEquivalent
  have h1 := h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono fun eN heN ↦ ?_)
  dsimp [Function.comp_def]
  field_simp [heN.ne']
  ring

/-- For `c > 0`, calibrating `z = exp(-1 / √(c * eN))` gives `λ̄ = 1 / (1 - z) ~ √(c * eN)` as
`eN → ∞`. -/
theorem strictPartitionLambdaBar_exp_isEquivalent {c : ℝ} (hc : 0 < c) :
    (fun eN : ℝ ↦ strictPartitionLambdaBar (Real.exp (- (1 / Real.sqrt (c * eN))))) ~[atTop]
      fun eN ↦ Real.sqrt (c * eN) := by
  have hg0 := tendsto_inv_sqrt_const_mul_atTop hc
  have hgnz : ∀ᶠ eN : ℝ in atTop, (1 / Real.sqrt (c * eN)) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun eN heN ↦
      one_div_ne_zero (Real.sqrt_pos.mpr (mul_pos hc heN)).ne'
  simp_rw [strictPartitionLambdaBar_def]
  refine (IsEquivalent.refl.div (isEquivalent_one_sub_exp_neg hg0 hgnz)).congr_right ?_
  exact (eventually_gt_atTop 0).mono fun _ _ ↦ by simp

/-- Under `strictPartitionCalibZ`, `λ̄ ~ √(c * eN)` as `eN → ∞`. -/
theorem strictPartitionLambdaBar_calib_isEquivalent :
    (fun eN : ℝ ↦ strictPartitionLambdaBar (strictPartitionCalibZ eN)) ~[atTop]
      fun eN ↦ Real.sqrt (vershikCalibConstant * eN) :=
  strictPartitionLambdaBar_exp_isEquivalent vershikCalibConstant_pos

/-- Under `strictPartitionCalibZ`, `λ̄ ~ (√12 / π) * √eN` as `eN → ∞`. -/
theorem strictPartitionLambdaBar_calib_isEquivalent_mul_sqrt :
    (fun eN : ℝ ↦ strictPartitionLambdaBar (strictPartitionCalibZ eN)) ~[atTop]
      fun eN ↦ vershikConstant * Real.sqrt eN := by
  refine strictPartitionLambdaBar_calib_isEquivalent.congr_right ?_
  refine (eventually_ge_atTop 0).mono fun eN _ ↦ ?_
  dsimp
  rw [Real.sqrt_mul vershikCalibConstant_pos.le, sqrt_vershikCalibConstant]

/-- As `z → 1⁻`, the expected loop count `strictPartitionLambdaBar z = 1 / (1 - z)` is
asymptotically equivalent to
`√(vershikCalibConstant * boltzmannExpectedSize (powersetSize id) z)` (equivalently
`vershikConstant * √(boltzmannExpectedSize (powersetSize id) z)`). -/
theorem strictPartitionLambdaBar_isEquivalent_expectedSize :
    strictPartitionLambdaBar ~[𝓝[<] 1]
      fun z : ℝ ↦ Real.sqrt
        (vershikCalibConstant * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z) := by
  refine isEquivalent_of_tendsto_one ?_
  have hlim := tendsto_one_sub_sq_mul_boltzmannExpectedSize_strictPartition
  have hprod : Tendsto (fun z : ℝ ↦
      vershikCalibConstant * ((1 - z) ^ 2 * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z))
      (𝓝[<] 1) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := vershikCalibConstant)).mul hlim
    have hval : vershikCalibConstant * (Real.pi ^ 2 / 12) = 1 := by
      rw [vershikCalibConstant_def]
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp
    rwa [hval] at h1
  have hsqrt : Tendsto (fun z : ℝ ↦
      (Real.sqrt (vershikCalibConstant *
        ((1 - z) ^ 2 * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z)))⁻¹)
      (𝓝[<] 1) (𝓝 1) := by
    have hs := (Real.continuous_sqrt.tendsto 1).comp hprod
    rw [Real.sqrt_one] at hs
    simpa using hs.inv₀ one_ne_zero
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  dsimp [Function.comp_def]
  rw [strictPartitionLambdaBar_def]
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have hcalc : vershikCalibConstant *
      ((1 - z) ^ 2 * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z) =
      (1 - z) ^ 2 *
        (vershikCalibConstant * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z) := by ring
  rw [hcalc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1z_pos.le]
  field_simp

/-! ### Vershik's limit shape and rescaled Young diagram convergence -/

/-- Vershik's limit-shape curve `y = (√12 / π) * log (1 + exp(-π * x / √12))` for strict
partitions. -/
def vershikLimitShape (x : ℝ) : ℝ :=
  vershikConstant * Real.log (1 + Real.exp (- (Real.pi * x / Real.sqrt 12)))

theorem vershikLimitShape_def (x : ℝ) :
    vershikLimitShape x =
      vershikConstant * Real.log (1 + Real.exp (- (Real.pi * x / Real.sqrt 12))) := (rfl)

/-- Rewriting `vershikLimitShape` in terms of `x / vershikConstant`. -/
theorem vershikLimitShape_eq_div_vershikConstant (x : ℝ) :
    vershikLimitShape x =
      vershikConstant * Real.log (1 + Real.exp (- (x / vershikConstant))) := by
  rw [vershikLimitShape_def, vershikConstant_def, div_div_eq_mul_div, mul_comm x Real.pi]

/-- `vershikLimitShape x > 0` for all `x : ℝ`. -/
theorem vershikLimitShape_pos (x : ℝ) : 0 < vershikLimitShape x := by
  rw [vershikLimitShape_def]
  exact mul_pos vershikConstant_pos
    (Real.log_pos (by linarith [Real.exp_pos (- (Real.pi * x / Real.sqrt 12))]))

@[simp, grind =]
theorem vershikLimitShape_zero : vershikLimitShape 0 = vershikConstant * Real.log 2 := by
  rw [vershikLimitShape_def]; simp [one_add_one_eq_two]

/-- `vershikLimitShape` is antitone on `ℝ`. -/
theorem vershikLimitShape_antitone : Antitone vershikLimitShape := by
  intro x y hxy
  rw [vershikLimitShape_eq_div_vershikConstant, vershikLimitShape_eq_div_vershikConstant]
  refine mul_le_mul_of_nonneg_left ?_ vershikConstant_pos.le
  refine Real.log_le_log (by positivity) ?_
  gcongr
  exact vershikConstant_pos.le

/-- Vershik's implicit equation `exp(π * y / √12) = 1 + exp(-π * x / √12)` holds if and only if
`y = vershikLimitShape x`. -/
theorem vershikLimitShape_eq_iff (x y : ℝ) :
    Real.exp (Real.pi * y / Real.sqrt 12) = 1 + Real.exp (- (Real.pi * x / Real.sqrt 12)) ↔
      y = vershikLimitShape x := by
  have hpos : 0 < 1 + Real.exp (- (Real.pi * x / Real.sqrt 12)) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [← Real.exp_log hpos, Real.exp_eq_exp, vershikLimitShape_def, vershikConstant_def]
  constructor
  · intro h
    calc
      y = (Real.sqrt 12 / Real.pi) * (Real.pi * y / Real.sqrt 12) := by field_simp
      _ = (Real.sqrt 12 / Real.pi) * Real.log (1 + Real.exp (- (Real.pi * x / Real.sqrt 12))) := by
        rw [h]
  · intro h; rw [h]; field_simp

/-- The rescaled expected Young diagram `(1 / √eN) * 𝔼_z[Y(√eN * x)]`. -/
def strictPartitionRescaledExpectedYoungDiagram (eN z x : ℝ) : ℝ :=
  (1 / Real.sqrt eN) * strictPartitionExpectedYoungDiagram z (Real.sqrt eN * x)

theorem strictPartitionRescaledExpectedYoungDiagram_def (eN z x : ℝ) :
    strictPartitionRescaledExpectedYoungDiagram eN z x =
      (1 / Real.sqrt eN) * strictPartitionExpectedYoungDiagram z (Real.sqrt eN * x) := (rfl)

private lemma antitone_exp_neg_div_one_add_exp_neg :
    Antitone (fun u : ℝ ↦ Real.exp (-u) / (1 + Real.exp (-u))) := by
  intro u v huv
  have hu : 0 < 1 + Real.exp (-u) := by positivity
  have hv : 0 < 1 + Real.exp (-v) := by positivity
  rw [div_le_div_iff₀ hv hu]
  linarith [Real.exp_le_exp.mpr (neg_le_neg huv)]

private lemma antitone_log_one_add_exp_neg :
    Antitone (fun u : ℝ ↦ Real.log (1 + Real.exp (-u))) := by
  intro u v huv
  refine Real.log_le_log (by positivity) ?_
  gcongr

private lemma hasDerivAt_neg_log_one_add_exp_neg (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -Real.log (1 + Real.exp (-w)))
      (Real.exp (-u) / (1 + Real.exp (-u))) u := by
  have h1 : HasDerivAt (fun w : ℝ ↦ -w) (-1) u := by convert (hasDerivAt_id u).neg with x; rfl
  have h2 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (Real.exp (-u) * (-1)) u := h1.exp
  have h3 : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (-w)) (0 + Real.exp (-u) * (-1)) u :=
    (hasDerivAt_const u (1 : ℝ)).add h2
  convert (h3.log (by positivity)).neg using 1
  ring

private lemma log_one_add_exp_neg_sub_bounds {a b : ℝ} (hab : a < b) :
    (b - a) * (Real.exp (-b) / (1 + Real.exp (-b))) ≤
        Real.log (1 + Real.exp (-a)) - Real.log (1 + Real.exp (-b)) ∧
      Real.log (1 + Real.exp (-a)) - Real.log (1 + Real.exp (-b)) ≤
        (b - a) * (Real.exp (-a) / (1 + Real.exp (-a))) := by
  have hcont : ContinuousOn (fun w : ℝ ↦ -Real.log (1 + Real.exp (-w))) (Icc a b) :=
    fun w _ ↦ (hasDerivAt_neg_log_one_add_exp_neg w).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Ioo a b, HasDerivAt (fun w : ℝ ↦ -Real.log (1 + Real.exp (-w)))
      (Real.exp (-w) / (1 + Real.exp (-w))) w :=
    fun w _ ↦ hasDerivAt_neg_log_one_add_exp_neg w
  obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope
    (fun w : ℝ ↦ -Real.log (1 + Real.exp (-w)))
    (fun w : ℝ ↦ Real.exp (-w) / (1 + Real.exp (-w))) hab hcont hderiv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : Real.log (1 + Real.exp (-a)) - Real.log (1 + Real.exp (-b)) =
      (b - a) * (Real.exp (-c) / (1 + Real.exp (-c))) := by
    have hc' := (eq_div_iff hba.ne').mp hc; linarith
  rw [hdiff]
  exact ⟨mul_le_mul_of_nonneg_left (antitone_exp_neg_div_one_add_exp_neg hcb.le) hba.le,
    mul_le_mul_of_nonneg_left (antitone_exp_neg_div_one_add_exp_neg hac.le) hba.le⟩

private lemma summable_exp_neg_div_one_add_exp_neg {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun k : ℕ ↦
      Real.exp (- (((m + k : ℕ) : ℝ) * t)) / (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t)))) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-t)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hle1 : Real.exp (- (((m + k : ℕ) : ℝ) * t)) /
      (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t))) ≤ Real.exp (- (((m + k : ℕ) : ℝ) * t)) :=
    div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (- (((m + k : ℕ) : ℝ) * t))])
  refine hle1.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hmk : (k : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k m
  nlinarith

private lemma hasSum_log_one_add_exp_neg_diff {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun k : ℕ ↦
      Real.log (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t))) -
        Real.log (1 + Real.exp (- (((m + (k + 1) : ℕ) : ℝ) * t))))
      (Real.log (1 + Real.exp (- ((m : ℝ) * t)))) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [← Nat.add_assoc]
    have hsum : ∀ N : ℕ,
        (∑ k ∈ Finset.range N,
          (Real.log (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t))) -
            Real.log (1 + Real.exp (- (((m + k + 1 : ℕ) : ℝ) * t))))) =
          Real.log (1 + Real.exp (- ((m : ℝ) * t))) -
            Real.log (1 + Real.exp (- (((m + N : ℕ) : ℝ) * t))) := fun N ↦ by
      simpa [Nat.add_assoc] using Finset.sum_range_sub'
        (fun k : ℕ ↦ Real.log (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t)))) N
    simp_rw [hsum]
    have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (- (((m + N : ℕ) : ℝ) * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((m + N : ℕ) : ℝ) * t) atTop atTop := by
        refine Tendsto.atTop_mul_const ht ?_
        have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat m)
        simpa [Function.comp_def, Nat.add_comm] using hcast
      simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have hlog0 : Tendsto (fun N : ℕ ↦ Real.log (1 + Real.exp (- (((m + N : ℕ) : ℝ) * t))))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ ↦ 1 + Real.exp (- (((m + N : ℕ) : ℝ) * t)))
          atTop (𝓝 (1 + 0)) := (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
      rw [add_zero] at h2
      simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h2)
    simpa using (tendsto_const_nhds (x := Real.log (1 + Real.exp (- ((m : ℝ) * t))))).sub hlog0
  · refine ((summable_exp_neg_div_one_add_exp_neg ht m).mul_left t).of_nonneg_of_le
      (fun k ↦ norm_nonneg _) fun k ↦ ?_
    have hab : ((m + k : ℕ) : ℝ) * t < ((m + (k + 1) : ℕ) : ℝ) * t :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (m + k)) ht
    have hb := log_one_add_exp_neg_sub_bounds hab
    have hpos : 0 ≤ Real.log (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t))) -
        Real.log (1 + Real.exp (- (((m + (k + 1) : ℕ) : ℝ) * t))) := by
      refine le_trans ?_ hb.1
      have : 0 ≤ ((m + (k + 1) : ℕ) : ℝ) * t - ((m + k : ℕ) : ℝ) * t := sub_nonneg.mpr hab.le
      positivity
    rw [Real.norm_of_nonneg hpos]
    have hdiff : ((m + (k + 1) : ℕ) : ℝ) * t - ((m + k : ℕ) : ℝ) * t = t := by push_cast; ring
    exact hb.2.trans_eq (by rw [hdiff])

private lemma strictPartitionExpectedYoungDiagram_eq_tsum_ceil {t : ℝ} (ht : 0 < t) (x : ℝ) :
    strictPartitionExpectedYoungDiagram (Real.exp (-t)) x =
      ∑' k : ℕ,
        Real.exp (- (((Nat.ceil x + k : ℕ) : ℝ) * t)) /
          (1 + Real.exp (- (((Nat.ceil x + k : ℕ) : ℝ) * t))) := by
  rw [strictPartitionExpectedYoungDiagram_def]
  set m := Nat.ceil x
  let f : ℕ → ℝ := fun n ↦
    if x ≤ (n : ℝ) then (Real.exp (-t)) ^ n / (1 + (Real.exp (-t)) ^ n) else 0
  have hf : Summable f := by
    refine (summable_exp_neg_div_one_add_exp_neg ht 0).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp [f]; split_ifs <;> positivity
    · dsimp [f]
      have hpow : (Real.exp (-t)) ^ n = Real.exp (- (((0 + n : ℕ) : ℝ) * t)) := by
        rw [zero_add, ← Real.exp_nat_mul]; ring_nf
      split_ifs
      · rw [hpow]
      · positivity
  rw [← Summable.sum_add_tsum_nat_add m hf]
  have hrange : ∑ n ∈ Finset.range m, f n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hnx : ¬ x ≤ (n : ℝ) := fun hle ↦ hn.not_ge (Nat.ceil_le.mpr hle)
    simp [f, hnx]
  rw [hrange, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hle : x ≤ ((k + m : ℕ) : ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_add_left m k)
  have hpow : (Real.exp (-t)) ^ (k + m) = Real.exp (- (((m + k : ℕ) : ℝ) * t)) := by
    rw [Nat.add_comm k m, ← Real.exp_nat_mul]; ring_nf
  dsimp [f]
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle), hpow]

/-- Two-sided logarithmic bounds on `t * 𝔼_{exp(-t)}[Y(x)]` for `t > 0` and `x ≥ 0`. -/
theorem strictPartitionExpectedYoungDiagram_bounds {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    Real.log (1 + Real.exp (- ((x + 1) * t))) ≤
        t * strictPartitionExpectedYoungDiagram (Real.exp (-t)) x ∧
      t * strictPartitionExpectedYoungDiagram (Real.exp (-t)) x ≤
        Real.log (1 + Real.exp (- (x * t))) + t := by
  set m := Nat.ceil x
  rw [strictPartitionExpectedYoungDiagram_eq_tsum_ceil ht x, ← tsum_mul_left]
  have hsum_term : Summable (fun k : ℕ ↦
      t * (Real.exp (- (((m + k : ℕ) : ℝ) * t)) /
        (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t))))) :=
    (summable_exp_neg_div_one_add_exp_neg ht m).mul_left t
  have hhasSum_diff := hasSum_log_one_add_exp_neg_diff ht m
  constructor
  · have hle_m : Real.log (1 + Real.exp (- ((m : ℝ) * t))) ≤
        ∑' k : ℕ, t * (Real.exp (- (((m + k : ℕ) : ℝ) * t)) /
          (1 + Real.exp (- (((m + k : ℕ) : ℝ) * t)))) := by
      rw [← hhasSum_diff.tsum_eq]
      refine hhasSum_diff.summable.tsum_le_tsum (fun k ↦ ?_) hsum_term
      have hab : ((m + k : ℕ) : ℝ) * t < ((m + (k + 1) : ℕ) : ℝ) * t :=
        mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (m + k)) ht
      have hb := (log_one_add_exp_neg_sub_bounds hab).2
      have hdiff : ((m + (k + 1) : ℕ) : ℝ) * t - ((m + k : ℕ) : ℝ) * t = t := by push_cast; ring
      exact hb.trans_eq (by rw [hdiff])
    exact (antitone_log_one_add_exp_neg
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le ht.le)).trans hle_m
  · rw [← Summable.sum_add_tsum_nat_add 1 hsum_term, Finset.sum_range_one]
    have h0 : t * (Real.exp (- (((m + 0 : ℕ) : ℝ) * t)) /
        (1 + Real.exp (- (((m + 0 : ℕ) : ℝ) * t)))) ≤ t :=
      mul_le_of_le_one_right ht.le
        (div_le_one_of_le₀ (by linarith [Real.exp_pos (- (((m + 0 : ℕ) : ℝ) * t))])
          (by positivity))
    have htail : (∑' k : ℕ, t * (Real.exp (- (((m + (k + 1) : ℕ) : ℝ) * t)) /
        (1 + Real.exp (- (((m + (k + 1) : ℕ) : ℝ) * t))))) ≤
        Real.log (1 + Real.exp (- ((m : ℝ) * t))) := by
      rw [← hhasSum_diff.tsum_eq]
      refine (hsum_term.comp_injective (add_left_injective 1)).tsum_le_tsum
        (fun k ↦ ?_) hhasSum_diff.summable
      have hab : ((m + k : ℕ) : ℝ) * t < ((m + (k + 1) : ℕ) : ℝ) * t :=
        mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (m + k)) ht
      have hb := (log_one_add_exp_neg_sub_bounds hab).1
      have hdiff : ((m + (k + 1) : ℕ) : ℝ) * t - ((m + k : ℕ) : ℝ) * t = t := by push_cast; ring
      rwa [hdiff] at hb
    have hm_le : Real.log (1 + Real.exp (- ((m : ℝ) * t))) ≤
        Real.log (1 + Real.exp (- (x * t))) :=
      antitone_log_one_add_exp_neg (mul_le_mul_of_nonneg_right (Nat.le_ceil x) ht.le)
    linarith

/-- For `c > 0` and `x ≥ 0`, the rescaled expected Young diagram under `z = exp(-1 / √(c * eN))`
converges as `eN → ∞` to `√c * log (1 + exp(-x / √c))`. -/
theorem tendsto_strictPartitionRescaledExpectedYoungDiagram_exp {c x : ℝ}
    (hc : 0 < c) (hx : 0 ≤ x) :
    Tendsto (fun eN : ℝ ↦
      strictPartitionRescaledExpectedYoungDiagram eN
        (Real.exp (- (1 / Real.sqrt (c * eN)))) x)
      atTop (𝓝 (Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))))) := by
  have hlow_lim : Tendsto (fun eN : ℝ ↦
      Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c + 1 / Real.sqrt (c * eN)))))
      atTop (𝓝 (Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))))) := by
    have h1 : Tendsto (fun eN : ℝ ↦ x / Real.sqrt c + 1 / Real.sqrt (c * eN))
        atTop (𝓝 (x / Real.sqrt c + 0)) :=
      (tendsto_const_nhds (x := x / Real.sqrt c)).add (tendsto_inv_sqrt_const_mul_atTop hc)
    rw [add_zero] at h1
    have h2 : Tendsto (fun eN : ℝ ↦ 1 + Real.exp (- (x / Real.sqrt c + 1 / Real.sqrt (c * eN))))
        atTop (𝓝 (1 + Real.exp (- (x / Real.sqrt c)))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add ((Real.continuous_exp.tendsto _).comp h1.neg)
    exact (tendsto_const_nhds (x := Real.sqrt c)).mul
      (((Real.continuousAt_log (by positivity)).tendsto).comp h2)
  have hhigh_lim : Tendsto (fun eN : ℝ ↦
      Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))) + 1 / Real.sqrt eN)
      atTop (𝓝 (Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))))) := by
    have hinv : Tendsto (fun eN : ℝ ↦ 1 / Real.sqrt eN) atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_const_mul_atTop one_pos
    simpa using (tendsto_const_nhds
      (x := Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))))).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · refine (eventually_gt_atTop 0).mono fun eN heN ↦ ?_
    have ht : 0 < 1 / Real.sqrt (c * eN) := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hc heN))
    have hX : 0 ≤ Real.sqrt eN * x := mul_nonneg (Real.sqrt_nonneg eN) hx
    have hmul := mul_le_mul_of_nonneg_left
      (strictPartitionExpectedYoungDiagram_bounds ht hX).1 (Real.sqrt_nonneg c)
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hse : Real.sqrt eN ≠ 0 := (Real.sqrt_pos.mpr heN).ne'
    have hscale : Real.sqrt c * ((1 / Real.sqrt (c * eN)) *
        strictPartitionExpectedYoungDiagram (Real.exp (- (1 / Real.sqrt (c * eN))))
          (Real.sqrt eN * x)) =
        strictPartitionRescaledExpectedYoungDiagram eN
          (Real.exp (- (1 / Real.sqrt (c * eN)))) x := by
      rw [strictPartitionRescaledExpectedYoungDiagram_def, Real.sqrt_mul hc.le]; field_simp
    have harg : (Real.sqrt eN * x + 1) * (1 / Real.sqrt (c * eN)) =
        x / Real.sqrt c + 1 / Real.sqrt (c * eN) := by
      rw [add_mul, one_mul, Real.sqrt_mul hc.le]; congr 1; field_simp
    rwa [hscale, harg] at hmul
  · refine (eventually_gt_atTop 0).mono fun eN heN ↦ ?_
    have ht : 0 < 1 / Real.sqrt (c * eN) := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hc heN))
    have hX : 0 ≤ Real.sqrt eN * x := mul_nonneg (Real.sqrt_nonneg eN) hx
    have hmul := mul_le_mul_of_nonneg_left
      (strictPartitionExpectedYoungDiagram_bounds ht hX).2 (Real.sqrt_nonneg c)
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hse : Real.sqrt eN ≠ 0 := (Real.sqrt_pos.mpr heN).ne'
    have hscale : Real.sqrt c * ((1 / Real.sqrt (c * eN)) *
        strictPartitionExpectedYoungDiagram (Real.exp (- (1 / Real.sqrt (c * eN))))
          (Real.sqrt eN * x)) =
        strictPartitionRescaledExpectedYoungDiagram eN
          (Real.exp (- (1 / Real.sqrt (c * eN)))) x := by
      rw [strictPartitionRescaledExpectedYoungDiagram_def, Real.sqrt_mul hc.le]; field_simp
    have harg : (Real.sqrt eN * x) * (1 / Real.sqrt (c * eN)) = x / Real.sqrt c := by
      rw [Real.sqrt_mul hc.le]; field_simp
    have hrhs : Real.sqrt c * (Real.log (1 + Real.exp (- (x / Real.sqrt c))) +
        1 / Real.sqrt (c * eN)) =
        Real.sqrt c * Real.log (1 + Real.exp (- (x / Real.sqrt c))) + 1 / Real.sqrt eN := by
      rw [mul_add, Real.sqrt_mul hc.le]; congr 1; field_simp
    rwa [hscale, harg, hrhs] at hmul

/-- Under `strictPartitionCalibZ` (`c = 12 / π^2`), the rescaled expected Young diagram
converges pointwise on `[0, ∞)` to Vershik's limit shape `vershikLimitShape x`. -/
theorem tendsto_strictPartitionRescaledExpectedYoungDiagram_calib {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun eN : ℝ ↦
      strictPartitionRescaledExpectedYoungDiagram eN (strictPartitionCalibZ eN) x)
      atTop (𝓝 (vershikLimitShape x)) := by
  have h := tendsto_strictPartitionRescaledExpectedYoungDiagram_exp vershikCalibConstant_pos hx
  rwa [sqrt_vershikCalibConstant, ← vershikLimitShape_eq_div_vershikConstant] at h

end Papers.arxiv_2601_09508

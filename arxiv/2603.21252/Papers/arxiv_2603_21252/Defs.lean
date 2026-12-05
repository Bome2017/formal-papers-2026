module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for `arXiv:2603.21252v1`

This module defines the continuous and discrete Hardy operators, their modified counterparts,
perturbation kernels/sequences, and the symmetric logarithmic weight from Owusu-Ensaw, Sehba,
and Tweneboanah (`arXiv:2603.21252v1`), strictly inside `namespace Papers.arxiv_2603_21252`.

## Main declarations

- Continuous averaging Hardy operators: `hardyAvgOp`, `eHardyAvgOp`, `continuousOn_hardyAvgOp_Ioi`,
  `measurable_eHardyAvgOp`
- Continuous perturbation kernel, modified Hardy operator, and logarithmic weight:
  `hardyPerturbKernel`, `modifiedHardyOp`, `hardyLogWeight`, `hardyLogWeight_eq_log`,
  `two_mul_log_two_le_hardyLogWeight`
- Discrete Hardy operator, perturbation sequence, and modified discrete Hardy operator:
  `discreteHardyOp`, `discretePerturbSeq`, `discreteModifiedHardyOp`
-/

public section

namespace Papers.arxiv_2603_21252

open Filter Finset MeasureTheory Set Real
open scoped BigOperators ENNReal Topology

/-! ### Continuous Averaging Hardy Operators -/

/-- The continuous averaging Hardy operator `(\mathcal{Q} f)(x) = x⁻¹ ∫ s in (0, x), f s`. -/
noncomputable def hardyAvgOp (f : ℝ → ℝ) (x : ℝ) : ℝ := x⁻¹ * hardyOp f x

/-- The extended-nonnegative continuous averaging Hardy operator on `(0, ∞)`. -/
noncomputable def eHardyAvgOp (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal x⁻¹ * eHardyOp f x

theorem hardyAvgOp_def (f : ℝ → ℝ) (x : ℝ) : hardyAvgOp f x = x⁻¹ * hardyOp f x := by rfl

theorem eHardyAvgOp_def (f : ℝ → ℝ≥0∞) (x : ℝ) :
    eHardyAvgOp f x = ENNReal.ofReal x⁻¹ * eHardyOp f x := by rfl

@[simp]
theorem hardyAvgOp_of_nonpos (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : hardyAvgOp f x = 0 := by
  simp [hardyAvgOp_def, hardyOp_of_nonpos f hx]

@[simp]
theorem hardyAvgOp_zero (x : ℝ) : hardyAvgOp 0 x = 0 := by simp [hardyAvgOp_def]

@[simp]
theorem eHardyAvgOp_of_nonpos (f : ℝ → ℝ≥0∞) {x : ℝ} (hx : x ≤ 0) :
    eHardyAvgOp f x = 0 := by
  simp [eHardyAvgOp_def, eHardyOp_of_nonpos f hx]

@[simp]
theorem eHardyAvgOp_zero (x : ℝ) : eHardyAvgOp 0 x = 0 := by simp [eHardyAvgOp_def]

theorem hardyAvgOp_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hardyAvgOp (fun t ↦ c * f t) x = c * hardyAvgOp f x := by
  rw [hardyAvgOp_def, hardyOp_const_mul, hardyAvgOp_def]; ring

theorem mul_hardyAvgOp_eq_hardyOp (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    x * hardyAvgOp f x = hardyOp f x := by
  rw [hardyAvgOp_def, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

/-- If `f` is locally integrable on `(0, x)` for every `x > 0`, then `hardyAvgOp f` is
continuous on `(0, ∞)`. -/
theorem continuousOn_hardyAvgOp_Ioi {f : ℝ → ℝ} (hf : ∀ x > 0, IntegrableOn f (Ioo 0 x)) :
    ContinuousOn (hardyAvgOp f) (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  obtain ⟨b, hxb⟩ := exists_gt x
  have hIoo : IntegrableOn f (Ioc 0 b) :=
    (hf b (hx0.trans hxb)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hprim : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, f t) (uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rwa [uIcc_of_le (hx0.trans hxb).le, integrableOn_Icc_iff_integrableOn_Ioc])
  have heq : (fun y ↦ y⁻¹ * ∫ t in (0 : ℝ)..y, f t) =ᶠ[𝓝 x] hardyAvgOp f := by
    filter_upwards [Ioo_mem_nhds hx0 hxb] with y hy
    rw [hardyAvgOp_def, hardyOp_def, intervalIntegral.integral_of_le hy.1.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hmem : uIcc 0 b ∈ 𝓝 x := by rw [uIcc_of_le (hx0.trans hxb).le]; exact Icc_mem_nhds hx0 hxb
  exact (((continuousAt_inv₀ hx0.ne').mul
    ((hprim x (mem_of_mem_nhds hmem)).continuousAt hmem)).congr heq).continuousWithinAt

/-- Under local integrability on `(0, x)` for all `x > 0`, `hardyAvgOp f` is a.e. strongly
measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_hardyAvgOp_Ioi {f : ℝ → ℝ}
    (hf : ∀ x > 0, IntegrableOn f (Ioo 0 x)) :
    AEStronglyMeasurable (hardyAvgOp f) (volume.restrict (Ioi 0)) :=
  (continuousOn_hardyAvgOp_Ioi hf).aestronglyMeasurable measurableSet_Ioi

/-- Under local integrability on `(0, x)` for all `x > 0`, `hardyAvgOp f` is a.e. measurable on
`(0, ∞)`. -/
theorem aemeasurable_hardyAvgOp_Ioi {f : ℝ → ℝ}
    (hf : ∀ x > 0, IntegrableOn f (Ioo 0 x)) :
    AEMeasurable (hardyAvgOp f) (volume.restrict (Ioi 0)) :=
  (aestronglyMeasurable_hardyAvgOp_Ioi hf).aemeasurable

/-- If `f` is nonnegative on `(0, ∞)`, then `hardyAvgOp f x ≥ 0` for all `x : ℝ`. -/
theorem hardyAvgOp_nonneg {f : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) (x : ℝ) : 0 ≤ hardyAvgOp f x := by
  by_cases hx : x ≤ 0
  · rw [hardyAvgOp_of_nonpos f hx]
  · push Not at hx; rw [hardyAvgOp_def, hardyOp_def]
    exact mul_nonneg (inv_nonneg.mpr hx.le)
      (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hf t ht.1)

theorem eHardyAvgOp_mono {f g : ℝ → ℝ≥0∞} (hfg : f ≤ g) (x : ℝ) :
    eHardyAvgOp f x ≤ eHardyAvgOp g x := by
  rw [eHardyAvgOp_def, eHardyAvgOp_def]; exact mul_le_mul_right (eHardyOp_mono hfg x) _

theorem eHardyAvgOp_congr_ae {f g : ℝ → ℝ≥0∞}
    (hfg : ∀ᵐ t ∂volume.restrict (Ioi 0), f t = g t) (x : ℝ) :
    eHardyAvgOp f x = eHardyAvgOp g x := by
  rw [eHardyAvgOp_def, eHardyAvgOp_def, eHardyOp_congr_ae hfg]

/-- `eHardyAvgOp f` is measurable on `ℝ` for any `f : ℝ → ℝ≥0∞`. -/
theorem measurable_eHardyAvgOp (f : ℝ → ℝ≥0∞) : Measurable (eHardyAvgOp f) := by
  have heq : eHardyAvgOp f = fun x ↦ ENNReal.ofReal x⁻¹ * eHardyOp f x :=
    funext (eHardyAvgOp_def f)
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp measurable_inv).mul (measurable_eHardyOp f)

/-! ### Continuous Perturbation Kernel, Modified Hardy Operator, and Logarithmic Weight -/

/-- The smooth unit-integral perturbation kernel `θ(t) = 1 / (1 + t) ^ 2` on `(0, ∞)`. -/
noncomputable def hardyPerturbKernel (t : ℝ) : ℝ := 1 / (1 + t) ^ 2

theorem hardyPerturbKernel_def (t : ℝ) : hardyPerturbKernel t = 1 / (1 + t) ^ 2 := by rfl

/-- `hardyPerturbKernel` is nonnegative at every real number. -/
theorem hardyPerturbKernel_nonneg (t : ℝ) : 0 ≤ hardyPerturbKernel t := by
  rw [hardyPerturbKernel_def]; exact div_nonneg zero_le_one (sq_nonneg _)

/-- `hardyPerturbKernel` is strictly positive on `(0, ∞)`. -/
theorem hardyPerturbKernel_pos {t : ℝ} (ht : 0 < t) : 0 < hardyPerturbKernel t := by
  rw [hardyPerturbKernel_def]; exact div_pos zero_lt_one (sq_pos_of_pos (by linarith))

/-- The modified continuous Hardy operator
`(ℋ f)(x) = (𝒬 f)(x) - (1 / (1 + x)) ∫ t in (0, ∞), f t`. -/
noncomputable def modifiedHardyOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  hardyAvgOp f x - (1 / (1 + x)) * ∫ t in Ioi (0 : ℝ), f t

theorem modifiedHardyOp_def (f : ℝ → ℝ) (x : ℝ) :
    modifiedHardyOp f x = hardyAvgOp f x - (1 / (1 + x)) * ∫ t in Ioi (0 : ℝ), f t := by rfl

@[simp]
theorem modifiedHardyOp_zero (x : ℝ) : modifiedHardyOp 0 x = 0 := by simp [modifiedHardyOp_def]

/-- `modifiedHardyOp` is homogeneous with respect to scalar multiplication. -/
theorem modifiedHardyOp_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHardyOp (fun t ↦ c * f t) x = c * modifiedHardyOp f x := by
  rw [modifiedHardyOp_def, hardyAvgOp_const_mul, integral_const_mul, modifiedHardyOp_def]; ring

/-- The logarithmic weight `w(t) = ln(1 + 1 / t) + ln(1 + t)` governing global `L^1(0, ∞)`
boundedness of `modifiedHardyOp`. -/
noncomputable def hardyLogWeight (t : ℝ) : ℝ := Real.log (1 + 1 / t) + Real.log (1 + t)

theorem hardyLogWeight_def (t : ℝ) :
    hardyLogWeight t = Real.log (1 + 1 / t) + Real.log (1 + t) := by rfl

/-- `hardyLogWeight` is invariant under the reciprocal involution `t ↦ t⁻¹`. -/
@[simp]
theorem hardyLogWeight_inv (t : ℝ) : hardyLogWeight t⁻¹ = hardyLogWeight t := by
  simp [hardyLogWeight_def, add_comm]

/-- At `t = 1`, `hardyLogWeight 1 = 2 * Real.log 2`. -/
@[simp]
theorem hardyLogWeight_one : hardyLogWeight 1 = 2 * Real.log 2 := by
  rw [hardyLogWeight_def]; norm_num; ring

/-- For `t > 0`, `ln(1 + 1 / t) + ln(1 + t) = ln(2 + t + 1 / t)`. -/
theorem hardyLogWeight_eq_log {t : ℝ} (ht : 0 < t) :
    hardyLogWeight t = Real.log (2 + t + 1 / t) := by
  have h1 : 0 < 1 + 1 / t := by positivity
  have h2 : 0 < 1 + t := by linarith
  rw [hardyLogWeight_def, ← Real.log_mul h1.ne' h2.ne']
  congr 1; field_simp [ht.ne']; ring

/-- Sharp lower bound `2 * ln 2 ≤ hardyLogWeight t` on `(0, ∞)`, attained at `t = 1`. -/
theorem two_mul_log_two_le_hardyLogWeight {t : ℝ} (ht : 0 < t) :
    2 * Real.log 2 ≤ hardyLogWeight t := by
  rw [hardyLogWeight_eq_log ht]
  have h4 : 4 ≤ 2 + t + 1 / t := by
    have hsq : 0 ≤ (t - 1) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have hid : 2 + t + 1 / t - 4 = (t - 1) ^ 2 / t := by field_simp [ht.ne']; ring
    linarith
  rw [show 2 * Real.log 2 = Real.log 4 by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_two]]
  exact Real.log_le_log (by norm_num) h4

/-- `hardyLogWeight` is strictly positive on `(0, ∞)`. -/
theorem hardyLogWeight_pos {t : ℝ} (ht : 0 < t) : 0 < hardyLogWeight t :=
  (mul_pos zero_lt_two (Real.log_pos one_lt_two)).trans_le (two_mul_log_two_le_hardyLogWeight ht)

/-- `hardyLogWeight` is nonnegative on `(0, ∞)`. -/
theorem hardyLogWeight_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ hardyLogWeight t :=
  (hardyLogWeight_pos ht).le

/-- `hardyLogWeight` is continuous on `(0, ∞)`. -/
theorem continuousOn_hardyLogWeight_Ioi : ContinuousOn hardyLogWeight (Ioi 0) := by
  rw [funext hardyLogWeight_def]
  exact (ContinuousOn.log (continuousOn_const.add
      (continuousOn_const.div continuousOn_id fun _ (ht : 0 < _) ↦ ht.ne'))
      fun t (ht : 0 < t) ↦ (by positivity : (0 : ℝ) < 1 + 1 / t).ne').add
    (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦ by linarith)

/-- `hardyLogWeight` is Borel measurable on `ℝ`. -/
theorem measurable_hardyLogWeight : Measurable hardyLogWeight := by
  rw [funext hardyLogWeight_def]
  exact (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id))).add
    (Real.measurable_log.comp (measurable_const.add measurable_id))

/-- `hardyLogWeight` is almost everywhere strongly measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_hardyLogWeight_Ioi :
    AEStronglyMeasurable hardyLogWeight (volume.restrict (Ioi 0)) :=
  measurable_hardyLogWeight.aestronglyMeasurable

/-! ### Discrete Hardy Operators and Perturbation Sequence -/

/-- The discrete Hardy operator (running Cesàro mean) on 1-indexed real sequences, sending
$a = (a_k)_{k \ge 1}$ to $(\Gamma a)_n = \frac{1}{n} \sum_{k=1}^n a_k$. -/
noncomputable def discreteHardyOp (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, a k

/-- Explicit formula for `discreteHardyOp`. -/
theorem discreteHardyOp_def (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp a n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, a k := by rfl

@[simp]
theorem discreteHardyOp_zero (n : ℕ+) : discreteHardyOp 0 n = 0 := by
  simp [discreteHardyOp]

@[simp]
theorem discreteHardyOp_one_right (a : ℕ+ → ℝ) : discreteHardyOp a 1 = a 1 := by
  simp [discreteHardyOp]

/-- Additivity of `discreteHardyOp` in the sequence argument. -/
theorem discreteHardyOp_add (a b : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp (a + b) n = discreteHardyOp a n + discreteHardyOp b n := by
  simp only [discreteHardyOp, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtraction law for `discreteHardyOp`. -/
theorem discreteHardyOp_sub (a b : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp (a - b) n = discreteHardyOp a n - discreteHardyOp b n := by
  simp only [discreteHardyOp, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Negation law for `discreteHardyOp`. -/
theorem discreteHardyOp_neg (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp (-a) n = -discreteHardyOp a n := by
  simp only [discreteHardyOp, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

/-- Scalar homogeneity of `discreteHardyOp`. -/
theorem discreteHardyOp_smul (c : ℝ) (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp (c • a) n = c * discreteHardyOp a n := by
  simp only [discreteHardyOp, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Pointwise scalar multiplication law for `discreteHardyOp`. -/
theorem discreteHardyOp_const_mul (c : ℝ) (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteHardyOp (fun k ↦ c * a k) n = c * discreteHardyOp a n :=
  discreteHardyOp_smul c a n

/-- Multiplying `discreteHardyOp a n` by $n$ recovers the $n$-th partial sum $\sum_{k=1}^n a_k$. -/
theorem mul_discreteHardyOp_eq_sum (a : ℕ+ → ℝ) (n : ℕ+) :
    (n : ℝ) * discreteHardyOp a n = ∑ k ∈ Finset.Icc 1 n, a k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  rw [discreteHardyOp_def, mul_inv_cancel_left₀ hn]

/-- `discreteHardyOp` preserves nonnegativity of sequences. -/
theorem discreteHardyOp_nonneg {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ+) :
    0 ≤ discreteHardyOp a n :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ ↦ ha k)

/-- Pointwise triangle inequality $|\Gamma a(n)| \le \Gamma |a|(n)$. -/
theorem abs_discreteHardyOp_le (a : ℕ+ → ℝ) (n : ℕ+) :
    |discreteHardyOp a n| ≤ discreteHardyOp (fun k ↦ |a k|) n := by
  rw [discreteHardyOp_def, discreteHardyOp_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The telescoping sequence $\lambda_k = \frac{1}{k(k + 1)}$ on $\mathbb{N}_+$, which belongs to
$\ell^1(\mathbb{N}_+)$ with unit norm while its discrete Hardy mean $\frac{1}{n + 1}$ diverges in
$\ell^1(\mathbb{N}_+)$. -/
noncomputable def discretePerturbSeq (k : ℕ+) : ℝ :=
  1 / ((k : ℝ) * ((k : ℝ) + 1))

/-- Explicit formula for `discretePerturbSeq`. -/
theorem discretePerturbSeq_def (k : ℕ+) :
    discretePerturbSeq k = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by rfl

/-- Every term of `discretePerturbSeq` is strictly positive. -/
theorem discretePerturbSeq_pos (k : ℕ+) : 0 < discretePerturbSeq k := by
  rw [discretePerturbSeq_def]; positivity

/-- Every term of `discretePerturbSeq` is nonnegative. -/
theorem discretePerturbSeq_nonneg (k : ℕ+) : 0 ≤ discretePerturbSeq k :=
  (discretePerturbSeq_pos k).le

/-- Partial-fraction telescoping decomposition $\frac{1}{k(k + 1)} = \frac{1}{k} - \frac{1}{k + 1}$.
-/
theorem discretePerturbSeq_eq_sub (k : ℕ+) :
    discretePerturbSeq k = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [discretePerturbSeq_def]
  field_simp
  ring

/-- The discrete modified Hardy operator $\tilde{\Gamma}$, defined on 1-indexed real sequences by
$(\tilde{\Gamma} a)_n = \frac{1}{n}\sum_{k=1}^n a_k - \frac{1}{n + 1}\sum_{k=1}^\infty a_k$. -/
noncomputable def discreteModifiedHardyOp (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  discreteHardyOp a n - ((n : ℝ) + 1)⁻¹ * ∑' k : ℕ+, a k

/-- Explicit formula for `discreteModifiedHardyOp`. -/
theorem discreteModifiedHardyOp_def (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteModifiedHardyOp a n = discreteHardyOp a n - ((n : ℝ) + 1)⁻¹ * ∑' k : ℕ+, a k := by rfl

@[simp]
theorem discreteModifiedHardyOp_zero (n : ℕ+) : discreteModifiedHardyOp 0 n = 0 := by
  simp [discreteModifiedHardyOp]

end Papers.arxiv_2603_21252

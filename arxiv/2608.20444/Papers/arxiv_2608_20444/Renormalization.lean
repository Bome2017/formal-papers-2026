module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Alvarez Cruz, E. A. Alvarez Gutierrez,
   "A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic
   structure", arXiv:2608.20444v1, https://arxiv.org/abs/2608.20444. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_20444.MouldAction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Logarithmic Cesàro Renormalization and Mould Asymptotics (`arXiv:2608.20444v1`)

This module formalizes multiplicative and additive logarithmic Cesàro renormalization on `(0, 1]`,
computes the renormalized values of the shifted-inverse multiplicative mould and additive
logarithmic-prefix mould on the dyadically oscillating word, establishes representative
independence across locally integrable representatives of the oscillating class, and proves the
polynomial-window scale-dependence and pointwise decay phenomena (`arXiv:2608.20444v1`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.20444».dyadicTimeParam`,
  `Papers.«arxiv-2608.20444».HasLogCesaroMean`, `Papers.«arxiv-2608.20444».logCesaroMean`,
  `Papers.«arxiv-2608.20444».HasAddLogCesaroMean`, `Papers.«arxiv-2608.20444».addLogCesaroMean`:
  dyadic logarithmic time `ε(t) = 2^{-max(t, 0)}` and guarded multiplicative and additive
  logarithmic Cesàro mean functionals.
* `Papers.«arxiv-2608.20444».hasLogCesaroMean_shiftedInvLogNet_oscillatingNet`,
  `Papers.«arxiv-2608.20444».logCesaroMean_shiftedInvLogNet_oscillatingNet`,
  `Papers.«arxiv-2608.20444».hasLogCesaroMean_shiftedInvLogNet_of_eq_oscillatingClass`:
  renormalized value `-(1 / 2) * log((s + val a) * (s + val b))` on `oscillatingNet a b` and
  invariance across locally integrable representatives of `oscillatingClass a b`.
* `Papers.«arxiv-2608.20444».hasAddLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet`,
  `Papers.«arxiv-2608.20444».addLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet`:
  additive logarithmic Cesàro mean `(h a + h b) / 2` on `oscillatingRawNet a b`.
* `Papers.«arxiv-2608.20444».shiftedInvPolyNet`, `Papers.«arxiv-2608.20444».polyTimeParam`,
  `Papers.«arxiv-2608.20444».tendsto_log_norm_shiftedInvPolyNet_div_of_le_one`,
  `Papers.«arxiv-2608.20444».tendsto_cesaro_shiftedInvPolyNet_of_le_one`,
  `Papers.«arxiv-2608.20444».tendsto_log_norm_shiftedInvPolyNet_div_of_one_lt`,
  `Papers.«arxiv-2608.20444».tendsto_cesaro_shiftedInvPolyNet_of_one_lt`,
  `Papers.«arxiv-2608.20444».not_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`,
  `Papers.«arxiv-2608.20444».hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one`,
  `Papers.«arxiv-2608.20444».exists_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`,
  `Papers.«arxiv-2608.20444».tendsto_shiftedInvLogNet_oscillatingNet_zero`: polynomial-window
  scale-adapted limits (`0 < α ≤ 1` vs `α > 1`), divergence of the unadapted logarithmic Cesàro
  mean whenever `(s + val a) * (s + val b) ≠ 1` (and convergence to `0` at `(s + val a) * (s +
  val b) = 1`), and pointwise decay to `0` when `1 < s + val a` and `1 < s + val b`.

## Source correspondence

* `\label{def:LC}`, `\label{def:ALC}`, `\label{rem:PhiLC_domain}`, `\label{thm:renorm_value}` —
  `dyadicTimeParam`, `HasLogCesaroMean`, `logCesaroMean`, `HasAddLogCesaroMean`,
  `addLogCesaroMean`, `hasLogCesaroMean_shiftedInvLogNet_oscillatingNet`,
  `logCesaroMean_shiftedInvLogNet_oscillatingNet`,
  `hasLogCesaroMean_shiftedInvLogNet_of_eq_oscillatingClass`.
* `\label{ex:additive_mould}` —
  `hasAddLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet`,
  `addLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet`.
* `\label{rem:scale_renorm}`, `\label{rem:interp_value}` — `shiftedInvPolyNet`, `polyTimeParam`,
  `tendsto_log_norm_shiftedInvPolyNet_div_of_le_one`, `tendsto_cesaro_shiftedInvPolyNet_of_le_one`,
  `tendsto_log_norm_shiftedInvPolyNet_div_of_one_lt`, `tendsto_cesaro_shiftedInvPolyNet_of_one_lt`,
  `not_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`,
  `hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one`,
  `exists_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`,
  `tendsto_shiftedInvLogNet_oscillatingNet_zero`.

## Formalization notes

* In `\label{rem:scale_renorm}`, the unadapted logarithmic Cesàro mean of `shiftedInvPolyNet`
  diverges for all `α > 0` precisely when `(s + val a) * (s + val b) ≠ 1`
  (`not_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`); at the balanced locus
  `(s + val a) * (s + val b) = 1`, each complete `ab`-pair has unit norm so the logarithmic Cesàro
  mean converges to `0` (`hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one`,
  `exists_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`; see `README.md#formalization-notes`
  §3).
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology MeasureTheory

/-! ### 1. Dyadic time parametrization and guarded logarithmic Cesàro means -/

/-- Dyadic time parameter `ε(t) = 2^{-max(t, 0)} ∈ (0, 1]`, agreeing with `2^{-t}` for `t ≥ 0`. -/
noncomputable def dyadicTimeParam (t : ℝ) : Ioc01 :=
  ⟨(2 : ℝ) ^ (-max t 0), by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (le_max_right t 0))⟩

@[simp, grind =]
theorem dyadicTimeParam_coe (t : ℝ) :
    ((dyadicTimeParam t : Ioc01) : ℝ) = (2 : ℝ) ^ (-max t 0) := by rfl

/-- For `t ≥ 0`, `dyadicTimeParam t` evaluates to `2^{-t}`. -/
theorem dyadicTimeParam_coe_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ((dyadicTimeParam t : Ioc01) : ℝ) = (2 : ℝ) ^ (-t) := by
  rw [dyadicTimeParam_coe, max_eq_left ht]

@[simp]
theorem logWindow_dyadicTimeParam {t : ℝ} (ht : 0 ≤ t) :
    logWindow (dyadicTimeParam t) = ⌊t⌋₊ := by
  rw [logWindow_def, dyadicTimeParam_coe_of_nonneg ht, one_div,
    ← Real.rpow_neg zero_le_two, neg_neg, Real.logb_rpow zero_lt_two (by norm_num)]

/-- Along `dyadicTimeParam t` for `t ≥ 0`, `invWindow` equals `⌊2^t⌋₊`. -/
theorem invWindow_dyadicTimeParam {t : ℝ} (ht : 0 ≤ t) :
    invWindow (dyadicTimeParam t) = ⌊(2 : ℝ) ^ t⌋₊ := by
  rw [invWindow_def, dyadicTimeParam_coe_of_nonneg ht, ← Real.rpow_neg zero_le_two, neg_neg]

/-- Guarded predicate asserting that `z : Ioc01 → ℂ` is nonzero on `[1, ∞)`, locally integrable,
and has logarithmic Cesàro mean `L : ℝ`. -/
def HasLogCesaroMean (z : Ioc01 → ℂ) (L : ℝ) : Prop :=
  (∀ t : ℝ, 1 ≤ t → z (dyadicTimeParam t) ≠ 0) ∧
    (∀ T : ℝ, 1 ≤ T →
      IntervalIntegrable (fun t ↦ Real.log ‖z (dyadicTimeParam t)‖ / t) volume 1 T) ∧
    Filter.Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (1 : ℝ)..T, Real.log ‖z (dyadicTimeParam t)‖ / t)
      Filter.atTop (𝓝 L)

/-- Logarithmic Cesàro mean functional `Φ_LC(z)`, guarded by `HasLogCesaroMean`. -/
noncomputable def logCesaroMean (z : Ioc01 → ℂ) : ℝ :=
  limUnder Filter.atTop
    (fun T : ℝ ↦ T⁻¹ * ∫ t in (1 : ℝ)..T, Real.log ‖z (dyadicTimeParam t)‖ / t)

theorem HasLogCesaroMean.logCesaroMean_eq {z : Ioc01 → ℂ} {L : ℝ} (h : HasLogCesaroMean z L) :
    logCesaroMean z = L := h.2.2.limUnder_eq

/-- Guarded predicate asserting that `z : Ioc01 → ℂ` is locally integrable on `[1, ∞)` and has
additive logarithmic Cesàro mean `L : ℂ`. -/
def HasAddLogCesaroMean (z : Ioc01 → ℂ) (L : ℂ) : Prop :=
  (∀ T : ℝ, 1 ≤ T →
      IntervalIntegrable (fun t ↦ z (dyadicTimeParam t) / (t : ℂ)) volume 1 T) ∧
    Filter.Tendsto
      (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (1 : ℝ)..T, z (dyadicTimeParam t) / (t : ℂ))
      Filter.atTop (𝓝 L)

/-- Additive logarithmic Cesàro mean functional `Ψ_LC(z)`, guarded by `HasAddLogCesaroMean`. -/
noncomputable def addLogCesaroMean (z : Ioc01 → ℂ) : ℂ :=
  limUnder Filter.atTop
    (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (1 : ℝ)..T, z (dyadicTimeParam t) / (t : ℂ))

theorem HasAddLogCesaroMean.addLogCesaroMean_eq {z : Ioc01 → ℂ} {L : ℂ}
    (h : HasAddLogCesaroMean z L) : addLogCesaroMean z = L := h.2.limUnder_eq

/-! ### 2. Measurability and Cesàro floor-approximation engine -/

private theorem aestronglyMeasurable_oscPrefix {α E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] (a b : α) (F : FreeMonoid α → E) (p : ℝ → Ioc01)
    (hp : Continuous fun t : ℝ ↦ (p t : ℝ)) (K : ℝ → ℕ) (hK : Measurable K) :
    AEStronglyMeasurable (fun t : ℝ ↦ F (wordPrefix (K t) (oscillatingRawNet a b (p t))))
      volume := by
  have hm_log : Measurable fun t : ℝ ↦ logWindow (p t) := by
    have hc : Continuous fun t : ℝ ↦ Real.log (1 / (p t : ℝ)) / Real.log 2 :=
      ((continuous_const.div hp fun t ↦ (Ioc01.coe_pos (p t)).ne').log fun t ↦
        (one_div_pos.mpr (Ioc01.coe_pos (p t))).ne').div_const _
    simpa only [logWindow_def, Real.logb] using hc.measurable.nat_floor
  have hm_inv : Measurable fun t : ℝ ↦ invWindow (p t) := by
    have hc_inv : Continuous fun t : ℝ ↦ ((p t : ℝ))⁻¹ :=
      Continuous.inv₀ hp fun t ↦ (Ioc01.coe_pos (p t)).ne'
    simpa only [invWindow_def] using hc_inv.measurable.nat_floor
  let ψ : ℕ × ℕ × ℕ → E := fun q ↦ F (wordPrefix q.1
    (if Even q.2.1 then (FreeMonoid.of a * FreeMonoid.of b) ^ q.2.2
      else (FreeMonoid.of b * FreeMonoid.of a) ^ q.2.2))
  have hm_comp : Measurable (ψ ∘ fun t : ℝ ↦ (K t, logWindow (p t), invWindow (p t))) :=
    (measurable_of_countable ψ).comp (hK.prodMk (hm_log.prodMk hm_inv))
  exact hm_comp.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ by
    simp only [Function.comp_apply, ψ, oscillatingRawNet_def])

private theorem continuous_coe_dyadicTimeParam :
    Continuous fun t : ℝ ↦ ((dyadicTimeParam t : Ioc01) : ℝ) := by
  have hexp : Continuous fun t : ℝ ↦ -max t 0 :=
    Continuous.neg (continuous_id'.max continuous_const)
  have hrpow : Continuous fun t : ℝ ↦ (2 : ℝ) ^ (-max t 0) :=
    Continuous.rpow continuous_const hexp fun _ ↦ Or.inl two_ne_zero
  exact hrpow

private theorem measurable_logWindow_dyadicTimeParam :
    Measurable fun t : ℝ ↦ logWindow (dyadicTimeParam t) := by
  have hc : Continuous fun t : ℝ ↦ Real.log (1 / (dyadicTimeParam t : ℝ)) / Real.log 2 :=
    ((continuous_const.div continuous_coe_dyadicTimeParam fun t ↦
      (Ioc01.coe_pos _).ne').log fun t ↦ (one_div_pos.mpr (Ioc01.coe_pos _)).ne').div_const _
  exact hc.measurable.nat_floor

private theorem cesaro_smul_of_floor_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → E) (c : E) (M : ℝ) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable g volume)
    (hbdd : ∀ t : ℝ, 1 ≤ t → ‖g t - (⌊t⌋₊ : ℝ) • c‖ ≤ M) :
    (∀ T : ℝ, 1 ≤ T → IntervalIntegrable (fun t ↦ t⁻¹ • g t) volume 1 T) ∧
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (1 : ℝ)..T, t⁻¹ • g t) Filter.atTop (𝓝 c) := by
  have hint : ∀ T : ℝ, 1 ≤ T → IntervalIntegrable (fun t ↦ t⁻¹ • g t) volume 1 T := fun T hT ↦ by
    refine (intervalIntegrable_const (c := T * ‖c‖ + M)).mono_fun'
      (measurable_id'.inv.aestronglyMeasurable.smul hmeas.restrict) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hT] at ht
    have ht1 : 1 ≤ t := ht.1.le
    have htpos : 0 < t := by linarith
    have h1 : ‖g t‖ ≤ (⌊t⌋₊ : ℝ) * ‖c‖ + ‖g t - (⌊t⌋₊ : ℝ) • c‖ := by
      simpa [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
        norm_add_le ((⌊t⌋₊ : ℝ) • c) (g t - (⌊t⌋₊ : ℝ) • c)
    have hflT : (⌊t⌋₊ : ℝ) ≤ T := (Nat.floor_le htpos.le).trans ht.2
    have hgt : ‖g t‖ ≤ T * ‖c‖ + M := by nlinarith [norm_nonneg c, hbdd t ht1]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    exact (inv_mul_le_iff₀ htpos).mpr (hgt.trans (le_mul_of_one_le_left (by positivity) ht1))
  refine ⟨hint, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let K : ℝ := M + ‖c‖
  have hlog0 : Filter.Tendsto (fun T : ℝ ↦ K * (Real.log T / T) + ‖c‖ * T⁻¹)
      Filter.atTop (𝓝 0) := by
    have hl : Filter.Tendsto (fun T : ℝ ↦ Real.log T / T) Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using (hl.const_mul K).add (tendsto_inv_atTop_zero.const_mul ‖c‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog0
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ K * t⁻¹) volume 1 T :=
    ((continuousOn_inv₀.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; simp; linarith [ht.1]).intervalIntegrable).const_mul K
  have hbound_int : ‖∫ t in (1 : ℝ)..T, (t⁻¹ • g t - c)‖ ≤ K * Real.log T := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦ t⁻¹ • g t - c) hT ?_ hinv_int
    · simpa [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hTpos] using hm
    · refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have ht1 : 1 ≤ t := ht.1.le
      have htpos : 0 < t := by linarith
      rw [show t⁻¹ • g t - c =
          t⁻¹ • (g t - (⌊t⌋₊ : ℝ) • c) + (t⁻¹ * ((⌊t⌋₊ : ℝ) - t)) • c by
        rw [smul_sub, ← mul_smul, mul_sub, inv_mul_cancel₀ htpos.ne', sub_smul, one_smul]; abel]
      have h1 : ‖t⁻¹ • (g t - (⌊t⌋₊ : ℝ) • c) + (t⁻¹ * ((⌊t⌋₊ : ℝ) - t)) • c‖ ≤
          t⁻¹ * ‖g t - (⌊t⌋₊ : ℝ) • c‖ + t⁻¹ * |(⌊t⌋₊ : ℝ) - t| * ‖c‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr htpos), mul_assoc]
      have hfl : |(⌊t⌋₊ : ℝ) - t| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le htpos.le]⟩
      have h3 : t⁻¹ * |(⌊t⌋₊ : ℝ) - t| * ‖c‖ ≤ t⁻¹ * ‖c‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (inv_nonneg.mpr htpos.le) hfl)
          (norm_nonneg c)
      have h4 := mul_le_mul_of_nonneg_left (hbdd t ht1) (inv_nonneg.mpr htpos.le)
      dsimp [K]
      linarith
  rw [show T⁻¹ • (∫ t in (1 : ℝ)..T, t⁻¹ • g t) - c =
      T⁻¹ • (∫ t in (1 : ℝ)..T, (t⁻¹ • g t - c)) - T⁻¹ • c by
    rw [intervalIntegral.integral_sub (hint T hT) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, ← mul_smul,
      show T⁻¹ * (T - 1) = 1 - T⁻¹ by field_simp [hTpos.ne'], sub_smul, one_smul]
    abel]
  have h1 : ‖T⁻¹ • (∫ t in (1 : ℝ)..T, (t⁻¹ • g t - c)) - T⁻¹ • c‖ ≤
      T⁻¹ * ‖∫ t in (1 : ℝ)..T, (t⁻¹ • g t - c)‖ + T⁻¹ * ‖c‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
  have h2 := mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr hTpos.le)
  linarith [show T⁻¹ * (K * Real.log T) + T⁻¹ * ‖c‖ = K * (Real.log T / T) + ‖c‖ * T⁻¹ by ring]

private theorem wordPrefix_succ_succ_pair_mul {α : Type*} (x y : α) (w : FreeMonoid α) (k : ℕ) :
    wordPrefix (k + 2) (FreeMonoid.of x * FreeMonoid.of y * w) =
      FreeMonoid.of x * FreeMonoid.of y * wordPrefix k w := by
  ext1
  simp [wordPrefix_def]

private theorem wordPrefix_pair_pow_even {α : Type*} (x y : α) :
    ∀ {q N : ℕ}, 2 * q ≤ 2 * N →
      wordPrefix (2 * q) ((FreeMonoid.of x * FreeMonoid.of y) ^ N) =
        (FreeMonoid.of x * FreeMonoid.of y) ^ q
  | 0, _, _ => by simp
  | q + 1, N, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Nat.mul_succ, pow_succ', wordPrefix_succ_succ_pair_mul,
      wordPrefix_pair_pow_even x y (by omega), pow_succ']

private theorem wordPrefix_pair_pow_odd {α : Type*} (x y : α) :
    ∀ {q N : ℕ}, 2 * q + 1 ≤ 2 * N →
      wordPrefix (2 * q + 1) ((FreeMonoid.of x * FreeMonoid.of y) ^ N) =
        (FreeMonoid.of x * FreeMonoid.of y) ^ q * FreeMonoid.of x
  | 0, N, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [pow_succ', mul_assoc]
    ext1
    rfl
  | q + 1, N, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega, pow_succ', wordPrefix_succ_succ_pair_mul,
      wordPrefix_pair_pow_odd x y (by omega), pow_succ']
    simp only [mul_assoc]

private theorem wordPrefix_eq_wordPrefix_min_length {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    wordPrefix k w = wordPrefix (min k w.toList.length) w := by
  rcases le_total k w.toList.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, wordPrefix_of_length_le h, wordPrefix_of_length_le le_rfl]

private theorem length_pair_pow {α : Type*} (x y : α) (N : ℕ) :
    ((FreeMonoid.of x * FreeMonoid.of y) ^ N).toList.length = 2 * N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [pow_succ', ih]; omega

private theorem shiftedInvMould_pair_pow_ne_zero {α : Type*} {s : ℝ} {val : α → ℝ} {x y : α}
    (hx : 0 < s + val x) (hy : 0 < s + val y) (K N : ℕ) :
    shiftedInvMould s val (wordPrefix K ((FreeMonoid.of x * FreeMonoid.of y) ^ N)) ≠ 0 := by
  rw [wordPrefix_eq_wordPrefix_min_length, length_pair_pow]
  have hm : min K (2 * N) ≤ 2 * N := min_le_right _ _
  generalize min K (2 * N) = m at hm ⊢
  have hx0 : shiftedInvMould s val (FreeMonoid.of x) ≠ 0 := by
    rw [shiftedInvMould_of]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
  have hy0 : shiftedInvMould s val (FreeMonoid.of y) ≠ 0 := by
    rw [shiftedInvMould_of]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [wordPrefix_pair_pow_even x y hm, shiftedInvMould_pow, shiftedInvMould_mul]
    exact pow_ne_zero q (mul_ne_zero hx0 hy0)
  · rw [wordPrefix_pair_pow_odd x y hm, shiftedInvMould_mul, shiftedInvMould_pow,
      shiftedInvMould_mul]
    exact mul_ne_zero (pow_ne_zero q (mul_ne_zero hx0 hy0)) hx0

private theorem log_norm_shiftedInvMould_pair_pow_approx {α : Type*} {s : ℝ} {val : α → ℝ}
    {x y : α} (hx : 0 < s + val x) (hy : 0 < s + val y) (K N : ℕ) :
    |Real.log ‖shiftedInvMould s val (wordPrefix K ((FreeMonoid.of x * FreeMonoid.of y) ^ N))‖ -
        ((min K (2 * N) : ℕ) : ℝ) * (-(1 / 2 : ℝ) * Real.log ((s + val x) * (s + val y)))| ≤
      |Real.log (s + val x)| + |Real.log (s + val y)| := by
  rw [wordPrefix_eq_wordPrefix_min_length, length_pair_pow]
  have hm : min K (2 * N) ≤ 2 * N := min_le_right _ _
  generalize min K (2 * N) = m at hm ⊢
  have hnx : ‖shiftedInvMould s val (FreeMonoid.of x)‖ = (s + val x)⁻¹ := by
    rw [shiftedInvMould_of, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hny : ‖shiftedInvMould s val (FreeMonoid.of y)‖ = (s + val y)⁻¹ := by
    rw [shiftedInvMould_of, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hlog_prod := Real.log_mul hx.ne' hy.ne'
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [wordPrefix_pair_pow_even x y hm, shiftedInvMould_pow, shiftedInvMould_mul, norm_pow,
      norm_mul, hnx, hny, Real.log_pow, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero hy.ne'),
      Real.log_inv, Real.log_inv, hlog_prod, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (q : ℝ) * (-Real.log (s + val x) + -Real.log (s + val y)) -
        2 * (q : ℝ) * (-(1 / 2 : ℝ) * (Real.log (s + val x) + Real.log (s + val y))) = 0 by ring,
      abs_zero]
    positivity
  · rw [wordPrefix_pair_pow_odd x y hm, shiftedInvMould_mul, shiftedInvMould_pow,
      shiftedInvMould_mul, norm_mul, norm_pow, norm_mul, hnx, hny,
      Real.log_mul (pow_ne_zero q (mul_ne_zero (inv_ne_zero hx.ne') (inv_ne_zero hy.ne')))
        (inv_ne_zero hx.ne'),
      Real.log_pow, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero hy.ne'), Real.log_inv,
      Real.log_inv, hlog_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show (q : ℝ) * (-Real.log (s + val x) + -Real.log (s + val y)) + -Real.log (s + val x) -
        (2 * (q : ℝ) + 1) * (-(1 / 2 : ℝ) * (Real.log (s + val x) + Real.log (s + val y))) =
        (1 / 2 : ℝ) * (Real.log (s + val y) - Real.log (s + val x)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_sub (Real.log (s + val y)) (Real.log (s + val x)),
      abs_nonneg (Real.log (s + val x)), abs_nonneg (Real.log (s + val y))]

private theorem log_norm_shiftedInvMould_oscillatingRawNet_approx {α : Type*} {s : ℝ}
    {val : α → ℝ} {a b : α} (ha : 0 < s + val a) (hb : 0 < s + val b) (K : ℕ) (ε : Ioc01) :
    |Real.log ‖shiftedInvMould s val (wordPrefix K (oscillatingRawNet a b ε))‖ -
        ((min K (2 * invWindow ε) : ℕ) : ℝ) *
          (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b)))| ≤
      |Real.log (s + val a)| + |Real.log (s + val b)| := by
  rw [oscillatingRawNet_def]
  split_ifs
  · exact log_norm_shiftedInvMould_pair_pow_approx ha hb K (invWindow ε)
  · have h := log_norm_shiftedInvMould_pair_pow_approx hb ha K (invWindow ε)
    rwa [mul_comm (s + val b) (s + val a), add_comm |Real.log (s + val b)|] at h

private theorem floor_le_two_mul_invWindow_dyadicTimeParam {t : ℝ} (ht : 0 ≤ t) :
    ⌊t⌋₊ ≤ 2 * invWindow (dyadicTimeParam t) := by
  rw [invWindow_dyadicTimeParam ht]
  have hpow : ((2 ^ ⌊t⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
    push_cast
    rw [← Real.rpow_natCast 2 ⌊t⌋₊]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le ht)
  have hfl : 2 ^ ⌊t⌋₊ ≤ ⌊(2 : ℝ) ^ t⌋₊ := Nat.le_floor hpow
  have hlt : ⌊t⌋₊ < 2 ^ ⌊t⌋₊ := Nat.lt_two_pow_self
  omega

/-! ### 3. Multiplicative and additive logarithmic Cesàro renormalization -/

/-- Logarithmic Cesàro renormalization on `oscillatingNet a b`: `shiftedInvLogNet s val` has
logarithmic Cesàro mean `-(1 / 2) * log((s + val a) * (s + val b))`. -/
theorem hasLogCesaroMean_shiftedInvLogNet_oscillatingNet {α : Type*} {s : ℝ} {val : α → ℝ}
    (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (a b : α) :
    HasLogCesaroMean (shiftedInvLogNet s val (oscillatingNet a b))
      (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))) := by
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.log ‖shiftedInvLogNet s val (oscillatingNet a b) (dyadicTimeParam t)‖)
      volume :=
    (aestronglyMeasurable_oscPrefix a b (fun w ↦ Real.log ‖shiftedInvMould s val w‖)
      dyadicTimeParam continuous_coe_dyadicTimeParam
      (fun t ↦ logWindow (dyadicTimeParam t)) measurable_logWindow_dyadicTimeParam).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [shiftedInvLogNet_apply, oscillatingNet_apply])
  have hces := cesaro_smul_of_floor_approx
    (fun t ↦ Real.log ‖shiftedInvLogNet s val (oscillatingNet a b) (dyadicTimeParam t)‖) c M
    (by positivity) hmeas fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith
      have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
        (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b)
        (logWindow (dyadicTimeParam t)) (dyadicTimeParam t)
      rw [logWindow_dyadicTimeParam ht0,
        min_eq_left (floor_le_two_mul_invWindow_dyadicTimeParam ht0)] at hap
      simpa only [shiftedInvLogNet_apply, oscillatingNet_apply, logWindow_dyadicTimeParam ht0,
        Real.norm_eq_abs, smul_eq_mul, c, M] using hap
  exact ⟨fun _ _ ↦ by
      rw [shiftedInvLogNet_apply]; exact shiftedInvMould_ne_zero hs (fun x ↦ (hval x).le) _,
    fun T hT ↦ by simpa only [smul_eq_mul, div_eq_inv_mul] using hces.1 T hT,
    hces.2.congr fun T ↦ by simp only [smul_eq_mul, div_eq_inv_mul]⟩

/-- Value of `logCesaroMean` on `shiftedInvLogNet s val (oscillatingNet a b)`. -/
theorem logCesaroMean_shiftedInvLogNet_oscillatingNet {α : Type*} {s : ℝ} {val : α → ℝ}
    (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (a b : α) :
    logCesaroMean (shiftedInvLogNet s val (oscillatingNet a b)) =
      (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))) :=
  (hasLogCesaroMean_shiftedInvLogNet_oscillatingNet hs hval a b).logCesaroMean_eq

/-- Representative-independence of `HasLogCesaroMean` across locally integrable representatives of
`oscillatingClass a b`. -/
theorem hasLogCesaroMean_shiftedInvLogNet_of_eq_oscillatingClass {α : Type*} {s : ℝ}
    {val : α → ℝ} (hs : 0 < s) (hval : ∀ x : α, 0 < val x) {a b : α} {u : ModerateWordNet α}
    (hu : mkGeneralizedWord u = oscillatingClass a b)
    (hint : ∀ T : ℝ, 1 ≤ T → IntervalIntegrable
      (fun t ↦ Real.log ‖shiftedInvLogNet s val u (dyadicTimeParam t)‖ / t) volume 1 T) :
    HasLogCesaroMean (shiftedInvLogNet s val u)
      (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))) := by
  have hosc := hasLogCesaroMean_shiftedInvLogNet_oscillatingNet hs hval a b
  rw [oscillatingClass_def, mkGeneralizedWord_eq_iff] at hu
  obtain ⟨ε₀, hε₀, hpref⟩ := eventually_wordPrefix_logWindow_eq_of_equiv hu
  let T₀ : ℝ := max 1 (Real.logb 2 ε₀⁻¹ + 1)
  have hT₀1 : 1 ≤ T₀ := le_max_left _ _
  let fu : ℝ → ℝ := fun t ↦ Real.log ‖shiftedInvLogNet s val u (dyadicTimeParam t)‖ / t
  let fw : ℝ → ℝ :=
    fun t ↦ Real.log ‖shiftedInvLogNet s val (oscillatingNet a b) (dyadicTimeParam t)‖ / t
  have heq_on : ∀ t : ℝ, T₀ ≤ t → fu t = fw t := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith
    have hpow_gt : ε₀⁻¹ < (2 : ℝ) ^ t := by
      rw [← Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr hε₀)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by linarith [le_max_right 1 (Real.logb 2 ε₀⁻¹ + 1)])
    have hlt_ε₀ : ((dyadicTimeParam t : Ioc01) : ℝ) < ε₀ := by
      rw [dyadicTimeParam_coe_of_nonneg ht0, Real.rpow_neg zero_le_two]
      exact (inv_lt_comm₀ (by positivity) hε₀).mpr hpow_gt
    simp only [fu, fw, shiftedInvLogNet_apply, hpref _ hlt_ε₀]
  refine ⟨fun _ _ ↦ by
      rw [shiftedInvLogNet_apply]
      exact shiftedInvMould_ne_zero hs (fun x ↦ (hval x).le) _,
    hint, ?_⟩
  let C₀ : ℝ := (∫ t in (1 : ℝ)..T₀, fu t) - ∫ t in (1 : ℝ)..T₀, fw t
  refine ((by simpa only [mul_zero, zero_add] using
      (tendsto_inv_atTop_zero.const_mul C₀).add hosc.2.2 :
    Filter.Tendsto (fun T : ℝ ↦ C₀ * T⁻¹ + T⁻¹ * ∫ t in (1 : ℝ)..T, fw t)
      Filter.atTop _)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
  have hT1 : 1 ≤ T := hT₀1.trans hT
  have hmem : T₀ ∈ Set.uIcc 1 T := Set.mem_uIcc_of_le hT₀1 hT
  have htail : (∫ t in T₀..T, fu t) = ∫ t in T₀..T, fw t := intervalIntegral.integral_congr
    fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; exact heq_on t ht.1
  have hsu := (intervalIntegral.integral_add_adjacent_intervals (hint T₀ hT₀1)
    ((hint T hT1).mono_set (Set.uIcc_subset_uIcc_right hmem))).symm
  have hsw := (intervalIntegral.integral_add_adjacent_intervals (hosc.2.1 T₀ hT₀1)
    ((hosc.2.1 T hT1).mono_set (Set.uIcc_subset_uIcc_right hmem))).symm
  change C₀ * T⁻¹ + T⁻¹ * ∫ t in (1 : ℝ)..T, fw t = T⁻¹ * ∫ t in (1 : ℝ)..T, fu t
  rw [hsu, hsw, htail]
  dsimp [C₀]
  ring

private theorem additiveMould_const_pow {α : Type*} (h : α → ℂ) (w : FreeMonoid α) :
    ∀ n : ℕ, additiveMould (fun _ x ↦ h x) (w ^ n) = (n : ℂ) * additiveMould (fun _ x ↦ h x) w
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, additiveMould_mul, additiveMould_const_pow h w n, Nat.cast_add, Nat.cast_one]
    ring

private theorem additiveMould_pair_pow_approx {α : Type*} (h : α → ℂ) (x y : α) (K N : ℕ) :
    ‖additiveMould (fun _ z ↦ h z) (wordPrefix K ((FreeMonoid.of x * FreeMonoid.of y) ^ N)) -
        ((min K (2 * N) : ℕ) : ℝ) • ((h x + h y) / 2)‖ ≤ ‖h x‖ + ‖h y‖ := by
  rw [wordPrefix_eq_wordPrefix_min_length, length_pair_pow]
  have hm : min K (2 * N) ≤ 2 * N := min_le_right _ _
  generalize min K (2 * N) = m at hm ⊢
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [wordPrefix_pair_pow_even x y hm, additiveMould_const_pow, additiveMould_mul,
      additiveMould_of, additiveMould_of, Complex.real_smul]
    push_cast
    rw [show (q : ℂ) * (h x + h y) - 2 * (q : ℂ) * ((h x + h y) / 2) = 0 by ring, norm_zero]
    positivity
  · rw [wordPrefix_pair_pow_odd x y hm, additiveMould_mul, additiveMould_const_pow,
      additiveMould_mul, additiveMould_of, additiveMould_of, Complex.real_smul]
    push_cast
    rw [show (q : ℂ) * (h x + h y) + h x - (2 * (q : ℂ) + 1) * ((h x + h y) / 2) =
      (h x - h y) / 2 by ring, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (h x) (h y), norm_nonneg (h x), norm_nonneg (h y)]

/-- Additive logarithmic Cesàro renormalization on `oscillatingRawNet a b`:
`additiveLogPrefixMould h` has additive logarithmic Cesàro mean `(h a + h b) / 2`. -/
theorem hasAddLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet {α : Type*} (h : α → ℂ)
    (a b : α) :
    HasAddLogCesaroMean (fun ε ↦ additiveLogPrefixMould h ε (oscillatingRawNet a b ε))
      ((h a + h b) / 2) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ additiveLogPrefixMould h (dyadicTimeParam t)
        (oscillatingRawNet a b (dyadicTimeParam t))) volume :=
    (aestronglyMeasurable_oscPrefix a b (additiveMould fun _ z ↦ h z)
      dyadicTimeParam continuous_coe_dyadicTimeParam
      (fun t ↦ logWindow (dyadicTimeParam t)) measurable_logWindow_dyadicTimeParam).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [additiveLogPrefixMould_def])
  have hces := cesaro_smul_of_floor_approx
    (fun t ↦ additiveLogPrefixMould h (dyadicTimeParam t)
      (oscillatingRawNet a b (dyadicTimeParam t)))
    ((h a + h b) / 2) (‖h a‖ + ‖h b‖) (by positivity) hmeas fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith
      have hmin :
          min (logWindow (dyadicTimeParam t)) (2 * invWindow (dyadicTimeParam t)) = ⌊t⌋₊ := by
        rw [logWindow_dyadicTimeParam ht0]
        exact min_eq_left (floor_le_two_mul_invWindow_dyadicTimeParam ht0)
      rw [additiveLogPrefixMould_def, ← hmin, oscillatingRawNet_def]
      split_ifs
      · exact additiveMould_pair_pow_approx h a b _ _
      · have hap := additiveMould_pair_pow_approx h b a
          (logWindow (dyadicTimeParam t)) (invWindow (dyadicTimeParam t))
        rwa [add_comm (h b) (h a), add_comm ‖h b‖ ‖h a‖] at hap
  have hdiv : ∀ (r : ℝ) (z : ℂ), r⁻¹ • z = z / (r : ℂ) := fun r z ↦ by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  exact ⟨fun T hT ↦ by simpa only [hdiv] using hces.1 T hT,
    hces.2.congr fun T ↦ by simp only [hdiv, div_eq_inv_mul]⟩

/-- Value of `addLogCesaroMean` on `additiveLogPrefixMould h` along `oscillatingRawNet a b`. -/
theorem addLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet {α : Type*} (h : α → ℂ)
    (a b : α) :
    addLogCesaroMean (fun ε ↦ additiveLogPrefixMould h ε (oscillatingRawNet a b ε)) =
      (h a + h b) / 2 :=
  (hasAddLogCesaroMean_additiveLogPrefixMould_oscillatingRawNet h a b).addLogCesaroMean_eq

/-! ### 4. Polynomial-window scale dependence and pointwise decay -/

/-- Polynomial-window evaluation net `M_s(w_ε[1..⌊ε^{-α}⌋₊])`. -/
noncomputable def shiftedInvPolyNet {α : Type*} (α_exp s : ℝ) (val : α → ℝ)
    (w : ModerateWordNet α) (ε : Ioc01) : ℂ :=
  shiftedInvMould s val (wordPrefix ⌊(ε : ℝ) ^ (-α_exp)⌋₊ (w.1 ε))

@[simp, grind =]
theorem shiftedInvPolyNet_apply {α : Type*} (α_exp s : ℝ) (val : α → ℝ) (w : ModerateWordNet α)
    (ε : Ioc01) :
    shiftedInvPolyNet α_exp s val w ε =
      shiftedInvMould s val (wordPrefix ⌊(ε : ℝ) ^ (-α_exp)⌋₊ (w.1 ε)) := by rfl

/-- Polynomial scale reparametrization `ε(u) = (max u 1)^{-1 / α_exp}` for `α_exp > 0`. -/
noncomputable def polyTimeParam (α_exp u : ℝ) : Ioc01 :=
  if hα : 0 < α_exp then
    ⟨(max u 1) ^ (-1 / α_exp),
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right u 1)) _,
      Real.rpow_le_one_of_one_le_of_nonpos (le_max_right u 1)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)⟩
  else ⟨1, zero_lt_one, le_rfl⟩

/-- For `α_exp > 0` and `u ≥ 1`, `polyTimeParam α_exp u` equals `u^{-1 / α_exp}`. -/
theorem polyTimeParam_coe_of_pos_of_one_le {α_exp u : ℝ} (hα : 0 < α_exp) (hu : 1 ≤ u) :
    ((polyTimeParam α_exp u : Ioc01) : ℝ) = u ^ (-1 / α_exp) := by
  simp [polyTimeParam, hα, max_eq_left hu]

private theorem poly_window_min_of_le_one {α_exp u : ℝ} (hα0 : 0 < α_exp) (hα1 : α_exp ≤ 1)
    (hu : 1 ≤ u) :
    min ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊
        (2 * invWindow (polyTimeParam α_exp u)) = ⌊u⌋₊ := by
  have hu0 : 0 ≤ u := by linarith
  have hwin : ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊ = ⌊u⌋₊ := by
    rw [polyTimeParam_coe_of_pos_of_one_le hα0 hu, ← Real.rpow_mul hu0,
      show -1 / α_exp * -α_exp = 1 by field_simp [hα0.ne'], Real.rpow_one]
  have hinv : ((polyTimeParam α_exp u : Ioc01) : ℝ)⁻¹ = u ^ (1 / α_exp) := by
    rw [polyTimeParam_coe_of_pos_of_one_le hα0 hu, ← Real.rpow_neg hu0, neg_div, neg_neg]
  have hexp : 1 ≤ 1 / α_exp := (le_div_iff₀ hα0).mpr (by linarith)
  have hle : u ≤ u ^ (1 / α_exp) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hexp
  have hfl : ⌊u⌋₊ ≤ invWindow (polyTimeParam α_exp u) := by
    rw [invWindow_def, hinv]
    exact Nat.floor_mono hle
  rw [hwin]
  exact min_eq_left (by omega)

/-- For `0 < α_exp ≤ 1`, along `u = ε^{-α_exp}`, `log ‖z_{u^{-1/α_exp}}‖ / u` converges to
`-(1 / 2) * log((s + val a) * (s + val b))`. -/
theorem tendsto_log_norm_shiftedInvPolyNet_div_of_le_one {α : Type*} {α_exp s : ℝ}
    {val : α → ℝ} (hα0 : 0 < α_exp) (hα1 : α_exp ≤ 1) (hs : 0 < s) (hval : ∀ x : α, 0 < val x)
    (a b : α) :
    Filter.Tendsto
      (fun u : ℝ ↦
        Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      Filter.atTop (𝓝 (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b)))) := by
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_inv_atTop_zero.const_mul (M + |c|))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := by linarith
  have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
    (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b)
    ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊ (polyTimeParam α_exp u)
  rw [poly_window_min_of_le_one hα0 hα1 hu] at hap
  set g := Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖
  have hap' : |g - (⌊u⌋₊ : ℝ) * c| ≤ M := by
    simpa only [g, shiftedInvPolyNet_apply, oscillatingNet_apply, c, M] using hap
  have hfl : |(⌊u⌋₊ : ℝ) - u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one u], by linarith [Nat.floor_le hu0.le]⟩
  have hnum : |g - u * c| ≤ M + |c| := by
    have htr := abs_add_le (g - (⌊u⌋₊ : ℝ) * c) (((⌊u⌋₊ : ℝ) - u) * c)
    rw [show g - (⌊u⌋₊ : ℝ) * c + ((⌊u⌋₊ : ℝ) - u) * c = g - u * c by ring, abs_mul] at htr
    nlinarith [abs_nonneg c]
  rw [Real.norm_eq_abs, show g / u - c = (g - u * c) / u by field_simp [hu0.ne'], abs_div,
    abs_of_pos hu0, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hu0.le)

/-- For `0 < α_exp ≤ 1`, the polynomial-scale Cesàro mean converges to
`-(1 / 2) * log((s + val a) * (s + val b))`. -/
theorem tendsto_cesaro_shiftedInvPolyNet_of_le_one {α : Type*} {α_exp s : ℝ} {val : α → ℝ}
    (hα0 : 0 < α_exp) (hα1 : α_exp ≤ 1) (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (a b : α) :
    (∀ U : ℝ, 1 ≤ U → IntervalIntegrable
      (fun u ↦ Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      volume 1 U) ∧
    Filter.Tendsto
      (fun U : ℝ ↦ U⁻¹ * ∫ u in (1 : ℝ)..U, Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      Filter.atTop (𝓝 (-(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b)))) := by
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hp_cont : Continuous fun u : ℝ ↦ ((polyTimeParam α_exp u : Ioc01) : ℝ) := by
    have hrpow : Continuous fun u : ℝ ↦ (max u 1) ^ (-1 / α_exp) :=
      Continuous.rpow_const (continuous_id'.max continuous_const) fun u ↦
        Or.inl (lt_of_lt_of_le zero_lt_one (le_max_right u 1)).ne'
    exact hrpow.congr fun u ↦ by simp [polyTimeParam, hα0]
  have hK_meas : Measurable fun u : ℝ ↦ ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊ :=
    (Continuous.rpow_const hp_cont fun _ ↦ Or.inl (Ioc01.coe_pos _).ne').measurable.nat_floor
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖) volume :=
    (aestronglyMeasurable_oscPrefix a b (fun w ↦ Real.log ‖shiftedInvMould s val w‖)
      (polyTimeParam α_exp) hp_cont
      (fun u ↦ ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊) hK_meas).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [shiftedInvPolyNet_apply, oscillatingNet_apply])
  have hces := cesaro_smul_of_floor_approx
    (fun u ↦
      Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖)
    c M (by positivity) hmeas fun u hu ↦ by
      have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
        (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b)
        ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊ (polyTimeParam α_exp u)
      rw [poly_window_min_of_le_one hα0 hα1 hu] at hap
      simpa only [shiftedInvPolyNet_apply, oscillatingNet_apply, Real.norm_eq_abs, smul_eq_mul,
        c, M] using hap
  exact ⟨fun U hU ↦ by simpa only [smul_eq_mul, div_eq_inv_mul] using hces.1 U hU,
    hces.2.congr fun U ↦ by simp only [smul_eq_mul, div_eq_inv_mul]⟩

/-- For `1 < α_exp`, `log ‖z_{u^{-1/α_exp}}‖ / u` converges to `0` as `u → +∞`. -/
theorem tendsto_log_norm_shiftedInvPolyNet_div_of_one_lt {α : Type*} {α_exp s : ℝ} {val : α → ℝ}
    (hα1 : 1 < α_exp) (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (a b : α) :
    Filter.Tendsto
      (fun u : ℝ ↦
        Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      Filter.atTop (𝓝 0) := by
  have hα0 : 0 < α_exp := by linarith
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hpos_exp : 0 < 1 - 1 / α_exp := sub_pos.mpr ((div_lt_one hα0).mpr hα1)
  have hpow0 : Filter.Tendsto
      (fun u : ℝ ↦ 2 * |c| * (u ^ (1 - 1 / α_exp))⁻¹ + M * u⁻¹) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hpos_exp)).const_mul
      (2 * |c|)).add (tendsto_inv_atTop_zero.const_mul M)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := by linarith
  set K := ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊
  set N := invWindow (polyTimeParam α_exp u)
  set g := Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖
  have hap' : |g - ((min K (2 * N) : ℕ) : ℝ) * c| ≤ M := by
    simpa only [g, shiftedInvPolyNet_apply, oscillatingNet_apply, c, M] using
      log_norm_shiftedInvMould_oscillatingRawNet_approx
        (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b) K
        (polyTimeParam α_exp u)
  have hinv_le : (N : ℝ) ≤ u ^ (1 / α_exp) := by
    have hinv : ((polyTimeParam α_exp u : Ioc01) : ℝ)⁻¹ = u ^ (1 / α_exp) := by
      rw [polyTimeParam_coe_of_pos_of_one_le hα0 hu, ← Real.rpow_neg hu0.le, neg_div, neg_neg]
    simpa only [N, hinv] using invWindow_le_inv (polyTimeParam α_exp u)
  have hmin_le : ((min K (2 * N) : ℕ) : ℝ) ≤ 2 * u ^ (1 / α_exp) := by
    have h1 : ((min K (2 * N) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  have hg_abs : |g| ≤ 2 * |c| * u ^ (1 / α_exp) + M := by
    have htr := abs_add_le (((min K (2 * N) : ℕ) : ℝ) * c) (g - ((min K (2 * N) : ℕ) : ℝ) * c)
    rw [show ((min K (2 * N) : ℕ) : ℝ) * c + (g - ((min K (2 * N) : ℕ) : ℝ) * c) = g by
      ring] at htr
    have hmul_abs : |((min K (2 * N) : ℕ) : ℝ) * c| = ((min K (2 * N) : ℕ) : ℝ) * |c| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmul_abs] at htr
    nlinarith [abs_nonneg c]
  have hrdiv : u ^ (1 / α_exp) / u = (u ^ (1 - 1 / α_exp))⁻¹ := by
    rw [← Real.rpow_neg hu0.le, show -(1 - 1 / α_exp) = 1 / α_exp - 1 by ring,
      Real.rpow_sub hu0, Real.rpow_one]
  rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hu0]
  calc
    |g| / u ≤ (2 * |c| * u ^ (1 / α_exp) + M) / u := div_le_div_of_nonneg_right hg_abs hu0.le
    _ = 2 * |c| * (u ^ (1 - 1 / α_exp))⁻¹ + M * u⁻¹ := by rw [← hrdiv]; ring

/-- For `1 < α_exp`, the polynomial-scale Cesàro mean converges to `0` as `U → +∞`. -/
theorem tendsto_cesaro_shiftedInvPolyNet_of_one_lt {α : Type*} {α_exp s : ℝ} {val : α → ℝ}
    (hα1 : 1 < α_exp) (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (a b : α) :
    (∀ U : ℝ, 1 ≤ U → IntervalIntegrable
      (fun u ↦ Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      volume 1 U) ∧
    Filter.Tendsto
      (fun U : ℝ ↦ U⁻¹ * ∫ u in (1 : ℝ)..U, Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖ / u)
      Filter.atTop (𝓝 0) := by
  have hα0 : 0 < α_exp := by linarith
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hp_cont : Continuous fun u : ℝ ↦ ((polyTimeParam α_exp u : Ioc01) : ℝ) := by
    have hrpow : Continuous fun u : ℝ ↦ (max u 1) ^ (-1 / α_exp) :=
      Continuous.rpow_const (continuous_id'.max continuous_const) fun u ↦
        Or.inl (lt_of_lt_of_le zero_lt_one (le_max_right u 1)).ne'
    exact hrpow.congr fun u ↦ by simp [polyTimeParam, hα0]
  have hK_meas : Measurable fun u : ℝ ↦ ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊ :=
    (Continuous.rpow_const hp_cont fun _ ↦ Or.inl (Ioc01.coe_pos _).ne').measurable.nat_floor
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.log
        ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖) volume :=
    (aestronglyMeasurable_oscPrefix a b (fun w ↦ Real.log ‖shiftedInvMould s val w‖)
      (polyTimeParam α_exp) hp_cont
      (fun u ↦ ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊) hK_meas).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [shiftedInvPolyNet_apply, oscillatingNet_apply])
  let g : ℝ → ℝ := fun u ↦
    Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (polyTimeParam α_exp u)‖
  have hbound : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 2 * |c| * u ^ (1 / α_exp) + M := fun u hu ↦ by
    have hu0 : 0 < u := by linarith
    set K := ⌊((polyTimeParam α_exp u : Ioc01) : ℝ) ^ (-α_exp)⌋₊
    set N := invWindow (polyTimeParam α_exp u)
    have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
      (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b) K
      (polyTimeParam α_exp u)
    have hinv_le : (N : ℝ) ≤ u ^ (1 / α_exp) := by
      have hinv : ((polyTimeParam α_exp u : Ioc01) : ℝ)⁻¹ = u ^ (1 / α_exp) := by
        rw [polyTimeParam_coe_of_pos_of_one_le hα0 hu, ← Real.rpow_neg hu0.le, neg_div, neg_neg]
      simpa only [N, hinv] using invWindow_le_inv (polyTimeParam α_exp u)
    have hmin_le : ((min K (2 * N) : ℕ) : ℝ) ≤ 2 * u ^ (1 / α_exp) := by
      have h1 : ((min K (2 * N) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      linarith
    have htr := abs_add_le (((min K (2 * N) : ℕ) : ℝ) * c)
      (g u - ((min K (2 * N) : ℕ) : ℝ) * c)
    rw [show ((min K (2 * N) : ℕ) : ℝ) * c + (g u - ((min K (2 * N) : ℕ) : ℝ) * c) = g u by
      ring] at htr
    have hmul_abs : |((min K (2 * N) : ℕ) : ℝ) * c| = ((min K (2 * N) : ℕ) : ℝ) * |c| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmul_abs] at htr
    have hap' : |g u - ((min K (2 * N) : ℕ) : ℝ) * c| ≤ M := by
      simpa only [g, shiftedInvPolyNet_apply, oscillatingNet_apply, c, M] using hap
    nlinarith [abs_nonneg c]
  have hint : ∀ U : ℝ, 1 ≤ U → IntervalIntegrable (fun u ↦ g u / u) volume 1 U := fun U hU ↦ by
    have hdiv_meas :
        AEStronglyMeasurable (fun u : ℝ ↦ g u / u) (volume.restrict (Set.uIoc 1 U)) := by
      have hmul : AEStronglyMeasurable (fun u : ℝ ↦ u⁻¹ * g u)
          (volume.restrict (Set.uIoc 1 U)) :=
        measurable_id'.inv.aestronglyMeasurable.smul hmeas.restrict
      exact hmul.congr (Filter.Eventually.of_forall fun u ↦ by simp only [div_eq_inv_mul])
    refine (intervalIntegrable_const (c := 2 * |c| * U ^ (1 / α_exp) + M)).mono_fun' hdiv_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hU] at hu
    have hu1 : 1 ≤ u := hu.1.le
    have hu0 : 0 < u := by linarith
    have hrpow : u ^ (1 / α_exp) ≤ U ^ (1 / α_exp) :=
      Real.rpow_le_rpow hu0.le hu.2 (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0]
    exact (div_le_self (abs_nonneg _) hu1).trans (by nlinarith [hbound u hu1, abs_nonneg c])
  refine ⟨hint, ?_⟩
  have hdiv_tend := tendsto_log_norm_shiftedInvPolyNet_div_of_one_lt hα1 hs hval a b
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdiv_tend (ε / 2) (half_pos hε)
  let U₀ : ℝ := max R 1
  have hU₀_ge : 1 ≤ U₀ := le_max_right R 1
  have hU₀_lt : ∀ u : ℝ, U₀ ≤ u → |g u / u| < ε / 2 := fun u hu ↦ by
    simpa [Real.dist_eq, g, abs_div] using hR u ((le_max_left R 1).trans hu)
  let C₀ : ℝ := ∫ u in (1 : ℝ)..U₀, |g u / u|
  obtain ⟨U₁, hU₁⟩ := ((by simpa using tendsto_inv_atTop_zero.const_mul C₀ :
    Filter.Tendsto (fun u : ℝ ↦ C₀ * u⁻¹) Filter.atTop (𝓝 0)).eventually_lt_const
    (half_pos hε)).exists_forall_of_atTop
  refine ⟨max U₀ U₁, fun U hU ↦ ?_⟩
  have hU0 : U₀ ≤ U := (le_max_left U₀ U₁).trans hU
  have hU1 : U₁ ≤ U := (le_max_right U₀ U₁).trans hU
  have h1U₀ : 1 ≤ U₀ := hU₀_ge
  have h1U : 1 ≤ U := h1U₀.trans hU0
  have hU_pos : 0 < U := by linarith
  have hint1 : IntervalIntegrable (fun u ↦ g u / u) volume 1 U₀ := hint U₀ h1U₀
  have hint2 : IntervalIntegrable (fun u ↦ g u / u) volume U₀ U :=
    (hint U h1U).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h1U₀ hU0))
  have hsplit : ∫ u in (1 : ℝ)..U, g u / u =
      (∫ u in (1 : ℝ)..U₀, g u / u) + ∫ u in U₀..U, g u / u :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hI1 : |∫ u in (1 : ℝ)..U₀, g u / u| ≤ C₀ := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun u ↦ g u / u) h1U₀
  have hI2 : |∫ u in U₀..U, g u / u| ≤ (U - U₀) * (ε / 2) := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u ↦ g u / u) (g := fun _ ↦ ε / 2) hU0
      (Filter.Eventually.of_forall fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact (hU₀_lt u hu.1.le).le)
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hm
    linarith
  have hsum : |∫ u in (1 : ℝ)..U, g u / u| ≤ C₀ + (U - U₀) * (ε / 2) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hI1 hI2)
  have hmul : U⁻¹ * |∫ u in (1 : ℝ)..U, g u / u| ≤ U⁻¹ * C₀ + ((U - U₀) / U) * (ε / 2) := by
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hU_pos.le)
    linarith [show U⁻¹ * (C₀ + (U - U₀) * (ε / 2)) = U⁻¹ * C₀ + ((U - U₀) / U) * (ε / 2) by
      ring]
  have hC₀U : U⁻¹ * C₀ < ε / 2 := by
    simpa [mul_comm C₀ U⁻¹] using hU₁ U hU1
  have hfrac : (U - U₀) / U ≤ 1 := by
    rw [div_le_one hU_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hU_pos)]
  nlinarith [hε]

/-- Unadapted logarithmic Cesàro divergence: for every `α_exp > 0`, `0 < s`, positive letter
encoding `val`, and letters `a, b` with `(s + val a) * (s + val b) ≠ 1`,
`shiftedInvPolyNet α_exp s val (oscillatingNet a b)` has no finite logarithmic Cesàro mean `L`. -/
theorem not_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet {α : Type*} {α_exp s : ℝ}
    {val : α → ℝ} (hα0 : 0 < α_exp) (hs : 0 < s) (hval : ∀ x : α, 0 < val x)
    {a b : α} (hne : (s + val a) * (s + val b) ≠ 1) (L : ℝ) :
    ¬ HasLogCesaroMean (shiftedInvPolyNet α_exp s val (oscillatingNet a b)) L := by
  rintro ⟨_, hint, htend⟩
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hc_ne : c ≠ 0 := mul_ne_zero (by norm_num)
    (Real.log_ne_zero_of_pos_of_ne_one
      (mul_pos (by linarith [hval a]) (by linarith [hval b])) hne)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  let M' : ℝ := |c| * M
  have hM' : 0 ≤ M' := by positivity
  let β_exp : ℝ := min α_exp 1
  have hβ0 : 0 < β_exp := lt_min hα0 zero_lt_one
  have hβ1 : β_exp ≤ 1 := min_le_right _ _
  have hβα : β_exp ≤ α_exp := min_le_left _ _
  let f : ℝ → ℝ := fun t ↦
    Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (dyadicTimeParam t)‖ / t
  have hf_lb : ∀ t : ℝ, 1 ≤ t →
      c ^ 2 * (2 : ℝ) ^ (β_exp * t) - (c ^ 2 + M') ≤ c * (t * f t) ∧ -M' ≤ c * f t :=
    fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith
      have htpos : 0 < t := by linarith
      have hpow_eq : ((dyadicTimeParam t : Ioc01) : ℝ) ^ (-α_exp) = (2 : ℝ) ^ (α_exp * t) := by
        rw [dyadicTimeParam_coe_of_nonneg ht0, ← Real.rpow_mul zero_le_two,
          show -t * -α_exp = α_exp * t by ring]
      set m := min ⌊(2 : ℝ) ^ (α_exp * t)⌋₊ (2 * invWindow (dyadicTimeParam t))
      have hm_lb : ⌊(2 : ℝ) ^ (β_exp * t)⌋₊ ≤ m := by
        have hm1 : ⌊(2 : ℝ) ^ (β_exp * t)⌋₊ ≤ ⌊(2 : ℝ) ^ (α_exp * t)⌋₊ := Nat.floor_mono
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hβα, ht0]))
        have hm2 : ⌊(2 : ℝ) ^ (β_exp * t)⌋₊ ≤ 2 * invWindow (dyadicTimeParam t) := by
          rw [invWindow_dyadicTimeParam ht0]
          have hle : ⌊(2 : ℝ) ^ (β_exp * t)⌋₊ ≤ ⌊(2 : ℝ) ^ t⌋₊ := Nat.floor_mono
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hβ1, ht0]))
          omega
        exact le_min hm1 hm2
      have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
        (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b)
        ⌊((dyadicTimeParam t : Ioc01) : ℝ) ^ (-α_exp)⌋₊ (dyadicTimeParam t)
      rw [hpow_eq] at hap
      have htf : t * f t =
          Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (dyadicTimeParam t)‖ :=
        mul_div_cancel₀ _ htpos.ne'
      have hcdiff : |c * (t * f t) - (m : ℝ) * c ^ 2| ≤ M' := by
        rw [show c * (t * f t) - (m : ℝ) * c ^ 2 = c * (t * f t - (m : ℝ) * c) by ring,
          abs_mul, htf]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [m, shiftedInvPolyNet_apply, oscillatingNet_apply, hpow_eq] using hap)
          (abs_nonneg c)
      have h1 : (m : ℝ) * c ^ 2 - M' ≤ c * (t * f t) := by
        linarith [(abs_le.mp hcdiff).1]
      have hm_real : (⌊(2 : ℝ) ^ (β_exp * t)⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_lb
      have hfl : (2 : ℝ) ^ (β_exp * t) - 1 ≤ (⌊(2 : ℝ) ^ (β_exp * t)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (β_exp * t))]
      have hfn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hnn : 0 ≤ (m : ℝ) * c ^ 2 := mul_nonneg hfn hc2.le
      have h2 : -M' * t ≤ c * f t * t := by nlinarith
      exact ⟨by nlinarith [hc2], (mul_le_mul_iff_left₀ htpos).mp h2⟩
  let κ : ℝ := Real.log 2 * β_exp / 2
  have hκ : 0 < κ := div_pos (mul_pos (Real.log_pos one_lt_two) hβ0) zero_lt_two
  have hexp_top : Filter.Tendsto (fun T : ℝ ↦ (2 : ℝ) ^ (β_exp * (T / 2)) / T)
      Filter.atTop Filter.atTop := by
    have hexp1 : Filter.Tendsto (fun x : ℝ ↦ Real.exp x / x) Filter.atTop Filter.atTop := by
      simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1
    refine (Filter.Tendsto.const_mul_atTop hκ
      (hexp1.comp (tendsto_id.const_mul_atTop hκ))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * (β_exp * (T / 2)) = κ * T by dsimp [κ]; ring]
    field_simp [hκ.ne', hT.ne']
  have hub := (htend.const_mul c).eventually (gt_mem_nhds (by linarith : c * L < c * L + 1))
  have hbig1 := hexp_top.eventually_ge_atTop
    ((2 / c ^ 2) * (c * L + 1 + M' + (c ^ 2 + M') / 2) + 1)
  have hbig2 := (tendsto_id.const_mul_atTop (half_pos hβ0)).eventually_ge_atTop
    (Real.logb 2 ((c ^ 2 + M') / c ^ 2) + 1)
  obtain ⟨T, ⟨⟨hT2, hTub⟩, hTexp⟩, hTpos_num⟩ :=
    ((((Filter.eventually_ge_atTop (2 : ℝ)).and hub).and hbig1).and hbig2).exists
  have hT1 : 1 ≤ T := by linarith
  have hThalf1 : 1 ≤ T / 2 := by linarith
  have hThalf_le : T / 2 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hnum_nonneg : 0 ≤ c ^ 2 * (2 : ℝ) ^ (β_exp * (T / 2)) - (c ^ 2 + M') := by
    have hrp : (c ^ 2 + M') / c ^ 2 ≤ (2 : ℝ) ^ (β_exp * (T / 2)) := by
      rw [← Real.rpow_logb zero_lt_two (by norm_num) (div_pos (by positivity) hc2)]
      exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by dsimp at hTpos_num; linarith)).le
    linarith [(div_le_iff₀ hc2).mp hrp]
  have hint1 : IntervalIntegrable (fun t ↦ c * f t) volume 1 (T / 2) :=
    (hint (T / 2) hThalf1).const_mul c
  have hint2 : IntervalIntegrable (fun t ↦ c * f t) volume (T / 2) T :=
    ((hint T hT1).mono_set (Set.uIcc_subset_uIcc_right
      (Set.mem_uIcc_of_le hThalf1 hThalf_le))).const_mul c
  have hI1 : -M' * (T / 2 - 1) ≤ ∫ t in (1 : ℝ)..(T / 2), c * f t := by
    have h := intervalIntegral.integral_mono_on hThalf1 intervalIntegrable_const hint1
      fun t ht ↦ (hf_lb t ht.1).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  let B : ℝ := (c ^ 2 * (2 : ℝ) ^ (β_exp * (T / 2)) - (c ^ 2 + M')) / T
  have hI2 : (T - T / 2) * B ≤ ∫ t in (T / 2)..T, c * f t := by
    simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on hThalf_le intervalIntegrable_const hint2 fun t ht ↦ by
        have ht1 : 1 ≤ t := hThalf1.trans ht.1
        have htpos : 0 < t := by linarith
        have hmono : (2 : ℝ) ^ (β_exp * (T / 2)) ≤ (2 : ℝ) ^ (β_exp * t) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [ht.1, hβ0])
        have hstep : c ^ 2 * (2 : ℝ) ^ (β_exp * (T / 2)) - (c ^ 2 + M') ≤ c * (t * f t) :=
          (by nlinarith : _ ≤ c ^ 2 * (2 : ℝ) ^ (β_exp * t) - (c ^ 2 + M')).trans (hf_lb t ht1).1
        exact (div_le_div_of_nonneg_left hnum_nonneg htpos ht.2).trans
          ((div_le_iff₀ htpos).mpr (by linarith))
  have hlb_tot : -M' + (c ^ 2 / 2) * ((2 : ℝ) ^ (β_exp * (T / 2)) / T) - (c ^ 2 + M') / 2 ≤
      c * (T⁻¹ * ∫ t in (1 : ℝ)..T, f t) := by
    rw [show c * (T⁻¹ * ∫ t in (1 : ℝ)..T, f t) = T⁻¹ * ∫ t in (1 : ℝ)..T, c * f t by
      rw [intervalIntegral.integral_const_mul]; ring,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hmul_lb := mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (inv_nonneg.mpr hT0.le)
    rw [show T⁻¹ * (-M' * (T / 2 - 1) + (T - T / 2) * B) =
        -M' / 2 + M' * T⁻¹ + (c ^ 2 / 2) * ((2 : ℝ) ^ (β_exp * (T / 2)) / T) -
          ((c ^ 2 + M') / 2) * T⁻¹ by dsimp [B]; field_simp [hT0.ne']; ring] at hmul_lb
    have hsub1 : ((c ^ 2 + M') / 2) * T⁻¹ ≤ (c ^ 2 + M') / 2 :=
      mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hT1)
    linarith [show 0 ≤ M' * T⁻¹ by positivity]
  have hbig_mul := mul_le_mul_of_nonneg_left hTexp (by positivity : 0 ≤ c ^ 2 / 2)
  have hcancel : (c ^ 2 / 2) * ((2 / c ^ 2) * (c * L + 1 + M' + (c ^ 2 + M') / 2) + 1) =
      c * L + 1 + M' + (c ^ 2 + M') / 2 + c ^ 2 / 2 := by
    field_simp [hc_ne]
  have hTub' : c * (T⁻¹ * ∫ t in (1 : ℝ)..T, f t) < c * L + 1 := hTub
  linarith

/-- Balanced-product locus in `\label{rem:scale_renorm}`: whenever `(s + val a) * (s + val b) = 1`,
each complete `ab`-pair has unit norm and `shiftedInvPolyNet α_exp s val (oscillatingNet a b)`
has convergent logarithmic Cesàro mean equal to `0`. -/
theorem hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one {α : Type*}
    {α_exp s : ℝ} {val : α → ℝ} (hs : 0 < s) (hval : ∀ x : α, 0 < val x) {a b : α}
    (hmul1 : (s + val a) * (s + val b) = 1) :
    HasLogCesaroMean (shiftedInvPolyNet α_exp s val (oscillatingNet a b)) 0 := by
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hc0 : -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b)) = 0 := by
    rw [hmul1, Real.log_one, mul_zero]
  have hp_cont : Continuous fun t : ℝ ↦ ((dyadicTimeParam t : Ioc01) : ℝ) :=
    continuous_coe_dyadicTimeParam
  have hK_meas : Measurable fun t : ℝ ↦
      ⌊((dyadicTimeParam t : Ioc01) : ℝ) ^ (-α_exp)⌋₊ :=
    (Continuous.rpow_const hp_cont fun _ ↦ Or.inl (Ioc01.coe_pos _).ne').measurable.nat_floor
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (dyadicTimeParam t)‖)
      volume :=
    (aestronglyMeasurable_oscPrefix a b (fun w ↦ Real.log ‖shiftedInvMould s val w‖)
      dyadicTimeParam hp_cont
      (fun t ↦ ⌊((dyadicTimeParam t : Ioc01) : ℝ) ^ (-α_exp)⌋₊) hK_meas).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [shiftedInvPolyNet_apply, oscillatingNet_apply])
  have hces := cesaro_smul_of_floor_approx
    (fun t ↦
      Real.log ‖shiftedInvPolyNet α_exp s val (oscillatingNet a b) (dyadicTimeParam t)‖)
    0 M (by positivity) hmeas fun t _ ↦ by
      have hap := log_norm_shiftedInvMould_oscillatingRawNet_approx
        (by linarith [hval a] : 0 < s + val a) (by linarith [hval b] : 0 < s + val b)
        ⌊((dyadicTimeParam t : Ioc01) : ℝ) ^ (-α_exp)⌋₊ (dyadicTimeParam t)
      rw [hc0, mul_zero] at hap
      simpa only [shiftedInvPolyNet_apply, oscillatingNet_apply, Real.norm_eq_abs, smul_eq_mul,
        mul_zero, M] using hap
  refine ⟨fun _ _ ↦ ?_, fun T hT ↦ by simpa only [smul_eq_mul, div_eq_inv_mul] using hces.1 T hT,
    hces.2.congr fun T ↦ by simp only [smul_eq_mul, div_eq_inv_mul]⟩
  rw [shiftedInvPolyNet_apply]
  exact shiftedInvMould_ne_zero hs (fun x ↦ (hval x).le) _

/-- Genuine-carrier counterexample to unconditional logarithmic Cesàro divergence in
`\label{rem:scale_renorm}`: over `Bool` with `s = 1 / 4`, `val true = 1 / 4`,
`val false = 7 / 4`, and any `0 < α_exp`, `shiftedInvPolyNet` admits logarithmic Cesàro mean `0`
because `(s + val true) * (s + val false) = 1`. -/
theorem exists_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet {α_exp : ℝ} (_hα0 : 0 < α_exp) :
    ∃ (val : Bool → ℝ) (s : ℝ), 0 < s ∧ (∀ x : Bool, 0 < val x) ∧ val true ≠ val false ∧
      HasLogCesaroMean (shiftedInvPolyNet α_exp s val (oscillatingNet true false)) 0 := by
  let val : Bool → ℝ := fun x ↦ if x then 1 / 4 else 7 / 4
  have hval : ∀ x : Bool, 0 < val x := fun x ↦ by cases x <;> norm_num [val]
  have hne : val true ≠ val false := by norm_num [val]
  have hmul1 : (1 / 4 + val true) * (1 / 4 + val false) = 1 := by norm_num [val]
  exact ⟨val, 1 / 4, by norm_num, hval, hne,
    hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one (by norm_num) hval hmul1⟩

/-- Pointwise convergence to `0`: when `1 < s + val a` and `1 < s + val b`, each factor has norm
strictly less than `1`, so `shiftedInvLogNet s val (oscillatingNet a b) ε → 0` as `ε → 0⁺`. -/
theorem tendsto_shiftedInvLogNet_oscillatingNet_zero {α : Type*} {s : ℝ} {val : α → ℝ}
    {a b : α} (ha : 1 < s + val a) (hb : 1 < s + val b) :
    Filter.Tendsto (shiftedInvLogNet s val (oscillatingNet a b)) atZeroIoc (𝓝 0) := by
  have ha0 : 0 < s + val a := by linarith
  have hb0 : 0 < s + val b := by linarith
  let c : ℝ := -(1 / 2 : ℝ) * Real.log ((s + val a) * (s + val b))
  let M : ℝ := |Real.log (s + val a)| + |Real.log (s + val b)|
  have hc_neg : c < 0 := by
    dsimp [c]
    nlinarith [Real.log_pos (by nlinarith : (1 : ℝ) < (s + val a) * (s + val b))]
  have hmin_top : Filter.Tendsto
      (fun ε : Ioc01 ↦ ((min (logWindow ε) (2 * invWindow ε) : ℕ) : ℝ))
      atZeroIoc Filter.atTop := Filter.tendsto_atTop.mpr fun B ↦ by
    filter_upwards [tendsto_logWindow_atZeroIoc.eventually_ge_atTop ⌈B⌉₊,
      tendsto_invWindow_atZeroIoc.eventually_ge_atTop ⌈B⌉₊] with ε h1 h2
    exact (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_min h1 (by omega)))
  have hexp0 : Filter.Tendsto
      (fun ε : Ioc01 ↦ Real.exp (((min (logWindow ε) (2 * invWindow ε) : ℕ) : ℝ) * c + M))
      atZeroIoc (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_add
      (Filter.Tendsto.atTop_mul_const_of_neg hc_neg hmin_top) tendsto_const_nhds)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [sub_zero]
  have hne : shiftedInvLogNet s val (oscillatingNet a b) ε ≠ 0 := by
    rw [shiftedInvLogNet_apply, oscillatingNet_apply, oscillatingRawNet_def]
    split_ifs
    · exact shiftedInvMould_pair_pow_ne_zero ha0 hb0 _ _
    · exact shiftedInvMould_pair_pow_ne_zero hb0 ha0 _ _
  have hap := (abs_le.mp (log_norm_shiftedInvMould_oscillatingRawNet_approx ha0 hb0
    (logWindow ε) ε)).2
  rw [← Real.exp_log (norm_pos_iff.mpr hne)]
  exact Real.exp_le_exp.mpr (by
    simpa only [shiftedInvLogNet_apply, oscillatingNet_apply, c, M] using
      (by linarith : Real.log ‖shiftedInvMould s val _‖ ≤ _))

end Papers.arxiv_2608_20444

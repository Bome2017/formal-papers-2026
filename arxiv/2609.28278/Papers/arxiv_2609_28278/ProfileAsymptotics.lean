module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Log-Power Integrability, Asymptotics, and Numerical Stress Flux

One-dimensional logarithmic-power integrability, exact logarithmic primitives, near-axis
asymptotic expansions, and Appendix C stress-flux bounds for the Naito--Okuda--Ouyang (NOO)
biconcave red blood cell profile (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Log-power integrability and primitives**: `continuous_mul_abs_log_rpow`,
  `intervalIntegrable_mul_abs_log_rpow`, `integrableOn_Ioo_mul_abs_log_rpow`,
  `continuous_mul_abs_nooLog_rpow`, `intervalIntegrable_mul_abs_nooLog_rpow`,
  `integrableOn_Ioo_mul_abs_nooLog_rpow`, `continuous_mul_one_add_abs_log_rpow`,
  `intervalIntegrable_mul_one_add_abs_log_rpow`, `integrableOn_Ioo_mul_one_add_abs_log_rpow`,
  `intervalIntegrable_nooZPrime`, `intervalIntegrable_nooCurvatureIntegrand`,
  `intervalIntegrable_nooHelfrichIntegrand`, `hasDerivAt_half_sq_mul_log_sub_quarter`,
  `integral_mul_nooLog`, `hasDerivAt_half_sq_mul_logSq_sub`, `integral_mul_nooLog_sq`.
- **Asymptotic expansions and Appendix C flux**: `isBigO_nooZPrime_sub_nooQ`,
  `isBigO_nooHeight_asymptotic`, `isBigO_nooLocalHelfrichEnergy_asymptotic`,
  `tendsto_nooLocalHelfrichEnergy_zero`, `nooFlux_neg_one_one`, `tendsto_nooFlux`,
  `abs_nooFlux_neg_one_one_sub_le`.

## Source correspondence

- `\eqref{eq:flux}` (line 270): `tendsto_nooFlux`.
- `\eqref{eq:zprime}`, `\eqref{eq:graphasymptotic}`, `\eqref{eq:logintegrable}` (lines 366–392):
  `isBigO_nooZPrime_sub_nooQ`, `integral_mul_nooLog`, `isBigO_nooHeight_asymptotic`,
  `integrableOn_Ioo_mul_abs_log_rpow`.
- `\eqref{eq:Atotal}`, `\eqref{eq:energylocal}`, `\eqref{eq:energyasymptotic}` (lines 410–419):
  `intervalIntegrable_nooCurvatureIntegrand`, `intervalIntegrable_nooHelfrichIntegrand`,
  `isBigO_nooLocalHelfrichEnergy_asymptotic`, `tendsto_nooLocalHelfrichEnergy_zero`.
- Appendix C numerical flux convergence (`c₀ = -1`, `ρB = 1`, lines 539–557):
  `nooFlux_neg_one_one`, `abs_nooFlux_neg_one_one_sub_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Log-power integrability and exact primitives -/

private lemma sq_lt_one_of_abs_lt_one_aux {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

private lemma sqrt_one_sub_nooQ_sq_ne_zero_aux {c₀ ρB ε : ℝ}
    (hq : ∀ ρ ∈ Ioc 0 ε, |nooQ c₀ ρB ρ| < 1) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ε) :
    Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) ≠ 0 := by
  have hqabs : |nooQ c₀ ρB ρ| < 1 := by
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
    · simp
    · exact hq ρ ⟨hρ0, hρ.2⟩
  exact (Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_of_abs_lt_one_aux hqabs))).ne'

private lemma continuousOn_sqrt_one_sub_nooQ_sq_aux (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (s : Set ℝ) :
    ContinuousOn (fun ρ ↦ Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2)) s :=
  ((continuous_const.sub ((continuous_nooQ c₀ hρB).pow 2)).sqrt).continuousOn

private lemma tendsto_mul_abs_log_rpow_nhdsGT_zero {p : ℝ} :
    Tendsto (fun r : ℝ ↦ r * |Real.log r| ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hlo : (fun r : ℝ ↦ |Real.log r| ^ p) =o[𝓝[>] 0] fun r ↦ r ^ (-1 : ℝ) :=
    _root_.isLittleO_abs_log_rpow_rpow_nhdsGT_zero p (by norm_num)
  refine hlo.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : (0 : ℝ) < r := hr
  rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

/-- For every `p ≥ 0`, `r ↦ r * |Real.log r| ^ p` is continuous on all of `ℝ`. -/
theorem continuous_mul_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun r : ℝ ↦ r * |Real.log r| ^ p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · have hgt : Tendsto (fun t : ℝ ↦ t * |Real.log t| ^ p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_mul_abs_log_rpow_nhdsGT_zero
    have hlt : Tendsto (fun t : ℝ ↦ t * |Real.log t| ^ p) (𝓝[<] 0) (𝓝 0) := by
      have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((continuous_neg : Continuous fun t : ℝ ↦ -t).tendsto 0).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact neg_pos.mpr ht
      have hneg : Tendsto (fun t : ℝ ↦ -((-t) * |Real.log (-t)| ^ p)) (𝓝[<] 0) (𝓝 (-0)) :=
        (hgt.comp hneg_map).neg
      rw [neg_zero] at hneg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [Real.log_neg_eq_log]
    have hne : Tendsto (fun t : ℝ ↦ t * |Real.log t| ^ p) (𝓝[≠] 0) (𝓝 0) := by
      rw [← Iio_union_Ioi, nhdsWithin_union]
      exact hlt.sup hgt
    have hwa : ContinuousWithinAt (fun t : ℝ ↦ t * |Real.log t| ^ p) {0}ᶜ 0 := by
      simpa [ContinuousWithinAt] using hne
    have huniv : insert (0 : ℝ) ({0}ᶜ) = univ := by ext x; simp [em]
    rw [← continuousWithinAt_univ, ← huniv]
    exact continuousWithinAt_insert_self.mpr hwa
  · exact continuousAt_id.mul
      (((Real.continuousAt_log hr).abs).rpow_const (Or.inr hp))

/-- For any `p ≥ 0` and `ε > 0`, `r ↦ r * |Real.log r| ^ p` is interval integrable on `[0, ε]`. -/
theorem intervalIntegrable_mul_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun r : ℝ ↦ r * |Real.log r| ^ p) volume 0 ε :=
  (continuous_mul_abs_log_rpow hp).continuousOn.intervalIntegrable_of_Icc hε.le

/-- For any `p ≥ 0` and `ε > 0`, `r ↦ r * |Real.log r| ^ p` is integrable on `(0, ε)`. -/
theorem integrableOn_Ioo_mul_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ r * |Real.log r| ^ p) (Ioo 0 ε) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp
    (intervalIntegrable_mul_abs_log_rpow hp hε)

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hm hp
  have h2 : (2 * max a b) ^ p = 2 ^ p * (max a b) ^ p :=
    Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inl ha))
  have h3 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]
      linarith [Real.rpow_nonneg hb p]
  calc (a + b) ^ p ≤ 2 ^ p * (max a b) ^ p := h1.trans_eq h2
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For `p ≥ 0` and `ρB > 0`, `r ↦ r * |nooLog ρB r| ^ p` is continuous on all of `ℝ`. -/
theorem continuous_mul_abs_nooLog_rpow {p : ℝ} (hp : 0 ≤ p) {ρB : ℝ} (hρB : 0 < ρB) :
    Continuous (fun r : ℝ ↦ r * |nooLog ρB r| ^ p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, show (0 : ℝ) * |nooLog ρB 0| ^ p = 0 by simp]
    have hbd : ∀ t : ℝ,
        ‖t * |nooLog ρB t| ^ p‖ ≤
          2 ^ p * (|t| * |Real.log t| ^ p + |t| * |Real.log ρB| ^ p) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have hle : |nooLog ρB t| ≤ |Real.log t| + |Real.log ρB| := by
          rw [nooLog_eq_sub hρB.ne' ht]
          exact abs_sub _ _
        have hrp : |nooLog ρB t| ^ p ≤ 2 ^ p * (|Real.log t| ^ p + |Real.log ρB| ^ p) :=
          (Real.rpow_le_rpow (abs_nonneg _) hle hp).trans
            (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp)
        calc |t| * |nooLog ρB t| ^ p
            ≤ |t| * (2 ^ p * (|Real.log t| ^ p + |Real.log ρB| ^ p)) :=
              mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
          _ = 2 ^ p * (|t| * |Real.log t| ^ p + |t| * |Real.log ρB| ^ p) := by ring
    have h1 : Tendsto (fun t : ℝ ↦ |t| * |Real.log t| ^ p) (𝓝 0) (𝓝 0) := by
      have hcon : Continuous (fun t : ℝ ↦ |t * |Real.log t| ^ p|) :=
        (continuous_mul_abs_log_rpow hp).abs
      have ht0 := hcon.tendsto 0
      simp only [zero_mul, abs_zero] at ht0
      refine ht0.congr (fun t ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have h2 : Tendsto (fun t : ℝ ↦ |t| * |Real.log ρB| ^ p) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto 0).mul_const (|Real.log ρB| ^ p)
    exact squeeze_zero_norm hbd (by simpa using (h1.add h2).const_mul (2 ^ p))
  · have hlog : ContinuousAt (nooLog ρB) r := by
      have hfun : nooLog ρB = fun t ↦ Real.log (t / ρB) := funext (nooLog_def ρB)
      rw [hfun]
      have hdiv : ContinuousAt (fun t : ℝ ↦ t / ρB) r := continuousAt_id.div_const ρB
      exact (Real.continuousAt_log (div_ne_zero hr hρB.ne')).comp_of_eq hdiv rfl
    exact continuousAt_id.mul ((hlog.abs).rpow_const (Or.inr hp))

/-- For `p ≥ 0`, `ρB > 0`, and `ε > 0`, `r ↦ r * |nooLog ρB r| ^ p` is interval integrable on
`[0, ε]`. -/
theorem intervalIntegrable_mul_abs_nooLog_rpow {p : ℝ} (hp : 0 ≤ p) {ρB ε : ℝ} (hρB : 0 < ρB)
    (hε : 0 < ε) :
    IntervalIntegrable (fun r : ℝ ↦ r * |nooLog ρB r| ^ p) volume 0 ε :=
  (continuous_mul_abs_nooLog_rpow hp hρB).continuousOn.intervalIntegrable_of_Icc hε.le

/-- For `p ≥ 0`, `ρB > 0`, and `ε > 0`, `r ↦ r * |nooLog ρB r| ^ p` is integrable on `(0, ε)`. -/
theorem integrableOn_Ioo_mul_abs_nooLog_rpow {p : ℝ} (hp : 0 ≤ p) {ρB ε : ℝ} (hρB : 0 < ρB)
    (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ r * |nooLog ρB r| ^ p) (Ioo 0 ε) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp
    (intervalIntegrable_mul_abs_nooLog_rpow hp hρB hε)

/-- For every `p ≥ 0`, `r ↦ r * (1 + |Real.log r|) ^ p` is continuous on all of `ℝ`. -/
theorem continuous_mul_one_add_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun r : ℝ ↦ r * (1 + |Real.log r|) ^ p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, show (0 : ℝ) * (1 + |Real.log 0|) ^ p = 0 by simp]
    have hbd : ∀ t : ℝ,
        ‖t * (1 + |Real.log t|) ^ p‖ ≤ 2 ^ p * (|t| + |t| * |Real.log t| ^ p) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hrp := add_rpow_le_two_rpow_mul zero_le_one (abs_nonneg (Real.log t)) hp
      rw [Real.one_rpow] at hrp
      calc |t| * (1 + |Real.log t|) ^ p
          ≤ |t| * (2 ^ p * (1 + |Real.log t| ^ p)) :=
            mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
        _ = 2 ^ p * (|t| + |t| * |Real.log t| ^ p) := by ring
    have h1 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs : Continuous fun t : ℝ ↦ |t|).tendsto 0
    have h2 : Tendsto (fun t : ℝ ↦ |t| * |Real.log t| ^ p) (𝓝 0) (𝓝 0) := by
      have ht0 := (continuous_mul_abs_log_rpow hp).abs.tendsto 0
      simp only [zero_mul, abs_zero] at ht0
      refine ht0.congr (fun t ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact squeeze_zero_norm hbd (by simpa using (h1.add h2).const_mul (2 ^ p))
  · exact continuousAt_id.mul
      ((continuousAt_const.add (Real.continuousAt_log hr).abs).rpow_const (Or.inr hp))

/-- For any `p ≥ 0` and `ε > 0`, `r ↦ r * (1 + |Real.log r|) ^ p` is interval integrable on
`[0, ε]`. -/
theorem intervalIntegrable_mul_one_add_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun r : ℝ ↦ r * (1 + |Real.log r|) ^ p) volume 0 ε :=
  (continuous_mul_one_add_abs_log_rpow hp).continuousOn.intervalIntegrable_of_Icc hε.le

/-- For any `p ≥ 0` and `ε > 0`, `r ↦ r * (1 + |Real.log r|) ^ p` is integrable on `(0, ε)`. -/
theorem integrableOn_Ioo_mul_one_add_abs_log_rpow {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ r * (1 + |Real.log r|) ^ p) (Ioo 0 ε) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp
    (intervalIntegrable_mul_one_add_abs_log_rpow hp hε)

private lemma continuous_mul_nooLog_sq {ρB : ℝ} (hρB : 0 < ρB) :
    Continuous (fun r : ℝ ↦ r * nooLog ρB r ^ 2) := by
  have hfun : (fun r : ℝ ↦ r * nooLog ρB r ^ 2) = fun r : ℝ ↦ r * |nooLog ρB r| ^ (2 : ℝ) := by
    ext r
    congr 1
    rw [← sq_abs, Real.rpow_two]
  rw [hfun]
  exact continuous_mul_abs_nooLog_rpow (by norm_num) hρB

private lemma continuous_nooCurvature_num {ρB : ℝ} (hρB : 0 < ρB) :
    Continuous (fun r : ℝ ↦ r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2)) := by
  have hfun : (fun r : ℝ ↦ r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2)) =
      fun r : ℝ ↦ 2 * (r * nooLog ρB r ^ 2) + 2 * nooQ 1 ρB r + r := by
    ext r
    rw [nooQ_def]
    ring
  rw [hfun]
  exact ((continuous_const.mul (continuous_mul_nooLog_sq hρB)).add
    (continuous_const.mul (continuous_nooQ 1 hρB))).add continuous_id

/-- Interval integrability of `nooZPrime c₀ ρB` on `[0, ε]` when `|nooQ c₀ ρB| < 1` on
`(0, ε]`. -/
theorem intervalIntegrable_nooZPrime {c₀ ρB ε : ℝ} (hρB : 0 < ρB) (hε : 0 ≤ ε)
    (hq : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1) :
    IntervalIntegrable (nooZPrime c₀ ρB) volume 0 ε :=
  (continuousOn_nooZPrime hρB hq).intervalIntegrable_of_Icc hε

/-- Interval integrability of the local curvature integrand
`r ↦ r * ((L(r) + 1)² + L(r)²) / √(1 - q(r)²)` on `[0, ε]` when `|q| < 1` on `(0, ε]`. -/
theorem intervalIntegrable_nooCurvatureIntegrand {c₀ ρB ε : ℝ} (hρB : 0 < ρB) (hε : 0 ≤ ε)
    (hq : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1) :
    IntervalIntegrable
      (fun r : ℝ ↦ r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2) /
        Real.sqrt (1 - nooQ c₀ ρB r ^ 2)) volume 0 ε :=
  ((continuous_nooCurvature_num hρB).continuousOn.div
    (continuousOn_sqrt_one_sub_nooQ_sq_aux c₀ hρB _)
    fun _ hr ↦ sqrt_one_sub_nooQ_sq_ne_zero_aux hq hr).intervalIntegrable_of_Icc hε

/-- Interval integrability of the local Helfrich integrand
`r ↦ r * L(r)² / √(1 - q(r)²)` on `[0, ε]` when `|q| < 1` on `(0, ε]`. -/
theorem intervalIntegrable_nooHelfrichIntegrand {c₀ ρB ε : ℝ} (hρB : 0 < ρB) (hε : 0 ≤ ε)
    (hq : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1) :
    IntervalIntegrable
      (fun r : ℝ ↦ r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2)) volume 0 ε :=
  ((continuous_mul_nooLog_sq hρB).continuousOn.div
    (continuousOn_sqrt_one_sub_nooQ_sq_aux c₀ hρB _)
    fun _ hr ↦ sqrt_one_sub_nooQ_sq_ne_zero_aux hq hr).intervalIntegrable_of_Icc hε

/-- Exact derivative of `(r² / 2) * L(r) - r² / 4` at `r > 0`: equals `r * L(r)`. -/
theorem hasDerivAt_half_sq_mul_log_sub_quarter {ρB r : ℝ} (hρB : 0 < ρB) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * nooLog ρB t - t ^ 2 / 4) (r * nooLog ρB r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
    convert ((hasDerivAt_pow 2 r).div_const 2) using 1
    simp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (r / 2) r := by
    convert ((hasDerivAt_pow 2 r).div_const 4) using 1
    ring
  have hd := (h1.mul (hasDerivAt_nooLog hρB hr)).sub h2
  convert hd using 1
  field_simp [hr.ne']
  ring

private lemma hasDerivAt_half_sq_mul_log_sub_quarter_zero {ρB : ℝ} (hρB : 0 < ρB) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * nooLog ρB t - t ^ 2 / 4) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ t / 2 * nooLog ρB t - t / 4) (𝓝[≠] 0) (𝓝 0) := by
    have hq : Tendsto (nooQ (1 / 2) ρB) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (nooQ (1 / 2) ρB) (𝓝 0) (𝓝 0) := by
        simpa only [nooQ_zero] using (continuous_nooQ (1 / 2) hρB).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun t : ℝ ↦ t / 4) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t / 4) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const (4 : ℝ)).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hsub := hq.sub ht
    simp only [sub_zero] at hsub
    refine hsub.congr (fun t ↦ ?_)
    rw [nooQ_def]
    ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp [ht]

/-- Exact definite integral `∫₀ʳ t * nooLog ρB t dt = r² / 2 * nooLog ρB r - r² / 4` for
`r ≥ 0`. -/
theorem integral_mul_nooLog {ρB r : ℝ} (hρB : 0 < ρB) (hr : 0 ≤ r) :
    (∫ t in (0 : ℝ)..r, t * nooLog ρB t) = r ^ 2 / 2 * nooLog ρB r - r ^ 2 / 4 := by
  have hderiv : ∀ t ∈ uIcc 0 r,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 * nooLog ρB x - x ^ 2 / 4) (t * nooLog ρB t) t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hasDerivAt_half_sq_mul_log_sub_quarter_zero hρB
    · exact hasDerivAt_half_sq_mul_log_sub_quarter hρB ht0
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * nooLog ρB t) volume 0 r := by
    have hfun : (fun t : ℝ ↦ t * nooLog ρB t) = nooQ 1 ρB := by
      ext t; rw [nooQ_def, one_mul]
    rw [hfun]
    exact (continuous_nooQ 1 hρB).intervalIntegrable 0 r
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact derivative of `(r² / 2) * (L(r)² - L(r) + 1/2)` at `r > 0`: equals `r * L(r)²`. -/
theorem hasDerivAt_half_sq_mul_logSq_sub {ρB r : ℝ} (hρB : 0 < ρB) (hr : 0 < r) :
    HasDerivAt
      (fun t : ℝ ↦ (t ^ 2 / 2) * (nooLog ρB t ^ 2 - nooLog ρB t + 1 / 2))
      (r * nooLog ρB r ^ 2) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
    convert ((hasDerivAt_pow 2 r).div_const 2) using 1
    simp
  have hL := hasDerivAt_nooLog hρB hr
  have h2 : HasDerivAt (fun t : ℝ ↦ nooLog ρB t ^ 2 - nooLog ρB t + 1 / 2)
      (2 * nooLog ρB r * (1 / r) - 1 / r) r := by
    have hsq : HasDerivAt (fun t : ℝ ↦ nooLog ρB t ^ 2)
        ((2 : ℕ) * nooLog ρB r ^ (2 - 1) * (1 / r)) r := hL.pow 2
    simpa using (hsq.sub hL).add_const (1 / 2)
  have hd := h1.mul h2
  convert hd using 1
  field_simp [hr.ne']
  ring

private lemma hasDerivAt_half_sq_mul_logSq_sub_zero {ρB : ℝ} (hρB : 0 < ρB) :
    HasDerivAt
      (fun t : ℝ ↦ (t ^ 2 / 2) * (nooLog ρB t ^ 2 - nooLog ρB t + 1 / 2)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hterm1 : Tendsto (fun t : ℝ ↦ t * nooLog ρB t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * nooLog ρB t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_nooLog_sq hρB).tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun t : ℝ ↦ t * nooLog ρB t) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (nooQ 1 ρB) (𝓝 0) (𝓝 0) := by
      simpa only [nooQ_zero] using (continuous_nooQ 1 hρB).tendsto 0
    refine (h0.mono_left nhdsWithin_le_nhds).congr (fun t ↦ ?_)
    rw [nooQ_def, one_mul]
  have hterm3 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const (2 : ℝ)).tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ (t * nooLog ρB t ^ 2 - t * nooLog ρB t + t / 2) / 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hterm1.sub hterm2).add hterm3).div_const 2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp [ht]

/-- Exact definite integral `∫₀^ε r * L(r)² dr = (ε² / 2) * (L(ε)² - L(ε) + 1/2)` for
`ε ≥ 0`. -/
theorem integral_mul_nooLog_sq {ρB ε : ℝ} (hρB : 0 < ρB) (hε : 0 ≤ ε) :
    (∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2) =
      (ε ^ 2 / 2) * (nooLog ρB ε ^ 2 - nooLog ρB ε + 1 / 2) := by
  have hderiv : ∀ r ∈ uIcc 0 ε,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * (nooLog ρB t ^ 2 - nooLog ρB t + 1 / 2))
        (r * nooLog ρB r ^ 2) r := by
    intro r hr
    rw [uIcc_of_le hε] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simpa using hasDerivAt_half_sq_mul_logSq_sub_zero hρB
    · exact hasDerivAt_half_sq_mul_logSq_sub hρB hr0
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * nooLog ρB r ^ 2) volume 0 ε :=
    (continuous_mul_nooLog_sq hρB).intervalIntegrable 0 ε
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### Asymptotic expansions -/

private lemma abs_inv_sqrt_one_sub_sq_sub_one_le {q : ℝ} (hq : |q| ≤ 1 / 2) :
    |1 / Real.sqrt (1 - q ^ 2) - 1| ≤ 2 * q ^ 2 := by
  have hq2 : q ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg q]
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 - q ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < Real.sqrt (1 - q ^ 2) := by linarith
  have hid : 1 / Real.sqrt (1 - q ^ 2) - 1 =
      q ^ 2 / (Real.sqrt (1 - q ^ 2) * (1 + Real.sqrt (1 - q ^ 2))) := by
    have hs2 : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
    have hprod_ne : Real.sqrt (1 - q ^ 2) * (1 + Real.sqrt (1 - q ^ 2)) ≠ 0 :=
      mul_ne_zero hs_pos.ne' (by linarith)
    field_simp [hs_pos.ne', hprod_ne]
    linear_combination -hs2
  rw [hid, abs_of_nonneg (div_nonneg (sq_nonneg q) (mul_nonneg hs_pos.le (by linarith)))]
  have hden : 1 / 2 ≤ Real.sqrt (1 - q ^ 2) * (1 + Real.sqrt (1 - q ^ 2)) := by
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg q]

private lemma abs_nooZPrime_sub_nooQ_le {c₀ ρB t : ℝ} (ht0 : 0 < t)
    (hqt : |nooQ c₀ ρB t| ≤ 1 / 2) :
    |nooZPrime c₀ ρB t - nooQ c₀ ρB t| ≤ 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) := by
  have hid : nooZPrime c₀ ρB t - nooQ c₀ ρB t =
      nooQ c₀ ρB t * (1 / Real.sqrt (1 - nooQ c₀ ρB t ^ 2) - 1) := by
    rw [nooZPrime_def]
    ring
  rw [hid, abs_mul]
  calc |nooQ c₀ ρB t| * |1 / Real.sqrt (1 - nooQ c₀ ρB t ^ 2) - 1|
      ≤ |nooQ c₀ ρB t| * (2 * nooQ c₀ ρB t ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_inv_sqrt_one_sub_sq_sub_one_le hqt) (abs_nonneg _)
    _ = 2 * |nooQ c₀ ρB t| ^ 3 := by
        rw [← sq_abs (nooQ c₀ ρB t)]
        ring
    _ = 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) := by
        rw [nooQ_def, abs_mul, abs_mul, abs_of_pos ht0]
        ring

/-- Asymptotic expansion of the slope: `z'(r) - q(r) = O(r³ |L(r)|³)` as `r → 0⁺`. -/
theorem isBigO_nooZPrime_sub_nooQ (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun r ↦ nooZPrime c₀ ρB r - nooQ c₀ ρB r) =O[𝓝[>] 0]
      fun r ↦ r ^ 3 * |nooLog ρB r| ^ 3 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine IsBigO.of_bound (2 * |c₀| ^ 3) ?_
  filter_upwards [Ioc_mem_nhdsGT hR0] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le 3) (pow_nonneg (abs_nonneg _) 3))]
  exact abs_nooZPrime_sub_nooQ_le hr.1 (hR r hr)

private lemma neg_nooLog_ge_and_abs_eq {ρB t : ℝ} (hρB : 0 < ρB) {k : ℕ} (hk : 1 ≤ k)
    (ht0 : 0 < t) (htk : t ≤ ρB * Real.exp (-(k : ℝ))) :
    (k : ℝ) ≤ -nooLog ρB t ∧ |nooLog ρB t| = -nooLog ρB t := by
  have hdiv : t / ρB ≤ Real.exp (-(k : ℝ)) := (div_le_iff₀' hρB).mpr htk
  have hlog_le : nooLog ρB t ≤ -(k : ℝ) := by
    rw [nooLog_def]
    calc Real.log (t / ρB) ≤ Real.log (Real.exp (-(k : ℝ))) :=
          Real.log_le_log (div_pos ht0 hρB) hdiv
      _ = -(k : ℝ) := Real.log_exp _
  have hk_le : (k : ℝ) ≤ -nooLog ρB t := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hneg_pos : 0 < -nooLog ρB t := by linarith
  exact ⟨hk_le, by rw [← abs_neg, abs_of_pos hneg_pos]⟩

private lemma integral_pow_mul_abs_nooLog_pow_le {ρB r : ℝ} (hρB : 0 < ρB)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr0 : 0 < r) (hrk : r ≤ ρB * Real.exp (-(k : ℝ))) :
    (∫ t in (0 : ℝ)..r, t ^ m * |nooLog ρB t| ^ k) ≤ r ^ (m + 1) * |nooLog ρB r| ^ k := by
  let F : ℝ → ℝ := fun t ↦ t ^ (m + 1) * (-nooLog ρB t) ^ k
  let F' : ℝ → ℝ := fun t ↦
    (m + 1 : ℝ) * (t ^ m * (-nooLog ρB t) ^ k) - (k : ℝ) * (t ^ m * (-nooLog ρB t) ^ (k - 1))
  have hcont_pow : ∀ j : ℕ, Continuous (fun t : ℝ ↦ t ^ m * (-nooLog ρB t) ^ j) := by
    intro j
    have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hfun : (fun t : ℝ ↦ t ^ m * (-nooLog ρB t) ^ j) =
        fun t : ℝ ↦ t ^ (m - 1) * (t * (-nooLog ρB t) ^ j) := by
      ext t
      rw [← mul_assoc, ← pow_succ, hm']
    rw [hfun]
    refine (continuous_pow (m - 1)).mul ?_
    have hlim0 : Tendsto (fun t : ℝ ↦ t * (-nooLog ρB t) ^ j) (𝓝 0) (𝓝 0) := by
      have hbd : ∀ t : ℝ, ‖t * (-nooLog ρB t) ^ j‖ ≤ |t| * |nooLog ρB t| ^ (j : ℝ) := by
        intro t
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, Real.rpow_natCast]
      have h0 := (continuous_mul_abs_nooLog_rpow (Nat.cast_nonneg j) hρB).abs.tendsto 0
      simp only [zero_mul, abs_zero] at h0
      refine squeeze_zero_norm hbd (h0.congr fun t ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simpa [ContinuousAt] using hlim0
    · have hlog : ContinuousAt (nooLog ρB) t := by
        have hfunL : nooLog ρB = fun x ↦ Real.log (x / ρB) := funext (nooLog_def ρB)
        rw [hfunL]
        have hdiv : ContinuousAt (fun x : ℝ ↦ x / ρB) t := continuousAt_id.div_const ρB
        exact (Real.continuousAt_log (div_ne_zero ht hρB.ne')).comp_of_eq hdiv rfl
      exact continuousAt_id.mul (hlog.neg.pow j)
  have hF_deriv : ∀ t ∈ uIcc 0 r, HasDerivAt F (F' t) t := by
    intro t ht
    rw [uIcc_of_le hr0.le] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [F', zero_pow (Nat.ne_of_gt hm), zero_mul, mul_zero, sub_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun x : ℝ ↦ x ^ m * (-nooLog ρB x) ^ k) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (Nat.ne_of_gt hm)] using (hcont_pow k).tendsto 0
      refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [F, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, zero_add, smul_eq_mul]
      rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ hx]
    · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) t
      have hlogneg : HasDerivAt (fun x : ℝ ↦ (-nooLog ρB x) ^ k)
          ((k : ℝ) * (-nooLog ρB t) ^ (k - 1) * (-(1 / t))) t :=
        ((hasDerivAt_nooLog hρB ht0).neg).pow k
      have hd := hpow.mul hlogneg
      convert hd using 1
      dsimp [F']
      field_simp [ht0.ne']
      ring
  have hF'_int : IntervalIntegrable F' volume 0 r :=
    ((continuous_const.mul (hcont_pow k)).sub
      (continuous_const.mul (hcont_pow (k - 1)))).intervalIntegrable 0 r
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ t ^ m * |nooLog ρB t| ^ k) volume 0 r := by
    have hfun : (fun t : ℝ ↦ t ^ m * |nooLog ρB t| ^ k) =
        fun t : ℝ ↦ t ^ (m - 1) * (t * |nooLog ρB t| ^ (k : ℝ)) := by
      ext t
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, Real.rpow_natCast]
    rw [hfun]
    exact ((continuous_pow (m - 1)).mul
      (continuous_mul_abs_nooLog_rpow (Nat.cast_nonneg k) hρB)).intervalIntegrable 0 r
  have hmono : ∀ t ∈ Icc 0 r, t ^ m * |nooLog ρB t| ^ k ≤ F' t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [F', zero_pow (Nat.ne_of_gt hm)]
    · obtain ⟨hk_le, habs⟩ := neg_nooLog_ge_and_abs_eq hρB hk ht0 (ht.2.trans hrk)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hneg_pos : 0 < -nooLog ρB t := by linarith
      rw [habs]
      have hpowk : (-nooLog ρB t) ^ k = (-nooLog ρB t) ^ (k - 1) * (-nooLog ρB t) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      have hgap : (-nooLog ρB t) ≤ (m + 1 : ℝ) * (-nooLog ρB t) - (k : ℝ) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      have hF'eq : F' t =
          t ^ m * (-nooLog ρB t) ^ (k - 1) * ((m + 1 : ℝ) * (-nooLog ρB t) - (k : ℝ)) := by
        dsimp [F']
        rw [hpowk]
        ring
      rw [hF'eq, hpowk, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hgap
        (mul_nonneg (pow_nonneg ht0.le m) (pow_nonneg hneg_pos.le (k - 1)))
  have hle_int := intervalIntegral.integral_mono_on hr0.le hint_lhs hF'_int hmono
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  obtain ⟨_, hr_abs⟩ := neg_nooLog_ge_and_abs_eq hρB hk hr0 hrk
  rw [hFTC, show F 0 = 0 by simp [F], sub_zero] at hle_int
  simpa [F, hr_abs] using hle_int

/-- Asymptotic expansion of the height profile:
`z(r) - z₀ - ((c₀ / 2) r² L(r) - (c₀ / 4) r²) = O(r⁴ |L(r)|³)` as `r → 0⁺`. -/
theorem isBigO_nooHeight_asymptotic (c₀ z₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun r ↦ (nooHeight c₀ ρB z₀ r - z₀) -
        ((c₀ / 2) * r ^ 2 * nooLog ρB r - (c₀ / 4) * r ^ 2)) =O[𝓝[>] 0]
      fun r ↦ r ^ 4 * |nooLog ρB r| ^ 3 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  let R₁ := min R (ρB * Real.exp (-3))
  have hR₁ : 0 < R₁ := lt_min hR0 (mul_pos hρB (Real.exp_pos _))
  refine IsBigO.of_bound (2 * |c₀| ^ 3) ?_
  filter_upwards [Ioc_mem_nhdsGT hR₁] with r hr
  have hrR : r ≤ R := hr.2.trans (min_le_left _ _)
  have hr_exp : r ≤ ρB * Real.exp (-(3 : ℕ)) := by
    simpa using hr.2.trans (min_le_right _ _)
  have hq : ∀ t ∈ Ioc 0 r, |nooQ c₀ ρB t| < 1 := fun t ht ↦
    lt_of_le_of_lt (hR t ⟨ht.1, ht.2.trans hrR⟩) (by norm_num)
  have hint_zp : IntervalIntegrable (nooZPrime c₀ ρB) volume 0 r :=
    intervalIntegrable_nooZPrime hρB hr.1.le hq
  have hint_q : IntervalIntegrable (nooQ c₀ ρB) volume 0 r :=
    (continuous_nooQ c₀ hρB).intervalIntegrable 0 r
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3))
      volume 0 r := by
    have hfun : (fun t : ℝ ↦ 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3)) =
        fun t : ℝ ↦ 2 * |c₀| ^ 3 * (t ^ 2 * (t * |nooLog ρB t| ^ (3 : ℝ))) := by
      ext t
      norm_cast
      ring
    rw [hfun]
    exact (continuous_const.mul ((continuous_pow 2).mul
      (continuous_mul_abs_nooLog_rpow (by norm_num) hρB))).intervalIntegrable 0 r
  have hmain : (c₀ / 2) * r ^ 2 * nooLog ρB r - (c₀ / 4) * r ^ 2 =
      ∫ t in (0 : ℝ)..r, nooQ c₀ ρB t := by
    have hmul : (∫ t in (0 : ℝ)..r, nooQ c₀ ρB t) =
        c₀ * ∫ t in (0 : ℝ)..r, t * nooLog ρB t := by
      simp_rw [nooQ_def, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hmul, integral_mul_nooLog hρB hr.1.le]
    ring
  have hdiff : (nooHeight c₀ ρB z₀ r - z₀) -
      ((c₀ / 2) * r ^ 2 * nooLog ρB r - (c₀ / 4) * r ^ 2) =
      ∫ t in (0 : ℝ)..r, (nooZPrime c₀ ρB t - nooQ c₀ ρB t) := by
    rw [nooHeight_def, add_sub_cancel_left, hmain, intervalIntegral.integral_sub hint_zp hint_q]
  have hpt : ∀ t ∈ Icc 0 r,
      ‖nooZPrime c₀ ρB t - nooQ c₀ ρB t‖ ≤
        2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rw [Real.norm_eq_abs]
      exact abs_nooZPrime_sub_nooQ_le ht0 (hR t ⟨ht0, ht.2.trans hrR⟩)
  have hnorm_le : ‖∫ t in (0 : ℝ)..r, (nooZPrime c₀ ρB t - nooQ c₀ ρB t)‖ ≤
      ∫ t in (0 : ℝ)..r, 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) := by
    calc ‖∫ t in (0 : ℝ)..r, (nooZPrime c₀ ρB t - nooQ c₀ ρB t)‖
        ≤ ∫ t in (0 : ℝ)..r, ‖nooZPrime c₀ ρB t - nooQ c₀ ρB t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1.le
      _ ≤ ∫ t in (0 : ℝ)..r, 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) :=
          intervalIntegral.integral_mono_on hr.1.le (hint_zp.sub hint_q).norm hint_rhs hpt
  have hint_bound := integral_pow_mul_abs_nooLog_pow_le hρB 3 3 (by norm_num) (by norm_num)
    hr.1 hr_exp
  rw [hdiff, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le 4) (pow_nonneg (abs_nonneg _) 3))]
  calc ‖∫ t in (0 : ℝ)..r, (nooZPrime c₀ ρB t - nooQ c₀ ρB t)‖
      ≤ ∫ t in (0 : ℝ)..r, 2 * |c₀| ^ 3 * (t ^ 3 * |nooLog ρB t| ^ 3) := hnorm_le
    _ = 2 * |c₀| ^ 3 * ∫ t in (0 : ℝ)..r, t ^ 3 * |nooLog ρB t| ^ 3 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * |c₀| ^ 3 * (r ^ 4 * |nooLog ρB r| ^ 3) :=
        mul_le_mul_of_nonneg_left (by simpa using hint_bound) (by positivity)

/-- Asymptotic expansion of the local Helfrich energy:
`F_CH(D_ε) = 2π κ c₀² ε² (L_ε² - L_ε + 1/2) + O(ε⁴ |L_ε|⁴)` as `ε → 0⁺`. -/
theorem isBigO_nooLocalHelfrichEnergy_asymptotic (κ c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun ε ↦ nooLocalHelfrichEnergy κ c₀ ρB ε -
        2 * Real.pi * κ * c₀ ^ 2 * ε ^ 2 * (nooLog ρB ε ^ 2 - nooLog ρB ε + 1 / 2)) =O[𝓝[>] 0]
      fun ε ↦ ε ^ 4 * |nooLog ρB ε| ^ 4 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  let R₁ := min R (ρB * Real.exp (-4))
  have hR₁ : 0 < R₁ := lt_min hR0 (mul_pos hρB (Real.exp_pos _))
  refine IsBigO.of_bound (8 * Real.pi * |κ| * c₀ ^ 4) ?_
  filter_upwards [Ioc_mem_nhdsGT hR₁] with ε hε
  have hεR : ε ≤ R := hε.2.trans (min_le_left _ _)
  have hε_exp : ε ≤ ρB * Real.exp (-(4 : ℕ)) := by
    simpa using hε.2.trans (min_le_right _ _)
  have hq : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1 := fun r hr ↦
    lt_of_le_of_lt (hR r ⟨hr.1, hr.2.trans hεR⟩) (by norm_num)
  have hint_full : IntervalIntegrable
      (fun r : ℝ ↦ r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2)) volume 0 ε :=
    intervalIntegrable_nooHelfrichIntegrand hρB hε.1.le hq
  have hint_lead : IntervalIntegrable (fun r : ℝ ↦ r * nooLog ρB r ^ 2) volume 0 ε :=
    (continuous_mul_nooLog_sq hρB).intervalIntegrable 0 ε
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4))
      volume 0 ε := by
    have hfun : (fun r : ℝ ↦ 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4)) =
        fun r : ℝ ↦ 2 * c₀ ^ 2 * (r ^ 2 * (r * |nooLog ρB r| ^ (4 : ℝ))) := by
      ext r
      norm_cast
      ring
    rw [hfun]
    exact (continuous_const.mul ((continuous_pow 2).mul
      (continuous_mul_abs_nooLog_rpow (by norm_num) hρB))).intervalIntegrable 0 ε
  have hlead_eq :
      2 * Real.pi * κ * c₀ ^ 2 * ε ^ 2 * (nooLog ρB ε ^ 2 - nooLog ρB ε + 1 / 2) =
        4 * Real.pi * κ * c₀ ^ 2 * ∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 := by
    rw [integral_mul_nooLog_sq hρB hε.1.le]
    ring
  have hdiff :
      nooLocalHelfrichEnergy κ c₀ ρB ε -
        2 * Real.pi * κ * c₀ ^ 2 * ε ^ 2 * (nooLog ρB ε ^ 2 - nooLog ρB ε + 1 / 2) =
        4 * Real.pi * κ * c₀ ^ 2 *
          ∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1) := by
    rw [nooLocalHelfrichEnergy_def, hlead_eq, ← mul_sub,
      ← intervalIntegral.integral_sub hint_full hint_lead]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    ring
  have hpt : ∀ r ∈ Icc 0 ε,
      ‖r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1)‖ ≤
        2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    · have hqr : |nooQ c₀ ρB r| ≤ 1 / 2 := hR r ⟨hr0, hr.2.trans hεR⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr0, abs_pow]
      calc r * |nooLog ρB r| ^ 2 * |1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1|
          ≤ r * |nooLog ρB r| ^ 2 * (2 * nooQ c₀ ρB r ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_inv_sqrt_one_sub_sq_sub_one_le hqr)
              (mul_nonneg hr0.le (sq_nonneg _))
        _ = 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) := by
            rw [nooQ_def]
            have habs_sq : nooLog ρB r ^ 2 = |nooLog ρB r| ^ 2 := (sq_abs _).symm
            calc r * |nooLog ρB r| ^ 2 * (2 * (c₀ * r * nooLog ρB r) ^ 2)
                = 2 * c₀ ^ 2 * (r ^ 3 * (|nooLog ρB r| ^ 2 * nooLog ρB r ^ 2)) := by ring
              _ = 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) := by rw [habs_sq]; ring
  have hnorm_int :
      ‖∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1)‖ ≤
        ∫ r in (0 : ℝ)..ε, 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) := by
    have hint_diff : IntervalIntegrable
        (fun r : ℝ ↦ r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1))
        volume 0 ε := by
      have heq_fn :
          (fun r : ℝ ↦ r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) -
              r * nooLog ρB r ^ 2) =
            fun r : ℝ ↦ r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1) := by
        ext r; ring
      exact heq_fn ▸ (hint_full.sub hint_lead)
    calc ‖∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1)‖
        ≤ ∫ r in (0 : ℝ)..ε,
            ‖r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hε.1.le
      _ ≤ ∫ r in (0 : ℝ)..ε, 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) :=
          intervalIntegral.integral_mono_on hε.1.le hint_diff.norm hint_rhs hpt
  have hint_bound := integral_pow_mul_abs_nooLog_pow_le hρB 3 4 (by norm_num) (by norm_num)
    hε.1 hε_exp
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos, abs_sq,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hε.1.le 4) (pow_nonneg (abs_nonneg _) 4))]
  calc 4 * Real.pi * |κ| * c₀ ^ 2 *
        |∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 * (1 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) - 1)|
      ≤ 4 * Real.pi * |κ| * c₀ ^ 2 *
          ∫ r in (0 : ℝ)..ε, 2 * c₀ ^ 2 * (r ^ 3 * |nooLog ρB r| ^ 4) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hnorm_int) (by positivity)
    _ = 8 * Real.pi * |κ| * c₀ ^ 4 * ∫ r in (0 : ℝ)..ε, r ^ 3 * |nooLog ρB r| ^ 4 := by
        rw [intervalIntegral.integral_const_mul]
        ring
    _ ≤ 8 * Real.pi * |κ| * c₀ ^ 4 * (ε ^ 4 * |nooLog ρB ε| ^ 4) :=
        mul_le_mul_of_nonneg_left (by simpa using hint_bound) (by positivity)

/-- The local Canham--Helfrich energy `nooLocalHelfrichEnergy κ c₀ ρB ε` tends to `0` as
`ε → 0⁺`, even though the principal curvatures diverge logarithmically. -/
theorem tendsto_nooLocalHelfrichEnergy_zero (κ c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (nooLocalHelfrichEnergy κ c₀ ρB) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ ε * |nooLog ρB ε|) (𝓝 0) (𝓝 0) := by
    have h0 := (continuous_mul_abs_nooLog_rpow (p := 1) zero_le_one hρB).tendsto 0
    simpa using h0
  have h4 : Tendsto (fun ε : ℝ ↦ ε ^ 4 * |nooLog ρB ε| ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have hp := h1.pow 4
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hp
    refine (hp.mono_left nhdsWithin_le_nhds).congr (fun ε ↦ ?_)
    ring
  have hrem := (isBigO_nooLocalHelfrichEnergy_asymptotic κ c₀ hρB).trans_tendsto h4
  have hlead : Tendsto
      (fun ε : ℝ ↦ 2 * Real.pi * κ * c₀ ^ 2 * ε ^ 2 * (nooLog ρB ε ^ 2 - nooLog ρB ε + 1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * nooLog ρB ε ^ 2) (𝓝 0) (𝓝 0) := by
      have hp := (h1.pow 2).congr (fun ε ↦ by rw [mul_pow, sq_abs])
      simpa using hp
    have ht2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * nooLog ρB ε) (𝓝 0) (𝓝 0) := by
      have h0 := (continuous_id.tendsto (0 : ℝ)).mul ((continuous_nooQ 1 hρB).tendsto 0)
      rw [id_eq, nooQ_zero, mul_zero] at h0
      refine h0.congr (fun ε ↦ ?_)
      rw [nooQ_def, id_eq]
      ring
    have ht3 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have h0 := ((continuous_pow 2).mul_const (1 / 2 : ℝ)).tendsto 0
      simpa using h0
    have hsum : Tendsto
        (fun ε : ℝ ↦ 2 * Real.pi * κ * c₀ ^ 2 *
          (ε ^ 2 * nooLog ρB ε ^ 2 - ε ^ 2 * nooLog ρB ε + ε ^ 2 * (1 / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((ht1.sub ht2).add ht3).const_mul (2 * Real.pi * κ * c₀ ^ 2)).mono_left
        nhdsWithin_le_nhds
    refine hsum.congr (fun ε ↦ ?_)
    ring
  simpa using hrem.add hlead

/-! ### Appendix C numerical stress flux -/

private lemma abs_mul_log_le_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |ε * Real.log ε| ≤ 1 / 2 := by
  have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  rw [abs_mul, abs_of_pos hε0, abs_of_nonpos hlog]
  let s := Real.sqrt ε
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε0
  have hssq : s ^ 2 = ε := Real.sq_sqrt hε0.le
  have hlog_inv : Real.log (1 / s) ≤ 1 / s - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hs0)
  have hlog_eq : -Real.log ε = 2 * Real.log (1 / s) := by
    rw [one_div, Real.log_inv, ← hssq, Real.log_pow]
    norm_num
  have hmul : ε * (-Real.log ε) ≤ 2 * s * (1 - s) := by
    rw [hlog_eq, ← hssq]
    have hsle : s ^ 2 * (2 * Real.log (1 / s)) ≤ s ^ 2 * (2 * (1 / s - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_inv (by norm_num)) (sq_nonneg s)
    calc s ^ 2 * (2 * Real.log (1 / s)) ≤ s ^ 2 * (2 * (1 / s - 1)) := hsle
      _ = 2 * s * (1 - s) := by field_simp [hs0.ne']
  nlinarith [sq_nonneg (s - 1 / 2)]

/-- Appendix C exact flux formula for `c₀ = -1`, `ρB = 1`, and `0 < ε ≤ 1`:
`|q(ε)| < 1` and `nooFlux (-1) 1 ε = -4π √(1 - ε² (log ε)²)`. -/
theorem nooFlux_neg_one_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |nooQ (-1) 1 ε| < 1 ∧
      nooFlux (-1) 1 ε = -4 * Real.pi * Real.sqrt (1 - ε ^ 2 * Real.log ε ^ 2) := by
  have hq : |nooQ (-1) 1 ε| < 1 := by
    rw [nooQ_def, nooLog_one]
    have heq : (-1 : ℝ) * ε * Real.log ε = -(ε * Real.log ε) := by ring
    rw [heq, abs_neg]
    linarith [abs_mul_log_le_half hε0 hε1]
  refine ⟨hq, ?_⟩
  rw [nooFlux_def, nooQ_def, nooLog_one]
  have hsq : ((-1 : ℝ) * ε * Real.log ε) ^ 2 = ε ^ 2 * Real.log ε ^ 2 := by ring
  rw [hsq]
  ring

/-- Convergence of the boundary conormal flux `nooFlux c₀ ρB ε → 4π c₀` as `ε → 0⁺`. -/
theorem tendsto_nooFlux (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (nooFlux c₀ ρB) (𝓝[>] 0) (𝓝 (4 * Real.pi * c₀)) := by
  have hfun : nooFlux c₀ ρB = fun ε ↦ 4 * Real.pi * c₀ * Real.sqrt (1 - nooQ c₀ ρB ε ^ 2) :=
    funext (nooFlux_def c₀ ρB)
  rw [hfun]
  have hq := tendsto_nooQ_zero c₀ hρB
  have hrad : Tendsto (fun ε ↦ 1 - nooQ c₀ ρB ε ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hq.pow 2)
  simpa using (hrad.sqrt).const_mul (4 * Real.pi * c₀)

/-- Quantitative error bound for the Appendix C flux (`c₀ = -1`, `ρB = 1`, `0 < ε ≤ 1`):
`|nooFlux (-1) 1 ε - (-4π)| ≤ 4π ε² (log ε)²`. -/
theorem abs_nooFlux_neg_one_one_sub_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |nooFlux (-1) 1 ε - (-4 * Real.pi)| ≤ 4 * Real.pi * ε ^ 2 * Real.log ε ^ 2 := by
  obtain ⟨_, hflux⟩ := nooFlux_neg_one_one hε0 hε1
  set u := ε ^ 2 * Real.log ε ^ 2
  have hu1 : u ≤ 1 := by
    have hm := abs_mul_log_le_half hε0 hε1
    have hsq : u = |ε * Real.log ε| ^ 2 := by
      rw [sq_abs]
      dsimp [u]
      ring
    rw [hsq]
    nlinarith [abs_nonneg (ε * Real.log ε)]
  have hu0 : 0 ≤ u := by positivity
  have hs_le : Real.sqrt (1 - u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hle_s : 1 - u ≤ Real.sqrt (1 - u) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hgap : |1 - Real.sqrt (1 - u)| ≤ u := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hfac : nooFlux (-1) 1 ε - (-4 * Real.pi) = 4 * Real.pi * (1 - Real.sqrt (1 - u)) := by
    rw [hflux]
    ring
  rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  calc 4 * Real.pi * |1 - Real.sqrt (1 - u)| ≤ 4 * Real.pi * u :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = 4 * Real.pi * ε ^ 2 * Real.log ε ^ 2 := by dsimp [u]; ring

end Papers.arxiv_2609_28278

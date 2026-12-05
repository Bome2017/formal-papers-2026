module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.SCGFAndSymmetry

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large-Deviation Asymptotics and Annealed Saddle-Point Scaling

Minimax / saddle-point SCGFs, Gaussian tail and quenched kernel integral bounds, linear far tails
of the annealed tracer LDF, and exact saddle-point existence and $|\lambda|^{3/2}$ scaling for the
annealed local-height and integrated-current SCGFs (`arXiv:2607.14073v1`, `letter.tex`, lines
116--119, 242).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Interval

/-! ## Gaussian Tail Bounds, Annealed Tracer Tails & Quenched Kernel Bounds -/

private lemma tendsto_exp_neg_sq_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hc)).congr fun u ↦ by dsimp; ring)

/-- Upper Gaussian tail bound $\xi \int_\xi^\infty H(u)\,\mathrm{d}u \le \mathrm{e}^{-\xi^2/4}$
for $\xi \ge 0$. -/
theorem mul_erfcHalfTail_le_exp_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ * erfcHalfTail ξ ≤ Real.exp (-ξ ^ 2 / 4) := by
  have hd : ∀ u ∈ Ici ξ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4))
      ((1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-(2 * u) / 4) u := by
      simpa only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (hasDerivAt_pow 2 u).neg.div_const 4
    exact ((Real.hasDerivAt_exp _).comp u h1).neg.congr_deriv (by ring)
  have hnn : ∀ u ∈ Ioi ξ, 0 ≤ (1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4)) := fun u hu ↦
    mul_nonneg (by positivity) (mul_nonneg (hξ.trans (mem_Ioi.mp hu).le) (Real.exp_pos _).le)
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4)).neg
  have heval : ∫ u in Ioi ξ, (1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4)) = Real.exp (-ξ ^ 2 / 4) := by
    linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  rw [erfcHalfTail_def, ← integral_const_mul, ← heval]
  refine setIntegral_mono_on ((integrableOn_erfcHalf_Ioi ξ).const_mul ξ)
    (integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim) measurableSet_Ioi fun u hu ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left
    (erfcHalf_le_half_exp_neg_sq (hξ.trans (mem_Ioi.mp hu).le)) hξ
  have h2 := mul_le_mul_of_nonneg_right (mem_Ioi.mp hu).le
    (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 4))
  linarith

private lemma tendsto_erfcHalfTail_atTop : Tendsto erfcHalfTail atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    (Eventually.of_forall fun ξ ↦ (erfcHalfTail_pos ξ).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
  exact (le_div_iff₀' (by linarith : 0 < ξ)).mpr
    ((mul_erfcHalfTail_le_exp_of_nonneg (by linarith)).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])))

private lemma tendsto_mul_erfcHalfTail_atTop :
    Tendsto (fun ξ : ℝ ↦ ξ * erfcHalfTail ξ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    (tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
        exact mul_nonneg hξ (erfcHalfTail_pos ξ).le)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
        exact mul_erfcHalfTail_le_exp_of_nonneg hξ)

/-- Linear right-tail asymptotics of the annealed tracer LDF (`letter.tex`, line 118). -/
theorem tendsto_tracerAnnealedLDF_sub_atTop {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus)
    (hp : 0 < rPlus) :
    Tendsto (fun ξ : ℝ ↦ tracerAnnealedLDF rMinus rPlus ξ - rPlus * ξ) atTop (𝓝 0) := by
  have hident : (fun ξ : ℝ ↦ tracerAnnealedLDF rMinus rPlus ξ - rPlus * ξ) =
      fun ξ : ℝ ↦ (rMinus + rPlus) * erfcHalfTail ξ - 2 * √(rMinus * rPlus) *
        √(ξ * erfcHalfTail ξ + (erfcHalfTail ξ) ^ 2) := by
    ext ξ; rw [tracerAnnealedLDF_def]
    have hα := mul_nonneg hm (erfcHalfTail_pos ξ).le
    have hβ := mul_nonneg hp.le (erfcHalfTail_pos (-ξ)).le
    rw [sub_sq, Real.sq_sqrt hα, Real.sq_sqrt hβ, mul_assoc 2, ← Real.sqrt_mul hα,
      show erfcHalfTail (-ξ) = ξ + erfcHalfTail ξ by linarith [erfcHalfTail_neg_sub ξ],
      show rMinus * erfcHalfTail ξ * (rPlus * (ξ + erfcHalfTail ξ)) =
        (rMinus * rPlus) * (ξ * erfcHalfTail ξ + (erfcHalfTail ξ) ^ 2) by ring,
      Real.sqrt_mul (mul_nonneg hm hp.le)]; ring
  rw [hident]
  have h1 : Tendsto (fun ξ : ℝ ↦ (rMinus + rPlus) * erfcHalfTail ξ) atTop (𝓝 0) := by
    simpa using tendsto_erfcHalfTail_atTop.const_mul (rMinus + rPlus)
  have h2 : Tendsto (fun ξ : ℝ ↦ ξ * erfcHalfTail ξ + (erfcHalfTail ξ) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_mul_erfcHalfTail_atTop.add (tendsto_erfcHalfTail_atTop.pow 2)
  have h3 : Tendsto (fun ξ : ℝ ↦ 2 * √(rMinus * rPlus) *
      √(ξ * erfcHalfTail ξ + (erfcHalfTail ξ) ^ 2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h2).const_mul (2 * √(rMinus * rPlus))
  simpa using h1.sub h3

/-- Linear left-tail asymptotics of the annealed tracer LDF (`letter.tex`, line 118). -/
theorem tendsto_tracerAnnealedLDF_sub_atBot {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 ≤ rPlus) :
    Tendsto (fun ξ : ℝ ↦ tracerAnnealedLDF rMinus rPlus ξ - rMinus * (-ξ)) atBot (𝓝 0) :=
  ((tendsto_tracerAnnealedLDF_sub_atTop hp hm).comp tendsto_neg_atBot_atTop).congr fun ξ ↦ by
    dsimp only [Function.comp_apply]
    rw [show tracerAnnealedLDF rPlus rMinus (-ξ) = tracerAnnealedLDF rMinus rPlus ξ by
      rw [tracerAnnealedLDF_def, tracerAnnealedLDF_def, neg_neg, sub_sq, sub_sq]; ring]

/-- Lower Gaussian bound $(2\sqrt{\pi})^{-1}\mathrm{e}^{-(u+1)^2/4} \le H(u)$ for $u \ge 0$. -/
theorem erfcHalf_ge_interval_lower {u : ℝ} (hu : 0 ≤ u) :
    (1 / (2 * √π)) * Real.exp (-(u + 1) ^ 2 / 4) ≤ erfcHalf u := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (1 / (2 * √π)) * Real.exp (-s ^ 2 / 4)) volume u (u + 1) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (by fun_prop : Continuous fun s : ℝ ↦ -s ^ 2 / 4))).intervalIntegrable u (u + 1)
  have hftc : (∫ s in u..(u + 1), (1 / (2 * √π)) * Real.exp (-s ^ 2 / 4)) =
      erfcHalf u - erfcHalf (u + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hasDerivAt_erfcHalf s).neg.congr_deriv (by ring)) hint]
    simp only [Pi.neg_apply]; ring
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_const (c := (1 / (2 * √π)) * Real.exp (-(u + 1) ^ 2 / 4))) hint
    fun s hs ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have : 0 ≤ s := hu.trans hs.1; nlinarith [hs.2])) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith [erfcHalf_pos (u + 1)]

/-- Identity $B\sqrt{B} = B^{3/2}$ for $B \ge 0$. -/
theorem mul_sqrt_eq_rpow {B : ℝ} (hB : 0 ≤ B) : B * √B = B ^ (3 / 2 : ℝ) := by
  rw [show B * √B = B ^ (1 : ℝ) * B ^ (1 / 2 : ℝ) by rw [Real.rpow_one, Real.sqrt_eq_rpow],
    ← Real.rpow_add_of_nonneg hB (by norm_num) (by norm_num)]; norm_num

/-- Nonnegativity of `chiQuenchedIntegrand B u` for $B \ge 0$. -/
theorem chiQuenchedIntegrand_nonneg {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    0 ≤ chiQuenchedIntegrand B u := by
  rw [chiQuenchedIntegrand_def]
  exact Real.log_nonneg (by
    linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hB)) (erfcHalf_nonneg u)])

/-- Nonpositivity of `chiQuenchedIntegrand B u` for $B \le 0$. -/
theorem chiQuenchedIntegrand_nonpos {B : ℝ} (hB : B ≤ 0) (u : ℝ) :
    chiQuenchedIntegrand B u ≤ 0 := by
  rw [chiQuenchedIntegrand_def]
  exact Real.log_nonpos (one_add_exp_sub_one_mul_erfcHalf_pos B u).le
    (by nlinarith [Real.exp_le_one_iff.mpr hB, erfcHalf_nonneg u])

/-- Lower bound $B/4 \le \ln(1 + (\mathrm{e}^B - 1) H(u))$ for $B \ge 16$ and
$0 \le u \le \sqrt{B}$. -/
theorem div_four_le_chiQuenchedIntegrand {B u : ℝ} (hB : 16 ≤ B) (hu0 : 0 ≤ u)
    (huB : u ≤ √B) : B / 4 ≤ chiQuenchedIntegrand B u := by
  have hB_pos : 0 < B := by linarith
  have hsqrt_ge : 4 ≤ √B := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  rw [chiQuenchedIntegrand_def]
  have hu1 : (u + 1) ^ 2 / 4 ≤ (9 / 16 : ℝ) * B := by
    have hsq : (u + 1) ^ 2 ≤ ((3 / 2 : ℝ) * √B) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hB_pos.le] at hsq; linarith
  have hH_low : (1 / (2 * √π)) * Real.exp (-(9 / 16 : ℝ) * B) ≤ erfcHalf u :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity : 0 ≤ 1 / (2 * √π))).trans (erfcHalf_ge_interval_lower hu0)
  have hpi_le : 4 * √π ≤ Real.exp 3 := by
    have h1 : √π ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos 1]
  have hprod_ge : Real.exp (B / 4) ≤ 1 + (Real.exp B - 1) * erfcHalf u := by
    have h1 := mul_le_mul (by linarith [Real.add_one_le_exp B] : (1 / 2 : ℝ) * Real.exp B ≤
      Real.exp B - 1) hH_low (by positivity) (sub_nonneg.mpr (Real.one_le_exp hB_pos.le))
    have h2 : ((1 / 2 : ℝ) * Real.exp B) * ((1 / (2 * √π)) * Real.exp (-(9 / 16 : ℝ) * B)) =
        (4 * √π)⁻¹ * Real.exp ((7 / 16 : ℝ) * B) := by
      have hπ : √π ≠ 0 := by positivity
      rw [show (7 / 16 : ℝ) * B =
        B + -(9 / 16 : ℝ) * B by ring, Real.exp_add]; field_simp [hπ]; ring
    have h3 := inv_anti₀ (by positivity : 0 < 4 * √π)
      (hpi_le.trans (Real.exp_le_exp.mpr (by linarith : (3 : ℝ) ≤ (3 / 16 : ℝ) * B)))
    have h4 : (Real.exp ((3 / 16 : ℝ) * B))⁻¹ * Real.exp ((7 / 16 : ℝ) * B) = Real.exp (B / 4) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    linarith [h4 ▸ mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le]
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hprod_ge)

/-- Two-sided $B^{3/2}$ scaling bounds for the positive quenched kernel integral for $B \ge 2$
(`letter.tex`, line 117). -/
theorem chiQuenchedIntegrand_integral_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ B : ℝ, 2 ≤ B →
      c₁ * B ^ (3 / 2 : ℝ) ≤ (∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand B u) ∧
        (∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand B u) ≤ c₂ * B ^ (3 / 2 : ℝ) := by
  let I : ℝ → ℝ := fun B ↦ ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand B u
  have hI_pos : 0 < I 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (chiQuenchedIntegrand_nonneg (by norm_num)))
      (integrableOn_chiQuenchedIntegrand 2 0)]
    have hsupp : Function.support (chiQuenchedIntegrand 2) ∩ Ioi 0 = Ioi 0 := by
      ext u; simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
      intro _; rw [chiQuenchedIntegrand_def]
      have hpos : 0 < (Real.exp 2 - 1) * erfcHalf u :=
        mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))) (erfcHalf_pos u)
      exact (Real.log_pos (by linarith)).ne'
    rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  refine ⟨min (1 / 4) (I 2 / 64), 3 + √(2 * π),
    lt_min (by norm_num) (div_pos hI_pos (by norm_num)), by positivity, fun B hB ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  have hB_rpow : B * √B = B ^ (3 / 2 : ℝ) := mul_sqrt_eq_rpow hB_pos.le
  constructor
  · by_cases hB16 : B ≤ 16
    · have hmono_I : I 2 ≤ I B := setIntegral_mono_on (integrableOn_chiQuenchedIntegrand 2 0)
        (integrableOn_chiQuenchedIntegrand B 0) measurableSet_Ioi fun u _ ↦ by
          rw [chiQuenchedIntegrand_def, chiQuenchedIntegrand_def]
          exact Real.log_le_log (one_add_exp_sub_one_mul_erfcHalf_pos 2 u) (by
            linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr hB) 1)
              (erfcHalf_nonneg u)])
      have hrpow_le : B ^ (3 / 2 : ℝ) ≤ 64 :=
        (Real.rpow_le_rpow hB_pos.le hB16 (by norm_num)).trans_eq
        (by rw [← mul_sqrt_eq_rpow (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num)
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hB_pos.le _)).trans
        ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq (by ring))).trans hmono_I
    · push Not at hB16
      have hset_le : ∫ u in Ioo (0 : ℝ) (√B), chiQuenchedIntegrand B u ≤ I B :=
        setIntegral_mono_set (integrableOn_chiQuenchedIntegrand B 0)
          (Eventually.of_forall (chiQuenchedIntegrand_nonneg hB_pos.le))
          (ae_of_all _ fun _ hx ↦ Ioo_subset_Ioi_self hx)
      have hmono_int := setIntegral_mono_on (integrableOn_const (hs := by simp) :
          IntegrableOn (fun _ : ℝ ↦ B / 4) (Ioo 0 (√B)))
        ((integrableOn_chiQuenchedIntegrand B 0).mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
        fun u hu ↦ div_four_le_chiQuenchedIntegrand hB16.le hu.1.le hu.2.le
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (Real.sqrt_nonneg B)] at hmono_int
      have hmin := mul_le_mul_of_nonneg_right (min_le_left (1 / 4) (I 2 / 64))
        (Real.rpow_nonneg hB_pos.le (3 / 2 : ℝ))
      linarith
  · have hsplit : I B = (∫ u in Ioc (0 : ℝ) (3 * √B), chiQuenchedIntegrand B u) +
        (∫ u in Ioi (3 * √B), chiQuenchedIntegrand B u) := by
      dsimp [I]; rw [(Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 3 * √B)).symm]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_chiQuenchedIntegrand B 0).mono_set Ioc_subset_Ioi_self)
        (integrableOn_chiQuenchedIntegrand B (3 * √B))
    have hpart1 : (∫ u in Ioc (0 : ℝ) (3 * √B), chiQuenchedIntegrand B u) ≤ 3 * (B * √B) := by
      have hmono := setIntegral_mono_on
        ((integrableOn_chiQuenchedIntegrand B 0).mono_set Ioc_subset_Ioi_self)
        (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ ↦ B) (Ioc 0 (3 * √B)))
        measurableSet_Ioc fun u _ ↦ by
          rw [chiQuenchedIntegrand_def]
          exact (Real.log_le_log (one_add_exp_sub_one_mul_erfcHalf_pos B u) (by
            linarith [mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_exp hB_pos.le))
              (erfcHalf_le_one u)])).trans (Real.log_exp B).le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity)] at hmono
      linarith
    have hpart2 : (∫ u in Ioi (3 * √B), chiQuenchedIntegrand B u) ≤ √(2 * π) := by
      have hdom0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * u ^ 2)) (Ioi 0) :=
        (integrable_exp_neg_mul_sq (b := 1 / 8) (by positivity)).integrableOn
      have hmono := setIntegral_mono_on (integrableOn_chiQuenchedIntegrand B (3 * √B))
        (hdom0.mono_set (Ioi_subset_Ioi (by positivity))) measurableSet_Ioi fun u hu ↦ by
          rw [chiQuenchedIntegrand_def]
          have hu_ge : 3 * √B ≤ u := (mem_Ioi.mp hu).le
          have hlog : Real.log (1 + (Real.exp B - 1) * erfcHalf u) ≤
            (Real.exp B - 1) * erfcHalf u := by
            linarith [Real.log_le_sub_one_of_pos (one_add_exp_sub_one_mul_erfcHalf_pos B u)]
          have hH : (Real.exp B - 1) * erfcHalf u ≤ Real.exp (B + -u ^ 2 / 4) := by
            rw [Real.exp_add]
            have h1 := mul_le_mul_of_nonneg_left
              (erfcHalf_le_half_exp_neg_sq ((by positivity : (0 : ℝ) ≤ 3 * √B).trans hu_ge))
              (sub_nonneg.mpr (Real.one_le_exp hB_pos.le))
            nlinarith [Real.exp_pos B, Real.exp_pos (-u ^ 2 / 4)]
          have husq : 9 * B ≤ u ^ 2 := by
            have hsq : (3 * √B) ^ 2 ≤ u ^ 2 := by nlinarith [show 0 ≤ 3 * √B by positivity]
            rw [mul_pow, Real.sq_sqrt hB_pos.le] at hsq; linarith
          exact hlog.trans (hH.trans (Real.exp_le_exp.mpr (by linarith)))
      have hsub := setIntegral_mono_set hdom0 (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 3 * √B) hx)
      have hgauss : (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 8 : ℝ) * u ^ 2)) = √(2 * π) := by
        have hg := integral_gaussian_Ioi (1 / 8 : ℝ)
        rw [show π / (1 / 8 : ℝ) = 4 * (2 * π) by ring, Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hg; linarith
      linarith
    have h1 : 1 ≤ B ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith [Real.sqrt_nonneg (2 * π)]

/-- Uniform lower bound
$-2/\sqrt{\pi} \le \int_0^\infty \ln(1 + (\mathrm{e}^B - 1) H(u))\,\mathrm{d}u$. -/
theorem neg_two_div_sqrt_pi_le_integral_chiQuenchedIntegrand (B : ℝ) :
    -(2 / √π) ≤ ∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand B u := by
  have hmono := setIntegral_mono_on ((integrableOn_erfcHalf_Ioi 0).const_mul (-2 : ℝ))
    (integrableOn_chiQuenchedIntegrand B 0) measurableSet_Ioi fun u hu ↦ by
      have hHu : erfcHalf u ≤ 1 / 2 :=
        erfcHalf_zero ▸ strictAnti_erfcHalf.antitone (mem_Ioi.mp hu).le
      have hpos := one_add_exp_sub_one_mul_erfcHalf_pos B u
      have h1 := inv_anti₀ (by linarith : 0 < 1 - erfcHalf u)
        (by nlinarith [Real.exp_pos B, erfcHalf_nonneg u] :
          1 - erfcHalf u ≤ 1 + (Real.exp B - 1) * erfcHalf u)
      have h2 : (1 - erfcHalf u)⁻¹ - 1 = erfcHalf u / (1 - erfcHalf u) := by
        field_simp [(by linarith : 1 - erfcHalf u ≠ 0)]; ring
      have h3 : erfcHalf u / (1 - erfcHalf u) ≤ 2 * erfcHalf u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [erfcHalf_nonneg u]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog; rw [chiQuenchedIntegrand_def]; linarith
  rw [integral_const_mul, ← erfcHalfTail_def, erfcHalfTail_zero] at hmono
  linarith [show (-2 : ℝ) * (1 / √π) = -(2 / √π) by ring]

/-- Two-sided $B^{3/2}$ growth bounds for $\chi_{\mathcal{Q}}(\bar{r}_-, \bar{r}_+, 0, B)$ for
sufficiently large $B$ (`letter.tex`, line 117). -/
theorem chiQuenched_zero_two_sided_rpow_eventually {rMinus rPlus : ℝ} (hm : 0 < rMinus)
    (hp : 0 ≤ rPlus) :
    ∃ c₁ c₂ B₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 2 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c₁ * B ^ (3 / 2 : ℝ) ≤ chiQuenched rMinus rPlus 0 B ∧
        chiQuenched rMinus rPlus 0 B ≤ c₂ * B ^ (3 / 2 : ℝ) := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hbounds⟩ := chiQuenchedIntegrand_integral_bounds
  let C : ℝ := rPlus * (2 / √π)
  refine ⟨rMinus * α₁ / 2, rMinus * α₂, max 2 ((2 * C / (rMinus * α₁)) ^ 2 + 1),
    by positivity, by positivity, le_max_left _ _, fun B hB ↦ ?_⟩
  have hB2 : 2 ≤ B := (le_max_left _ _).trans hB
  have hB_pos : 0 < B := by linarith
  obtain ⟨hlow_I, hupp_I⟩ := hbounds B hB2
  have hneg_I := neg_two_div_sqrt_pi_le_integral_chiQuenchedIntegrand (-B)
  have hneg_np : (∫ u in Ioi (0 : ℝ), chiQuenchedIntegrand (-B) u) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun u _ ↦ chiQuenchedIntegrand_nonpos (by linarith) u
  rw [chiQuenched_def, neg_zero]; constructor
  · have hC_le : C ≤ (rMinus * α₁ / 2) * B ^ (3 / 2 : ℝ) := by
      have h2 : 2 * C / (rMinus * α₁) ≤ √B := by
        rw [← Real.sqrt_sq (by dsimp [C]; positivity : 0 ≤ 2 * C / (rMinus * α₁))]
        exact Real.sqrt_le_sqrt (by linarith [(le_max_right (2 : ℝ) _).trans hB])
      have h3 : 2 * C / (rMinus * α₁) ≤ B ^ (3 / 2 : ℝ) := by
        rw [← mul_sqrt_eq_rpow hB_pos.le]; nlinarith [Real.sqrt_pos.mpr hB_pos]
      have h4 : (2 * C / (rMinus * α₁)) * (rMinus * α₁) = 2 * C := by
        field_simp [(mul_pos hm hα₁).ne']
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hm hα₁).le]
    have hlow1 := mul_le_mul_of_nonneg_left hlow_I hm.le
    have hlow2 := mul_le_mul_of_nonneg_left hneg_I hp
    dsimp [C] at hC_le; linarith
  · linarith [mul_le_mul_of_nonneg_left hupp_I hm.le, mul_nonpos_of_nonneg_of_nonpos hp hneg_np]

/-! ## Minimax / Saddle-Point SCGFs & Reflection Symmetries -/

/-- Minimax annealed local-height SCGF (`letter.tex`, Eq. (E.2)). -/
def muAnnealedLocalHeight (a rMinus rPlus ζ lam : ℝ) : ℝ :=
  sSup (Set.range fun ξ ↦
    sInf (Set.range fun B ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B))

theorem muAnnealedLocalHeight_def (a rMinus rPlus ζ lam : ℝ) :
    muAnnealedLocalHeight a rMinus rPlus ζ lam = sSup (Set.range fun ξ ↦
      sInf (Set.range fun B ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B)) := by
  rw [muAnnealedLocalHeight]

/-- Minimax annealed integrated-current SCGF (`letter.tex`, Eq. (2b)). -/
def muAnnealedCurrent (a rMinus rPlus lam : ℝ) : ℝ := muAnnealedLocalHeight a rMinus rPlus 0 lam

theorem muAnnealedCurrent_def (a rMinus rPlus lam : ℝ) :
    muAnnealedCurrent a rMinus rPlus lam = muAnnealedLocalHeight a rMinus rPlus 0 lam := by
  rw [muAnnealedCurrent]

theorem muAnnealedCurrent_eq_sSup_sInf (a rMinus rPlus lam : ℝ) :
    muAnnealedCurrent a rMinus rPlus lam = sSup (Set.range fun ξ ↦
      sInf (Set.range fun B ↦ currentTrial (chiAnnealed rMinus rPlus) a lam ξ B)) := by
  rw [muAnnealedCurrent_def, muAnnealedLocalHeight_def]
  simp_rw [currentTrial_eq_localHeightTrial_zero]

/-- Minimax quenched local-height SCGF (`letter.tex`, Eq. (E.2)). -/
def muQuenchedLocalHeight (a rMinus rPlus ζ lam : ℝ) : ℝ :=
  sSup (Set.range fun ξ ↦
    sInf (Set.range fun B ↦ localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ξ B))

theorem muQuenchedLocalHeight_def (a rMinus rPlus ζ lam : ℝ) :
    muQuenchedLocalHeight a rMinus rPlus ζ lam = sSup (Set.range fun ξ ↦
      sInf (Set.range fun B ↦ localHeightTrial (chiQuenched rMinus rPlus) a ζ lam ξ B)) := by
  rw [muQuenchedLocalHeight]

/-- Minimax quenched integrated-current SCGF (`letter.tex`, Eq. (2b)). -/
def muQuenchedCurrent (a rMinus rPlus lam : ℝ) : ℝ := muQuenchedLocalHeight a rMinus rPlus 0 lam

theorem muQuenchedCurrent_def (a rMinus rPlus lam : ℝ) :
    muQuenchedCurrent a rMinus rPlus lam = muQuenchedLocalHeight a rMinus rPlus 0 lam := by
  rw [muQuenchedCurrent]

theorem muQuenchedCurrent_eq_sSup_sInf (a rMinus rPlus lam : ℝ) :
    muQuenchedCurrent a rMinus rPlus lam = sSup (Set.range fun ξ ↦
      sInf (Set.range fun B ↦ currentTrial (chiQuenched rMinus rPlus) a lam ξ B)) := by
  rw [muQuenchedCurrent_def, muQuenchedLocalHeight_def]
  simp_rw [currentTrial_eq_localHeightTrial_zero]

/-- Minimax quenched tracer-position SCGF (`letter.tex`, Eq. (2a)). -/
def muQuenchedTracer (rMinus rPlus lam : ℝ) : ℝ :=
  sSup (Set.range fun ξ ↦ sInf (Set.range fun B ↦ tracerTrial (chiQuenched rMinus rPlus) lam ξ B))

theorem muQuenchedTracer_def (rMinus rPlus lam : ℝ) :
    muQuenchedTracer rMinus rPlus lam = sSup (Set.range fun ξ ↦
      sInf (Set.range fun B ↦ tracerTrial (chiQuenched rMinus rPlus) lam ξ B)) := by
  rw [muQuenchedTracer]

private lemma chiAnnealed_swap_neg (rMinus rPlus ξ β : ℝ) :
    chiAnnealed rPlus rMinus (-ξ) (-β) = chiAnnealed rMinus rPlus ξ β := by
  rw [chiAnnealed_def, chiAnnealed_def, neg_neg, neg_neg]; ring

/-- Spatial-reflection symmetry of `chiQuenched`. -/
theorem chiQuenched_swap_neg (rMinus rPlus ξ β : ℝ) :
    chiQuenched rPlus rMinus (-ξ) (-β) = chiQuenched rMinus rPlus ξ β := by
  rw [chiQuenched_def, chiQuenched_def, neg_neg, neg_neg]; ring

private lemma sSup_sInf_swap_neg {F G : ℝ → ℝ → ℝ} (h : ∀ ξ B, F (-ξ) (-B) = G ξ B) :
    sSup (Set.range fun ξ ↦ sInf (Set.range fun B ↦ F ξ B)) =
      sSup (Set.range fun ξ ↦ sInf (Set.range fun B ↦ G ξ B)) := by
  have hin : ∀ ξ, (Set.range fun B ↦ F (-ξ) B) = Set.range fun B ↦ G ξ B := fun ξ ↦ by
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨B, hB⟩ ↦ ⟨-B, by rw [← h, neg_neg, hB]⟩, fun ⟨B, hB⟩ ↦ ⟨-B, by rw [h, hB]⟩⟩
  congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨-ξ, by rw [← hin, neg_neg, hξ]⟩, fun ⟨ξ, hξ⟩ ↦ ⟨-ξ, by rw [hin, hξ]⟩⟩

/-- Spatial-reflection symmetry of `muAnnealedLocalHeight`. -/
theorem muAnnealedLocalHeight_swap_neg (a rMinus rPlus ζ lam : ℝ) :
    muAnnealedLocalHeight a rPlus rMinus (-ζ) (-lam) =
      muAnnealedLocalHeight a rMinus rPlus ζ lam := by
  rw [muAnnealedLocalHeight_def, muAnnealedLocalHeight_def]
  exact sSup_sInf_swap_neg fun ξ B ↦ by
    rw [localHeightTrial_def, localHeightTrial_def,
      show -lam - a * -B = -(lam - a * B) by ring, chiAnnealed_swap_neg]; ring

/-- Spatial-reflection symmetry of `muQuenchedLocalHeight`. -/
theorem muQuenchedLocalHeight_swap_neg (a rMinus rPlus ζ lam : ℝ) :
    muQuenchedLocalHeight a rPlus rMinus (-ζ) (-lam) =
      muQuenchedLocalHeight a rMinus rPlus ζ lam := by
  rw [muQuenchedLocalHeight_def, muQuenchedLocalHeight_def]
  exact sSup_sInf_swap_neg fun ξ B ↦ by
    rw [localHeightTrial_def, localHeightTrial_def,
      show -lam - a * -B = -(lam - a * B) by ring, chiQuenched_swap_neg]; ring

/-- Spatial-reflection symmetry of `muQuenchedTracer`. -/
theorem muQuenchedTracer_swap_neg (rMinus rPlus lam : ℝ) :
    muQuenchedTracer rPlus rMinus (-lam) = muQuenchedTracer rMinus rPlus lam := by
  rw [muQuenchedTracer_def, muQuenchedTracer_def]
  exact sSup_sInf_swap_neg fun ξ B ↦ by
    rw [tracerTrial_def, tracerTrial_def, chiQuenched_swap_neg]; ring

/-- Empty-vacuum sanity check: when $\bar{r}_- = \bar{r}_+ = 0$, the minimax annealed
integrated-current SCGF vanishes identically. -/
theorem muAnnealedCurrent_vacuum_zero (a lam : ℝ) : muAnnealedCurrent a 0 0 lam = 0 := by
  rw [muAnnealedCurrent_eq_sSup_sInf]
  have h0 : ∀ ξ : ℝ, sInf (Set.range fun B : ℝ ↦ currentTrial (chiAnnealed 0 0) a lam ξ B) = 0 :=
    fun ξ ↦ by
      have hfn : (fun B : ℝ ↦ currentTrial (chiAnnealed 0 0) a lam ξ B) = fun B ↦ ξ * B :=
        funext fun B ↦ by rw [currentTrial_def, chiAnnealed_zero_dens, add_zero]
      rw [hfn]; by_cases hξ : ξ = 0
      · subst hξ; simp [Set.range_const]
      · exact Real.sInf_of_not_bddBelow fun ⟨M, hM⟩ ↦ by
          have h1 := hM ⟨(M - 1) / ξ, rfl⟩; dsimp at h1; rw [mul_div_cancel₀ _ hξ] at h1; linarith
  simp_rw [h0]; simp [Set.range_const]

/-! ## Annealed Local-Height & Integrated-Current Saddle Existence & $|\lambda|^{3/2}$ Scaling -/

private def annealedU (a rMinus rPlus ζ ξ : ℝ) : ℝ :=
  ((ξ - ζ) + √((ξ - ζ) ^ 2 +
      4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ)))) /
    (2 * (a * rMinus * erfcHalfTail ξ))

private def annealedBStar (a rMinus rPlus ζ lam ξ : ℝ) : ℝ :=
  (lam - Real.log (annealedU a rMinus rPlus ζ ξ)) / a

private def annealedG (a rMinus rPlus ζ lam ξ : ℝ) : ℝ :=
  ((ξ - ζ) / a) * (lam - Real.log (annealedU a rMinus rPlus ζ ξ)) +
    (√((ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) -
      a * rMinus * erfcHalfTail ξ - a * rPlus * erfcHalfTail (-ξ)) / a

private lemma annealedU_pos {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus) (hp : 0 < rPlus)
    (ζ ξ : ℝ) : 0 < annealedU a rMinus rPlus ζ ξ := by
  dsimp [annealedU]
  have hAp : 0 < a * rMinus * erfcHalfTail ξ := mul_pos (mul_pos ha hm) (erfcHalfTail_pos ξ)
  have hAm : 0 < a * rPlus * erfcHalfTail (-ξ) := mul_pos (mul_pos ha hp) (erfcHalfTail_pos (-ξ))
  have hdisc : (ξ - ζ) ^ 2 <
      (ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ)) := by
    nlinarith
  have hrt : |ξ - ζ| <
      √((ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  exact div_pos (by linarith [neg_le_abs (ξ - ζ)]) (by linarith)

private lemma annealedU_ident {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ ξ : ℝ) :
    (a * rMinus * erfcHalfTail ξ) * annealedU a rMinus rPlus ζ ξ -
      (a * rPlus * erfcHalfTail (-ξ)) / annealedU a rMinus rPlus ζ ξ = ξ - ζ ∧
    (a * rMinus * erfcHalfTail ξ) * annealedU a rMinus rPlus ζ ξ +
      (a * rPlus * erfcHalfTail (-ξ)) / annealedU a rMinus rPlus ζ ξ =
      √((ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) := by
  set Ap := a * rMinus * erfcHalfTail ξ
  set Am := a * rPlus * erfcHalfTail (-ξ)
  set d := ξ - ζ
  set S := √(d ^ 2 + 4 * Ap * Am)
  have hAp : 0 < Ap := mul_pos (mul_pos ha hm) (erfcHalfTail_pos ξ)
  have hAm : 0 < Am := mul_pos (mul_pos ha hp) (erfcHalfTail_pos (-ξ))
  have hSsq : S ^ 2 = d ^ 2 + 4 * Ap * Am := Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hdS : 0 < d + S := by
    have h1 : |d| < S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_le_abs d]
  have hu : annealedU a rMinus rPlus ζ ξ = (d + S) / (2 * Ap) := rfl
  have h1 : Ap * ((d + S) / (2 * Ap)) = (d + S) / 2 := by field_simp [hAp.ne']
  have h2 : Am / ((d + S) / (2 * Ap)) = (S - d) / 2 := by
    rw [div_div_eq_mul_div, eq_div_iff two_ne_zero, div_mul_eq_mul_div, div_eq_iff hdS.ne']
    nlinarith
  rw [hu, h1, h2]; constructor <;> ring

private lemma localHeightTrial_chiAnnealed_at_BStar {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ lam ξ : ℝ) :
    localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ (annealedBStar a rMinus rPlus ζ lam ξ) =
      annealedG a rMinus rPlus ζ lam ξ := by
  have hu := annealedU_pos ha hm hp ζ ξ
  obtain ⟨_, hsum⟩ := annealedU_ident ha hm hp ζ ξ
  rw [localHeightTrial_def, chiAnnealed_def]
  have harg : lam - a * annealedBStar a rMinus rPlus ζ lam ξ =
      Real.log (annealedU a rMinus rPlus ζ ξ) := by
    dsimp [annealedBStar]; field_simp [ha.ne']; ring
  rw [harg, Real.exp_log hu, Real.exp_neg, Real.exp_log hu]
  dsimp [annealedBStar, annealedG]
  have hmul : a * (rMinus * (annealedU a rMinus rPlus ζ ξ - 1) * erfcHalfTail ξ +
      rPlus * ((annealedU a rMinus rPlus ζ ξ)⁻¹ - 1) * erfcHalfTail (-ξ)) =
      √((ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) -
        a * rMinus * erfcHalfTail ξ - a * rPlus * erfcHalfTail (-ξ) := by
    rw [← hsum, div_eq_mul_inv]; ring
  apply mul_left_cancel₀ ha.ne'
  rw [mul_add (a := a) ((ξ - ζ) * _), mul_add (a := a) ((ξ - ζ) / a * _)]
  have h1 : a * ((ξ - ζ) * ((lam - Real.log (annealedU a rMinus rPlus ζ ξ)) / a)) =
      (ξ - ζ) * (lam - Real.log (annealedU a rMinus rPlus ζ ξ)) := by field_simp [ha.ne']
  have h2 : a * (((ξ - ζ) / a) * (lam - Real.log (annealedU a rMinus rPlus ζ ξ))) =
      (ξ - ζ) * (lam - Real.log (annealedU a rMinus rPlus ζ ξ)) := by field_simp [ha.ne']
  rw [h1, h2, mul_div_cancel₀ _ ha.ne', hmul]

/-- Exact closed-form global minimum in $B$ of `localHeightTrial (chiAnnealed rMinus rPlus)` for
fixed $\xi \in \mathbb{R}$ (`a > 0`, `rMinus > 0`, `rPlus > 0`). -/
private lemma localHeightTrial_chiAnnealed_hasLeast_B {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ lam ξ : ℝ) :
    IsLeast (Set.range fun B : ℝ ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B)
      (annealedG a rMinus rPlus ζ lam ξ) := by
  refine ⟨⟨annealedBStar a rMinus rPlus ζ lam ξ,
    localHeightTrial_chiAnnealed_at_BStar ha hm hp ζ lam ξ⟩, ?_⟩
  rintro _ ⟨B, rfl⟩; dsimp only
  rw [← localHeightTrial_chiAnnealed_at_BStar ha hm hp ζ lam ξ]
  have hu := annealedU_pos ha hm hp ζ ξ
  obtain ⟨hdiff, _⟩ := annealedU_ident ha hm hp ζ ξ
  set u := annealedU a rMinus rPlus ζ ξ
  set Ap := a * rMinus * erfcHalfTail ξ
  set Am := a * rPlus * erfcHalfTail (-ξ)
  set t := (lam - a * B) - Real.log u
  have harg : lam - a * annealedBStar a rMinus rPlus ζ lam ξ = Real.log u := by
    dsimp [annealedBStar, u]; field_simp [ha.ne']; ring
  have hexp1 : Real.exp (lam - a * B) = u * Real.exp t := by
    rw [show lam - a * B = Real.log u + t by dsimp [t]; ring, Real.exp_add, Real.exp_log hu]
  have hexp2 : Real.exp (-(lam - a * B)) = u⁻¹ * Real.exp (-t) := by
    rw [show -(lam - a * B) = -Real.log u + (-t) by dsimp [t]; ring, Real.exp_add,
      Real.exp_neg, Real.exp_log hu]
  have hBdiff : a * (B - annealedBStar a rMinus rPlus ζ lam ξ) = -t := by
    dsimp [t, annealedBStar, u]; field_simp [ha.ne']; ring
  have hge0 : 0 ≤ Ap * u * (Real.exp t - 1 - t) + (Am / u) * (Real.exp (-t) - 1 + t) := by
    have hApu : 0 ≤ Ap * u := mul_nonneg (mul_pos (mul_pos ha hm) (erfcHalfTail_pos ξ)).le hu.le
    have hAmu : 0 ≤ Am / u := div_nonneg (mul_pos (mul_pos ha hp) (erfcHalfTail_pos (-ξ))).le hu.le
    exact add_nonneg (mul_nonneg hApu (by linarith [Real.add_one_le_exp t]))
      (mul_nonneg hAmu (by linarith [Real.add_one_le_exp (-t)]))
  have hident : a * (localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B -
      localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ
        (annealedBStar a rMinus rPlus ζ lam ξ)) =
      Ap * u * (Real.exp t - 1 - t) + (Am / u) * (Real.exp (-t) - 1 + t) := by
    rw [localHeightTrial_def, localHeightTrial_def, harg, chiAnnealed_def, chiAnnealed_def,
      hexp1, hexp2, Real.exp_log hu, Real.exp_neg (Real.log u), Real.exp_log hu]
    have h1 : a * ((ξ - ζ) * B - (ξ - ζ) * annealedBStar a rMinus rPlus ζ lam ξ) =
        -(Ap * u - Am / u) * t := by rw [hdiff]; linear_combination (ξ - ζ) * hBdiff
    dsimp [Ap, Am] at h1 ⊢; rw [div_eq_mul_inv] at h1 ⊢
    linear_combination h1
  nlinarith

private lemma sInf_localHeightTrial_chiAnnealed {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ lam ξ : ℝ) :
    sInf (Set.range fun B : ℝ ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B) =
      annealedG a rMinus rPlus ζ lam ξ :=
  (localHeightTrial_chiAnnealed_hasLeast_B ha hm hp ζ lam ξ).csInf_eq

private lemma annealedG_le_trial {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam ξ β : ℝ) :
    annealedG a rMinus rPlus ζ lam ξ ≤
      ((ξ - ζ) / a) * (lam - β) + chiAnnealed rMinus rPlus ξ β := by
  have h := (localHeightTrial_chiAnnealed_hasLeast_B ha hm hp ζ lam ξ).2
    ⟨(lam - β) / a, rfl⟩
  dsimp only at h
  rw [localHeightTrial_def, show lam - a * ((lam - β) / a) = β by field_simp [ha.ne']; ring] at h
  linarith [show (ξ - ζ) * ((lam - β) / a) = ((ξ - ζ) / a) * (lam - β) by ring]

private lemma annealedG_le_upper_pos {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) {ξ : ℝ} (hξ : 1 ≤ ξ) :
    annealedG a rMinus rPlus ζ lam ξ ≤ ((ξ - ζ) / a) * (lam - ξ ^ 2 / 4) + rMinus := by
  have h := annealedG_le_trial ha hm hp ζ lam ξ (ξ ^ 2 / 4)
  rw [chiAnnealed_def] at h
  have h1 : Real.exp (ξ ^ 2 / 4) * erfcHalfTail ξ ≤ 1 := by
    have hmul := mul_erfcHalfTail_le_exp_of_nonneg (by linarith : 0 ≤ ξ)
    have hle : erfcHalfTail ξ ≤ Real.exp (-ξ ^ 2 / 4) := by
      have : erfcHalfTail ξ ≤ ξ * erfcHalfTail ξ := by nlinarith [erfcHalfTail_pos ξ]
      linarith
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (ξ ^ 2 / 4)).le
    rwa [← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero] at this
  have hterm1 : rMinus * (Real.exp (ξ ^ 2 / 4) - 1) * erfcHalfTail ξ ≤ rMinus := by
    nlinarith [erfcHalfTail_pos ξ]
  have hterm2 : rPlus * (Real.exp (-(ξ ^ 2 / 4)) - 1) * erfcHalfTail (-ξ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.le
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
      (erfcHalfTail_pos (-ξ)).le
  linarith

private lemma annealedG_swap_neg {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam ξ : ℝ) :
    annealedG a rPlus rMinus (-ζ) (-lam) (-ξ) = annealedG a rMinus rPlus ζ lam ξ := by
  rw [← sInf_localHeightTrial_chiAnnealed ha hp hm, ← sInf_localHeightTrial_chiAnnealed ha hm hp]
  congr 1; ext y; simp only [Set.mem_range]; constructor
  · rintro ⟨B, rfl⟩; exact ⟨-B, by rw [localHeightTrial_def, localHeightTrial_def,
      show lam - a * -B = -(-lam - a * B) by ring, ← chiAnnealed_swap_neg, neg_neg]; ring⟩
  · rintro ⟨B, rfl⟩; exact ⟨-B, by rw [localHeightTrial_def, localHeightTrial_def,
      show -lam - a * -B = -(lam - a * B) by ring, chiAnnealed_swap_neg]; ring⟩

private lemma annealedG_le_upper_neg {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) {ξ : ℝ} (hξ : ξ ≤ -1) :
    annealedG a rMinus rPlus ζ lam ξ ≤ ((ξ - ζ) / a) * (lam + ξ ^ 2 / 4) + rPlus := by
  rw [← annealedG_swap_neg ha hm hp]
  have h := annealedG_le_upper_pos ha hp hm (-ζ) (-lam) (by linarith : 1 ≤ -ξ)
  linarith [show ((-ξ - -ζ) / a) * (-lam - (-ξ) ^ 2 / 4) = ((ξ - ζ) / a) * (lam + ξ ^ 2 / 4) by
    ring]

private lemma annealedG_le_uniform {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (ξ : ℝ) :
    annealedG a rMinus rPlus ζ lam ξ ≤
      (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) + ((2 * |ζ| + 1) / a) * lam + (rMinus + rPlus) := by
  have hrpow_nn : 0 ≤ (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hlam _)
  have hlin_nn : 0 ≤ ((2 * |ζ| + 1) / a) * lam := by positivity
  by_cases hmid : |ξ| ≤ |ζ| + 1
  · have h := annealedG_le_trial ha hm hp ζ lam ξ 0
    rw [chiAnnealed_zero_B, sub_zero, add_zero] at h
    have hdiff : ξ - ζ ≤ 2 * |ζ| + 1 := by linarith [le_abs_self ξ, neg_le_abs ζ, abs_le.mp hmid]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff ha.le) hlam]
  · push Not at hmid
    rcases lt_or_ge ξ 0 with hξ_neg | hξ_nn
    · have hξ_le : ξ ≤ -(|ζ| + 1) := by rw [abs_of_neg hξ_neg] at hmid; linarith
      have h := annealedG_le_upper_neg ha hm hp ζ lam (by linarith [abs_nonneg ζ])
      have hnp : ((ξ - ζ) / a) * (lam + ξ ^ 2 / 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith [neg_le_abs ζ]) ha.le) (by positivity)
      linarith
    · have hξ_ge : |ζ| + 1 ≤ ξ := by rw [abs_of_nonneg hξ_nn] at hmid; linarith
      have h := annealedG_le_upper_pos ha hm hp ζ lam (by linarith [abs_nonneg ζ])
      by_cases hlam_le : lam ≤ ξ ^ 2 / 4
      · have hnp : ((ξ - ζ) / a) * (lam - ξ ^ 2 / 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [le_abs_self ζ]) ha.le)
            (by linarith)
        linarith
      · push Not at hlam_le
        set s := (2 / √3) * √lam
        have hs_nn : 0 ≤ s := by positivity
        have hlam_s : lam = (3 / 4 : ℝ) * s ^ 2 := by
          dsimp [s]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt hlam]; ring
        have hcub : ξ * (lam - ξ ^ 2 / 4) ≤ (4 / (3 * √3)) * lam ^ (3 / 2 : ℝ) := by
          have hrhs : (4 / (3 * √3)) * lam ^ (3 / 2 : ℝ) = s ^ 3 / 2 := by
            rw [← mul_sqrt_eq_rpow hlam]; dsimp [s]
            have h3 : (√3) ^ 3 = 3 * √3 := by
              rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
            have hl3 : (√lam) ^ 3 = lam * √lam := by rw [pow_succ, Real.sq_sqrt hlam]
            rw [mul_pow, div_pow, h3, hl3]; ring
          rw [hrhs, hlam_s]
          have hfac : s ^ 3 / 2 - ξ * ((3 / 4 : ℝ) * s ^ 2 - ξ ^ 2 / 4) =
              (1 / 4 : ℝ) * (ξ - s) ^ 2 * (ξ + 2 * s) := by ring
          nlinarith [sq_nonneg (ξ - s)]
        have hzeta : -ζ * (lam - ξ ^ 2 / 4) ≤ |ζ| * lam :=
          (mul_le_mul_of_nonneg_right (neg_le_abs ζ) (by linarith)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg ζ))
        have hnum : ξ * (lam - ξ ^ 2 / 4) + (-ζ * (lam - ξ ^ 2 / 4)) ≤
            (4 / (3 * √3)) * lam ^ (3 / 2 : ℝ) + (2 * |ζ| + 1) * lam := by
          nlinarith [abs_nonneg ζ]
        have hd := div_le_div_of_nonneg_right hnum ha.le
        linarith [show ((ξ - ζ) / a) * (lam - ξ ^ 2 / 4) =
            (ξ * (lam - ξ ^ 2 / 4) + (-ζ * (lam - ξ ^ 2 / 4))) / a by ring,
          show ((4 / (3 * √3)) * lam ^ (3 / 2 : ℝ) + (2 * |ζ| + 1) * lam) / a =
            (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) + ((2 * |ζ| + 1) / a) * lam by ring]

private lemma tendsto_annealedG_atTop_atBot {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) :
    Tendsto (annealedG a rMinus rPlus ζ lam) atTop atBot := by
  have h1 : Tendsto (fun ξ : ℝ ↦ (ξ - ζ) / a) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := -ζ))).congr fun ξ ↦ by
      dsimp; ring).atTop_div_const ha
  have h2 : Tendsto (fun ξ : ℝ ↦ ξ ^ 2 / 4 - lam) atTop atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠
      0)).atTop_div_const (by positivity : (0 : ℝ) < 4)).atTop_add
      (tendsto_const_nhds (x := -lam))).congr fun ξ ↦ by ring
  have hbound : Tendsto (fun ξ : ℝ ↦ ((ξ - ζ) / a) * (lam - ξ ^ 2 / 4) + rMinus) atTop atBot :=
    ((tendsto_neg_atTop_atBot.comp (h1.atTop_mul_atTop₀ h2)).congr fun ξ ↦ by
      dsimp; ring).atBot_add (tendsto_const_nhds (x := rMinus))
  exact tendsto_atBot_mono' atTop
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
        exact annealedG_le_upper_pos ha hm hp ζ lam hξ) hbound

private lemma tendsto_annealedG_atBot_atBot {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) :
    Tendsto (annealedG a rMinus rPlus ζ lam) atBot atBot :=
  ((tendsto_annealedG_atTop_atBot ha hp hm (-ζ) (-lam)).comp tendsto_neg_atBot_atTop).congr
    fun ξ ↦ annealedG_swap_neg ha hm hp ζ lam ξ

private lemma differentiable_annealedU {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ : ℝ) : Differentiable ℝ (annealedU a rMinus rPlus ζ) := fun ξ ↦ by
  have hAp : 0 < a * rMinus * erfcHalfTail ξ := mul_pos (mul_pos ha hm) (erfcHalfTail_pos ξ)
  have hAm : 0 < a * rPlus * erfcHalfTail (-ξ) := mul_pos (mul_pos ha hp) (erfcHalfTail_pos (-ξ))
  have hrad_pos : 0 < (ξ - ζ) ^ 2 +
      4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ)) := by
    nlinarith [sq_nonneg (ξ - ζ)]
  have hT1 : DifferentiableAt ℝ erfcHalfTail ξ := differentiable_erfcHalfTail ξ
  have hT2 : DifferentiableAt ℝ (fun x ↦ erfcHalfTail (-x)) ξ :=
    (differentiable_erfcHalfTail (-ξ)).comp ξ differentiableAt_id.neg
  have hAp_d : DifferentiableAt ℝ (fun x ↦ a * rMinus * erfcHalfTail x) ξ :=
    (differentiableAt_const _).mul hT1
  have hAm_d : DifferentiableAt ℝ (fun x ↦ a * rPlus * erfcHalfTail (-x)) ξ :=
    (differentiableAt_const _).mul hT2
  have hrad_d : DifferentiableAt ℝ (fun x ↦ (x - ζ) ^ 2 +
      4 * (a * rMinus * erfcHalfTail x) * (a * rPlus * erfcHalfTail (-x))) ξ :=
    ((differentiableAt_id.sub (differentiableAt_const ζ)).pow 2).add
      (((differentiableAt_const (4 : ℝ)).mul hAp_d).mul hAm_d)
  have hsqrt_d : DifferentiableAt ℝ (fun x ↦
      √((x - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail x) * (a * rPlus * erfcHalfTail (-x)))) ξ :=
    (hrad_d.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad_pos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ Real.sqrt_eq_rpow _)
  have hnum_d : DifferentiableAt ℝ (fun x ↦ (x - ζ) +
      √((x - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail x) * (a * rPlus * erfcHalfTail (-x)))) ξ :=
    (differentiableAt_id.sub (differentiableAt_const ζ)).add hsqrt_d
  exact hnum_d.div ((differentiableAt_const (2 : ℝ)).mul hAp_d) (by positivity)

private lemma differentiable_annealedBStar {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) : Differentiable ℝ (annealedBStar a rMinus rPlus ζ lam) :=
  fun ξ ↦ ((differentiableAt_const lam).sub
    ((differentiable_annealedU ha hm hp ζ ξ).log (annealedU_pos ha hm hp ζ ξ).ne')).div_const a

private lemma continuous_annealedG {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ lam : ℝ) : Continuous (annealedG a rMinus rPlus ζ lam) := by
  have hU : Continuous (annealedU a rMinus rPlus ζ) :=
    (differentiable_annealedU ha hm hp ζ).continuous
  unfold annealedG
  have hlog : Continuous (fun ξ ↦ Real.log (annealedU a rMinus rPlus ζ ξ)) :=
    hU.log fun ξ ↦ (annealedU_pos ha hm hp ζ ξ).ne'
  fun_prop

/-- Existence of a global saddle point $(\xi^*, B^*)$ for the annealed local-height trial
functional attaining `muAnnealedLocalHeight` (`letter.tex`, Eq. (E.2)). -/
theorem exists_isCriticalPoint2_localHeightTrial_chiAnnealed {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ lam : ℝ) :
    ∃ ξ B : ℝ,
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam) ξ B ∧
        localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B =
          muAnnealedLocalHeight a rMinus rPlus ζ lam := by
  let g := annealedG a rMinus rPlus ζ lam
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (tendsto_atBot.mp (tendsto_annealedG_atTop_atBot ha hm hp ζ lam) (g 0))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
    (tendsto_atBot.mp (tendsto_annealedG_atBot_atBot ha hm hp ζ lam) (g 0))
  let R := max 1 (max R₁ (-R₂))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨ξs, _, hξs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : -R ≤ R))
    (continuous_annealedG ha hm hp ζ lam).continuousOn
  have hmax_all : ∀ ξ : ℝ, g ξ ≤ g ξs := fun ξ ↦ by
    by_cases hmem : ξ ∈ Icc (-R) R
    · exact hξs_max hmem
    · have h0_le : g 0 ≤ g ξs := hξs_max ⟨by linarith, by linarith⟩
      have hR1 : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
      have hR2 : -R ≤ R₂ := by linarith [le_max_right R₁ (-R₂), le_max_right (1 : ℝ) (max R₁ (-R₂))]
      rcases lt_or_ge ξ (-R) with hlt | hge
      · exact (hR₂ ξ (by linarith)).trans h0_le
      · exact (hR₁ ξ (by linarith [show R < ξ by by_contra h; exact hmem ⟨hge, not_lt.mp h⟩])).trans
          h0_le
  let Bs := annealedBStar a rMinus rPlus ζ lam ξs
  have hu := annealedU_pos ha hm hp ζ ξs
  obtain ⟨hdiff, _⟩ := annealedU_ident ha hm hp ζ ξs
  have harg : lam - a * Bs = Real.log (annealedU a rMinus rPlus ζ ξs) := by
    dsimp [Bs, annealedBStar]; field_simp [ha.ne']; ring
  have hzero : (ξs - ζ) + (rMinus * Real.exp (lam - a * Bs) * erfcHalfTail ξs -
      rPlus * Real.exp (-(lam - a * Bs)) * erfcHalfTail (-ξs)) * (-a) = 0 := by
    rw [harg, Real.exp_log hu, Real.exp_neg, Real.exp_log hu]
    rw [div_eq_mul_inv] at hdiff; linarith
  have hval_eq : localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξs Bs =
      muAnnealedLocalHeight a rMinus rPlus ζ lam := by
    rw [localHeightTrial_chiAnnealed_at_BStar ha hm hp ζ lam ξs, muAnnealedLocalHeight_def]
    simp_rw [sInf_localHeightTrial_chiAnnealed ha hm hp ζ lam]
    have hgr : IsGreatest (Set.range g) (g ξs) :=
      ⟨⟨ξs, rfl⟩, by rintro _ ⟨ξ, rfl⟩; exact hmax_all ξ⟩
    exact hgr.csSup_eq.symm
  have hdB :
      HasDerivAt (fun b ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξs b) 0 Bs := by
    have hlin : HasDerivAt (fun b ↦ (ξs - ζ) * b) (ξs - ζ) Bs := by
      simpa using (hasDerivAt_id Bs).const_mul (ξs - ζ)
    have harg_d : HasDerivAt (fun b ↦ lam - a * b) (-a) Bs :=
      (((hasDerivAt_id Bs).const_mul a).const_sub lam).congr_deriv (by ring)
    refine ((hlin.add ((hasDerivAt_chiAnnealed_B rMinus rPlus ξs (lam - a * Bs)).comp Bs
      harg_d)).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply]; rw [localHeightTrial_def])).congr_deriv
      hzero
  have hdxi :
      HasDerivAt (fun x ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam x Bs) 0 ξs := by
    have hBdiff := (differentiable_annealedBStar ha hm hp ζ lam ξs).hasDerivAt
    let dB := deriv (annealedBStar a rMinus rPlus ζ lam) ξs
    have hlin := ((hasDerivAt_id ξs).sub_const ζ).mul hBdiff
    have harg_d :
        HasDerivAt (fun x ↦ lam - a * annealedBStar a rMinus rPlus ζ lam x) (-a * dB) ξs :=
      ((hBdiff.const_mul a).const_sub lam).congr_deriv (by ring)
    have hE1 := (((Real.hasDerivAt_exp _).comp ξs harg_d).sub_const 1).const_mul rMinus
    have hE2 := (((Real.hasDerivAt_exp _).comp ξs (harg_d.neg.congr_deriv (by ring :
      -(-a * dB) = a * dB))).sub_const 1).const_mul rPlus
    have hT2 : HasDerivAt (fun x ↦ erfcHalfTail (-x)) (erfcHalf (-ξs)) ξs :=
      ((hasDerivAt_erfcHalfTail (-ξs)).comp ξs (hasDerivAt_neg ξs)).congr_deriv (by ring)
    have hχ : HasDerivAt
        (fun x ↦ chiAnnealed rMinus rPlus x (lam - a * annealedBStar a rMinus rPlus ζ lam x)) _
        ξs :=
      ((hE1.mul (hasDerivAt_erfcHalfTail ξs)).add (hE2.mul hT2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.neg_apply]
          rw [chiAnnealed_def])
    have hg_d : HasDerivAt g (Bs + (-rMinus * (Real.exp (lam - a * Bs) - 1) * erfcHalf ξs +
        rPlus * (Real.exp (-(lam - a * Bs)) - 1) * erfcHalf (-ξs))) ξs := by
      refine ((hlin.add hχ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        dsimp only [g, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
        rw [← localHeightTrial_chiAnnealed_at_BStar ha hm hp ζ lam x,
          localHeightTrial_def])).congr_deriv ?_
      dsimp only [dB, Bs, id_eq, Function.comp_apply, Pi.neg_apply]
      linear_combination deriv (annealedBStar a rMinus rPlus ζ lam) ξs * hzero
    have hd_zero := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax_all) hg_d
    have hlin' : HasDerivAt (fun x ↦ (x - ζ) * Bs) Bs ξs := by
      simpa using ((hasDerivAt_id ξs).sub_const ζ).mul_const Bs
    have hfx : HasDerivAt (fun x ↦ localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam x Bs) _ ξs :=
      (hlin'.add (hasDerivAt_chiAnnealed_xi rMinus rPlus ξs
        (lam - a * Bs))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; rw [localHeightTrial_def])
    rwa [hd_zero] at hfx
  exact ⟨ξs, Bs, (isCriticalPoint2_iff _ _ _).mpr ⟨hdxi, hdB⟩, hval_eq⟩

/-- Existence of a global saddle point $(\xi^*, B^*)$ for the annealed integrated-current trial
functional attaining `muAnnealedCurrent` (`letter.tex`, Eq. (2b)). -/
theorem exists_isCriticalPoint2_currentTrial_chiAnnealed {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (lam : ℝ) :
    ∃ ξ B : ℝ,
      IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a lam) ξ B ∧
        currentTrial (chiAnnealed rMinus rPlus) a lam ξ B =
          muAnnealedCurrent a rMinus rPlus lam := by
  obtain ⟨ξ, B, hcrit, hval⟩ := exists_isCriticalPoint2_localHeightTrial_chiAnnealed ha hm hp 0 lam
  refine ⟨ξ, B, ?_, by rw [currentTrial_eq_localHeightTrial_zero, hval, muAnnealedCurrent_def]⟩
  simpa only [show currentTrial (chiAnnealed rMinus rPlus) a lam =
    localHeightTrial (chiAnnealed rMinus rPlus) a 0 lam from
    funext fun x ↦ funext fun b ↦ currentTrial_eq_localHeightTrial_zero _ _ _ x b] using hcrit

private lemma erfcHalfTail_ge_exp_lower {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (1 / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4) ≤ erfcHalfTail ξ := by
  rw [erfcHalfTail_def]
  have hsub : ∫ u in Ioo ξ (ξ + 1), erfcHalf u ≤ ∫ u in Ioi ξ, erfcHalf u :=
    setIntegral_mono_set (integrableOn_erfcHalf_Ioi ξ)
      (Eventually.of_forall fun u ↦ erfcHalf_nonneg u)
      (ae_of_all _ fun _ hx ↦ Ioo_subset_Ioi_self hx)
  have hlow : (∫ _ in Ioo ξ (ξ + 1), (1 / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4)) ≤
      ∫ u in Ioo ξ (ξ + 1), erfcHalf u :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      ((integrableOn_erfcHalf_Ioi ξ).mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun u hu ↦ by
        have h2 := erfcHalf_ge_interval_lower (by linarith : 0 ≤ ξ + 1)
        rw [show ξ + 1 + 1 = ξ + 2 by ring] at h2
        exact h2.trans (strictAnti_erfcHalf.antitone hu.2.le)
  have hval : (∫ _ in Ioo ξ (ξ + 1), (1 / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4)) =
      (1 / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  linarith

private lemma erfcHalfTail_mul_neg_le_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    erfcHalfTail ξ * erfcHalfTail (-ξ) ≤ 1 / π + 1 := by
  have hanti : erfcHalfTail ξ ≤ 1 / √π := erfcHalfTail_zero ▸ strictAnti_erfcHalfTail.antitone hξ
  have hsq : erfcHalfTail ξ * erfcHalfTail ξ ≤ 1 / π := by
    have hle := mul_le_mul hanti hanti (erfcHalfTail_pos ξ).le (by positivity)
    rwa [one_div_mul_one_div, Real.mul_self_sqrt Real.pi_pos.le] at hle
  have hx_le : erfcHalfTail ξ * ξ ≤ 1 := by
    rw [mul_comm]
    exact (mul_erfcHalfTail_le_exp_of_nonneg hξ).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ]))
  rw [show erfcHalfTail (-ξ) = ξ + erfcHalfTail ξ by linarith [erfcHalfTail_neg_sub ξ], mul_add]
  linarith

private lemma log_annealedU_le {a rMinus rPlus : ℝ} (ha : 0 < a) (hm : 0 < rMinus)
    (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ξ : ℝ, 2 * |ζ| + 1 ≤ ξ →
      Real.log (annealedU a rMinus rPlus ζ ξ) ≤ ξ ^ 2 / 4 + C₁ * ξ := by
  let K : ℝ := 2 * √(a ^ 2 * rMinus * rPlus * (1 / π + 1))
  let M : ℝ := (2 + K) / (a * rMinus / √π)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hM_pos : 0 < M := div_pos (by positivity) (by positivity)
  refine ⟨2 + (3 / 2 : ℝ) * M, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ1 : 1 ≤ ξ := by linarith [abs_nonneg ζ]
  have hd1 : 1 ≤ ξ - ζ := by linarith [le_abs_self ζ, abs_nonneg ζ]
  have hd_le : ξ - ζ ≤ (3 / 2 : ℝ) * ξ := by linarith [neg_le_abs ζ]
  have hAp_low : (a * rMinus / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4) ≤
      a * rMinus * erfcHalfTail ξ := by
    have h1 := mul_le_mul_of_nonneg_left
      (erfcHalfTail_ge_exp_lower (by linarith : 0 ≤ ξ)) (mul_pos ha hm).le
    linarith [show a * rMinus * (1 / (2 * √π) * Real.exp (-(ξ + 2) ^ 2 / 4)) =
      (a * rMinus / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4) by ring]
  have hprod_le : 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ)) ≤ K ^ 2 := by
    have h1 := erfcHalfTail_mul_neg_le_of_nonneg (by linarith : 0 ≤ ξ)
    dsimp [K]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [show 0 ≤ a ^ 2 * rMinus * rPlus by positivity,
      show 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ)) =
        4 * (a ^ 2 * rMinus * rPlus * (erfcHalfTail ξ * erfcHalfTail (-ξ))) by ring]
  have hS_le : √((ξ - ζ) ^ 2 +
      4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) ≤ (ξ - ζ) + K :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hu_le : annealedU a rMinus rPlus ζ ξ ≤ M * (ξ - ζ) * Real.exp ((ξ + 2) ^ 2 / 4) := by
    dsimp [annealedU]
    refine (div_le_div₀ (by positivity : 0 ≤ (2 + K) * (ξ - ζ)) (by nlinarith)
      (by positivity : 0 < 2 * ((a * rMinus / (2 * √π)) * Real.exp (-(ξ + 2) ^ 2 / 4)))
      (by linarith)).trans_eq ?_
    dsimp [M]; rw [show -(ξ + 2) ^ 2 / 4 = -((ξ + 2) ^ 2 / 4) by ring, Real.exp_neg]
    have hπ : √π ≠ 0 := by positivity
    field_simp [ha.ne', hm.ne', hπ, (Real.exp_pos _).ne']
  have h1 := Real.log_le_log (annealedU_pos ha hm hp ζ ξ) hu_le
  rw [Real.log_mul (mul_pos hM_pos (by linarith)).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  nlinarith [Real.log_le_sub_one_of_pos (mul_pos hM_pos (by linarith : 0 < ξ - ζ))]

/-- Exact large-$\lambda$ asymptotic limit of the annealed local-height SCGF:
$\mu_{\mathcal{A}}^{\mathrm{lh}}(a, \bar{r}_-, \bar{r}_+, \zeta, \lambda) / \lambda^{3/2}
\to \frac{4}{3\sqrt{3}\,a}$ as $\lambda \to +\infty$ (`letter.tex`, lines 117, 242). -/
theorem tendsto_muAnnealedLocalHeight_div_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    Tendsto (fun lam : ℝ ↦ muAnnealedLocalHeight a rMinus rPlus ζ lam / lam ^ (3 / 2 : ℝ))
      atTop (𝓝 (4 / (3 * √3 * a))) := by
  obtain ⟨C₁, hC₁, hlog_u⟩ := log_annealedU_le ha hm hp ζ
  let C_upp : ℝ := (2 * |ζ| + 1) / a + (rMinus + rPlus)
  let C_low : ℝ := (2 * |ζ| / 3 + 2 * C₁) / a + 2 * rPlus + (rMinus + rPlus) / √π
  have h_inv : Tendsto (fun lam : ℝ ↦ (1 : ℝ) / √lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one_div, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (h_inv.const_mul C_low) :
      Tendsto (fun lam : ℝ ↦ 4 / (3 * √3 * a) - C_low / √lam) atTop (𝓝 (4 / (3 * √3 * a))))
    (by simpa only [mul_one_div, mul_zero, add_zero] using
      tendsto_const_nhds.add (h_inv.const_mul C_upp) :
      Tendsto (fun lam : ℝ ↦ 4 / (3 * √3 * a) + C_upp / √lam) atTop (𝓝 (4 / (3 * √3 * a)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (3 * (2 * |ζ| + 1) ^ 2))] with lam hlam
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam_pos : 0 < lam := by linarith
    have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
    set ξ := (2 / √3) * √lam
    have hξ_sq : ξ ^ 2 = (4 / 3 : ℝ) * lam := by
      dsimp [ξ]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt hlam_pos.le]; ring
    have hξ_ge : 2 * |ζ| + 1 ≤ ξ := by
      have hsq : 3 * (2 * |ζ| + 1) ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
      nlinarith [abs_nonneg ζ, show 0 ≤ ξ by positivity]
    have hξ_nn : 0 ≤ ξ := by linarith [abs_nonneg ζ]
    have hξ_le_2lam : ξ ≤ 2 * lam := by
      have h3ge : 1 ≤ √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : 2 / √3 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hsq1 : √lam ≤ lam := by
        nlinarith [Real.sq_sqrt hlam_pos.le,
          show 1 ≤ √lam by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1]
      dsimp [ξ]; nlinarith
    have hmu_ge :
        annealedG a rMinus rPlus ζ lam ξ ≤ muAnnealedLocalHeight a rMinus rPlus ζ lam := by
      rw [muAnnealedLocalHeight_def]; simp_rw [sInf_localHeightTrial_chiAnnealed ha hm hp ζ lam]
      exact le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact annealedG_le_uniform ha hm hp ζ hlam_pos.le x⟩
        ⟨ξ, rfl⟩
    have hlu := hlog_u ξ hξ_ge
    have hd_pos : 0 ≤ ξ - ζ := by linarith [le_abs_self ζ, abs_nonneg ζ]
    have hd_le : ξ - ζ ≤ (3 / 2 : ℝ) * ξ := by linarith [neg_le_abs ζ]
    have hanti : erfcHalfTail ξ ≤ 1 / √π :=
      erfcHalfTail_zero ▸ strictAnti_erfcHalfTail.antitone hξ_nn
    have htail_neg : erfcHalfTail (-ξ) = ξ + erfcHalfTail ξ := by linarith [erfcHalfTail_neg_sub ξ]
    have hG_ge : (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) - C_low * lam ≤
        annealedG a rMinus rPlus ζ lam ξ := by
      dsimp [annealedG]
      have hlead : (ξ / a) * (lam - ξ ^ 2 / 4) = (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) := by
        rw [← mul_sqrt_eq_rpow hlam_pos.le, hξ_sq]; dsimp [ξ]; ring
      have hterm1 : ((ξ - ζ) / a) * (lam - (ξ ^ 2 / 4 + C₁ * ξ)) ≤
          ((ξ - ζ) / a) * (lam - Real.log (annealedU a rMinus rPlus ζ ξ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hd_pos ha.le)
      have hterm2 : -(rPlus * ξ + (rMinus + rPlus) / √π) ≤
          (√((ξ - ζ) ^ 2 + 4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * erfcHalfTail (-ξ))) -
            a * rMinus * erfcHalfTail ξ - a * rPlus * erfcHalfTail (-ξ)) / a := by
        rw [le_div_iff₀ ha, htail_neg]
        have h1 := mul_le_mul_of_nonneg_left hanti (by positivity : 0 ≤ a * (rMinus + rPlus))
        linarith [Real.sqrt_nonneg ((ξ - ζ) ^ 2 +
            4 * (a * rMinus * erfcHalfTail ξ) * (a * rPlus * (ξ + erfcHalfTail ξ))),
          show a * (rMinus + rPlus) * (1 / √π) = ((rMinus + rPlus) / √π) * a by ring,
          show a * rMinus * erfcHalfTail ξ + a * rPlus * (ξ + erfcHalfTail ξ) =
            a * rPlus * ξ + a * (rMinus + rPlus) * erfcHalfTail ξ by ring]
      have hrem1 : (ξ - ζ) * (C₁ * ξ) / a ≤ (2 * C₁ / a) * lam := by
        have h1 : (ξ - ζ) * (C₁ * ξ) ≤ (3 / 2 : ℝ) * C₁ * ((4 / 3 : ℝ) * lam) := by
          rw [← hξ_sq]; have := mul_le_mul_of_nonneg_right hd_le (mul_nonneg hC₁.le hξ_nn)
          linarith [show (3 / 2 : ℝ) * ξ * (C₁ * ξ) = (3 / 2 : ℝ) * C₁ * ξ ^ 2 by ring]
        linarith [div_le_div_of_nonneg_right h1 ha.le,
          show ((3 / 2 : ℝ) * C₁ * ((4 / 3 : ℝ) * lam)) / a = (2 * C₁ / a) * lam by ring]
      have hrem2 : (ζ / a) * (lam - ξ ^ 2 / 4) ≤ (2 * |ζ| / (3 * a)) * lam := by
        have h1 : ζ * (lam - ξ ^ 2 / 4) ≤ |ζ| * (2 * lam / 3) := by
          rw [show lam - ξ ^ 2 / 4 = 2 * lam / 3 by linarith]
          exact mul_le_mul_of_nonneg_right (le_abs_self ζ) (by linarith)
        linarith [div_le_div_of_nonneg_right h1 ha.le,
          show (ζ / a) * (lam - ξ ^ 2 / 4) = (ζ * (lam - ξ ^ 2 / 4)) / a by ring,
          show |ζ| * (2 * lam / 3) / a = (2 * |ζ| / (3 * a)) * lam by ring]
      have hrem3 : rPlus * ξ + (rMinus + rPlus) / √π ≤
          (2 * rPlus + (rMinus + rPlus) / √π) * lam := by
        nlinarith [show 0 ≤ (rMinus + rPlus) / √π by positivity]
      have hexp : ((ξ - ζ) / a) * (lam - (ξ ^ 2 / 4 + C₁ * ξ)) =
          (ξ / a) * (lam - ξ ^ 2 / 4) - (ζ / a) * (lam - ξ ^ 2 / 4) -
            (ξ - ζ) * (C₁ * ξ) / a := by ring
      have hC : C_low * lam = (2 * |ζ| / (3 * a)) * lam + (2 * C₁ / a) * lam +
          (2 * rPlus + (rMinus + rPlus) / √π) * lam := by dsimp [C_low]; ring
      rw [hexp, hlead] at hterm1; linarith
    refine le_trans ?_
      (div_le_div_of_nonneg_right (hG_ge.trans hmu_ge) (Real.rpow_pos_of_pos hlam_pos _).le)
    rw [← mul_sqrt_eq_rpow hlam_pos.le]; field_simp [hlam_pos.ne', hsqrt_pos.ne']; exact le_rfl
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
    have hmu_le : muAnnealedLocalHeight a rMinus rPlus ζ lam ≤
        (4 / (3 * √3 * a)) * lam ^ (3 / 2 : ℝ) + C_upp * lam := by
      rw [muAnnealedLocalHeight_def]; simp_rw [sInf_localHeightTrial_chiAnnealed ha hm hp ζ lam]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨ξ, rfl⟩
      have h1 := annealedG_le_uniform ha hm hp ζ hlam_pos.le ξ
      dsimp [C_upp]; nlinarith
    refine (div_le_div_of_nonneg_right hmu_le (Real.rpow_pos_of_pos hlam_pos _).le).trans_eq ?_
    rw [← mul_sqrt_eq_rpow hlam_pos.le]; field_simp [hlam_pos.ne', hsqrt_pos.ne']

/-- Exact large-negative-$\lambda$ asymptotic limit of `muAnnealedLocalHeight` (`letter.tex`,
line 242). -/
theorem tendsto_muAnnealedLocalHeight_div_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    Tendsto (fun lam : ℝ ↦ muAnnealedLocalHeight a rMinus rPlus ζ lam / |lam| ^ (3 / 2 : ℝ))
      atBot (𝓝 (4 / (3 * √3 * a))) := by
  refine ((tendsto_muAnnealedLocalHeight_div_rpow_atTop ha hp hm (-ζ)).comp
    tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply]; rw [muAnnealedLocalHeight_swap_neg, abs_of_nonpos hlam]

/-- Exact large-$\lambda$ asymptotic limit of `muAnnealedCurrent` (`letter.tex`, line 117). -/
theorem tendsto_muAnnealedCurrent_div_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    Tendsto (fun lam : ℝ ↦ muAnnealedCurrent a rMinus rPlus lam / lam ^ (3 / 2 : ℝ))
      atTop (𝓝 (4 / (3 * √3 * a))) := by
  simpa only [muAnnealedCurrent_def] using tendsto_muAnnealedLocalHeight_div_rpow_atTop ha hm hp 0

/-- Exact large-negative-$\lambda$ asymptotic limit of `muAnnealedCurrent` (`letter.tex`, line 117).
-/
theorem tendsto_muAnnealedCurrent_div_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    Tendsto (fun lam : ℝ ↦ muAnnealedCurrent a rMinus rPlus lam / |lam| ^ (3 / 2 : ℝ))
      atBot (𝓝 (4 / (3 * √3 * a))) := by
  simpa only [muAnnealedCurrent_def] using tendsto_muAnnealedLocalHeight_div_rpow_atBot ha hm hp 0

private lemma two_sided_rpow_of_tendsto_atTop {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun lam : ℝ ↦ f lam / lam ^ (3 / 2 : ℝ)) atTop (𝓝 L)) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ f lam ∧ f lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp ht).1 (L / 2) (by linarith))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (2 * L) (by linarith))
  refine ⟨L / 2, 2 * L, max 1 (max M₁ M₂), by linarith, by linarith, le_max_left _ _,
    fun lam hlam ↦ ?_⟩
  have hrpow : 0 < lam ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)) _
  exact ⟨(le_div_iff₀ hrpow).mp (hM₁ lam (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) hlam)).le, (div_le_iff₀ hrpow).mp (hM₂ lam
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam)).le⟩

/-- Transfer of two-sided $|\lambda|^{3/2}$ scaling from $+\infty$ to $-\infty$ via negation
symmetry. -/
theorem two_sided_rpow_atBot_of_swap {f g : ℝ → ℝ} (hfg : ∀ lam, f lam = g (-lam))
    (hg : ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ g lam ∧ g lam ≤ c₂ * lam ^ (3 / 2 : ℝ)) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ f lam ∧ f lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) := by
  obtain ⟨c₁, c₂, lam₀, hc₁, hc₂, h1, h⟩ := hg
  refine ⟨c₁, c₂, -lam₀, hc₁, hc₂, by linarith, fun lam hlam ↦ ?_⟩
  rw [hfg lam, abs_of_nonpos (by linarith)]; exact h (-lam) (by linarith)

/-- Two-sided $\lambda^{3/2}$ scaling for `muAnnealedLocalHeight` as $\lambda \to +\infty$. -/
theorem muAnnealedLocalHeight_two_sided_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ muAnnealedLocalHeight a rMinus rPlus ζ lam ∧
        muAnnealedLocalHeight a rMinus rPlus ζ lam ≤ c₂ * lam ^ (3 / 2 : ℝ) :=
  two_sided_rpow_of_tendsto_atTop (by positivity)
    (tendsto_muAnnealedLocalHeight_div_rpow_atTop ha hm hp ζ)

/-- Two-sided $|\lambda|^{3/2}$ scaling for `muAnnealedLocalHeight` as $\lambda \to -\infty$. -/
theorem muAnnealedLocalHeight_two_sided_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ζ : ℝ) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ muAnnealedLocalHeight a rMinus rPlus ζ lam ∧
        muAnnealedLocalHeight a rMinus rPlus ζ lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) :=
  two_sided_rpow_atBot_of_swap
    (fun lam ↦ (muAnnealedLocalHeight_swap_neg a rMinus rPlus ζ lam).symm)
    (muAnnealedLocalHeight_two_sided_rpow_atTop ha hp hm (-ζ))

/-- Two-sided $\lambda^{3/2}$ scaling for `muAnnealedCurrent` as $\lambda \to +\infty$. -/
theorem muAnnealedCurrent_two_sided_rpow_atTop {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      c₁ * lam ^ (3 / 2 : ℝ) ≤ muAnnealedCurrent a rMinus rPlus lam ∧
        muAnnealedCurrent a rMinus rPlus lam ≤ c₂ * lam ^ (3 / 2 : ℝ) := by
  simpa only [muAnnealedCurrent_def] using muAnnealedLocalHeight_two_sided_rpow_atTop ha hm hp 0

/-- Two-sided $|\lambda|^{3/2}$ scaling for `muAnnealedCurrent` as $\lambda \to -\infty$. -/
theorem muAnnealedCurrent_two_sided_rpow_atBot {a rMinus rPlus : ℝ} (ha : 0 < a)
    (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃ c₁ c₂ lam₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ lam₀ ≤ -1 ∧ ∀ lam : ℝ, lam ≤ lam₀ →
      c₁ * |lam| ^ (3 / 2 : ℝ) ≤ muAnnealedCurrent a rMinus rPlus lam ∧
        muAnnealedCurrent a rMinus rPlus lam ≤ c₂ * |lam| ^ (3 / 2 : ℝ) := by
  simpa only [muAnnealedCurrent_def] using muAnnealedLocalHeight_two_sided_rpow_atBot ha hm hp 0


end Papers.arxiv_2607_14073
